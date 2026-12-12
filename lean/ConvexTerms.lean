import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Real finitary barycentric operations and monoids. The parameter order
is p*x+(1-p)*y. This is the full variety, not just cancellative carriers. -/
namespace PFAExample

structure Prob where
  val : ℝ
  lo : 0 ≤ val
  hi : val ≤ 1

namespace Prob
def zero : Prob := ⟨0,le_rfl,zero_le_one⟩
def rev (p : Prob) : Prob := ⟨1-p.val,sub_nonneg.mpr p.hi,sub_le_self _ p.lo⟩
def avg (p : Prob) (x y : ℝ) := p.val*x+(1-p.val)*y

theorem rebracket (p q r s : Prob) (h : r.val = p.val+(1-p.val)*q.val)
    (k : r.val*s.val=p.val) (x y z : ℝ) :
    p.avg x (q.avg y z) = r.avg (s.avg x y) z := by
  unfold avg
  calc
    _ = p.val*x+((p.val+(1-p.val)*q.val)-p.val)*y+
        (1-(p.val+(1-p.val)*q.val))*z := by ring
    _ = (r.val*s.val)*x+(r.val-r.val*s.val)*y+(1-r.val)*z := by rw [←h,k]
    _ = _ := by ring
end Prob

structure CM (A : Type) where
  one : A
  mul : A → A → A
  avg : Prob → A → A → A
  idL : ∀ a, mul one a = a
  idR : ∀ a, mul a one = a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  zero : ∀ a b, avg Prob.zero a b = b
  idem : ∀ p a, avg p a a = a
  symm : ∀ p a b, avg p a b = avg p.rev b a
  bary : ∀ p q r s : Prob, r.val = p.val+(1-p.val)*q.val → r.val*s.val=p.val →
    ∀ a b c, avg p a (avg q b c) = avg r (avg s a b) c
  left : ∀ p a b c, mul a (avg p b c) = avg p (mul a b) (mul a c)
  right : ∀ p a b c, mul (avg p a b) c = avg p (mul a c) (mul b c)

variable {A B X Y : Type}

structure Morph (M : CM A) (N : CM B) (f : A → B) : Prop where
  one : f M.one = N.one
  mul : ∀ a b, f (M.mul a b) = N.mul (f a) (f b)
  avg : ∀ p a b, f (M.avg p a b) = N.avg p (f a) (f b)

inductive Term (X : Type)
  | letter (a : X)
  | one
  | mul (u v : Term X)
  | avg (p : Prob) (u v : Term X)

namespace Term

def eval (M : CM A) (g : X → A) : Term X → A
  | .letter a => g a
  | .one => M.one
  | .mul u v => M.mul (u.eval M g) (v.eval M g)
  | .avg p u v => M.avg p (u.eval M g) (v.eval M g)

def sub (g : X → Term Y) : Term X → Term Y
  | .letter a => g a
  | .one => .one
  | .mul u v => .mul (u.sub g) (v.sub g)
  | .avg p u v => .avg p (u.sub g) (v.sub g)

theorem map_eval {M : CM A} {N : CM B} {f : A → B} (h : Morph M N f)
    (g : X → A) (t : Term X) : f (eval M g t) = eval N (fun x => f (g x)) t := by
  induction t with
  | letter _ => rfl
  | one => exact h.one
  | mul _ _ hu hv => rw [eval,h.mul,hu,hv,eval]
  | avg _ _ _ hu hv => rw [eval,h.avg,hu,hv,eval]

theorem eval_sub (M : CM A) (g : Y → A) (r : X → Term Y) (u : Term X) :
    eval M g (u.sub r) = eval M (fun x => eval M g (r x)) u := by
  induction u with
  | letter _ => rfl
  | one => rfl
  | mul _ _ hu hv => rw [sub,eval,hu,hv,eval]
  | avg _ _ _ hu hv => rw [sub,eval,hu,hv,eval]

end Term

abbrev Eqn (X : Type) := Term X × Term X
abbrev U := Term Unit
def ev (M : CM A) (a : A) : U → A := Term.eval M (fun _ => a)
def sym : U := .letter ()
def Satisfies (M : CM A) (g : X → A) (R : List (Eqn X)) : Prop :=
  ∀ e ∈ R, Term.eval M g e.1 = Term.eval M g e.2

/-- Arbitrary finite generators, arbitrary finite term equations with
real parameters, and factorization into every convex monoid. -/
def FinPres (M : CM A) : Prop :=
  ∃ (k : ℕ) (a : Fin k → A) (R : List (Eqn (Fin k))),
    Function.Surjective (Term.eval M a) ∧ Satisfies M a R ∧
      ∀ (B : Type) (N : CM B) (b : Fin k → B), Satisfies N b R →
        ∃ f : A → B, Morph M N f ∧ ∀ i, f (a i) = b i

def Valid (M : CM A) (a : A) := Satisfies M (fun _ : Unit => a)

/-- Tietze transfer includes the equation presenting the designated element,
not just the translated defining relations. -/
theorem transfer {M : CM A} {a : A} (gen : Function.Surjective (ev M a))
    (fp : FinPres M) :
    ∃ R : List (Eqn Unit), Valid M a R ∧
      ∀ (B : Type) (N : CM B) (b : B), Valid N b R →
        ∃ f : A → B, Morph M N f ∧ f a = b := by
  obtain ⟨k,g,L,onto,ok,lift⟩ := fp
  choose ρ hρ using (fun i : Fin k => gen (g i))
  obtain ⟨w,hw⟩ := onto a
  let swap (e : Eqn (Fin k)) : Eqn Unit := (e.1.sub ρ,e.2.sub ρ)
  have eval (u : Term (Fin k)) : ev M a (u.sub ρ) = Term.eval M g u := by
    unfold ev at *
    rw [Term.eval_sub,funext hρ]
  refine ⟨(w.sub ρ,sym)::(L.map swap),?_,?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact (eval w).trans hw
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      exact (eval d.1).trans ((ok d hd).trans (eval d.2).symm)
  · intro B N b h
    let u := fun i => ev N b (ρ i)
    have equ (t : Term (Fin k)) : ev N b (t.sub ρ) = Term.eval N u t :=
      Term.eval_sub N (fun _ : Unit => b) ρ t
    have valid : Satisfies N u L := by
      intro e he
      exact (equ e.1).symm.trans ((h (swap e) (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨e,he,rfl⟩))).trans (equ e.2))
    obtain ⟨f,hf,hg⟩ := lift B N u valid
    refine ⟨f,hf,?_⟩
    have back : ev N b (w.sub ρ) = b := h _ List.mem_cons_self
    rw [← hw,Term.map_eval hf,funext hg]
    exact (equ w).symm.trans back

theorem ev_map {M : CM A} {N : CM B} {f : A → B} (h : Morph M N f)
    (a : A) (u : U) : f (ev M a u) = ev N (f a) u :=
  Term.map_eval h _ u

#print axioms transfer
end PFAExample
