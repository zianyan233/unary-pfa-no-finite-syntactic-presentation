import Obstruction

/-! Distribution bridge: an extensional finite law is an expectation
functional represented by a normalized list of nonnegative weighted
lengths. Repetitions and zero weights are allowed. -/
namespace PFAExample
namespace Raw

abbrev Weights := List (ℝ × ℕ)
def Good (l : Weights) := ∀ x ∈ l, 0 ≤ x.1

noncomputable def sum : Weights → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | (p,k)::l, f => p*f k + sum l f

noncomputable def mass (l : Weights) : ℝ := sum l (fun _ => 1)

def Represents (E : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ l : Weights, Good l ∧ mass l = 1 ∧ ∀ f : ℕ → ℝ, sum l f = E f

lemma cons {p : ℝ} {k : ℕ} {l : Weights} :
    Good ((p,k)::l) ↔ 0 ≤ p ∧ Good l := by
  simp [Good]

lemma nonneg {l : Weights} (h : Good l) : 0 ≤ mass l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    obtain ⟨p,k⟩ := x
    obtain ⟨a,b⟩ := cons.mp h
    exact add_nonneg (mul_nonneg a zero_le_one) (ih b)

lemma word_expect (k : ℕ) (f : ℕ → ℝ) : expect (word k) f = f k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [word,expect,ih]
    rfl

lemma as_term {l : Weights} (h : Good l) :
    ∃ u : U, ∀ f, sum l f = mass l * expect u f := by
  induction l with
  | nil => exact ⟨.one,fun f => by simp [mass,sum]⟩
  | cons x l ih =>
    obtain ⟨p,k⟩ := x
    obtain ⟨hp,hl⟩ := cons.mp h
    obtain ⟨v,hv⟩ := ih hl
    have q := nonneg hl
    have em : mass ((p,k)::l) = p + mass l := by simp [mass,sum]
    rcases (add_nonneg hp q).eq_or_lt with e|e
    · refine ⟨.one,fun f => ?_⟩
      rw [sum,hv,em,show p=0 by linarith,show mass l=0 by linarith]
      ring
    · let a : Prob := ⟨p/(p+mass l),div_nonneg hp e.le,(div_le_one e).mpr (by linarith)⟩
      have ea : (p+mass l)*a.val=p := mul_div_cancel₀ p e.ne'
      have eb : (p+mass l)*(1-a.val)=mass l := by rw [mul_sub,mul_one,ea]; ring
      refine ⟨.avg a (word k) v,fun f => ?_⟩
      rw [sum,hv,em,expect,word_expect,Prob.avg,mul_add,←mul_assoc,ea,←mul_assoc,eb]

lemma cat (l r : Weights) (f : ℕ → ℝ) : sum (l++r) f = sum l f + sum r f := by
  induction l with
  | nil => simp [sum]
  | cons x l ih =>
    obtain ⟨p,k⟩ := x
    rw [List.cons_append,sum,sum,ih,add_assoc]

lemma cat_good {l r : Weights} (h : Good l) (k : Good r) : Good (l++r) :=
  fun x e => (List.mem_append.mp e).elim (h x) (k x)

noncomputable def scale (a : ℝ) (l : Weights) : Weights :=
  l.map (fun x => (a*x.1,x.2))

lemma scale_sum (a : ℝ) (l : Weights) (f : ℕ → ℝ) :
    sum (scale a l) f = a * sum l f := by
  induction l with
  | nil => simp [scale,sum]
  | cons x l ih =>
    obtain ⟨p,k⟩ := x
    change sum ((a*p,k)::scale a l) f = _
    rw [sum,sum,ih]
    ring

lemma scale_good {a : ℝ} {l : Weights} (h : 0 ≤ a) (k : Good l) : Good (scale a l) := by
  intro x e
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp e
  exact mul_nonneg h (k z hz)

def shift (n : ℕ) (l : Weights) : Weights := l.map fun x => (x.1,n+x.2)

lemma shift_sum (n : ℕ) (l : Weights) (f : ℕ → ℝ) :
    sum (shift n l) f = sum l (fun i => f (n+i)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨p,k⟩ := x
    change sum ((p,n+k)::shift n l) f = _
    rw [sum,sum,ih]

lemma shift_good (n : ℕ) {l : Weights} (h : Good l) : Good (shift n l) := by
  intro x e
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp e
  exact h z hz

noncomputable def conv : Weights → Weights → Weights
  | [], _ => []
  | (p,k)::l, r => scale p (shift k r) ++ conv l r

lemma conv_sum (l r : Weights) (f : ℕ → ℝ) :
    sum (conv l r) f = sum l (fun i => sum r fun j => f (i+j)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨p,k⟩ := x
    rw [conv,cat,scale_sum,shift_sum,ih,sum]

lemma conv_good {l r : Weights} (h : Good l) (k : Good r) : Good (conv l r) := by
  induction l with
  | nil => simp [conv,Good]
  | cons x l ih =>
    obtain ⟨p,i⟩ := x
    obtain ⟨a,b⟩ := cons.mp h
    exact cat_good (scale_good a (shift_good i k)) (ih b)

lemma as_list (u : U) : ∃ l : Weights, Good l ∧ ∀ f, sum l f = expect u f := by
  induction u with
  | one => exact ⟨[(1,0)],by simp [Good],fun _ => by simp [sum,expect]⟩
  | letter _ => exact ⟨[(1,1)],by simp [Good],fun _ => by simp [sum,expect]⟩
  | mul u v hu hv =>
    obtain ⟨l,hl,el⟩ := hu
    obtain ⟨r,hr,er⟩ := hv
    refine ⟨conv l r,conv_good hl hr,fun f => ?_⟩
    simp only [conv_sum,el,er,expect]
  | avg p u v hu hv =>
    obtain ⟨l,hl,el⟩ := hu
    obtain ⟨r,hr,er⟩ := hv
    refine ⟨scale p.val l ++ scale (1-p.val) r,
      cat_good (scale_good p.lo hl) (scale_good (sub_nonneg.mpr p.hi) hr),fun f => ?_⟩
    rw [cat,scale_sum,scale_sum,el,er,expect,Prob.avg]

lemma constant (u : U) (c : ℝ) : expect u (fun _ => c) = c := by
  induction u with
  | one | letter _ => rfl
  | mul u v hu hv => simp only [expect,hv,hu]
  | avg p u v hu hv => rw [expect,hu,hv,Prob.avg]; ring

theorem distribution_iff (E : (ℕ → ℝ) → ℝ) :
    Represents E ↔ ∃ u : U, expect u = E := by
  constructor
  · rintro ⟨l,hg,hm,e⟩
    obtain ⟨u,hu⟩ := as_term hg
    refine ⟨u,?_⟩
    funext f
    rw [←e f,hu,hm,one_mul]
  · rintro ⟨u,rfl⟩
    obtain ⟨l,hg,e⟩ := as_list u
    exact ⟨l,hg,by unfold mass; rw [e,constant],e⟩

#print axioms distribution_iff
end Raw
end PFAExample
