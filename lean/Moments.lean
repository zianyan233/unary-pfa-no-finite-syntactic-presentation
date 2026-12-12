import Reactive

/-! Two-sided contexts and the two moment profile. -/
namespace PFAExample

noncomputable def pair : CM (ℝ × ℝ) where
  one := (1,1)
  mul x y := (x.1*y.1,x.2*y.2)
  avg p x y := (p.avg x.1 y.1,p.avg x.2 y.2)
  idL x := by simp
  idR x := by simp
  assoc x y z := by simp [mul_assoc]
  zero x y := by simp [Prob.avg,Prob.zero]
  idem p x := by apply Prod.ext <;> simp [Prob.avg] <;> ring
  symm p x y := by apply Prod.ext <;> simp [Prob.avg,Prob.rev] <;> ring
  bary p q r s h k x y z :=
    Prod.ext (Prob.rebracket p q r s h k x.1 y.1 z.1) (Prob.rebracket p q r s h k x.2 y.2 z.2)
  left p x y z := by apply Prod.ext <;> simp [Prob.avg] <;> ring
  right p x y z := by apply Prod.ext <;> simp [Prob.avg] <;> ring

noncomputable def atom (k : ℕ) : ℝ × ℝ := ((1/2)^k,(1/4)^k)
noncomputable def profile := ev pair (atom 1)

lemma atom_mul (i j : ℕ) : pair.mul (atom i) (atom j) = atom (i+j) := by
  simp [pair,atom,pow_add]

lemma atom_sq (k : ℕ) : ((1/2:ℝ)^k)^2 = (1/4:ℝ)^k := by
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  norm_num

lemma profile_one : profile .one = (1,1) := rfl
lemma profile_letter (a : Unit) : profile (.letter a) = atom 1 := rfl
lemma profile_mul (u v : U) :
    profile (.mul u v) = ((profile u).1*(profile v).1,(profile u).2*(profile v).2) := rfl
lemma profile_avg (p : Prob) (u v : U) : profile (.avg p u v) =
    (p.avg (profile u).1 (profile v).1,p.avg (profile u).2 (profile v).2) := rfl

/-- Expected f(length) in the distribution denoted by a term, with
multiplication interpreted by independent convolution. -/
noncomputable def expect : U → (ℕ → ℝ) → ℝ
  | .letter _, f => f 1
  | .one, f => f 0
  | .mul u v, f => expect u fun i => expect v fun j => f (i+j)
  | .avg p u v, f => p.avg (expect u f) (expect v f)

def CtxEq (L : ℕ → ℝ) (u v : U) :=
  ∀ i j : ℕ, expect u (fun n => L (i+n+j)) = expect v (fun n => L (i+n+j))

theorem expect_mom (u : U) (a b : ℝ) :
    expect u (fun n => a*(1/2:ℝ)^n+b*(1/4:ℝ)^n) =
      a*(profile u).1+b*(profile u).2 := by
  induction u generalizing a b with
  | one => simp [expect,profile_one]
  | letter i => simp [expect,profile_letter,atom]
  | avg p u v hu hv =>
    rw [expect,hu,hv,profile_avg]
    simp only [Prob.avg]
    ring
  | mul u v hu hv =>
    have inside (i : ℕ) : expect v (fun j => a*(1/2:ℝ)^(i+j)+b*(1/4:ℝ)^(i+j)) =
        a*(profile v).1*(1/2:ℝ)^i + b*(profile v).2*(1/4:ℝ)^i := by
      simp only [pow_add,←mul_assoc]
      rw [hv]
      ring
    rw [expect,funext inside,hu,profile_mul]
    ring

theorem context_read (u : U) (i j : ℕ) :
    expect u (fun n => target (i+n+j)) =
      (1/2:ℝ)^(i+j)/2*(profile u).1 + (1/4:ℝ)^(i+j)/2*(profile u).2 := by
  rw [←expect_mom]
  apply congrArg (expect u)
  funext n
  unfold target
  rw [show i+n+j=i+j+n by omega,pow_add _ (i+j),pow_add _ (i+j)]
  ring

theorem kernel (u v : U) : CtxEq target u v ↔ profile u = profile v := by
  constructor
  · intro h
    have a := h 0 0
    have b := h 1 0
    rw [context_read,context_read] at a b
    norm_num at a b
    apply Prod.ext <;> linarith
  · intro h i j
    rw [context_read,context_read,h]

#print axioms pair
#print axioms expect_mom
#print axioms kernel
end PFAExample
