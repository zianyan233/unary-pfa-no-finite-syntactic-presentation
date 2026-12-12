import ConvexTerms
import Mathlib.Data.ZMod.Basic

namespace PFAExample.Flat
open scoped Classical
variable {A : Type}

/-- The added element none is top. Every proper mixture of distinct values
is top, independent of the coefficient. -/
noncomputable def blend (p : Prob) (x y : Option A) : Option A :=
  if p.val = 0 then y else if p.val = 1 then x else if x=y then x else none

lemma atomic {p : Prob} {x y : Option A} {a : A} :
    blend p x y = some a ↔
    (p.val ≠ 0 → x=some a) ∧ (p.val ≠ 1 → y=some a) := by
  by_cases h : p.val = 0
  · simp [blend,h]
  by_cases k : p.val = 1
  · simp [blend,k]
  by_cases e : x=y
  · simp [blend,h,k,e]
  · simp [blend,h,k,e]
    exact fun f g => e (f.trans g.symm)

lemma ext {x y : Option A} (h : ∀ a, x=some a ↔ y=some a) : x=y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact (h b).mpr rfl
  | some a => exact ((h a).mp rfl).symm

lemma swap (p : Prob) (x y : Option A) : blend p x y = blend p.rev y x := by
  apply ext
  intro a
  rw [atomic,atomic]
  have h : p.rev.val ≠ 0 ↔ p.val ≠ 1 := by simp [Prob.rev,sub_eq_zero,ne_comm]
  have k : p.rev.val ≠ 1 ↔ p.val ≠ 0 := by simp [Prob.rev]
  rw [h,k,and_comm]

lemma regroup (p q r s : Prob) (h : r.val = p.val+(1-p.val)*q.val)
    (k : r.val*s.val=p.val) (x y z : Option A) :
    blend p x (blend q y z) = blend r (blend s x y) z := by
  have first : (r.val ≠ 0 ∧ s.val ≠ 0) ↔ p.val ≠ 0 := by
    rw [← mul_ne_zero_iff,k]
  have sec : (r.val ≠ 0 ∧ s.val ≠ 1) ↔ (p.val ≠ 1 ∧ q.val ≠ 0) := by
    have e : r.val*(1-s.val)=(1-p.val)*q.val := by
      rw [mul_sub,mul_one,k,h]; ring
    have u (w : ℝ) : w ≠ 1 ↔ 1-w ≠ 0 := by simp [sub_eq_zero,ne_comm]
    rw [u s.val,u p.val,←mul_ne_zero_iff,←mul_ne_zero_iff,e]
  have last : r.val ≠ 1 ↔ (p.val ≠ 1 ∧ q.val ≠ 1) := by
    have e : 1-r.val=(1-p.val)*(1-q.val) := by rw [h]; ring
    have u (w : ℝ) : w ≠ 1 ↔ 1-w ≠ 0 := by simp [sub_eq_zero,ne_comm]
    rw [u r.val,u p.val,u q.val,←mul_ne_zero_iff,e]
  apply ext
  intro a
  simp only [atomic,imp_and,← and_imp]
  rw [first,sec,last,and_assoc]

variable [AddCancelCommMonoid A]
def prod : Option A → Option A → Option A
  | some x, some y => some (x+y)
  | _, _ => none

lemma equiv (x y : Option A) : prod x y = prod y x := by
  cases x <;> cases y <;> simp [prod,add_comm]

lemma shift (a : A) (x y : Option A) :
    prod (some a) x = prod (some a) y ↔ x=y := by
  cases x <;> cases y <;> simp [prod]

lemma distribute (p : Prob) (x y z : Option A) :
    prod x (blend p y z) = blend p (prod x y) (prod x z) := by
  cases x with
  | none => simp [prod,blend]
  | some a =>
    by_cases h : p.val = 0
    · simp [blend,h]
    by_cases e : p.val = 1
    · simp [blend,e]
    by_cases b : y=z
    · simp [blend,h,e,b]
    · simp only [blend,if_neg h,if_neg e,if_neg b,shift]
      rfl

noncomputable def model (A : Type) [AddCancelCommMonoid A] : CM (Option A) where
  one := some 0
  mul := prod
  avg := blend
  idL x := by cases x <;> simp [prod]
  idR x := by cases x <;> simp [prod]
  assoc x y z := by cases x <;> cases y <;> cases z <;> simp [prod,add_assoc]
  zero x y := by simp [blend,Prob.zero]
  idem p x := by simp [blend]
  symm := swap
  bary := regroup
  left := distribute
  right p x y z := by rw [equiv _ z,distribute,equiv z x,equiv z y]

#print axioms model
end PFAExample.Flat
