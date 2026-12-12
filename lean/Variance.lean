import Moments
import Approx

/-! A coordinate pair determines whether the unary word distribution has
singleton support. Its variance then determines the flat interpretation. -/
namespace PFAExample

def Safe (x : ℝ × ℝ) (s : Option ℕ) : Prop :=
  0 < x.1 ∧ match s with
    | some k => x = atom k
    | none => x.1^2 < x.2

lemma inj_half : Function.Injective (fun k : ℕ => (1/2:ℝ)^k) :=
  (pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/2) (by norm_num)).injective

lemma Safe.nonneg {x s} (h : Safe x s) : x.1^2 ≤ x.2 := by
  cases s with
  | none => exact le_of_lt h.2
  | some k =>
    have e : x = atom k := h.2
    rw [e]
    exact le_of_eq (atom_sq k)

lemma Safe.eq_of_flat {x s} (h : Safe x s) (e : x.1^2=x.2) :
    ∃ k, s = some k ∧ x=atom k := by
  cases s with
  | none => exact False.elim ((lt_irrefl _) (lt_of_lt_of_eq h.2 e.symm))
  | some k => exact ⟨k,rfl,h.2⟩

lemma Safe.determined {x s t} (h : Safe x s) (k : Safe x t) : s=t := by
  by_cases e : x.1^2=x.2
  · obtain ⟨i,rfl,a⟩ := h.eq_of_flat e
    obtain ⟨j,rfl,b⟩ := k.eq_of_flat e
    exact congrArg some (inj_half (congrArg Prod.fst (a.symm.trans b)))
  · have emp {r : Option ℕ} (f : Safe x r) : r=none := by
      cases r with
      | none => rfl
      | some i =>
        have a : x=atom i := f.2
        rw [a] at e
        exact False.elim (e (atom_sq i))
    exact (emp h).trans (emp k).symm

lemma Safe.product {x y s t} (h : Safe x s) (k : Safe y t) :
    Safe (pair.mul x y) (Flat.prod s t) := by
  refine ⟨mul_pos h.1 k.1,?_⟩
  have g : 0 < x.2 := lt_of_lt_of_le (sq_pos_of_pos h.1) h.nonneg
  cases s with
  | none =>
    change (x.1*y.1)^2 < x.2*y.2
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h.2 (sq_pos_of_pos k.1))
      (mul_le_mul_of_nonneg_left k.nonneg g.le)
  | some i =>
    cases t with
    | none =>
      change (x.1*y.1)^2 < x.2*y.2
      rw [mul_pow]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h.nonneg (sq_nonneg _))
        (mul_lt_mul_of_pos_left k.2 g)
    | some j =>
      have a : x=atom i := h.2
      have b : y=atom j := k.2
      rw [a,b]
      exact atom_mul i j

/-- Equality in the variance inequality for a strict mixture forces both
constituents to be atoms with equal first coordinate. -/
lemma rigid (p : Prob) {x y s t} (h : Safe x s) (k : Safe y t)
    (hp : 0 < p.val) (hq : 0 < 1-p.val)
    (e : p.avg x.2 y.2 ≤ (p.avg x.1 y.1)^2) : s=t ∧ x=y := by
  have sum : p.val*(x.2-x.1^2)+(1-p.val)*(y.2-y.1^2)+
      p.val*(1-p.val)*(x.1-y.1)^2 ≤ 0 := by
    rw [show p.val*(x.2-x.1^2)+(1-p.val)*(y.2-y.1^2)+
        p.val*(1-p.val)*(x.1-y.1)^2 = p.avg x.2 y.2 - (p.avg x.1 y.1)^2 by
          unfold Prob.avg; ring]
    exact sub_nonpos.mpr e
  have a := mul_nonneg hp.le (sub_nonneg.mpr h.nonneg)
  have b := mul_nonneg hq.le (sub_nonneg.mpr k.nonneg)
  have c := mul_nonneg (mul_pos hp hq).le (sq_nonneg (x.1-y.1))
  have ex : x.1^2 = x.2 := by
    apply le_antisymm h.nonneg
    by_contra! hg
    have gt := mul_pos hp (sub_pos.mpr hg)
    linarith only [gt,b,c,sum]
  have ey : y.1^2 = y.2 := by
    apply le_antisymm k.nonneg
    by_contra! hg
    have gt := mul_pos hq (sub_pos.mpr hg)
    linarith only [gt,a,c,sum]
  have eq : x.1=y.1 := by
    by_contra hg
    have gt := mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr hg))
    linarith only [gt,a,b,sum]
  obtain ⟨i,rfl,rfl⟩ := h.eq_of_flat ex
  obtain ⟨j,rfl,rfl⟩ := k.eq_of_flat ey
  have eq' : i=j := inj_half eq
  rw [eq']
  exact ⟨rfl,rfl⟩

lemma Safe.mixture (p : Prob) {x y s t} (h : Safe x s) (k : Safe y t) :
    Safe (pair.avg p x y) (Flat.blend p s t) := by
  by_cases a : p.val = 0
  · have eq : pair.avg p x y = y := by simp [pair,Prob.avg,a]
    rw [eq,show Flat.blend p s t = t by simp [Flat.blend,a]]
    exact k
  by_cases b : p.val = 1
  · have eq : pair.avg p x y = x := by simp [pair,Prob.avg,b]
    rw [eq,show Flat.blend p s t = s by simp [Flat.blend,b]]
    exact h
  have hp := lt_of_le_of_ne p.lo (Ne.symm a)
  have hq := sub_pos.mpr (lt_of_le_of_ne p.hi b)
  by_cases e : p.avg x.2 y.2 ≤ (p.avg x.1 y.1)^2
  · obtain ⟨rfl,rfl⟩ := rigid p h k hp hq e
    rw [pair.idem,show Flat.blend p s s = s by simp [Flat.blend]]
    exact h
  have none : Flat.blend p s t = none := by
    by_cases eq : s=t
    · subst t
      cases s with
      | none => simp [Flat.blend]
      | some i =>
        have hx : x=atom i := h.2
        have hy : y=atom i := k.2
        have id (u : ℝ) : p.avg u u = u := by unfold Prob.avg; ring
        rw [hx,hy,id,id] at e
        exact False.elim (e (le_of_eq (atom_sq i).symm))
    · simp [Flat.blend,a,b,eq]
  rw [none]
  exact ⟨add_pos (mul_pos hp h.1) (mul_pos hq k.1),lt_of_not_ge e⟩

theorem profile_safe (u : U) : Safe (profile u) (sig u) := by
  induction u with
  | one =>
    change Safe (1,1) (some 0)
    exact ⟨zero_lt_one,by simp [atom]⟩
  | letter _ => exact ⟨by change 0 < (1/2:ℝ)^1; norm_num,rfl⟩
  | mul _ _ h k => exact h.product k
  | avg p _ _ h k => exact h.mixture p k

theorem preserves (u v : U) (h : profile u = profile v) : sig u = sig v := by
  have s := profile_safe u
  rw [h] at s
  exact s.determined (profile_safe v)

#print axioms rigid
#print axioms preserves
end PFAExample
