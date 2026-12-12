import Moments
import Approx
import Mathlib.Tactic.FieldSimp

/-! The crossing-diagonal equation true on the parabola but false in the
chosen finite flat cyclic convex monoid. -/
namespace PFAExample

def word : ℕ → U
  | 0 => .one
  | k+1 => .mul (word k) sym

lemma word_profile (k : ℕ) : profile (word k) = atom k := by
  induction k with
  | zero => rw [word,profile_one]; simp [atom]
  | succ k ih =>
    change pair.mul (profile (word k)) (atom 1) = atom (k+1)
    rw [ih, atom_mul]

lemma word_read (n k : ℕ) : read n (word k) = some ((k : ℕ) : ZMod n) := by
  induction k with
  | zero => change some (0 : ZMod n) = _; simp
  | succ k ih =>
    change Flat.prod (read n (word k)) (some (1:ZMod n)) = _
    rw [ih]
    simp [Flat.prod]

lemma strict_weights {q : ℝ} (hq : 0 < q) (hu : q ≤ 1/4) :
    ∃ a b : Prob, (0<a.val ∧ a.val<1) ∧ (0<b.val ∧ b.val<1) ∧
    a.val=q*(1-2*q)/(2*(1-q^2)) ∧ b.val=q*(2-q)/(1-q^2) := by
  have h : 0 < 1-q^2 := by nlinarith
  have h' : 0 < 2*(1-q^2) := by positivity
  have a := div_pos (mul_pos hq (show 0 < 1-2*q by linarith)) h'
  have b := div_pos (mul_pos hq (show 0 < 2-q by linarith)) h
  have c : q*(1-2*q)/(2*(1-q^2)) < 1 := (div_lt_iff₀ h').mpr (by linarith)
  have d : q*(2-q)/(1-q^2) < 1 := (div_lt_iff₀ h).mpr (by linarith)
  exact ⟨⟨_,a.le,c.le⟩,⟨_,b.le,d.le⟩,⟨a,c⟩,⟨b,d⟩,rfl,rfl⟩

theorem crossing (n : ℕ) (hn : 1<n) :
    ∃ u v : U, profile u=profile v ∧ read n u ≠ read n v := by
  let q := (1/2:ℝ)^n
  have hq : 0<q := by unfold q; positivity
  have hu : q ≤ 1/4 := by
    have h := (pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/2)
      (by norm_num)).antitone (show 2 ≤ n by omega)
    norm_num at h
    exact h
  obtain ⟨a,b,ha,hb,ea,eb⟩ := strict_weights hq hu
  refine ⟨.avg a (word 0) (word n), .avg b (word 1) (word (n+1)),?_,?_⟩
  · have pd : 1-q^2 ≠ 0 := by nlinarith
    have e0 : atom 0 = (1,1) := by simp [atom]
    have e1 : atom 1 = (1/2,1/4) := by simp [atom]
    have en : atom n = (q,q^2) := Prod.ext rfl (atom_sq _).symm
    have es : atom (n+1) = (q/2,q^2/4) := by
      rw [←atom_mul,en,e1]
      apply Prod.ext <;> simp only [pair] <;> ring
    rw [profile_avg,profile_avg,word_profile,word_profile,word_profile,word_profile,e0,e1,en,es]
    apply Prod.ext <;> simp only [Prob.avg, ea, eb] <;> field_simp <;> ring
  · change Flat.blend a (read n (word 0)) (read n (word n)) ≠
      Flat.blend b (read n (word 1)) (read n (word (n+1)))
    have : Fact (1<n) := ⟨hn⟩
    simp [word_read,Flat.blend]

#print axioms strict_weights
#print axioms crossing
end PFAExample
