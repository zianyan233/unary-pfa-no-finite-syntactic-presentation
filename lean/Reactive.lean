import ConvexTerms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Reactive unary PFAs, with general initial and output distributions.
An input length n represents the unique word of length n. -/
namespace PFAExample

structure PFA (n : ℕ) where
  start : Fin n → ℝ
  step : Fin n → Fin n → ℝ
  final : Fin n → ℝ
  startNonneg : ∀ i, 0 ≤ start i
  startSum : ∑ i, start i = 1
  stepNonneg : ∀ i j, 0 ≤ step i j
  stepSum : ∀ i, ∑ j, step i j = 1
  output : ∀ i, 0 ≤ final i ∧ final i ≤ 1

namespace PFA
variable {n : ℕ}
noncomputable def run (P : PFA n) : ℕ → Fin n → ℝ
  | 0 => P.final
  | k+1 => fun i => ∑ j, P.step i j * P.run k j

noncomputable def lang (P : PFA n) (k : ℕ) := ∑ i, P.start i * P.run k i
end PFA

noncomputable def init (i : Fin 3) : ℝ := if i.val=2 then 0 else 1/2
noncomputable def transition (i j : Fin 3) : ℝ :=
  if i.val=0 then (if j.val=1 then 0 else 1/2)
  else if i.val=1 then (if j.val=0 then 0 else if j.val=1 then 1/4 else 3/4)
  else if j.val=2 then 1 else 0

noncomputable def witness : PFA 3 where
  start := init
  step := transition
  final i := if i.val=2 then 0 else 1
  startNonneg i := by fin_cases i <;> norm_num [init]
  startSum := by norm_num [Fin.sum_univ_succ,init]
  stepNonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [transition]
  stepSum i := by
    simp only [Fin.sum_univ_succ]
    fin_cases i <;> norm_num [transition]
  output i := by fin_cases i <;> norm_num

theorem survival (k : ℕ) :
    witness.run k 0 = (1/2 : ℝ)^k ∧ witness.run k 1 = (1/4 : ℝ)^k ∧ witness.run k 2 = 0 := by
  induction k with
  | zero => norm_num [PFA.run,witness]
  | succ k ih =>
    have f (i : Fin 3) : witness.run (k+1) i =
        transition i 0 * witness.run k 0 + (transition i 1 * witness.run k 1 +
          (transition i 2 * witness.run k 2 + 0)) := by
      rw [PFA.run]
      simp [Fin.sum_univ_succ]
      rfl
    rw [f,f,f,ih.1,ih.2.1,ih.2.2,pow_succ,pow_succ]
    norm_num [transition]
    constructor <;> ring

noncomputable def target (k : ℕ) := ((1/2:ℝ)^k+(1/4:ℝ)^k)/2

theorem computes : witness.lang = target := by
  funext n
  have s : witness.lang n =
      init 0 * witness.run n 0 + (init 1 * witness.run n 1 + (init 2 * witness.run n 2 + 0)) := by
    unfold PFA.lang
    simp [Fin.sum_univ_succ]
    rfl
  obtain ⟨h,k,u⟩ := survival n
  rw [s,h,k,u]
  norm_num [init,target]
  ring

theorem probability (n : ℕ) : 0 ≤ target n ∧ target n ≤ 1 := by
  have a : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have b : (1/4:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold target
  constructor
  · positivity
  · linarith

#print axioms witness
#print axioms computes
#print axioms probability
end PFAExample
