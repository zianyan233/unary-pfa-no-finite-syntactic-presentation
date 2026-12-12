import Hull
import Variance

/-! A rational three-state PFA has no finitely presented syntactic
convex monoid. Neither the equations nor the generators are fixed. -/
namespace PFAExample

variable {A : Type} {M : CM A} {a : A}

theorem exact_kernel (h : Syntactic witness.lang M a) (u v : U) :
    ev M a u = ev M a v ↔ profile u = profile v := by
  constructor
  · intro e
    have observed' := observed h.2.1 e
    rw [computes] at observed'
    exact (kernel u v).mp observed'
  · intro e
    obtain ⟨f,hf,hg⟩ := h.2.2 Hull Hull.model Hull.generator Hull.generates Hull.syntactic.2.1
    have b := (Hull.ctx u v).mpr ((kernel u v).mpr e)
    have w := congrArg f b
    rw [ev_map hf,ev_map hf,hg] at w
    exact w

/-- Every finite list of true unary equations has arbitrarily large finite
test models. Every such test with modulus at least two misses an equation. -/
theorem finite_escape (h : Syntactic witness.lang M a) (R : List (Eqn Unit))
    (valid : Valid M a R) :
    ∃ K : ℕ, ∀ n > K, Valid (Flat.model (ZMod n)) (some 1) R ∧
      ∃ u v : U, ev M a u = ev M a v ∧ read n u ≠ read n v := by
  obtain ⟨k,hk⟩ := approximate R (fun e he =>
    preserves e.1 e.2 ((exact_kernel h e.1 e.2).mp (valid e he)))
  refine ⟨max k 1,fun n hn => ⟨hk n (by omega),?_⟩⟩
  obtain ⟨u,v,he,ne⟩ := crossing n (by omega)
  exact ⟨u,v,(exact_kernel h u v).mpr he,ne⟩

theorem not_presentable (h : Syntactic witness.lang M a) : ¬FinPres M := by
  intro fp
  obtain ⟨R,valid,lift⟩ := transfer h.1 fp
  obtain ⟨k,hk⟩ := finite_escape h R valid
  obtain ⟨ok,u,v,e,ne⟩ := hk (k+1) (by omega)
  obtain ⟨f,hf,hg⟩ := lift _ (Flat.model (ZMod (k+1))) (some 1) ok
  have w := congrArg f e
  rw [ev_map hf,ev_map hf,hg] at w
  exact ne w

/-- Explicit existence and failure for every choice of syntactic recognizer. -/
theorem counterexample :
    ∃ P : PFA 3, P.lang = target ∧ Syntactic P.lang Hull.model Hull.generator ∧
      ∀ (B : Type) (N : CM B) (b : B), Syntactic P.lang N b → ¬FinPres N :=
  ⟨witness,computes,Hull.syntactic,fun _ _ _ h => not_presentable h⟩

#print axioms exact_kernel
#print axioms finite_escape
#print axioms not_presentable
#print axioms counterexample
end PFAExample
