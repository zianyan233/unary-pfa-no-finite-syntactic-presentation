import LawMonoid

/-! Syntacticity in the distribution form of Definition 3.20. The
factorization is an equality at every distribution, not only words. -/
namespace PFAExample
variable {A : Type} {M : CM A} {h : Law → A} {L : ℕ → ℝ}

/-- An onto affine monoid map from finite probability laws recognizing
the language on point masses. -/
def LawRecognizer (L : ℕ → ℝ) (M : CM A) (h : Law → A) :=
  Function.Surjective h ∧ Morph Law.model M h ∧
    ∃ f : A → ℝ, Affine M f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ n : ℕ, f (h (Law.dirac n)) = L n

def LawSyntactic (L : ℕ → ℝ) (M : CM A) (h : Law → A) :=
  LawRecognizer L M h ∧
    ∀ (B : Type) (N : CM B) (k : Law → B), LawRecognizer L N k →
      ∃ f : B → A, Morph N M f ∧ ∀ μ : Law, f (k μ) = h μ

lemma LawRecognizer.generates (d : LawRecognizer L M h) :
    Function.Surjective (ev M (h (Law.dirac 1))) := by
  intro x
  obtain ⟨μ,rfl⟩ := d.1 x
  obtain ⟨u,rfl⟩ := Law.generates μ
  exact ⟨u,(ev_map d.2.1 _ _).symm⟩

lemma LawRecognizer.recognizes (d : LawRecognizer L M h) :
    Recognizes L M (h (Law.dirac 1)) := by
  obtain ⟨_,hm,f,hf,b,w⟩ := d
  refine ⟨f,hf,b,fun n => ?_⟩
  rw [←ev_map hm,Law.lengths,w]

theorem syntactic_law (d : LawRecognizer L M h)
    (syn : Syntactic L M (h (Law.dirac 1))) : LawSyntactic L M h := by
  refine ⟨d,?_⟩
  intro B N k dk
  obtain ⟨f,hf,g⟩ := syn.2.2 B N (k (Law.dirac 1)) dk.generates dk.recognizes
  refine ⟨f,hf,fun μ => ?_⟩
  obtain ⟨u,rfl⟩ := Law.generates μ
  rw [ev_map dk.2.1,ev_map hf,g,ev_map d.2.1]

theorem projection_recognizes : LawRecognizer witness.lang Hull.model Law.projection := by
  refine ⟨Law.surjective,Law.morph,?_⟩
  obtain ⟨f,hf,b,w⟩ := Hull.syntactic.2.1
  refine ⟨f,hf,b,fun n => ?_⟩
  rw [←Law.lengths,Law.projects,w]

theorem projection_syntactic : LawSyntactic witness.lang Hull.model Law.projection := by
  apply syntactic_law projection_recognizes
  rw [Law.distinguished]
  exact Hull.syntactic

theorem law_not_presentable (d : LawSyntactic witness.lang M h) : ¬FinPres M := by
  obtain ⟨f,hf,e⟩ := d.2 Hull Hull.model Law.projection projection_recognizes
  apply not_presentable (a := h (Law.dirac 1))
  refine universal d.1.generates d.1.recognizes (fun u v eq => ?_)
  rw [computes] at eq
  have l := (Hull.ctx u v).mpr eq
  have g : f Hull.generator = h (Law.dirac 1) := by
    rw [←Law.distinguished,e]
  have b := congrArg f l
  rw [ev_map hf,ev_map hf,g] at b
  exact b

/-- A PFA, an explicit syntactic object in terms of normalized finite
distributions, and nonpresentability of every such syntactic object. -/
theorem answer :
    ∃ P : PFA 3, P.lang = target ∧ LawSyntactic P.lang Hull.model Law.projection ∧
      ∀ (B : Type) (N : CM B) (k : Law → B), LawSyntactic P.lang N k → ¬FinPres N :=
  ⟨witness,computes,projection_syntactic,fun _ _ _ d => law_not_presentable d⟩

#print axioms syntactic_law
#print axioms projection_syntactic
#print axioms law_not_presentable
#print axioms answer
end PFAExample
