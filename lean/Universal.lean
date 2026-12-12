import Crossing

/-! Recognition and syntactic universal property in generators-and-terms
form. All lengths are natural numbers because the alphabet is unary. -/
namespace PFAExample
variable {A B : Type}

def Affine (M : CM A) (f : A → ℝ) :=
  ∀ (p : Prob) (x y : A), f (M.avg p x y) = p.avg (f x) (f y)

def Recognizes (L : ℕ → ℝ) (M : CM A) (a : A) :=
  ∃ f : A → ℝ, Affine M f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    ∀ n : ℕ, f (ev M a (word n)) = L n

/-- The universal mapping property against all surjective recognizers.
Stating factorization on the generator suffices by induction on terms. -/
def Syntactic (L : ℕ → ℝ) (M : CM A) (a : A) :=
  Function.Surjective (ev M a) ∧ Recognizes L M a ∧
    ∀ (B : Type) (N : CM B) (b : B), Function.Surjective (ev N b) →
      Recognizes L N b → ∃ f : B → A, Morph N M f ∧ f b = a

lemma word_mul (M : CM A) (a : A) (i j : ℕ) :
    M.mul (ev M a (word i)) (ev M a (word j)) = ev M a (word (i+j)) := by
  induction j with
  | zero => exact M.idR _
  | succ j ih =>
    change M.mul (ev M a (word i)) (M.mul (ev M a (word j)) a) =
      M.mul (ev M a (word (i+j))) a
    rw [←M.assoc,ih]

theorem expect_affine {M : CM A} {f : A → ℝ} (hf : Affine M f)
    (a : A) (u : U) (x y : A) :
    f (M.mul x (M.mul (ev M a u) y)) =
      expect u (fun i => f (M.mul x (M.mul (ev M a (word i)) y))) := by
  induction u generalizing x y with
  | one => rfl
  | letter i =>
    rw [expect]
    change f (M.mul x (M.mul a y)) = f (M.mul x (M.mul (M.mul M.one a) y))
    rw [M.idL]
  | avg p u v hu hv =>
    rw [expect]
    change f (M.mul x (M.mul (M.avg p (ev M a u) (ev M a v)) y)) = _
    rw [M.right,M.left,hf,hu,hv]
  | mul u v hu hv =>
    rw [expect]
    change f (M.mul x (M.mul (M.mul (ev M a u) (ev M a v)) y)) = _
    rw [M.assoc (ev M a u),hu]
    apply congrArg (expect u)
    funext i
    rw [←M.assoc,hv]
    apply congrArg (expect v)
    funext j
    rw [M.assoc,←M.assoc (ev M a (word i)),word_mul]

theorem observed {M : CM A} {a : A} {L : ℕ → ℝ} (h : Recognizes L M a)
    {u v : U} (eq : ev M a u = ev M a v) : CtxEq L u v := by
  obtain ⟨f,hf,_,hw⟩ := h
  intro i j
  have e (t : U) :
      f (M.mul (ev M a (word i)) (M.mul (ev M a t) (ev M a (word j)))) =
        expect t (fun n => L (i+n+j)) := by
    rw [expect_affine hf]
    apply congrArg (expect t)
    funext n
    rw [←M.assoc,word_mul,word_mul,hw]
  rw [←e u,←e v,eq]

theorem factor {M : CM A} {a : A} {N : CM B} {b : B}
    (sur : Function.Surjective (ev M a))
    (k : ∀ u v : U, ev M a u = ev M a v → ev N b u = ev N b v) :
    ∃ f : A → B, Morph M N f ∧ f a = b := by
  choose t ht using (fun x : A => sur x)
  let f := fun x => ev N b (t x)
  have sound (u : U) : f (ev M a u) = ev N b u := k _ _ (ht _)
  refine ⟨f,?_,sound sym⟩
  refine ⟨sound .one,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := sur x
    obtain ⟨v,rfl⟩ := sur y
    rw [sound,sound]
    exact sound (.mul u v)
  · intro p x y
    obtain ⟨u,rfl⟩ := sur x
    obtain ⟨v,rfl⟩ := sur y
    rw [sound,sound]
    exact sound (.avg p u v)

theorem universal {M : CM A} {a : A} {L : ℕ → ℝ}
    (gen : Function.Surjective (ev M a)) (h : Recognizes L M a)
    (exactness : ∀ u v : U, CtxEq L u v → ev M a u = ev M a v) : Syntactic L M a := by
  refine ⟨gen,h,fun _ _ _ onto ok => ?_⟩
  exact factor onto fun u v e => exactness u v (observed ok e)

#print axioms word_mul
#print axioms expect_affine
#print axioms observed
#print axioms factor
#print axioms universal
end PFAExample
