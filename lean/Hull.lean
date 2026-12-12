import Universal

/-! An explicit syntactic model: the generated carrier of moment pairs. -/
namespace PFAExample

lemma expect_prob (u : U) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    0 ≤ expect u f ∧ expect u f ≤ 1 := by
  induction u generalizing f with
  | one => exact hf 0
  | letter _ => exact hf 1
  | mul u v hu hv =>
    exact hu (fun i => expect v (fun j => f (i+j)))
      (fun i => hv _ (fun j => hf (i+j)))
  | avg p u v hu hv =>
    obtain ⟨h,k⟩ := hu f hf
    obtain ⟨i,j⟩ := hv f hf
    have q := sub_nonneg.mpr p.hi
    rw [expect]
    exact ⟨add_nonneg (mul_nonneg p.lo h) (mul_nonneg q i), by
      unfold Prob.avg; linarith only [mul_le_mul_of_nonneg_left k p.lo,
        mul_le_mul_of_nonneg_left j q]⟩

def Hull := {x : ℝ × ℝ // ∃ t : U, profile t=x}

namespace Hull
noncomputable def generator : Hull := ⟨atom 1, sym, rfl⟩
noncomputable def unit : Hull := ⟨pair.one,.one,rfl⟩
noncomputable def mul (x y : Hull) : Hull := ⟨pair.mul x.val y.val,by
  obtain ⟨u,hu⟩ := x.property
  obtain ⟨v,hv⟩ := y.property
  exact ⟨.mul u v, by rw [←hu,←hv]; rfl⟩⟩
noncomputable def mix (p : Prob) (x y : Hull) : Hull := ⟨pair.avg p x.val y.val,by
  obtain ⟨u,hu⟩ := x.property
  obtain ⟨v,hv⟩ := y.property
  exact ⟨.avg p u v, by rw [←hu,←hv]; rfl⟩⟩

noncomputable def model : CM Hull where
  one := unit
  mul := mul
  avg := mix
  idL x := Subtype.ext (pair.idL x.val)
  idR x := Subtype.ext (pair.idR x.val)
  assoc x y z := Subtype.ext (pair.assoc x.val y.val z.val)
  zero x y := Subtype.ext (pair.zero x.val y.val)
  idem p x := Subtype.ext (pair.idem p x.val)
  symm p x y := Subtype.ext (pair.symm p x.val y.val)
  bary p q r s h k x y z := Subtype.ext (pair.bary p q r s h k x.val y.val z.val)
  left p x y z := Subtype.ext (pair.left p x.val y.val z.val)
  right p x y z := Subtype.ext (pair.right p x.val y.val z.val)

lemma proj : Morph model pair (fun x : Hull => x.val) :=
  ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem at_term (t : U) : (ev model generator t).val = profile t :=
  ev_map proj generator t

theorem generates : Function.Surjective (ev model generator) := by
  intro x
  obtain ⟨u,hu⟩ := x.property
  exact ⟨u,Subtype.ext ((at_term u).trans hu)⟩

noncomputable def out (x : Hull) : ℝ := (x.val.1+x.val.2)/2

theorem output (t : U) : out (ev model generator t) = expect t target := by
  have h := context_read t 0 0
  simp only [zero_add,add_zero,pow_zero] at h
  unfold out
  rw [at_term,h]
  ring

theorem recognizes : Recognizes target model generator := by
  refine ⟨out,?_,?_,?_⟩
  · intro p x y
    change (p.avg x.val.1 y.val.1 + p.avg x.val.2 y.val.2)/2 =
      p.avg ((x.val.1+x.val.2)/2) ((y.val.1+y.val.2)/2)
    unfold Prob.avg
    ring
  · intro x
    obtain ⟨u,rfl⟩ := generates x
    rw [output]
    exact expect_prob u target probability
  · intro n
    unfold out
    rw [at_term,word_profile]
    rfl

theorem ctx (u v : U) : ev model generator u=ev model generator v ↔ CtxEq target u v := by
  rw [kernel,←at_term u,←at_term v]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem syntactic : Syntactic witness.lang model generator := by
  rw [computes]
  exact universal generates recognizes (fun u v => (ctx u v).mpr)

#print axioms model
#print axioms recognizes
#print axioms ctx
#print axioms syntactic
end Hull
end PFAExample
