import FiniteLaws

/-! Actual probability laws, with point masses, mixture and independent
convolution, and the canonical morphism to the moment model. -/
namespace PFAExample
def Law := {E : (ℕ → ℝ) → ℝ // Raw.Represents E}
namespace Law

noncomputable def ofTerm (u : U) : Law :=
  ⟨expect u,(Raw.distribution_iff _).mpr ⟨u,rfl⟩⟩

theorem onto : Function.Surjective ofTerm := by
  intro x
  obtain ⟨u,h⟩ := (Raw.distribution_iff x.val).mp x.property
  exact ⟨u,Subtype.ext h⟩

noncomputable def dirac (i : ℕ) : Law :=
  ⟨fun f => f i, (Raw.distribution_iff _).mpr ⟨word i,funext (Raw.word_expect i)⟩⟩

noncomputable def mix (p : Prob) (x y : Law) : Law :=
  ⟨fun f => p.avg (x.val f) (y.val f), by
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    exact (ofTerm (.avg p u v)).property⟩

noncomputable def conv (x y : Law) : Law :=
  ⟨fun f => x.val (fun i => y.val fun j => f (i+j)), by
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    exact (ofTerm (.mul u v)).property⟩

theorem linear (x : Law) (p : Prob) (f g : ℕ → ℝ) :
    x.val (fun k => p.avg (f k) (g k)) = p.avg (x.val f) (x.val g) := by
  obtain ⟨l,h1,h2,e⟩ := x.property
  rw [←e,←e,←e]
  clear e h1 h2
  induction l with
  | nil => simp [Raw.sum,Prob.avg]
  | cons a l ih =>
    obtain ⟨q,i⟩ := a
    rw [Raw.sum,ih,Raw.sum,Raw.sum,Prob.avg,Prob.avg,Prob.avg]
    ring

noncomputable def model : CM Law where
  one := dirac 0
  mul := conv
  avg := mix
  idL x := by apply Subtype.ext; funext f; simp [conv,dirac]
  idR x := by apply Subtype.ext; funext f; simp [conv,dirac]
  assoc x y z := by apply Subtype.ext; funext f; simp [conv,add_assoc]
  zero x y := by apply Subtype.ext; funext f; simp [mix,Prob.zero,Prob.avg]
  idem p x := by apply Subtype.ext; funext f; simp [mix,Prob.avg]; ring
  symm p x y := by apply Subtype.ext; funext f; simp [mix,Prob.avg,Prob.rev]; ring
  bary p q r s h k x y z :=
    Subtype.ext (funext fun f => Prob.rebracket p q r s h k (x.val f) (y.val f) (z.val f))
  left p x y z := by
    apply Subtype.ext
    funext f
    exact linear x p (fun i => y.val fun j => f (i+j)) (fun i => z.val fun j => f (i+j))
  right _ _ _ _ := rfl

lemma represented (u : U) : ev model (dirac 1) u = ofTerm u := by
  induction u with
  | one | letter _ => rfl
  | mul u v hu hv =>
    change conv (ev model (dirac 1) u) (ev model (dirac 1) v) = _
    rw [hu,hv]
    rfl
  | avg p u v hu hv =>
    change mix p (ev model (dirac 1) u) (ev model (dirac 1) v) = _
    rw [hu,hv]
    rfl

lemma generates : Function.Surjective (ev model (dirac 1)) := by
  intro x
  obtain ⟨u,rfl⟩ := onto x
  exact ⟨u,represented u⟩

lemma lengths (k : ℕ) : ev model (dirac 1) (word k) = dirac k := by
  rw [represented]
  exact Subtype.ext (funext (Raw.word_expect k))

lemma mean (u : U) :
    ((ofTerm u).val (fun k => (1/2:ℝ)^k),(ofTerm u).val (fun k => (1/4:ℝ)^k)) =
    profile u := by
  have a := expect_mom u 1 0
  have b := expect_mom u 0 1
  simp only [zero_mul,one_mul,zero_add,add_zero] at a b
  exact Prod.ext a b

noncomputable def projection (x : Law) : Hull :=
  ⟨(x.val (fun k => (1/2:ℝ)^k),x.val (fun k => (1/4:ℝ)^k)),by
    obtain ⟨u,rfl⟩ := onto x
    exact ⟨u,(mean u).symm⟩⟩

theorem projects (u : U) :
    projection (ev model (dirac 1) u) = ev Hull.model Hull.generator u := by
  rw [represented]
  exact Subtype.ext ((mean u).trans (Hull.at_term u).symm)

theorem morph : Morph model Hull.model projection := by
  refine ⟨projects .one,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := generates x
    obtain ⟨v,rfl⟩ := generates y
    rw [projects,projects]
    exact projects (.mul u v)
  · intro p x y
    obtain ⟨u,rfl⟩ := generates x
    obtain ⟨v,rfl⟩ := generates y
    rw [projects,projects]
    exact projects (.avg p u v)

theorem surjective : Function.Surjective projection := by
  intro x
  obtain ⟨u,rfl⟩ := Hull.generates x
  exact ⟨_,projects u⟩

theorem distinguished : projection (dirac 1) = Hull.generator := projects sym

#print axioms model
#print axioms represented
#print axioms morph
#print axioms surjective
end Law
end PFAExample
