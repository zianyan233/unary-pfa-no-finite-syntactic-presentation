import Flat

/-! Flat natural exponents and their eventually exact finite cyclic tests. -/
namespace PFAExample
open scoped Classical

noncomputable def sig := ev (Flat.model ℕ) (some 1)
noncomputable def read (n : ℕ) := ev (Flat.model (ZMod n)) (some 1)
def remap (n : ℕ) : Option ℕ → Option (ZMod n) := Option.map Nat.cast

lemma bounded (x y : Option ℕ) :
    ∃ k, ∀ n > k, (remap n x = remap n y ↔ x=y) := by
  cases x with
  | none =>
    refine ⟨0,?_⟩
    cases y <;> simp [remap]
  | some x =>
    cases y with
    | none => exact ⟨0,by simp [remap]⟩
    | some y =>
      refine ⟨max x y,fun n hn => ?_⟩
      constructor
      · intro h
        have e : (x : ZMod n) = (y : ZMod n) := Option.some.inj h
        have f := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (le_max_left x y) hn),
          ZMod.val_natCast_of_lt (lt_of_le_of_lt (le_max_right x y) hn)] at f
        rw [f]
      · exact fun h => congrArg _ h

lemma map_prod (n : ℕ) (x y : Option ℕ) :
    Flat.prod (remap n x) (remap n y) = remap n (Flat.prod x y) := by
  cases x <;> cases y <;> simp [remap,Flat.prod]

lemma map_blend (p : Prob) (n : ℕ) (x y : Option ℕ)
    (e : remap n x = remap n y ↔ x=y) :
    Flat.blend p (remap n x) (remap n y) = remap n (Flat.blend p x y) := by
  simp only [Flat.blend,e]
  split_ifs <;> rfl

theorem eventual (t : U) : ∃ k, ∀ n > k, read n t = remap n (sig t) := by
  induction t with
  | one =>
    refine ⟨0,fun n _ => ?_⟩
    change some (0 : ZMod n) = some ((0 : ℕ) : ZMod n)
    simp
  | letter x =>
    refine ⟨0,fun n _ => ?_⟩
    change some (1 : ZMod n) = some ((1 : ℕ) : ZMod n)
    simp
  | mul u v hu hv =>
    obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := hv
    refine ⟨max i j,fun n hn => ?_⟩
    change Flat.prod (read n u) (read n v) = remap n (Flat.prod (sig u) (sig v))
    rw [hi n (by omega),hj n (by omega),map_prod]
  | avg p u v hu hv =>
    obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := hv
    obtain ⟨k,hk⟩ := bounded (sig u) (sig v)
    refine ⟨max i (max j k),fun n hn => ?_⟩
    change Flat.blend p (read n u) (read n v) = remap n (Flat.blend p (sig u) (sig v))
    rw [hi n (by omega),hj n (by omega),map_blend p n _ _ (hk n (by omega))]

theorem approximate (R : List (Eqn Unit)) (h : Valid (Flat.model ℕ) (some 1) R) :
    ∃ k, ∀ n > k, Valid (Flat.model (ZMod n)) (some 1) R := by
  induction R with
  | nil => exact ⟨0,fun _ _ _ h => by simp at h⟩
  | cons e R ih =>
    obtain ⟨k,hk⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨i,hi⟩ := eventual e.1
    obtain ⟨j,hj⟩ := eventual e.2
    refine ⟨max k (max i j),fun n hn t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · change read n t.1 = read n t.2
      have eq : sig t.1 = sig t.2 := h t List.mem_cons_self
      rw [hi n (by omega),hj n (by omega),eq]
    · exact hk n (by omega) t ht

#print axioms eventual
#print axioms approximate
end PFAExample
