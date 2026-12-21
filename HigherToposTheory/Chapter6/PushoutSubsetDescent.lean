module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Descent of subsets along a pushout of sets

HTT Fact 6.4.4.1 (April 2017, p. 650). A subset of the pushout is determined
by its restrictions to both sides, and any pair agreeing on the overlap glues.
-/

public section

universe u

namespace HigherToposTheory

open CategoryTheory CategoryTheory.Limits

variable {X Y Z P : Type u}

/-- The fiber product of subset posets over the two inverse-image maps to `Set X`. -/
abbrev PushoutCompatibleSubsets (f : X ⟶ Y) (g : X ⟶ Z) :=
  { pair : Set Y × Set Z // f ⁻¹' pair.1 = g ⁻¹' pair.2 }

variable {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ P} {j : Z ⟶ P}

private def restrictSubsets (w : f ≫ i = g ≫ j) (S : Set P) :
    PushoutCompatibleSubsets f g :=
  ⟨(i ⁻¹' S, j ⁻¹' S), by
    ext x
    change i (f x) ∈ S ↔ j (g x) ∈ S
    exact Iff.of_eq (congrArg (fun a => a ∈ S) (congrArg (fun k : X ⟶ P => k x) w))⟩

private def membershipMap {A : Type u} (S : Set A) : A ⟶ ULift.{u} Prop :=
  ↾fun a => ⟨a ∈ S⟩

private theorem membershipMap_agree (p : PushoutCompatibleSubsets f g) :
    f ≫ membershipMap p.val.1 = g ≫ membershipMap p.val.2 := by
  ext x
  exact Iff.of_eq (congrArg (fun S : Set X => x ∈ S) p.property)

private noncomputable def glueSubsets (h : IsPushout f g i j)
    (p : PushoutCompatibleSubsets f g) : Set P :=
  {x | (h.desc (membershipMap p.val.1) (membershipMap p.val.2) (membershipMap_agree p) x).down}

private theorem restrict_glueSubsets (h : IsPushout f g i j)
    (p : PushoutCompatibleSubsets f g) : restrictSubsets h.w (glueSubsets h p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · ext y
    exact Iff.of_eq <| congrArg (fun k : Y ⟶ ULift.{u} Prop => (k y).down)
      (h.inl_desc (membershipMap p.val.1) (membershipMap p.val.2) (membershipMap_agree p))
  · ext z
    exact Iff.of_eq <| congrArg (fun k : Z ⟶ ULift.{u} Prop => (k z).down)
      (h.inr_desc (membershipMap p.val.1) (membershipMap p.val.2) (membershipMap_agree p))

private theorem restrictSubsets_le_iff (h : IsPushout f g i j) {S T : Set P} :
    restrictSubsets h.w S ≤ restrictSubsets h.w T ↔ S ≤ T := by
  constructor
  · intro hST p hp
    rcases Types.eq_or_eq_of_isPushout h p with ⟨y, rfl⟩ | ⟨z, rfl⟩
    · exact hST.1 hp
    · exact hST.2 hp
  · intro hST
    exact ⟨fun _ hy => hST hy, fun _ hz => hST hz⟩

/-- **HTT Fact 6.4.4.1.** In any pushout of sets, inverse image along the two
original pushout legs is an order isomorphism onto the compatible pairs.
Its inverse glues the membership predicates using that pushout square. -/
noncomputable def pushoutSubsetsOrderIso (h : IsPushout f g i j) :
    Set P ≃o PushoutCompatibleSubsets f g where
  toFun := restrictSubsets h.w
  invFun := glueSubsets h
  left_inv S := by
    have hEq := restrict_glueSubsets h (restrictSubsets h.w S)
    exact le_antisymm ((restrictSubsets_le_iff h).mp hEq.le)
      ((restrictSubsets_le_iff h).mp hEq.ge)
  right_inv := restrict_glueSubsets h
  map_rel_iff' := restrictSubsets_le_iff h

@[simp]
theorem pushoutSubsetsOrderIso_fst (h : IsPushout f g i j) (S : Set P) :
    (pushoutSubsetsOrderIso h S).val.1 = i ⁻¹' S := by
  unfold pushoutSubsetsOrderIso restrictSubsets
  rfl

@[simp]
theorem pushoutSubsetsOrderIso_snd (h : IsPushout f g i j) (S : Set P) :
    (pushoutSubsetsOrderIso h S).val.2 = j ⁻¹' S := by
  unfold pushoutSubsetsOrderIso restrictSubsets
  rfl

@[simp]
theorem preimage_pushoutSubsetsOrderIso_symm_inl (h : IsPushout f g i j)
    (p : PushoutCompatibleSubsets f g) :
    i ⁻¹' (pushoutSubsetsOrderIso h).symm p = p.val.1 := by
  simpa only [pushoutSubsetsOrderIso_fst] using
    congrArg (fun q : PushoutCompatibleSubsets f g => q.val.1)
      ((pushoutSubsetsOrderIso h).apply_symm_apply p)

@[simp]
theorem preimage_pushoutSubsetsOrderIso_symm_inr (h : IsPushout f g i j)
    (p : PushoutCompatibleSubsets f g) :
    j ⁻¹' (pushoutSubsetsOrderIso h).symm p = p.val.2 := by
  simpa only [pushoutSubsetsOrderIso_snd] using
    congrArg (fun q : PushoutCompatibleSubsets f g => q.val.2)
      ((pushoutSubsetsOrderIso h).apply_symm_apply p)

/-- Via the ranges of the injections representing subsets, the two components
of the order isomorphism are the actual slice pullbacks in the source. -/
theorem pushoutSubsetsOrderIso_range (h : IsPushout f g i j)
    {A B T : Type u} {m : T ⟶ P} {a : A ⟶ Y} {a' : A ⟶ T}
    {b : B ⟶ Z} {b' : B ⟶ T} (ha : IsPullback a a' i m) (hb : IsPullback b b' j m) :
    (pushoutSubsetsOrderIso h (Set.range m)).val = (Set.range a, Set.range b) := by
  apply Prod.ext
  · rw [pushoutSubsetsOrderIso_fst, Types.range_fst_of_isPullback ha]
  · rw [pushoutSubsetsOrderIso_snd, Types.range_fst_of_isPullback hb]

end HigherToposTheory
