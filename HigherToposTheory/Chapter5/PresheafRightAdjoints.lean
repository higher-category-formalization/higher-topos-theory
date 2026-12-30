module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.PresheafSlices

import HigherToposTheory.Chapter5.RightFibrationColimits
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.PresheafOvercategoryEquivalence
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.PointedGroupObjects
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter5.FixedShapeTowerColimits

/-!
# Right adjoints of colimit-preserving functors from presheaves

Let `A` be a small quasicategory and let `T : 𝒫(A) ⟶ D` preserve small colimits. For an object `y`
of `D`, the fibre product `𝒫(A) ×_D D_{/y}` is again an ∞-category of presheaves
(`exists_presheafEquivalence_pullback`), provided that its restriction to the representable
presheaves is small. In particular, it has a final object, so that `T` has a right adjoint
(`exists_rightAdjoint_of_presheaves`). This is the case of a presheaf ∞-category in the source of
[HTT Corollary 5.5.2.9(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484).

The smallness condition holds if `D` embeds into an ∞-category of presheaves
(`small_relativeLink_of_mono` and `small_relativeLink_presheaves`).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits ambientLift
  yoneda)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.FullInclusionKanExtension (linkMapFromCone linkMapFromCone_projection
  linkMapFromCone_evaluation linkMap_ext)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

/-- For a functor from a small simplicial set to presheaves on a small simplicial set, the
comma categories over single presheaves are small in each degree. -/
theorem small_relativeLink_printedPresheaves (A B : SSet.{u})
    (J : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ printedPresheaves B)
    (X : (printedPresheaves B) _⦋0⦌) :
    FunctorToTypes.Small.{u} (relativeLink J (SSet.const X : Δ[0] ⟶ _)) := by
  rintro ⟨⟨n⟩⟩
  let U := (SSet.uliftFunctor.{u + 1, u}).obj A
  let X₀ : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves B := SSet.const X
  let K := relativeLink J X₀
  let Q := (Δ[n] : SSet.{u + 1})
  let F (b : U _⦋n⦌) := {c : simplicialRightCone Q ⟶ printedPresheaves B //
    simplicialRightConeDiagram.app Q ≫ c = SSet.yonedaEquiv.symm b ≫ J ∧
    simplicialRightConePoint.app Q ≫ c = X₀}
  let : Small.{u} (U _⦋n⦌) :=
    small_of_injective (ULift.down_injective : Function.Injective
      (ULift.down : ULift.{u + 1} (A _⦋n⦌) → A _⦋n⦌))
  let (b : U _⦋n⦌) : Small.{u} (F b) :=
    small_fixed_presheaf_cones B X n (SSet.yonedaEquiv.symm b ≫ J)
  let encode (z : K _⦋n⦌) : Σ b, F b := by
    let az : Q ⟶ K := SSet.yonedaEquiv.symm z
    refine ⟨(linkProjection J X₀).app (op ⦋n⦌) z,
      simplicialJoinBifunctor.map (az ×ₘ 𝟙 Δ[0]) ≫ linkEvaluation J X₀, ?_, ?_⟩
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (simplicialJoinInl_naturality az (𝟙 Δ[0]))).trans ?_)
      rw [Category.assoc, linkEvaluation_inl, ← Category.assoc, SSet.yonedaEquiv_symm_comp]
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (simplicialJoinInr_naturality az (𝟙 Δ[0]))).trans ?_)
      rw [Category.assoc, linkEvaluation_inr, Category.id_comp]
  apply small_of_injective (f := encode)
  intro z z' h
  have h₀ : (encode z).1 = (encode z').1 := congrArg Sigma.fst h
  have h₁ : (encode z).2.val = (encode z').2.val :=
    congrArg (fun p : Σ b, F b ↦ p.2.val) h
  apply SSet.yonedaEquiv.symm.injective
  apply linkMap_ext
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg _ h₀
  · exact h₁

/-- The same smallness in a common ambient universe. -/
theorem small_relativeLink_presheaves (A B : SSet.{u})
    (J : ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶
      PresheafAmbient.presheaves.{u, w} B)
    (X : (PresheafAmbient.presheaves.{u, w} B) _⦋0⦌) :
    FunctorToTypes.Small.{u} (relativeLink J (SSet.const X : Δ[0] ⟶ _)) := by
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, w}
  obtain ⟨J, rfl⟩ : ∃ J₀, J = ambientLift.{u, w}.map J₀ := ⟨ff.preimage J, (ff.map_preimage J).symm⟩
  obtain ⟨X, rfl⟩ := ULift.up_surjective X
  let := small_relativeLink_printedPresheaves A B J X
  let := IndAmbient.small_lift.{u + 1, w, u} (relativeLink J (SSet.const X : Δ[0] ⟶ _))
  let := IndAmbient.isIso_liftComma.{u + 1, w} J X
  intro d
  exact small_of_injective
    (((asIso (IndAmbient.liftComma.{u + 1, w} J X)).app d).symm.toEquiv.injective)

/-- Smallness of the comma categories of a functor can be tested after a monomorphism of the
target, for instance after the inclusion of a full subcategory. -/
theorem small_relativeLink_of_mono {A B C : SSet.{v}} (J : A ⟶ B) (i : B ⟶ C) [Mono i]
    (y : B _⦋0⦌)
    (h : FunctorToTypes.Small.{u}
      (relativeLink (J ≫ i) (SSet.const (i.app (op ⦋0⦌) y) : Δ[0] ⟶ _))) :
    FunctorToTypes.Small.{u} (relativeLink J (SSet.const y : Δ[0] ⟶ _)) := by
  let m : relativeLink J (SSet.const y : Δ[0] ⟶ _) ⟶
      relativeLink (J ≫ i) (SSet.const (i.app (op ⦋0⦌) y) : Δ[0] ⟶ _) :=
    linkMapFromCone (linkProjection _ _) (linkEvaluation J _ ≫ i)
      (by rw [← Category.assoc, linkEvaluation_inl, Category.assoc])
      (by rw [← Category.assoc, linkEvaluation_inr, SSet.const_comp])
  have : Mono m := ⟨fun a b hab ↦ by
    apply linkMap_ext
    · have h := congrArg (· ≫ linkProjection _ _) hab
      simpa only [Category.assoc, m, linkMapFromCone_projection] using h
    · have h := congrArg
        (fun z ↦ simplicialJoinBifunctor.map (z ×ₘ 𝟙 Δ[0]) ≫ linkEvaluation _ _) hab
      have hs {Z : SSet.{v}} (z : Z ⟶ relativeLink J (SSet.const y : Δ[0] ⟶ _)) :
          simplicialJoinBifunctor.map ((z ≫ m) ×ₘ 𝟙 Δ[0]) ≫ linkEvaluation _ _ =
          (simplicialJoinBifunctor.map (z ×ₘ 𝟙 Δ[0]) ≫ linkEvaluation J _) ≫ i := by
        rw [show (z ≫ m) ×ₘ 𝟙 (Δ[0] : SSet.{v}) = (z ×ₘ 𝟙 Δ[0]) ≫ (m ×ₘ 𝟙 Δ[0]) by
          rw [prod_comp, Category.comp_id], Functor.map_comp, Category.assoc,
          linkMapFromCone_evaluation, Category.assoc]
      exact (cancel_mono i).1 ((hs a).symm.trans (h.trans (hs b)))⟩
  intro d
  exact small_of_injective ((mono_iff_injective (m.app d)).1 inferInstance)

private def ambientBoundaryIso (n : ℕ) :
    (SSet.uliftFunctor.{w, u}).obj (∂Δ[n] : SSet.{u}) ≅ (∂Δ[n] : SSet.{max u w}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

open LeanFormalizations.Quasicategories in
/-- Final objects are preserved by a change of the ambient universe. -/
theorem isFinal_uliftFunctor {X : SSet.{u}} {x : X _⦋0⦌} (h : IsFinal X x) :
    IsFinal ((SSet.uliftFunctor.{w, u}).obj X) (ULift.up x) := by
  intro n f hf
  let L := SSet.uliftFunctor.{w, u}
  let ff := fullyFaithfulSSetULift.{u, w}
  let b := ambientBoundaryIso.{u, w} (n + 1)
  let d := uliftStdIso.{u, w} ⦋n + 1⦌
  let f' := ff.preimage (b.hom ≫ f)
  have hv := congrArg (fun m : L.obj (∂Δ[n + 1] : SSet.{u}) ⟶ L.obj X ↦
    m.app (op ⦋0⦌) (ULift.up (boundaryLastVertex.{u} n))) (ff.map_preimage (b.hom ≫ f))
  change ULift.up (f'.app (op ⦋0⦌) (boundaryLastVertex n)) =
    f.app (op ⦋0⦌) (boundaryLastVertex n) at hv
  rw [hf] at hv
  obtain ⟨g, hg⟩ := h n f' (ULift.up.inj hv)
  refine ⟨d.inv ≫ L.map g, ?_⟩
  apply (cancel_epi b.hom).1
  have hi : b.hom ≫ (boundary (n + 1)).ι = L.map (boundary (n + 1)).ι ≫ d.hom := rfl
  rw [← Category.assoc, hi, Category.assoc, d.hom_inv_id_assoc, ← Functor.map_comp, hg]
  exact ff.map_preimage _

/-- The base change of a right fibration which preserves small colimits preserves them too. -/
theorem preservesSmallColimits_pullback_snd {X E D : SSet.{v}} [X.Quasicategory] [E.Quasicategory]
    [D.Quasicategory] {q : E ⟶ D} {f : X ⟶ D} (hq : IsRightFibration q)
    (hE : AdmitsSmallColimits.{u} E) (hqc : PreservesSmallColimits.{u} q)
    (hX : AdmitsSmallColimits.{u} X) (hf : PreservesSmallColimits.{u} f) :
    PreservesSmallColimits.{u} (pullback.snd q f) := by
  intro K _ c hc
  have := hq.innerFibration
  have : InnerFibration (pullback.snd q f) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  have := quasicategory_of_innerFibration (pullback.snd q f)
  obtain ⟨c₀, h₀, hc₀, hc₀'⟩ := exists_isColimitDiagram_pullback (K := K) hq hE (@hqc) hX (@hf)
    (simplicialRightConeDiagram.app K ≫ c)
  exact isColimitDiagram_map_of_shared_colimit _ _ c₀ c h₀ rfl hc₀ hc hc₀'

/-- **Slices of the target of a functor out of presheaves.** Let `T : 𝒫(A) ⟶ D` preserve small
colimits, where `A` is a small quasicategory and `D` has small colimits, and let `y` be an object of
`D`. If the comma category of the representable presheaves over `y` is small, then the fibre product
`𝒫(A) ×_D D_{/y}` is again equivalent to an ∞-category of presheaves on a small quasicategory. -/
theorem exists_presheafEquivalence_pullback (A : SSet.{u}) [A.Quasicategory]
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] (hD : AdmitsSmallColimits.{u} D)
    {T : PresheafAmbient.presheaves.{u, w} A ⟶ D} (hT : PreservesSmallColimits.{u} T) (y : D _⦋0⦌)
    [FunctorToTypes.Small.{u} (relativeLink (yoneda.{u, w} A ≫ T) (SSet.const y : Δ[0] ⟶ _))] :
    ∃ (S : SSet.{u}) (_ : S.Quasicategory)
      (F : PresheafAmbient.presheaves.{u, w} S ⟶
        pullback (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)) T),
      PreservesSmallColimits.{u} F ∧ categoricalEquivalences F := by
  let y₀ : (Δ[0] : SSet.{max (u + 1) w}) ⟶ D := SSet.const y
  let q := simplicialOvercategoryProjection y₀
  have hq : IsRightFibration q := isRightFibration_simplicialOvercategoryProjection y₀
  have := quasicategory_simplicialOvercategory y₀
  have := quasicategory_lifted.{u, w} A
  have hq' : IsRightFibration (pullback.snd q T) := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback q T) ((isRightFibration_iff_rightFibrations _).1 hq))
  have := hq'.innerFibration
  have := quasicategory_of_innerFibration (pullback.snd q T)
  let K := pullback (pullback.snd q T) (yoneda.{u, w} A)
  have : InnerFibration (pullback.snd (pullback.snd q T) (yoneda.{u, w} A)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  have : K.Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (pullback.snd q T) (yoneda.{u, w} A))
  let k : K ≅ relativeLink (yoneda.{u, w} A ≫ T) y₀ := pullbackLeftPullbackSndIso q T _
  have : FunctorToTypes.Small.{u} K := fun d ↦
    small_of_injective ((k.app d).toEquiv.injective)
  obtain ⟨S, _, ⟨i⟩⟩ := exists_smallModel_quasicategory.{u, w} K
  have hDq : AdmitsSmallColimits.{u} (simplicialOvercategory y₀) :=
    admitsSmallColimits_simplicialOvercategory (@hD) y₀
  have hqc : PreservesSmallColimits.{u} q :=
    preservesSmallColimits_simplicialOvercategoryProjection (@hD) y₀
  obtain ⟨F, hF, hF', -⟩ := exists_presheafEquivalence_of_isRightFibration A S hq'
    (admitsSmallColimits_pullback hq (@hDq) (@hqc) (admitsSmallColimits_presheaves A) (@hT))
    (preservesSmallColimits_pullback_snd hq (@hDq) (@hqc) (admitsSmallColimits_presheaves A) (@hT))
    i.hom (categoricalEquivalences.of_isIso i.hom)
  exact ⟨S, inferInstance, F, hF, hF'⟩

/-- **Right adjoints of functors out of presheaves.** Let `T : 𝒫(A) ⟶ D` preserve small colimits,
where `A` is a small quasicategory and `D` has small colimits. If the comma categories of the
representable presheaves over the objects of `D` are small, then `T` has a right adjoint. -/
theorem exists_rightAdjoint_of_presheaves (A : SSet.{u}) [A.Quasicategory]
    {D : SSet.{max (u + 1) w}} [D.Quasicategory] (hD : AdmitsSmallColimits.{u} D)
    {T : PresheafAmbient.presheaves.{u, w} A ⟶ D} (hT : PreservesSmallColimits.{u} T)
    (hsmall : ∀ y : D _⦋0⦌, FunctorToTypes.Small.{u}
      (relativeLink (yoneda.{u, w} A ≫ T) (SSet.const y : Δ[0] ⟶ _))) :
    ∃ G : D ⟶ PresheafAmbient.presheaves.{u, w} A, IsQuasicategoryLeftAdjoint T G := by
  rw [exists_rightAdjoint_iff_pullback_preservesRepresentability,
    preservesRepresentableRightFibrations_iff_pointOvercategories]
  intro y
  have := hsmall y
  let q := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{max (u + 1) w}) ⟶ D)
  have hq' : IsRightFibration (pullback.snd q T) := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback q T) ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)))
  have := hq'.innerFibration
  have := quasicategory_of_innerFibration (pullback.snd q T)
  obtain ⟨S, _, F, -, hF⟩ := exists_presheafEquivalence_pullback A (@hD) (@hT) y
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves S
  exact ⟨hq', _, (isFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hF) (ULift.up t)).2
      (isFinal_uliftFunctor ht)⟩

end

end HigherToposTheory
