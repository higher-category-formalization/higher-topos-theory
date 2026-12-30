module

import HigherToposTheory.Chapter5.DiagramLinks
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter5.UniversalArrowFamilyConeComparison
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
import HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleOverEdge
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion

/-! Universal arrows over the walking arrow. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.DiagramSliceAdjunction
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal leftJoinExtensions
  leftJoinExtensionsProjection overcategoryConeDiagram)
open scoped Simplicial

namespace Examples.DiagramLinks

/-- The family lies over the whole walking arrow, including its nonidentity edge. -/
theorem exists_universalArrowFamily_walkingArrow :
    let I : SSet.{0} := Δ[1]
    ∃ k : I ⟶ arrowsFrom (𝟙 I), k ≫ arrowsFromTarget (𝟙 I) = 𝟙 I ∧
      (∀ a : I _⦋0⦌, IsFiberFinal (arrowsFromTarget (𝟙 I)) (k.app (op ⦋0⦌) a)) ∧
      ∀ a : I _⦋0⦌, Nonempty (HomotopyCategory.mk
        ((k ≫ pullback.snd (arrowEndpoint I 0) (𝟙 I)).app (op ⦋0⦌) a) ≅ HomotopyCategory.mk a) := by
  let I : SSet.{0} := Δ[1]
  let : I.Quasicategory := quasicategory_stdSimplex 1
  have hFinal (a : I _⦋0⦌) :
      ∃ z : (relativeLink (𝟙 I) (SSet.const a : Δ[0] ⟶ I)) _⦋0⦌,
        (linkProjection (𝟙 I) (SSet.const a)).app (op ⦋0⦌) z = a ∧
        LeanFormalizations.Quasicategories.IsFinal _ z := by
    let y : (Δ[0] : SSet.{0}) ⟶ I := SSet.const a
    let p := simplicialOvercategoryProjection y
    let e := asIso (pullback.fst p (𝟙 I))
    let z := overcategoryVertex (Edge.id a)
    refine ⟨e.inv.app (op ⦋0⦌) z, ?_, (isFinal_overcategoryVertex_id a).map_iso e.symm⟩
    have hproj : (e.inv ≫ pullback.snd p (𝟙 I)) = p := by
      rw [← Category.comp_id (pullback.snd p (𝟙 I)), ← pullback.condition, ← Category.assoc]
      change (e.inv ≫ e.hom) ≫ p = p
      rw [e.inv_hom_id, Category.id_comp]
    change (e.inv ≫ pullback.snd p (𝟙 I)).app (op ⦋0⦌) z = a
    rw [hproj]
    exact simplicialOvercategoryProjection_overcategoryVertex (Edge.id a)
  obtain ⟨k, hk, hu⟩ := exists_arrowFamily_of_finalRelativeLinks (𝟙 I) (𝟙 I) (fun a ↦ by
    obtain ⟨z, _, h⟩ := hFinal a
    exact ⟨z, h⟩)
  refine ⟨k, hk, hu, fun a ↦ ?_⟩
  have ht : (arrowsFromTarget (𝟙 I)).app (op ⦋0⦌) (k.app (op ⦋0⦌) a) = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hk (op ⦋0⦌)) a
  obtain ⟨z, hz, h⟩ := hFinal a
  obtain ⟨e⟩ := nonempty_iso_arrowSource_of_finalRelativeLink (𝟙 I) ht (hu a) h
  exact ⟨e ≪≫ eqToIso (congrArg HomotopyCategory.mk hz)⟩

/-- Both stages of the universal family over the walking arrow have final thin
comma vertices mapping to the actual selected arrows. -/
theorem exists_thinFinalArrowFamily_walkingArrow :
    let I : SSet.{0} := Δ[1]
    ∃ k : I ⟶ arrowsFrom (𝟙 I),
      k ≫ arrowsFromTarget (𝟙 I) = 𝟙 I ∧
      ∀ (a : I _⦋0⦌)
        (h : (arrowsFromTarget (𝟙 I)).app (op ⦋0⦌) (k.app (op ⦋0⦌) a) = a),
        ∃ z : (relativeLink (𝟙 I) (SSet.const a : Δ[0] ⟶ I)) _⦋0⦌, IsFinal _ z ∧
          (relativeLinkToArrowsFromFiber (𝟙 I) (SSet.const a)).app (op ⦋0⦌) z =
            strictFiberVertex (arrowsFromTarget (𝟙 I)) (k.app (op ⦋0⦌) a) h := by
  intro I
  let : I.Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨k, hk, hf, _⟩ := exists_universalArrowFamily_walkingArrow
  refine ⟨k, hk, fun a h ↦ exists_finalRelativeLink_preimage (𝟙 I) a ?_ _ h (hf a)⟩
  let P (b : (Δ[0] : SSet.{0}) ⟶ I) :=
    Function.Surjective ((overcategoryToFixedTargetArrowFiber b).app (op ⦋0⦌))
  exact (congrArg P (SSet.yonedaEquiv_symm_zero a)).mp
    (overcategoryToFixedTargetArrowFiber_surjective_vertices a)

private abbrev I : SSet.{0} := Δ[1]

private abbrev point (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- The selected final comma vertices at both endpoints give charts over
their actual edges. The target restrictions project to distinct points. -/
theorem exists_thinFinalEdgeChart_walkingArrow :
    point 0 ≠ point 1 ∧ ∀ i : Fin 2,
      let p := point i
      let r := pullback.fst (leftJoinExtensionsProjection p) (𝟙 I)
      ∃ z : (pullback (leftJoinExtensionsProjection p) (𝟙 I)) _⦋0⦌,
        IsFinal _ z ∧
        let v : (Δ[0] : SSet.{0}) ⟶ pullback (leftJoinExtensionsProjection p) (𝟙 I) := SSet.const z
        let e := (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫
          overcategoryConeDiagram p (r.app (op ⦋0⦌) z)
        ∃ (h : p = edgeEndpointPoint e 1) (k : leftJoinExtensions v ⟶ simplicialOvercategory e),
          k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
            leftJoinExtensionsProjection v ≫ r ≫ eqToHom (congrArg leftJoinExtensions h) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective (by
      simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h))
  · intro i p r
    obtain ⟨f, hf, hfinal⟩ := exists_thinFinalArrowFamily_walkingArrow
    let a : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
    have ha : (arrowsFromTarget (𝟙 I)).app (op ⦋0⦌) (f.app (op ⦋0⦌) a) = a :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) a
    obtain ⟨z, hz, _⟩ := hfinal a ha
    let e := simplicialOvercategoryPullbackIsoShared p (𝟙 I)
    let z' := e.hom.app (op ⦋0⦌) z
    obtain ⟨k, h₁, _, ht, _⟩ := exists_coneMap_of_thinCommaVertex (𝟙 I) p z'
    exact ⟨z', hz.map_iso e, h₁, k, ht⟩

/-- The coherent family over the whole walking arrow gives an equivalence
of cones over its original apex. -/
theorem coherentFamily_coneEquivalence_walkingArrow :
    ∃ (k : I ⟶ arrowsFrom (𝟙 I)) (h : k ≫ arrowsFromTarget (𝟙 I) = 𝟙 I)
      (t : Postcomposition (coherentArrowFamilyCylinder (𝟙 I) k rfl h)),
      RightFibrationPointwiseEquivalence (t.coneComparison (𝟙 I)) := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨k, hk, hf, _⟩ := exists_universalArrowFamily_walkingArrow
  obtain ⟨t⟩ := exists_postcomposition (coherentArrowFamilyCylinder (𝟙 I) k rfl hk)
  exact ⟨k, hk, t, coherentArrowFamilyCylinder_pointwiseConeEquivalence (𝟙 I) k rfl hk hf t⟩

/-- The pointwise comparison for the walking arrow induces an equivalence of total cones. -/
theorem coherentFamily_categoricalEquivalence_walkingArrow :
    ∃ (k : I ⟶ arrowsFrom (𝟙 I)) (h : k ≫ arrowsFromTarget (𝟙 I) = 𝟙 I)
      (t : Postcomposition (coherentArrowFamilyCylinder (𝟙 I) k rfl h)),
      categoricalEquivalences (t.coneComparison (𝟙 I)).left := by
  let : I.Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨k, h, t, hf⟩ := coherentFamily_coneEquivalence_walkingArrow
  exact ⟨k, h, t, t.categoricalEquivalences_coneComparison (𝟙 I) hf⟩

end Examples.DiagramLinks
