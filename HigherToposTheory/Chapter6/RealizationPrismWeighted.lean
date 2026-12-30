module

public import HigherToposTheory.Chapter6.RealizationPrismApex
public import HigherToposTheory.Chapter3.RelativeNerveCofibrations
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects

/-!
# The weighted comparison for the original prism

For [HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
the free diagrams of both totals are already projectively cofibrant. Thus
no choice of a lift between projective resolutions is needed to compare
the original augmentation edge with the weighted realization of this arrow.
-/

public section
noncomputable section

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed SSet Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity.PrismSupply

open RelativeNerve BisimplicialDiagonal

attribute [local instance] kanQuillenModelCategory kanReplacementFunctor_kanComplex
  smallTotal smallCylinder
local instance : ModelCategory SmallDiagram.{u} := projectiveKanQuillenModelCategory _

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- The index change sends a chain of simplicial operators to the same
chain, raising the opposite category rather than taking the opposite last. -/
@[expose] def indexIso : (simplexCategoryNerve.{u+1}).op ≅ Base.{u} :=
  (nerveOpIso (AsSmall.{u+1} SimplexCategory)).symm ≪≫
  { hom := { app := fun _ ↦ ↾fun x ↦ ULift.up (x ⋙ AsSmall.down.op ⋙ AsSmall.up)
             naturality := fun _ _ _ ↦ rfl }
    inv := { app := fun _ ↦ ↾fun x ↦ x.down ⋙ AsSmall.down ⋙ AsSmall.up.op
             naturality := fun _ _ _ ↦ rfl }
    hom_inv_id := rfl
    inv_hom_id := rfl }

theorem smallIndex : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u+1}).op := by
  intro d
  exact Small.mk' ((indexIso.app d).toEquiv.trans Equiv.ulift)

/-- Projective cofibrancy in the raised ordinary index, before reindexing. -/
theorem projectivelyCofibrant (X : Over (nerve Index.{u})) :
    IsCofibrant (leftAdjointFunctor.obj X) := by
  let Y := Over.mk (initial.to (nerve Index.{u}))
  let h : IsInitial Y := IsInitial.ofUniqueHom
    (fun Z ↦ Over.homMk (initial.to Z.left) (initialIsInitial.hom_ext _ _))
    (fun _ _ ↦ Over.OverMorphism.ext (initialIsInitial.hom_ext _ _))
  let f : Y ⟶ X := Over.homMk (initial.to X.left) (initialIsInitial.hom_ext _ _)
  have hi : IsInitial (leftAdjointFunctor.obj Y) := IsInitial.ofUniqueHom
    (fun Z ↦ (adjunction.homEquiv Y Z).symm (h.to _))
    (fun Z g ↦ (adjunction.homEquiv Y Z).injective (by
      rw [Equiv.apply_symm_apply]; exact h.hom_ext _ _))
  rw [isCofibrant_iff_of_isInitial (leftAdjointFunctor.map f) hi, cofibration_iff,
    projectiveKanQuillenModelCategory_cofibrations]
  exact projectiveCofibrations_leftAdjoint_map f ((covariantCofibrations_iff _).2
    (inferInstanceAs (Mono (initial.to X.left))))

theorem projective_arrow {K E S : SSet.{u+1}} (P : E ⟶ S) (e : K ≅ Base.{u})
    (b : K ⟶ (ihom Δ[1]).obj S) [FunctorToTypes.Small.{u} (pullback P (source b))]
    [FunctorToTypes.Small.{u} (pullback P (prism b))] :
    projectiveCofibrations Index.{u} SSet.{u} (leftAdjointFunctor.map (overMap P e b)) :=
  projectiveCofibrations_leftAdjoint_map _ ((covariantCofibrations_iff _).2 (overMap_mono P e b))

/-- The ordinary augmentation from diagonal is already a weak equivalence. -/
theorem augmentation_weak (X : Over (nerve Index.{u})) :
    simplicialGeometricWeakEquivalences (augmentation (diagram X)) := by
  let F := leftAdjointFunctor.obj X
  let : IsCofibrant F := projectivelyCofibrant X
  let : (AsSmall.up : SimplexCategoryᵒᵖ ⥤ Index.{u}).IsEquivalence :=
    (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ Index.{u}).isEquivalence_functor
  let e : colimit (diagram X) ≅ colimit F := Functor.Final.colimitIso AsSmall.up F
  have he : augmentation (diagram X) ≫ e.hom = smallAugmentation F := by
    apply NatTrans.ext
    funext n
    exact NatTrans.congr_app (colimit.ι_pre F AsSmall.up n) n
  apply simplicialGeometricWeakEquivalences.of_postcomp _ e.hom
    (simplicialGeometricWeakEquivalences.of_isIso _)
  rw [he]
  exact (weakEquivalence_iff _).1 (smallAugmentation_weak F)

private theorem unitComparison (X : Over (nerve Index.{u})) :
    simplicialGeometricWeakEquivalences
      (kanReplacementFunctor.map (realizationToColimit (diagram X))) := by
  let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
  apply simplicialGeometricWeakEquivalences.of_precomp (η.app _) _
    (cgGeometricRealization_unit_weakEquivalence _)
  rw [← η.naturality, Functor.id_map]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso (realizationIso _).hom) (augmentation_weak X))
    (cgGeometricRealization_unit_weakEquivalence _)

attribute [local instance] smallIndex

local notation "P" => pointedSpacesProjection

/-- The strict transformation depends only on the actual base diagram. -/
abbrev strictArrow (b : (simplexCategoryNerve.{u+1}).op ⟶ (ihom Δ[1]).obj spaces.{u}) :=
  arrow P indexIso b

/-- The input is an arbitrary transformation of colimit cones, not necessarily
strict. Its actual apex edge agrees with the weighted map of `strictArrow`. -/
theorem areHomotopic_apex_realizationEdge
    (α : simplicialRightCone (simplexCategoryNerve.{u+1}).op ⟶ (ihom Δ[1]).obj spaces.{u})
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint _ 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint _ 1)) :
    AreHomotopic (SSet.yonedaEquiv.symm (arrowVertexEdge
        (colimitConeApex (K := (simplexCategoryNerve.{u+1}).op) α)).edge)
      (SSet.yonedaEquiv.symm (realizationEdge (strictArrow
        (simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op ≫ α))).edge) := by
  refine (areHomotopic_apex_colimMap indexIso α h₀ h₁).trans (AreHomotopic.symm ?_)
  let b := simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op ≫ α
  refine areHomotopic_spacesEdge_of_square _ _ _ _ ?_ (unitComparison (start P indexIso b))
    (unitComparison (total P indexIso b))
  have h := congrArg (kanReplacementFunctor.map) (realizationToColimit_natural (strictArrow b))
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h.symm

end HigherToposTheory.RealizationConnectivity.PrismSupply
