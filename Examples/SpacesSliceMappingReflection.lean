module

public import HigherToposTheory.Chapter6.SpacesSliceMappingReflection
public import HigherToposTheory.Chapter6.SpacesSliceConnectivity
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter6.RealizationConnectivityCriterion

/-!
# A moving realization and its slice mapping test

For HTT Lemma 6.5.3.10 in degree zero, realize the inclusion of the vertices of a
Kan complex `Y` by taking discrete rows. For the walking isomorphism this adds
an edge between distinct components. Test the converse comparison of the mapping
spaces of Corollary 6.5.1.14 on the cylinder projection over that same base.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite SSet
open CartesianMonoidalCategory (fst snd lift toUnit)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RealizationConnectivity HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] kanQuillenModelCategory

/-- Regard each set of simplices as a discrete Kan complex. -/
abbrev rows (Y : SSet.{u}) : Diagram.{u} := Y ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The discrete space of vertices. -/
abbrev vertices (Y : SSet.{u}) : SSet.{u} := (rows Y).obj (op ⦋0⦌)

/-- Include vertices and their degeneracies. -/
abbrev inclusion (Y : SSet.{u}) : vertices Y ⟶ Y := zeroRowToDiagonal (rows Y)

/-- The transformation from the discrete rows of the vertices to those of `Y`. -/
abbrev diagramMap (Y : SSet.{u}) : rows (vertices Y) ⟶ rows Y :=
  Functor.whiskerRight (inclusion Y) (Functor.const SimplexCategoryᵒᵖ)

theorem diagramMap_zero (Y : SSet.{u}) : (diagramMap Y).app (op ⦋0⦌) = 𝟙 (vertices Y) := by
  change (Functor.const SimplexCategoryᵒᵖ).map ((zeroRowToDiagonal (rows Y)).app (op ⦋0⦌)) = _
  rw [zeroRowToDiagonal_app_zero]
  rfl

/-- The square comparing the actual weighted realization arrow with the inclusion. -/
theorem realization_square (Y : SSet.{u}) :
    (realizationIso (rows (vertices Y))).hom ≫ inclusion Y =
      realizationMap (diagramMap Y) ≫ (realizationIso (rows Y)).hom :=
  (realizationIso_natural (diagramMap Y)).symm

local instance verticesKan (Y : SSet.{u}) : (vertices Y).KanComplex := kanComplex_const _

/-- Apply the realization criterion, transported across the two diagonal isomorphisms. -/
theorem finalTruncation (Y : SSet.{u}) [Y.KanComplex] :
    HasFinalRelativeTruncation (-1) (spacesEdge (inclusion Y)) := by
  apply (hasFinalRelativeTruncation_spacesEdge_iff _ _).2
  intro A p hp h
  refine replacement_slicePrecomp_weak (diagramMap Y) 0 ?_ (X' := vertices Y) (Y' := Y)
    (realizationIso (rows (vertices Y))).hom (realizationIso (rows Y)).hom (inclusion Y)
    (simplicialGeometricWeakEquivalences.of_isIso (realizationIso (rows (vertices Y))).hom)
    (simplicialGeometricWeakEquivalences.of_isIso (realizationIso (rows Y)).hom)
    (realization_square Y) p h
  intro d hd
  rw [Nat.eq_zero_of_le_zero hd, diagramMap_zero]
  exact simplicialGeometricWeakEquivalences.of_isIso (𝟙 (vertices Y))

/-- The realized map, represented by the inclusion between Kan complexes, is `0`-connective. -/
theorem connective (Y : SSet.{u}) [Y.KanComplex] :
    IsNConnective ((((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))) (spacesEdge (inclusion Y)) :=
  isNConnective_zero_spacesEdge_of_hasFinalRelativeTruncation _ (finalTruncation Y)

attribute [local instance] coherentIso_kanComplex

/-- The actual weighted realization is not a weak equivalence. It identifies the two
components of the discrete source. -/
theorem not_weak_realizationMap :
    ¬ simplicialGeometricWeakEquivalences (realizationMap (diagramMap coherentIso.{u})) := by
  intro h
  let Y := coherentIso.{u}
  have hi : IsIso (π₀Functor.map (inclusion Y)) := by
    have hcomp := congrArg π₀Functor.map (realization_square Y)
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hcomp
    apply (isIso_comp_left_iff (π₀Functor.map (realizationIso (rows (vertices Y))).hom) _).1
    erw [hcomp]
    exact IsIso.comp_isIso' (simplicialGeometricWeakEquivalences_invertedBy_components _ h)
      (inferInstanceAs (IsIso (π₀Functor.map (realizationIso (rows Y)).hom)))
  have hinj : Function.Injective (mapπ₀ (inclusion Y)) :=
    ((isIso_iff_bijective _).1 hi).injective
  let label := π₀.lift (X := vertices Y) (fun v ↦ v)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)
  apply coherentIso_x₀_ne_x₁.{u}
  refine congrArg label (a₁ := π₀.mk (X := vertices Y) coherentIso.x₀)
    (a₂ := π₀.mk (X := vertices Y) coherentIso.x₁) ?_
  apply hinj
  rw [mapπ₀_mk, mapπ₀_mk, show (inclusion Y).app (op ⦋0⦌) = 𝟙 _ from
    zeroRowToDiagonal_app_zero (rows Y)]
  exact π₀.sound coherentIso.hom

/-- Reflection gives a weak equivalence on strict sections of the cylinder projection. -/
theorem cylinder_test : simplicialGeometricWeakEquivalences
    (slicePrecomp (fst coherentIso.{u} coherentIso.{u}) (inclusion coherentIso)
      (𝟙 _) (inclusion coherentIso) (Category.comp_id _)) := by
  have hp := trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible
    coherentIso.{u} coherentIso.{u} coherentIso_isWeaklyContractible
  let := fibration_of_trivialKanFibrations hp
  apply slicePrecomp_weak_of_hasFinalRelativeTruncation_spacesEdge _ _ (finalTruncation coherentIso.{u})
  intro v
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations.pullback_snd _ v hp)) _).2 (isHomotopyTruncated_stdSimplex_zero _)

/-- A graph over `b` gives an actual point of the strict relative mapping space. -/
def graphPoint {X Y K : SSet.{u}} (b : X ⟶ Y) (g : X ⟶ K) :
    𝟙_ SSet.{u} ⟶ sliceHom (fst Y K) b :=
  sliceLift _ _ (homPoint (lift b g)) (by
    change curry _ ≫ (ihom X).map (fst Y K) = _
    rw [← curry_natural_right, Category.assoc, CartesianMonoidalCategory.lift_fst,
      Subsingleton.elim (toUnit (𝟙_ SSet.{u})) (𝟙 _), Category.id_comp])

/-- Compute the restriction on graph points, including the fiber coordinate. -/
theorem graphPoint_precomp {X Y K : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ K) :
    graphPoint (𝟙 Y) g ≫ slicePrecomp (fst Y K) f (𝟙 Y) f (Category.comp_id f) =
      graphPoint f (f ≫ g) := by
  apply sliceHom_ext
  unfold graphPoint
  erw [Category.assoc, slicePrecomp_sliceFst, sliceLift_fst_assoc, sliceLift_fst]
  change homPoint _ ≫ (homPre f).app _ = _
  rw [homPoint_pre, CartesianMonoidalCategory.comp_lift, Category.comp_id]

theorem graphPoint_injective {X Y K : SSet.{u}} (b : X ⟶ Y) :
    Function.Injective (graphPoint (K := K) b) := by
  intro g g' h
  have e := congrArg (fun a ↦ uncurry (a ≫ sliceFst (fst Y K) b)) h
  unfold graphPoint at e
  simp only [sliceLift_fst, homPoint, uncurry_curry] at e
  have eq := (cancel_epi (ρ_ X).hom).1 e
  simpa only [CartesianMonoidalCategory.lift_snd] using congrArg (· ≫ snd Y K) eq

/-- Reverse the two labels of the walking isomorphism. -/
def swap : coherentIso.{u} ⟶ coherentIso.{u} :=
  (coherentIso.homEquivVertices _).symm fun v ↦
    WalkingIso.equivBool.symm (!WalkingIso.equivBool (v.obj 0))

/-- The diagonal and the graph of the transposition remain distinct after
precomposition, even though the projection has contractible fibers. -/
theorem distinct_restrictions :
    let f := inclusion coherentIso.{u}
    let precomp := slicePrecomp (fst coherentIso coherentIso) f (𝟙 _) f (Category.comp_id _)
    graphPoint (𝟙 _) (𝟙 _) ≫ precomp ≠ graphPoint (𝟙 _) swap ≫ precomp := by
  dsimp only
  rw [graphPoint_precomp, graphPoint_precomp]
  intro h
  have e := graphPoint_injective _ h
  rw [Category.comp_id] at e
  have eq := congrFun (congrArg (coherentIso.homEquivVertices _) e) coherentIso.x₀
  rw [coherentIso.homEquivVertices_comp_apply, swap, Equiv.apply_symm_apply] at eq
  have ne := congrArg WalkingIso.equivBool eq
  rw [Equiv.apply_symm_apply] at ne
  exact (Bool.not_eq_self _).1 ne.symm

end HigherToposTheory.SpacesSliceMapping.VertexExample
