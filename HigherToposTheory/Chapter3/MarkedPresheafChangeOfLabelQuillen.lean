module

public import HigherToposTheory.Chapter3.MarkedPresheafCofibrantUnit
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories.SimplicialComponents (componentFunctor)
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)

/-- The original restriction preserves objectwise marked fibrations. -/
theorem projectiveFibrations_restrict {F G : MarkedSimplicialPresheafDiagram D} (p : F ⟶ G)
    (hp : projectiveFibrations D p) : projectiveFibrations B ((restrict i).map p) := by
  intro b
  let e := restrictionValueNatIso i b
  let a : Arrow.mk (component ((restrict i).map p) b) ≅ Arrow.mk (component p (i.obj b)) :=
    Arrow.isoMk (e.app F) (e.app G) (e.hom.naturality p).symm
  exact ((absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp.arrow_mk_iso_iff a).2
    (hp (i.obj b))

/-- The original restriction preserves projective weak equivalences, and if
it is essentially surjective on the label components it reflects them. -/
theorem projectiveWeakEquivalences_restrict_iff (hi : (componentFunctor i).EssSurj)
    {F G : MarkedSimplicialPresheafDiagram D} (p : F ⟶ G) :
    projectiveWeakEquivalences B ((restrict i).map p) ↔ projectiveWeakEquivalences D p := by
  refine ⟨projectiveWeakEquivalences_of_restrict_of_componentsEssSurj i hi p, ?_⟩
  intro h b
  let e := restrictionValueNatIso i b
  exact (iff_of_square absoluteCartesianEquivalences (absolute_mem_of_iso (e.hom.app _))
    (absolute_mem_of_iso (e.hom.app _)) (e.hom.naturality p)).2 (h (i.obj b))

local notation "C" => MarkedSimplicialPresheafDiagram B
local notation "E" => MarkedSimplicialPresheafDiagram D

/-- Extension and restriction form a Quillen adjunction for any label
functor and the original projective model structures. -/
theorem markedExtension_isQuillenAdjunction
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hCB : HomotopicalAlgebra.cofibrations C = projectiveCofibrations B)
    (hCD : HomotopicalAlgebra.cofibrations E = projectiveCofibrations D)
    (hFB : fibrations C = projectiveFibrations B)
    (hFD : fibrations E = projectiveFibrations D) : IsQuillenAdjunction (extendAdjunction i) where
  map_cofibration := by
    intro X Y f hf
    rw [hCD]
    exact projectiveCofibrations_extend i f (hCB ▸ hf)
  map_trivialCofibration := by
    intro X Y f hf
    rw [← fibrations_llp] at hf ⊢
    intro X Y p hp
    have h := projectiveFibrations_restrict i p (hFD ▸ hp)
    exact ((extendAdjunction i).hasLiftingProperty_iff f p).2 (hf _ (hFB.symm ▸ h))

variable [IsLocallyPresentable.{u} MarkedSSet.{u}]
  [absoluteCartesianEquivalences.{u}.IsStableUnderRetracts]

/-- A homwise geometric weak equivalence that is essentially surjective on
components induces a Quillen equivalence of original marked projective diagrams. -/
theorem markedExtension_leftDerived_isEquivalence
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hCB : HomotopicalAlgebra.cofibrations C = projectiveCofibrations B)
    (hCD : HomotopicalAlgebra.cofibrations E = projectiveCofibrations D)
    (hFB : fibrations C = projectiveFibrations B)
    (hFD : fibrations E = projectiveFibrations D)
    (hWB : weakEquivalences C = projectiveWeakEquivalences B)
    (hWD : weakEquivalences E = projectiveWeakEquivalences D)
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I]
    (hI : I.rlp = MarkedSSet.cofibrations.rlp)
    (hi : ∀ x y : B, simplicialGeometricWeakEquivalences (i.map x y))
    (he : (componentFunctor i).EssSurj) :
    (markedExtension_isQuillenAdjunction i hCB hCD hFB hFD).leftDerived.IsEquivalence := by
  apply (IsQuillenAdjunction.left_isEquivalence_iff_criterion _).2
  intro X Y _ _ f
  let adj := extendAdjunction i
  let g := (adj.homEquiv X Y).symm f
  have h₀ : projectiveCofibrations B (initial.to X) := by
    rw [← hCB]
    exact (cofibration_iff _).1 ((isCofibrant_iff_of_isInitial (initial.to X) initialIsInitial).1 inferInstance)
  have hu : projectiveWeakEquivalences B (adj.unit.app X) :=
    projectiveWeakEquivalences_extendUnit_of_initialCofibration i I hI
      (fun a b ↦ absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence (hi a b))
      initialIsInitial h₀
  have ht : f = adj.unit.app X ≫ (restrict i).map g :=
    (Equiv.apply_symm_apply (adj.homEquiv X Y) f).symm.trans (adj.homEquiv_unit X Y g)
  rw [weakEquivalence_iff, weakEquivalence_iff, hWB, hWD]
  change projectiveWeakEquivalences B f ↔ projectiveWeakEquivalences D g
  rw [ht, ← projectiveWeakEquivalences_restrict_iff i he g]
  exact ⟨(projectiveWeakEquivalences B).of_precomp _ _ hu,
    (projectiveWeakEquivalences B).comp_mem _ _ hu⟩

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
