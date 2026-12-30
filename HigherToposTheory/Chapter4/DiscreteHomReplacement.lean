module

public import HigherToposTheory.Chapter4.DiscreteOppositeInjective
public import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import all HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
import all HigherToposTheory.Chapter4.DiscreteOppositeRestriction
import all HigherToposTheory.Chapter4.DiscretePresheafLimit

/-!
# Replacement comparisons on the original ordinary index

For the Hom tests of HTT 4.2.4.1 used in Corollary 4.2.4.8, restrict the
native injective replacement itself. The comparison into its strict limit
then agrees, projection by projection, with the ordinary comparison.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.DiscreteIndex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open EnrichedFunctorCategory StrictEnrichedCocone

attribute [local instance] nativeKanModel nativeKanEnrichment nativeKanOrdinaryEnrichment

variable {I : Type u} [SmallCategory I]

local notation "D" => discreteSimplicialCategory (Cat.of I)
local notation "B" => EnrichedCat.of SSet Dᵒᵖ

private def doubleCone (P : SimplicialPresheaf B) {K : SSet.{u}}
    (c : SimplicialPresheaf.StrictCone P K) :
    Cone ((restrictDoubleOpposite I).obj (EnrichedFunctorCategory.of P)) where
  pt := K
  π :=
    { app := fun x ↦ c.leg (op (show D from x))
      naturality := by
        intro x y f
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro k
        let t : (((op (show D from y) ⟶[SSet.{u}] op (show D from x)) ⊗ K)).obj d := (f, k)
        exact (ConcreteCategory.congr_hom (congr_app (c.compatibility
          (op (show D from y)) (op (show D from x))) d) t).symm }

private def extendDoubleCone (P : SimplicialPresheaf B)
    (c : Cone ((restrictDoubleOpposite I).obj (EnrichedFunctorCategory.of P))) :
    SimplicialPresheaf.StrictCone P c.pt where
  leg x := c.π.app x.unop
  compatibility x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, k⟩
    exact (ConcreteCategory.congr_hom (congr_app (c.π.naturality f) d) k).symm

private def doubleIsLimit (P : SimplicialPresheaf B) :
    IsLimit (doubleCone P (SimplicialPresheaf.strictLimitCone P)) where
  lift c := (extendDoubleCone P c).lift
  fac c j := SimplicialPresheaf.StrictCone.lift_projection (extendDoubleCone P c) (op (show D from j))
  uniq c m hm := by
    apply SimplicialPresheaf.strictLimit_hom_ext
    intro j
    exact (hm j.unop).trans
      (SimplicialPresheaf.StrictCone.lift_projection (extendDoubleCone P c) j).symm

/-- The strict limit in the dual mapping test is the ordinary limit on `I`. -/
def doubleLimitIso (P : SimplicialPresheaf B) :
    SimplicialPresheaf.strictLimit P ≅ limit ((restrictDoubleOpposite I).obj (EnrichedFunctorCategory.of P)) :=
  (doubleIsLimit P).conePointUniqueUpToIso (limit.isLimit _)

theorem doubleLimitIso_hom_π (P : SimplicialPresheaf B) (i : I) :
    (doubleLimitIso P).hom ≫ limit.π ((restrictDoubleOpposite I).obj (EnrichedFunctorCategory.of P)) i =
      SimplicialPresheaf.strictLimitProjection (P := P) (op (show D from i)) :=
  (limit.isLimit _).fac _ _

variable {C : Type u} [SmallCategory C] [SimplicialCategory C] {F : I ⥤ C} (W : C)

section Covariant

variable [ht : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I)ᵒᵖ))]
  (R : InjectivePresheafReplacement
    (homConeTarget (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched F)) (op W)))

/-- Restrict the native replacement of the postcomposition diagram, identifying
its source with the actual ordinary Hom diagram. -/
@[expose] def covariantReplacement : InjectiveFibrantReplacement (F ⋙ enrichedHomFunctor SSet.{u} C W) where
  diagram := (restrictDoubleOpposite I).obj (EnrichedFunctorCategory.of R.diagram)
  hom := eqToHom (restrictDoubleOpposite_homConeTarget F W).symm ≫
    (restrictDoubleOpposite I).map ((homEquivBraidedUnit _ (EnrichedFunctorCategory.of R.diagram)).symm R.hom)
  weakEquivalence := by
    intro i
    rw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp, restrictDoubleOpposite_map_app]
    exact R.weakEquivalence (op (show D from i))
  fibrant := by
    let : HasTerminal (Presheaves B) := ht
    exact (injectivelyFibrant_iff_restrictDoubleOpposite I _).1 R.fibrant

theorem covariantReplacement_hom_app (i : I) :
    (covariantReplacement W R).hom.app i = R.hom.mapValue (op (show D from i)) := by
  unfold covariantReplacement
  rw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp, restrictDoubleOpposite_map_app]

/-- The native limit comparison of the left cone is exactly the comparison
with this ordinary replacement, after the projection-preserving isomorphism. -/
theorem covariantReplacement_comparison (c : Cone F) :
    (ordinaryStrictCone c).opposite.homLimitComparison (op W) R.hom ≫
      (doubleLimitIso (I := I) R.diagram).hom =
    (covariantReplacement W R).comparison ((enrichedHomFunctor SSet.{u} C W).mapCone c) := by
  apply limit.hom_ext
  intro i
  erw [Category.assoc, doubleLimitIso_hom_π, homLimitComparison_projection,
    InjectiveFibrantReplacement.comparison, limit.lift_π, Cone.postcompose_obj_π,
    NatTrans.comp_app, covariantReplacement_hom_app]
  have h := restrictDoubleOpposite_homCone W c i
  rw [restrictDoubleOpposite_map_app, homCone_value] at h
  exact congrArg (· ≫ R.hom.mapValue (op (show D from i))) h

end Covariant

section Contravariant

variable [ht : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I)))]
  (R : InjectivePresheafReplacement (homConeTarget (F := discreteIndexEnriched F) W))

/-- Restrict the native replacement of the precomposition diagram to `Iᵒᵖ`. -/
@[expose] def contravariantReplacement :
    InjectiveFibrantReplacement (F.op ⋙ (eHomFunctor SSet.{u} C).flip.obj W) where
  diagram := (restrictOpposite I).obj (EnrichedFunctorCategory.of R.diagram)
  hom := eqToHom (restrictOpposite_homConeTarget F W).symm ≫
    (restrictOpposite I).map ((homEquivBraidedUnit _ (EnrichedFunctorCategory.of R.diagram)).symm R.hom)
  weakEquivalence := by
    intro i
    rw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp, restrictOpposite_map_app]
    exact R.weakEquivalence i.unop
  fibrant := by
    let : HasTerminal (Presheaves D) := ht
    exact (injectivelyFibrant_iff_restrictOpposite I _).1 R.fibrant

theorem contravariantReplacement_hom_app (i : Iᵒᵖ) :
    (contravariantReplacement W R).hom.app i = R.hom.mapValue i.unop := by
  unfold contravariantReplacement
  rw [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp, restrictOpposite_map_app]

/-- The comparison in the right-cocone test retains the supplied legs and the
actual replacement arrow on their original ordinary index. -/
theorem contravariantReplacement_comparison (c : Cocone F) :
    (ordinaryStrictCocone c).homLimitComparison W R.hom ≫ (strictLimitIso (I := I) R.diagram).hom =
    (contravariantReplacement W R).comparison (((eHomFunctor SSet.{u} C).flip.obj W).mapCone c.op) := by
  unfold homLimitComparison
  rw [strictCone_lift_comp_limitIso]
  apply limit.hom_ext
  intro i
  rw [limit.lift_π, InjectiveFibrantReplacement.comparison]
  erw [limit.lift_π]
  rw [Cone.postcompose_obj_π, NatTrans.comp_app, contravariantReplacement_hom_app]
  have h := restrictOpposite_homCone W c i
  rw [restrictOpposite_map_app, homCone_value] at h
  exact congrArg (· ≫ R.hom.mapValue i.unop) h

end Contravariant

private theorem kanComparison_iff {J : Type u} [SmallCategory J] {G : J ⥤ SSet.{u}}
    (c : Cone G) (T : InjectiveFibrantReplacement G) {L : SSet.{u}}
    (f : c.pt ⟶ L) (e : L ≅ limit T.diagram) (h : f ≫ e.hom = T.comparison c) :
    simplicialGeometricWeakEquivalences f ↔ IsHomotopyLimit c := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  rw [isHomotopyLimit_iff_of_injectiveReplacement kanBoundary_rlp
    modelCategoryQuillen.fibrations_eq.symm c T, ← h, weakEquivalence_postcomp_iff,
    weakEquivalence_iff]
  rfl

/-- On the original index the ordinary postcomposition tests characterize the
native homotopy limit criterion, including its injective replacement. -/
theorem exhibitsHomotopyLimit_iff
    [HasTerminal (Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I)ᵒᵖ))]
    (c : Cone F) : (ordinaryStrictCone c).ExhibitsHomotopyLimit ↔
      ∀ W : C, IsHomotopyLimit ((enrichedHomFunctor SSet.{u} C W).mapCone c) := by
  unfold StrictEnrichedCone.ExhibitsHomotopyLimit ExhibitsHomotopyColimit
  constructor
  · intro h W
    obtain ⟨R, hR⟩ := h (op W)
    exact (kanComparison_iff _ (covariantReplacement W R) _
      (doubleLimitIso (I := I) R.diagram) (covariantReplacement_comparison W R c)).1 hR
  · intro h X
    obtain ⟨R⟩ := exists_nativeInjectivePresheafReplacement
      (homConeTarget (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched F)) X)
    exact ⟨R, (kanComparison_iff _ (covariantReplacement X.unop R) _
      (doubleLimitIso (I := I) R.diagram) (covariantReplacement_comparison X.unop R c)).2 (h X.unop)⟩

/-- On the ordinary opposite the precomposition tests characterize the native
homotopy colimit criterion, with the same actual replacement arrows. -/
theorem exhibitsHomotopyColimit_iff
    [HasTerminal (Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I)))]
    (c : Cocone F) : (ordinaryStrictCocone c).ExhibitsHomotopyColimit ↔
      ∀ W : C, IsHomotopyLimit (((eHomFunctor SSet.{u} C).flip.obj W).mapCone c.op) := by
  unfold ExhibitsHomotopyColimit
  constructor
  · intro h W
    obtain ⟨R, hR⟩ := h W
    exact (kanComparison_iff _ (contravariantReplacement W R) _
      (strictLimitIso (I := I) R.diagram) (contravariantReplacement_comparison W R c)).1 hR
  · intro h W
    obtain ⟨R⟩ := exists_nativeInjectivePresheafReplacement
      (homConeTarget (F := discreteIndexEnriched F) W)
    exact ⟨R, (kanComparison_iff _ (contravariantReplacement W R) _
      (strictLimitIso (I := I) R.diagram) (contravariantReplacement_comparison W R c)).2 (h W)⟩

end

end HigherToposTheory.DiscreteIndex
