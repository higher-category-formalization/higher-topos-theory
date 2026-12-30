module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.DiscretePullbackHoms
public import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings

/-! # Total discrete truncation for a prescribed gerbe band

For a supplied fixed banding, the projection from the sphere cotensor to the
discrete coefficient is a localization in the base slice, in every positive
degree. The relative banding supplies the descent object in degree one.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {C : SSet.{u + 1}} [C.Quasicategory] [CartesianMonoidalCategory C.HomotopyCategory]
  {hC : IsInfinityTopos.{u, u + 1} C} {m : ℕ} {y : C _⦋0⦌}
  {A : (truncatedObjects 0 C : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ C}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const y) (SSet.const A.val))
  (hl : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) y}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
  (bnd : GerbeBanding hC m y A hq hl h₁ h₂)

public abbrev bandingTotalSphereApex :
    C _⦋0⦌ :=
  (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)).app (op ⦋0⦌)
    (cotensorEvaluation bnd.piData.q bnd.piData.hq (boundaryLastVertex (m + 1)))

/-- The sphere truncation followed by the banding and the coefficient
projection, as an edge in the base slice. -/
public def bandingProjectedTruncation :
    Edge (bandingTotalSphereApex (bnd := bnd)) A.val :=
  (exists_edge_of_homotopyCategory_hom
    ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C))).map (homMk bnd.piData.τ ≫ bnd.iso.hom) ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫
      homMk p₂)).choose

public theorem homMk_bandingProjectedTruncation :
    homMk (bandingProjectedTruncation (bnd := bnd)) =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C))).map (homMk bnd.piData.τ ≫ bnd.iso.hom) ≫
        eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫
        homMk p₂ :=
  (exists_edge_of_homotopyCategory_hom _).choose_spec

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a one-connective gerbe with a given banding, the total sphere
truncation to the fixed coefficient is a localization in the base slice. -/
public theorem isLocalizationMorphism_bandingProjectedTruncation
    (hy : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) y)
    (r : C ⟶ sliceAt C y)
    (hrAdj : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)) r)
    (adj : SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)) ⊣
      SSet.mapHomotopyCategory r) :
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (bandingProjectedTruncation (bnd := bnd)).edge) := by
  let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C))
  let e := sliceRightAdjointConstantIso hq hl h₁ h₂ adj
  let π := eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫
    homMk p₂
  have he : J.map e.hom ≫ π = adj.counit.app (HomotopyCategory.mk A.val) :=
    sliceRightAdjointConstantIso_hom_projection hq hl h₁ h₂ adj
  have he' : J.map e.inv ≫ adj.counit.app (HomotopyCategory.mk A.val) = π := by
    rw [← he, ← Category.assoc, ← J.map_comp, e.inv_hom_id, J.map_id, Category.id_comp]
  have hA : IsTruncatedObject 0 A.val := (mem_fullSubcategory_obj_zero _ _).1 A.property
  apply isLocalizationMorphism_adjointTranspose_of_oneConnective hC hy r hrAdj adj bnd.piData.τ
    bnd.piData.hτ hA (bnd.iso ≪≫ e.symm) (bandingProjectedTruncation (bnd := bnd))
  rw [homMk_bandingProjectedTruncation]
  change J.map (homMk bnd.piData.τ ≫ bnd.iso.hom) ≫ π =
    (adj.homEquiv _ _).symm (homMk bnd.piData.τ ≫ bnd.iso.hom ≫ e.inv)
  rw [Adjunction.homEquiv_counit, ← Category.assoc (homMk bnd.piData.τ),
    J.map_comp (homMk bnd.piData.τ ≫ bnd.iso.hom) e.inv, Category.assoc, he']

end

end HigherToposTheory.RelativeBandFunctor
