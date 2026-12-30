module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionPointwiseFormulas
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter5.Filtered

import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

/-!
# Cofinality, filteredness and the colimit–limit formula for the plus construction

Formalization of
[HTT Remark 6.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599) and
[HTT Remark 6.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599)
(April 9, 2017, printed p. 581). The pointwise formulas for `π_*` (Remark 6.2.2.10) and `ρ!` are
in `PlusConstructionPointwiseFormulas`.

- `isCofinal_op_covFiberToUnderPullback` (**HTT Remark 6.2.2.11**): since `ρ : Cov(C) ⟶ C` is a
  Cartesian fibration, the inclusion `i : (ρ⁻¹{C})ᵒᵖ ⟶ (Cov(C) ×_C C_{C/})ᵒᵖ` is cofinal.
- `isFiltered_op_fiber_covForget` (**HTT Remark 6.2.2.11**): the covering sieves on `C`, ordered by
  reverse inclusion, form a filtered diagram: the opposite of the strict fiber `ρ⁻¹{C}` is
  filtered, because covering sieves are closed under intersection.
- `exists_colimit_limit_plus` (**HTT Remark 6.2.2.12**): for every presheaf `F ∈ P(C)` and every
  vertex `C`, `F†(C)` is the apex of a colimit cone over the covering sieves on `C`, whose value at
  a covering sieve `C⁽⁰⁾_{/C}` is the apex of a limit cone over `C′ ↦ F(C′)` on that sieve:
  `F†(C) ≃ colim_{C⁽⁰⁾_{/C}} lim_{C′ ∈ C⁽⁰⁾_{/C}} F(C′)`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (IsLeftCofinal isLeftCofinal_of_leftAnodyne pointUndercategoryIdentity
    isInitial_pointUndercategoryIdentity pointUndercategoryIdentity_comp_projection)
open HigherToposTheory.CoveringSievePlus
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-! ### Cofinality of the fiber inclusion (HTT Remark 6.2.2.11) -/

/-- The pullback `Cov(C) ×_C C_{C/}` of the forgetful functor `ρ` along the undercategory
projection of a vertex `C` of `C`. -/
abbrev covUnderPullback [C.Quasicategory] (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    SSet.{u} :=
  pullback (covForget J)
    (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))

/-- The identity of a vertex `x`, as a point of the undercategory `C_{x/}`. -/
def underIdentityPoint (x : C _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) :=
  SSet.const (pointUndercategoryIdentity x) ≫ (simplicialUndercategoryIsoShared _).inv

theorem underIdentityPoint_projection (x : C _⦋0⦌) :
    underIdentityPoint x ≫ simplicialUndercategoryProjection (SSet.const x) = SSet.const x := by
  rw [underIdentityPoint, Category.assoc, ← simplicialUndercategoryIsoShared_projection,
    Iso.inv_hom_id_assoc, pointUndercategoryIdentity_comp_projection]

/-- The identity point of `C_{x/}` is left cofinal: it is an initial vertex. -/
theorem isLeftCofinal_underIdentityPoint [C.Quasicategory] (x : C _⦋0⦌) :
    IsLeftCofinal (underIdentityPoint x) :=
  (isLeftCofinal_of_leftAnodyne
    (isInitial_pointUndercategoryIdentity x).leftAnodyneExtensions_point).comp
    ((isLeftCofinal_iff_isCofinal_opFunctor _).2 (isCofinal_of_isIso _))

/-- The inclusion `ρ⁻¹{C} ⟶ Cov(C) ×_C C_{C/}` of the strict fiber, sending a vertex of the fiber
to itself paired with the identity of `C`. -/
def covFiberToUnderPullback [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (x : C _⦋0⦌) : FiberwiseKanMap.Fiber (covForget J) x ⟶ covUnderPullback J x :=
  pullback.lift (FiberwiseKanMap.fiberIn (covForget J) x)
    (stdSimplex.isTerminalObj₀.from _ ≫ underIdentityPoint x) (by
      rw [Category.assoc, underIdentityPoint_projection, SSet.comp_const,
        FiberwiseKanMap.fiberIn, pullback.condition, SSet.comp_const])

@[reassoc (attr := simp)]
theorem covFiberToUnderPullback_fst [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (x : C _⦋0⦌) :
    covFiberToUnderPullback J x ≫ pullback.fst _ _ =
      FiberwiseKanMap.fiberIn (covForget J) x :=
  pullback.lift_fst _ _ _

/-- The fiber inclusion `ρ⁻¹{C} ⟶ Cov(C) ×_C C_{C/}` is left cofinal. It is the pullback of the
left cofinal identity point `{C} ⟶ C_{C/}` along the Cartesian fibration
`Cov(C) ×_C C_{C/} ⟶ C_{C/}` (dual of HTT Proposition 4.1.2.15). -/
theorem isLeftCofinal_covFiberToUnderPullback [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    IsLeftCofinal (covFiberToUnderPullback J x) := by
  let σ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  have hRight : IsPullback (pullback.snd (covForget J) (simplicialUndercategoryProjection σ))
      (pullback.fst (covForget J) (simplicialUndercategoryProjection σ))
      (simplicialUndercategoryProjection σ) (covForget J) :=
    (IsPullback.of_hasPullback _ _).flip
  have hBig : IsPullback (pullback.snd (covForget J) (FiberwiseKanMap.point x))
      (covFiberToUnderPullback J x ≫ pullback.fst _ _)
      (underIdentityPoint x ≫ simplicialUndercategoryProjection σ) (covForget J) := by
    rw [covFiberToUnderPullback_fst, underIdentityPoint_projection]
    exact (IsPullback.of_hasPullback _ _).flip
  have hTop : IsPullback (pullback.snd (covForget J) (FiberwiseKanMap.point x))
      (covFiberToUnderPullback J x) (underIdentityPoint x)
      (pullback.snd (covForget J) (simplicialUndercategoryProjection σ)) := by
    refine IsPullback.of_bot hBig ?_ hRight
    unfold covFiberToUnderPullback
    rw [pullback.lift_snd]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hCart : IsCartesianFibration
      (pullback.snd (covForget J) (simplicialUndercategoryProjection σ)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_covForget J)
  exact IsLeftCofinal.of_isPullback_isCartesianFibration hTop
    (isLeftCofinal_underIdentityPoint x) hCart

/-- **HTT Remark 6.2.2.11 (cofinality).** For every vertex `C` of `C`, the inclusion
`i : (ρ⁻¹{C})ᵒᵖ ⟶ (Cov(C) ×_C C_{C/})ᵒᵖ` is cofinal, because `ρ : Cov(C) ⟶ C` is a Cartesian
fibration. -/
theorem isCofinal_op_covFiberToUnderPullback [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (x : C _⦋0⦌) :
    IsCofinal (SSet.opFunctor.map (covFiberToUnderPullback J x)) :=
  (isLeftCofinal_iff_isCofinal_opFunctor _).1 (isLeftCofinal_covFiberToUnderPullback J x)

/-! ### Covering sieves are filtered under reverse inclusion (HTT Remark 6.2.2.11) -/

private instance isDirected_ge_covCatFiber {D : Type u} [SmallCategory D]
    (K : CategoryTheory.GrothendieckTopology D) (c : D) :
    IsDirected (CovCat.Fiber K c) (· ≥ ·) :=
  ⟨fun S T ↦ ⟨⟨S.1 ⊓ T.1, K.intersection_covering S.2 T.2⟩,
    (inf_le_left : S.1 ⊓ T.1 ≤ S.1), (inf_le_right : S.1 ⊓ T.1 ≤ T.1)⟩⟩

private instance nonempty_covCatFiber {D : Type u} [SmallCategory D]
    (K : CategoryTheory.GrothendieckTopology D) (c : D) : Nonempty (CovCat.Fiber K c) :=
  ⟨⟨⊤, K.top_mem c⟩⟩

/-- **HTT Remark 6.2.2.11 (filteredness).** The collection of covering sieves on a vertex `C`,
partially ordered by reverse inclusion, is filtered: the opposite of the strict fiber `ρ⁻¹{C}` of
`ρ : Cov(C) ⟶ C` is a filtered simplicial set. Covering sieves are closed under intersection. -/
theorem isFiltered_op_fiber_covForget [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (x : C _⦋0⦌) : IsFiltered (FiberwiseKanMap.Fiber (covForget J) x).op := by
  let P := CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J)
    (SSet.HomotopyCategory.mk x)
  have : CategoryTheory.IsCofiltered P := isCofiltered_of_directed_ge_nonempty P
  let e : (FiberwiseKanMap.Fiber (covForget J) x).op ≅ nerve Pᵒᵖ :=
    SSet.opFunctor.mapIso (covInfinityCatFiberIso J x) ≪≫ (nerveOpIso P).symm
  exact (isKappaFiltered_iff_of_iso e _).2 (isFiltered_nerve_iff_ordinary.2 inferInstance)

/-! ### The colimit–limit formula for `F†` (HTT Remark 6.2.2.12) -/

/-- **HTT Remark 6.2.2.12.** For every presheaf `F ∈ P(C)` and every vertex `C` of `C`, the value
`F†(C)` of the plus construction is the apex of a colimit cone `q` over the opposite of the strict
fiber `ρ⁻¹{C}`, that is over the covering sieves on `C` ordered by reverse inclusion. The diagram
of `q` is `π_* e^* F` restricted to the fiber, and its value at each covering sieve
`y = (C, C⁽⁰⁾_{/C})` is the apex of a limit cone over `C′ ↦ F(C′)` on the sieve `C⁽⁰⁾_{/C}`:
`F†(C) ≃ colim_{C⁽⁰⁾_{/C}} lim_{C′ ∈ C⁽⁰⁾_{/C}} F(C′)`. The colimit is filtered
(`isFiltered_op_fiber_covForget`). -/
theorem exists_colimit_limit_plus [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (F : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj
        (FiberwiseKanMap.Fiber (covForget J) x).op) ⟶ spaces.{u},
      simplicialRightConeDiagram.app _ ≫ q = presheaves.vertexEquiv _
        ((restrict (FiberwiseKanMap.fiberIn (covForget J) x)).app (op ⦋0⦌)
          ((projectionRightExtension J).app (op ⦋0⦌) ((sourceRestriction J).app (op ⦋0⦌) F))) ∧
      simplicialRightConePoint.app _ ≫ q = SSet.const
        ((presheaves.vertexEquiv _ ((plus J).app (op ⦋0⦌) F)).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm x))) ∧
      IsColimitDiagram q ∧
      ∀ S : (FiberwiseKanMap.Fiber (covForget J) x) _⦋0⦌,
        ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj
            ((coverObjectSieve J ((FiberwiseKanMap.fiberIn (covForget J) x).app (op ⦋0⦌) S)).subcomplex :
              SSet.{u}).op) ⟶ spaces.{u},
          simplicialLeftConeDiagram.app _ ≫ c = presheaves.vertexEquiv _
            ((restrict (plusFiberComparison J
                ((FiberwiseKanMap.fiberIn (covForget J) x).app (op ⦋0⦌) S) ≫
              FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J)
                ((FiberwiseKanMap.fiberIn (covForget J) x).app (op ⦋0⦌) S) ≫
              source J)).app (op ⦋0⦌) F) ∧
          simplicialLeftConePoint.app _ ≫ c = SSet.const
            ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌)
              (ULift.up (opObjEquiv.symm S))) ∧
          IsLimitDiagram c := by
  let G := (sourceRestriction J).app (op ⦋0⦌) F
  let H := (projectionRightExtension J).app (op ⦋0⦌) G
  obtain ⟨q, hq, hpt, hlim⟩ := exists_colimitDiagram_forgetLeftExtension_fiber J H x
  refine ⟨q, hq, hpt, hlim, fun S ↦ ?_⟩
  obtain ⟨c, hc, hcpt, hclim⟩ := exists_limitDiagram_projectionRightExtension_sieve J G
    ((FiberwiseKanMap.fiberIn (covForget J) x).app (op ⦋0⦌) S)
  refine ⟨c, ?_, ?_, hclim⟩
  · rw [hc]
    simp only [G, restrict_vertex, Functor.map_comp, Category.assoc]
  · rw [hcpt, hq, restrict_vertex]
    rfl

end

end HigherToposTheory
