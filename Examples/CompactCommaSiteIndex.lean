module

import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import all Examples.CompactArrowPointComma

/-! Evaluate the universal space diagram of the actual compact comma along
the empty-to-point site probe, with the original three-point target. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.ParametrizedFatUndercategory
open HigherToposTheory.Examples.CompactArrowPointComma (Y U V F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
private theorem compactSiteProbe_moves :
    stdSimplex.δ (1 : Fin 2) ≫ baseChange ≠ stdSimplex.δ (0 : Fin 2) ≫ baseChange := by
  intro h
  let e : Y.Edge V U := spacesEdgeOfHom
    (discreteKanFunctor.map (TypeCat.ofHom (PEmpty.elim : PEmpty → Fin 1)))
  change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge at h
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, e.tgt_eq] at h
  have hVU : V = U := SSet.yonedaEquiv.symm.injective h
  have hT := congrArg (fun x : Y _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) hVU
  change PEmpty = Fin 1 at hT
  exact (cast hT.symm (0 : Fin 1)).elim

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The covariant index over the original moving site edge preserves its
Cartesian restriction up to equivalence. The universal pointed space diagram
on that index has a relative colimit cone carrying the same actual total. -/
example :
    let S := (Δ[1] : SSet.{1})
    let e : S ⟶ S := 𝟙 S
    let q₀ := pullback.snd (compactArrowPointCommaBase Y F) baseChange
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op),
      ClassifiesLargeCocartesianFibration q χ ∧
      (∃ (r : pullback q₀ (edgeEndpointPoint e 1) ⟶ pullback q₀ (edgeEndpointPoint e 0))
        (l : pullback q (edgeEndpointPoint (opEdgeMap e) 0) ⟶ pullback q (edgeEndpointPoint (opEdgeMap e) 1)),
        (IntervalCorrespondence.ofEdge q₀ e).IsAssociatedRight r ∧
        (IntervalCorrespondence.ofEdge q (opEdgeMap e)).IsAssociatedLeft l ∧ AreEquivalentFunctors r l) ∧
      (let D := functorSimplicialSet J spaces.{0}
       let b : J ⟶ functorSimplicialSet D spaces.{0} :=
         curry ((β_ D J).hom ≫ uncurry (𝟙 D))
       let p := pullback.snd pointedSpacesProjection (uncurry b)
       let W := functorSimplicialSet D spaces.{0}
       let K := Over.mk q
       let d : K ⟶ Over.mk (snd W S.op) := Over.homMk (lift b q) (lift_snd _ _)
       let Z := Over.mk (𝟙 S.op)
       ∃ c : FiberwiseColimitExtensions d Z,
         let c₀ := c.val.val.left ≫ fst W S.op
         ∃ a, IsPullback a p (pullback.snd pointedSpacesProjection (uncurry c₀))
           (D ◁ (RelativeFatJoin.inlOver K Z).left)) ∧
      stdSimplex.δ (1 : Fin 2) ≫ baseChange ≠ stdSimplex.δ (0 : Fin 2) ≫ baseChange := by
  intro S e q₀
  obtain ⟨χ, J, q, hq₀, hq, hTransport⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  let : InnerFibration q₀ := hq₀.1.innerFibration
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq.1 |>.1
  let (j : Fin 2) : (pullback q₀ (edgeEndpointPoint e j)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q₀ _)
  let (j : Fin 2) : (pullback q (edgeEndpointPoint (opEdgeMap e) j)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q _)
  have hRight : IsCartesianFibration (pullback.snd q₀ e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q₀ e) hq₀.1
  have hLeft : IsCocartesianFibration (pullback.snd q (opEdgeMap e)) :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q (opEdgeMap e)) hq.1
  obtain ⟨r, hr⟩ := (IntervalCorrespondence.ofEdge q₀ e).exists_isAssociatedRight hRight
  obtain ⟨l, hl⟩ := (IntervalCorrespondence.ofEdge q (opEdgeMap e)).exists_isAssociatedLeft hLeft
  refine ⟨χ, J, q, hq, ⟨r, l, hr, hl, hTransport e hr hl⟩, ?_, compactSiteProbe_moves⟩
  intro D b p W K d Z
  have hSmall (s : S.op _⦋0⦌) :
      IsEssentiallySmallQuasicategory.{0} (pullback q (SSet.const (X := Δ[0]) s)) := by
    let : (pullback q (SSet.const (X := Δ[0]) s)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2 (hq.exists_fiber_equivalence (SSet.const s))
  obtain ⟨c, a, _, ha⟩ := exists_pointedTotal_fiberwiseColimitExtension_of_essentiallySmallFibers
    q hq.1 hSmall b p (IsPullback.of_hasPullback pointedSpacesProjection (uncurry b))
  exact ⟨c, a, ha⟩
