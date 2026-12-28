module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalGerbe
public import HigherToposTheory.Chapter7.RelativeBandFunctor.CohomologyZero
import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeClassIndependence
import HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.PullbackStableArrowClasses
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-! # The class of a banded gerbe and its global sections

An edge to the universal gerbe is a pullback square. Its bottom edge gives
the class of the supplied banding. Factoring this edge through the pointing
of the Eilenberg–Mac Lane object is equivalent to vanishing in the canonical
additive cohomology group.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge evaluatedEdge_edge_uncurry)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.GerbeObstructionConstruction
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem section_iff_factor_of_cartesian {X : SSet.{u}} [X.Quasicategory]
    {f g : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌}
    (α : SSet.Edge f g)
    (hα : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge))
    (ht : IsFinal X ((arrowEndpoint X 1).app (op ⦋0⦌) f)) :
    Nonempty (HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) f) ⟶
      HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) f)) ↔
    ∃ e : HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) f) ⟶
        HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      homMk (α.map (arrowEndpoint X 1)) = e ≫ homMk (evaluatedEdge g) := by
  exact gerbeObstruction_of_isPullbackSquare ht g (α.map (arrowEndpoint X 1))
    (arrowVertexEdge f) (α.map (arrowEndpoint X 0)) _
    ((isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hα)
    ((isSquareWithSides_uncurry_edge α).of_edge_eq rfl rfl rfl
      ((evaluatedEdge_edge_uncurry g).trans (arrowVertexEdge_edge_eq g).symm))

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)

include hX in
private theorem cartesian_unbanded {n : ℕ}
    {f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (e : Edge f g) :
    IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm (e.map (unbandedGerbesIncl X n)).edge) := by
  apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2
  have h := (mem_unbandedGerbes_iff hX n e.edge.val).1 e.edge.property (𝟙 Δ[1])
  rw [Category.id_comp] at h
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, unbandedGerbesIncl, ← Category.assoc]
  exact h

private theorem section_over_final
    {f g : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    {t : X _⦋0⦌} (ht : IsFinal X t) (hz : (arrowEndpoint X 1).app (op ⦋0⦌) f = t)
    (α : Edge f g) (hα : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge)) :
    Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) f)) ↔
    ∃ e : HomotopyCategory.mk t ⟶ HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) g),
      homMk ((α.map (arrowEndpoint X 1)).ofEq hz rfl) = e ≫ homMk (evaluatedEdge g) := by
  subst t
  exact section_iff_factor_of_cartesian α hα ht

variable [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))

omit [CartesianMonoidalCategory X.HomotopyCategory] in
/-- A class represented by an edge to the marked EM arrow vanishes exactly
when the banded gerbe over the final vertex has a global section. -/
public theorem hasSection_iff_bandedGerbeClass_eq_zero :
    letI := abelianCohomologyAddCommGroup hX t (m + 3) A
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let i := bandedGerbesIncl (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    let uA := (abelianEMObject hX (m + 3) A).val
    ∀ (v : E _⦋0⦌) (hv : p.app (op ⦋0⦌) v = K), i.app (op ⦋0⦌) v = uA →
      ∀ (z : E _⦋0⦌) (hz : p.app (op ⦋0⦌) z = t) (e : Edge z v),
        Nonempty (HomotopyCategory.mk t ⟶
          HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) (i.app (op ⦋0⦌) z))) ↔
        Additive.ofMul ((abelianCohomologySetEquivHom hX t (m + 3) A).symm
          (homMk ((e.map p).ofEq hz hv))) = 0 := by
  intro χ φ p i E K uA v hv hi z hz e
  have hsq := section_over_final ht hz ((e.map i).ofEq rfl hi)
    (cartesian_unbanded hX (e.map (pullback.fst χ (nerveMap φ))))
  let := abelianCohomologyCommGroup hX t (m + 3) A
  change _ ↔ (abelianCohomologySetEquivHom hX t (m + 3) A).symm
    (homMk ((e.map p).ofEq hz hv)) = 1
  rw [abelianCohomology_eq_one_iff_factors, Equiv.apply_symm_apply]
  have hu : evaluatedEdge uA = arrowVertexEdge uA := by
    ext
    exact (evaluatedEdge_edge_uncurry uA).trans (arrowVertexEdge_edge_eq uA).symm
  rw [hu] at hsq
  exact hsq

/-- HTT Remark 7.2.2.28. For a fixed universal gerbe, every banded gerbe
over the final vertex has a unique cohomology class obtained by projecting
an edge to that universal gerbe. This class vanishes iff a global section exists. -/
public theorem exists_bandedGerbeClass_hasSection_iff :
    letI := abelianCohomologyAddCommGroup hX t (m + 3) A
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let i := bandedGerbesIncl (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    let uA := (abelianEMObject hX (m + 3) A).val
    ∃ v : E _⦋0⦌, IsFinal E v ∧ i.app (op ⦋0⦌) v = uA ∧
      ∃ hv : p.app (op ⦋0⦌) v = K, ∀ (z : E _⦋0⦌) (hz : p.app (op ⦋0⦌) z = t),
        ∃! c : Additive (abelianCohomologySet hX t (m + 3) A),
          (∃ e : Edge z v, abelianCohomologySetEquivHom hX t (m + 3) A c.toMul =
            homMk ((e.map p).ofEq hz hv)) ∧
          (Nonempty (HomotopyCategory.mk t ⟶
            HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) (i.app (op ⦋0⦌) z))) ↔ c = 0) := by
  intro χ φ p i E K uA
  obtain ⟨v, hv, hi, hfinal, -⟩ := representable_bandedGerbesTarget hX ht m A
  have : SSet.InnerFibration p := (isRightFibration_bandedGerbes hX ht A m).innerFibration
  let : E.Quasicategory := SSet.quasicategory_of_innerFibration p
  refine ⟨v, hfinal, hi, hv, fun z hz ↦ ?_⟩
  obtain ⟨a⟩ := exists_edge_to_isFinal hfinal z
  let H := abelianCohomologySetEquivHom hX t (m + 3) A
  refine ⟨Additive.ofMul (H.symm (homMk ((a.map p).ofEq hz hv))),
    ⟨⟨a, H.apply_symm_apply _⟩, hasSection_iff_bandedGerbeClass_eq_zero hX ht m A v hv hi z hz a⟩, ?_⟩
  rintro c ⟨⟨b, hb⟩, -⟩
  apply Additive.toMul.injective
  apply H.injective
  refine hb.trans (Eq.trans ?_ (H.apply_symm_apply _).symm)
  suffices ∀ (k : X _⦋0⦌) (h : p.app (op ⦋0⦌) v = k),
      homMk ((b.map p).ofEq hz h) = homMk ((a.map p).ofEq hz h) from this K hv
  rintro _ rfl
  exact projectedClass_eq p hfinal hz b a

end HigherToposTheory.RelativeBandFunctor
