module

import all HigherToposTheory.Chapter7.ToposCohomologyGroups
public import HigherToposTheory.Chapter7.ToposCohomologyGroups
public import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.RightMappingSpaces
import all HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeClass
public import HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# The section criterion on the representing span

Restrict the universal gerbe comparison to the final object. Its right leg
postcomposes an actual edge to the marked universal gerbe. On components
this gives the cohomology class appearing in the section criterion.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (cylinderMappingFiberComponentsEquiv
  cylinderMappingFiberComponentsEquiv_mk rightMappingSpaceToCylinderFiber)
open scoped Simplicial
universe u
namespace HigherToposTheory.ToposCohomologyGroups

/-- A mapping-space vertex represents the homotopy class of its slice edge. -/
theorem cohomologySetEquivHom_mk {X : SSet.{u}} [X.Quasicategory] (t k : X _⦋0⦌)
    (y : (rightMappingSpace t k) _⦋0⦌) :
    cohomologySetEquivHom t k (π₀.mk y) =
      HomotopyCategory.homMk ((overVertexEdgeStruct k
        ((pullback.fst (simplicialOvercategoryProjection (SSet.const k))
          (SSet.const t)).app (op ⦋0⦌) y)).ofEq
        (by
          refine (ConcreteCategory.congr_hom (congr_app (pullback.condition
            (f := simplicialOvercategoryProjection (SSet.const k))
            (g := SSet.const t)) (op ⦋0⦌)) y).trans ?_
          simp) rfl) := by
  let f := (rightMappingSpaceIso t k).hom ≫ rightMappingSpaceToCylinderFiber t k
  change cylinderMappingFiberComponentsEquiv t k (mapπ₀ f (π₀.mk y)) = _
  rw [mapπ₀_mk, cylinderMappingFiberComponentsEquiv_mk]
  apply congrArg HomotopyCategory.homMk
  apply Edge.ext
  let s := SSet.yonedaEquiv.symm y ≫ (rightMappingSpaceIso t k).hom
  have h := WeakExponentialLimit.rightMappingSpaceToCylinderFiber_edge s
  have hv := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val t k
    (SSet.yonedaEquiv s)
  rw [Equiv.symm_apply_apply, rightMappingSpaceIso_probe] at hv
  dsimp only [s] at h
  rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  refine h.trans ?_
  apply SSet.yonedaEquiv.symm.injective
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge k _))
  rw [Equiv.symm_apply_apply]
  rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val,
    SSet.yonedaEquiv_symm_comp] at hv
  unfold overVertexEdge
  rw [simplicialOvercategoryVertexEquiv_apply_val, hv]
  exact (Iso.inv_hom_id_assoc (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0) _).symm

end HigherToposTheory.ToposCohomologyGroups

open LeanFormalizations.Quasicategories (IsFinal)
namespace HigherToposTheory

/-- The two fibre maps retain the point projection and actual postcomposition.
The equality on the target permits using the specified representative of the point. -/
theorem canonicalFibreSpan {E X : SSet.{u}} {p : E ⟶ X} (hp : IsRightFibration p)
    {v : E _⦋0⦌} (hv : IsFinal E v) (t : X _⦋0⦌)
    (b : (Δ[0] : SSet.{u}) ⟶ X)
    (h : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E) ≫ p = b) :
    let a := (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)
    let P := simplicialOvercategoryProjection a
    let Q := simplicialOvercategoryProjection b
    let i := (SSet.const t : (Δ[0] : SSet.{u}) ⟶ X)
    let M := pullback (P ≫ p) i
    ∃ (l : M ⟶ pullback p i) (r : M ⟶ pullback Q i),
      trivialKanFibrations l ∧ trivialKanFibrations r ∧
      l ≫ pullback.fst p i = pullback.fst (P ≫ p) i ≫ P ∧
      l ≫ pullback.snd p i = pullback.snd (P ≫ p) i ∧
      r ≫ pullback.fst Q i = pullback.fst (P ≫ p) i ≫
        simplicialOvercategoryPostcomp a p ≫ eqToHom (congrArg simplicialOvercategory h) ∧
      r ≫ pullback.snd Q i = pullback.snd (P ≫ p) i := by
  subst b
  intro a P Q i M
  have w : P ≫ p = P ≫ p := rfl
  have w' := simplicialOvercategoryPostcomp_projection a p
  refine ⟨baseChangeMap w i, baseChangeMap w' i, ?_, ?_,
    baseChangeMap_fst w i, baseChangeMap_snd w i, ?_, baseChangeMap_snd w' i⟩
  · exact trivialKanFibrations.of_isPullback (isPullback_baseChangeMap w i)
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection v).mp hv)
  · exact trivialKanFibrations.of_isPullback (isPullback_baseChangeMap w' i)
      (trivialKanFibrations_pointOvercategoryPostcomp hp a)
  · simpa only [eqToHom_refl, Category.comp_id] using baseChangeMap_fst w' i

private theorem fibre_projection {E X : SSet.{u}} (p : E ⟶ X) (t : X _⦋0⦌)
    (z : (pullback p (SSet.const (X := Δ[0]) t) : SSet.{u}) _⦋0⦌) :
    p.app (op ⦋0⦌) ((pullback.fst p (SSet.const t)).app (op ⦋0⦌) z) = t := by
  have h := ConcreteCategory.congr_hom
    (congr_app (pullback.condition (f := p) (g := SSet.const (X := Δ[0]) t)) (op ⦋0⦌)) z
  exact h.trans (by simp)

private theorem fibre_postcomp {E X : SSet.{u}} (p : E ⟶ X) (t k : X _⦋0⦌)
    (v : E _⦋0⦌) (hk : p.app (op ⦋0⦌) v = k)
    (z : E _⦋0⦌) (hz : p.app (op ⦋0⦌) z = t) (e : Edge z v)
    (y : (rightMappingSpace t k) _⦋0⦌)
    (h : (pullback.fst (simplicialOvercategoryProjection (SSet.const k))
      (SSet.const t)).app (op ⦋0⦌) y = overcategoryVertex ((e.map p).ofEq rfl hk)) :
    (overVertexEdgeStruct k ((pullback.fst (simplicialOvercategoryProjection (SSet.const k))
      (SSet.const t)).app (op ⦋0⦌) y)).ofEq (fibre_projection _ t y) rfl =
        (e.map p).ofEq hz hk := by
  apply Edge.ext
  change (overVertexEdgeStruct k _).edge = _
  rw [h]
  exact overVertexEdgeStruct_overcategoryVertex _
/-- Postcomposition on a point slice sends a vertex to the vertex of its mapped edge. -/
theorem simplicialOvercategoryPostcomp_overVertexEdgeStruct
    {E X : SSet.{u}} (p : E ⟶ X) (v : E _⦋0⦌)
    (u : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)) _⦋0⦌) :
    (eqToHom (congrArg simplicialOvercategory (SSet.const_comp (X := Δ[0]) v p))).app
      (op ⦋0⦌) ((simplicialOvercategoryPostcomp (SSet.const v) p).app (op ⦋0⦌) u) =
      overcategoryVertex ((overVertexEdgeStruct v u).map p) := by
  have h := pointSliceMap_overcategoryVertex p (overVertexEdgeStruct v u)
  rw [overcategoryVertex_overVertexEdgeStruct, pointSliceMap_eq] at h
  exact h

private theorem fibre_edge {E X : SSet.{u}} (p : E ⟶ X) (t k : X _⦋0⦌)
    (v : E _⦋0⦌) (hk : p.app (op ⦋0⦌) v = k) :
    let a := (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)
    let b := (SSet.const k : (Δ[0] : SSet.{u}) ⟶ X)
    let P := simplicialOvercategoryProjection a
    let Q := simplicialOvercategoryProjection b
    let i := (SSet.const t : (Δ[0] : SSet.{u}) ⟶ X)
    ∀ (h : a ≫ p = b) (u : (simplicialOvercategory a) _⦋0⦌)
      (z : E _⦋0⦌) (hz : p.app (op ⦋0⦌) z = t) (y : (rightMappingSpace t k) _⦋0⦌),
      z = P.app (op ⦋0⦌) u →
      (pullback.fst Q i).app (op ⦋0⦌) y =
        (simplicialOvercategoryPostcomp a p ≫ eqToHom (congrArg simplicialOvercategory h)).app
          (op ⦋0⦌) u →
      ∃ e : Edge z v, (overVertexEdgeStruct k ((pullback.fst Q i).app (op ⦋0⦌) y)).ofEq
        (fibre_projection Q t y) rfl = (e.map p).ofEq hz hk := by
  subst k
  intro a b P Q i h u z hz y hleft hright
  subst z
  refine ⟨overVertexEdgeStruct v u, fibre_postcomp _ _ _ _ _ _ _ _ _ ?_⟩
  exact hright.trans (simplicialOvercategoryPostcomp_overVertexEdgeStruct p v u)

namespace RelativeBandFunctor
open AbelianSheafCohomology GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)

/-- On the canonical span of fibres the right vertex represents zero exactly
when the banded gerbe on the left admits a global section. -/
theorem hasSection_iff_canonicalFibreClass_eq_zero
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    letI := abelianCohomologyAddCommGroup hX t (m + 3) A
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let i := bandedGerbesIncl (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    ∃ v : E _⦋0⦌, IsFinal E v ∧ i.app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
      let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let P := simplicialOvercategoryProjection a
      let Q := simplicialOvercategoryProjection b
      let j := (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let M := pullback (P ≫ p) j
      ∃ (hv : p.app (op ⦋0⦌) v = K) (h : a ≫ p = b) (l : M ⟶ pullback p j) (r : M ⟶ rightMappingSpace t K),
        trivialKanFibrations l ∧ trivialKanFibrations r ∧
        l ≫ pullback.fst p j = pullback.fst (P ≫ p) j ≫ P ∧
        r ≫ pullback.fst Q j = pullback.fst (P ≫ p) j ≫
          simplicialOvercategoryPostcomp a p ≫ eqToHom (congrArg simplicialOvercategory h) ∧
        ∀ x : M _⦋0⦌,
          let z := (l ≫ pullback.fst p j).app (op ⦋0⦌) x
          (∃ (hz : p.app (op ⦋0⦌) z = t) (e : Edge z v),
            abelianCohomologySetEquivHom hX t (m + 3) A (π₀.mk (r.app (op ⦋0⦌) x)) =
              homMk ((e.map p).ofEq hz hv)) ∧
          (Nonempty (HomotopyCategory.mk t ⟶
            HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) (i.app (op ⦋0⦌) z))) ↔
            (Additive.ofMul (π₀.mk (r.app (op ⦋0⦌) x)) :
              Additive (abelianCohomologySet hX t (m + 3) A)) = 0) := by
  intro χ φ p i E K
  obtain ⟨v, hv, hi, hf, _⟩ := representable_bandedGerbesTarget hX ht m A
  refine ⟨v, hf, hi, ?_⟩
  intro a b P Q j M
  have h : a ≫ p = b := (SSet.const_comp v p).trans (congrArg (fun k ↦ SSet.const k) hv)
  obtain ⟨l, r, hl, hr, h₁, _, h₂, _⟩ :=
    canonicalFibreSpan (isRightFibration_bandedGerbes hX ht A m) hf t b h
  refine ⟨hv, h, l, r, hl, hr, h₁, h₂, fun x ↦ ?_⟩
  intro z
  have hz : p.app (op ⦋0⦌) z = t := fibre_projection p t (l.app (op ⦋0⦌) x)
  let y := r.app (op ⦋0⦌) x
  obtain ⟨e, he⟩ := fibre_edge p t K v hv h
    ((pullback.fst (P ≫ p) j).app (op ⦋0⦌) x) z hz y
    (ConcreteCategory.congr_hom (congr_app h₁ _) x)
    (ConcreteCategory.congr_hom (congr_app h₂ _) x)
  have hc : (abelianCohomologySetEquivHom hX t (m + 3) A).symm
      (homMk ((e.map p).ofEq hz hv)) = π₀.mk y := by
    apply (Equiv.symm_apply_eq _).2
    exact (congrArg homMk he.symm).trans
      (ToposCohomologyGroups.cohomologySetEquivHom_mk t K y).symm
  refine ⟨⟨hz, e, ((Equiv.symm_apply_eq _).mp hc).symm⟩, ?_⟩
  exact (hasSection_iff_bandedGerbeClass_eq_zero hX ht m A v hv hi z hz e).trans
    (by rw [hc])

end RelativeBandFunctor
end HigherToposTheory
