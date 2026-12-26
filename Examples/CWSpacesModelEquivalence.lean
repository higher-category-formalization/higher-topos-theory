module

import HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Separation.Connected

/-! Concrete positive and negative/boundary examples for HTT Remark 1.2.16.3
(`HigherToposTheory.Chapter1.CWSpacesModelEquivalence`):

- Concrete finite simplicial sets (`Δ[0]`, `Δ[1]`, `∂Δ[2]`) realize to classical CW
  complexes in `cwTopologicalCategory` via `realizationClassicalCW` and `realizationCWObj`.
- The comparison maps `cwToSpaces : N(CW) ⟶ S` and `spacesToCW : S ⟶ N(CW)` are
  categorical equivalences of quasicategories whose vertex actions send CW complexes
  `X` to `Sing(X)` and Kan complexes `K` to `|K|`.
- On nontrivial mapping spaces such as `Map_CG(Bool, Bool)`, the exponential comparison
  `Sing(Map_CG(Bool, Bool)) ⟶ (Sing Bool)^(Sing Bool)` is a weak homotopy equivalence,
  and the singular evaluation counit `|Sing X| ⟶ X` is a continuous homotopy equivalence.
- Negative / boundary witnesses:
  1. `|Δ[1]|` and `|Δ[0]|` are homotopy equivalent CW complexes (via `classicalCWWhitehead`
     applied to the realized terminal map), so they are isomorphic in `h(cwTopologicalCategory)`,
     yet they are NOT homeomorphic (`IsEmpty (|Δ[1]| ≃ₜ |Δ[0]|)`).
  2. `Bool` and `PUnit` are inequivalent CW complexes in `cwTopologicalCategory`: their
     homotopy classes are not isomorphic, and the unique map `Bool → PUnit` is not a
     weak homotopy equivalence. -/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.CWSpacesModelEquivalence
open HigherToposTheory.TopologicalCategory SSet Topology
open scoped Simplicial ContinuousMap unitInterval

namespace CWSpacesModelEquivalenceExample

/-! ### 1. Positive witnesses: CW model equivalences and concrete realizations -/

-- The topological nerve `N(CW)` is an ∞-category, and both comparison maps
-- `N(CW) ⟶ S` and `S ⟶ N(CW)` are categorical equivalences.
example : cwSpaces.{0}.Quasicategory :=
  cwSpaces_quasicategory.{0}

example : SimplicialMap.IsCategoricalEquivalence cwToSpaces.{0} :=
  cwToSpaces_isCategoricalEquivalence.{0}

example : SimplicialMap.IsCategoricalEquivalence spacesToCW.{0} :=
  spacesToCW_isCategoricalEquivalence.{0}

example : TopologicalCategory.IsGeometricEquivalence kanToCW.{0} :=
  kanToCW_isGeometricEquivalence.{0}

-- Realizations of concrete finite simplicial sets (`Δ[0]`, `Δ[1]`, `∂Δ[2]`) carry
-- classical CW structures and define objects of `cwTopologicalCategory.{0}`.
private noncomputable def ptCW : cwTopologicalCategory.{0} :=
  realizationCWObj (Δ[0] : SSet.{0})

private noncomputable def edgeCW : cwTopologicalCategory.{0} :=
  realizationCWObj (Δ[1] : SSet.{0})

private noncomputable def circleCW : cwTopologicalCategory.{0} :=
  realizationCWObj (SSet.boundary.{0} 2 : SSet.{0})

example : Nonempty (CWComplex (Set.univ : Set |(SSet.boundary.{0} 2 : SSet.{0})|)) :=
  ⟨realizationClassicalCW (SSet.boundary.{0} 2 : SSet.{0})⟩

-- Vertex action of `cwToSpaces` on the two-point discrete CW complex `Bool`.
example :
    (spaces.vertexEquiv
      (cwToSpaces.{0}.app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv _).symm (cwTopologicalCategory.of Bool)))).obj =
      cgSingular.obj (cwTopologicalCategory.of Bool).obj :=
  spaces_vertexEquiv_cwToSpaces_app (cwTopologicalCategory.of Bool)

-- Vertex action of `spacesToCW` on the constant Kan complex on `Bool`.
private def boolKan : KanCat.{0} :=
  ⟨(SimplicialObject.const (Type 0)).obj Bool, kanComplex_const Bool⟩

example :
    (simplicialNerveVertexEquiv _)
      (spacesToCW.{0}.app (op ⦋0⦌) (spaces.ofKan boolKan)) =
      realizationCWObj boolKan.obj :=
  cwSpaces_vertexEquiv_spacesToCW_app boolKan

-- Nontrivial mapping space witness: `Sing(Map_CG(Bool, Bool)) ⟶ (Sing Bool)^(Sing Bool)`
-- is a weak homotopy equivalence (on the 4-component mapping space of endomaps of `Bool`).
example :
    simplicialGeometricWeakEquivalences
      (enrichedExpComparison cgSingular
        (cwTopologicalCategory.of Bool).obj
        (cwTopologicalCategory.of Bool).obj) :=
  enrichedExpComparison_cgSingular_weakEquivalence
    (cwTopologicalCategory.of Bool) (cwTopologicalCategory.of Bool).obj

-- The singular evaluation counit `|Sing(∂Δ[2])| ⟶ |∂Δ[2]|` is a continuous homotopy
-- equivalence of CW complexes.
example :
    Nonempty (ContinuousMap.HomotopyEquiv
      (cgGeometricRealization.obj (cgSingular.obj circleCW.obj)).obj circleCW.obj.obj) :=
  ⟨cwSingularCounitHomotopyEquiv circleCW⟩

-- The cylinder over the realized circle is dominated by the circle via
-- projection and the zero section. The homotopy contracts the real coordinate.
example :
    let X := TopCat.of (|(SSet.boundary.{0} 2 : SSet.{0})| × ℝ)
    ∃ e : ContinuousMap.HomotopyEquiv |TopCat.toSSet.obj X| X,
      e.toFun = (sSetTopAdj.counit.app X).hom := by
  let A : SSet.{0} := SSet.boundary 2
  let i : C(|A| × ℝ, |A|) := ⟨Prod.fst, continuous_fst⟩
  let r : C(|A|, |A| × ℝ) := (ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)
  have h : (r.comp i).Homotopic (ContinuousMap.id (|A| × ℝ)) := by
    refine ⟨⟨⟨fun p : I × (|A| × ℝ) ↦ (p.2.1, (p.1 : ℝ) * p.2.2),
      (continuous_fst.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_snd.comp continuous_snd))⟩, ?_, ?_⟩⟩
    · intro p
      simp [i, r]
    · intro p
      simp
  exact exists_singularCounitHomotopyEquiv_of_cwDomination (realizationCW A) i r h

-- Every classical CW complex `X` (e.g. `|∂Δ[2]|`) also carries a categorical
-- `TopCat.CWComplex` structure via `classicalCWComplex`.
example : Nonempty (TopCat.CWComplex (TopCat.of |(SSet.boundary.{0} 2 : SSet.{0})|)) := by
  have : T2Space |(SSet.boundary.{0} 2 : SSet.{0})| :=
    t2Space_realization (SSet.boundary.{0} 2 : SSet.{0})
  let _ : CWComplex (Set.univ : Set |(SSet.boundary.{0} 2 : SSet.{0})|) :=
    realizationClassicalCW (SSet.boundary.{0} 2 : SSet.{0})
  exact ⟨classicalCWComplex |(SSet.boundary.{0} 2 : SSet.{0})|⟩

/-! ### 2. Boundary and negative witnesses -/

-- Boundary witness: `|Δ[1]|` and `|Δ[0]|` are homotopy equivalent CW complexes
-- (via `classicalCWWhitehead` applied to the realized terminal map), so they are
-- isomorphic in `h(cwTopologicalCategory)`, yet they are NOT homeomorphic.
private noncomputable def edgeToPointRealized :
    |(Δ[1] : SSet.{0})| ⟶ |(Δ[0] : SSet.{0})| :=
  toTop.map (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))

example : Nonempty (toHo edgeCW ≅ toHo ptCW) := by
  have : T2Space edgeCW.obj.obj := edgeCW.property.1
  have : T2Space ptCW.obj.obj := ptCW.property.1
  obtain ⟨hEdgeCW⟩ := edgeCW.property.2
  obtain ⟨hPtCW⟩ := ptCW.property.2
  have hWeak : IsWeakHomotopyEquivalence edgeToPointRealized.hom :=
    simplicialGeometricWeakEquivalences_stdSimplex
      (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  exact (cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv edgeCW ptCW).2
    ⟨classicalCWWhitehead (X := edgeCW.obj.obj) (Y := ptCW.obj.obj)
      edgeToPointRealized.hom hWeak⟩

example : IsEmpty (|(Δ[1] : SSet.{0})| ≃ₜ |(Δ[0] : SSet.{0})|) := by
  refine ⟨fun e ↦ ?_⟩
  let e' : Convexity.StdSimplex ℝ (Fin 2) ≃ₜ Convexity.StdSimplex ℝ (Fin 1) :=
    (⦋1⦌.toTopHomeo.symm.trans e).trans ⦋0⦌.toTopHomeo
  let v0 : Convexity.StdSimplex ℝ (Fin 2) :=
    ⟨Finsupp.single 0 1, by intro i; simp [Finsupp.single_apply]; split_ifs <;> norm_num, by simp⟩
  let v1 : Convexity.StdSimplex ℝ (Fin 2) :=
    ⟨Finsupp.single 1 1, by intro i; simp [Finsupp.single_apply]; split_ifs <;> norm_num, by simp⟩
  have hsub : Subsingleton (Convexity.StdSimplex ℝ (Fin 1)) := by
    refine ⟨fun x y ↦ Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ ?_)⟩
    rw [Fin.fin_one_eq_zero i]
    have hx : x.weights 0 = 1 := by simp
    have hy : y.weights 0 = 1 := by simp
    exact hx.trans hy.symm
  have hEq : v0 = v1 := e'.injective (hsub.elim _ _)
  have h0 : v0.weights 0 = v1.weights 0 := congrArg (fun p ↦ p.weights 0) hEq
  norm_num [v0, v1] at h0

-- Negative witness: `Bool` and `PUnit` are NOT homotopy equivalent CW complexes,
-- so they are not isomorphic in `h(cwTopologicalCategory)`, and the unique map
-- `Bool → PUnit` is NOT a weak homotopy equivalence.
example : ¬ Nonempty (toHo (cwTopologicalCategory.of Bool) ≅
    toHo (cwTopologicalCategory.of PUnit.{1})) := by
  rw [cwTopologicalCategory.nonempty_iso_iff_homotopyEquiv]
  rintro ⟨e⟩
  have : ContractibleSpace Bool :=
    ContinuousMap.HomotopyEquiv.contractibleSpace (Y := PUnit) e
  exact Bool.noConfusion (PreconnectedSpace.trivial_of_discrete.elim true false)

example : ¬ IsWeakHomotopyEquivalence (ContinuousMap.const Bool (PUnit.unit : PUnit.{1})) := by
  intro h
  obtain ⟨hBool⟩ := (cwTopologicalCategory.of Bool).property.2
  obtain ⟨hUnit⟩ := (cwTopologicalCategory.of PUnit.{1}).property.2
  have e := classicalCWWhitehead (ContinuousMap.const Bool (PUnit.unit : PUnit.{1})) h
  have : ContractibleSpace Bool :=
    ContinuousMap.HomotopyEquiv.contractibleSpace (Y := PUnit) e
  exact Bool.noConfusion (PreconnectedSpace.trivial_of_discrete.elim true false)

end CWSpacesModelEquivalenceExample
