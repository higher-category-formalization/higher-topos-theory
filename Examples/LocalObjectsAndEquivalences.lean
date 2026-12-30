module

import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import LeanFormalizations.Quasicategories.RightFibrationEdgeFiberTransport
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-!
# Local objects and local equivalences in `Δ[3]`

A discriminating native quasicategorical example for
[HTT Definition 5.5.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=491) in the
3-simplex `Δ[3]`, inverting the single arrow `S = {0 → 2}`:

* The `S`-local objects are precisely vertices `2` and `3` (`IsSLocalObject {edge02} (vertex c) ↔ 2 ≤ c`),
  so `2` and `3` are `S`-local while `0` and `1` are not.
* The non-equivalence arrow `0 → 1` is an `S`-equivalence outside the generating set `S = {0 → 2}`,
  and by 2-out-of-3 so is `1 → 2`.
* The arrow `2 → 3` is not an `S`-equivalence: precomposition into the terminal object `3` is an
  isomorphism (terminal objects never detect non-equivalences), while precomposition into the
  non-terminal `S`-local object `2` is `∅ → {*}`, which is not an isomorphism in `H`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.LocalEquivalences LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial

namespace HigherToposTheory.Examples.LocalObjectsAndEquivalences

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})

/-- A map into a simplicial set without vertices is an isomorphism. -/
private theorem isIso_of_isEmpty_zero {X Y : SSet.{0}} (m : X ⟶ Y) (hY : IsEmpty (Y _⦋0⦌)) :
    IsIso m := by
  have hY_obj (d : SimplexCategoryᵒᵖ) : IsEmpty (Y.obj d) :=
    ⟨fun y ↦ hY.false (Y.map (SimplexCategory.const ⦋0⦌ d.unop 0).op y)⟩
  have hX_obj (d : SimplexCategoryᵒᵖ) : IsEmpty (X.obj d) :=
    ⟨fun x ↦ (hY_obj d).false (m.app d x)⟩
  have (d : SimplexCategoryᵒᵖ) : IsIso (m.app d) :=
    (isIso_iff_bijective (m.app d)).2
      ⟨fun x ↦ (hX_obj d).elim x, fun y ↦ (hY_obj d).elim y⟩
  exact NatIso.isIso_of_isIso_app m

/-! ### Native precomposition on any standard simplex `Δ[n]` -/

section StdSimplex

private abbrev vertex (n : ℕ) (i : Fin (n + 1)) : (Δ[n] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

private abbrev edgeOfLe (n : ℕ) {a b : Fin (n + 1)} (hab : a ≤ b) :
    I ⟶ (Δ[n] : SSet.{0}) :=
  stdSimplex.map (SimplexCategory.mkOfLe a b hab)

private abbrev sliceProjection (n : ℕ) (z : (Δ[n] : SSet.{0}) _⦋0⦌) :=
  leftJoinExtensionsProjection (SSet.const (X := Δ[0]) z)

private theorem edgeOfLe_ends (n : ℕ) {a b : Fin (n + 1)} (hab : a ≤ b) :
    stdSimplex.δ (1 : Fin 2) ≫ edgeOfLe n hab = SSet.const (vertex n a) ∧
      stdSimplex.δ (0 : Fin 2) ≫ edgeOfLe n hab = SSet.const (vertex n b) := by
  constructor <;>
    (apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl)

private theorem fiber_eq (n : ℕ) (z : (Δ[n] : SSet.{0}) _⦋0⦌) {f : I ⟶ (Δ[n] : SSet.{0})}
    {i : Fin 2} {a : Fin (n + 1)}
    (h : stdSimplex.δ i ≫ f = SSet.const (vertex n a)) :
    pullback (sliceProjection n z) (stdSimplex.δ i ≫ f) =
      LeanFormalizations.Quasicategories.rightMappingSpace (vertex n a) z :=
  congrArg (fun t : (Δ[0] : SSet.{0}) ⟶ Δ[n] ↦ pullback (sliceProjection n z) t) h

/-- In `Δ[n]`, precomposition with an edge `a → b` into `c` is an isomorphism in `H` if and only if
`a ≤ c → b ≤ c`. Each right mapping space is either empty or contractible (`Δ[0]`). -/
private theorem isIso_nativePrecomposition_stdSimplex_iff (n : ℕ)
    {a b : Fin (n + 1)} (c : Fin (n + 1)) (hab : a ≤ b) :
    letI : (Δ[n] : SSet.{0}).Quasicategory := quasicategory_stdSimplex n
    IsIso (nativePrecomposition (vertex n c) (edgeOfLe n hab)) ↔ (a ≤ c → b ≤ c) := by
  let : (Δ[n] : SSet.{0}).Quasicategory := quasicategory_stdSimplex n
  have hs := (edgeOfLe_ends n hab).1
  have ht := (edgeOfLe_ends n hab).2
  let f := edgeOfLe n hab
  let p := sliceProjection n (vertex n c)
  let hp := rightFibrations_leftJoinExtensionsProjection (SSet.const (X := Δ[0]) (vertex n c))
  obtain ⟨s, h, -⟩ := exists_rightFibrationEdgeFiberTransportHomotopy p hp f
  rw [nativePrecomposition, reverseEdgeTransport_eq_of_terminalSection p hp f s h]
  let m := s ≫ edgeSectionEvaluation p f 1
  let A := rightVertexFiber p hp (stdSimplex.δ 0 ≫ f)
  let B := rightVertexFiber p hp (stdSimplex.δ 1 ≫ f)
  constructor
  · intro hi hac
    obtain ⟨g, -, -⟩ := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hi
    obtain ⟨x⟩ := (nonempty_rightMappingSpace_stdSimplex_vertices_iff.{0} a c).2 hac
    exact (nonempty_rightMappingSpace_stdSimplex_vertices_iff.{0} b c).1
      ⟨(eqToHom (fiber_eq n _ hs).symm ≫ g ≫ eqToHom (fiber_eq n _ ht)).app (op ⦋0⦌) x⟩
  · intro h
    have hm : IsIso m := by
      by_cases hbc : b ≤ c
      · exact isIso_of_isTerminal
          ((isTerminal_rightMappingSpace_stdSimplex.{0} hbc).ofIso
            (eqToIso (fiber_eq n _ ht).symm))
          ((isTerminal_rightMappingSpace_stdSimplex.{0} (hab.trans hbc)).ofIso
            (eqToIso (fiber_eq n _ hs).symm)) _
      · have hB : IsEmpty ((pullback p (stdSimplex.δ 1 ≫ f)) _⦋0⦌) := ⟨fun x ↦ hbc <| h <|
          (nonempty_rightMappingSpace_stdSimplex_vertices_iff.{0} a c).1
            ⟨(eqToHom (fiber_eq n _ hs)).app (op ⦋0⦌) x⟩⟩
        exact isIso_of_isEmpty_zero m hB
    exact @isIso_kanHomotopyClass_of_isIso A B m hm

end StdSimplex

/-! ### Inverting `0 → 2` inside `Δ[3]` -/

section ThreeSimplex

private abbrev D3 := (Δ[3] : SSet.{0})
private local instance : D3.Quasicategory := quasicategory_stdSimplex 3

private abbrev edge02 : I ⟶ D3 := edgeOfLe 3 (show (0 : Fin 4) ≤ 2 by decide)
private abbrev edge01 : I ⟶ D3 := edgeOfLe 3 (show (0 : Fin 4) ≤ 1 by decide)
private abbrev edge12 : I ⟶ D3 := edgeOfLe 3 (show (1 : Fin 4) ≤ 2 by decide)
private abbrev edge23 : I ⟶ D3 := edgeOfLe 3 (show (2 : Fin 4) ≤ 3 by decide)

/-- The `S`-local objects of `Δ[3]` for `S = {0 → 2}` are precisely vertices `2` and `3`. -/
theorem isSLocalObject_threeSimplex_iff (c : Fin 4) :
    IsSLocalObject {edge02} (vertex 3 c) ↔ (2 : Fin 4) ≤ c := by
  rw [isSLocalObject_iff_nativePrecomposition]
  constructor
  · intro h
    exact (isIso_nativePrecomposition_stdSimplex_iff 3 c (by decide)).1 (h edge02 rfl) (Fin.zero_le c)
  · rintro hc _ rfl
    exact (isIso_nativePrecomposition_stdSimplex_iff 3 c (by decide)).2 fun _ ↦ hc

/-- `0 → 1` is an `S`-equivalence for `S = {0 → 2}`, even though it is neither in `S` nor an
equivalence of `Δ[3]`. -/
theorem isSEquivalence_edge01 : IsSEquivalence {edge02} edge01 := by
  rw [isSEquivalence_iff_eHomWhiskerRight]
  intro z hz
  obtain ⟨c, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
  have hc : (2 : Fin 4) ≤ c := (isSLocalObject_threeSimplex_iff c).1 hz
  rw [← isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight]
  exact (isIso_nativePrecomposition_stdSimplex_iff 3 c (by decide)).2 fun _ ↦
    (show (1 : Fin 4) ≤ 2 by decide).trans hc

/-- `0 → 1` is not equal to the generator `0 → 2`. -/
theorem edge01_notMem_singleton : edge01 ∉ ({edge02} : Set (I ⟶ D3)) := by
  intro h
  have hv := congrArg (fun f : I ⟶ D3 ↦ SSet.yonedaEquiv f (1 : Fin 2)) h
  exact (by decide : (1 : Fin 4) ≠ 2) hv

/-- `0 → 1` is not an equivalence of `Δ[3]`. -/
theorem not_isEquivalenceEdge_edge01 : ¬ IsEquivalenceEdge edge01 := by
  intro h
  have h₀ : IsIso (nativePrecomposition (vertex 3 0) edge01) :=
    (isSEquivalence_iff_nativePrecomposition ∅ edge01).1
      (isSEquivalence_of_isEquivalenceEdge ∅ h) (vertex 3 0) fun _ hg ↦ hg.elim
  exact (by decide : ¬ (1 : Fin 4) ≤ 0)
    ((isIso_nativePrecomposition_stdSimplex_iff 3 0 (by decide)).1 h₀ le_rfl)

/-- `1 → 2` is also an `S`-equivalence, deduced from `0 → 1` and `0 → 2` via 2-out-of-3 on the
face `0 → 1 → 2` of `Δ[3]`. -/
theorem isSEquivalence_edge12 : IsSEquivalence {edge02} edge12 := by
  let face012 : (Δ[2] : SSet.{0}) ⟶ D3 := stdSimplex.δ (3 : Fin 4)
  have h2 : stdSimplex.δ (2 : Fin 3) ≫ face012 = edge01 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ face012 = edge02 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ face012 = edge12 := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  rw [← h0]
  exact (isSEquivalence_twoOfThree {edge02} face012).2.1
    (h2.symm ▸ isSEquivalence_edge01)
    (h1.symm ▸ isSEquivalence_of_mem rfl)

/-- Precomposition with `2 → 3` into the terminal vertex `3` is an isomorphism (terminal objects
never detect non-equivalences), while precomposition into the non-terminal `S`-local object `2` is
not an isomorphism, proving that `2 → 3` is not an `S`-equivalence. -/
theorem not_isSEquivalence_edge23 :
    IsIso (nativePrecomposition (vertex 3 3) edge23) ∧
      ¬ IsIso (nativePrecomposition (vertex 3 2) edge23) ∧
      ¬ IsSEquivalence {edge02} edge23 := by
  have h3 : IsIso (nativePrecomposition (vertex 3 3) edge23) :=
    (isIso_nativePrecomposition_stdSimplex_iff 3 3 (by decide)).2 fun _ ↦ le_rfl
  have h2 : ¬ IsIso (nativePrecomposition (vertex 3 2) edge23) := fun h ↦
    (by decide : ¬ (3 : Fin 4) ≤ 2)
      ((isIso_nativePrecomposition_stdSimplex_iff 3 2 (by decide)).1 h le_rfl)
  refine ⟨h3, h2, fun h ↦ h2 ?_⟩
  exact (isSEquivalence_iff_nativePrecomposition {edge02} edge23).1 h (vertex 3 2)
    ((isSLocalObject_iff_nativePrecomposition {edge02} (vertex 3 2)).1
      ((isSLocalObject_threeSimplex_iff 2).2 le_rfl))

/-- Complete discriminating witness in `Δ[3]` for `S = {0 → 2}`:
`2` and `3` are `S`-local, `0` and `1` are not, `0 → 1` is a non-equivalence `S`-equivalence
outside `S`, `1 → 2` is an `S`-equivalence by 2-out-of-3, and `2 → 3` is not an `S`-equivalence
(detected by the non-terminal `S`-local object `2`). -/
example :
    IsSLocalObject {edge02} (vertex 3 2) ∧
    IsSLocalObject {edge02} (vertex 3 3) ∧
    ¬ IsSLocalObject {edge02} (vertex 3 0) ∧
    ¬ IsSLocalObject {edge02} (vertex 3 1) ∧
    IsSEquivalence {edge02} edge01 ∧
    edge01 ∉ ({edge02} : Set (I ⟶ D3)) ∧
    ¬ IsEquivalenceEdge edge01 ∧
    IsSEquivalence {edge02} edge12 ∧
    ¬ IsSEquivalence {edge02} edge23 :=
  ⟨(isSLocalObject_threeSimplex_iff 2).2 (by decide),
   (isSLocalObject_threeSimplex_iff 3).2 (by decide),
   fun h ↦ (by decide : ¬ (2 : Fin 4) ≤ 0) ((isSLocalObject_threeSimplex_iff 0).1 h),
   fun h ↦ (by decide : ¬ (2 : Fin 4) ≤ 1) ((isSLocalObject_threeSimplex_iff 1).1 h),
   isSEquivalence_edge01,
   edge01_notMem_singleton,
   not_isEquivalenceEdge_edge01,
   isSEquivalence_edge12,
   not_isSEquivalence_edge23.2.2⟩

end ThreeSimplex

end

end HigherToposTheory.Examples.LocalObjectsAndEquivalences
