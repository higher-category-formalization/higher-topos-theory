module

public import HigherToposTheory.Chapter2.FiberInitialSubcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexOp

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# The full subcomplex of fiber-final vertices

The dual of [HTT Proposition 2.4.4.9(1), April 9, 2017, printed p. 133](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=151).
For a coCartesian fibration whose strict fibers each have a final vertex, the
projection from the full subcomplex of fiber-final vertices to the base is a
trivial Kan fibration. The proof applies the Cartesian statement to the
opposite map: the opposite of the fiber-final subcomplex is the
fiber-initial subcomplex of the opposite map.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial IsFinal)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- The vertex is strongly final in the strict fiber of its image. -/
@[expose]
def IsFiberFinal {X S : SSet.{u}} (p : X ⟶ S) (x : X _⦋0⦌) : Prop :=
  IsFinal _ (strictFiberVertex p x rfl)

/-- A specified image of the vertex gives the same strict-fiber finality test. -/
theorem isFiberFinal_iff {X S : SSet.{u}} (p : X ⟶ S) {x : X _⦋0⦌} {s : S _⦋0⦌}
    (h : p.app (op ⦋0⦌) x = s) : IsFiberFinal p x ↔
      IsFinal _ (strictFiberVertex p x h) := by
  subst s
  rfl

/-- The actual full subcomplex of fiber-final vertices. -/
@[expose]
def fiberFinalSubcomplex {X S : SSet.{u}} (p : X ⟶ S) : X.Subcomplex :=
  fullSubcategory X (fun x ↦ IsFiberFinal p (SSet.HomotopyCategory.objEquiv x))

/-- At degree zero, membership is exactly finality in the strict fiber. -/
@[simp]
theorem mem_fiberFinalSubcomplex_zero {X S : SSet.{u}} (p : X ⟶ S) (x : X _⦋0⦌) :
    x ∈ (fiberFinalSubcomplex p).obj (op ⦋0⦌) ↔ IsFiberFinal p x := by
  exact (mem_fullSubcategory_obj_zero (fun o ↦ IsFiberFinal p (SSet.HomotopyCategory.objEquiv o))
    x).trans (by rfl)

/-- The restriction of the map to its full subcomplex of fiber-final vertices. -/
@[expose]
def fiberFinalProjection {X S : SSet.{u}} (p : X ⟶ S) :
    (fiberFinalSubcomplex p : SSet.{u}) ⟶ S :=
  (fiberFinalSubcomplex p).ι ≫ p

private theorem isInitial_iff_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    IsInitial X x ↔ IsInitial Y (e.hom.app (op ⦋0⦌) x) := by
  refine ⟨fun h ↦ IsFinal.map_iso h (SSet.opFunctor.mapIso e), fun h ↦ ?_⟩
  have h' := IsFinal.map_iso h (SSet.opFunctor.mapIso e.symm)
  change IsInitial X ((e.hom ≫ e.inv).app (op ⦋0⦌) x) at h'
  rwa [e.hom_inv_id] at h'

/-- A vertex is final exactly when the same vertex of the opposite is initial. -/
private theorem isFinal_iff_isInitial_op {X : SSet.{u}} (x : X _⦋0⦌) :
    IsFinal X x ↔ IsInitial X.op (SSet.opObjEquiv.symm x) := by
  refine ⟨LeanFormalizations.Quasicategories.isInitial_op_of_isFinal, fun h ↦ ?_⟩
  let e := SSet.opFunctorCompOpFunctorIso.app X
  exact IsFinal.map_iso h e

/-- The strict fiber of the opposite map over the opposite vertex carries the opposite of
a fiber vertex to the corresponding fiber vertex of the opposite map. -/
private theorem oppositeVertexFiberIso_strictFiberVertex {X S : SSet.{u}} (p : X ⟶ S)
    (x : X _⦋0⦌) (hx : (SSet.opFunctor.map p).app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
      SSet.opObjEquiv.symm (p.app (op ⦋0⦌) x)) :
    (LeanFormalizations.Quasicategories.oppositeVertexFiberIso p (p.app (op ⦋0⦌) x)).hom.app
        (op ⦋0⦌) (SSet.opObjEquiv.symm (strictFiberVertex p x rfl)) =
      strictFiberVertex (SSet.opFunctor.map p) (SSet.opObjEquiv.symm x) hx := by
  let s := p.app (op ⦋0⦌) x
  let e := LeanFormalizations.Quasicategories.oppositeVertexFiberIso p s
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, strictFiberVertex_fst]
    change (e.hom ≫ pullback.fst _ _).app (op ⦋0⦌) _ = _
    rw [LeanFormalizations.Quasicategories.oppositeVertexFiberIso_hom_fst]
    change SSet.opObjEquiv.symm ((pullback.fst p (SSet.const s)).app (op ⦋0⦌)
      (strictFiberVertex p x rfl)) = _
    rw [strictFiberVertex_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A vertex is fiber-final for a map exactly when it is fiber-initial for the opposite map. -/
theorem isFiberInitial_op_iff {X S : SSet.{u}} (p : X ⟶ S) (x : X _⦋0⦌) :
    IsFiberInitial (SSet.opFunctor.map p) (SSet.opObjEquiv.symm x) ↔ IsFiberFinal p x := by
  have hx : (SSet.opFunctor.map p).app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
      SSet.opObjEquiv.symm (p.app (op ⦋0⦌) x) := rfl
  let e := LeanFormalizations.Quasicategories.oppositeVertexFiberIso p (p.app (op ⦋0⦌) x)
  rw [isFiberInitial_iff _ hx, IsFiberFinal, isFinal_iff_isInitial_op, isInitial_iff_of_iso e,
    oppositeVertexFiberIso_strictFiberVertex p x hx]

/-- The opposite of the fiber-final subcomplex is the fiber-initial subcomplex of the
opposite map. -/
theorem fiberFinalSubcomplex_op {X S : SSet.{u}} (p : X ⟶ S) :
    (fiberFinalSubcomplex p).op = fiberInitialSubcomplex (SSet.opFunctor.map p) := by
  ext ⟨d⟩ x
  rw [Subcomplex.mem_op_obj_iff, fiberFinalSubcomplex, fiberInitialSubcomplex,
    mem_fullSubcategory_obj, mem_fullSubcategory_obj]
  have key (v : ⦋0⦌ ⟶ d) :
      IsFiberInitial (SSet.opFunctor.map p)
          (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk (X.op.map v.op x))) ↔
        IsFiberFinal p (SSet.HomotopyCategory.objEquiv
          (SSet.HomotopyCategory.mk (X.map (SimplexCategory.rev.map v).op (SSet.opObjEquiv x)))) :=
    isFiberInitial_op_iff p _
  refine ⟨fun h v ↦ (key v).2 (h _), fun h v ↦ ?_⟩
  have hv := (key (SimplexCategory.rev.map v)).1 (h _)
  rwa [SimplexCategory.rev_map_rev_map] at hv

/-- The opposite subcomplex and the opposite of the subcomplex agree as simplicial sets over the
opposite ambient simplicial set. -/
private def subcomplexOpIso {X : SSet.{u}} (A : X.Subcomplex) :
    (A.op : SSet.{u}) ≅ (A : SSet.{u}).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private theorem subcomplexOpIso_hom_ι {X : SSet.{u}} (A : X.Subcomplex) :
    (subcomplexOpIso A).hom ≫ SSet.opFunctor.map A.ι = A.op.ι :=
  rfl

/-- **The dual of HTT Proposition 2.4.4.9(1).** If each strict vertex fiber of a coCartesian
fibration has a final vertex, the projection restricted to the full subcomplex of fiber-final
vertices is a trivial Kan fibration. -/
theorem IsCocartesianFibration.trivialKanFibrations_fiberFinalProjection
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (h : ∀ s : S _⦋0⦌, ∃ a : (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)) _⦋0⦌,
      SimplicialMap.IsHFinal a) :
    trivialKanFibrations (fiberFinalProjection p) := by
  let q := SSet.opFunctor.map p
  have hq : IsCartesianFibration q := hp
  have hInit : ∀ s : S.op _⦋0⦌, ∃ a : (pullback q (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S.op)) _⦋0⦌,
      SimplicialMap.IsHInitial a := by
    intro s'
    obtain ⟨s, rfl⟩ := SSet.opObjEquiv.symm.surjective s'
    obtain ⟨a, ha⟩ := h s
    let := hq.innerFibration
    let := SSet.quasicategory_of_innerFibration
      (pullback.snd q (SSet.const (SSet.opObjEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ S.op))
    let : InnerFibration p := ⟨((isCocartesianFibration_iff_shared p).1 hp).1⟩
    let := SSet.quasicategory_of_innerFibration
      (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
    let e := LeanFormalizations.Quasicategories.oppositeVertexFiberIso p s
    refine ⟨e.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm a), ?_⟩
    rw [SimplicialMap.isHInitial_iff_isInitial, ← isInitial_iff_of_iso e,
      ← isFinal_iff_isInitial_op]
    exact (SimplicialMap.isHFinal_iff_isFinal a).1 ha
  have hB := hq.trivialKanFibrations_fiberInitialProjection hInit
  rw [fiberInitialProjection, ← fiberFinalSubcomplex_op, ← subcomplexOpIso_hom_ι,
    Category.assoc] at hB
  have hOp : trivialKanFibrations (SSet.opFunctor.map (fiberFinalProjection p)) := by
    rw [fiberFinalProjection, Functor.map_comp]
    exact (MorphismProperty.arrow_mk_iso_iff _
      (Arrow.isoMk (subcomplexOpIso (fiberFinalSubcomplex p)) (Iso.refl _))).1 hB
  rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at hOp ⊢
  exact (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff _).1 hOp

/-- For a coCartesian fibration, the selected vertices are exactly those
that are H-final in their strict fibers. -/
theorem IsCocartesianFibration.mem_fiberFinalSubcomplex_zero_iff_isHFinal
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCocartesianFibration p) (x : X _⦋0⦌) :
    x ∈ (fiberFinalSubcomplex p).obj (op ⦋0⦌) ↔
      SimplicialMap.IsHFinal (strictFiberVertex p x rfl) := by
  let : InnerFibration p := ⟨((isCocartesianFibration_iff_shared p).1 hp).1⟩
  let := SSet.quasicategory_of_innerFibration
    (pullback.snd p (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ S))
  exact (mem_fiberFinalSubcomplex_zero p x).trans
    (SimplicialMap.isHFinal_iff_isFinal (strictFiberVertex p x rfl)).symm

end HigherToposTheory
