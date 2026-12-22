module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter6.MappingSpaceBoundaryCriterion

/-!
# Orthogonality through mapping spaces over the target

Let `f : a ⟶ b` and `g : x ⟶ y` be morphisms of an `∞`-category `C`.
[HTT Definition 5.2.8.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=387) defines `f ⊥ g`
through mapping spaces of `C_{a//y}`. Here we give the equivalent condition in the slice `C_{/y}`
(`isOrthogonal_iff_forall_isIso_nativePrecomposition`): for every morphism `l` of `C_{/y}` which
lies over `f`, precomposition with `l` is an equivalence on the mapping spaces of `C_{/y}` into `g`.
This is the dual of [HTT Remark 5.2.8.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=388),
which uses the slice `C_{a/}`.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem edgeOp_injective {C : SSet.{u}} {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (h : edgeOp f = edgeOp g) : f = g :=
  SSet.opEquivalence.functor.map_injective ((cancel_epi (SSet.stdSimplex.opIso ⦋1⦌).inv).1 h)

private theorem exists_edgeOp_eq {C : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ C.op) :
    ∃ f, edgeOp f = g := by
  refine ⟨SSet.opEquivalence.functor.preimage ((SSet.stdSimplex.opIso ⦋1⦌).hom ≫ g), ?_⟩
  refine (congrArg ((SSet.stdSimplex.opIso ⦋1⦌).inv ≫ ·)
    (SSet.opEquivalence.functor.map_preimage _)).trans ?_
  exact Iso.inv_hom_id_assoc _ _

private theorem isIso_nativePrecomposition_iff_trivialKanFibrations {D : SSet.{u}} [D.Quasicategory]
    (z : D _⦋0⦌) (l : (Δ[1] : SSet.{u}) ⟶ D) :
    IsIso (nativePrecomposition z l) ↔ trivialKanFibrations
      (cartesianEdgeFiberSquareTop (edgeOp l) (SSet.const (SSet.opObjEquiv.symm z))) := by
  let : D.op.Quasicategory := quasicategory_op
  rw [isIso_nativePrecomposition_iff_undercategoryFiberRestrict,
    hasSimplicialHomotopyInverse_under_iff_overOp]
  refine ⟨fun h ↦ ?_, hasSimplicialHomotopyInverse_of_trivialKanFibrations⟩
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  let : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ edgeOp l)
    (SSet.const (SSet.opObjEquiv.symm z))).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
    ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl _)) h

/-- **Orthogonality through precomposition**, the dual form of HTT Remark 5.2.8.3. A morphism `f` is
left orthogonal to `g : x ⟶ y` if and only if for every morphism `l` of the slice `C_{/y}` lying
over `f`, precomposition with `l` is an equivalence on mapping spaces into the object `g`. -/
theorem isOrthogonal_iff_forall_isIso_nativePrecomposition {C : SSet.{u}} [C.Quasicategory]
    (f g : (Δ[1] : SSet.{u}) ⟶ C)
    [(simplicialOvercategory (SSet.const (edgeTarget g) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory] :
    IsOrthogonal f g ↔
      ∀ l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const (edgeTarget g) : Δ[0] ⟶ C),
        l ≫ simplicialOvercategoryProjection (SSet.const (edgeTarget g)) = f →
          IsIso (nativePrecomposition (edgeToOvercategoryVertex g) l) := by
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨E, hE, hc⟩ := exists_oppositeArrowSliceIso g
  rw [← isOrthogonal_op_iff, isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop]
  simp only [isIso_nativePrecomposition_iff_trivialKanFibrations]
  have hz := congrArg (· ≫ E.inv) hc
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hz
  have hproj (l : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const (edgeTarget g) :
      (Δ[0] : SSet.{u}) ⟶ C)) :
      (edgeOp l ≫ E.hom) ≫ simplicialUndercategoryProjection (SSet.const (edgeSource (edgeOp g))) =
        edgeOp (l ≫ simplicialOvercategoryProjection _) := by
    rw [Category.assoc, hE, edgeOp, Category.assoc, ← SSet.opFunctor.map_comp]
    rfl
  constructor
  · intro h l hl
    have ht := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_iso E.symm _ _
      (h (edgeOp l ≫ E.hom) (by rw [hproj, hl]))
    change trivialKanFibrations (cartesianEdgeFiberSquareTop
      ((edgeOp l ≫ E.hom) ≫ E.inv)
        (SSet.const (edgeToUndercategoryVertex (edgeOp g)) ≫ E.inv)) at ht
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← hz] at ht
  · intro h gU hgU
    obtain ⟨l, hl⟩ := exists_edgeOp_eq (gU ≫ E.inv)
    have hl' : edgeOp l ≫ E.hom = gU := by rw [hl, Category.assoc, E.inv_hom_id, Category.comp_id]
    have ht := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_iso E _ _
      (h l (edgeOp_injective (by rw [← hproj, hl', hgU])))
    rwa [hl', hc] at ht

end HigherToposTheory
