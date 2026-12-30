module

public import HigherToposTheory.Chapter2.CartesianLiftFinality
import all HigherToposTheory.Chapter2.CartesianLiftSliceComparison
public import HigherToposTheory.Chapter2.FinalVertexSubcategory
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Uniqueness of Cartesian lifts

In [HTT Remark 2.4.1.9, printed p. 119](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=137),
two Cartesian lifts of one edge with a common target are final in the same
strict fiber. Their equivalence follows from contractibility of the full
subcategory of final vertices (Proposition 1.2.12.9).
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianLiftSliceComparison

private theorem isoOfFinalVertices {C : SSet.{u}} {x y : C _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsFinal C x)
    (hy : LeanFormalizations.Quasicategories.IsFinal C y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let F := fullSubcategory C (stronglyFinal C)
  have hx' := (stronglyFinal_iff_isFinal (HomotopyCategory.mk x)).2 hx
  have hy' := (stronglyFinal_iff_isFinal (HomotopyCategory.mk y)).2 hy
  let a : (F : SSet.{u}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx'⟩
  let b : (F : SSet.{u}) _⦋0⦌ := ⟨y, (mem_fullSubcategory_obj_zero _ _).2 hy'⟩
  let q := terminal.from (F : SSet.{u})
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    rw [SSet.rlp_monomorphisms]
    exact (fullSubcategory_stronglyFinal_contractibleKan ⟨_, hx'⟩).2
  have h : q.app (op ⦋0⦌) a = q.app (op ⦋0⦌) b := by
    have he : (SSet.const a : Δ[0] ⟶ _) ≫ q = SSet.const b ≫ q := terminal.hom_ext _ _
    rw [SSet.const_comp, SSet.const_comp] at he
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv he
  have hcls : (hoFunctor ⋙ isomorphismClasses).map q (Quotient.mk _ (HomotopyCategory.mk a)) =
      (hoFunctor ⋙ isomorphismClasses).map q (Quotient.mk _ (HomotopyCategory.mk b)) := by
    change Quotient.mk _ (HomotopyCategory.mk (q.app (op ⦋0⦌) a)) =
      Quotient.mk _ (HomotopyCategory.mk (q.app (op ⦋0⦌) b))
    rw [h]
  obtain ⟨i⟩ : Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :=
    Quotient.exact ((bijective_hoIsoClasses_of_rlp_monomorphisms hq).1 hcls)
  exact ⟨(hoFunctor.map F.ι).toFunctor.mapIso i⟩

variable {X S : SSet.{u}} (e e' : (Δ[1] : SSet.{u}) ⟶ X) (p : X ⟶ S)

/-- The strict fiber depends only on the target and the image edge. -/
theorem cartesianLiftStrictFiber_eq (hx : targetFace ≫ e = targetFace ≫ e')
    (hg : e ≫ p = e' ≫ p) :
    cartesianLiftStrictFiber e p = cartesianLiftStrictFiber e' p := by
  let fiber (x : (Δ[0] : SSet.{u}) ⟶ X) (g : (Δ[1] : SSet.{u}) ⟶ S)
      (h : 𝟙 _ ≫ x ≫ p = targetFace ≫ g) :=
    pullback (simplicialOvercategoryChange x (𝟙 _) p h) (cartesianLiftSlicePoint g)
  have congrFiber : ∀ {x x' g g'} (h : x = x') (k : g = g') (w w'),
      fiber x g w = fiber x' g' w' := by
    rintro x _ g _ rfl rfl w w'
    rfl
  exact congrFiber hx hg (by rw [Category.id_comp, Category.assoc])
    (by rw [Category.id_comp, Category.assoc])

/-- A Cartesian lift witnesses nonemptiness of the contractible Kan complex
of final vertices of its strict fiber. -/
theorem cartesianLiftStrictFiber_finals_contractibleKan (he : IsCartesianEdge p e) :
    let A := cartesianLiftStrictFiber e p
    KanComplex (fullSubcategory A (stronglyFinal A) : SSet.{u}) ∧
      trivialKanFibrations (terminal.from (fullSubcategory A (stronglyFinal A) : SSet.{u})) := by
  apply fullSubcategory_stronglyFinal_contractibleKan
  exact ⟨HomotopyCategory.mk _, (stronglyFinal_iff_isFinal _).2
    (cartesianLiftStrictPoint_isFinal e p he)⟩

private theorem transportFinal {A B : SSet.{u}} (h : A = B) {x : A _⦋0⦌}
    (hx : LeanFormalizations.Quasicategories.IsFinal A x) :
    LeanFormalizations.Quasicategories.IsFinal B (h ▸ x) := by
  subst B
  exact hx

/-- HTT Remark 2.4.1.9. Two Cartesian lifts with common target and image
are equivalent in the strict fiber over that image. The equality of fibers
transports the second vertex into the fiber of the first. -/
theorem cartesianLiftStrictPoints_equivalent
    (hx : targetFace ≫ e = targetFace ≫ e') (hg : e ≫ p = e' ≫ p)
    (he : IsCartesianEdge p e) (he' : IsCartesianEdge p e') :
    let a := (cartesianLiftStrictPoint e p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let b := (cartesianLiftStrictPoint e' p).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let h := cartesianLiftStrictFiber_eq e e' p hx hg
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk (h.symm ▸ b)) :=
  isoOfFinalVertices (cartesianLiftStrictPoint_isFinal e p he)
    (transportFinal (cartesianLiftStrictFiber_eq e e' p hx hg).symm
      (cartesianLiftStrictPoint_isFinal e' p he'))

end HigherToposTheory.CartesianLiftSliceComparison
