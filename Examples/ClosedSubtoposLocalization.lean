module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.ClosedSubtoposSheaves
import HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter5.FilteredContractible

/-!
# The closed subtopos away from an open subset, and values of its reflector

Let `U` be an open subset of a space `X` with points `x ∈ U` and `y ∉ U`, and let `s_U` be the
subterminal sheaf of `U`.

1. The closed subtopos `Shv(X)/U` lies strictly between the trivial subcategory of final sheaves and
   `Shv(X)`: the skyscraper sheaf with two sections at `y` belongs to it and is not final, and the
   one at `x` does not belong to it.
2. The reflector `L : Shv(X) ⟶ Shv(X)/U` sends the initial sheaf to `s_U`, so `L` does not preserve
   the values of a sheaf over the subsets of `U`. It fixes the skyscraper sheaf at `y`.
3. The two-point discrete space, with `U` one of its points.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open HigherToposTheory.ClosedComplementSubtopos HigherToposTheory.ClosedSubtoposLocalization
open LeanFormalizations.Quasicategories (IsFinal IsInitial)
open scoped Simplicial

universe u

namespace ClosedSubtoposLocalizationExamples

noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The components of a final object of `spaces` form a type with at most one element. -/
theorem subsingleton_of_isFinal {x : spaces.{u} _⦋0⦌} (hx : IsFinal spaces.{u} x) :
    Subsingleton (π₀ (spaces.vertexEquiv x).obj) := by
  let : (spaces.vertexEquiv x).obj.KanComplex := (spaces.vertexEquiv x).property
  have h : IsHomotopyTruncated (-2) (spaces.vertexEquiv x).obj := by
    refine (isTruncatedObject_spaces_iff (-2) (spaces.vertexEquiv x).obj).1 ?_
    exact (spaces.ofKan_vertexEquiv x).symm ▸ (isTruncatedObject_neg_two_iff_isFinal x).2 hx
  exact IsWeaklyContractible.subsingleton_π₀ (by simpa [IsHomotopyTruncated] using h)

/-! ### 1. The subcategory is neither trivial nor everything -/

theorem skyscraperSheaf_mem {x : X} {U : Opens X} (hx : x ∉ U) (A : Type u) :
    IsTrivialOn (openSubterminal U) (skyscraperSheaf x A) := by
  refine (isTrivialOn_openSubterminal_iff U _).2 fun V hV ↦ ?_
  rw [sheafValue_skyscraperSheaf]
  have : IsEmpty (PLift (x ∈ V)) := ⟨fun h ↦ hx (hV h.down)⟩
  let : Unique (PLift (x ∈ V) → A) := Pi.uniqueOfIsEmpty _
  exact isFinal_ofKan_discreteKan _

theorem skyscraperSheaf_not_mem {x : X} {U : Opens X} (hx : x ∈ U) :
    ¬ IsTrivialOn (openSubterminal U) (skyscraperSheaf x (ULift.{u} Bool)) := fun h ↦ by
  have := subsingleton_of_isFinal ((isTrivialOn_openSubterminal_iff U _).1 h U le_rfl)
  have := (skyscraperSectionsEquiv x (ULift.{u} Bool) U).symm.subsingleton
  exact Bool.false_ne_true (congrArg ULift.down
    (congrFun (Subsingleton.elim (α := PLift (x ∈ U) → ULift.{u} Bool)
      (fun _ ↦ ⟨false⟩) fun _ ↦ ⟨true⟩) ⟨hx⟩))

/-- The skyscraper sheaf at `y ∉ U`, as an object of `Shv(X)/U`. -/
def closedSkyscraper {y : X} {U : Opens X} (hy : y ∉ U) : (closedSubtopos
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (openSubterminal U) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨skyscraperSheaf y (ULift.{u} Bool), closedSubtopos_eq_closedComplement _ (openSubterminal U) ▸
    (mem_closedComplement_iff _ _).2 (skyscraperSheaf_mem hy _)⟩

/-- If `U` has a point and is not the whole space, then `Shv(X)/U` is a proper subcategory of
`Shv(X)` which contains a sheaf which is not final. -/
theorem closedSubtopos_strict {x y : X} {U : Opens X} (hx : x ∈ U) (hy : y ∉ U) :
    closedSubtopos (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (openSubterminal U) ≠ ⊤ ∧
      ¬ IsFinal (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (closedSkyscraper hy).1 := by
  constructor
  · intro h
    refine skyscraperSheaf_not_mem hx ((mem_closedComplement_iff _ _).1 ?_)
    rw [← closedSubtopos_eq_closedComplement, h]
    trivial
  · exact fun h ↦ skyscraperSheaf_not_mem (U := ⊤) (x := y) trivial
      ((isTrivialOn_iff_isFinal_of_isFinal isFinal_openSubterminal_top).2 h)

/-! ### 2. Values of the reflector -/

variable [Small.{u} X] {U : Opens X}

/-- `s_U` is trivial on itself, so it is an object of `Shv(X)/U`. -/
def closedInitial (U : Opens X) : (closedSubtopos
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (openSubterminal U) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨openSubterminal U, closedSubtopos_eq_closedComplement _ (openSubterminal U) ▸
    (mem_closedComplement_iff _ _).2 ((isTrivialOn_openSubterminal_iff U _).2
      fun _ hV ↦ isFinal_sheafValue_openSubterminal hV)⟩

variable {L : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ (closedSubtopos
  (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (openSubterminal U) : SSet.{u + 1})}
  (hL : IsQuasicategoryLeftAdjoint L (closedSubtopos
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) (openSubterminal U)).ι)

include hL

/-- The reflector sends the initial sheaf to `s_U`. -/
theorem reflector_initial {o : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ho : IsInitial _ o) : Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) o) ≅
      HomotopyCategory.mk (closedInitial U)) := by
  have hX := isInfinityTopos_sheavesOfSpace X
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := hX.quasicategory
  have he := nonempty_edge_openSubterminal (U := U)
    (F := (closedInitial U).1) fun _ hV ↦ isFinal_sheafValue_openSubterminal hV
  obtain ⟨h⟩ := (SimplicialMap.isHInitial_of_isInitial ho).isInitial_homotopyCategory
  obtain ⟨e⟩ := (nonempty_homotopyHom_iff_nonempty_edge o (openSubterminal U)).1 ⟨h.to _⟩
  exact nonempty_iso_reflector hX ho hL (closedInitial U) e
    (mem_awayClass_of_edge ho e he.some)

/-- The reflector fixes the skyscraper sheaf at a point outside of `U`. -/
theorem reflector_skyscraper {y : X} (hy : y ∉ U) :
    Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) (skyscraperSheaf y (ULift.{u} Bool))) ≅
      HomotopyCategory.mk (closedSkyscraper hy)) := by
  have hX := isInfinityTopos_sheavesOfSpace X
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory := hX.quasicategory
  obtain ⟨ff⟩ := (closedSubtopos_inclusion_isFullyFaithful (openSubterminal U)).ordinary
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  have := ff.full
  have := ff.faithful
  exact ⟨(asIso adj.counit).app (HomotopyCategory.mk (closedSkyscraper hy))⟩

omit hL

/-! ### 3. The discrete space with two points -/

/-- The two-point discrete space. -/
abbrev TwoPoints : Type 1 := ULift.{1} Bool

/-- The open subset with the element `true`. -/
def truePoint : Opens TwoPoints := ⟨{⟨true⟩}, isOpen_discrete _⟩

theorem false_notMem : (⟨false⟩ : TwoPoints) ∉ truePoint :=
  fun h ↦ Bool.false_ne_true (congrArg ULift.down h)

example : closedSubtopos (sheavesOfSpace TwoPoints spaces.{0} : SSet.{1})
      (openSubterminal truePoint) ≠ ⊤ ∧
    ¬ IsFinal (sheavesOfSpace TwoPoints spaces.{0} : SSet.{1}) (closedSkyscraper false_notMem).1 :=
  closedSubtopos_strict (x := ⟨true⟩) rfl false_notMem

/-- On two points with `U = {true}` there is a left exact reflector `L` onto the ∞-topos
`Shv(X)/U`. It sends every initial sheaf to `s_U`, which has a section over `U` and no section over
`X`. -/
example : ∃ L : (sheavesOfSpace TwoPoints spaces.{0} : SSet.{1}) ⟶
      (closedSubtopos _ (openSubterminal truePoint) : SSet.{1}),
    IsQuasicategoryLeftAdjoint L (closedSubtopos _ (openSubterminal truePoint)).ι ∧
      IsLeftExact L ∧ (∀ o, IsInitial (sheavesOfSpace TwoPoints spaces.{0} : SSet.{1}) o →
        Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) o) ≅
          HomotopyCategory.mk (closedInitial truePoint))) ∧
      Nonempty ((sheafSections (closedInitial truePoint).1 truePoint) _⦋0⦌) ∧
      ¬ Nonempty ((sheafSections (closedInitial truePoint).1 ⊤) _⦋0⦌) := by
  obtain ⟨L, hL, hlex⟩ := exists_isLeftExact_reflection
    (isInfinityTopos_sheavesOfSpace TwoPoints) (openSubterminal truePoint)
  exact ⟨L, hL, hlex, fun o ho ↦ reflector_initial hL ho,
    nonempty_sheafSections_openSubterminal_iff.2 le_rfl,
    fun h ↦ false_notMem (nonempty_sheafSections_openSubterminal_iff.1 h trivial)⟩

end

end ClosedSubtoposLocalizationExamples
