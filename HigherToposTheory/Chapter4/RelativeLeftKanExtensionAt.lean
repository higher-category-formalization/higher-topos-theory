module

public import HigherToposTheory.Chapter4.FullInclusionKanExtension
public import HigherToposTheory.Chapter4.RelativeColimits

/-!
# Relative left Kan extensions at one object

[HTT Definition 4.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=289)
(April 9, 2017, printed pp. 271–272) first says when a functor `F` on `B` is a `p`-left Kan
extension of its restriction to a full subcategory at a single object `x`. The cone induced
on the comma object over `x` must exhibit `F x` as a `p`-colimit in the sense of
Definition 4.3.1.1. The global notion asks for this at every object, and the reference to `p`
is dropped when its target is a point.

`IsRelativeLeftKanExtensionAt` is this condition at one object. This module compares it with
`IsPointwiseRelativeLeftKanExtension`, which also records the two commutative triangles of the
printed diagram, and with the absolute `FullInclusionKanExtension.IsPointwiseLeftKan`.
Remark 4.3.2.3 says that the condition holds at every object of the full subcategory.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

variable {B D E : SSet.{u}} (P : ObjectProperty B.HomotopyCategory)

/-- **HTT Definition 4.3.2.2 at one object.** The map `F` is a `p`-left Kan extension at `x` of
its restriction to the full subcategory on `P` when the induced cone on the comma object over
`x` is a `p`-colimit diagram. HTT uses this for an inner fibration `p` of quasicategories. -/
@[expose]
def IsRelativeLeftKanExtensionAt (p : D ⟶ E) (F : B ⟶ D) (x : B _⦋0⦌) : Prop :=
  HigherToposTheory.IsRelativeColimitDiagram p (inducedCommaCone P F x)

variable {P}

/-- The condition at one object agrees with the relative colimit test used in the
construction of pointwise extensions. -/
theorem isRelativeLeftKanExtensionAt_iff {p : D ⟶ E} {F : B ⟶ D} {x : B _⦋0⦌} :
    IsRelativeLeftKanExtensionAt P p F x ↔
      IsRelativeColimitDiagram p (inducedCommaCone P F x) := by
  rw [IsRelativeLeftKanExtensionAt, isRelativeColimitDiagram_iff_shared,
    ← isRelativeColimitDiagram_iff_rlp]

/-- **HTT Definition 4.3.2.2.** For a commutative diagram with original map `F₀` and base map
`G`, the extension `F` is a `p`-left Kan extension of `F₀` exactly when it is one at every
object. -/
theorem isPointwiseRelativeLeftKanExtension_iff_forall
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {p : D ⟶ E} {G : B ⟶ E} {F : B ⟶ D}
    (hF : (fullSubcategory B P).ι ≫ F = F₀) (hG : F ≫ p = G) :
    IsPointwiseRelativeLeftKanExtension P F₀ p G F ↔
      ∀ x, IsRelativeLeftKanExtensionAt P p F x :=
  ⟨fun h x ↦ isRelativeLeftKanExtensionAt_iff.2 (h.pointwise x),
    fun h ↦ ⟨hF, hG, fun x ↦ isRelativeLeftKanExtensionAt_iff.1 (h x)⟩⟩

/-- **HTT Remark 4.3.2.3.** The condition holds at every object of the full subcategory. -/
theorem isRelativeLeftKanExtensionAt_of_mem [B.Quasicategory] [E.Quasicategory]
    (p : D ⟶ E) [SSet.InnerFibration p] (F : B ⟶ D) {x : B _⦋0⦌}
    (hx : x ∈ (fullSubcategory B P).obj (op ⦋0⦌)) :
    IsRelativeLeftKanExtensionAt P p F x :=
  isRelativeLeftKanExtensionAt_iff.2 (isRelativeColimitDiagram_inducedCommaCone_of_included F x
    ((mem_fullSubcategory_iff_forall_vertexAt P x).1 hx 0))

/-- **HTT Definition 4.3.2.2** over a point, at one object. The induced cone is then a colimit
diagram. -/
theorem isRelativeLeftKanExtensionAt_stdSimplexZero_iff {F : B ⟶ D} {x : B _⦋0⦌} :
    IsRelativeLeftKanExtensionAt P (SSet.stdSimplex.isTerminalObj₀.from D) F x ↔
      IsColimitDiagram (inducedCommaCone P F x) :=
  isRelativeColimitDiagram_stdSimplexZero_iff _

/-- **HTT Definition 4.3.2.2** over a point. A relative left Kan extension of `F₀` is an
extension of `F₀` that is pointwise left Kan in the absolute sense. -/
theorem isPointwiseRelativeLeftKanExtension_stdSimplexZero_iff
    {F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D} {F : B ⟶ D} :
    IsPointwiseRelativeLeftKanExtension P F₀ (SSet.stdSimplex.isTerminalObj₀.from D)
        (SSet.stdSimplex.isTerminalObj₀.from B) F ↔
      (fullSubcategory B P).ι ≫ F = F₀ ∧ FullInclusionKanExtension.IsPointwiseLeftKan P F := by
  have h (hF : (fullSubcategory B P).ι ≫ F = F₀) :=
    (isPointwiseRelativeLeftKanExtension_iff_forall hF
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (SSet.stdSimplex.isTerminalObj₀.from B))).trans
        (forall_congr' fun _ ↦ isRelativeLeftKanExtensionAt_stdSimplexZero_iff)
  exact ⟨fun H ↦ ⟨H.prefix_eq, (h H.prefix_eq).1 H⟩, fun H ↦ (h H.1).2 H.2⟩

end HigherToposTheory.PointwiseKanExtension
