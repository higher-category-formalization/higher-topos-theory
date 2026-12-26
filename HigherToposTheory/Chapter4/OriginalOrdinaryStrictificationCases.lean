module

public import HigherToposTheory.Chapter1.ReedyModelStructure
public import HigherToposTheory.Chapter4.OriginalOrdinaryStrictification
import HigherToposTheory.Chapter4.OrdinaryReedyFibrantReplacement

/-!
# Original strictification for ordinary Reedy diagrams

For these instances of [HTT Remark 1.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=56),
the ordinary replacement applies to the actual cofibrant strictification, yielding
a representative in the original bifibrant nerve.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory.OriginalOrdinaryStrictification

universe u v w

variable {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- A diagram on a small Reedy category with trivial distinguished endomorphisms
has a strict pointwise bifibrant representative in the original model category. -/
theorem exists_strict_of_reedy {I : Type u} [SmallCategory I] {R : ReedyCategory I}
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    (hR : R.HasTrivialEndomorphisms) (hA : IsSimplicialModelCategory.{u} A)
    (p : (SSet.uliftFunctor.{v,u}).obj (nerve I) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (G : I ⥤ A) (hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)),
      AreHomotopic p (bifibrantDiagramNerve (pointwiseBifibrantDiagram G hG)) := by
  apply exists_strict_of_compatibleReplacement hA p
  obtain ⟨G, i, hf, hi⟩ := ReedyCategory.exists_pointwiseFibrantReplacement hR
    (cofibrantStrictification hA p).strict
  exact ⟨G, i, hf, fun j ↦ (mem_trivialCofibrations_iff _).2 (hi j)⟩

end HigherToposTheory.OriginalOrdinaryStrictification
