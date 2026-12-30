module

public import HigherToposTheory.Chapter5.IndFinitePosetDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# Level representations of chains of Ind-objects

Let `C` be a small `∞`-category. An object of `Ind_κ(C)` is a small `κ`-filtered colimit of objects
of `C`. For an arrow `x ⟶ y` of Ind-objects one can choose such presentations of `x` and `y` with
the same index category `K`, so that the arrow is the colimit of a `K`-diagram of arrows in `C`. In
the theory of pro-objects this is called a level representation. We deduce it, for chains of any
finite length, from the results on diagrams indexed by a finite poset.

By HTT Warning 5.3.5.16 the corresponding statement for endomorphisms `x ⟶ x`, with an endomorphism
in `C` for each index, is false. An endomorphism is a diagram on a simplicial set with one vertex
and one nondegenerate edge, which is not the nerve of a poset.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u v

namespace IndFinitePosetDiagramExamples

noncomputable section

/-- A chain of `n` composable arrows of Ind-objects is the colimit of a small `κ`-filtered diagram
of chains in `C`. At each vertex `i` this diagram presents the `i`-th object of the chain, and the
index category does not depend on `i`. -/
theorem exists_levelRepresentation {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) {n : ℕ} (f : Δ[n] ⟶ (indObjects C κ : SSet.{u + 1})) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (φ : K ⟶ (ihom Δ[n]).obj ((SSet.uliftFunctor.{u + 1, u}).obj C))
      (q : simplicialRightCone K ⟶ (ihom Δ[n]).obj (indObjects C κ : SSet.{u + 1})),
      IsKappaFiltered K κ ∧
      simplicialRightConeDiagram.app K ≫ q = φ ≫ (ihom Δ[n]).map (indYonedaEmbedding C κ hκ) ∧
      colimitConeApex q = functionSpaceVertexEquiv _ _ f ∧ IsColimitDiagram q ∧
      ∀ i : (Δ[n] : SSet.{u + 1}) _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex i _) := by
  obtain ⟨K, hK, φ, q, hfilt, hφ, hf, hq⟩ := isSmallFilteredColimitOf_ihom_indYonedaEmbedding C hκ
    (stdSimplex.isoNerve.{u + 1} n).symm (functionSpaceVertexEquiv _ _ f)
  refine ⟨K, hK, φ, q, hfilt, hφ, hf, hq, (isColimitDiagram_functorSimplicialSet_iff q
    fun i ↦ ?_).1 hq⟩
  exact (hasSmallKappaFilteredColimits_indObjects C hκ).exists_colimit hfilt _

/-- The objects `f i` of a chain `f` of Ind-objects are the colimits of the diagrams
`φ i : K ⟶ C` on one small `κ`-filtered `∞`-category `K`, where the `φ i` are the vertices of one
map `φ : K ⟶ Fun(Δⁿ, C)`. For `n = 1` this presents the two ends of an arrow of Ind-objects by the
two ends of a diagram of arrows. -/
theorem exists_common_index {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) {n : ℕ} (f : Δ[n] ⟶ (indObjects C κ : SSet.{u + 1})) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (φ : K ⟶ (ihom Δ[n]).obj ((SSet.uliftFunctor.{u + 1, u}).obj C)), IsKappaFiltered K κ ∧
      ∀ i, ∃ r : simplicialRightCone K ⟶ (indObjects C κ : SSet.{u + 1}),
        simplicialRightConeDiagram.app K ≫ r =
            (φ ≫ evalAtVertex i _) ≫ indYonedaEmbedding C κ hκ ∧
          colimitConeApex r = f.app (op ⦋0⦌) i ∧ IsColimitDiagram r := by
  obtain ⟨K, hK, φ, q, hfilt, hφ, hf, -, hq⟩ := exists_levelRepresentation hκ f
  refine ⟨K, hK, φ, hfilt, fun i ↦ ⟨q ≫ evalAtVertex i _, ?_, ?_, hq i⟩⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalAtVertex i _) hφ).trans (by
      rw [Category.assoc, ihom_map_comp_evalAtVertex, Category.assoc]))
  · have h : colimitConeApex (q ≫ evalAtVertex i _) =
        (evalAtVertex i _).app (op ⦋0⦌) (colimitConeApex q) :=
      (congrArg SSet.yonedaEquiv
        (Category.assoc (simplicialRightConePoint.app K) q _).symm).trans
          (SSet.yonedaEquiv_comp _ _)
    exact h.trans ((congrArg _ hf).trans (evalAtVertex_app_functionSpaceVertexEquiv f i))

end

end IndFinitePosetDiagramExamples
