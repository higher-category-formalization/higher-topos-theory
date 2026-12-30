module
import HigherToposTheory.Chapter5.FiniteCoproductCocompletion

/-!
Narrow-import witnesses for HTT Remark 5.5.8.16 (3). The collections of shapes and of relations are
exposed, so a `module` importer can unfold them.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

universe u v

namespace FiniteCoproductCocompletionImportTests

-- The empty simplicial set is a finite discrete shape.
example : finiteDiscreteShapes (nerve (Discrete PEmpty.{v + 1})) :=
  ⟨PEmpty, inferInstance, ⟨Iso.refl _⟩⟩

-- The relations grow with the collection of shapes.
example {𝒦 𝒦' : ObjectProperty SSet.{v}} (h : 𝒦 ≤ 𝒦') (C : SSet.{v}) :
    colimitDiagramsIndexedBy 𝒦 C ⊆ colimitDiagramsIndexedBy 𝒦' C :=
  fun _ hq ↦ ⟨h _ hq.1, hq.2⟩

-- Case (3) contains Proposition 5.5.8.15: finite coproduct preserving functors extend.
example {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} D)
    {f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D}
    (hf : PreservesColimitsIndexedBy finiteDiscreteShapes f) :
    ∃ g : (productPreservingPresheaves C : SSet.{u + 1}) ⟶ D,
      PreservesColimitsIndexedBy smallShapes.{u, u + 1} g ∧
        AreHomotopic (productPreservingYoneda C ≫ g) f :=
  (isFreeCocompletion_productPreservingYoneda_finiteDiscreteShapes hC).exists_extension hD
    (carriesToColimits_colimitDiagramsIndexedBy.2 hf)

end FiniteCoproductCocompletionImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.preservesColimitsIndexedBy_finiteDiscreteShapes_iff,
  ``HigherToposTheory.IsFreeCocompletion.of_iff,
  ``HigherToposTheory.admitsColimitsIndexedBy_smallShapes_productPreservingPresheaves]
