module

public import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
public import HigherToposTheory.Chapter4.FullSubcategoryComma
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import all HigherToposTheory.Chapter1.SimplicialCones
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# The canonical density cone of the printed Yoneda embedding

[HTT Lemma 5.1.5.3, printed p. 325](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=343)
uses the slice of the representables over the original presheaf. The comma
pullback retains the whole family of arrows into that presheaf, and the
joined evaluation gives the cone on the nose.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open PointwiseKanExtension

noncomputable section

/-- The presheaf quasicategory given by the target of the printed Yoneda map. -/
abbrev printedPresheaves (A : SSet.{u}) : SSet.{u+1} :=
  (ihom ((SSet.uliftFunctor.{u+1,u}).obj A.op)).obj spaces.{u}

/-- The original slice of the Yoneda map over the presheaf `X`. -/
abbrev printedYonedaDensityIndex (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) : SSet.{u+1} :=
  relativeLink (printedYonedaEmbedding A) (SSet.const (X := (Δ[0] : SSet.{u+1})) X)

/-- The canonical diagram on the slice is the source projection followed by Yoneda. -/
abbrev printedYonedaDensityDiagram (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    printedYonedaDensityIndex A X ⟶ printedPresheaves A :=
  linkProjection (printedYonedaEmbedding A) (SSet.const (X := (Δ[0] : SSet.{u+1})) X) ≫
    printedYonedaEmbedding A

/-- The joined evaluation of the actual slice of Yoneda gives the canonical cone. -/
abbrev printedYonedaDensityCone (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    simplicialRightCone (printedYonedaDensityIndex A X) ⟶ printedPresheaves A :=
  linkEvaluation (printedYonedaEmbedding A) (SSet.const (X := (Δ[0] : SSet.{u+1})) X)

@[reassoc]
theorem printedYonedaDensityCone_diagram (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    simplicialRightConeDiagram.app (printedYonedaDensityIndex A X) ≫ printedYonedaDensityCone A X =
      printedYonedaDensityDiagram A X :=
  linkEvaluation_inl _ _

@[reassoc]
theorem printedYonedaDensityCone_apex (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    simplicialRightConePoint.app (printedYonedaDensityIndex A X) ≫ printedYonedaDensityCone A X =
      SSet.const (X := (Δ[0] : SSet.{u+1})) X :=
  linkEvaluation_inr _ _

/-- The full subcategory on the actual images of the original vertices. -/
abbrev printedYonedaRepresentables (A : SSet.{u}) :=
  fullVertexImage (printedYonedaEmbedding A)

/-- The canonical cone on the representable full subcategory over the same presheaf. -/
abbrev printedYonedaRepresentableCone (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    simplicialRightCone
      (relativeLink (printedYonedaRepresentables A).ι (SSet.const (X := (Δ[0] : SSet.{u+1})) X)) ⟶
      printedPresheaves A :=
  linkEvaluation (printedYonedaRepresentables A).ι (SSet.const (X := (Δ[0] : SSet.{u+1})) X)

private theorem printedYonedaImage_square (A : SSet.{u}) :
    printedYonedaEmbedding A ≫ 𝟙 (printedPresheaves A) =
      toFullVertexImage (printedYonedaEmbedding A) ≫ (printedYonedaRepresentables A).ι := by
  rw [Category.comp_id, toFullVertexImage_ι]

/-- The literal slice map from the original Yoneda index to its representable image. -/
def printedYonedaDensityToRepresentables (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    printedYonedaDensityIndex A X ⟶
      relativeLink (printedYonedaRepresentables A).ι (SSet.const (X := (Δ[0] : SSet.{u+1})) X) :=
  linkPostcomp (printedYonedaImage_square A)
    (Category.comp_id (SSet.const (X := (Δ[0] : SSet.{u+1})) X : Δ[0] ⟶ printedPresheaves A))

/-- The two cones agree on the whole joined parameter, through the original slice map. -/
theorem printedYonedaDensityToRepresentables_evaluation (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) :
    simplicialRightConeFunctor.map (printedYonedaDensityToRepresentables A X) ≫
        printedYonedaRepresentableCone A X = printedYonedaDensityCone A X := by
  unfold printedYonedaDensityToRepresentables
  change simplicialJoinBifunctor.map
      (linkPostcomp (printedYonedaImage_square A)
        (Category.comp_id (SSet.const (X := (Δ[0] : SSet.{u+1})) X : Δ[0] ⟶ printedPresheaves A)) ×ₘ
        𝟙 (Δ[0] : SSet.{u+1})) ≫
      linkEvaluation (printedYonedaRepresentables A).ι (SSet.const (X := (Δ[0] : SSet.{u+1})) X) =
    linkEvaluation (printedYonedaEmbedding A) (SSet.const (X := (Δ[0] : SSet.{u+1})) X)
  rw [linkPostcomp_evaluation, Category.comp_id]

/-- For a quasicategory index, the actual slice map is a categorical equivalence. -/
theorem categoricalEquivalences_printedYonedaDensityToRepresentables (A : SSet.{u}) [A.Quasicategory]
    (X : (printedPresheaves A) _⦋0⦌) :
    SSet.categoricalEquivalences (printedYonedaDensityToRepresentables A X) := by
  let : ((SSet.uliftFunctor.{u+1,u}).obj A).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h := (isCategoricalEquivalence_toFullVertexImage_iff (printedYonedaEmbedding A)).2
    (printedYonedaEmbedding_isFullyFaithful A)
  exact categoricalEquivalences_linkPostcomp (printedYonedaImage_square A)
    (Category.comp_id (SSet.const (X := (Δ[0] : SSet.{u+1})) X : Δ[0] ⟶ printedPresheaves A))
    h.categoricalEquivalences (SSet.categoricalEquivalences.id_mem _)

/-- The colimit condition for the full representable slice is detected by the
same cone on the original Yoneda index. -/
theorem isColimitDiagram_printedYonedaRepresentableCone_iff (A : SSet.{u}) [A.Quasicategory]
    (X : (printedPresheaves A) _⦋0⦌) :
    IsColimitDiagram (printedYonedaRepresentableCone A X) ↔
      IsColimitDiagram (printedYonedaDensityCone A X) := by
  let m := printedYonedaDensityToRepresentables A X
  have hm := categoricalEquivalences_printedYonedaDensityToRepresentables A X
  have hc := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences m hm)
  have h := isColimitDiagram_restrict_iff hc (printedYonedaRepresentableCone A X)
  change IsColimitDiagram (printedYonedaRepresentableCone A X) ↔
    IsColimitDiagram
      (simplicialRightConeFunctor.map m ≫ printedYonedaRepresentableCone A X) at h
  exact h.trans (Iff.of_eq (congrArg
    (fun c : simplicialRightCone (printedYonedaDensityIndex A X) ⟶ printedPresheaves A ↦
      IsColimitDiagram c)
    (printedYonedaDensityToRepresentables_evaluation A X)))

/-- The evaluation of the original cone at a vertex uses literal precomposition
of each presheaf with that vertex. -/
abbrev printedYonedaDensityEvaluation (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌)
    (s : ((SSet.uliftFunctor.{u+1,u}).obj A.op) _⦋0⦌) :
    simplicialRightCone (printedYonedaDensityIndex A X) ⟶ spaces.{u} :=
  printedYonedaDensityCone A X ≫ evalAtVertex s spaces.{u}

/-- The geometric criterion for the actual density cone. At each original
evaluation vertex it tests the base restriction of the actual pointed-space
left fibration over that cone. -/
theorem isColimitDiagram_printedYonedaDensityCone_iff_geometric (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌) [FunctorToTypes.Small.{u} (printedYonedaDensityIndex A X)] :
    IsColimitDiagram (printedYonedaDensityCone A X) ↔
      ∀ s : ((SSet.uliftFunctor.{u+1,u}).obj A.op) _⦋0⦌,
        simplicialGeometricWeakEquivalences
          (pullback.fst (pullback.snd pointedSpacesProjection (printedYonedaDensityEvaluation A X s))
            (simplicialRightConeDiagram.app (printedYonedaDensityIndex A X))) := by
  let K := printedYonedaDensityIndex A X
  let c := printedYonedaDensityCone A X
  have h (s : ((SSet.uliftFunctor.{u+1,u}).obj A.op) _⦋0⦌) :
      ∃ c' : simplicialRightCone K ⟶ spaces.{u},
        simplicialRightConeDiagram.app K ≫ c' =
          (simplicialRightConeDiagram.app K ≫ c) ≫ evalAtVertex s spaces.{u} ∧
        IsColimitDiagram c' :=
    exists_colimitDiagram_spaces _
  refine (isColimitDiagram_functorSimplicialSet_iff c h).trans (forall_congr' fun s ↦ ?_)
  exact isColimitDiagram_iff_geometric_pointedBaseInclusion (printedYonedaDensityEvaluation A X s)

/-- The geometric condition suffices for density without requiring the literal
slice to be degreewise small. Each evaluated cone supplies its own colimit. -/
theorem isColimitDiagram_printedYonedaDensityCone_of_geometric (A : SSet.{u})
    (X : (printedPresheaves A) _⦋0⦌)
    (h : ∀ s : ((SSet.uliftFunctor.{u+1,u}).obj A.op) _⦋0⦌,
      simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd pointedSpacesProjection (printedYonedaDensityEvaluation A X s))
          (simplicialRightConeDiagram.app (printedYonedaDensityIndex A X)))) :
    IsColimitDiagram (printedYonedaDensityCone A X) := by
  have he (s : ((SSet.uliftFunctor.{u+1,u}).obj A.op) _⦋0⦌) :
      IsColimitDiagram (printedYonedaDensityEvaluation A X s) :=
    isColimitDiagram_of_geometric_pointedBaseInclusion _ (h s)
  exact (isColimitDiagram_functorSimplicialSet_iff (printedYonedaDensityCone A X)
    (fun s ↦ ⟨printedYonedaDensityEvaluation A X s, Category.assoc _ _ _ |>.symm, he s⟩)).2 he

end
end HigherToposTheory
end
