module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndViaUnstraightening
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndRepresentability
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Diagram edges for classified end sections

The open step of the classified end readback asks for a diagram edge whose
classified evaluation section is homotopic over the lifted product base to a
given section of the original end. A homotopy between two points of the literal
end is already a homotopy over the original base `K × Kᵒᵖ` of the corresponding
maps of right fibrations. Hence the edge exists as soon as the original
comparison `rightTransformationsToEnd Z E` is surjective on homotopy classes of
points. This holds in particular whenever it has a homotopy inverse, which by
`endOverDiagrams_isFinal_iff` is equivalent to finality of the specified identity
in the right fibration of ends over the diagram quasicategory
([GHN, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16)).
-/

public section

set_option autoImplicit false

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {K C : SSet.{u}} {Z E : K ⟶ C}

set_option backward.isDefEq.respectTransparency false in
/-- A homotopy between two points of the literal end gives a homotopy over the
original two-variable base between the two original sections. The cylinder is
the entire family read through `endFamilyEquiv`. -/
theorem originalEndSection_homotopicOver_of_homotopy
    {s t : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E} (H : SSet.Homotopy s t) :
    SimplicialHomotopicOver (originalEndSection s) (originalEndSection t) := by
  let P := endSourceFibration K
  let F := endFamilyEquiv Z E ((Δ[0] : SSet.{u}) ⊗ Δ[1]) H.h
  let c : P.left ⊗ (Δ[1] : SSet.{u}) ⟶ P.left ⊗ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) :=
    P.left ◁ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have endpoint (i : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1])
      (j : P.left ⟶ P.left ⊗ (Δ[1] : SSet.{u})) (w : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
      (hw : i ≫ H.h = w)
      (hij : j ≫ c = lift (𝟙 P.left) (stdSimplex.isTerminalObj₀.from P.left) ≫ P.left ◁ i) :
      j ≫ c ≫ F.val = (originalEndSection w).left := by
    rw [originalEndSection_left, ← hw, endFamilyEquiv_comp_parameter, ← Category.assoc, hij,
      Category.assoc]
    rfl
  refine ⟨simplicialHomotopyOfCylinder (c ≫ F.val) ?_ ?_, ?_⟩
  · refine endpoint ι₀ ι₀ s H.h₀ ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [c]
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [c, ι₀]
  · refine endpoint ι₁ ι₁ t H.h₁ ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [c]
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [c, ι₁]
  · change (c ≫ F.val) ≫ (endTargetFibration Z E).hom = fst P.left Δ[1] ≫ P.hom
    rw [Category.assoc, F.property, ← Category.assoc, whiskerLeft_fst]

set_option backward.isDefEq.respectTransparency false in
/-- Conversely, a homotopy over the original base between two original
sections is a homotopy between the corresponding points of the literal end. -/
theorem homotopy_of_originalEndSection_homotopicOver
    {s t : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E}
    (h : SimplicialHomotopicOver (originalEndSection s) (originalEndSection t)) :
    Nonempty (SSet.Homotopy s t) := by
  obtain ⟨H, hH⟩ := h
  let P := endSourceFibration K
  let Q := endTargetFibration Z E
  let F : SliceParameterizedMap P Q ((Δ[0] : SSet.{u}) ⊗ Δ[1]) :=
    ⟨P.left ◁ snd _ _ ≫ H.h, by
      rw [Category.assoc, hH, ← Category.assoc, whiskerLeft_fst]⟩
  let k := (endFamilyEquiv Z E _).symm F
  have hpoint (w : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
      (endFamilyEquiv Z E Δ[0] w).val = fst P.left Δ[0] ≫ (originalEndSection w).left := by
    rw [originalEndSection_left, ← Category.assoc]
    have : fst P.left (Δ[0] : SSet.{u}) ≫
        lift (𝟙 (twistedArrow K)) (stdSimplex.isTerminalObj₀.from (twistedArrow K)) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact (Category.assoc _ _ _).trans ((congrArg _ (lift_fst _ _)).trans (Category.comp_id _))
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [this, Category.id_comp]
  have endpoint (i : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1])
      (j : P.left ⟶ P.left ⊗ (Δ[1] : SSet.{u})) (w : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
      (hj : j ≫ H.h = (originalEndSection w).left)
      (hij : P.left ◁ (i ≫ snd _ _) = fst P.left Δ[0] ≫ j) :
      i ≫ k = w := by
    apply (endFamilyEquiv Z E Δ[0]).injective
    apply Subtype.ext
    rw [endFamilyEquiv_comp_parameter, Equiv.apply_symm_apply, hpoint]
    change P.left ◁ i ≫ P.left ◁ snd _ _ ≫ H.h = _
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hij, Category.assoc, hj]
  refine ⟨simplicialHomotopyOfCylinder k ?_ ?_⟩
  · refine endpoint _ ι₀ s H.h₀ ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [whiskerLeft_snd, Category.assoc, ι₀_snd, SSet.comp_const]
  · refine endpoint _ ι₁ t H.h₁ ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [whiskerLeft_snd, Category.assoc, ι₁_snd, SSet.comp_const]

/-- Homotopy over the original base of two original sections is exactly
homotopy of the two points of the literal end. -/
theorem originalEndSection_homotopicOver_iff
    (s t : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    SimplicialHomotopicOver (originalEndSection s) (originalEndSection t) ↔
      Nonempty (SSet.Homotopy s t) :=
  ⟨homotopy_of_originalEndSection_homotopicOver,
    fun ⟨H⟩ ↦ originalEndSection_homotopicOver_of_homotopy H⟩

/-- Every point of the original right mapping space is the test point of the
diagram edge it represents. -/
theorem diagramEdgeRightTransformation_vertex
    (t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E) :
    diagramEdgeRightTransformation
        ((rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E))
          (SSet.yonedaEquiv t)) = t := by
  simp only [diagramEdgeRightTransformation, Equiv.symm_apply_apply]

/-- If a point of the original right mapping space is sent to a point
homotopic to `s`, the diagram edge it represents classifies `s`. -/
theorem classifiedEndSectionMatchesEdge_of_homotopy [K.Quasicategory] [C.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E)
    (H : SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) s) :
    ClassifiedEndSectionMatchesEdge s
      ((rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E))
        (SSet.yonedaEquiv t)) := by
  rw [classifiedEndSectionMatchesEdge_iff, diagramEdgeRightTransformation_vertex]
  let eq := isEquiv_homotopicOver (P := endSourceFibration K) (rightFibrations_endTarget Z E)
  exact eq.symm (originalEndSection_homotopicOver_of_homotopy H)

/-- The open existential holds for `s` as soon as `s` is in the image of the
original comparison up to homotopy. -/
theorem exists_classifiedEndSectionMatchesEdge_of_exists_homotopy
    [K.Quasicategory] [C.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (h : ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) s)) :
    ∃ e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E),
      ClassifiedEndSectionMatchesEdge s e := by
  obtain ⟨t, ⟨H⟩⟩ := h
  exact ⟨_, classifiedEndSectionMatchesEdge_of_homotopy s t H⟩

/-- The classified comparison for a specified edge is exactly a homotopy, in
the literal end, from the given point to the point of that edge. -/
theorem classifiedEndSectionMatchesEdge_iff_homotopy [K.Quasicategory] [C.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E)) :
    ClassifiedEndSectionMatchesEdge s e ↔
      Nonempty (SSet.Homotopy s (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E)) :=
  (classifiedEndSectionMatchesEdge_iff s e).trans (originalEndSection_homotopicOver_iff _ _)

/-- The open existential for `s` is equivalent to `s` lying in the image of
the original comparison `rightTransformationsToEnd Z E` up to homotopy. -/
theorem exists_classifiedEndSectionMatchesEdge_iff [K.Quasicategory] [C.Quasicategory]
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    (∃ e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E),
      ClassifiedEndSectionMatchesEdge s e) ↔
      ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
        Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) s) := by
  refine ⟨fun ⟨e, he⟩ ↦ ⟨diagramEdgeRightTransformation e, ?_⟩,
    exists_classifiedEndSectionMatchesEdge_of_exists_homotopy s⟩
  let eq := isEquiv_homotopicOver (P := endSourceFibration K) (rightFibrations_endTarget Z E)
  exact homotopy_of_originalEndSection_homotopicOver
    (eq.symm ((classifiedEndSectionMatchesEdge_iff s e).1 he))

/-- A homotopy inverse to the original end comparison supplies the diagram
edge for every section of the end. -/
theorem exists_classifiedEndSectionMatchesEdge_of_inverse
    [K.Quasicategory] [C.Quasicategory]
    (h : HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E))
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E),
      ClassifiedEndSectionMatchesEdge s e := by
  obtain ⟨g, _, ⟨H⟩⟩ := h
  refine exists_classifiedEndSectionMatchesEdge_of_exists_homotopy s ⟨s ≫ g, ⟨?_⟩⟩
  refine simplicialHomotopyOfCylinder ((s ▷ Δ[1]) ≫ H.h) ?_ ?_
  · rw [SSet.ι₀_comp_assoc, H.h₀, Category.assoc]
  · rw [SSet.ι₁_comp_assoc, H.h₁, Category.comp_id]

/-- Finality of the specified identity in the right fibration of ends over
the diagram quasicategory supplies the diagram edge for every section of
every end with that target. -/
theorem exists_classifiedEndSectionMatchesEdge_of_isFinal
    [K.Quasicategory] [C.Quasicategory]
    (h : IsFinal (endOverDiagrams E) (SSet.yonedaEquiv (endOverDiagramsIdentity E)))
    (Z : K ⟶ C) (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ e : ((ihom K).obj C).Edge (diagramVertex Z) (diagramVertex E),
      ClassifiedEndSectionMatchesEdge s e :=
  exists_classifiedEndSectionMatchesEdge_of_inverse ((endOverDiagrams_isFinal_iff E).1 h Z) s

end

end HigherToposTheory.WeakExponentialLimit
