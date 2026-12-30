module

public import HigherToposTheory.Chapter4.SimplicialWeightedCells
public import HigherToposTheory.Chapter1.EnrichedTensorConicalLimits

/-!
# Simplicially enriched attachment of a family of cells

The coproduct and pushout are taken in the category of simplicially enriched
functors. Evaluating them at an arrow gives the ordinary coproduct and pushout
of the tensors by its simplicial square weights.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category Limits MonoidalCategory MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory

universe s a h w

namespace HigherToposTheory.SimplicialArrowFactorization

noncomputable section

variable {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D]

abbrev ArrowFamilies (D : Type a) [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D] :=
  EnrichedFunctorCategory SSet.{s} (Arrows D) D

abbrev sourceFamily : ArrowFamilies D := of (endpoint .source)

abbrev targetFamily : ArrowFamilies D := of (endpoint .target)

section Attachment

variable (T : EnrichedTensors SSet.{s} D)
  {ι : Type w} {A B : ι → D} (i : ∀ j, A j ⟶ B j)
  [HasCoproducts.{w} (ArrowFamilies D)]

abbrev cellSourceFamily (j : ι) : ArrowFamilies D :=
  of (T.tensorRepresentable (arrowDiagram (i j)) (A j))

abbrev cellTargetFamily (j : ι) : ArrowFamilies D :=
  of (T.tensorRepresentable (arrowDiagram (i j)) (B j))

abbrev attachTop : ∐ cellSourceFamily T i ⟶ sourceFamily :=
  Sigma.desc fun j ↦ weightedTop T (i j)

abbrev attachBottom : ∐ cellTargetFamily T i ⟶ targetFamily :=
  Sigma.desc fun j ↦ weightedBottom T (i j)

abbrev attachCoefficient : ∐ cellSourceFamily T i ⟶ ∐ cellTargetFamily T i :=
  Limits.Sigma.map fun j ↦ weightedCoefficient T (i j)

theorem attach_commutes :
    attachTop T i ≫ universalArrow = attachCoefficient T i ≫ attachBottom T i := by
  apply Sigma.hom_ext
  intro j
  simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
  exact (weightedUniversalSquare T (i j)).w

variable [HasPushouts (ArrowFamilies D)]

/-- The enriched family obtained by adjoining all the tensor cells at once. -/
abbrev attached : ArrowFamilies D := pushout (attachTop T i) (attachCoefficient T i)

/-- The enriched natural inclusion of the input sources. -/
abbrev attachLeft : sourceFamily ⟶ attached T i := pushout.inl _ _

/-- The enriched natural map to the input targets. -/
def attachRight : attached T i ⟶ targetFamily :=
  pushout.desc universalArrow (attachBottom T i) (attach_commutes T i)

@[reassoc (attr := simp)]
theorem attachLeft_right : attachLeft T i ≫ attachRight T i = universalArrow :=
  pushout.inl_desc _ _ _

/-- The inclusion of one tensored cell into the family of pushouts. -/
abbrev attachCell (j : ι) : cellTargetFamily T i j ⟶ attached T i :=
  Sigma.ι _ j ≫ pushout.inr _ _

@[reassoc (attr := simp)]
theorem attachCell_right (j : ι) : attachCell T i j ≫ attachRight T i = weightedBottom T (i j) := by
  simp [attachRight]

@[reassoc]
theorem coefficient_attachCell (j : ι) :
    weightedCoefficient T (i j) ≫ attachCell T i j = weightedTop T (i j) ≫ attachLeft T i := by
  change weightedCoefficient T (i j) ≫ Sigma.ι (cellTargetFamily T i) j ≫
      pushout.inr (attachTop T i) (attachCoefficient T i) = _
  rw [← Sigma.ι_map_assoc (fun k ↦ weightedCoefficient T (i k)) j,
    ← pushout.condition, Sigma.ι_comp_desc_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the attachment yields the genuine pushout of the coproduct of tensor cells. -/
theorem evaluation_isPushout (f : Arrows D)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := SSet.{s}) (A := D) f)] :
    IsPushout (component (attachTop T i) f) (component (attachCoefficient T i) f)
      (component (attachLeft T i) f)
      (component (pushout.inr (attachTop T i) (attachCoefficient T i)) f) :=
  (IsPushout.of_hasPushout (attachTop T i) (attachCoefficient T i)).map (evaluation f)

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated left leg stays in any class closed under the indicated
coproducts and pushouts, provided each tensor of a generator does. -/
theorem attachLeft_mem (P : MorphismProperty D) [P.IsStableUnderCobaseChange]
    [P.IsStableUnderCoproductsOfShape ι] (f : Arrows D)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := SSet.{s}) (A := D) f)]
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := SSet.{s}) (A := D) f)]
    (hi : ∀ j, P (T.coefficientMap (i j) (squareWeight (i j) f))) :
    P (component (attachLeft T i) f) := by
  apply P.of_isPushout (evaluation_isPushout T i f)
  let E : ArrowFamilies D ⥤ D := evaluation f
  let S := Discrete.functor (cellSourceFamily T i)
  let U := Discrete.functor (cellTargetFamily T i)
  let m : S ⟶ U := Discrete.natTrans fun j ↦ weightedCoefficient T (i j.as)
  apply (isStableUnderColimitsOfShape_iff_colimitsOfShape_le P (Discrete ι)).1 inferInstance
  apply colimitsOfShape.mk' (S ⋙ E) (U ⋙ E)
    (E.mapCocone (colimit.cocone S)) (E.mapCocone (colimit.cocone U))
    (isColimitOfPreserves E (colimit.isColimit S)) (isColimitOfPreserves E (colimit.isColimit U))
    (Functor.whiskerRight m E)
  · rintro ⟨j⟩
    change P (component (weightedCoefficient T (i j)) f)
    simpa only [weightedCoefficient, component_homOfOrdinaryComponents] using hi j
  · rintro ⟨j⟩
    change E.map (Sigma.ι (cellSourceFamily T i) j) ≫ E.map (attachCoefficient T i) =
      E.map (weightedCoefficient T (i j)) ≫ E.map (Sigma.ι (cellTargetFamily T i) j)
    rw [← E.map_comp, ← E.map_comp]
    apply congrArg E.map
    exact Sigma.ι_map _ j

set_option backward.isDefEq.respectTransparency false in
/-- The vertex corresponding to a square supplies its ordinary extension
over the weighted successor. -/
theorem attach_lifts (j : ι) {f : Arrows D}
    {u : A j ⟶ f.toEnrichedFunctor.obj .source}
    {v : B j ⟶ f.toEnrichedFunctor.obj .target}
    (sq : CommSq u (i j) (originalArrow f) v) :
    ∃ l : B j ⟶ (attached T i).toEnrichedFunctor.obj f,
      i j ≫ l = u ≫ component (attachLeft T i) f ∧ l ≫ component (attachRight T i) f = v := by
  obtain ⟨z, hu, hv⟩ := exists_vertex_of_square T sq
  refine ⟨tensorVertex T (B j) z ≫ component (attachCell T i j) f, ?_, ?_⟩
  · have h := congrArg (fun m ↦ component m f) (coefficient_attachCell T i j)
    simp only [component_comp, weightedTop, weightedCoefficient, component_homOfOrdinaryComponents] at h
    simp only [attachCell, component_comp]
    rw [← assoc, ← tensorVertex_coefficientMap, assoc, h, ← assoc, hu]
  · have h := congrArg (fun m ↦ component m f) (attachCell_right T i j)
    simp only [component_comp, weightedBottom, component_homOfOrdinaryComponents] at h
    simp only [attachCell, component_comp]
    rw [assoc, h, hv]

end Attachment

end

end HigherToposTheory.SimplicialArrowFactorization
