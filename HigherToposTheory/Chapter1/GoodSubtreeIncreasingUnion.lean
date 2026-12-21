module

public import HigherToposTheory.Chapter1.LowerCellSubtrees
public import HigherToposTheory.Chapter3.SourceWeakSaturation

/-!
# Increasing unions of good cell subtrees

Observation (i) of HTT Lemma A.2.6.9. The earlier-stage cocones have the actual
restricted colimits over the unions of the preceding vertex sets as their points.
-/

public section

open CategoryTheory Limits MorphismProperty Set

universe w v u

namespace HigherToposTheory.CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C]
  {R : C} {A : Type w} [PartialOrder A] [WellFoundedLT A] {S W : MorphismProperty C}
  [IsWeaklySaturated.{w} S] [IsWeaklySaturated.{w} (S ⊓ W)] [W.HasTwoOutOfThreeProperty]

/-- A good set of vertices is lower and its actual restricted root map belongs to W. -/
@[expose]
def Good (T : CellTree S R A) (W : MorphismProperty C) (B : Set A) : Prop :=
  IsLowerSet B ∧ W (colimit (restrict T.diagram B)).hom

variable (T : CellTree S R A)

omit [IsWeaklySaturated S] in
private theorem root_comp_inclusion {B E : Set A} (h : B ⊆ E) :
    (colimit (restrict T.diagram B)).hom ≫ (inclusion T.diagram h).right =
      (colimit (restrict T.diagram E)).hom :=
  Under.w (inclusion T.diagram h)

omit [IsWeaklySaturated (S ⊓ W)] in
theorem Good.inclusion_mem {B E : Set A} (hB : T.Good W B) (hE : T.Good W E)
    (h : B ⊆ E) : (S ⊓ W) (inclusion T.diagram h).right := by
  refine ⟨weakSaturation_le le_rfl _ (T.inclusion_mem_weakSaturation hB.1 hE.1 h), ?_⟩
  exact W.of_precomp _ _ hB.2 (by rw [root_comp_inclusion]; exact hE.2)

omit [IsWeaklySaturated S] [W.HasTwoOutOfThreeProperty] in
theorem good_empty : T.Good W (∅ : Set A) := by
  let f := T.emptyColimitIso.inv
  let : IsIso f.right := (Under.forget R).map_isIso f
  exact ⟨by simp [IsLowerSet], by
    rw [← T.emptyColimitIso_inv_right]
    exact (MorphismProperty.of_isIso (S ⊓ W) f.right).2⟩

section Union

variable {J : Type w} [LinearOrder J] [WellFoundedLT J]
  (stage : J → Set A) (mono : Monotone stage)

private abbrev before (j : J) : Set A := ⋃ i : Set.Iio j, stage i.val

private noncomputable def prefixCocone (j : J) :
    Cocone (earlierStages (stageDiagram T.diagram stage mono) j) :=
  stageCocone T.diagram (fun i : Set.Iio j ↦ stage i.val) (fun _ _ h ↦ mono h)
    (Set.subset_iUnion (fun i : Set.Iio j ↦ stage i.val))

private noncomputable def isColimit_prefixCocone (j : J) :
    IsColimit (prefixCocone T stage mono j) :=
  isColimit_stageUnionCocone T.diagram _ _

omit [IsWeaklySaturated S] [WellFoundedLT J] in
private theorem prefix_desc (j : J) :
    (isColimit_prefixCocone T stage mono j).desc
      ((Set.principalSegIio j).cocone (stageDiagram T.diagram stage mono)) =
        inclusion T.diagram (show before stage j ⊆ stage j from
          iUnion_subset (fun i ↦ mono i.property.le)) := by
  let hc := isColimit_prefixCocone T stage mono j
  apply hc.hom_ext
  intro i
  rw [hc.fac]
  change inclusion T.diagram (mono i.property.le) =
    inclusion T.diagram (Set.subset_iUnion (fun i : Set.Iio j ↦ stage i.val) i) ≫
      inclusion T.diagram _
  rw [inclusion_comp]

include mono in
private theorem good_iUnion_of_prefix
    (hStage : ∀ j, T.Good W (stage j)) (hPrefix : ∀ j, T.Good W (before stage j)) :
    T.Good W (⋃ j, stage j) := by
  have hStep (j : J) : (S ⊓ W) ((isColimit_prefixCocone T stage mono j).desc
      ((Set.principalSegIio j).cocone (stageDiagram T.diagram stage mono))).right := by
    rw [prefix_desc]
    exact Good.inclusion_mem T (hPrefix j) (hStage j) _
  have hSource : IsStableUnderSourceTransfiniteComposition.{w} (S ⊓ W) :=
    (isStableUnderSourceTransfiniteComposition_iff _).2 inferInstance
  exact ⟨isLowerSet_iUnion (fun j ↦ (hStage j).1),
    (hSource J _ _ (isColimit_prefixCocone T stage mono) _
      (isColimit_stageUnionCocone T.diagram stage mono) hStep).2⟩

include mono in
/-- An increasing well-ordered family of good lower subtrees has good union,
including when the index is empty or the stages are discontinuous. -/
theorem good_iUnion (hStage : ∀ j, T.Good W (stage j)) : T.Good W (⋃ j, stage j) := by
  apply good_iUnion_of_prefix T stage mono hStage
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    apply good_iUnion_of_prefix T (fun i : Set.Iio j ↦ stage i.val)
      (fun _ _ h ↦ mono h) (fun i ↦ hStage i.val)
    intro i
    have he : before (fun i : Set.Iio j ↦ stage i.val) i = before stage i.val := by
      ext a
      simp only [before, mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨⟨k.val.val, k.property⟩, hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨⟨⟨k.val, k.property.trans i.property⟩, k.property⟩, hk⟩
    rw [he]
    exact ih i.val i.property

end Union

end HigherToposTheory.CellTree
