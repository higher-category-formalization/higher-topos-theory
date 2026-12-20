module

public import HigherToposTheory.Chapter1.CompactCellSubtrees
import HigherToposTheory.Chapter1.IdempotentChainDescent
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# Descent of compatible idempotents on cell trees

[HTT Lemma A.1.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=821)
(April 2017, printed pp. 803–804) descends two idempotents to a common
small lower support. Apply sequential descent to the diagram of actual
inclusions from the intersection stages to the full stages.
-/

public section

open CategoryTheory Limits

universe j w v u

namespace HigherToposTheory.CellTree

section StagePairs

variable {A : Type w} [PartialOrder A] {D : Type u} [Category.{v} D]
  [HasColimitsOfSize.{w,w} D] (F : A ⥤ D) (B : Set A)
  {J : Type j} [PartialOrder J] (stage : J → Set A) (monotone : Monotone stage)

omit [PartialOrder A] in
include monotone in
private theorem interStage_mono : Monotone (fun i ↦ B ∩ stage i) :=
  fun _ _ h _ ha ↦ ⟨ha.1, monotone h ha.2⟩

/-- The inclusion of the intersection into each stage, with the canonical transition squares. -/
private noncomputable abbrev stagePairs : J ⥤ Arrow D where
  obj i := Arrow.mk (inclusion F (Set.inter_subset_right : B ∩ stage i ⊆ stage i))
  map f := Arrow.homMk (inclusion F (interStage_mono B stage monotone (leOfHom f)))
    (inclusion F (monotone (leOfHom f))) (by simp)
  map_id i := Arrow.hom_ext _ _ (inclusion_refl F _) (inclusion_refl F _)
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (inclusion_comp F (interStage_mono B stage monotone (leOfHom f))
        (interStage_mono B stage monotone (leOfHom g))).symm
    · exact (inclusion_comp F (monotone (leOfHom f)) (monotone (leOfHom g))).symm

/-- The cocone of canonical inclusions into sets containing the corresponding stages. -/
private noncomputable abbrev stagePairCocone {K E : Set A} (hKE : K ⊆ E)
    (left : ∀ i, B ∩ stage i ⊆ K) (right : ∀ i, stage i ⊆ E) :
    Cocone (stagePairs F B stage monotone) where
  pt := Arrow.mk (inclusion F hKE)
  ι.app i := Arrow.homMk (inclusion F (left i)) (inclusion F (right i)) (by
    change inclusion F (left i) ≫ inclusion F hKE =
      inclusion F Set.inter_subset_right ≫ inclusion F (right i)
    simp)
  ι.naturality i k f := by
    apply Arrow.hom_ext
    · change inclusion F (interStage_mono B stage monotone (leOfHom f)) ≫ inclusion F (left k) =
        inclusion F (left i) ≫ 𝟙 _
      simp
    · change inclusion F (monotone (leOfHom f)) ≫ inclusion F (right k) =
        inclusion F (right i) ≫ 𝟙 _
      simp

/-- Directed covers compute the arrow colimit by the actual restricted colimits at both ends. -/
private noncomputable def isColimit_stagePairCocone [IsDirectedOrder J] {K E : Set A}
    (hKE : K ⊆ E) (left : ∀ i, B ∩ stage i ⊆ K) (right : ∀ i, stage i ⊆ E)
    (coverLeft : ∀ a : K, ∃ i, a.val ∈ B ∩ stage i)
    (coverRight : ∀ a : E, ∃ i, a.val ∈ stage i) :
    IsColimit (stagePairCocone F B stage monotone hKE left right) := by
  change IsColimit (C := Comma (𝟭 D) (𝟭 D)) _
  apply Comma.fstSndJointlyReflectColimit
  · exact isColimit_stageCocone F (fun i ↦ B ∩ stage i) (interStage_mono B stage monotone)
      left coverLeft
  · exact isColimit_stageCocone F stage monotone right coverRight

end StagePairs

/-- Compatible idempotents on the restricted colimit over a lower set and on the total
colimit descend to the intersection and total colimits of one small lower support.
All three squares use the actual inclusions under the original root. -/
theorem IsKappaGood.exists_idempotent_pair_descent
    {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C] [LocallySmall.{w} C]
    {A : Type w} [PartialOrder A] [WellFoundedLT A] {S : MorphismProperty C} {X : C}
    {T : CellTree S X A} {κ : Cardinal.{w}} [Fact κ.IsRegular]
    (hT : T.IsKappaGood κ) (hκ : Cardinal.aleph0 < κ)
    (B : LowerSet A) {seed : Set A} (hseed : HasCardinalLT seed κ)
    {tB : colimit (restrict T.diagram (B : Set A)) ⟶ colimit (restrict T.diagram (B : Set A))}
    {tA : colimit (restrict T.diagram Set.univ) ⟶ colimit (restrict T.diagram Set.univ)}
    (htB : tB ≫ tB = tB) (htA : tA ≫ tA = tA)
    (compat : tB ≫ inclusion T.diagram (Set.subset_univ (B : Set A)) =
      inclusion T.diagram (Set.subset_univ (B : Set A)) ≫ tA) :
    ∃ (E : Set A), IsLowerSet E ∧ seed ⊆ E ∧ HasCardinalLT E κ ∧
      ∃ (tBE : colimit (restrict T.diagram ((B : Set A) ∩ E)) ⟶
          colimit (restrict T.diagram ((B : Set A) ∩ E)))
        (tE : colimit (restrict T.diagram E) ⟶ colimit (restrict T.diagram E)),
        tBE ≫ tBE = tBE ∧ tE ≫ tE = tE ∧
        tBE ≫ inclusion T.diagram (Set.inter_subset_left : (B : Set A) ∩ E ⊆ B) =
          inclusion T.diagram Set.inter_subset_left ≫ tB ∧
        tBE ≫ inclusion T.diagram (Set.inter_subset_right : (B : Set A) ∩ E ⊆ E) =
          inclusion T.diagram Set.inter_subset_right ≫ tE ∧
        tE ≫ inclusion T.diagram (Set.subset_univ E) =
          inclusion T.diagram (Set.subset_univ E) ≫ tA := by
  let J := SmallLowerSet A κ
  let : IsCardinalFiltered J κ := isCardinalFiltered_smallLowerSet
  let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let : IsDirectedOrder J := IsFiltered.isDirectedOrder J
  let : HasColimitsOfShape ℕ (Arrow (Under X)) := by
    let := hasColimitsOfSizeShrink.{0,0} C
    infer_instance
  let F := T.diagram
  let stage (i : J) : Set A := i.val
  have monotone : Monotone stage := fun _ _ h ↦ h
  let G := stagePairs F (B : Set A) stage monotone
  let intoB (i : J) : (B : Set A) ∩ stage i ⊆ B := Set.inter_subset_left
  let intoA (i : J) : stage i ⊆ Set.univ := Set.subset_univ _
  have cover (a : A) : ∃ i : J, a ∈ stage i :=
    ⟨⟨LowerSet.Iic a, hasCardinalLT_Iic a (hT.predecessors a)⟩, le_rfl⟩
  let whole : Cocone G := stagePairCocone F (B : Set A) stage monotone (Set.subset_univ _) intoB intoA
  have hWhole : IsColimit whole :=
    isColimit_stagePairCocone F (B : Set A) stage monotone (Set.subset_univ _) intoB intoA
      (fun a ↦ by
        obtain ⟨i, hi⟩ := cover a.val
        exact ⟨i, a.property, hi⟩)
      (fun a ↦ cover a.val)
  let e : whole.pt ⟶ whole.pt := Arrow.homMk tB tA compat
  have he : e ≫ e = e := Arrow.hom_ext _ _ htB htA
  have hCompact (i : J) : IsCardinalPresentable (G.obj i) κ := by
    let hInter : HasCardinalLT ((B : Set A) ∩ stage i : Set A) κ :=
      i.property.of_injective (Set.inclusion Set.inter_subset_right) (Set.inclusion_injective _)
    let : IsCardinalPresentable (colimit (restrict F ((B : Set A) ∩ stage i))) κ :=
      hT.isCardinalPresentable_restrict hInter
    let : IsCardinalPresentable (colimit (restrict F (stage i))) κ :=
      hT.isCardinalPresentable_restrict i.property
    exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 (Under X)) (F₂ := 𝟭 (Under X))
      (X₁ := colimit (restrict F ((B : Set A) ∩ stage i)))
      (X₂ := colimit (restrict F (stage i)))
      (inclusion F (Set.inter_subset_right : (B : Set A) ∩ stage i ⊆ stage i))
  obtain ⟨chain, hstart, t, ht, hcomm⟩ :=
    exists_sequential_idempotent_descent κ hWhole hCompact he
      (smallLowerClosure hT.predecessors hseed)
  let stages (n : ℕ) := stage (chain.obj n)
  -- Regularity and uncountability keep the union of the sequence small.
  let E := ⋃ n, stages n
  have hstage : Monotone stages := fun _ _ h ↦ monotone (leOfHom (chain.map (homOfLE h)))
  have hLower : IsLowerSet E := isLowerSet_iUnion fun n ↦ (chain.obj n).val.lower'
  have hSeed : seed ⊆ E := by
    intro a ha
    apply Set.mem_iUnion.mpr
    refine ⟨0, ?_⟩
    change a ∈ stage (chain.obj 0)
    rw [hstart]
    exact subset_lowerClosure ha
  have hSmall : HasCardinalLT E κ :=
    hasCardinalLT_iUnion stages (by simpa [HasCardinalLT, Cardinal.mk_nat] using hκ)
      (fun n ↦ (chain.obj n).property)
  let intoUnion := Set.subset_iUnion stages
  let intoInter (n : ℕ) : (B : Set A) ∩ stages n ⊆ (B : Set A) ∩ E :=
    fun _ ha ↦ ⟨ha.1, intoUnion n ha.2⟩
  let atUnion : Cocone (chain ⋙ G) :=
    stagePairCocone F (B : Set A) stages hstage Set.inter_subset_right intoInter intoUnion
  have hUnion : IsColimit atUnion :=
    isColimit_stagePairCocone F (B : Set A) stages hstage Set.inter_subset_right intoInter intoUnion
      (fun a ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp a.property.2
        exact ⟨n, a.property.1, hn⟩)
      (fun a ↦ Set.mem_iUnion.mp a.property)
  let comparison := (colimit.isColimit (chain ⋙ G)).coconePointUniqueUpToIso hUnion
  let inc : atUnion.pt ⟶ whole.pt :=
    Arrow.homMk (inclusion F Set.inter_subset_left) (inclusion F (Set.subset_univ E))
      (by
        change inclusion F Set.inter_subset_left ≫ inclusion F (Set.subset_univ _) =
          inclusion F Set.inter_subset_right ≫ inclusion F (Set.subset_univ _)
        simp)
  -- On each stage leg, the comparison followed by inclusion is the original cocone leg.
  have hComparison : comparison.hom ≫ inc = colimit.desc (chain ⋙ G) (whole.whisker chain) := by
    apply colimit.hom_ext
    intro n
    rw [← Category.assoc, colimit.comp_coconePointUniqueUpToIso_hom, colimit.ι_desc]
    apply Arrow.hom_ext
    · change inclusion F (intoInter n) ≫ inclusion F Set.inter_subset_left =
        inclusion F (intoB (chain.obj n))
      exact inclusion_comp F _ _
    · change inclusion F (intoUnion n) ≫ inclusion F (Set.subset_univ E) =
        inclusion F (intoA (chain.obj n))
      exact inclusion_comp F _ _
  let descended := comparison.inv ≫ t ≫ comparison.hom
  have hIdem : descended ≫ descended = descended := by
    simp [descended, reassoc_of% ht]
  have hIntertwine : descended ≫ inc = inc ≫ e := by
    apply (cancel_epi comparison.hom).mp
    rw [← Category.assoc comparison.hom inc e, hComparison]
    simpa only [descended, Iso.hom_inv_id_assoc, Category.assoc, ← hComparison] using hcomm
  exact ⟨E, hLower, hSeed, hSmall, descended.left, descended.right,
    congrArg (fun f ↦ Arrow.Hom.left f) hIdem, congrArg (fun f ↦ Arrow.Hom.right f) hIdem,
    congrArg (fun f ↦ Arrow.Hom.left f) hIntertwine, descended.w,
    congrArg (fun f ↦ Arrow.Hom.right f) hIntertwine⟩

end HigherToposTheory.CellTree
