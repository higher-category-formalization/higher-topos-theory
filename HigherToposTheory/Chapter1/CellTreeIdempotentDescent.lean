module

public import HigherToposTheory.Chapter1.CompactCellSubtrees
import HigherToposTheory.Chapter1.IdempotentChainDescent

/-!
# Idempotent descent on a κ-good cell tree

[HTT Lemma A.1.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=820)
(April 2017, printed pp. 802–803) descends an idempotent under the root to
a small lower subtree containing any given small seed. The union of the
stages in sequential descent provides the support. The comparison is the
map induced by inclusion of the support into the original set of vertices.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace HigherToposTheory.CellTree

variable {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w,w} C] [LocallySmall.{w} C]
  {A : Type w} [PartialOrder A] [WellFoundedLT A]
  {S : MorphismProperty C} {X : C} {T : CellTree S X A}
  {κ : Cardinal.{w}} [Fact κ.IsRegular]

/-- An idempotent of the total colimit of a κ-good cell tree under its root
descends to the actual colimit over a κ-small lower set containing the given
seed, and the canonical inclusion intertwines the two idempotents. -/
theorem IsKappaGood.exists_idempotent_descent (hT : T.IsKappaGood κ)
    (hκ : Cardinal.aleph0 < κ) {B₀ : Set A} (hB₀ : HasCardinalLT B₀ κ)
    {e : colimit (restrict T.diagram Set.univ) ⟶ colimit (restrict T.diagram Set.univ)}
    (he : e ≫ e = e) :
    ∃ B : Set A, IsLowerSet B ∧ HasCardinalLT B κ ∧ B₀ ⊆ B ∧
      ∃ t : colimit (restrict T.diagram B) ⟶ colimit (restrict T.diagram B),
        t ≫ t = t ∧
        t ≫ inclusion T.diagram (Set.subset_univ B) =
          inclusion T.diagram (Set.subset_univ B) ≫ e := by
  let : IsCardinalFiltered (SmallLowerSet A κ) κ := isCardinalFiltered_smallLowerSet
  let : HasColimitsOfSize.{0,0} (Under X) := hasColimitsOfSizeShrink.{0,0} _
  let i₀ := smallLowerClosure hT.predecessors hB₀
  let F := smallLowerSetDiagram T.diagram κ
  let c := smallLowerSetCocone T.diagram κ
  have hc : IsColimit c := isColimit_smallLowerSetCocone T.diagram κ hT.predecessors
  have hcompact (L : SmallLowerSet A κ) : IsCardinalPresentable (F.obj L) κ :=
    hT.isCardinalPresentable_restrict L.property
  obtain ⟨chain, hzero, t, ht, hcomm⟩ :=
    exists_sequential_idempotent_descent κ hc hcompact he i₀
  let stage (n : ℕ) : Set A := (chain.obj n).val
  have hstage : Monotone stage := fun _ _ h ↦ leOfHom (chain.map (homOfLE h))
  let B := ⋃ n, stage n
  have hlower : IsLowerSet B := by
    intro a b hab ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion_of_mem n ((chain.obj n).val.lower' hab hn)
  have hnat : HasCardinalLT ℕ κ := by
    simpa [HasCardinalLT, Cardinal.mk_nat] using hκ
  have hsmall : HasCardinalLT B κ :=
    hasCardinalLT_iUnion stage hnat (fun n ↦ (chain.obj n).property)
  have hseed : B₀ ⊆ B := by
    refine Set.Subset.trans ?_ (Set.subset_iUnion stage 0)
    change B₀ ⊆ ((chain.obj 0).val : Set A)
    rw [hzero]
    exact subset_lowerClosure
  have hdiagram : stageDiagram T.diagram stage hstage = chain ⋙ F :=
    stageDiagram_comp T.diagram (fun L : SmallLowerSet A κ ↦ (L.val : Set A))
      (fun _ _ h ↦ h) chain
  let d : Cocone (chain ⋙ F) :=
    hdiagram ▸ stageCocone T.diagram stage hstage (Set.subset_iUnion stage)
  have hd : IsColimit d := isColimit_stageUnionCocone T.diagram stage hstage
  let iso : colimit (chain ⋙ F) ≅ colimit (restrict T.diagram B) :=
    (colimit.isColimit _).coconePointUniqueUpToIso hd
  let j := inclusion T.diagram (Set.subset_univ B)
  have hcomparison : colimit.desc (chain ⋙ F) (c.whisker chain) = iso.hom ≫ j := by
    apply colimit.hom_ext
    intro n
    rw [colimit.ι_desc, colimit.comp_coconePointUniqueUpToIso_hom_assoc]
    change inclusion T.diagram (Set.subset_univ (stage n)) =
      inclusion T.diagram (Set.subset_iUnion stage n) ≫ j
    exact (inclusion_comp T.diagram _ _).symm
  rw [hcomparison] at hcomm
  refine ⟨B, hlower, hsmall, hseed, iso.inv ≫ t ≫ iso.hom, ?_, ?_⟩
  · simp [Category.assoc, ← Category.assoc t t iso.hom, ht]
  · have h := congrArg (iso.inv ≫ ·) hcomm
    simpa [Category.assoc] using h

end HigherToposTheory.CellTree
