module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.CofinalUndercategories
public import HigherToposTheory.Chapter5.Filtered
import all HigherToposTheory.Chapter2.InfinityColimits

/-!
# Preservation of filtered colimits

[HTT Definition 5.3.4.5, first paragraph](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=414)
(April 2017, printed p. 396). A functor from a quasicategory admitting small
`κ`-filtered colimits is `κ`-continuous if it carries every such colimit diagram
to a colimit diagram. `IsColimitDiagram` tests the extension over the actual
right cone and agrees with printed initiality in a quasicategory by
`isColimitDiagram_iff_isHInitial` in `Chapter4.InfinityColimitComparison`.

The diagram shapes and ambient quasicategories are in a common simplicial
universe, while the regular cardinal has its own universe. Enlarging the
regular cardinal preserves continuity, as in
[HTT Definition 5.4.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=443)
(April 2017, printed p. 425). The preservation
test reduces to nerves of `κ`-filtered posets given the supply of cofinal maps
asserted by Proposition 5.3.1.18. The reduction uses Proposition 4.1.1.8 on
both the original and the postcomposed cocone.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

/-- A quasicategory admits small `κ`-filtered colimits if every diagram of a
`κ`-filtered shape in the same simplicial universe has an actual colimit cone. -/
structure HasKappaFilteredColimits (C : SSet.{u}) (κ : Cardinal.{v}) : Prop where
  /-- The ambient simplicial set is a quasicategory. -/
  quasicategory : C.Quasicategory
  /-- The filtering cardinal is regular. -/
  isRegular : κ.IsRegular
  /-- Every small `κ`-filtered diagram has a colimit. -/
  exists_colimit {K : SSet.{u}} (hK : IsKappaFiltered K κ) (p : K ⟶ C) :
    ∃ c : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c

/-- A `τ`-filtered shape is `κ`-filtered for every regular `κ ≤ τ`. -/
theorem IsKappaFiltered.of_le {K : SSet.{u}} {κ τ : Cardinal.{v}}
    (hK : IsKappaFiltered K τ) (hκ : κ.IsRegular) (h : κ ≤ τ) : IsKappaFiltered K κ :=
  (isKappaFiltered_iff_shared K κ).2 (((isKappaFiltered_iff_shared K τ).1 hK).of_le hκ h)

/-- The same colimit cones suffice at a larger regular cardinal. -/
theorem HasKappaFilteredColimits.of_le {C : SSet.{u}} {κ τ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    HasKappaFilteredColimits C τ where
  quasicategory := hC.quasicategory
  isRegular := hτ
  exists_colimit hK p := hC.exists_colimit (hK.of_le hC.isRegular h) p

/-- A functor with domain admitting small `κ`-filtered colimits is
`κ`-continuous when it preserves every such colimit. -/
structure IsKappaContinuous {C D : SSet.{u}} (F : C ⟶ D) (κ : Cardinal.{v}) : Prop where
  /-- The domain admits small `κ`-filtered colimits. -/
  domain : HasKappaFilteredColimits C κ
  /-- The codomain is a quasicategory. -/
  codomain : D.Quasicategory
  /-- Postcomposition preserves `κ`-filtered colimit diagrams. -/
  preserves_colimit {K : SSet.{u}} (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ F)

/-- A `κ`-continuous functor is continuous at every larger regular cardinal. -/
theorem IsKappaContinuous.of_le {C D : SSet.{u}} {F : C ⟶ D} {κ τ : Cardinal.{v}}
    (hF : IsKappaContinuous F κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsKappaContinuous F τ where
  domain := hF.domain.of_le hτ h
  codomain := hF.codomain
  preserves_colimit hK c hc := hF.preserves_colimit (hK.of_le hF.domain.isRegular h) c hc

/-- The identity functor preserves small `κ`-filtered colimits. -/
theorem IsKappaContinuous.id {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ) : IsKappaContinuous (𝟙 C) κ where
  domain := hC
  codomain := hC.quasicategory
  preserves_colimit {K} _ c h :=
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr h

/-- The composite of `κ`-continuous functors is `κ`-continuous. -/
theorem IsKappaContinuous.comp {C D E : SSet.{u}} {κ : Cardinal.{v}}
    {F : C ⟶ D} {G : D ⟶ E} (hF : IsKappaContinuous F κ) (hG : IsKappaContinuous G κ) :
    IsKappaContinuous (F ≫ G) κ where
  domain := hF.domain
  codomain := hG.codomain
  preserves_colimit {K} hK c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F G)).mp
      (hG.preserves_colimit hK _ (hF.preserves_colimit hK c hc))

/-- Functors with different continuity cardinals compose at their maximum. -/
theorem IsKappaContinuous.comp_max {C D E : SSet.{u}} {κ τ : Cardinal.{v}}
    {F : C ⟶ D} {G : D ⟶ E} (hF : IsKappaContinuous F κ) (hG : IsKappaContinuous G τ) :
    IsKappaContinuous (F ≫ G) (max κ τ) := by
  rcases le_total κ τ with h | h
  · rw [max_eq_right h]
    exact (hF.of_le hG.domain.isRegular h).comp hG
  · rw [max_eq_left h]
    exact hF.comp (hG.of_le hF.domain.isRegular h)

/-- Cofinal reindexing preserves and detects colimit diagrams on the actual
right cones, with the same cone point. -/
theorem IsCofinal.isColimitDiagram_reindex_iff {J K C : SSet.{u}} [C.Quasicategory]
    {i : J ⟶ K} (hi : IsCofinal i) (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (simplicialRightConeFunctor.map i ≫ c) ↔ IsColimitDiagram c := by
  let p := simplicialJoinInl K Δ[0] ≫ c
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let a := simplicialUndercategoryChange (r := i ≫ p) p i (𝟙 C) (by simp)
  have hx : (simplicialUndercategoryVertexEquiv p x).val = c := by
    dsimp only [x]
    rw [Equiv.apply_symm_apply]
  have ha : (simplicialUndercategoryVertexEquiv (i ≫ p) (a.app (op ⦋0⦌) x)).val =
      simplicialRightConeFunctor.map i ≫ c := by
    simp only [simplicialUndercategoryVertexEquiv, Equiv.trans_apply]
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change, Category.comp_id]
    exact congrArg (simplicialRightConeFunctor.map i ≫ ·) hx
  calc
    IsColimitDiagram (simplicialRightConeFunctor.map i ≫ c) ↔
      IsInfinityColimit (i ≫ p) (a.app (op ⦋0⦌) x) :=
        (congrArg (IsColimitDiagram (K := J)) ha).symm.to_iff.trans
          (isInfinityColimit_iff_isColimitDiagram _ _).symm
    _ ↔ IsInfinityColimit p x := (hi.isInitial_simplicialUndercategoryRestrict_iff p x).symm
    _ ↔ IsColimitDiagram c := (isInfinityColimit_iff_isColimitDiagram _ _).trans
      (congrArg (IsColimitDiagram (K := K)) hx).to_iff

/-- Given a cofinal `κ`-filtered poset nerve for every small `κ`-filtered shape,
preservation on poset nerves suffices for `κ`-continuity. -/
theorem isKappaContinuous_iff_preserves_poset_colimits {C D : SSet.{u}}
    {κ : Cardinal.{v}} {F : C ⟶ D} (hC : HasKappaFilteredColimits C κ) [D.Quasicategory]
    (hposet : ∀ ⦃K : SSet.{u}⦄, IsKappaFiltered K κ →
      ∃ (A : Type u) (_ : PartialOrder A), IsKappaFiltered (nerve A) κ ∧
        ∃ i : nerve A ⟶ K, IsCofinal i) :
    IsKappaContinuous F κ ↔ ∀ (A : Type u) [PartialOrder A], IsKappaFiltered (nerve A) κ →
      ∀ c : simplicialRightCone (nerve A) ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ F) := by
  constructor
  · intro h A _ hA c hc
    exact h.preserves_colimit hA c hc
  · intro h
    let := hC.quasicategory
    refine ⟨hC, inferInstance, fun hK c hc ↦ ?_⟩
    obtain ⟨A, horder, hA, i, hi⟩ := hposet hK
    have he := (hi.isColimitDiagram_reindex_iff c).2 hc
    apply (hi.isColimitDiagram_reindex_iff (c ≫ F)).1
    exact (congrArg (IsColimitDiagram (K := nerve A))
      (Category.assoc (simplicialRightConeFunctor.map i) c F)).mp (h A hA _ he)

end HigherToposTheory
