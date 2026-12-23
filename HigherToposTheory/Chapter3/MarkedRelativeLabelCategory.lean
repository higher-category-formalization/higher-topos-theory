module

public import HigherToposTheory.Chapter3.MarkedRelativeLabelHom
public import HigherToposTheory.Chapter3.RelativeSimplicialCategoryAction
public import HigherToposTheory.Chapter3.MarkedSharpOrdinaryWhiskers
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction
import all HigherToposTheory.Chapter3.RelativeSimplicialCategoryAction

public section

open CategoryTheory CategoryTheory.EnrichedCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet HigherToposTheory.JoyalBergner

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (G : MarkedSimplicialPresheafDiagram B)
  (P : B → MarkedSSet.{u}) (p : ∀ x, P x ⟶ G.value x)

/-- The small category of original contravariant labels together with an
action on the chosen marked values compatible with its map to the diagram. -/
def markedRelativeLabelCategory : SmallSimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u}
    (RelativeSimplicialAction (toSharpEnrichedFunctor G) (fun x ↦ P x.unop)
      (fun x ↦ eHomEquiv SSet.{u} (p x.unop)))

/-- Projection of the relative marked label category to the original
contravariant label category. -/
def markedRelativeLabelCategoryProjection : markedRelativeLabelCategory G P p ⟶ EnrichedCat.of SSet.{u} Bᵒᵖ :=
  relativeSimplicialActionProjection (toSharpEnrichedFunctor G) (fun x ↦ P x.unop)
    (fun x ↦ eHomEquiv SSet.{u} (p x.unop))

/-- The actual relative label category provides a Bergner generating right
map for objectwise marked trivial fibrations. Its objects are the original
labels, and its Hom projections are actual pullbacks of marked postcomposition. -/
theorem bergnerGenerators_rlp_markedRelativeLabelCategoryProjection
    (hp : ∀ x, MarkedSSet.cofibrations.rlp (p x)) :
    bergnerGenerators.rlp (markedRelativeLabelCategoryProjection G P p) := by
  apply (bergnerGenerators_rlp_iff _).2
  refine ⟨fun x ↦ ⟨x, rfl⟩, ?_⟩
  intro x y
  let H := toSharpEnrichedFunctor G
  let Q : Bᵒᵖ → SharpEnrichment.{u} := fun b ↦ P b.unop
  let t : ∀ b : Bᵒᵖ, 𝟙_ SSet.{u} ⟶ (Q b ⟶[SSet.{u}] H.obj b) :=
    fun b ↦ eHomEquiv SSet.{u} (p b.unop)
  let k := relativeActionHomLabel H Q t x y
  let g := enrichedPostcomposePoint (x := Q x) (t y)
  have h := (isPullback_relativeActionHom H Q t x y).flip
  have hg : (MorphismProperty.monomorphisms SSet.{u}).rlp g := by
    have e : g = markedCoreFunctor.map ((ihom (P x.unop)).map (p y.unop)) :=
      sharpEnrichment_eHomWhiskerLeft (Q x) (p y.unop)
    rw [e]
    exact rlp_sharpMapPostcomposition (P x.unop) (p y.unop) (hp y.unop)
  change (MorphismProperty.monomorphisms SSet.{u}).rlp k
  exact (MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback h hg


/-- The marked action on the chosen values extends from a Bergner relative
cell inclusion of the actual contravariant labels. Both restrictions in
the final square are the literal point-set morphisms. -/
theorem exists_markedRelativeLabelSection_of_bergnerCofibration
    (hp : ∀ x, MarkedSSet.cofibrations.rlp (p x))
    {A : SmallSimplicialCategory.{u}} (i : A ⟶ EnrichedCat.of SSet.{u} Bᵒᵖ)
    (hi : weakSaturation.{u} bergnerGenerators i)
    (a : A ⟶ markedRelativeLabelCategory G P p)
    (ha : a ≫ markedRelativeLabelCategoryProjection G P p = i) :
    ∃ l : EnrichedCat.of SSet.{u} Bᵒᵖ ⟶ markedRelativeLabelCategory G P p,
      i ≫ l = a ∧ l ≫ markedRelativeLabelCategoryProjection G P p = 𝟙 _ := by
  let q := markedRelativeLabelCategoryProjection G P p
  let s : CommSq a i q (𝟙 _) := ⟨ha.trans (Category.comp_id _).symm⟩
  have hs := weakSaturation_le_llp_rlp bergnerGenerators i hi q
    (bergnerGenerators_rlp_markedRelativeLabelCategoryProjection G P p hp)
  obtain ⟨l⟩ := (hs.sq_hasLift s).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
