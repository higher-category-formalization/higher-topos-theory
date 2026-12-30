module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedArrows

import Mathlib.CategoryTheory.Limits.Over
import all Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# The enriched small object argument

The small object argument of
[HTT Example A.3.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903), April 9, 2017,
printed p. 885, for a category `D` enriched, tensored and cotensored over a general `V`.

The stages are enriched functors on `Arrows D` over the target functor. A successor attaches
the cells of every generator `i`, tensored by the hom object of squares from `i` (the attachment
of `EnrichedArrows`), and limit stages are colimits in the category of enriched functors, computed
pointwise because `D` is cotensored. The result is an enriched functorial factorization of all
arrows (`factorizationAtCardinal`, `ofFamily`) whose right leg has the right lifting property
against the generators and whose left leg is a transfinite composite of pushouts of coproducts
of tensored generators.

The construction follows the simplicial one of Book #1345 (`SimplicialSmallObject`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category Limits MorphismProperty SmallObject MonoidalCategory
open HigherToposTheory.EnrichedFunctorCategory

universe u v a h w

namespace HigherToposTheory.EnrichedSmallObject

noncomputable section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V]

variable {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory V D]

section Successor

variable (T : EnrichedTensors V D)
  {ι : Type w} {A B : ι → D} (i : ∀ j, A j ⟶ B j)
  [HasCoproducts.{w} (ArrowFamilies V D)] [HasPushouts (ArrowFamilies V D)]

variable (V D) in
/-- The enriched functors on `Arrows D` over the target functor. -/
abbrev OverTarget := Over (targetFamily V D)

/-- Precomposition of the universal weighted attachment by the arrows at a stage. -/
abbrev attachOverFamily (F : OverTarget V D) : ArrowFamilies V D :=
  of ((arrowFamily F.hom).comp V (attached T i).toEnrichedFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- The weighted successor inclusion over a fixed target family. -/
def attachOverLeft (F : OverTarget V D) : F.left ⟶ attachOverFamily T i F :=
  homOfOrdinaryComponents (fun f ↦ component (attachLeft T i) ((arrowFamily F.hom).obj f))
    (fun f g ↦ by
      let H := arrowFamily F.hom
      have h := congrArg (fun k ↦ H.map f g ≫ k)
        (component_naturality (attachLeft T i) (H.obj f) (H.obj g))
      simp only [← assoc] at h
      have hp : H.map f g ≫ diagramEnrichedHomProjection (H.obj f).toEnrichedFunctor
          (H.obj g).toEnrichedFunctor .source =
          F.left.toEnrichedFunctor.map f g := arrowFamily_map_source F.hom f g
      change (H.map f g ≫ diagramEnrichedHomProjection (H.obj f).toEnrichedFunctor
          (H.obj g).toEnrichedFunctor .source) ≫ _ = _ at h
      rw [hp] at h
      exact h)

set_option backward.isDefEq.respectTransparency false in
/-- The weighted successor map to the fixed target family. -/
def attachOverRight (F : OverTarget V D) : attachOverFamily T i F ⟶ targetFamily V D :=
  homOfOrdinaryComponents (fun f ↦ component (attachRight T i) ((arrowFamily F.hom).obj f))
    (fun f g ↦ by
      let H := arrowFamily F.hom
      have h := congrArg (fun k ↦ H.map f g ≫ k)
        (component_naturality (attachRight T i) (H.obj f) (H.obj g))
      simp only [← assoc] at h
      have hp : H.map f g ≫ diagramEnrichedHomProjection (H.obj f).toEnrichedFunctor
          (H.obj g).toEnrichedFunctor .target =
          (targetFamily V D).toEnrichedFunctor.map f g := arrowFamily_map_target F.hom f g
      change _ = (H.map f g ≫ diagramEnrichedHomProjection (H.obj f).toEnrichedFunctor
          (H.obj g).toEnrichedFunctor .target) ≫ _ at h
      rw [hp] at h
      exact h)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem attachOver_fac (F : OverTarget V D) :
    attachOverLeft T i F ≫ attachOverRight T i F = F.hom := by
  apply ordinaryComponent_ext
  intro f
  rw [component_comp]
  unfold attachOverLeft attachOverRight
  erw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
  rw [← component_comp, attachLeft_right, universalArrow]
  erw [component_homOfOrdinaryComponents]
  exact originalArrow_arrowDiagram _

/-- The successor structure for the checked well-ordered iteration machinery. -/
abbrev weightedSuccessor : SuccStruct (OverTarget V D) where
  X₀ := Over.mk (universalArrow V D)
  succ F := Over.mk (attachOverRight T i F)
  toSucc F := Over.homMk (attachOverLeft T i F) (attachOver_fac T i F)

end Successor

private theorem stage_w {F G : OverTarget V D} (m : F ⟶ G) (f : Arrows V D) :
    component m.left f ≫ component G.hom f = component F.hom f := by
  rw [← component_comp, Over.w]

section Iteration

variable (T : EnrichedTensors V D) (R : EnrichedCotensors V D)
  {ι : Type w} {A B : ι → D} (i : ∀ j, A j ⟶ B j)
  [HasColimitsOfSize.{w, w} D] [HasFiniteColimits D]
  [HasColimitsOfSize.{w, w} (ArrowFamilies V D)] [HasPushouts (ArrowFamilies V D)]

variable (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
local notation "J" => κ.ord.ToType

local instance : HasColimitsOfSize.{w, w} (OverTarget V D) where
  has_colimits_of_shape _ _ := inferInstance

local notation "Φ" => weightedSuccessor T i

private abbrev evaluateOver (f : Arrows V D) : OverTarget V D ⥤ D :=
  Over.forget (targetFamily V D) ⋙ evaluation f

include R in
set_option backward.isDefEq.respectTransparency false in
/-- Each stage inclusion is a pushout of the selected weighted cells, up to the
canonical successor isomorphism in the well-ordered iteration. -/
private theorem stage_mem (P : MorphismProperty D) [P.RespectsIso]
    [P.IsStableUnderCobaseChange] [P.IsStableUnderCoproductsOfShape ι]
    (hcell : ∀ j f, P (T.coefficientMap (i j) (squareWeight (i j) f))) (f : Arrows V D)
    {F G : OverTarget V D} {m : F ⟶ G} (hm : (Φ).prop m) :
    P (component m.left f) := by
  obtain ⟨F⟩ := hm
  let g := (arrowFamily F.hom).obj f
  let : PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) g) :=
    R.evaluation_preservesColimitsOfShape g
  let : PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) g) :=
    R.evaluation_preservesColimitsOfShape g
  change P (component (attachOverLeft T i F) f)
  rw [attachOverLeft, component_homOfOrdinaryComponents]
  exact attachLeft_mem T i P g (fun j ↦ hcell j g)

include R in
set_option backward.isDefEq.respectTransparency false in
omit [HasFiniteColimits D] in
/-- The right leg of the iteration lifts against a generator as soon as its
domain is presentable at the iteration cardinal. -/
private theorem iteration_lifts (j : ι) [IsCardinalPresentable (A j) κ]
    (f : Arrows V D) :
    HasLiftingProperty (i j) (component ((Φ).iteration J).hom f) := by
  have : NoMaxOrder J := Cardinal.noMaxOrder (Fact.out : κ.IsRegular).aleph0_le
  let E := evaluateOver f
  let : PreservesColimitsOfShape J (evaluation (V := V) (A := D) f) :=
    R.evaluation_preservesColimitsOfShape f
  let L := E.mapCocone ((Φ).iterationCocone J)
  let hL : IsColimit L := isColimitOfPreserves E ((Φ).isColimitIterationCocone J)
  constructor
  intro u v sq
  obtain ⟨k, t, ht⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hL u
  let F := ((Φ).iterationFunctor J).obj k
  have hk := stage_w (((Φ).iterationCocone J).ι.app k) f
  have hs : CommSq t (i j) (originalArrow ((arrowFamily F.hom).obj f)) v := by
    constructor
    rw [show originalArrow ((arrowFamily F.hom).obj f) = component F.hom f from
      originalArrow_arrowDiagram _]
    rw [← hk, ← assoc]
    change (t ≫ L.ι.app k) ≫ component ((Φ).iteration J).hom f = _
    rw [ht]
    exact sq.w
  obtain ⟨l, hl, hr⟩ := attach_lifts T i j (f := (arrowFamily F.hom).obj f) hs
  let e := (Φ).iterationFunctorObjSuccIso k (not_isMax k)
  let r : ((Φ).iterationFunctor J).obj (Order.succ k) ⟶ (Φ).iteration J :=
    ((Φ).iterationCocone J).ι.app (Order.succ k)
  let m : Over.mk (attachOverRight T i F) ⟶ (Φ).iteration J := e.inv ≫ r
  have hm : (Φ).toSucc F ≫ m = ((Φ).iterationCocone J).ι.app k := by
    rw [← assoc, ← (Φ).iterationFunctor_map_succ k (not_isMax k)]
    exact ((Φ).iterationCocone J).w (homOfLE (Order.le_succ k))
  let l' : B j ⟶ E.obj (Over.mk (attachOverRight T i F)) := l
  refine ⟨⟨l' ≫ E.map m, ?_, ?_⟩⟩
  · rw [← assoc, hl, assoc]
    have he : E.map ((Φ).toSucc F) =
        component (attachLeft T i) ((arrowFamily F.hom).obj f) := by
      change component (attachOverLeft T i F) f = _
      unfold attachOverLeft
      erw [component_homOfOrdinaryComponents]
    rw [← he]
    rw [← E.map_comp, hm]
    exact ht
  · rw [assoc]
    change l' ≫ component m.left f ≫ component ((Φ).iteration J).hom f = _
    rw [stage_w]
    change l ≫ component (attachOverRight T i F) f = _
    unfold attachOverRight
    erw [component_homOfOrdinaryComponents]
    exact hr

set_option backward.isDefEq.respectTransparency false in
/-- The enriched small object factorization at a specified cardinal. The
successor property is checked on the original tensor maps, and only ordinary
presentability of the generator domains is needed for the right class. -/
def factorizationAtCardinal (P : MorphismProperty D) [P.RespectsIso]
    [P.IsStableUnderCobaseChange] [P.IsStableUnderCoproductsOfShape ι]
    [P.IsStableUnderTransfiniteCompositionOfShape J]
    (hcell : ∀ j f, P (T.coefficientMap (i j) (squareWeight (i j) f)))
    (hA : ∀ j, IsCardinalPresentable (A j) κ) :
    EnrichedArrowFactorization V D P (ofHoms i).rlp where
  middle := ((Φ).iteration J).left.toEnrichedFunctor
  left f := component ((Φ).ιIteration J).left f
  right f := component ((Φ).iteration J).hom f
  factors f := by
    rw [stage_w]
    change component (universalArrow V D) f = originalArrow f
    unfold universalArrow
    erw [component_homOfOrdinaryComponents]
  left_mem f := by
    let E := evaluateOver f
    let (K : Type w) [Category.{w} K] :
        PreservesColimitsOfShape K (evaluation (V := V) (A := D) f) :=
      R.evaluation_preservesColimitsOfShape f
    let : PreservesColimitsOfSize.{w, w} E := {
      preservesColimitsOfShape := fun {K} _ ↦ by
        change PreservesColimitsOfShape K (Over.forget (targetFamily V D) ⋙ evaluation f)
        infer_instance }
    let : PreservesWellOrderContinuousOfShape J E := ⟨fun _ _ ↦ inferInstance⟩
    let tr := (Φ).transfiniteCompositionOfShapeιIteration J
    apply P.transfiniteCompositionsOfShape_le J
    exact ⟨{
      toTransfiniteCompositionOfShape := tr.toTransfiniteCompositionOfShape.map E
      map_mem j hj := stage_mem T R i P hcell f (tr.map_mem j hj) }⟩
  right_mem f := by
    intro _ _ g hg
    obtain ⟨j⟩ := hg
    let := hA j
    exact iteration_lifts T R i κ j f
  left_natural f g := component_naturality ((Φ).ιIteration J).left f g
  right_natural f g := component_naturality ((Φ).iteration J).hom f g

end Iteration

section Generators

variable (T : EnrichedTensors V D) (R : EnrichedCotensors V D)
  {ι : Type w} {A B : ι → D} (i : ∀ j, A j ⟶ B j)
  [IsLocallyPresentable.{w} D]

omit [EnrichedOrdinaryCategory V D] in
theorem exists_generatorCardinal :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), ∀ j, IsCardinalPresentable (A j) κ := by
  choose κ hκ hA using fun j ↦
    Functor.IsAccessible.exists_cardinal.{w} (F := coyoneda.obj (Opposite.op (A j)))
  obtain ⟨μ, hμ, h⟩ := HasCardinalLT.exists_regular_cardinal_forall (fun j ↦ (κ j).ord.ToType)
  let : Fact μ.IsRegular := ⟨hμ⟩
  refine ⟨μ, inferInstance, fun j ↦ ?_⟩
  let := hκ j
  have hj := h j
  rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] at hj
  exact isCardinalPresentable_monotone D hj.le _ (hA j)

/-- The weighted small object argument for a sized family of generators.
Its left class is the ordinary left orthogonal of the original generators'
right orthogonal. -/
def ofFamily
    (hcell : ∀ j f, (ofHoms i).rlp.llp (T.coefficientMap (i j) (squareWeight (i j) f))) :
    EnrichedArrowFactorization V D (ofHoms i).rlp.llp (ofHoms i).rlp := by
  let h := exists_generatorCardinal (A := A)
  let κ := h.choose
  let := h.choose_spec.choose
  let : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType (Cardinal.IsRegular.ne_zero Fact.out)
  let := WellFoundedLT.toOrderBot κ.ord.ToType
  let : HasColimitsOfSize.{w, w} (ArrowFamilies V D) :=
    ⟨fun J _ ↦ R.enrichedFunctor_hasColimitsOfShape (J := J)⟩
  let : HasPushouts (ArrowFamilies V D) := R.enrichedFunctor_hasColimitsOfShape
  exact factorizationAtCardinal T R i κ _ hcell h.choose_spec.choose_spec

end Generators


end

end HigherToposTheory.EnrichedSmallObject
