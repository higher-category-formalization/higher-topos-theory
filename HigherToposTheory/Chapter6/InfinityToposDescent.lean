module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.UniversalColimitsLocalization
public import HigherToposTheory.Chapter6.SpacesDescent

import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.SpacesPullbacks
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter1.SimplicialCones
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import all LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all LeanFormalizations.Quasicategories.CartesianTriangleCancellation

/-!
# Descent and universal colimits in an ∞-topos

[HTT Proposition 6.1.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566)
(printed pp. 548–549): in an ∞-topos `X`,

1. colimits are universal (`IsInfinityTopos.hasSmallUniversalColimits_anyUniverse`);
2. for every pushout square in the arrow ∞-category `Fun(Δ¹, X)` whose two incoming legs
   (`arrowSquareHorizontal 0` and `arrowSquareVertical 0`) are Cartesian transformations, the two
   outgoing legs (`arrowSquareHorizontal 1` and `arrowSquareVertical 1`) are Cartesian
   transformations (`IsInfinityTopos.hasCartesianArrowPushouts`,
   `IsInfinityTopos.isCartesianTransformation_of_pushoutSquare`).

This module contains the ingredients: clause (2) for `Fun(K, spaces)` and its descent along a
left exact localization. The ambient-universe transfer to `PresheafAmbient.presheaves.{u, v}` and
the final statements for `IsInfinityTopos.{u, v}` are in
`HigherToposTheory.Chapter6.InfinityToposDescentAmbient`.

The proof follows the printed one. Both properties hold for `spaces.{u}` by HTT Lemma 6.1.3.14,
hence pointwise for `Fun(K, spaces)`. Clause (1) descends along the left exact localization by
HTT Lemma 6.1.3.15. For clause (2) we form the pushout `σ'` of `G ∘ σ` in `Fun(Δ¹, P)`. Then
`L ∘ σ'` and `L ∘ G ∘ σ` are colimit cones over the same diagram, so the comparison of their cone
points is an equivalence. A triangle with this equivalence as one edge transports Cartesian edges
from `L ∘ σ'` to `L ∘ G ∘ σ`, and the counit `L ∘ G ≃ id` carries them to `σ`
(`IsQuasicategoryLeftAdjoint.hasCartesianArrowPushouts_of_leftExact`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint isCartesianEdge_first_iff_long_of_isCartesianEdge_last)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Square edges and Cartesian arrow pushouts -/

/-- The horizontal edge of the square `Δ¹ ⊗ Δ¹` at vertical coordinate `i`. -/
@[expose] def arrowSquareHorizontal (i : Fin 2) :
    (Δ[1] : SSet.{w}) ⟶ (Δ[1] : SSet.{w}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The vertical edge of the square `Δ¹ ⊗ Δ¹` at horizontal coordinate `i`. -/
@[expose] def arrowSquareVertical (i : Fin 2) :
    (Δ[1] : SSet.{w}) ⟶ (Δ[1] : SSet.{w}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

/-- Clause (2) of HTT Proposition 6.1.3.10: in every pushout square in `Fun(Δ¹, X)` whose two
incoming legs (`arrowSquareHorizontal 0` and `arrowSquareVertical 0`) are Cartesian edges for
target evaluation (equivalently, Cartesian transformations), the two outgoing legs
(`arrowSquareHorizontal 1` and `arrowSquareVertical 1`) are also Cartesian. -/
@[expose] def HasCartesianArrowPushouts (X : SSet.{w}) : Prop :=
  ∀ s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{w})).obj X,
    IsPushoutSquare s →
    IsCartesianEdge (arrowEndpoint X 1) (arrowSquareHorizontal 0 ≫ s) →
    IsCartesianEdge (arrowEndpoint X 1) (arrowSquareVertical 0 ≫ s) →
    IsCartesianEdge (arrowEndpoint X 1) (arrowSquareHorizontal 1 ≫ s) ∧
      IsCartesianEdge (arrowEndpoint X 1) (arrowSquareVertical 1 ≫ s)

/-- On an edge `α : Δ¹ ⟶ Fun(Δ¹, X)`, being a Cartesian transformation is equivalent to being a
Cartesian edge for target evaluation (when `X` admits pullbacks). -/
theorem isCartesianTransformation_edge_iff {X : SSet.{w}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (α : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj X) :
    IsCartesianTransformation α ↔ IsCartesianEdge (arrowEndpoint X 1) α :=
  ⟨fun h ↦ by
      simpa only [Category.id_comp] using
        (isCartesianTransformation_iff_cartesianEdges α).1 h (𝟙 _),
    EffectiveEpimorphismBaseChange.isCartesianTransformation_of_isCartesianEdge hp⟩

/-! ### Section 2: Pointwise limits, pushouts in `Fun(Δ¹, C)`, and `Fun(A, spaces)` -/

/-- A square in the arrow quasicategory `Fun(Δ¹, C)` of a quasicategory admitting pushouts is a
pushout square exactly when both its source and target projections are pushout squares in `C`. -/
theorem isPushoutSquare_arrow_iff {C : SSet.{w}} [C.Quasicategory]
    (hPush : ∀ d : (Λ[2, 0] : SSet.{w}) ⟶ C, ∃ c : simplicialRightCone Λ[2, 0] ⟶ C,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c)
    (s : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{w})).obj C) :
    IsPushoutSquare s ↔
      IsPushoutSquare (s ≫ arrowEndpoint C 0) ∧ IsPushoutSquare (s ≫ arrowEndpoint C 1) := by
  have hTest := isColimitDiagram_functorSimplicialSet_iff (K := (Λ[2, 0] : SSet.{w}))
    (S := (Δ[1] : SSet.{w})) (horn20RightConeIsoSquare.hom ≫ s) (fun _ ↦ hPush _)
  have ev (i : Fin 2) :
      evalAtVertex (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{w}) _⦋0⦌) C =
        arrowEndpoint C i := rfl
  have ht (i : Fin 2) :
      IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ s) ≫
        evalAtVertex (stdSimplex.obj₀Equiv.symm i) C) ↔
        IsPushoutSquare (s ≫ arrowEndpoint C i) :=
    Iff.of_eq (congrArg (fun f : simplicialRightCone Λ[2, 0] ⟶ C ↦ IsColimitDiagram f)
      ((congrArg ((horn20RightConeIsoSquare.hom ≫ s) ≫ ·) (ev i)).trans (Category.assoc _ _ _)))
  constructor
  · intro h
    have h' := hTest.1 h
    exact ⟨(ht 0).1 (h' _), (ht 1).1 (h' _)⟩
  · rintro ⟨h0, h1⟩
    apply hTest.2
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact (ht 0).2 h0
    · exact (ht 1).2 h1

/-- The horizontal square edge agrees with the one used for HTT Lemma 6.1.3.14. -/
theorem arrowSquareHorizontal_eq (i : Fin 2) :
    arrowSquareHorizontal.{u + 1} i = OriginalArrowSquare.horizontal.{u} i := by
  rw [arrowSquareHorizontal, OriginalArrowSquare.horizontal]

/-- The vertical square edge agrees with the one used for HTT Lemma 6.1.3.14. -/
theorem arrowSquareVertical_eq (i : Fin 2) :
    arrowSquareVertical.{u + 1} i = OriginalArrowSquare.vertical.{u} i := by
  rw [arrowSquareVertical, OriginalArrowSquare.vertical]

/-- In `Fun(A, spaces)`, an edge of `Fun(Δ¹, Fun(A, spaces))` is Cartesian for target evaluation
iff its evaluation at every vertex of `A` is Cartesian in `Fun(Δ¹, spaces)`. -/
private theorem isCartesianEdge_functorSpaces_iff (A : SSet.{u + 1})
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj ((ihom A).obj spaces.{u})) :
    IsCartesianEdge (arrowEndpoint ((ihom A).obj spaces.{u}) 1) e ↔
      ∀ a : A _⦋0⦌, IsCartesianEdge (arrowEndpoint spaces.{u} 1)
        (e ≫ (ihom Δ[1]).map (evalAtVertex a spaces.{u})) := by
  let D := (ihom A).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory A spaces.{u}
  simp only [isCartesianEdge_arrowTarget_iff_isLimitDiagram,
    HigherToposTheory.arrowCoherentSquare_postcomp]
  have : (Λ[2, 2] : SSet.{u + 1}).Finite := inferInstance
  exact ⟨fun h a ↦ (presheaves.isLeftExact_value A a).isLimitDiagram_postcomp this h,
    isLimitDiagram_functor_of_pointwise _⟩

/-- Clause (2) of HTT Proposition 6.1.3.10 holds for every functor quasicategory `Fun(A, spaces)`,
by pointwise reduction to HTT Lemma 6.1.3.14(2) (`originalArrowPushout`). -/
theorem functorSpaces_hasCartesianArrowPushouts (A : SSet.{u + 1}) :
    HasCartesianArrowPushouts ((ihom A).obj spaces.{u}) := by
  let D := (ihom A).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory A spaces.{u}
  intro s hs hNorth hWest
  have hPushD : ∀ d : (Λ[2, 0] : SSet.{u + 1}) ⟶ D,
      ∃ c : simplicialRightCone Λ[2, 0] ⟶ D,
        simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c :=
    fun d ↦ exists_colimitDiagram_functorSpaces d
  have hsEnds := (isPushoutSquare_arrow_iff hPushD s).1 hs
  have hsPoint (a : A _⦋0⦌) :
      IsPushoutSquare (s ≫ (ihom Δ[1]).map (evalAtVertex a spaces.{u})) := by
    apply (isPushoutSquare_spaceArrows_iff _).2
    have hEnd (i : Fin 2) :
        (s ≫ (ihom Δ[1]).map (evalAtVertex a spaces.{u})) ≫ arrowEndpoint spaces.{u} i =
          (s ≫ arrowEndpoint D i) ≫ evalAtVertex a spaces.{u} := by
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
        ← Category.assoc]
    have hAt (i : Fin 2) (h : IsPushoutSquare (s ≫ arrowEndpoint D i)) :
        IsPushoutSquare ((s ≫ (ihom Δ[1]).map (evalAtVertex a spaces.{u})) ≫
          arrowEndpoint spaces.{u} i) := by
      rw [hEnd i, IsPushoutSquare, ← Category.assoc]
      exact (isColimitDiagram_functorSpaces_iff _).1 h a
    exact ⟨hAt 0 hsEnds.1, hAt 1 hsEnds.2⟩
  have hPoint (a : A _⦋0⦌) :=
    originalArrowPushout (s ≫ (ihom Δ[1]).map (evalAtVertex a spaces.{u})) (hsPoint a)
      (by
        rw [← arrowSquareHorizontal_eq, ← Category.assoc]
        exact (isCartesianEdge_functorSpaces_iff A (arrowSquareHorizontal 0 ≫ s)).1 hNorth a)
      (by
        rw [← arrowSquareVertical_eq, ← Category.assoc]
        exact (isCartesianEdge_functorSpaces_iff A (arrowSquareVertical 0 ≫ s)).1 hWest a)
  refine ⟨(isCartesianEdge_functorSpaces_iff A (arrowSquareHorizontal 1 ≫ s)).2 fun a ↦ ?_,
    (isCartesianEdge_functorSpaces_iff A (arrowSquareVertical 1 ≫ s)).2 fun a ↦ ?_⟩
  · rw [Category.assoc, arrowSquareHorizontal_eq]
    exact (hPoint a).1
  · rw [Category.assoc, arrowSquareVertical_eq]
    exact (hPoint a).2

/-! ### Section 4: Descent of `HasCartesianArrowPushouts` along a left exact localization -/

/-- Maps from a join into a standard simplex are determined by the two restrictions. -/
private theorem join_stdSimplex_hom_ext {K L : SSet.{w}} {n : ℕ}
    {f g : simplicialJoin K L ⟶ Δ[n]}
    (hL : simplicialJoinInl K L ≫ f = simplicialJoinInl K L ≫ g)
    (hR : simplicialJoinInr K L ≫ f = simplicialJoinInr K L ≫ g) : f = g := by
  apply (cancel_mono (stdSimplex.isoNerve.{w} n).hom).1
  apply nerve_poset_join_hom_ext
  · rw [← Category.assoc, hL, Category.assoc]
  · rw [← Category.assoc, hR, Category.assoc]

/-- Faces of the triangle `Δ⁰ ⋆ Δ¹ ≅ Δ²` opposite the two vertices of `Δ¹`. -/
private theorem joinPoint_face (i : Fin 2) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{w}) ×ₘ stdSimplex.δ i) ≫
        (joinPointStdIso.{w} 1).hom =
      (joinPointStdIso.{w} 0).hom ≫ stdSimplex.δ i.succ := by
  apply join_stdSimplex_hom_ext
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, joinPointStdIso_inl,
      ← Category.assoc, joinPointStdIso_inl]
    change stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp]
    congr 1
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, joinPointStdIso_inr,
      ← Category.assoc, joinPointStdIso_inr]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact (SimplexCategory.δ_comp_δ (Fin.zero_le i)).symm

/-- The edge from a vertex `b` of `Λ²₀` to the cone point of `Λ²₀ ⋆ Δ⁰`. -/
private def coneEdge (b : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0]) :
    (Δ[1] : SSet.{w}) ⟶ simplicialJoin (Λ[2, 0] : SSet.{w}) Δ[0] :=
  (joinPointStdIso.{w} 0).inv ≫ simplicialJoinBifunctor.map (b ×ₘ 𝟙 _)

/-- The triangle `b ⋆ Δ¹` in `Λ²₀ ⋆ Δ¹`. -/
private def coneTriangle (b : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0]) :
    (Δ[2] : SSet.{w}) ⟶ simplicialJoin (Λ[2, 0] : SSet.{w}) Δ[1] :=
  (joinPointStdIso.{w} 1).inv ≫ simplicialJoinBifunctor.map (b ×ₘ 𝟙 _)

private theorem coneTriangle_δ_zero (b : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0]) :
    stdSimplex.δ (0 : Fin 3) ≫ coneTriangle b = simplicialJoinInr _ _ := by
  rw [coneTriangle, show (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{w}) ⟶ Δ[2]) =
      simplicialJoinInr _ _ ≫ (joinPointStdIso.{w} 1).hom from (joinPointStdIso_inr 1).symm,
    Category.assoc, Iso.hom_inv_id_assoc, simplicialJoinInr_naturality, Category.id_comp]

private theorem coneTriangle_δ_succ (b : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0]) (i : Fin 2) :
    stdSimplex.δ i.succ ≫ coneTriangle b =
      coneEdge b ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ i) := by
  have h : stdSimplex.δ i.succ ≫ (joinPointStdIso.{w} 1).inv =
      (joinPointStdIso.{w} 0).inv ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ i) := by
    rw [Iso.comp_inv_eq, Category.assoc, joinPoint_face, Iso.inv_hom_id_assoc]
  rw [coneTriangle, coneEdge, ← Category.assoc, h, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, Category.id_comp,
    Category.comp_id, Category.id_comp, Category.comp_id]

private theorem coneTriangle_δ_two (b : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0]) :
    stdSimplex.δ (2 : Fin 3) ≫ coneTriangle b =
      coneEdge b ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ (1 : Fin 2)) :=
  coneTriangle_δ_succ b 1

private theorem coneTriangle_δ_one (b : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0]) :
    stdSimplex.δ (1 : Fin 3) ≫ coneTriangle b =
      coneEdge b ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ stdSimplex.δ (0 : Fin 2)) :=
  coneTriangle_δ_succ b 0

private abbrev hornVertexOne : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0] := stdSimplex.δ 0 ≫ horn₂₀.ι₀₁
private abbrev hornVertexTwo : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0] := stdSimplex.δ 0 ≫ horn₂₀.ι₀₂

private theorem coneEdge_comp_square (b : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0])
    (e : (Δ[1] : SSet.{w}) ⟶ (Δ[1] : SSet.{w}) ⊗ Δ[1])
    (hinl : b ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ e ≫ squareIsoNerve.hom)
    (hinr : simplicialJoinInr _ _ ≫ horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom =
      stdSimplex.δ 0 ≫ e ≫ squareIsoNerve.hom) :
    coneEdge b ≫ horn20RightConeIsoSquare.hom = e := by
  apply (cancel_mono squareIsoNerve.hom).1
  rw [← cancel_epi (joinPointStdIso.{w} 0).hom, coneEdge, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]
  apply nerve_poset_join_hom_ext
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hinl,
      ← Category.assoc (simplicialJoinInl _ _), joinPointStdIso_inl]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hinr,
      ← Category.assoc (simplicialJoinInr _ _), joinPointStdIso_inr]

private theorem coneEdge_two :
    coneEdge hornVertexTwo.{w} ≫ horn20RightConeIsoSquare.hom = arrowSquareHorizontal 1 := by
  apply coneEdge_comp_square
  · rw [horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  · rw [horn20RightConeIsoSquare_hom_inr]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl

private theorem coneEdge_one :
    coneEdge hornVertexOne.{w} ≫ horn20RightConeIsoSquare.hom = arrowSquareVertical 1 := by
  apply coneEdge_comp_square
  · rw [horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  · rw [horn20RightConeIsoSquare_hom_inr]
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl

/-- The counit of a reflective adjunction transports the limit property between a cone after
`G ≫ L` and the original cone. -/
private theorem isLimitDiagram_comp_opCounit_iff
    {K X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (η : AdjunctionUnitTransformation (opFunctor.map G) (opFunctor.map L))
    (hη : let _ : Y.op.Quasicategory := quasicategory_op; η.IsUnit)
    (hG : SimplicialMap.IsFullyFaithful G) (r : simplicialLeftCone K ⟶ Y) :
    IsLimitDiagram (r ≫ G ≫ L) ↔ IsLimitDiagram r := by
  let E := (r ▷ (Δ[1] : SSet.{w})) ≫ η.opCounit.h
  have hE := η.isEquivalenceCylinder_whisker_opCounit hη hG r
  have h₀ : SSet.ι₀ ≫ E = r ≫ G ≫ L := by
    dsimp only [E]
    rw [SSet.ι₀_comp_assoc, η.opCounit.h₀]
  have h₁ : SSet.ι₁ ≫ E = r := by
    dsimp only [E]
    rw [SSet.ι₁_comp_assoc, η.opCounit.h₁, Category.comp_id]
  rw [← h₀, ← h₁]
  exact limitDiagram_iff_of_equivalenceCylinder E hE

/-- Descent of Clause (2) of HTT Proposition 6.1.3.10 along a left exact reflective localization
`L : X ⟶ Y` (with fully faithful right adjoint `G : Y ⟶ X`) from a quasicategory `X` admitting
pushouts. -/
theorem IsQuasicategoryLeftAdjoint.hasCartesianArrowPushouts_of_leftExact
    {X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    (hPushX : ∀ d : (Λ[2, 0] : SSet.{w}) ⟶ X, ∃ c : simplicialRightCone Λ[2, 0] ⟶ X,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c)
    (hCartX : HasCartesianArrowPushouts X) :
    HasCartesianArrowPushouts Y := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let : ((ihom (Δ[1] : SSet.{w})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (Δ[1] : SSet.{w})).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  have hPushY : ∀ d : (Λ[2, 0] : SSet.{w}) ⟶ Y, ∃ c : simplicialRightCone Λ[2, 0] ⟶ Y,
      simplicialRightConeDiagram.app Λ[2, 0] ≫ c = d ∧ IsColimitDiagram c :=
    IsLocalizationFunctor.hasColimitsOfShape ⟨G, hAdj, hG⟩ hPushX
  have hGCart (e : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj Y)
      (he : IsCartesianEdge (arrowEndpoint Y 1) e) :
      IsCartesianEdge (arrowEndpoint X 1) (e ≫ (ihom Δ[1]).map G) := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram,
      HigherToposTheory.arrowCoherentSquare_postcomp]
    exact hAdj.isLimitDiagram_comp _ ((isCartesianEdge_arrowTarget_iff_isLimitDiagram e).1 he)
  have hLCart (e : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj X)
      (he : IsCartesianEdge (arrowEndpoint X 1) e) :
      IsCartesianEdge (arrowEndpoint Y 1) (e ≫ (ihom Δ[1]).map L) := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram,
      HigherToposTheory.arrowCoherentSquare_postcomp]
    have hfin : (Λ[2, 2] : SSet.{w}).Finite := inferInstance
    exact hL.isLimitDiagram_postcomp hfin
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram e).1 he)
  have hBaseHoriz : horn₂₀.ι₀₁.{w} ≫ simplicialRightConeDiagram.app Λ[2, 0] ≫
      horn20RightConeIsoSquare.hom = arrowSquareHorizontal 0 := by
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc]
    change horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫
      squareIsoNerve.hom = _
    rw [horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hBaseVert : horn₂₀.ι₀₂.{w} ≫ simplicialRightConeDiagram.app Λ[2, 0] ≫
      horn20RightConeIsoSquare.hom = arrowSquareVertical 0 := by
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc]
    change horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫
      squareIsoNerve.hom = _
    rw [horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  intro s hs hNorth hWest
  let sG := s ≫ (ihom (Δ[1] : SSet.{w})).map G
  let d' := simplicialRightConeDiagram.app Λ[2, 0] ≫ horn20RightConeIsoSquare.hom ≫ sG
  obtain ⟨c', hc'base, hc'colim⟩ := exists_colimitDiagram_functorSimplicialSet d' fun _ ↦ hPushX _
  let s' : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{w})).obj X :=
    horn20RightConeIsoSquare.inv ≫ c'
  have hs' : IsPushoutSquare s' := by
    rw [IsPushoutSquare]
    dsimp only [s']
    rwa [Iso.hom_inv_id_assoc]
  have hs'base :
      simplicialRightConeDiagram.app Λ[2, 0] ≫ horn20RightConeIsoSquare.hom ≫ s' = d' := by
    dsimp only [s']
    rwa [Iso.hom_inv_id_assoc]
  have hs'North : arrowSquareHorizontal 0 ≫ s' = arrowSquareHorizontal 0 ≫ sG := by
    rw [← hBaseHoriz, Category.assoc, Category.assoc, hs'base]
    simp only [d', Category.assoc]
  have hs'West : arrowSquareVertical 0 ≫ s' = arrowSquareVertical 0 ≫ sG := by
    rw [← hBaseVert, Category.assoc, Category.assoc, hs'base]
    simp only [d', Category.assoc]
  obtain ⟨hs'South, hs'East⟩ := hCartX s' hs'
    (hs'North ▸ by simpa only [sG, ← Category.assoc] using hGCart _ hNorth)
    (hs'West ▸ by simpa only [sG, ← Category.assoc] using hGCart _ hWest)
  let s'L := s' ≫ (ihom (Δ[1] : SSet.{w})).map L
  have hs'Lpush : IsPushoutSquare s'L := by
    have hEnds := (isPushoutSquare_arrow_iff hPushX s').1 hs'
    apply (isPushoutSquare_arrow_iff hPushY s'L).2
    have hAt (i : Fin 2) (h : IsPushoutSquare (s' ≫ arrowEndpoint X i)) :
        IsPushoutSquare (s'L ≫ arrowEndpoint Y i) := by
      dsimp only [s'L]
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
        ← Category.assoc, IsPushoutSquare, ← Category.assoc]
      exact hAdj.isColimitDiagram_comp _ h
    exact ⟨hAt 0 hEnds.1, hAt 1 hEnds.2⟩
  let sGL := s ≫ (ihom (Δ[1] : SSet.{w})).map (G ≫ L)
  have hsGLpush : IsPushoutSquare sGL := by
    have hEnds := (isPushoutSquare_arrow_iff hPushY s).1 hs
    apply (isPushoutSquare_arrow_iff hPushY sGL).2
    have hAt (i : Fin 2) (h : IsPushoutSquare (s ≫ arrowEndpoint Y i)) :
        IsPushoutSquare (sGL ≫ arrowEndpoint Y i) := by
      dsimp only [sGL]
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp,
        ← Category.assoc, IsPushoutSquare, ← Category.assoc]
      exact (η.isColimitDiagram_comp_opCounit_iff hη hG _).2 h
    exact ⟨hAt 0 hEnds.1, hAt 1 hEnds.2⟩
  -- A map of cones from the colimit `s'` to `s ≫ G` over their common base.
  obtain ⟨Q, hQ₀, hQ₁⟩ := exists_joinInterval_of_isColimitDiagram
    (K := (Λ[2, 0] : SSet.{w})) (C := (ihom (Δ[1] : SSet.{w})).obj X) (d := d')
    (horn20RightConeIsoSquare.hom ≫ s') (horn20RightConeIsoSquare.hom ≫ sG) hs'base rfl hs'
  let Q' := Q ≫ (ihom (Δ[1] : SSet.{w})).map L
  have hQ'₀ : joinIntervalConeInclusion (Λ[2, 0] : SSet.{w}) 0 ≫ Q' =
      horn20RightConeIsoSquare.hom ≫ s'L := by
    dsimp only [Q', s'L]
    rw [← Category.assoc, hQ₀, Category.assoc]
  have hQ'₁ : joinIntervalConeInclusion (Λ[2, 0] : SSet.{w}) 1 ≫ Q' =
      horn20RightConeIsoSquare.hom ≫ sGL := by
    dsimp only [Q', sGL, sG]
    rw [← Category.assoc, hQ₁, Category.assoc, Category.assoc, ← Functor.map_comp]
  have hApex := apexEquivalence_of_colimitCones Q' (by rw [hQ'₀]; exact hs'Lpush)
    (by rw [hQ'₁]; exact hsGLpush)
  let : InnerFibration (arrowEndpoint Y 1) := arrowTarget_innerFibration
  have hInr : IsCartesianEdge (arrowEndpoint Y 1) (simplicialJoinInr _ (Δ[1] : SSet.{w}) ≫ Q') :=
    (isCartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct _ _
      ((isIso_homMk_iff_nonempty_invStruct _).1 hApex))
  have hTri (b : (Δ[0] : SSet.{w}) ⟶ Λ[2, 0])
      (hb : IsCartesianEdge (arrowEndpoint Y 1)
        (coneEdge b ≫ horn20RightConeIsoSquare.hom ≫ s'L)) :
      IsCartesianEdge (arrowEndpoint Y 1) (coneEdge b ≫ horn20RightConeIsoSquare.hom ≫ sGL) := by
    let σ := coneTriangle b ≫ Q'
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = simplicialJoinInr _ _ ≫ Q' := by
      rw [← Category.assoc, coneTriangle_δ_zero]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = coneEdge b ≫ horn20RightConeIsoSquare.hom ≫ s'L := by
      rw [← hQ'₀, ← Category.assoc, coneTriangle_δ_two b, Category.assoc]
      rfl
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = coneEdge b ≫ horn20RightConeIsoSquare.hom ≫ sGL := by
      rw [← hQ'₁, ← Category.assoc, coneTriangle_δ_one b, Category.assoc]
      rfl
    have key := isCartesianEdge_first_iff_long_of_isCartesianEdge_last (arrowEndpoint Y 1) σ
      ((isCartesianEdge_iff_shared _ _).1 (h0 ▸ hInr))
    rw [h2, h1] at key
    exact (isCartesianEdge_iff_shared _ _).2 (key.1 ((isCartesianEdge_iff_shared _ _).1 hb))
  have hCounit (e : (Δ[1] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj Y)
      (he : IsCartesianEdge (arrowEndpoint Y 1) (e ≫ (ihom Δ[1]).map (G ≫ L))) :
      IsCartesianEdge (arrowEndpoint Y 1) e := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram,
      HigherToposTheory.arrowCoherentSquare_postcomp] at he
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    exact (isLimitDiagram_comp_opCounit_iff η hη hG _).1 he
  refine ⟨hCounit _ ?_, hCounit _ ?_⟩
  · have h := hTri hornVertexTwo (by
      rw [← Category.assoc, coneEdge_two]
      simpa only [s'L, Category.assoc] using hLCart _ hs'South)
    rw [← Category.assoc, coneEdge_two] at h
    exact h
  · have h := hTri hornVertexOne (by
      rw [← Category.assoc, coneEdge_one]
      simpa only [s'L, Category.assoc] using hLCart _ hs'East)
    rw [← Category.assoc, coneEdge_one] at h
    exact h

end

end HigherToposTheory
