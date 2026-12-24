module

public import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
public import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import all HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.StalkwiseEquivalences

/-!
# Cell-like morphisms and the fibres of a map of spaces

[HTT Corollary 7.3.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800): let `p : X ⟶ Y`
be a map of paracompact spaces such that `p_* : Shv(X) ⟶ Shv(Y)` is a proper geometric morphism and
`Y` has finite covering dimension. Then `p_*` is cell-like if and only if every fibre of `p` has
trivial shape.

A geometric morphism is cell-like if it is proper and its left adjoint `p^*` is fully faithful ([HTT
Definition 7.3.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798), which has a misprint:
it calls `p^*` the right adjoint). This is `IsToposCellLike IsProperGeometricMorphism`.

## Main results

* `isLeftAdjointableToposSquare_of_isPullbackSquare`: a pullback square of `RTop` whose right
  side is proper is left adjointable.
* `isIso_map_unit_app_iff_of_isPullbackSquare`: in such a square, `q^*` sends the unit
  `F ⟶ p_* p^* F` to an equivalence if and only if the unit `K ⟶ p'_* p'^* K` is an equivalence for
  `K = q^* F`.
* `isFullyFaithful_closedSubtoposInverseImage_iff`: the case of the closed subtopos `Y/U`.
* `hasFiberwiseTrivialShape_of_isToposCellLike`: the implication to the fibres. The points of `Y`
  have to be closed, and nothing else is needed.
* `isToposCellLike_of_hasFiberwiseTrivialShape`: the implication from the fibres. It uses in
  addition that `Shv(Y)` is hypercomplete.
* `isToposCellLike_iff_hasFiberwiseTrivialShape`: the corollary. No condition on `X` is needed.

`HigherToposTheory.Chapter7.CellLikeSheafMaps` treats proper maps `p` of Hausdorff spaces with `Y`
locally compact, by proper base change for such maps. There the morphism `p_*` is not assumed to be
proper.

## Proof

Let `y` be a point of `Y`, and let `U` be the complement of `y`. The ∞-topoi of sheaves on `{y}` and
on the fibre of `p` are the closed subtopoi `Shv(Y)/U` and `Shv(X)/p^*U`. By HTT Proposition
7.3.2.12 they form a pullback square of `RTop` with `p_*`. It is left adjointable because `p_*` is
proper. So the unit `F ⟶ p_* p^* F` is an equivalence at `y` if and only if the unit
`K ⟶ Γ(X_y, K)` is one, where `K` is the stalk of `F` at `y`. All spaces `K` occur, and equivalences
of sheaves on `Y` are detected on stalks if `Shv(Y)` is hypercomplete. The source has the same
argument for pullback squares over all points `𝒮 ⟶ Y` of an ∞-topos with enough points (HTT
Proposition 7.3.6.4).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet TopologicalSpace
  Topology
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.ClosedSubtoposLocalization (isGeometricMorphism_closedSubtopos_ι
  isInfinityTopos_closedSubtopos)
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom
  leftCylinderEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v₁ v₂ v₃ u₁ u₂ u₃

namespace HigherToposTheory.CellLikeProperMorphisms

noncomputable section

/-! ### Base change for proper geometric morphisms -/

section BaseChange

variable {X' X Y' Y : SSet.{u + 1}} {q' : GeometricMorphism.{u, u + 1} X' X}
  {p' : GeometricMorphism.{u, u + 1} X' Y'} {p : GeometricMorphism.{u, u + 1} X Y}
  {q : GeometricMorphism.{u, u + 1} Y' Y}

/-- The rectangle `X' ⟶ X = X` over `Y' ⟶ Y = Y`. -/
private def collapse (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  (stdSimplex.σ (1 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) ≫ σ

private theorem left_collapse (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    leftSquareInclusion ≫ collapse σ = σ := by
  have h : (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u + 2})) ≫
      (stdSimplex.σ (1 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) = 𝟙 _ := by
    rw [← comp_whiskerRight, show stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      𝟙 (Δ[1] : SSet.{u + 2}) by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl,
      id_whiskerRight]
  change (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{u + 2})) ≫ _ ≫ σ = σ
  rw [← Category.assoc, h, Category.id_comp]

private theorem right_collapse_right (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    rectangleRightEdge (collapse σ) = squareRightEdge σ := by
  have h : leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ rightSquareInclusion ≫
      (stdSimplex.σ (1 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) = leftCylinderEndpoint 1 Δ[1] := by
    dsimp only [rightSquareInclusion]
    apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
      apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  change leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ rightSquareInclusion ≫ _ ≫ σ = _
  rw [← Category.assoc rightSquareInclusion, ← Category.assoc, h]
  rfl

/-- **Base change for proper geometric morphisms.** A pullback square of `RTop`
```
X' ----> X
|        | p_*
v        v
Y' ----> Y
```
with `p_*` proper is left adjointable. -/
theorem isLeftAdjointableToposSquare_of_isPullbackSquare (hp : IsProperGeometricMorphism p)
    {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (hσ : IsPullbackSquare σ) (hRight : squareRightEdge σ = geometricMorphismEdge p) :
    IsLeftAdjointableToposSquare σ := by
  have h := hp (collapse σ) ⟨(left_collapse σ).symm ▸ hσ, ?_⟩
    ((right_collapse_right σ).trans hRight)
  · rwa [left_collapse] at h
  · have hd : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    have he : horizontalArrowDiagram (rightSquareInclusion ≫ collapse σ) = SSet.const
        ((horizontalArrowDiagram σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
      change horizontalArrowDiagram ((stdSimplex.δ (0 : Fin 3) ▷ Δ[1]) ≫
        (stdSimplex.σ (1 : Fin 2) ▷ Δ[1]) ≫ σ) = _
      rw [horizontalArrowDiagram_comp, horizontalArrowDiagram_comp, ← Category.assoc, hd,
        SSet.const_comp]
    have : InnerFibration (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) := arrowTarget_innerFibration
    have : ((ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    rw [← isCartesianEdge_horizontalArrowDiagram_iff, he]
    have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map
      (arrowEndpoint (rTop.{u} : SSet.{u + 2}) 1) (Edge.mk' (SSet.yonedaEquiv (SSet.const
        ((horizontalArrowDiagram σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))))).1
          (isEquivalenceEdge_const _)).1
    rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h

/-- **Units and base change.** Consider a pullback square of `RTop`
```
X' --q'_*--> X
|            |
p'_*         p_*
v            v
Y' --q_*---> Y
```
with `p_*` proper. For `F` in `Y`, the functor `q^*` sends the unit `F ⟶ p_* p^* F` to an
equivalence if and only if the unit `K ⟶ p'_* p'^* K` is an equivalence for `K = q^* F`. This is the
first step of the proof of [HTT Proposition
7.3.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=799). -/
theorem isIso_map_unit_app_iff_of_isPullbackSquare (hp : IsProperGeometricMorphism p)
    {σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}} (hσ : IsPullbackSquare σ)
    (hTop : squareTopEdge σ = geometricMorphismEdge q')
    (hBot : squareBottomEdge σ = geometricMorphismEdge q)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (adjp : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (adjp' : mapHomotopyCategory p'.inverseImage ⊣ mapHomotopyCategory p'.pushforward)
    (F : Y.HomotopyCategory) :
    IsIso ((mapHomotopyCategory q.inverseImage).map (adjp.unit.app F)) ↔
      IsIso (adjp'.unit.app ((mapHomotopyCategory q.inverseImage).obj F)) := by
  have : Y.Quasicategory := p.leftExact.1
  have : X.Quasicategory := p.leftExact.2.1
  have : Y'.Quasicategory := p'.leftExact.1
  have : X'.Quasicategory := p'.leftExact.2.1
  obtain ⟨θ, hθ⟩ := ClosedSubtoposFiberProduct.exists_iso_of_sides q' p' p q hTop hBot hLeft hRight
  obtain ⟨adjq⟩ := q.adjunction.nonempty_adjunction
  obtain ⟨adjq'⟩ := q'.adjunction.nonempty_adjunction
  have := (isLeftAdjointable_iff_isIso_pushPullTransform adjq adjq' θ).1
    (hθ.1 (isLeftAdjointableToposSquare_of_isPullbackSquare hp hσ hRight))
  exact isIso_map_unit_app_iff_of_isIso_pushPullTransform adjq adjq' adjp adjp' θ F

end BaseChange

/-! ### Closed subtopoi -/

section ClosedSubtopos

variable {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]

/-- **Units on a closed subtopos.** Let `π_* : X ⟶ Y` be a proper geometric morphism and `U` an
object of `Y`. Let `jL` be left adjoint to the inclusion of the closed subtopos `Y/U`. The
restriction `Y/U ⟶ X/π^*U` of `π^*` is fully faithful if and only if `jL` sends every unit
`F ⟶ π_* π^* F` to an equivalence. -/
theorem isFullyFaithful_closedSubtoposInverseImage_iff (π : GeometricMorphism.{u, u + 1} X Y)
    (hπ : IsProperGeometricMorphism π) (U : Y _⦋0⦌) {jL : Y ⟶ (closedSubtopos Y U : SSet.{u + 1})}
    (hj : IsQuasicategoryLeftAdjoint jL (closedSubtopos Y U).ι) (hjl : IsLeftExact jL)
    (adj : mapHomotopyCategory π.inverseImage ⊣ mapHomotopyCategory π.pushforward) :
    SimplicialMap.IsFullyFaithful (closedSubtoposInverseImage π.leftExact U) ↔
      ∀ F, IsIso ((mapHomotopyCategory jL).map (adj.unit.app F)) := by
  have hX := π.sourceTopos
  have hY := π.targetTopos
  let V := π.inverseImage.app (op ⦋0⦌) U
  obtain ⟨iL, hiL, hiL'⟩ := isGeometricMorphism_closedSubtopos_ι hX V
  let i : GeometricMorphism.{u, u + 1} (closedSubtopos X V : SSet.{u + 1}) X :=
    ⟨isInfinityTopos_closedSubtopos hX V, hX, _, iL, hiL, hiL'⟩
  let j : GeometricMorphism.{u, u + 1} (closedSubtopos Y U : SSet.{u + 1}) Y :=
    ⟨isInfinityTopos_closedSubtopos hY U, hY, _, jL, hj, hjl⟩
  have hr := isQuasicategoryLeftAdjoint_closedSubtoposInverseImage π.adjunction π.leftExact U
  let r : GeometricMorphism.{u, u + 1} (closedSubtopos X V : SSet.{u + 1})
      (closedSubtopos Y U : SSet.{u + 1}) :=
    ⟨i.sourceTopos, j.sourceTopos, _, _, hr, isLeftExact_closedSubtoposInverseImage
      (exists_isInfinityLimit_of_isInfinityTopos hY) π.leftExact U⟩
  have w : r.pushforward ≫ j.pushforward = i.pushforward ≫ π.pushforward :=
    closedSubtoposDirectImage_ι π.adjunction U
  obtain ⟨σ, h₁, h₂, h₃, h₄⟩ := exists_toposSquare_of_areHomotopic r i j π (w ▸ AreHomotopic.refl _)
  have hσ := ClosedSubtoposFiberProduct.isPullbackSquare_of_closedSubtopos_sides π U
    (i := i) (j := j) rfl rfl h₁ h₂ h₃ h₄
  have hσ' := (isPullbackSquare_swap σ).2 hσ
  obtain ⟨adjr⟩ := hr.nonempty_adjunction
  have key := isIso_map_unit_app_iff_of_isPullbackSquare (q' := i) (p' := r) (p := π) (q := j) hπ
    hσ' (by rw [← h₃]; rfl) (by rw [← h₄]; rfl) (by rw [← h₁]; rfl) (by rw [← h₂]; rfl) adj adjr
  rw [hr.isFullyFaithful_iff_isIso_unit adjr]
  refine ⟨fun h F ↦ (key F).2 (h _), fun h K ↦ ?_⟩
  -- Every object `K` of `Y/U` is `jL (j K)`.
  obtain ⟨adjj⟩ := hj.nonempty_adjunction
  obtain ⟨ff⟩ := (closedSubtopos_inclusion_isFullyFaithful U).ordinary
  have := ff.full
  have := ff.faithful
  exact (NatTrans.isIso_app_iff_of_iso adjr.unit (asIso (adjj.counit.app K))).1
    ((key ((mapHomotopyCategory (closedSubtopos Y U).ι).obj K)).1 (h _))

end ClosedSubtopos

/-! ### Fibres of a map of spaces -/

section Fibre

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y] [Small.{u} X] [Small.{u} Y]

/-- The open complement of a closed point. -/
private def pointCompl [T1Space Y] (y : Y) : Opens Y := ⟨{y}ᶜ, isOpen_compl_singleton⟩

/-- The fibre of `p` over a closed point `y` has trivial shape if and only if the restriction of
`p^*` to the closed subtopoi for the open subset `Y ∖ {y}` is fully faithful. -/
private theorem hasTrivialSheafShape_iff_closedSubtopos [T1Space Y] (p : C(X, Y)) (y : Y)
    {W : Type (u + 1)} [TopologicalSpace W] [Small.{u} W] {j : C(W, X)} (hj : IsInducing j)
    (hW : Set.range j = p ⁻¹' {y}) :
    HasTrivialSheafShape W ↔ SimplicialMap.IsFullyFaithful
      (closedSubtoposInverseImage (isLeftExact_sheafPullback p)
        (openSubterminal.{u} (pointCompl y))) := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Y).quasicategory
  let i : C(PUnit.{u + 2}, Y) := ⟨fun _ ↦ y, continuous_const⟩
  let q : C(W, PUnit.{u + 2}) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  have hsq : ∀ w, p (j w) = i (q w) := fun w ↦
    (hW.subset (Set.mem_range_self w) : p (j w) ∈ ({y} : Set Y))
  have hi : IsInducing i := (IsEmbedding.of_subsingleton i).isInducing
  have hiU : Set.range i = ((pointCompl y : Opens Y) : Set Y)ᶜ := by
    rw [pointCompl, Opens.coe_mk, compl_compl]
    exact Set.range_const
  obtain ⟨eY, heY, hY⟩ : ∃ e : (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}) ⟶
      (closedSubtopos (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
        (openSubterminal (pointCompl y)) : SSet.{u + 1}),
      categoricalEquivalences e ∧ e ≫ (closedSubtopos _ _).ι = sheafDirectImage i spaces.{u} := by
    rw [closedSubtopos_eq_closedComplement]
    exact ⟨_, categoricalEquivalences_lift_sheafDirectImage i _ hi hiU, Subcomplex.lift_ι _ _⟩
  obtain ⟨eX, heX, hX⟩ : ∃ e : (sheavesOfSpace W spaces.{u} : SSet.{u + 1}) ⟶
      (closedSubtopos (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
        ((sheafPullback p).app (op ⦋0⦌) (openSubterminal (pointCompl y))) : SSet.{u + 1}),
      categoricalEquivalences e ∧ e ≫ (closedSubtopos _ _).ι = sheafDirectImage j spaces.{u} := by
    have hjU : Set.range j = (((pointCompl y).comap p : Opens X) : Set X)ᶜ := by
      rw [hW, pointCompl]
      ext x
      simp
    rw [closedSubtopos_sheafPullback_openSubterminal, closedSubtopos_eq_closedComplement]
    exact ⟨_, categoricalEquivalences_lift_sheafDirectImage j _ hj hjU, Subcomplex.lift_ι _ _⟩
  have hr := isQuasicategoryLeftAdjoint_closedSubtoposInverseImage (sheafPullback_isLeftAdjoint p)
    (isLeftExact_sheafPullback p) (openSubterminal.{u} (pointCompl y))
  have w : eX ≫ closedSubtoposDirectImage (sheafPullback_isLeftAdjoint p) _ =
      sheafDirectImage q spaces.{u} ≫ eY := by
    apply (cancel_mono (closedSubtopos (sheavesOfSpace Y spaces.{u} : SSet.{u + 1})
      (openSubterminal (pointCompl y))).ι).1
    rw [Category.assoc, closedSubtoposDirectImage_ι, ← Category.assoc, hX, Category.assoc, hY]
    exact sheafDirectImage_square spaces.{u} hsq
  obtain ⟨t, ht₁, ht₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 heX
  have ht₁ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ht₁
  have ht₂ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ht₂
  have ht : SimplicialMap.IsCategoricalEquivalence t :=
    .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse _).2
      ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ht₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ht₁⟩)
  have h' := isQuasicategoryLeftAdjoint_comp _ _ _ _ hr
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id ht₂ ht₁)
  rw [w] at h'
  rw [hasTrivialSheafShape_iff_isFullyFaithful_sheafPullback q,
    isFullyFaithful_iff_of_rightAdjoint_comp (.of_categoricalEquivalences _ heY)
      (sheafPullback_isLeftAdjoint q) h']
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp ((SimplicialMap.isGeometricEquivalence_iff t).1 ht).1⟩
  have heX' := ((SimplicialMap.isGeometricEquivalence_iff eX).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ heX)).1
  have hh := ht₂.comp_left (closedSubtoposInverseImage (isLeftExact_sheafPullback p)
    (openSubterminal.{u} (pointCompl y)))
  rw [Category.comp_id, ← Category.assoc] at hh
  exact isFullyFaithful_of_areHomotopic hh (h.comp heX')

/-- Consider adjunctions `L ⊣ R` and `L' ⊣ R'` with the same source `C` of the left adjoints. If
every `R' K` is isomorphic to an object in the image of `R`, then `L'` inverts every morphism
inverted by `L`. -/
private theorem isIso_map_of_essImage {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {L' : C ⥤ E} {R' : E ⥤ C} (adj' : L' ⊣ R') (h : ∀ K, R.essImage (R'.obj K)) {F G : C}
    (f : F ⟶ G) [IsIso (L.map f)] : IsIso (L'.map f) := by
  refine isIso_of_coyoneda_map_bijective _ fun K ↦ ?_
  have h₁ (M : D) : Function.Bijective fun g : G ⟶ R.obj M ↦ f ≫ g := by
    have e : (fun g : G ⟶ R.obj M ↦ f ≫ g) =
        adj.homEquiv F M ∘ (fun g ↦ L.map f ≫ g) ∘ (adj.homEquiv G M).symm := by
      funext g
      simp [Adjunction.homEquiv_naturality_left]
    rw [e]
    exact (adj.homEquiv F M).bijective.comp
      ((asIso (L.map f)).homFromEquiv.symm.bijective.comp (adj.homEquiv G M).symm.bijective)
  have h₂ : Function.Bijective fun g : G ⟶ R'.obj K ↦ f ≫ g := by
    obtain ⟨M, ⟨e⟩⟩ := h K
    have he : (fun g : G ⟶ R'.obj K ↦ f ≫ g) =
        (e.homToEquiv (Z := F)) ∘ (fun g ↦ f ≫ g) ∘ (e.homToEquiv (Z := G)).symm := by
      funext g
      simp [Iso.homToEquiv]
    rw [he]
    exact e.homToEquiv.bijective.comp ((h₁ M).comp e.homToEquiv.symm.bijective)
  have e : (fun g : L'.obj G ⟶ K ↦ L'.map f ≫ g) =
      (adj'.homEquiv F K).symm ∘ (fun g ↦ f ≫ g) ∘ adj'.homEquiv G K := by
    funext g
    simp [← Adjunction.homEquiv_naturality_left]
  exact e ▸ (adj'.homEquiv F K).symm.bijective.comp (h₂.comp (adj'.homEquiv G K).bijective)

/-- The skyscraper sheaves at a closed point `y` are trivial on `Y ∖ {y}`. -/
private theorem pointOfSpace_mem_closedSubtopos [T1Space Y] (y : Y) (K : spaces.{u} _⦋0⦌) :
    (pointOfSpace y).pushforward.app (op ⦋0⦌) K ∈ (closedSubtopos
      (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) (openSubterminal (pointCompl y))).obj
        (op ⦋0⦌) := by
  rw [closedSubtopos_eq_closedComplement, mem_closedComplement_iff, isTrivialOn_openSubterminal_iff]
  intro V hV
  obtain ⟨P, hP, -, hP'⟩ := pointOfSpace_pushforward y K
  rw [sheafValue, hP]
  exact hP' (memOrderHom y V) fun h ↦ hV (h.symm.le trivial : y ∈ V) rfl

/-- Let `y` be a closed point. A morphism of sheaves on `Y` which becomes an equivalence in the
closed subtopos for `Y ∖ {y}` is an equivalence on stalks at `y`. -/
private theorem isIso_map_pointOfSpace_of_closedSubtopos [T1Space Y] (y : Y)
    {jL : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) ⟶ (closedSubtopos
      (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) (openSubterminal (pointCompl y)) : SSet.{u + 1})}
    (hj : IsQuasicategoryLeftAdjoint jL (closedSubtopos _ _).ι)
    {F G : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).HomotopyCategory} (f : F ⟶ G)
    (hf : IsIso ((mapHomotopyCategory jL).map f)) :
    IsIso ((mapHomotopyCategory (pointOfSpace y).inverseImage).map f) := by
  obtain ⟨adj⟩ := hj.nonempty_adjunction
  obtain ⟨adj'⟩ := (pointOfSpace y).adjunction.nonempty_adjunction
  refine isIso_map_of_essImage adj adj' (fun K ↦ ?_) f
  induction K using HomotopyCategory.rec with
  | mk K =>
    exact ⟨HomotopyCategory.mk ⟨_, pointOfSpace_mem_closedSubtopos y K⟩, ⟨Iso.refl _⟩⟩

variable [T1Space Y] {p : C(X, Y)}

/-- **The fibres of a cell-like morphism.** Let `p : X ⟶ Y` be a continuous map to a space with
closed points, and suppose that `p_* : Shv(X) ⟶ Shv(Y)` is a proper geometric morphism and `p^*` is
fully faithful. Then every fibre `W` of `p` has trivial shape. -/
theorem hasTrivialSheafShape_fibre_of_isProperGeometricMorphism
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p))
    (h : SimplicialMap.IsFullyFaithful (sheafPullback p)) {y : Y} {W : Type (u + 1)}
    [TopologicalSpace W] [Small.{u} W] {j : C(W, X)} (hj : IsInducing j)
    (hW : Set.range j = p ⁻¹' {y}) : HasTrivialSheafShape W := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Y).quasicategory
  obtain ⟨jL, hjL, hjl⟩ := isGeometricMorphism_closedSubtopos_ι (isInfinityTopos_sheavesOfSpace Y)
    (openSubterminal.{u} (pointCompl y))
  obtain ⟨adj⟩ := (sheafPullback_isLeftAdjoint p).nonempty_adjunction
  have hunit := ((sheafPullback_isLeftAdjoint p).isFullyFaithful_iff_isIso_unit adj).1 h
  exact (hasTrivialSheafShape_iff_closedSubtopos p y hj hW).2
    ((isFullyFaithful_closedSubtoposInverseImage_iff (sheafGeometricMorphism p) hp _ hjL hjl adj).2
      fun F ↦ @Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory jL) _ (hunit F))

/-- **Maps with fibres of trivial shape.** Let `p : X ⟶ Y` be a continuous map to a space with
closed points such that `Shv(Y)` is hypercomplete, and suppose that `p_* : Shv(X) ⟶ Shv(Y)` is a
proper geometric morphism. If all fibres of `p` have trivial shape, then `p^*` is fully faithful. -/
theorem isFullyFaithful_sheafPullback_of_isProperGeometricMorphism
    (hY : hypercompletion (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) = ⊤)
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p)) {W : Y → Type (u + 1)}
    [∀ y, TopologicalSpace (W y)] [∀ y, Small.{u} (W y)] {j : ∀ y, C(W y, X)}
    (hj : ∀ y, IsInducing (j y)) (hW : ∀ y, Set.range (j y) = p ⁻¹' {y})
    (h : ∀ y, HasTrivialSheafShape (W y)) : SimplicialMap.IsFullyFaithful (sheafPullback p) := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Y).quasicategory
  obtain ⟨adj⟩ := (sheafPullback_isLeftAdjoint p).nonempty_adjunction
  refine ((sheafPullback_isLeftAdjoint p).isFullyFaithful_iff_isIso_unit adj).2 fun F ↦ ?_
  have hpt (y : Y) : IsIso ((mapHomotopyCategory (pointOfSpace y).inverseImage).map
      (adj.unit.app F)) := by
    obtain ⟨jL, hjL, hjl⟩ := isGeometricMorphism_closedSubtopos_ι (isInfinityTopos_sheavesOfSpace Y)
      (openSubterminal.{u} (pointCompl y))
    exact isIso_map_pointOfSpace_of_closedSubtopos y hjL _
      ((isFullyFaithful_closedSubtoposInverseImage_iff (sheafGeometricMorphism p) hp _ hjL hjl
        adj).1 ((hasTrivialSheafShape_iff_closedSubtopos p y (hj y) (hW y)).1 (h y)) F)
  induction F using HomotopyCategory.rec with | mk F => ?_
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom (adj.unit.app (HomotopyCategory.mk F))
  rw [← hf] at hpt ⊢
  have he : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge))).edge = f.edge :=
    Equiv.apply_symm_apply _ _
  exact isIso_homMk_of_edge_eq _ _ he (hypercompletion_eq_top_iff.1 hY
    (SSet.yonedaEquiv.symm f.edge) ((isNConnective_iff_of_edge_eq he _).2
      (isNConnective_top_iff_forall_isIso_map.2 hpt)))

end Fibre

/-! ### The corollary -/

section FiniteDimension

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion of the fibre of `p` over `y`, in the next universe. -/
private def fibreInclusion (p : C(X, Y)) (y : Y) :
    C(ULift.{u + 1} (p ⁻¹' {y}), ULift.{u + 1} X) :=
  uliftContinuousMap ⟨Subtype.val, continuous_subtype_val⟩

private theorem range_fibreInclusion (p : C(X, Y)) (y : ULift.{u + 1} Y) :
    Set.range (fibreInclusion p y.down) = uliftContinuousMap.{u, u + 1} p ⁻¹' {y} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ULift.down_injective w.down.2
  · intro hx
    exact ⟨⟨⟨x.down, congrArg ULift.down hx⟩⟩, rfl⟩

private theorem isInducing_fibreInclusion (p : C(X, Y)) (y : Y) :
    IsInducing (fibreInclusion p y) :=
  Homeomorph.ulift.symm.isInducing.comp
    (IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing)

variable {p : C(X, Y)}

/-- **HTT Corollary 7.3.6.5, from the morphism to the fibres.** Let `p : X ⟶ Y` be a continuous map
to a space with closed points. If `p_* : Shv(X) ⟶ Shv(Y)` is cell-like, then every fibre of `p` has
trivial shape. Neither paracompactness nor a condition on the dimension is needed. As elsewhere in
the Book, `Shv(X)` is formed on the copy of `X` in the next universe. -/
theorem hasFiberwiseTrivialShape_of_isToposCellLike [T1Space Y]
    (h : IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))) :
    HasFiberwiseTrivialShape p := by
  have : T1Space (ULift.{u + 1} Y) := Homeomorph.ulift.symm.t1Space
  exact fun y ↦ hasTrivialSheafShape_fibre_of_isProperGeometricMorphism h.1 h.2
    (isInducing_fibreInclusion p y) (range_fibreInclusion p ⟨y⟩)

/-- **HTT Corollary 7.3.6.5, from the fibres to the morphism.** Let `Y` be a space with closed
points such that `Shv(Y)` is hypercomplete, and let `p : X ⟶ Y` be a continuous map such that
`p_* : Shv(X) ⟶ Shv(Y)` is a proper geometric morphism. If every fibre of `p` has trivial shape,
then `p_*` is cell-like. -/
theorem isToposCellLike_of_hasFiberwiseTrivialShape [T1Space Y]
    (hY : hypercompletion (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) = ⊤)
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)))
    (h : HasFiberwiseTrivialShape p) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  have : T1Space (ULift.{u + 1} Y) := Homeomorph.ulift.symm.t1Space
  exact ⟨hp, isFullyFaithful_sheafPullback_of_isProperGeometricMorphism hY hp
    (W := fun y ↦ ULift.{u + 1} (p ⁻¹' {y.down})) (j := fun y ↦ fibreInclusion p y.down)
    (fun y ↦ isInducing_fibreInclusion p y.down) (range_fibreInclusion p) fun y ↦ h y.down⟩

/-- **HTT Corollary 7.3.6.5.** Let `p : X ⟶ Y` be a continuous map to a paracompact Hausdorff space
of finite covering dimension, and suppose that `p_* : Shv(X) ⟶ Shv(Y)` is a proper geometric
morphism. Then `p_*` is cell-like if and only if every fibre `X_y` has trivial shape.

The source assumes that `X` is paracompact as well. This is not needed. The space `Y` need not be
locally compact, and `p` need not be a proper map. -/
theorem isToposCellLike_iff_hasFiberwiseTrivialShape [T2Space Y] [ParacompactSpace Y] {n : ℕ}
    (hY : HasCoveringDimLE Y n)
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))) :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) ↔
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y})) :=
  ⟨hasFiberwiseTrivialShape_of_isToposCellLike,
    isToposCellLike_of_hasFiberwiseTrivialShape hY.hypercompletion_eq_top_of_paracompactSpace hp⟩

end FiniteDimension

end

end HigherToposTheory.CellLikeProperMorphisms
