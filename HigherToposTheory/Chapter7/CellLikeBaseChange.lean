module

public import HigherToposTheory.Chapter6.ToposSectionProperties
public import HigherToposTheory.Chapter7.CellLikeProperMorphisms
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints

/-!
# Stability of Cell-Like Geometric Morphisms Under Base Change (HTT Remark 7.3.6.8)

[HTT Remark 7.3.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=801) (April 9, 2017,
printed p. 783) states without proof that the class of cell-like geometric morphisms
(`IsToposCellLike IsProperGeometricMorphism`) is stable under base change: in a pullback square
```
X' --q'_*--> X
|            |
p'_*         p_*
v            v
Y' --q_*---> Y
```
of `RTop`, if `p_*` is cell-like then `p'_*` is also cell-like.

This module proves:

1. **Properness stability** (`isProperGeometricMorphism_of_isPullbackSquare_cellLike`):
   in any pullback square of `rTop.{u}` whose right edge `p_*` is cell-like, `p'_*` is proper
   (from `ProperGeometricMorphisms.isProperGeometricMorphism_of_isPullbackSquare`).
2. **Unit criterion on the image of `q^*`** (`isIso_unit_app_inverseImage_of_isPullbackSquare`):
   in any pullback square of `rTop.{u}` with `p_*` cell-like, the unit `K ⟶ p'_* p'^* K` is an
   equivalence for every `K` in the image of `q^*`.
3. **Unconditional base change along essentially surjective inverse images and subtopoi**:
   - `isToposCellLike_of_isPullbackSquare_of_essSurj`: if `mapHomotopyCategory q.inverseImage` is
     essentially surjective, then `p'_*` is cell-like.
   - `isToposCellLike_of_isPullbackSquare_of_fullyFaithful`: if `q_*` is fully faithful (for
     example, any left-exact localization / subtopos `Y' ↪ Y`), then `p'_*` is cell-like.
4. **Functor-topos postcomposition stability** (`postcomposeGeometricMorphism`,
   `hasFullyFaithfulInverseImage_postcompose`): for any small simplicial set `K`, postcomposition
   with a geometric morphism `p_* : X ⟶ Y` is a geometric morphism
   `Fun(K, X) ⟶ Fun(K, Y)` whose inverse image is fully faithful whenever `p^*` is.
5. **General factorization reduction of Remark 7.3.6.8**
   (`isToposCellLike_of_isPullbackSquare_of_factorization`): in any pullback square `σ` of
   `rTop.{u}` with `p_*` cell-like, if `σ` is the outer square of a rectangle in `rTop.{u}` whose
   right square is a pullback with middle vertical edge having fully faithful inverse image (such
   as `Fun(C^op, X) ⟶ Fun(C^op, Y)`) and whose bottom-left edge has essentially surjective inverse
   image (such as a subtopos factorization `Y' ↪ Fun(C^op, Y)`), then `p'_*` is cell-like.
   Constructing this product/pullback factorization in `rTop.{u}` depends on pullbacks in `RTop`
   (HTT Proposition 6.3.4.6, tracked separately).
6. **Topological base-change stability** (`IsToposCellLikeMap.pullback_of_finiteDim`):
   for a continuous map `q : C(Y', Y)` between Hausdorff spaces with `Y` locally compact and `Y'`
   locally compact, paracompact, and of finite covering dimension, the topological pullback
   `p' : X ×_Y Y' ⟶ Y'` of any topos-theoretic cell-like map `p : C(X, Y)` (with `X` Hausdorff)
   is topos-theoretic cell-like.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace Topology
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeProperMorphisms
open HigherToposTheory.FilteredDiagonalBaseChange
open scoped Simplicial

namespace HigherToposTheory.CellLikeBaseChange

noncomputable section

/-! ### 1. Topos-theoretic base change in `rTop` -/

section RTopBaseChange

universe u

variable {X' Y' X Y : SSet.{u + 1}}
  {q' : GeometricMorphism.{u, u + 1} X' X} {p' : GeometricMorphism.{u, u + 1} X' Y'}
  {p : GeometricMorphism.{u, u + 1} X Y} {q : GeometricMorphism.{u, u + 1} Y' Y}

/-- Properness clause of HTT Remark 7.3.6.8: in any pullback square of `rTop.{u}`, if the right
vertical edge `p` is cell-like then the left vertical edge `p'` is proper. -/
theorem isProperGeometricMorphism_of_isPullbackSquare_cellLike
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (hp : IsToposCellLike IsProperGeometricMorphism p) :
    IsProperGeometricMorphism p' :=
  isProperGeometricMorphism_of_isPullbackSquare σ hσ hLeft hRight hp.1

/-- In any pullback square of `rTop.{u}` whose right vertical edge `p` is cell-like, the adjunction
unit of `p'^* ⊣ p'_*` is an isomorphism on every object in the image of `q^*`. -/
theorem isIso_unit_app_inverseImage_of_isPullbackSquare
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hTop : squareTopEdge σ = geometricMorphismEdge q')
    (hBot : squareBottomEdge σ = geometricMorphismEdge q)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (hp : IsToposCellLike IsProperGeometricMorphism p)
    (adjp' : mapHomotopyCategory p'.inverseImage ⊣ mapHomotopyCategory p'.pushforward)
    (F : Y.HomotopyCategory) :
    IsIso (adjp'.unit.app ((mapHomotopyCategory q.inverseImage).obj F)) := by
  have : Y.Quasicategory := p.leftExact.1
  have : X.Quasicategory := p.leftExact.2.1
  obtain ⟨adjp⟩ := p.adjunction.nonempty_adjunction
  have hunit : IsIso (adjp.unit.app F) :=
    (hasFullyFaithfulInverseImage_iff_isIso_unit p adjp).1 hp.2 F
  exact (isIso_map_unit_app_iff_of_isPullbackSquare hp.1 hσ hTop hBot hLeft hRight adjp adjp' F).1
    inferInstance

/-- **Base-change stability of cell-like morphisms along essentially surjective inverse images.**
In a pullback square of `rTop.{u}`, if `p_*` is cell-like and `mapHomotopyCategory q.inverseImage`
is essentially surjective, then `p'_*` is cell-like. -/
theorem isToposCellLike_of_isPullbackSquare_of_essSurj
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hTop : squareTopEdge σ = geometricMorphismEdge q')
    (hBot : squareBottomEdge σ = geometricMorphismEdge q)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (hp : IsToposCellLike IsProperGeometricMorphism p)
    (hq : (mapHomotopyCategory q.inverseImage).EssSurj) :
    IsToposCellLike IsProperGeometricMorphism p' := by
  refine ⟨isProperGeometricMorphism_of_isPullbackSquare σ hσ hLeft hRight hp.1, ?_⟩
  have : Y'.Quasicategory := p'.leftExact.1
  have : X'.Quasicategory := p'.leftExact.2.1
  obtain ⟨adjp'⟩ := p'.adjunction.nonempty_adjunction
  rw [hasFullyFaithfulInverseImage_iff_isIso_unit p' adjp']
  intro K
  have hImg : IsIso (adjp'.unit.app ((mapHomotopyCategory q.inverseImage).obj
      (hq.mem_essImage K).witness)) :=
    isIso_unit_app_inverseImage_of_isPullbackSquare σ hσ hTop hBot hLeft hRight hp adjp' _
  exact (NatTrans.isIso_app_iff_of_iso adjp'.unit (hq.mem_essImage K).getIso).1 hImg

/-- If the direct image `q_*` of a geometric morphism is fully faithful (i.e. `Y' ↪ Y` is a
subtopos / left-exact localization), then `mapHomotopyCategory q.inverseImage` is essentially
surjective. -/
theorem essSurj_mapHomotopyCategory_inverseImage_of_fullyFaithful
    (q : GeometricMorphism.{u, u + 1} Y' Y)
    (hq : SimplicialMap.IsFullyFaithful q.pushforward) :
    (mapHomotopyCategory q.inverseImage).EssSurj := by
  have : Y.Quasicategory := q.leftExact.1
  have : Y'.Quasicategory := q.leftExact.2.1
  obtain ⟨adjq⟩ := q.adjunction.nonempty_adjunction
  have hff : (mapHomotopyCategory q.pushforward).FullyFaithful := hq.ordinary.some
  have : (mapHomotopyCategory q.pushforward).Full := hff.full
  have : (mapHomotopyCategory q.pushforward).Faithful := hff.faithful
  refine ⟨fun K ↦ ⟨(mapHomotopyCategory q.pushforward).obj K, ⟨asIso (adjq.counit.app K)⟩⟩⟩

/-- **Base-change stability of cell-like morphisms along subtopoi / geometric embeddings.**
In a pullback square of `rTop.{u}`, if `p_*` is cell-like and `q_*` is fully faithful, then
`p'_*` is cell-like. -/
theorem isToposCellLike_of_isPullbackSquare_of_fullyFaithful
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hTop : squareTopEdge σ = geometricMorphismEdge q')
    (hBot : squareBottomEdge σ = geometricMorphismEdge q)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p')
    (hRight : squareRightEdge σ = geometricMorphismEdge p)
    (hp : IsToposCellLike IsProperGeometricMorphism p)
    (hq : SimplicialMap.IsFullyFaithful q.pushforward) :
    IsToposCellLike IsProperGeometricMorphism p' :=
  isToposCellLike_of_isPullbackSquare_of_essSurj σ hσ hTop hBot hLeft hRight hp
    (essSurj_mapHomotopyCategory_inverseImage_of_fullyFaithful q hq)

/-! ### 2. Functor-topos postcomposition stability -/

/-- Postcomposing with a geometric morphism `p : X ⟶ Y` defines a geometric morphism
`Fun(K, X) ⟶ Fun(K, Y)` for every small simplicial set `K`. -/
@[expose] def postcomposeGeometricMorphism (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (p : GeometricMorphism.{u, u + 1} X Y) :
    GeometricMorphism.{u, u + 1} ((ihom K).obj X) ((ihom K).obj Y) where
  sourceTopos := isInfinityTopos_functorSimplicialSet_of_small p.sourceTopos
  targetTopos := isInfinityTopos_functorSimplicialSet_of_small p.targetTopos
  pushforward := (ihom K).map p.pushforward
  inverseImage := (ihom K).map p.inverseImage
  adjunction := isQuasicategoryLeftAdjoint_ihom_map p.adjunction K
  leftExact :=
    have : Y.Quasicategory := p.leftExact.1
    have : X.Quasicategory := p.leftExact.2.1
    isLeftExact_ihom_map
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
        (ClosedSubtoposPullback.exists_isInfinityLimit_of_isInfinityTopos p.targetTopos)) p.leftExact

/-- Postcomposition `(ihom K).map` preserves `AreHomotopic`. -/
theorem areHomotopic_ihom_map (K : SSet.{u + 1}) {A B : SSet.{u + 1}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((ihom K).map f) ((ihom K).map g) := by
  have : ((ihom K).obj B).Quasicategory := functorSimplicialSet_quasicategory K B
  have hcur (u : A ⟶ B) : (ihom K).map u = curry ((ihom.ev K).app A ≫ u) := by
    apply uncurry_injective
    rw [uncurry_curry, MonoidalClosed.uncurry_eq]
    exact (ihom.ev K).naturality u
  rw [hcur f, hcur g, areHomotopic_iff_areLeftHomotopic]
  exact (areLeftHomotopic_curry_iff _ _).2
    ((areHomotopic_iff_areLeftHomotopic _ _).1 (h.comp_left ((ihom.ev K).app A)))

/-- Postcomposition with a geometric morphism preserves having a fully faithful inverse image. -/
theorem hasFullyFaithfulInverseImage_postcompose (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (p : GeometricMorphism.{u, u + 1} X Y) (hp : HasFullyFaithfulInverseImage p) :
    HasFullyFaithfulInverseImage (postcomposeGeometricMorphism K p) := by
  have : Y.Quasicategory := p.leftExact.1
  rw [hasFullyFaithfulInverseImage_iff_areHomotopic_id] at hp ⊢
  change AreHomotopic ((ihom K).map p.inverseImage ≫ (ihom K).map p.pushforward)
    (𝟙 ((ihom K).obj Y))
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
  exact areHomotopic_ihom_map K hp

/-! ### 3. General factorization reduction of HTT Remark 7.3.6.8 -/

/-- **General factorization reduction for HTT Remark 7.3.6.8.** Given a rectangle
`R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}`
```
X' --r'_*--> E_X --π'_*--> X
|             |            |
p'_*         p̃_*          p_*
v             v            v
Y' --r_*---> E_Y --π_*---> Y
```
whose outer square and right square are pullback squares in `rTop.{u}`, if `p_*` is proper, the
middle vertical edge `p̃_*` has fully faithful inverse image (for example
`postcomposeGeometricMorphism (C.op) p`), and the bottom-left edge `r_*` has essentially surjective
inverse image (for example a subtopos embedding `Y' ↪ Fun(C^op, Y)`), then `p'_*` is cell-like. -/
theorem isToposCellLike_of_isPullbackSquare_of_factorization
    {EX EY : SSet.{u + 1}}
    {r' : GeometricMorphism.{u, u + 1} X' EX} {r : GeometricMorphism.{u, u + 1} Y' EY}
    {pMid : GeometricMorphism.{u, u + 1} EX EY}
    (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hOuter : IsPullbackSquare (outerSquareInclusion ≫ R))
    (hRightPb : IsPullbackSquare (rightSquareInclusion ≫ R))
    (hLeftTop : squareTopEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge r')
    (hLeftBot : squareBottomEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge r)
    (hLeftEdge : squareLeftEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge p')
    (hMidLeft : squareRightEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge pMid)
    (hMidRight : squareLeftEdge (rightSquareInclusion ≫ R) = geometricMorphismEdge pMid)
    (hRightEdge : squareRightEdge (rightSquareInclusion ≫ R) = geometricMorphismEdge p)
    (hpProper : IsProperGeometricMorphism p)
    (hMidFF : HasFullyFaithfulInverseImage pMid)
    (hrEss : (mapHomotopyCategory r.inverseImage).EssSurj) :
    IsToposCellLike IsProperGeometricMorphism p' := by
  have hLeftPb : IsPullbackSquare (leftSquareInclusion ≫ R) :=
    (isPullbackSquare_left_iff_outer_of_right R hRightPb).2 hOuter
  have hMidProper : IsProperGeometricMorphism pMid :=
    isProperGeometricMorphism_of_isPullbackSquare (rightSquareInclusion ≫ R) hRightPb
      hMidRight hRightEdge hpProper
  exact isToposCellLike_of_isPullbackSquare_of_essSurj (leftSquareInclusion ≫ R) hLeftPb
    hLeftTop hLeftBot hLeftEdge hMidLeft ⟨hMidProper, hMidFF⟩ hrEss

end RTopBaseChange

/-! ### 4. Topological base-change stability -/

section TopologicalBaseChange

universe u

variable {X Y Y' : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']

/-- The topological fiber product `X ×_Y Y'` of continuous maps `p : C(X, Y)` and `q : C(Y', Y)`. -/
abbrev TopPullback (p : C(X, Y)) (q : C(Y', Y)) : Type u :=
  { a : X × Y' // p a.1 = q a.2 }

/-- The base-changed projection `X ×_Y Y' ⟶ Y'`. -/
@[expose] def topPullbackSnd (p : C(X, Y)) (q : C(Y', Y)) : C(TopPullback p q, Y') :=
  ⟨fun a ↦ a.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The projection `X ×_Y Y' ⟶ X`. -/
@[expose] def topPullbackFst (p : C(X, Y)) (q : C(Y', Y)) : C(TopPullback p q, X) :=
  ⟨fun a ↦ a.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Proper maps of topological spaces are stable under arbitrary base change. -/
theorem isProperMap_topPullbackSnd {p : C(X, Y)} (hp : IsProperMap p)
    (q : C(Y', Y)) : IsProperMap (topPullbackSnd p q) := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨(topPullbackSnd p q).continuous, fun 𝒰 y' hy' ↦ ?_⟩
  have hq : Filter.Tendsto (p ∘ (topPullbackFst p q)) 𝒰 (nhds (q y')) := by
    have heq : (p : X → Y) ∘ (topPullbackFst p q) = (q : Y' → Y) ∘ (topPullbackSnd p q) := by
      funext a
      exact a.2
    rw [heq]
    exact (q.continuous.tendsto y').comp hy'
  obtain ⟨x, hpx, hx⟩ := (isProperMap_iff_ultrafilter.mp hp).2 (𝒰 := 𝒰.map (topPullbackFst p q))
    (y := q y') hq
  refine ⟨⟨(x, y'), hpx⟩, rfl, ?_⟩
  change Filter.Tendsto id (𝒰 : Filter (TopPullback p q)) (nhds ⟨(x, y'), hpx⟩)
  rw [tendsto_subtype_rng, nhds_prod_eq]
  exact Filter.Tendsto.prodMk hx hy'

/-- The fiber of `topPullbackSnd p q` over `y' : Y'` is homeomorphic to the fiber of `p` over
`q y'`. -/
@[expose] def topPullbackSndFiberHomeomorph (p : C(X, Y)) (q : C(Y', Y)) (y' : Y') :
    (topPullbackSnd p q ⁻¹' {y'} : Set (TopPullback p q)) ≃ₜ (p ⁻¹' {q y'} : Set X) where
  toFun a := ⟨a.1.1.1, a.1.2.trans (congrArg q a.2)⟩
  invFun x := ⟨⟨(x.1, y'), x.2⟩, rfl⟩
  left_inv a := Subtype.ext (Subtype.ext (Prod.ext rfl a.2.symm))
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

/-- **Topological base-change stability for cell-like maps.** Let `p : C(X, Y)` be a
topos-theoretic cell-like map between Hausdorff spaces with `Y` locally compact, and let
`q : C(Y', Y)` be any continuous map from a locally compact, paracompact Hausdorff space `Y'` of
finite covering dimension. Then the pulled-back map `topPullbackSnd p q : C(X ×_Y Y', Y')` is
topos-theoretic cell-like. -/
theorem IsToposCellLikeMap.pullback_of_finiteDim [T2Space X] [T2Space Y] [T2Space Y']
    [LocallyCompactSpace Y] [LocallyCompactSpace Y'] [ParacompactSpace Y']
    {n : ℕ} (hY' : HasCoveringDimLE Y' n) {p : C(X, Y)} (hp : IsToposCellLikeMap p)
    (q : C(Y', Y)) : IsToposCellLikeMap (topPullbackSnd p q) := by
  have hProper : IsProperMap (topPullbackSnd p q) := isProperMap_topPullbackSnd hp.1 q
  rw [isToposCellLikeMap_iff_hasFiberwiseTrivialShape_of_finiteDim hY' hProper]
  intro y'
  have hF : HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {q y'})) :=
    hp.hasFiberwiseTrivialShape (q y')
  exact ((isToposCellLikeMap_of_homeomorph (topPullbackSndFiberHomeomorph p q y')).hasTrivialSheafShape_iff).2 hF

end TopologicalBaseChange

end

end HigherToposTheory.CellLikeBaseChange
