module

public import HigherToposTheory.Chapter6.LocalMorphismClasses.Core
public import HigherToposTheory.Chapter6.LocalMorphismClasses.ShapeHelpers
public import HigherToposTheory.Chapter6.SpacesDescent
public import HigherToposTheory.Chapter6.InverseImageFunctors

import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter4.NatSpineCofinality
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import all HigherToposTheory.Chapter4.KappaSmallColimits
import all HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter4.UndercategoryVertexChange
import all HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.DiagramDecompositionRetraction
import all HigherToposTheory.Chapter6.ColimitTransformations
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowPresentation
import all HigherToposTheory.Chapter6.UniversalColimits

/-!
# Local classes of morphisms

[HTT Definition 6.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566)
(April 9, 2017, printed p. 548) and its equivalence with the coproduct-and-pushout descent
characterization of [HTT Lemma 6.1.3.7(3)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=565).

This module re-exports the core definitions, closure theorems, and `O_X^S` Cartesian-cone colimit
equivalence from `HigherToposTheory.Chapter6.LocalMorphismClasses.Core`, proves the converse
direction of HTT Lemma 6.1.3.7(3) (constructing colimit descent for all `w`-small shapes from
`w`-small coproducts and Cartesian pushouts via HTT Propositions 4.4.1.1, 4.4.2.2, 4.4.2.6,
and Lemma 6.1.3.6), and deduces:

* `isLocalMorphismClass_iff_coproductAndPushoutDescent`: for a quasicategory `X` admitting
  pullbacks and `w`-small universal colimits, a class `S` of morphisms is local if and only if
  it is pullback-stable, closed under `w`-small coproducts, and satisfies Cartesian pushout
  descent in `Fun(Δ¹, X)`.
* `isLocalMorphismClass_univ_spaces`: the class of all morphisms in `spaces.{u}` is local
  (from HTT Lemma 6.1.3.14).
* `IsLocalMorphismClass.preimage_of_isInverseImageFunctor` and
  `IsLocalMorphismClass.preimage_geometricMorphism`: preimages of local classes along inverse
  image functors of geometric morphisms into ∞-categories with descent.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory.LocalMorphismClasses

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Reusable decomposition and radial-edge helpers -/

/-- Existence of small colimits in `X` induces existence of small colimits in `Fun(Δ¹, X)`. -/
private theorem exists_colimitDiagram_arrow {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X) {M : SSet.{u}} [FunctorToTypes.Small.{w} M]
    (p : M ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    ∃ q : simplicialRightCone M ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      simplicialRightConeDiagram.app M ≫ q = p ∧ IsColimitDiagram q :=
  exists_colimitDiagram_functorSimplicialSet (K := M) (S := (Δ[1] : SSet.{u})) p fun s ↦
    @hColim M inferInstance (p ≫ evalAtVertex s X)

private theorem yonedaEquiv_simplicialJoinInr (K : SSet.{u}) :
    SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u})) = simplicialRightConeVertex K := rfl

/-- For an edge `e : Δ[1] ⟶ L` and a cone `qBar : L^▷ ⟶ Fun(Δ¹, X)`, if `e ≫ qBar|_L` is
Cartesian and the radial edge from `e(1)` is Cartesian, then the radial edge from `e(0)` is
Cartesian. -/
private theorem isCartesianEdge_radial_of_edge_and_target {X L : SSet.{u}} [X.Quasicategory]
    (qBar : simplicialRightCone L ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (e : (Δ[1] : SSet.{u}) ⟶ L)
    (he : IsCartesianEdge (arrowEndpoint X 1) (e ≫ simplicialJoinInl L Δ[0] ≫ qBar))
    (ht : IsCartesianEdge (arrowEndpoint X 1)
      (coneRadialEdge L (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ≫ qBar)) :
    IsCartesianEdge (arrowEndpoint X 1)
      (coneRadialEdge L (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≫ qBar) := by
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let tri0 : (Δ[2] : SSet.{u}) ⟶ simplicialRightCone L :=
    (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (e ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hδ2_iso : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
      simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    exact congrArg stdSimplex.map (by ext i; fin_cases i <;> rfl)
  have hc2_iso : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫
      (simplicialJoinStdIso 1 0).inv = simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    exact congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
  have hd2 : stdSimplex.δ (2 : Fin 3) ≫ tri0 = e ≫ simplicialJoinInl L Δ[0] := by
    dsimp only [tri0]
    rw [← Category.assoc, hδ2_iso]
    exact simplicialJoinInl_naturality e (𝟙 (Δ[0] : SSet.{u}))
  have hEnd0 : stdSimplex.δ (1 : Fin 2) ≫ e =
      SSet.yonedaEquiv.symm (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    congr 1; exact stdSimplex.obj₀Equiv.injective rfl
  have hEnd1 : stdSimplex.δ (0 : Fin 2) ≫ e =
      SSet.yonedaEquiv.symm (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    congr 1; exact stdSimplex.obj₀Equiv.injective rfl
  have hd0 : stdSimplex.δ (0 : Fin 3) ≫ tri0 =
      coneRadialEdge L (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    apply eq_coneRadialEdge_of_faces
    · have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
        change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 0) =
          stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 2)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
      rw [← Category.assoc, hδ, Category.assoc, hd2, ← Category.assoc, hEnd1]
    · have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
        change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 0) = _
        rw [← Functor.map_comp]
        exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
      dsimp only [tri0]
      rw [← Category.assoc, ← Category.assoc, hδ, hc2_iso]
      simpa only [Category.id_comp] using simplicialJoinInr_naturality e (𝟙 (Δ[0] : SSet.{u}))
  have hd1 : stdSimplex.δ (1 : Fin 3) ≫ tri0 =
      coneRadialEdge L (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    apply eq_coneRadialEdge_of_faces
    · have hδ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
        change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 1) =
          stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.δ 2)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
      rw [← Category.assoc, hδ, Category.assoc, hd2, ← Category.assoc, hEnd0]
    · have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) := by
        change stdSimplex.map (SimplexCategory.δ 0) ≫ stdSimplex.map (SimplexCategory.δ 1) = _
        rw [← Functor.map_comp]
        exact congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
      dsimp only [tri0]
      rw [← Category.assoc, ← Category.assoc, hδ, hc2_iso]
      simpa only [Category.id_comp] using simplicialJoinInr_naturality e (𝟙 (Δ[0] : SSet.{u}))
  have hFirst : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (2 : Fin 3) ≫ tri0 ≫ qBar) := by
    rw [← Category.assoc, hd2, Category.assoc]; exact he
  have hLast : IsCartesianEdge (arrowEndpoint X 1) (stdSimplex.δ (0 : Fin 3) ≫ tri0 ≫ qBar) := by
    rw [← Category.assoc, hd0]; exact ht
  simpa only [← Category.assoc, hd1] using
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint X 1)
      (tri0 ≫ qBar) hLast).1 hFirst

/-- Left-factor functoriality on `concreteJoin`. -/
private def concreteJoinMapLeft' {A B Y : SSet.{u}} (a : A ⟶ B) :
    DiagramDecomposition.concreteJoin A Y ⟶ DiagramDecomposition.concreteJoin B Y :=
  DiagramDecomposition.CutFamily.Hom.toSSetHom
    (D := DiagramDecomposition.joinFamily A Y) (E := DiagramDecomposition.joinFamily B Y)
    { app s := match s with
        | .leftOnly _ => fun x ↦ a.app _ x
        | .rightOnly _ => fun y ↦ y
        | .mixed _ _ => fun x ↦ (a.app _ x.1, x.2)
      comm {p q} f x := by
        cases p <;> cases q
        all_goals
          first
          | exact Fin.elim0 (f.front 0)
          | exact Fin.elim0 (f.back 0)
          | rfl
          | exact NatTrans.naturality_apply a _ _
          | exact Prod.ext (NatTrans.naturality_apply a _ _) rfl }

private theorem concreteJoinComparison_naturality_left' {A B Y : SSet.{u}} (a : A ⟶ B) :
    simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y) ≫ DiagramDecomposition.concreteJoinComparison B Y =
      DiagramDecomposition.concreteJoinComparison A Y ≫ concreteJoinMapLeft' a := by
  have hl : simplicialJoinInl A Y ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y) ≫
      DiagramDecomposition.concreteJoinComparison B Y = a ≫ DiagramDecomposition.concreteJoinInl := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      DiagramDecomposition.simplicialJoinInl_concreteJoinComparison]
  have hr : simplicialJoinInr A Y ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y) ≫
      DiagramDecomposition.concreteJoinComparison B Y = DiagramDecomposition.concreteJoinInr := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
      DiagramDecomposition.simplicialJoinInr_concreteJoinComparison]
  have hl' : simplicialJoinInl A Y ≫ DiagramDecomposition.concreteJoinComparison A Y ≫
      concreteJoinMapLeft' a = a ≫ DiagramDecomposition.concreteJoinInl := by
    rw [← Category.assoc, DiagramDecomposition.simplicialJoinInl_concreteJoinComparison]; rfl
  have hr' : simplicialJoinInr A Y ≫ DiagramDecomposition.concreteJoinComparison A Y ≫
      concreteJoinMapLeft' a = DiagramDecomposition.concreteJoinInr := by
    rw [← Category.assoc, DiagramDecomposition.simplicialJoinInr_concreteJoinComparison]; rfl
  have h : LeanFormalizations.Quasicategories.UniqueMixedSimplices
      (a ≫ DiagramDecomposition.concreteJoinInl (L := B) (Y := Y))
      (DiagramDecomposition.concreteJoinInr (L := B) (Y := Y)) := fun _ _ x y ↦ by
    simpa only [Category.assoc] using DiagramDecomposition.uniqueMixedSimplices_concreteJoin (x ≫ a) y
  exact h.existsUnique.unique ⟨hl, hr⟩ ⟨hl', hr'⟩

/-- Restricted to vertex `1` of `Δ[1]`, the cell of a 1-chain `f : i ⟶ j` factors through the cell
of `j` via `(F.map f).left`. -/
private theorem concreteJoinMapRight_vertexOne_cellMap {I : Type u} [SmallCategory I]
    {K : SSet.{u}} (F : I ⥤ Over K) {i j : I} (f : i ⟶ j) :
    DiagramDecomposition.concreteJoinMapRight (stdSimplex.δ (0 : Fin 2)) ≫
      DiagramDecomposition.cellMap F (ComposableArrows.mk₁ f) =
    concreteJoinMapLeft' (F.map f).left ≫
      DiagramDecomposition.cellMap F (ComposableArrows.mk₀ j) := by
  let σ : ComposableArrows I 1 := ComposableArrows.mk₁ f
  have hVal {l : ℕ} (d : (Δ[0] : SSet.{u}) _⦋l⦌) (a : Fin (l + 1)) :
      (SSet.stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app (op ⦋l⦌) d)) a = (1 : Fin 2) := by
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom d a) = 1
    rw [Fin.eq_zero (SSet.stdSimplex.asOrderHom d a)]
    rfl
  have hReindex {l : ℕ} (d : (Δ[0] : SSet.{u}) _⦋l⦌) :
      DiagramDecompositionRetraction.Assembly.reindex σ (SSet.stdSimplex.asOrderHom
          ((stdSimplex.δ (0 : Fin 2)).app (op ⦋l⦌) d)) =
        DiagramDecompositionRetraction.Assembly.reindex (ComposableArrows.mk₀ j)
          (SSet.stdSimplex.asOrderHom d) := by
    refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b h ↦ ?_)
    · change σ.obj ((SSet.stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app (op ⦋l⦌) d)) a) = j
      rw [hVal d a]; rfl
    · have hStep : ∀ (x y : Fin 2) (hx : x = 1) (hy : y = 1) (hle : x ≤ y),
          σ.map (homOfLE hle) =
            eqToHom (by rw [hx]; rfl) ≫ 𝟙 j ≫ eqToHom (by rw [hy]; rfl) := by
        rintro _ _ rfl rfl hle
        change σ.map (𝟙 (1 : Fin 2)) = _
        simp [σ]
      exact hStep _ _ (hVal d a) (hVal d b) (by rw [hVal d a, hVal d b])
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨s, hs, d⟩
  cases s with
  | leftOnly a =>
    refine congrArg (DiagramDecomposition.CutFamily.Simplex.mk
      (D := DiagramDecomposition.cutFamily F) _ hs) ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (F.map f)) (op ⦋a⦌)) d).symm
  | rightOnly _ =>
    exact congrArg (DiagramDecomposition.CutFamily.Simplex.mk
      (D := DiagramDecomposition.cutFamily F) _ hs) (hReindex d)
  | mixed a b =>
    refine congrArg (DiagramDecomposition.CutFamily.Simplex.mk
      (D := DiagramDecomposition.cutFamily F) _ hs)
      (DiagramDecomposition.MixedData.ext_of_heq F (hReindex d.2) ?_)
    have h0 : (SSet.stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app (op ⦋b⦌) d.2)) 0 =
        (1 : Fin 2) := hVal d.2 0
    change HEq
      ((DiagramDecomposition.chainMap F σ
        (Fin.zero_le ((SSet.stdSimplex.asOrderHom
          ((stdSimplex.δ (0 : Fin 2)).app (op ⦋b⦌) d.2)) 0))).app (op ⦋a⦌) d.1)
      (((F.map (𝟙 j)).left).app (op ⦋a⦌) (((F.map f).left).app (op ⦋a⦌) d.1))
    generalize (SSet.stdSimplex.asOrderHom ((stdSimplex.δ (0 : Fin 2)).app (op ⦋b⦌) d.2)) 0 =
      u at h0 ⊢
    subst h0
    apply heq_of_eq
    change ((F.map f).left).app (op ⦋a⦌) d.1 =
      ((F.map (𝟙 j)).left).app (op ⦋a⦌) (((F.map f).left).app (op ⦋a⦌) d.1)
    rw [F.map_id]
    rfl

/-- For any morphism `f : i ⟶ j` in a decomposition diagram `F : I ⥤ Over K`, if `coneMap F i ≫ q`
is a colimit diagram and `coneMap F j ≫ q` is Cartesian, then the nerve edge `f` in
`nerveInclusion F ≫ q` is Cartesian. -/
private theorem isCartesianEdge_nerveInclusion_of_coneMap {X K : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {I : Type u} [SmallCategory I] (F : I ⥤ Over K)
    (q : DiagramDecomposition.decompositionSSet F ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    {i j : I} (f : i ⟶ j) [FunctorToTypes.Small.{w} (F.obj i).left]
    (hColimI : IsColimitDiagram (DiagramDecomposition.coneMap F i ≫ q))
    (hCartJ : IsCartesianTransformation (DiagramDecomposition.coneMap F j ≫ q)) :
    IsCartesianEdge (arrowEndpoint X 1)
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ≫
        DiagramDecomposition.nerveInclusion F ≫ q) := by
  let L := (F.obj i).left
  let σ : ComposableArrows I 1 := ComposableArrows.mk₁ f
  let c : simplicialJoin L (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    DiagramDecomposition.concreteJoinComparison L Δ[1] ≫
      DiagramDecomposition.cellMap F σ ≫ q
  have hc0 : joinIntervalConeInclusion L 0 ≫ c = DiagramDecomposition.coneMap F i ≫ q := by
    change simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      DiagramDecomposition.concreteJoinComparison L Δ[1] ≫
      DiagramDecomposition.cellMap F σ ≫ q = DiagramDecomposition.coneMap F i ≫ q
    rw [← Category.assoc, DiagramDecomposition.concreteJoinComparison_naturality, Category.assoc]
    have hδ : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :=
      congrArg stdSimplex.map (by ext k; fin_cases k; rfl)
    rw [hδ, ← Category.assoc (DiagramDecomposition.concreteJoinMapRight _),
      DiagramDecomposition.concreteJoinMapRight_vertexZero_cellMap F σ]
    change (DiagramDecomposition.concreteJoinComparison (F.obj i).left Δ[0] ≫
      DiagramDecomposition.cellMap F (ComposableArrows.mk₀ i)) ≫ q = _
    rw [DiagramDecomposition.concreteJoinComparison_cellMap F i]
  have hc1 : joinIntervalConeInclusion L 1 ≫ c =
      simplicialJoinBifunctor.map ((F.map f).left ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        DiagramDecomposition.coneMap F j ≫ q := by
    change simplicialJoinBifunctor.map (𝟙 L ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      DiagramDecomposition.concreteJoinComparison L Δ[1] ≫
      DiagramDecomposition.cellMap F σ ≫ q = _
    rw [← Category.assoc, DiagramDecomposition.concreteJoinComparison_naturality, Category.assoc,
      ← Category.assoc (DiagramDecomposition.concreteJoinMapRight _),
      concreteJoinMapRight_vertexOne_cellMap F f,
      ← Category.assoc (DiagramDecomposition.concreteJoinComparison L Δ[0]),
      ← Category.assoc (DiagramDecomposition.concreteJoinComparison L Δ[0]),
      ← concreteJoinComparison_naturality_left', Category.assoc]
    change simplicialJoinBifunctor.map ((F.map f).left ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (DiagramDecomposition.concreteJoinComparison (F.obj j).left Δ[0] ≫
        DiagramDecomposition.cellMap F (ComposableArrows.mk₀ j)) ≫ q = _
    rw [DiagramDecomposition.concreteJoinComparison_cellMap F j]
  have hInr : simplicialJoinInr L Δ[1] ≫ c =
      SSet.yonedaEquiv.symm σ ≫ DiagramDecomposition.nerveInclusion F ≫ q := by
    have hCellInr : DiagramDecomposition.concreteJoinInr ≫ DiagramDecomposition.cellMap F σ =
        SSet.yonedaEquiv.symm (σ : (nerve I) _⦋1⦌) ≫ DiagramDecomposition.nerveInclusion F := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    dsimp only [c]
    rw [← Category.assoc, ← Category.assoc,
      DiagramDecomposition.simplicialJoinInr_concreteJoinComparison, ← Category.assoc,
      hCellInr, Category.assoc]
  rw [← hInr]
  exact isCartesianEdge_of_colimitCone_comparison hPb hColim hUniv c
    (hc0.symm ▸ hColimI) (hc1.symm ▸ hCartJ.precomp _)

/-- The three vertices of `spanHornInclusion h` map to the cone vertices of `.mid`, `.left`,
and `.right` in `decompositionSSet (spanDiagram h)`. -/
private theorem spanHornInclusion_vertex {L₀ K' L K : SSet.{u}}
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K} (h : IsPushout u a b j) [Mono u] :
    (spanHornInclusion h).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩ =
      (DiagramDecomposition.coneMap (spanDiagram h) .mid).app (op ⦋0⦌)
        (simplicialRightConeVertex L₀) ∧
    (spanHornInclusion h).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩ =
      (DiagramDecomposition.coneMap (spanDiagram h) .left).app (op ⦋0⦌)
        (simplicialRightConeVertex K') ∧
    (spanHornInclusion h).app (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm 2, by rw [horn_obj_zero]; trivial⟩ =
      (DiagramDecomposition.coneMap (spanDiagram h) .right).app (op ⦋0⦌)
        (simplicialRightConeVertex L) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (show _ = DiagramDecomposition.vertex (spanDiagram h) .mid from rfl).trans
      (DiagramDecomposition.coneMap_vertex (spanDiagram h) .mid).symm
  · exact (show _ = DiagramDecomposition.vertex (spanDiagram h) .left from rfl).trans
      (DiagramDecomposition.coneMap_vertex (spanDiagram h) .left).symm
  · exact (show _ = DiagramDecomposition.vertex (spanDiagram h) .right from rfl).trans
      (DiagramDecomposition.coneMap_vertex (spanDiagram h) .right).symm

/-! ### Step 4: Discrete nerves (small coproducts) -/

/-- Splitting `nerve (Discrete I)` as the pushout of `Δ[0]` (at `i₀`) and
`nerve (Discrete {j : I // j ≠ i₀})` over the empty nerve `nerve (Discrete PEmpty)`. -/
private theorem isPushout_discreteNerve_split (I : Type u) (i₀ : I) :
    IsPushout
      (isInitialNerveDiscretePEmpty.to (nerve (Discrete { j : I // j ≠ i₀ })))
      (isInitialNerveDiscretePEmpty.to (Δ[0] : SSet.{u}))
      (nerveMap (Discrete.functor fun x : { j : I // j ≠ i₀ } ↦ ⟨x.val⟩))
      (discreteNerveVertex I i₀) := by
  classical
  let L₀ := nerve (Discrete PEmpty.{u + 1})
  let J := { j : I // j ≠ i₀ }
  let u : L₀ ⟶ nerve (Discrete J) := isInitialNerveDiscretePEmpty.to _
  let a : L₀ ⟶ (Δ[0] : SSet.{u}) := isInitialNerveDiscretePEmpty.to _
  let b : nerve (Discrete J) ⟶ nerve (Discrete I) := nerveMap (Discrete.functor fun x ↦ ⟨x.val⟩)
  let j : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete I) := discreteNerveVertex I i₀
  have hw : u ≫ b = a ≫ j := isInitialNerveDiscretePEmpty.hom_ext _ _
  refine IsPushout.of_isColimit (c := PushoutCocone.mk b j hw) ?_
  refine PushoutCocone.IsColimit.mk hw
    (fun s ↦ (discreteNerveIsoCoproduct I).hom ≫
      Sigma.desc fun i ↦ if hi : i = i₀ then s.inr else discreteNerveVertex J ⟨i, hi⟩ ≫ s.inl)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)
  · apply (cancel_epi (discreteNerveIsoCoproduct J).inv).1
    apply Sigma.hom_ext
    intro x
    have hcomp : Sigma.ι (fun _ : J ↦ (Δ[0] : SSet.{u})) x ≫ (discreteNerveIsoCoproduct J).inv ≫ b =
        Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) x.val ≫ (discreteNerveIsoCoproduct I).inv := by
      rw [← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι,
        discreteNerveIsoCoproduct_inv_comp_ι]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]; exact ComposableArrows.ext₀ rfl
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ b, hcomp, Category.assoc,
      Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
    simp only [x.property, ↓reduceDIte, ← discreteNerveIsoCoproduct_inv_comp_ι, Category.assoc]
    rfl
  · dsimp only [j]
    rw [← discreteNerveIsoCoproduct_inv_comp_ι, Category.assoc, Iso.inv_hom_id_assoc,
      Sigma.ι_comp_desc, dite_eq_left_iff.2 fun h ↦ absurd rfl h]
  · apply (cancel_epi (discreteNerveIsoCoproduct I).inv).1
    apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceDIte]
      rw [← hm2]
      dsimp only [j]
      rw [← discreteNerveIsoCoproduct_inv_comp_ι, Category.assoc]
    · simp only [hi, ↓reduceDIte]
      rw [← hm1, ← Category.assoc, discreteNerveIsoCoproduct_inv_comp_ι]
      have hcomp : discreteNerveVertex J ⟨i, hi⟩ ≫ b = discreteNerveVertex I i := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]; exact ComposableArrows.ext₀ rfl
      rw [hcomp, ← discreteNerveIsoCoproduct_inv_comp_ι, Category.assoc]

/-- **Step 4:** Every `w`-small discrete nerve satisfies `DescendsAt`. -/
private theorem descendsAt_discreteNerve {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hPull : IsPullbackStableArrowClass S)
    (hCoprod : IsStableUnderSmallCoproducts.{u, w} S)
    (hPush : IsStableUnderCartesianArrowPushouts S)
    (I : Type u) [Small.{w} I] : DescendsAt S (nerve (Discrete I)) := by
  let E := (ihom (Δ[1] : SSet.{u})).obj X
  let : E.Quasicategory := functorSimplicialSet_quasicategory Δ[1] X
  intro α h₀ h₁ _ hMemBase
  have hApex : arrowVertexEquiv X (α.app (op ⦋0⦌) (simplicialRightConeVertex _)) ∈ S :=
    hCoprod I α h₀ h₁ fun i ↦ hMemBase (nerveVertex ⟨i⟩)
  refine ⟨?_, hApex⟩
  apply isCartesianTransformation_rightCone_of_radial (isCartesianTransformation_of_discreteNerve _)
  intro k
  obtain ⟨⟨i₀⟩, rfl⟩ := nerveVertex_surjective k
  -- Split `I = {i₀} ⨿ {j // j ≠ i₀}` as a pushout over `PEmpty`.
  let L₀ := nerve (Discrete PEmpty.{u + 1})
  let J := { j : I // j ≠ i₀ }
  have : Small.{w} J := small_subtype (α := I) (P := fun j ↦ j ≠ i₀)
  let hpo := isPushout_discreteNerve_split I i₀
  have : Mono (isInitialNerveDiscretePEmpty.to (nerve (Discrete J))) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    intro x
    exact (x.obj 0).as.elim
  let p : nerve (Discrete I) ⟶ E := simplicialRightConeDiagram.app _ ≫ α
  obtain ⟨qMid, hqMidBase, hqMidColim⟩ := exists_colimitDiagram_arrow hColim
    ((isInitialNerveDiscretePEmpty.to (Δ[0] : SSet.{u}) ≫ discreteNerveVertex I i₀) ≫ p)
  obtain ⟨qLeft, hqLeftBase, hqLeftColim⟩ := exists_colimitDiagram_arrow hColim
    (discreteNerveVertex I i₀ ≫ p)
  obtain ⟨qRight, hqRightBase, hqRightColim⟩ := exists_colimitDiagram_arrow hColim
    (nerveMap (Discrete.functor fun x : J ↦ ⟨x.val⟩) ≫ p)
  have hMidPair := descendsAt_of_isInitial hCoprod isInitialNerveDiscretePEmpty qMid
    ((isColimitDiagram_arrow_iff hColim qMid).1 hqMidColim).1
    ((isColimitDiagram_arrow_iff hColim qMid).1 hqMidColim).2
    (isCartesianTransformation_of_discreteNerve _) (fun z ↦ (z.obj 0).as.elim)
  have hLeftPair := descendsAt_stdSimplex hColim hPull 0 qLeft
    ((isColimitDiagram_arrow_iff hColim qLeft).1 hqLeftColim).1
    ((isColimitDiagram_arrow_iff hColim qLeft).1 hqLeftColim).2
    (hqLeftBase.symm ▸ (isCartesianTransformation_of_discreteNerve p).precomp _)
    (fun z ↦ by rw [hqLeftBase]; exact hMemBase _)
  have hRightApex : arrowVertexEquiv X (qRight.app (op ⦋0⦌) (simplicialRightConeVertex _)) ∈ S :=
    hCoprod J qRight
      ((isColimitDiagram_arrow_iff hColim qRight).1 hqRightColim).1
      ((isColimitDiagram_arrow_iff hColim qRight).1 hqRightColim).2
      (fun x ↦ by
        have hEq : (simplicialRightConeDiagram.app _ ≫ qRight).app (op ⦋0⦌) (nerveVertex ⟨x⟩) =
            p.app (op ⦋0⦌) (nerveVertex ⟨x.val⟩) := by
          rw [hqRightBase]; rfl
        rw [hEq]; exact hMemBase _)
  obtain ⟨⟨q, hqp, hqMidEq, hqLeftEq, hqRightEq⟩, htriv⟩ :=
    exists_spanDecomposition_extension_and_trivialKanFibrations hpo p
      qMid hqMidBase hqMidColim qLeft hqLeftBase hqLeftColim qRight hqRightBase hqRightColim
  obtain ⟨htrivP, htrivS⟩ := htriv q hqp hqMidEq hqLeftEq hqRightEq
  have hVerts := spanHornInclusion_vertex hpo
  have hMidInit (idx : Fin 2) : LeanFormalizations.Quasicategories.IsInitial X
      (SSet.yonedaEquiv (simplicialJoinInr L₀ Δ[0] ≫ qMid ≫ arrowEndpoint X idx)) := by
    have hCol : IsColimitDiagram (qMid ≫ arrowEndpoint X idx) := by
      fin_cases idx
      · exact ((isColimitDiagram_arrow_iff hColim qMid).1 hqMidColim).1
      · exact ((isColimitDiagram_arrow_iff hColim qMid).1 hqMidColim).2
    exact (isColimitDiagram_iff_isInitial_of_isInitial isInitialNerveDiscretePEmpty _).1 hCol
  have hSrcEdge (e : (Δ[1] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}))
      (h0 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩) :
      stdSimplex.δ (1 : Fin 2) ≫ e ≫ spanHornInclusion hpo ≫ q =
        simplicialJoinInr L₀ Δ[0] ≫ qMid := by
    rw [← hqMidEq]
    apply SSet.yonedaEquiv.injective
    have hδ1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective rfl
    have hLHS : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e ≫ spanHornInclusion hpo ≫ q) =
        q.app (op ⦋0⦌) ((spanHornInclusion hpo).app (op ⦋0⦌)
          (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, hδ1]
    rw [hLHS, h0, hVerts.1, SSet.yonedaEquiv_comp, yonedaEquiv_simplicialJoinInr]
    rfl
  have hSpanCart : IsCartesianTransformation (spanHornInclusion hpo ≫ q) := by
    rw [isCartesianTransformation_iff_cartesianEdges]
    intro e
    rcases horn20_edge_cases e with ⟨v, rfl⟩ | rfl | rfl
    · rw [SSet.const_comp, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      exact isLimitDiagram_arrowCoherentSquare_of_isIso _
        (ColimitTransformation.isIso_homMk_const _ _ rfl)
    · have hSrc := hSrcEdge horn₂₀.ι₀₁ (by apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl)
      refine isCartesianEdge_of_initial_source_target hPb hUniv _ ?_ ?_
      · rw [← Category.assoc, hSrc, Category.assoc]; exact hMidInit 0
      · rw [← Category.assoc, hSrc, Category.assoc]; exact hMidInit 1
    · have hSrc := hSrcEdge horn₂₀.ι₀₂ (by apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl)
      refine isCartesianEdge_of_initial_source_target hPb hUniv _ ?_ ?_
      · rw [← Category.assoc, hSrc, Category.assoc]; exact hMidInit 0
      · rw [← Category.assoc, hSrc, Category.assoc]; exact hMidInit 1
  have hSpanMem : ∀ v : (Λ[2, 0] : SSet.{u}) _⦋0⦌,
      arrowVertexEquiv X ((spanHornInclusion hpo ≫ q).app (op ⦋0⦌) v) ∈ S := fun v ↦ by
    obtain ⟨w, hw⟩ := v
    obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases m
    · have hvEq : (⟨stdSimplex.obj₀Equiv.symm _, hw⟩ : (Λ[2, 0] : SSet.{u}) _⦋0⦌) =
          ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext rfl
      change arrowVertexEquiv X (q.app (op ⦋0⦌) ((spanHornInclusion hpo).app (op ⦋0⦌) _)) ∈ S
      rw [hvEq, hVerts.1]
      change arrowVertexEquiv X ((DiagramDecomposition.coneMap (spanDiagram hpo) .mid ≫ q).app
        (op ⦋0⦌) _) ∈ S
      rw [hqMidEq]; exact hMidPair.2
    · have hvEq : (⟨stdSimplex.obj₀Equiv.symm _, hw⟩ : (Λ[2, 0] : SSet.{u}) _⦋0⦌) =
          ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext rfl
      change arrowVertexEquiv X (q.app (op ⦋0⦌) ((spanHornInclusion hpo).app (op ⦋0⦌) _)) ∈ S
      rw [hvEq, hVerts.2.1]
      change arrowVertexEquiv X ((DiagramDecomposition.coneMap (spanDiagram hpo) .left ≫ q).app
        (op ⦋0⦌) _) ∈ S
      rw [hqLeftEq]; exact hLeftPair.2
    · have hvEq : (⟨stdSimplex.obj₀Equiv.symm _, hw⟩ : (Λ[2, 0] : SSet.{u}) _⦋0⦌) =
          ⟨stdSimplex.obj₀Equiv.symm 2, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext rfl
      change arrowVertexEquiv X (q.app (op ⦋0⦌) ((spanHornInclusion hpo).app (op ⦋0⦌) _)) ∈ S
      rw [hvEq, hVerts.2.2]
      change arrowVertexEquiv X ((DiagramDecomposition.coneMap (spanDiagram hpo) .right ≫ q).app
        (op ⦋0⦌) _) ∈ S
      rw [hqRightEq]; exact hRightApex
  obtain ⟨sBar, hsBarBase, hsBarColim⟩ := exists_colimitDiagram_arrow hColim (spanHornInclusion hpo ≫ q)
  have hsPair := descendsAt_horn20 hColim hPush sBar
    ((isColimitDiagram_arrow_iff hColim sBar).1 hsBarColim).1
    ((isColimitDiagram_arrow_iff hColim sBar).1 hsBarColim).2
    (hsBarBase.symm ▸ hSpanCart) (fun v ↦ by rw [hsBarBase]; exact hSpanMem v)
  let cS : (simplicialUndercategory (spanHornInclusion hpo ≫ q)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv _).symm ⟨sBar, hsBarBase⟩
  have hcSInit : IsInfinityColimit _ cS := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hsBarColim
  obtain ⟨cQ, hcQ⟩ := trivialKanFibrations_surjective_zero htrivS cS
  have hcQInit : IsInfinityColimit q cQ :=
    (isInitial_iff_of_trivialKanFibrations htrivS cQ).2 (hcQ.symm ▸ hcSInit)
  let cP := (simplicialUndercategoryChange (r := p) q
    (DiagramDecomposition.prefixInclusion (spanDiagram hpo)) (𝟙 E)
    (by rw [Category.comp_id, hqp])).app (op ⦋0⦌) cQ
  let pBar := (simplicialUndercategoryVertexEquiv p cP).val
  let qBar := (simplicialUndercategoryVertexEquiv q cQ).val
  have hpBarColim : IsColimitDiagram pBar :=
    (isInfinityColimit_iff_isColimitDiagram p cP).1
      ((isInitial_iff_of_trivialKanFibrations htrivP cQ).1 hcQInit)
  have hpBarEq : pBar = simplicialJoinBifunctor.map
      (DiagramDecomposition.prefixInclusion (spanDiagram hpo) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar := by
    dsimp only [pBar, cP]
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id]
  have hsBarEq : sBar = simplicialJoinBifunctor.map
      (spanHornInclusion hpo ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar := by
    have h1 := congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv _ v).val) hcQ
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h1
    dsimp only [cS] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  -- Apply the triangle lemma to `eL := coneRadialEdge Δ[0] v0 ≫ coneMap _ .left`.
  let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let eL : (Δ[1] : SSet.{u}) ⟶ DiagramDecomposition.decompositionSSet (spanDiagram hpo) :=
    coneRadialEdge (Δ[0] : SSet.{u}) v0 ≫ DiagramDecomposition.coneMap (spanDiagram hpo) .left
  have heL_cart : IsCartesianEdge (arrowEndpoint X 1) (eL ≫ simplicialJoinInl _ Δ[0] ≫ qBar) := by
    rw [(simplicialUndercategoryVertexEquiv q cQ).property]
    dsimp only [eL]
    rw [Category.assoc, hqLeftEq]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hLeftPair.1 (coneRadialEdge _ v0)
  have heL_0 : eL.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (DiagramDecomposition.prefixInclusion (spanDiagram hpo)).app (op ⦋0⦌) (nerveVertex ⟨i₀⟩) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ eL =
        SSet.yonedaEquiv.symm (nerveVertex ⟨i₀⟩) ≫ DiagramDecomposition.prefixInclusion (spanDiagram hpo) := by
      dsimp only [eL]
      rw [← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
      have hInl := DiagramDecomposition.simplicialRightConeDiagram_coneMap (spanDiagram hpo) .left
      change SSet.yonedaEquiv.symm v0 ≫
        simplicialRightConeDiagram.app ((spanDiagram hpo).obj .left).left ≫
        DiagramDecomposition.coneMap (spanDiagram hpo) .left = _
      rw [hInl, ← Category.assoc]
      congr 1
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact (by simpa [show SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 by apply stdSimplex.obj₀Equiv.injective; rfl] using h2)
  let w1 : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩
  have heL_1 : eL.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (spanHornInclusion hpo).app (op ⦋0⦌) w1 := by
    rw [hVerts.2.1]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ eL =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          DiagramDecomposition.coneMap (spanDiagram hpo) .left := by
      dsimp only [eL]; rw [← Category.assoc, δ_zero_coneRadialEdge]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_simplicialJoinInr] at h2
    have hδ0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.obj₀Equiv.symm 1 := stdSimplex.obj₀Equiv.injective rfl
    rw [hδ0] at h2
    exact h2
  have ht_cart : IsCartesianEdge (arrowEndpoint X 1)
      (coneRadialEdge _ (eL.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ≫ qBar) := by
    rw [heL_1, ← coneRadialEdge_naturality (spanHornInclusion hpo) w1, Category.assoc, ← hsBarEq]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hsPair.1 (coneRadialEdge _ w1)
  have hpBar_rad : IsCartesianEdge (arrowEndpoint X 1)
      (coneRadialEdge (nerve (Discrete I)) (nerveVertex ⟨i₀⟩) ≫ pBar) := by
    rw [hpBarEq, ← Category.assoc, coneRadialEdge_naturality, ← heL_0]
    exact isCartesianEdge_radial_of_edge_and_target qBar eL heL_cart ht_cart
  have hαColim : IsColimitDiagram α := (isColimitDiagram_arrow_iff hColim α).2 ⟨h₀, h₁⟩
  have hHom : AreHomotopic pBar α :=
    areHomotopic_of_isColimitDiagram_same_base hpBarColim hαColim
      (simplicialUndercategoryVertexEquiv p cP).property
  exact (isCartesianTransformation_iff_cartesianEdges _).1
    (isCartesianTransformation_of_areHomotopic (hHom.comp_left (coneRadialEdge _ _))
      ((isCartesianTransformation_iff_cartesianEdges _).2 fun f ↦ by
        rcases interval_end_cases f with rfl | rfl | rfl
        · rw [SSet.const_comp, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
          exact isLimitDiagram_arrowCoherentSquare_of_isIso _
            (ColimitTransformation.isIso_homMk_const _ _ rfl)
        · rw [SSet.const_comp, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
          exact isLimitDiagram_arrowCoherentSquare_of_isIso _
            (ColimitTransformation.isIso_homMk_const _ _ rfl)
        · rw [Category.id_comp]; exact hpBar_rad))
    (𝟙 (Δ[1] : SSet.{u}))

/-! ### Step 5: Pushout decompositions of shapes (HTT Proposition 4.4.2.2) -/

/-- **Step 5:** If `K = K' ⨿_{L₀} L` with `[Mono u]` (all `w`-small) and `L₀`, `K'`, `L` satisfy
`DescendsAt`, then `K` satisfies `DescendsAt`. -/
private theorem descendsAt_of_isPushout {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hPull : IsPullbackStableArrowClass S)
    (hPush : IsStableUnderCartesianArrowPushouts S)
    {L₀ K' L K : SSet.{u}}
    [FunctorToTypes.Small.{w} L₀] [FunctorToTypes.Small.{w} K']
    [FunctorToTypes.Small.{w} L] [FunctorToTypes.Small.{w} K]
    {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (h : IsPushout u a b j) [Mono u]
    (hMid : DescendsAt S L₀) (hLeft : DescendsAt S K') (hRight : DescendsAt S L) :
    DescendsAt S K := by
  let E := (ihom (Δ[1] : SSet.{u})).obj X
  let : E.Quasicategory := functorSimplicialSet_quasicategory Δ[1] X
  apply descendsAt_of_exists hColim hPull
  intro p hpCart hpMem
  obtain ⟨qMid, hqMidBase, hqMidColim⟩ := exists_colimitDiagram_arrow hColim ((a ≫ j) ≫ p)
  obtain ⟨qLeft, hqLeftBase, hqLeftColim⟩ := exists_colimitDiagram_arrow hColim (j ≫ p)
  obtain ⟨qRight, hqRightBase, hqRightColim⟩ := exists_colimitDiagram_arrow hColim (b ≫ p)
  have hMidPair := hMid qMid ((isColimitDiagram_arrow_iff hColim qMid).1 hqMidColim).1
    ((isColimitDiagram_arrow_iff hColim qMid).1 hqMidColim).2
    (hqMidBase.symm ▸ hpCart.precomp (a ≫ j)) (fun k ↦ by rw [hqMidBase]; exact hpMem _)
  have hLeftPair := hLeft qLeft ((isColimitDiagram_arrow_iff hColim qLeft).1 hqLeftColim).1
    ((isColimitDiagram_arrow_iff hColim qLeft).1 hqLeftColim).2
    (hqLeftBase.symm ▸ hpCart.precomp j) (fun k ↦ by rw [hqLeftBase]; exact hpMem _)
  have hRightPair := hRight qRight ((isColimitDiagram_arrow_iff hColim qRight).1 hqRightColim).1
    ((isColimitDiagram_arrow_iff hColim qRight).1 hqRightColim).2
    (hqRightBase.symm ▸ hpCart.precomp b) (fun k ↦ by rw [hqRightBase]; exact hpMem _)
  obtain ⟨⟨q, hqp, hqMidEq, hqLeftEq, hqRightEq⟩, htriv⟩ :=
    exists_spanDecomposition_extension_and_trivialKanFibrations h p
      qMid hqMidBase hqMidColim qLeft hqLeftBase hqLeftColim qRight hqRightBase hqRightColim
  obtain ⟨htrivP, htrivS⟩ := htriv q hqp hqMidEq hqLeftEq hqRightEq
  let F := spanDiagram h
  have hVerts := spanHornInclusion_vertex h
  let fLeft : (SpanIdx.mid : SpanIdx.{u}) ⟶ .left := homOfLE (Or.inr rfl)
  let fRight : (SpanIdx.mid : SpanIdx.{u}) ⟶ .right := homOfLE (Or.inr rfl)
  have hSpanCart : IsCartesianTransformation (spanHornInclusion h ≫ q) := by
    rw [isCartesianTransformation_iff_cartesianEdges]
    intro e
    rcases horn20_edge_cases e with ⟨v, rfl⟩ | rfl | rfl
    · rw [SSet.const_comp, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      exact isLimitDiagram_arrowCoherentSquare_of_isIso _
        (ColimitTransformation.isIso_homMk_const _ _ rfl)
    · have h1 : horn₂₀.ι₀₁ ≫ spanHornInclusion h =
          SSet.yonedaEquiv.symm (ComposableArrows.mk₁ fLeft : (nerve SpanIdx.{u}) _⦋1⦌) ≫
            DiagramDecomposition.nerveInclusion F := by
        rw [spanHornInclusion, ← Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
          (fun _ _ ↦ Subsingleton.elim _ _)
      rw [← Category.assoc, h1, Category.assoc]
      let : FunctorToTypes.Small.{w} (F.obj SpanIdx.mid).left :=
        inferInstanceAs (FunctorToTypes.Small.{w} L₀)
      exact isCartesianEdge_nerveInclusion_of_coneMap hPb hColim hUniv F q
        fLeft (hqMidEq.symm ▸ hqMidColim) (hqLeftEq.symm ▸ hLeftPair.1)
    · have h2 : horn₂₀.ι₀₂ ≫ spanHornInclusion h =
          SSet.yonedaEquiv.symm (ComposableArrows.mk₁ fRight : (nerve SpanIdx.{u}) _⦋1⦌) ≫
            DiagramDecomposition.nerveInclusion F := by
        rw [spanHornInclusion, ← Category.assoc]
        congr 1
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl)
          (fun _ _ ↦ Subsingleton.elim _ _)
      rw [← Category.assoc, h2, Category.assoc]
      let : FunctorToTypes.Small.{w} (F.obj SpanIdx.mid).left :=
        inferInstanceAs (FunctorToTypes.Small.{w} L₀)
      exact isCartesianEdge_nerveInclusion_of_coneMap hPb hColim hUniv F q
        fRight (hqMidEq.symm ▸ hqMidColim) (hqRightEq.symm ▸ hRightPair.1)
  have hSpanMem : ∀ v : (Λ[2, 0] : SSet.{u}) _⦋0⦌,
      arrowVertexEquiv X ((spanHornInclusion h ≫ q).app (op ⦋0⦌) v) ∈ S := fun v ↦ by
    obtain ⟨w, hw⟩ := v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    fin_cases i
    · have hvEq : (⟨stdSimplex.obj₀Equiv.symm _, hw⟩ : (Λ[2, 0] : SSet.{u}) _⦋0⦌) =
          ⟨stdSimplex.obj₀Equiv.symm 0, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext rfl
      change arrowVertexEquiv X (q.app (op ⦋0⦌) ((spanHornInclusion h).app (op ⦋0⦌) _)) ∈ S
      rw [hvEq, hVerts.1]
      change arrowVertexEquiv X ((DiagramDecomposition.coneMap (spanDiagram h) .mid ≫ q).app
        (op ⦋0⦌) _) ∈ S
      rw [hqMidEq]; exact hMidPair.2
    · have hvEq : (⟨stdSimplex.obj₀Equiv.symm _, hw⟩ : (Λ[2, 0] : SSet.{u}) _⦋0⦌) =
          ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext rfl
      change arrowVertexEquiv X (q.app (op ⦋0⦌) ((spanHornInclusion h).app (op ⦋0⦌) _)) ∈ S
      rw [hvEq, hVerts.2.1]
      change arrowVertexEquiv X ((DiagramDecomposition.coneMap (spanDiagram h) .left ≫ q).app
        (op ⦋0⦌) _) ∈ S
      rw [hqLeftEq]; exact hLeftPair.2
    · have hvEq : (⟨stdSimplex.obj₀Equiv.symm _, hw⟩ : (Λ[2, 0] : SSet.{u}) _⦋0⦌) =
          ⟨stdSimplex.obj₀Equiv.symm 2, by rw [horn_obj_zero]; trivial⟩ := Subtype.ext rfl
      change arrowVertexEquiv X (q.app (op ⦋0⦌) ((spanHornInclusion h).app (op ⦋0⦌) _)) ∈ S
      rw [hvEq, hVerts.2.2]
      change arrowVertexEquiv X ((DiagramDecomposition.coneMap (spanDiagram h) .right ≫ q).app
        (op ⦋0⦌) _) ∈ S
      rw [hqRightEq]; exact hRightPair.2
  obtain ⟨sBar, hsBarBase, hsBarColim⟩ := exists_colimitDiagram_arrow hColim (spanHornInclusion h ≫ q)
  have hsPair := descendsAt_horn20 hColim hPush sBar
    ((isColimitDiagram_arrow_iff hColim sBar).1 hsBarColim).1
    ((isColimitDiagram_arrow_iff hColim sBar).1 hsBarColim).2
    (hsBarBase.symm ▸ hSpanCart) (fun v ↦ by rw [hsBarBase]; exact hSpanMem v)
  let cS : (simplicialUndercategory (spanHornInclusion h ≫ q)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv _).symm ⟨sBar, hsBarBase⟩
  have hcSInit : IsInfinityColimit _ cS := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hsBarColim
  obtain ⟨cQ, hcQ⟩ := trivialKanFibrations_surjective_zero htrivS cS
  have hcQInit : IsInfinityColimit q cQ :=
    (isInitial_iff_of_trivialKanFibrations htrivS cQ).2 (hcQ.symm ▸ hcSInit)
  let cP := (simplicialUndercategoryChange (r := p) q
    (DiagramDecomposition.prefixInclusion F) (𝟙 E)
    (by rw [Category.comp_id, hqp])).app (op ⦋0⦌) cQ
  have hcPInit : IsInfinityColimit p cP :=
    (isInitial_iff_of_trivialKanFibrations htrivP cQ).1 hcQInit
  let pBar := (simplicialUndercategoryVertexEquiv p cP).val
  let qBar := (simplicialUndercategoryVertexEquiv q cQ).val
  have hpBarEq : pBar = simplicialJoinBifunctor.map
      (DiagramDecomposition.prefixInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar := by
    dsimp only [pBar, cP]
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id]
  have hsBarEq : sBar = simplicialJoinBifunctor.map
      (spanHornInclusion h ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar := by
    have h1 := congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv _ v).val) hcQ
    rw [simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h1
    dsimp only [cS] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hApexEq : pBar.app (op ⦋0⦌) (simplicialRightConeVertex K) =
      sBar.app (op ⦋0⦌) (simplicialRightConeVertex (Λ[2, 0] : SSet.{u})) := by
    rw [hpBarEq, hsBarEq]
    change qBar.app (op ⦋0⦌)
        ((simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F)).app (op ⦋0⦌)
          (simplicialRightConeVertex K)) =
      qBar.app (op ⦋0⦌)
        ((simplicialRightConeFunctor.map (spanHornInclusion h)).app (op ⦋0⦌)
          (simplicialRightConeVertex (Λ[2, 0] : SSet.{u})))
    rw [simplicialRightConeVertex_map, simplicialRightConeVertex_map]
  refine ⟨pBar, (simplicialUndercategoryVertexEquiv p cP).property,
    (isInfinityColimit_iff_isColimitDiagram p cP).1 hcPInit, ?_, hApexEq.symm ▸ hsPair.2⟩
  apply isCartesianTransformation_rightCone_of_radial
    ((simplicialUndercategoryVertexEquiv p cP).property.symm ▸ hpCart)
  intro k
  have hPush0 : IsPushout (u.app (op ⦋0⦌)) (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌)) (j.app (op ⦋0⦌)) :=
    h.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
  have hRadialVia (idx : SpanIdx) (x : (F.obj idx).left _⦋0⦌)
      (hx : (F.obj idx).hom.app (op ⦋0⦌) x = k)
      (hIdxCart : IsCartesianTransformation (DiagramDecomposition.coneMap F idx ≫ q))
      (v : (Λ[2, 0] : SSet.{u}) _⦋0⦌)
      (hv : (spanHornInclusion h).app (op ⦋0⦌) v =
        (DiagramDecomposition.coneMap F idx).app (op ⦋0⦌) (simplicialRightConeVertex _)) :
      IsCartesianEdge (arrowEndpoint X 1) (coneRadialEdge K k ≫ pBar) := by
    let eI : (Δ[1] : SSet.{u}) ⟶ DiagramDecomposition.decompositionSSet F :=
      coneRadialEdge _ x ≫ DiagramDecomposition.coneMap F idx
    have heI_cart : IsCartesianEdge (arrowEndpoint X 1) (eI ≫ simplicialJoinInl _ Δ[0] ≫ qBar) := by
      rw [(simplicialUndercategoryVertexEquiv q cQ).property]
      dsimp only [eI]; rw [Category.assoc]
      exact (isCartesianTransformation_iff_cartesianEdges _).1 hIdxCart (coneRadialEdge _ x)
    have heI_0 : eI.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (DiagramDecomposition.prefixInclusion F).app (op ⦋0⦌) k := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ eI =
          SSet.yonedaEquiv.symm k ≫ DiagramDecomposition.prefixInclusion F := by
        dsimp only [eI]
        rw [← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
        change SSet.yonedaEquiv.symm x ≫ simplicialRightConeDiagram.app _ ≫
          DiagramDecomposition.coneMap F idx = _
        rw [DiagramDecomposition.simplicialRightConeDiagram_coneMap, ← Category.assoc]
        congr 1; apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx]
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
      exact (by simpa [show SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.obj₀Equiv.symm 0 by apply stdSimplex.obj₀Equiv.injective; rfl] using h2)
    have heI_1 : eI.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (spanHornInclusion h).app (op ⦋0⦌) v := by
      rw [hv]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ eI =
          simplicialJoinInr (F.obj idx).left Δ[0] ≫ DiagramDecomposition.coneMap F idx := by
        dsimp only [eI]; rw [← Category.assoc, δ_zero_coneRadialEdge]
      have h2 := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_simplicialJoinInr] at h2
      have hδ0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          stdSimplex.obj₀Equiv.symm 1 := stdSimplex.obj₀Equiv.injective rfl
      rw [hδ0] at h2
      exact h2
    have ht_cart : IsCartesianEdge (arrowEndpoint X 1)
        (coneRadialEdge _ (eI.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ≫ qBar) := by
      rw [heI_1, ← coneRadialEdge_naturality (spanHornInclusion h) v, Category.assoc, ← hsBarEq]
      exact (isCartesianTransformation_iff_cartesianEdges _).1 hsPair.1 (coneRadialEdge _ v)
    rw [hpBarEq, ← Category.assoc, coneRadialEdge_naturality, ← heI_0]
    exact isCartesianEdge_radial_of_edge_and_target qBar eI heI_cart ht_cart
  rcases Types.eq_or_eq_of_isPushout hPush0 k with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · exact hRadialVia .right y rfl (hqRightEq.symm ▸ hRightPair.1)
      ⟨stdSimplex.obj₀Equiv.symm 2, by rw [horn_obj_zero]; trivial⟩ hVerts.2.2
  · exact hRadialVia .left z rfl (hqLeftEq.symm ▸ hLeftPair.1)
      ⟨stdSimplex.obj₀Equiv.symm 1, by rw [horn_obj_zero]; trivial⟩ hVerts.2.1

/-! ### Step 6: Disjoint unions of shapes (HTT Proposition 4.4.1.1) -/

/-- **Step 6:** A `w`-small disjoint union of shapes satisfying `DescendsAt` satisfies
`DescendsAt`. -/
private theorem descendsAt_sigma {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hPull : IsPullbackStableArrowClass S)
    (hCoprod : IsStableUnderSmallCoproducts.{u, w} S)
    (hPush : IsStableUnderCartesianArrowPushouts S)
    {A : Type u} [Small.{w} A] {K : A → SSet.{u}}
    (hKSmall : ∀ a, FunctorToTypes.Small.{w} (K a))
    (hK : ∀ a, DescendsAt S (K a)) : DescendsAt S (∐ K) := by
  let : FunctorToTypes.Small.{w} (∐ K) := small_sigma hKSmall
  let E := (ihom (Δ[1] : SSet.{u})).obj X
  let : E.Quasicategory := functorSimplicialSet_quasicategory Δ[1] X
  apply descendsAt_of_exists hColim hPull
  intro p hpCart hpMem
  let P : ∀ a, K a ⟶ E := fun a ↦ Sigma.ι K a ≫ p
  have hExA (a : A) : ∃ qBar : simplicialJoin (K a) (Δ[0] : SSet.{u}) ⟶ E,
      simplicialJoinInl (K a) Δ[0] ≫ qBar = P a ∧ IsColimitDiagram qBar :=
    @exists_colimitDiagram_arrow X _ hColim (K a) (hKSmall a) (P a)
  choose qBar hq hc using hExA
  have hqPair (a : A) := hK a (qBar a)
    ((isColimitDiagram_arrow_iff hColim (qBar a)).1 (hc a)).1
    ((isColimitDiagram_arrow_iff hColim (qBar a)).1 (hc a)).2
    (hq a |>.symm ▸ hpCart.precomp (Sigma.ι K a))
    (fun x ↦ by
      change arrowVertexEquiv X ((simplicialJoinInl (K a) Δ[0] ≫ qBar a).app (op ⦋0⦌) x) ∈ S
      rw [hq a]; exact hpMem _)
  have hpDesc : Sigma.desc P = p := Sigma.hom_ext _ _ fun a ↦ by simp [P]
  let inl : (∐ K) ⟶ (∐ fun a ↦ simplicialJoin (K a) (Δ[0] : SSet.{u})) :=
    Limits.Sigma.map fun a ↦ simplicialJoinInl (K a) (Δ[0] : SSet.{u})
  let pts : nerve (Discrete A) ⟶ (∐ fun a ↦ simplicialJoin (K a) (Δ[0] : SSet.{u})) :=
    (discreteNerveIsoCoproduct A).hom ≫
      Limits.Sigma.map fun a ↦ simplicialJoinInr (K a) (Δ[0] : SSet.{u})
  obtain ⟨pBar, hpBarBase, hpBarColim⟩ := exists_colimitDiagram_arrow hColim p
  have hpBarBase' : simplicialJoinInl (∐ K) Δ[0] ≫ pBar = Sigma.desc P := hpBarBase.trans hpDesc.symm
  let cP := (simplicialUndercategoryVertexEquiv (Sigma.desc P)).symm ⟨pBar, hpBarBase'⟩
  have hcP : IsInfinityColimit (Sigma.desc P) cP := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hpBarColim
  obtain ⟨cBar, hcBar⟩ := trivialKanFibrations_surjective_zero
    (trivialKanFibrations_coproductColimitLeftMap P qBar hq hc) cP
  let v := (simplicialUndercategoryVertexEquiv _ cBar).val
  have hv : simplicialJoinInl _ Δ[0] ≫ v = Sigma.desc qBar :=
    (simplicialUndercategoryVertexEquiv _ cBar).property
  have hφ : simplicialJoinBifunctor.map (inl ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ v = pBar := by
    have h1 : (simplicialUndercategoryVertexEquiv _
        ((coproductColimitLeftMap P qBar hq).app (op ⦋0⦌) cBar)).val =
        simplicialJoinBifunctor.map (inl ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ v := by
      rw [coproductColimitLeftMap, simplicialUndercategoryVertexEquiv_change, Category.comp_id]
    rw [hcBar, Equiv.apply_symm_apply] at h1
    exact h1.symm
  let ψ : simplicialRightCone (nerve (Discrete A)) ⟶ E :=
    simplicialJoinBifunctor.map (pts ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ v
  have hψColim : IsColimitDiagram ψ := by
    have h1 := (isInfinityColimit_coproductColimitSpan_iff P qBar hq hc cBar).1 (hcBar ▸ hcP)
    rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, coproductColimitRightMap,
      simplicialUndercategoryVertexEquiv_change, Category.comp_id] at h1
    exact h1
  have hψPair := descendsAt_discreteNerve hPb hColim hUniv hPull hCoprod hPush A ψ
    ((isColimitDiagram_arrow_iff hColim ψ).1 hψColim).1
    ((isColimitDiagram_arrow_iff hColim ψ).1 hψColim).2
    (isCartesianTransformation_of_discreteNerve _) (fun z ↦ by
      obtain ⟨⟨a⟩, rfl⟩ := nerveVertex_surjective z
      have hV : (simplicialRightConeDiagram.app _ ≫ ψ).app (op ⦋0⦌) (nerveVertex ⟨a⟩) =
          (qBar a).app (op ⦋0⦌) (simplicialRightConeVertex (K a)) := by
        have h1 : discreteNerveVertex A a ≫ simplicialJoinInl _ Δ[0] ≫ ψ =
            simplicialJoinInr (K a) Δ[0] ≫ qBar a := by
          dsimp only [ψ, pts]
          rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
            Category.assoc, hv, ← discreteNerveIsoCoproduct_inv_comp_ι, Category.assoc,
            Category.assoc (discreteNerveIsoCoproduct A).hom, Iso.inv_hom_id_assoc,
            Limits.Sigma.ι_map_assoc, Sigma.ι_comp_desc]
        have h2 := congrArg SSet.yonedaEquiv h1
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_simplicialJoinInr] at h2
        have hNV : SSet.yonedaEquiv (discreteNerveVertex A a) = nerveVertex ⟨a⟩ :=
          ComposableArrows.ext₀ rfl
        rw [hNV] at h2
        exact h2
      rw [hV]; exact (hqPair a).2)
  have hApexEq : pBar.app (op ⦋0⦌) (simplicialRightConeVertex (∐ K)) =
      ψ.app (op ⦋0⦌) (simplicialRightConeVertex (nerve (Discrete A))) := by
    rw [← hφ]
    change v.app (op ⦋0⦌)
        ((simplicialRightConeFunctor.map inl).app (op ⦋0⦌) (simplicialRightConeVertex (∐ K))) =
      v.app (op ⦋0⦌)
        ((simplicialRightConeFunctor.map pts).app (op ⦋0⦌)
          (simplicialRightConeVertex (nerve (Discrete A))))
    rw [simplicialRightConeVertex_map, simplicialRightConeVertex_map]
  refine ⟨pBar, hpBarBase, hpBarColim, ?_, hApexEq.symm ▸ hψPair.2⟩
  apply isCartesianTransformation_rightCone_of_radial (hpBarBase.symm ▸ hpCart)
  intro k
  let e0 : (∐ K).obj (op ⦋0⦌) ≅ (Σ a : A, (K a).obj (op ⦋0⦌)) :=
    PreservesCoproduct.iso ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) K ≪≫
      Types.coproductIso (fun a ↦ (K a).obj (op ⦋0⦌))
  obtain ⟨⟨a, x⟩, hax⟩ : ∃ p : Σ a : A, (K a).obj (op ⦋0⦌), e0.hom k = p := ⟨e0.hom k, rfl⟩
  have hk : (Sigma.ι K a).app (op ⦋0⦌) x = k := by
    have h1 := congrArg e0.inv hax
    have h2 : e0.inv ⟨a, x⟩ = (Sigma.ι K a).app (op ⦋0⦌) x := by
      have hmk := ConcreteCategory.congr_hom
        (Types.coproductIso_mk_comp_inv (fun b ↦ (K b).obj (op ⦋0⦌)) a) x
      have hsc := ConcreteCategory.congr_hom
        (ι_comp_sigmaComparison ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) K a) x
      change (sigmaComparison ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)) K)
        ((Types.coproductIso (fun b ↦ (K b).obj (op ⦋0⦌))).inv ⟨a, x⟩) = _
      rw [show (Types.coproductIso (fun b ↦ (K b).obj (op ⦋0⦌))).inv ⟨a, x⟩ =
        (Sigma.ι (fun b ↦ (K b).obj (op ⦋0⦌)) a) x from hmk]
      exact hsc
    rw [← h2, ← h1]; exact ConcreteCategory.congr_hom e0.hom_inv_id k
  let eA : (Δ[1] : SSet.{u}) ⟶ (∐ fun b ↦ simplicialJoin (K b) (Δ[0] : SSet.{u})) :=
    coneRadialEdge (K a) x ≫ Sigma.ι (fun b ↦ simplicialJoin (K b) (Δ[0] : SSet.{u})) a
  have heA_cart : IsCartesianEdge (arrowEndpoint X 1) (eA ≫ simplicialJoinInl _ Δ[0] ≫ v) := by
    rw [hv]; dsimp only [eA]; rw [Category.assoc, Sigma.ι_comp_desc]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 (hqPair a).1 (coneRadialEdge (K a) x)
  have heA_0 : eA.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = inl.app (op ⦋0⦌) k := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ eA = SSet.yonedaEquiv.symm k ≫ inl := by
      dsimp only [eA, inl]
      rw [← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
      change SSet.yonedaEquiv.symm x ≫ (simplicialJoinInl (K a) Δ[0] ≫
        Sigma.ι (fun b ↦ simplicialJoin (K b) (Δ[0] : SSet.{u})) a) = _
      have hι := Limits.Sigma.ι_map (fun b ↦ simplicialJoinInl (K b) (Δ[0] : SSet.{u})) a
      rw [← hι, ← Category.assoc]
      congr 1; apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hk]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact (by simpa [show SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 by apply stdSimplex.obj₀Equiv.injective; rfl] using h2)
  have heA_1 : eA.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = pts.app (op ⦋0⦌) (nerveVertex ⟨a⟩) := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ eA = discreteNerveVertex A a ≫ pts := by
      dsimp only [eA, pts]
      rw [← Category.assoc, δ_zero_coneRadialEdge, ← discreteNerveIsoCoproduct_inv_comp_ι,
        Category.assoc, Iso.inv_hom_id_assoc, Limits.Sigma.ι_map]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h2
    have hNV : SSet.yonedaEquiv (discreteNerveVertex A a) = nerveVertex ⟨a⟩ :=
      ComposableArrows.ext₀ rfl
    rw [hNV] at h2
    exact (by simpa [show SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 1 by apply stdSimplex.obj₀Equiv.injective; rfl] using h2)
  have ht_cart : IsCartesianEdge (arrowEndpoint X 1)
      (coneRadialEdge _ (eA.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ≫ v) := by
    rw [heA_1, ← coneRadialEdge_naturality pts (nerveVertex ⟨a⟩), Category.assoc]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hψPair.1 (coneRadialEdge _ (nerveVertex ⟨a⟩))
  rw [← hφ, ← Category.assoc, coneRadialEdge_naturality, ← heA_0]
  exact isCartesianEdge_radial_of_edge_and_target v eA heA_cart ht_cart

/-! ### Step 7: Finite-dimensional `w`-small shapes (induction on dimension) -/

/-- **Step 7:** Every `w`-small simplicial set of finite dimension satisfies `DescendsAt`. -/
private theorem descendsAt_of_hasDimensionLT {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hPull : IsPullbackStableArrowClass S)
    (hCoprod : IsStableUnderSmallCoproducts.{u, w} S)
    (hPush : IsStableUnderCartesianArrowPushouts S)
    (d : ℕ) :
    ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K],
      DescendsAt S ((SSet.skeletonOfMono (⊥ : K.Subcomplex).ι d : K.Subcomplex) : SSet.{u}) := by
  induction d with
  | zero =>
    intro K _
    exact descendsAt_of_isInitial hCoprod
      (Subcomplex.isInitialBot.ofIso (Subcomplex.eqToIso (by simp)))
  | succ d ih =>
    intro K _
    let Cell := relativeCellComplexOfMono.Cell (⊥ : K.Subcomplex).ι d
    have hCellSmall : Small.{w} Cell :=
      small_of_injective (f := fun c : Cell ↦ c.simplex) fun c₁ c₂ h ↦ by
        ext; exact h
    have : FunctorToTypes.Small.{w} (∂Δ[d] : SSet.{u}) := small_of_finite _
    have : FunctorToTypes.Small.{w} (Δ[d] : SSet.{u}) := small_of_finite _
    have hSkelSmall (m : ℕ) : FunctorToTypes.Small.{w}
        ((SSet.skeletonOfMono (⊥ : K.Subcomplex).ι m : K.Subcomplex) : SSet.{u}) :=
      small_subcomplex _
    have : FunctorToTypes.Small.{w} (∐ fun _ : Cell ↦ (∂Δ[d] : SSet.{u})) :=
      small_sigma fun _ ↦ inferInstance
    have : FunctorToTypes.Small.{w} (∐ fun _ : Cell ↦ (Δ[d] : SSet.{u})) :=
      small_sigma fun _ ↦ inferInstance
    have hBd : DescendsAt S (∂Δ[d] : SSet.{u}) := by
      have hTop : SSet.skeletonOfMono (⊥ : (∂Δ[d] : SSet.{u}).Subcomplex).ι d = ⊤ :=
        top_le_iff.1 ((skeleton_eq_top_of_hasDimensionLT (∂Δ[d] : SSet.{u}) d).symm.le.trans
          (SSet.skeleton_le_skeletonOfMono _ d))
      let e : ((SSet.skeletonOfMono (⊥ : (∂Δ[d] : SSet.{u}).Subcomplex).ι d :
          (∂Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ≅ (∂Δ[d] : SSet.{u}) :=
        Subcomplex.eqToIso hTop ≪≫ Subcomplex.topIso _
      exact descendsAt_of_iso e (ih (∂Δ[d] : SSet.{u}))
    have hSigmaBd : DescendsAt S (∐ fun _ : Cell ↦ (∂Δ[d] : SSet.{u})) :=
      descendsAt_sigma hPb hColim hUniv hPull hCoprod hPush (fun _ ↦ inferInstance) (fun _ ↦ hBd)
    have hSigmaStd : DescendsAt S (∐ fun _ : Cell ↦ (Δ[d] : SSet.{u})) :=
      descendsAt_sigma hPb hColim hUniv hPull hCoprod hPush (fun _ ↦ inferInstance)
        (fun _ ↦ descendsAt_stdSimplex hColim hPull d)
    have : Mono (relativeCellComplexOfMono.l (⊥ : K.Subcomplex).ι d) :=
      (relativeCellComplexOfMono.isPullback _ d).mono_snd_of_mono
    exact @descendsAt_of_isPushout X _ hPb hColim hUniv S hPull hPush
      _ _ _ _ inferInstance (hSkelSmall d) inferInstance (hSkelSmall (d + 1))
      _ _ _ _ (relativeCellComplexOfMono.isPushout (⊥ : K.Subcomplex).ι d).flip inferInstance
      hSigmaBd (ih K) hSigmaStd

private theorem descendsAt_of_hasDimensionLT' {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hPull : IsPullbackStableArrowClass S)
    (hCoprod : IsStableUnderSmallCoproducts.{u, w} S)
    (hPush : IsStableUnderCartesianArrowPushouts S)
    (K : SSet.{u}) [FunctorToTypes.Small.{w} K] (d : ℕ) [K.HasDimensionLT d] :
    DescendsAt S K := by
  have hTop : SSet.skeletonOfMono (⊥ : K.Subcomplex).ι d = ⊤ :=
    top_le_iff.1 ((skeleton_eq_top_of_hasDimensionLT K d).symm.le.trans
      (SSet.skeleton_le_skeletonOfMono _ d))
  let e : ((SSet.skeletonOfMono (⊥ : K.Subcomplex).ι d : K.Subcomplex) : SSet.{u}) ≅ K :=
    Subcomplex.eqToIso hTop ≪≫ Subcomplex.topIso K
  exact descendsAt_of_iso e (descendsAt_of_hasDimensionLT hPb hColim hUniv hPull hCoprod hPush d K)

/-! ### Step 8: Arbitrary `w`-small shapes (skeletal decomposition + `natSpine`) -/

/-- Every edge of `natSpine` is either constant or `natSuccEdge n`. -/
private theorem natSpine_edge_cases (e : (Δ[1] : SSet.{u}) ⟶ (natSpine.{u} : SSet.{u})) :
    (∃ v, e = SSet.const v) ∨
    ∃ n : ℕ, e ≫ natSpine.ι = SSet.yonedaEquiv.symm (natSuccEdge n) := by
  let σ : ComposableArrows (ULift.{u} ℕ) 1 := SSet.yonedaEquiv (e ≫ natSpine.ι)
  have hmem : (σ.obj 1).down ≤ (σ.obj 0).down + 1 := by
    have h := (SSet.yonedaEquiv e).property
    rw [mem_natSpine_iff] at h
    exact h
  have hle : (σ.obj 0).down ≤ (σ.obj 1).down := ULift.down_le.2 (σ.monotone (by decide : (0 : Fin 2) ≤ 1))
  by_cases heq : (σ.obj 1).down = (σ.obj 0).down
  · refine Or.inl ⟨e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), ?_⟩
    apply (cancel_mono natSpine.ι).1
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    have h0 : (SSet.yonedaEquiv (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≫
        natSpine.ι)).obj i = σ.obj 0 := by
      rw [SSet.const_comp]
      change (natSpine.ι.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).obj 0 = σ.obj 0
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ e ≫ natSpine.ι =
          SSet.yonedaEquiv.symm (natSpine.ι.app (op ⦋0⦌) (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
          show SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
            stdSimplex.obj₀Equiv.symm 0 by apply stdSimplex.obj₀Equiv.injective; rfl]
        rfl
      have h2 := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ nerve (ULift.{u} ℕ) ↦
          (SSet.yonedaEquiv g).obj 0) h1
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp] at h2
      exact h2.symm
    fin_cases i
    · exact h0.symm
    · exact (ULift.ext heq).trans h0.symm
  · refine Or.inr ⟨(σ.obj 0).down, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    · rfl
    · exact ULift.ext (by change (σ.obj 1).down = (σ.obj 0).down + 1; omega)

/-- **Step 8:** Every degreewise `w`-small simplicial set satisfies `DescendsAt`. -/
private theorem descendsAt_of_small {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hPull : IsPullbackStableArrowClass S)
    (hCoprod : IsStableUnderSmallCoproducts.{u, w} S)
    (hPush : IsStableUnderCartesianArrowPushouts S)
    (K : SSet.{u}) [FunctorToTypes.Small.{w} K] : DescendsAt S K := by
  let E := (ihom (Δ[1] : SSet.{u})).obj X
  let : E.Quasicategory := functorSimplicialSet_quasicategory Δ[1] X
  apply descendsAt_of_exists hColim hPull
  intro p hpCart hpMem
  let F := natSkeletalDiagram K
  have hStageSmall (i : ULift.{u} ℕ) : FunctorToTypes.Small.{w} (F.obj i).left :=
    small_subcomplex (natSkeleta K i)
  have hStageEx (i : ULift.{u} ℕ) : ∃ c : simplicialRightCone (F.obj i).left ⟶ E,
      simplicialRightConeDiagram.app (F.obj i).left ≫ c = (F.obj i).hom ≫ p ∧
        IsColimitDiagram c :=
    @exists_colimitDiagram_arrow X _ hColim (F.obj i).left (hStageSmall i) ((F.obj i).hom ≫ p)
  choose stage hstageBase hstageColim using hStageEx
  have hStagePair (i : ULift.{u} ℕ) :
      IsCartesianTransformation (stage i) ∧
        arrowVertexEquiv X ((stage i).app (op ⦋0⦌) (simplicialRightConeVertex _)) ∈ S := by
    let : FunctorToTypes.Small.{w} (F.obj i).left := hStageSmall i
    let : (F.obj i).left.HasDimensionLT (i.down + 1) := hasDimensionLT_skeleton K (i.down + 1)
    exact descendsAt_of_hasDimensionLT' hPb hColim hUniv hPull hCoprod hPush
      (F.obj i).left (i.down + 1) (stage i)
      ((isColimitDiagram_arrow_iff hColim (stage i)).1 (hstageColim i)).1
      ((isColimitDiagram_arrow_iff hColim (stage i)).1 (hstageColim i)).2
      (hstageBase i |>.symm ▸ hpCart.precomp (F.obj i).hom)
      (fun x ↦ by rw [hstageBase i]; exact hpMem _)
  obtain ⟨q, hqp, hqCones⟩ := DiagramDecomposition.exists_decomposition_extension F p stage
    hstageBase hstageColim
  have hcCones (i : ULift.{u} ℕ) : IsColimitDiagram (DiagramDecomposition.coneMap F i ≫ q) :=
    hqCones i ▸ hstageColim i
  let s := DiagramDecomposition.nerveInclusion F ≫ q
  have hSpineCart : IsCartesianTransformation (natSpine.ι ≫ s) := by
    rw [isCartesianTransformation_iff_cartesianEdges]
    intro e
    rcases natSpine_edge_cases e with ⟨v, rfl⟩ | ⟨n, hn⟩
    · rw [SSet.const_comp, isCartesianEdge_arrowTarget_iff_isLimitDiagram]
      exact isLimitDiagram_arrowCoherentSquare_of_isIso _
        (ColimitTransformation.isIso_homMk_const _ _ rfl)
    · rw [← Category.assoc, hn]
      let : FunctorToTypes.Small.{w} (F.obj (ULift.up n)).left := hStageSmall (ULift.up n)
      exact isCartesianEdge_nerveInclusion_of_coneMap hPb hColim hUniv F q
        (homOfLE (ULift.up_le.2 (Nat.le_succ n)))
        (hcCones (ULift.up n)) (hqCones (ULift.up (n + 1)) ▸ (hStagePair (ULift.up (n + 1))).1)
  have hSpineMem : ∀ v : (natSpine.{u} : SSet.{u}) _⦋0⦌,
      arrowVertexEquiv X ((natSpine.ι ≫ s).app (op ⦋0⦌) v) ∈ S := fun v ↦ by
    let i : ULift.{u} ℕ := v.val.obj 0
    have hV : (natSpine.ι ≫ s).app (op ⦋0⦌) v =
        (stage i).app (op ⦋0⦌) (simplicialRightConeVertex _) := by
      rw [← hqCones i]
      have hV0 : (natSpine.ι ≫ DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) v =
          (DiagramDecomposition.coneMap F i).app (op ⦋0⦌) (simplicialRightConeVertex _) := by
        rw [DiagramDecomposition.coneMap_vertex F i]
        change (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) v.val =
          (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) (ComposableArrows.mk₀ i)
        exact congrArg ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl)
      change q.app (op ⦋0⦌) ((natSpine.ι ≫ DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) v) =
        q.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F i).app (op ⦋0⦌) (simplicialRightConeVertex _))
      rw [hV0]
    rw [hV]; exact (hStagePair i).2
  obtain ⟨cBar, hcBarBase, hcBarColim⟩ := exists_colimitDiagram_arrow hColim (natSpine.ι ≫ s)
  have hcBarPair := descendsAt_of_hasDimensionLT' hPb hColim hUniv hPull hCoprod hPush
    (natSpine.{u} : SSet.{u}) 2 cBar
    ((isColimitDiagram_arrow_iff hColim cBar).1 hcBarColim).1
    ((isColimitDiagram_arrow_iff hColim cBar).1 hcBarColim).2
    (hcBarBase.symm ▸ hSpineCart) (fun v ↦ by rw [hcBarBase]; exact hSpineMem v)
  let c := (simplicialUndercategoryVertexEquiv (natSpine.ι ≫ s)).symm ⟨cBar, hcBarBase⟩
  have hcCol : IsInfinityColimit _ c := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]; exact hcBarColim
  obtain ⟨d, hdSpine, _, hdPrefix⟩ :=
    exists_skeletalDecomposition_colimit_of_natSpine p q hqp hcCones c hcCol
  let b := (DiagramDecomposition.prefixUndercategoryRestriction F p q hqp).app (op ⦋0⦌) d
  let pBar := (simplicialUndercategoryVertexEquiv p b).val
  let qBar := (simplicialUndercategoryVertexEquiv q d).val
  have hpBarEq : pBar = simplicialJoinBifunctor.map
      (DiagramDecomposition.prefixInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar := by
    dsimp only [pBar, b]
    rw [DiagramDecomposition.prefixUndercategoryRestriction,
      simplicialUndercategoryVertexEquiv_change, Category.comp_id]
  have hcBarEq : cBar = simplicialJoinBifunctor.map
      ((natSpine.ι ≫ DiagramDecomposition.nerveInclusion F) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar := by
    have h1 := congrArg (fun u ↦ (simplicialUndercategoryVertexEquiv (natSpine.ι ≫ s) u).val) hdSpine
    rw [natSpineUndercategoryRestriction, DiagramDecomposition.nerveUndercategoryRestriction,
      simplicialUndercategoryVertexEquiv_change, simplicialUndercategoryVertexEquiv_change,
      Category.comp_id, Category.comp_id] at h1
    dsimp only [c] at h1
    rw [Equiv.apply_symm_apply] at h1
    change simplicialJoinBifunctor.map (natSpine.ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (DiagramDecomposition.nerveInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        qBar = cBar at h1
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp] at h1
    exact h1.symm
  have hApexEq : pBar.app (op ⦋0⦌) (simplicialRightConeVertex K) =
      cBar.app (op ⦋0⦌) (simplicialRightConeVertex (natSpine.{u} : SSet.{u})) := by
    rw [hpBarEq, hcBarEq]
    change qBar.app (op ⦋0⦌)
        ((simplicialRightConeFunctor.map (DiagramDecomposition.prefixInclusion F)).app (op ⦋0⦌)
          (simplicialRightConeVertex K)) =
      qBar.app (op ⦋0⦌)
        ((simplicialRightConeFunctor.map (natSpine.ι ≫ DiagramDecomposition.nerveInclusion F)).app
          (op ⦋0⦌) (simplicialRightConeVertex (natSpine.{u} : SSet.{u})))
    rw [simplicialRightConeVertex_map, simplicialRightConeVertex_map]
  refine ⟨pBar, (simplicialUndercategoryVertexEquiv p b).property,
    (isInfinityColimit_iff_isColimitDiagram p b).1 hdPrefix, ?_, hApexEq.symm ▸ hcBarPair.2⟩
  apply isCartesianTransformation_rightCone_of_radial
    ((simplicialUndercategoryVertexEquiv p b).property.symm ▸ hpCart)
  intro k
  let x : (F.obj (ULift.up 0)).left _⦋0⦌ := ⟨k, K.mem_skeleton k (Nat.lt_succ_self 0)⟩
  let e0 : (Δ[1] : SSet.{u}) ⟶ DiagramDecomposition.decompositionSSet F :=
    coneRadialEdge _ x ≫ DiagramDecomposition.coneMap F (ULift.up 0)
  have he0_cart : IsCartesianEdge (arrowEndpoint X 1) (e0 ≫ simplicialJoinInl _ Δ[0] ≫ qBar) := by
    rw [(simplicialUndercategoryVertexEquiv q d).property]
    dsimp only [e0]; rw [Category.assoc, hqCones (ULift.up 0)]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 (hStagePair (ULift.up 0)).1
      (coneRadialEdge _ x)
  have he0_0 : e0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (DiagramDecomposition.prefixInclusion F).app (op ⦋0⦌) k := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ e0 =
        SSet.yonedaEquiv.symm k ≫ DiagramDecomposition.prefixInclusion F := by
      dsimp only [e0]
      rw [← Category.assoc, δ_one_coneRadialEdge, Category.assoc]
      have hInl := DiagramDecomposition.simplicialRightConeDiagram_coneMap F (ULift.up 0)
      change SSet.yonedaEquiv.symm x ≫ simplicialRightConeDiagram.app (F.obj (ULift.up 0)).left ≫
        DiagramDecomposition.coneMap F (ULift.up 0) = _
      rw [hInl, ← Category.assoc]
      congr 1
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact (by simpa [show SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 by apply stdSimplex.obj₀Equiv.injective; rfl] using h2)
  let v0 : (natSpine.{u} : SSet.{u}) _⦋0⦌ :=
    ⟨ComposableArrows.mk₀ (ULift.up 0), by rw [mem_natSpine_iff]; exact Nat.le_succ 0⟩
  have he0_1 : e0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (natSpine.ι ≫ DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) v0 := by
    have hV0 : (DiagramDecomposition.coneMap F (ULift.up 0)).app (op ⦋0⦌)
        (simplicialRightConeVertex _) =
        (natSpine.ι ≫ DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) v0 := by
      rw [DiagramDecomposition.coneMap_vertex F (ULift.up 0)]; rfl
    rw [← hV0]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ e0 =
        simplicialJoinInr (F.obj (ULift.up 0)).left Δ[0] ≫
          DiagramDecomposition.coneMap F (ULift.up 0) := by
      dsimp only [e0]; rw [← Category.assoc, δ_zero_coneRadialEdge]
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_simplicialJoinInr] at h2
    have hδ0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
        stdSimplex.obj₀Equiv.symm 1 := stdSimplex.obj₀Equiv.injective rfl
    rw [hδ0] at h2
    exact h2
  have ht_cart : IsCartesianEdge (arrowEndpoint X 1)
      (coneRadialEdge _ (e0.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ≫ qBar) := by
    rw [he0_1, ← coneRadialEdge_naturality (natSpine.ι ≫ DiagramDecomposition.nerveInclusion F) v0,
      Category.assoc, ← hcBarEq]
    exact (isCartesianTransformation_iff_cartesianEdges _).1 hcBarPair.1 (coneRadialEdge _ v0)
  rw [hpBarEq, ← Category.assoc, coneRadialEdge_naturality, ← he0_0]
  exact isCartesianEdge_radial_of_edge_and_target qBar e0 he0_cart ht_cart

/-! ### Main equivalences and corollaries -/

/-- **HTT Definition 6.1.3.8 / Lemma 6.1.3.7(3) equivalence.**
In a quasicategory `X` admitting pullbacks and `w`-small universal colimits, a class `S` of
morphisms is local (`IsLocalMorphismClass.{u, w} S`) if and only if `S` is pullback-stable,
stable under `w`-small coproducts, and satisfies Cartesian pushout descent in `Fun(Δ¹, X)`. -/
theorem isLocalMorphismClass_iff_coproductAndPushoutDescent {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    IsLocalMorphismClass.{u, w} S ↔
      IsPullbackStableArrowClass S ∧ IsCoproductAndPushoutDescentArrowClass.{u, w} S := by
  refine ⟨fun hS ↦ ⟨hS.1, hS.coproductAndPushoutDescent hColim⟩, fun ⟨hPull, hCoprod, hPush⟩ ↦ ?_⟩
  refine ⟨hPull, fun K _ ↦ ?_⟩
  exact descendsAt_of_small hPb hColim hUniv hPull hCoprod hPush K

/-- **Corollary of HTT Lemma 6.1.3.14 & Lemma 6.1.3.7(3):**
The class of all morphisms (`Set.univ`) in `spaces.{u}` is local. -/
theorem isLocalMorphismClass_univ_spaces :
    IsLocalMorphismClass.{u + 1, u} (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})) := by
  have hPb : IsCartesianFibration (arrowEndpoint spaces.{u} 1) := by
    apply isCartesianFibration_arrowTarget_iff_cospanLimits.mpr
    intro p
    let : FunctorToTypes.Small.{u} (Λ[2, 2] : SSet.{u + 1}) := small_of_finite _
    obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityLimit_iff_isLimitDiagram _ _).mpr ?_⟩
    simpa only [Equiv.apply_symm_apply] using hlim
  have hColim : AdmitsSmallColimits.{u} spaces.{u} := fun {K} _ p ↦ exists_colimitDiagram_spaces p
  obtain ⟨hUniv, hPushSpaces⟩ := htt61314_original.{u}
  refine (isLocalMorphismClass_iff_coproductAndPushoutDescent hPb hColim hUniv Set.univ).2
    ⟨fun _ _ _ ↦ trivial, ⟨fun _ _ _ _ _ _ ↦ trivial, fun σ hσ hN hW _ _ _ ↦ ?_⟩⟩
  obtain ⟨hS, hE⟩ := hPushSpaces σ hσ hN hW
  exact ⟨hS, hE, trivial⟩

/-- Preimages of local classes along an inverse image functor (`IsInverseImageFunctor`) into an
∞-category with descent are local. -/
theorem IsLocalMorphismClass.preimage_of_isInverseImageFunctor {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory]
    (hDescX : IsLocalMorphismClass.{u + 1, u} (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)))
    {F : X ⟶ Y} (hF : IsInverseImageFunctor F)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ Y)} (hS : IsLocalMorphismClass.{u + 1, u} S) :
    IsLocalMorphismClass.{u + 1, u} ((fun f : (Δ[1] : SSet.{u + 1}) ⟶ X ↦ f ≫ F) ⁻¹' S) :=
  IsLocalMorphismClass.preimage_of_isLeftExact hDescX hF.2 hF.1 hS

/-- Preimages of local classes along the inverse image functor of a geometric morphism
`f : GeometricMorphism.{u, u + 1} Y X` (from an ∞-category `X` with descent) are local. -/
theorem IsLocalMorphismClass.preimage_geometricMorphism {X Y : SSet.{u + 1}}
    [X.Quasicategory] [Y.Quasicategory]
    (hDescX : IsLocalMorphismClass.{u + 1, u} (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)))
    (f : GeometricMorphism.{u, u + 1} Y X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ Y)} (hS : IsLocalMorphismClass.{u + 1, u} S) :
    IsLocalMorphismClass.{u + 1, u}
      ((fun g : (Δ[1] : SSet.{u + 1}) ⟶ X ↦ g ≫ f.inverseImage) ⁻¹' S) :=
  IsLocalMorphismClass.preimage_of_isInverseImageFunctor hDescX
    (IsInverseImageFunctor.of_geometricMorphism f) hS

end

end HigherToposTheory.LocalMorphismClasses
