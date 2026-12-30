module

public import HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
public import HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter4.DiagramDecomposition
import all HigherToposTheory.Chapter4.ConcreteJoin
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.SquareShapeComparison
import LeanFormalizations.Quasicategories.SimplicialJoinRecognition
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Pullback squares of arrow-shape limits from pushouts of shapes

Given a pushout square `K = K' ⨿_{L₀} L` (`IsPushout u a b j` with `[Mono u]`) of simplicial sets
over `Δ[1]` sharing a basepoint `k₀ ∈ L₀` over `0 ∈ Δ[1]`, and `EdgeLimitCone`s `c₀, c₁, c₂, c₃`
for `L₀, K', L, K` over an edge `f : Edge x y` in a quasicategory `X` admitting pullbacks
(`IsCartesianFibration (arrowEndpoint X 1)`), we construct a pullback square
`sq : Δ[1] ⊗ Δ[1] ⟶ pointSlice X x` (`IsPullbackSquare sq`) whose four corners are the evaluated
vertices `edgeConeEval` and whose four sides represent the canonical restriction morphisms
`edgeConeResMap` in `ho(pointSlice X x)`.

We then apply this to the degree-0 action shape
`degZeroActShape := arrowShape (equatorUpper 0 ≫ upperSphere 0)` (`(∂Δ[1] ⊗ Δ[1]) ⨿_{∂Δ[1]} ∂Δ[2]`),
obtaining its two pushout decompositions:
1. `degZeroActShape ≅ hemiLowShape ⨿_{domShape 0} hemiTgtShape 0` (yielding `F_raw ×_{D_raw} F_raw`),
2. `degZeroActShape ≅ hemiLowShape ⨿_{lowPointShape} pullShape 1` (yielding `G_raw ×_{id_x} F_raw`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex
  simplicialJoinAssociator simplicialJoinAssociator_naturality
  simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator
  simplicialJoinMapInr_comp_associator
  UniqueMixedSimplices simplicialJoinOpIso
  simplicialJoinOpIso_inl simplicialJoinOpIso_inr simplicialJoinOpIso_naturality)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.RelativeHomotopyBoundary (Equator Sphere Lower Upper
  equatorLower equatorUpper lowerSphere upperSphere isPushout_hemispheres lowerPoint)
open HigherToposTheory.DiagramDecomposition
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape BlockOperator)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopySequence

local instance (priority := high) hasPushout_sset_fast {A B C : SSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) : HasPushout f g :=
  (inferInstance : HasPushouts SSet.{u}).has_colimit (span f g)

public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Pointed pushout of shapes ⇒ pullback square in `pointSlice X x` -/

section PushoutPullback

private theorem simplicialJoinOpIso_inv_inl (X Y : SSet.{u}) :
    simplicialJoinInl Y.op X.op ≫ (simplicialJoinOpIso X Y).inv =
      opFunctor.map (simplicialJoinInr X Y) :=
  (Iso.comp_inv_eq _).2 (simplicialJoinOpIso_inr X Y).symm

private theorem simplicialJoinOpIso_inv_inr (X Y : SSet.{u}) :
    simplicialJoinInr Y.op X.op ≫ (simplicialJoinOpIso X Y).inv =
      opFunctor.map (simplicialJoinInl X Y) :=
  (Iso.comp_inv_eq _).2 (simplicialJoinOpIso_inl X Y).symm

private theorem simplicialJoinOpIso_inv_naturality {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    simplicialJoinBifunctor.map (opFunctor.map g ×ₘ opFunctor.map f) ≫
        (simplicialJoinOpIso X' Y').inv =
      (simplicialJoinOpIso X Y).inv ≫ opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) :=
  (Iso.comp_inv_eq _).2 <| by
    rw [Category.assoc]
    exact ((Iso.inv_hom_id_assoc (simplicialJoinOpIso X Y) _).symm.trans
      (congrArg ((simplicialJoinOpIso X Y).inv ≫ ·) (simplicialJoinOpIso_naturality f g).symm))

private theorem associator_inv_inl (A B C : SSet.{u}) :
    simplicialJoinInl A (simplicialJoin B C) ≫ (simplicialJoinAssociator A B C).inv =
      simplicialJoinInl A B ≫ simplicialJoinInl (simplicialJoin A B) C := by
  refine (Iso.comp_inv_eq _).2 ?_
  have h1 : simplicialJoinInl (simplicialJoin A B) C ≫ (simplicialJoinAssociator A B C).hom =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInl B C) :=
    simplicialJoinInl_comp_associator A B C
  rw [Category.assoc, h1, simplicialJoinInl_naturality, Category.id_comp]

private theorem associator_inv_inr (A B C : SSet.{u}) :
    simplicialJoinInr A (simplicialJoin B C) ≫ (simplicialJoinAssociator A B C).inv =
      simplicialJoinBifunctor.map (simplicialJoinInr A B ×ₘ 𝟙 C) :=
  (Iso.comp_inv_eq _).2 (simplicialJoinMapInr_comp_associator A B C).symm

private theorem associator_inv_mapInl (A B C : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInl B C) ≫
        (simplicialJoinAssociator A B C).inv =
      simplicialJoinInl (simplicialJoin A B) C :=
  (Iso.comp_inv_eq _).2 (simplicialJoinInl_comp_associator A B C).symm

private theorem associator_inv_mapInr (A B C : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr B C) ≫
        (simplicialJoinAssociator A B C).inv =
      simplicialJoinBifunctor.map (simplicialJoinInl A B ×ₘ 𝟙 C) :=
  (Iso.comp_inv_eq _).2 (simplicialJoinMapInl_comp_associator A B C).symm

private theorem associator_inv_naturality {A A' B B' C C' : SSet.{u}}
    (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) ≫
        (simplicialJoinAssociator A' B' C').inv =
      (simplicialJoinAssociator A B C).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) := by
  refine (Iso.comp_inv_eq _).2 ?_
  have h1 : (simplicialJoinAssociator A B C).hom ≫
      simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) =
      simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (simplicialJoinAssociator A' B' C').hom :=
    (simplicialJoinAssociator_naturality f g h).symm
  rw [Category.assoc, ← h1, Iso.inv_hom_id_assoc]

private theorem δ_zero_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl

private theorem δ_one_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl

private theorem joinMapLeft_eq {A B C : SSet.{u}} (f : A ⟶ B) :
    joinMapLeft (Y := C) f = simplicialJoinBifunctor.map (f ×ₘ 𝟙 C) := rfl

/-- Extensionality for morphisms `simplicialJoin A B ⟶ simplicialJoin C D` sending `inl` into
`inl` and `inr` into `inr`, proved via `uniqueMixedSimplices_concreteJoin`. -/
private theorem simplicialJoin_hom_ext_of_factors {A B C D : SSet.{u}}
    {f g : simplicialJoin A B ⟶ simplicialJoin C D}
    {fl : A ⟶ C} {fr : B ⟶ D}
    (hfl : simplicialJoinInl A B ≫ f = fl ≫ simplicialJoinInl C D)
    (hfr : simplicialJoinInr A B ≫ f = fr ≫ simplicialJoinInr C D)
    (hgl : simplicialJoinInl A B ≫ g = fl ≫ simplicialJoinInl C D)
    (hgr : simplicialJoinInr A B ≫ g = fr ≫ simplicialJoinInr C D) :
    f = g := by
  apply (cancel_mono (concreteJoinComparison C D)).1
  have hU : UniqueMixedSimplices (fl ≫ concreteJoinInl (L := C) (Y := D))
      (fr ≫ concreteJoinInr (L := C) (Y := D)) := by
    intro p q x y
    simpa only [Category.assoc] using
      uniqueMixedSimplices_concreteJoin (L := C) (Y := D) (x ≫ fl) (y ≫ fr)
  refine hU.existsUnique.unique ?_ ?_
  · constructor
    · rw [← Category.assoc]
      exact (congrArg (· ≫ concreteJoinComparison C D) hfl).trans
        (by rw [Category.assoc, simplicialJoinInl_concreteJoinComparison])
    · rw [← Category.assoc]
      exact (congrArg (· ≫ concreteJoinComparison C D) hfr).trans
        (by rw [Category.assoc, simplicialJoinInr_concreteJoinComparison])
  · constructor
    · rw [← Category.assoc]
      exact (congrArg (· ≫ concreteJoinComparison C D) hgl).trans
        (by rw [Category.assoc, simplicialJoinInl_concreteJoinComparison])
    · rw [← Category.assoc]
      exact (congrArg (· ≫ concreteJoinComparison C D) hgr).trans
        (by rw [Category.assoc, simplicialJoinInr_concreteJoinComparison])

/-- Two `DiagramHom`s with equal base, index functor, and lifts induce the same map on
`decompositionSSet`. -/
private theorem diagramHom_map_eq {K K' : SSet.{u}} {I J : Type u}
    [SmallCategory I] [SmallCategory J] {F' : J ⥤ Over K'} {F : I ⥤ Over K}
    {h₁ h₂ : DiagramHom F' F}
    (hb : h₁.base = h₂.base) (hi : h₁.index = h₂.index)
    (hl : ∀ j : J, h₁.lift j = h₂.lift j ≫ eqToHom (by rw [hi])) :
    h₁.map = h₂.map := by
  rcases h₁ with ⟨b₁, i₁, l₁, _, _⟩
  rcases h₂ with ⟨b₂, i₂, l₂, _, _⟩
  dsimp only at hb hi hl
  subst hb hi
  have hl' : l₁ = l₂ := funext fun j ↦ by simpa using hl j
  subst hl'; rfl

/-- Constant diagram `I ⥤ Over S` sending every object to `𝟙 S`. -/
private abbrev constOverDiagram (S : SSet.{u}) (I : Type u) [SmallCategory I] :
    I ⥤ Over S :=
  (Functor.const I).obj (Over.mk (𝟙 S))

/-- Every pair of simplices of `S` and `nerve I` extends uniquely to a mixed simplex of
`decompositionSSet (constOverDiagram S I)`. -/
private theorem uniqueMixedSimplices_constOverDiagram (S : SSet.{u}) (I : Type u)
    [SmallCategory I] :
    UniqueMixedSimplices (prefixInclusion (constOverDiagram S I))
      (nerveInclusion (constOverDiagram S I)) := by
  intro p q x y
  have size : (Shape.mixed p q).total = p + q + 1 + 1 := by
    simp only [Shape.total, Shape.frontCount, Shape.backCount]; omega
  let s : (decompositionSSet (constOverDiagram S I)) _⦋p + q + 1⦌ :=
    ⟨.mixed p q, size, ⟨SSet.yonedaEquiv y, SSet.yonedaEquiv x⟩⟩
  have hl : (decompositionSSet (constOverDiagram S I)).map
      (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).op s =
        (prefixInclusion (constOverDiagram S I)).app _ (SSet.yonedaEquiv x) :=
    restrict_inl_mixed _ _ size
  have hr : (decompositionSSet (constOverDiagram S I)).map
      (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).op s =
        (nerveInclusion (constOverDiagram S I)).app _ (SSet.yonedaEquiv y) :=
    restrict_inr_mixed _ _ size
  refine ⟨SSet.yonedaEquiv.symm s, ⟨?_, ?_⟩, fun t ⟨ht₁, ht₂⟩ ↦ ?_⟩
  · rw [SSet.yonedaEquiv_symm_naturality_left, hl, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply]
  · rw [SSet.yonedaEquiv_symm_naturality_left, hr, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply]
  · rw [Equiv.eq_symm_apply]
    have h₁ := congrArg SSet.yonedaEquiv ht₁
    have h₂ := congrArg SSet.yonedaEquiv ht₂
    rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h₁ h₂
    generalize SSet.yonedaEquiv t = σ at h₁ h₂
    obtain ⟨sh, hs, d⟩ := σ
    let σ : (cutFamily (constOverDiagram S I)).Simplex (p + q + 1) := ⟨sh, hs, d⟩
    have h₁' : σ.restrict (AugmentedSimplexCategory.inl' ⦋p⦌ ⦋q⦌).toOrderHom =
        ⟨.leftOnly p, rfl, SSet.yonedaEquiv x⟩ := h₁
    have h₂' : σ.restrict (AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q⦌).toOrderHom =
        ⟨.rightOnly q, Nat.zero_add _, SSet.yonedaEquiv y⟩ := h₂
    obtain rfl : sh = .mixed p q :=
      σ.shape_eq_mixed (congrArg CutFamily.Simplex.shape h₁')
        (congrArg CutFamily.Simplex.shape h₂')
    obtain ⟨c, e⟩ := d
    rw [restrict_inl_mixed] at h₁'
    rw [restrict_inr_mixed] at h₂'
    have he : e = SSet.yonedaEquiv x := by
      injection h₁'
    have hc : c = SSet.yonedaEquiv y := by
      injection h₂'
    subst he hc
    rfl

/-- Comparison map `S ★ nerve I ⟶ decompositionSSet (constOverDiagram S I)`. -/
private def constOverDiagramJoinHom (S : SSet.{u}) (I : Type u) [SmallCategory I] :
    simplicialJoin S (nerve I) ⟶ decompositionSSet (constOverDiagram S I) :=
  Classical.choose (uniqueMixedSimplices_constOverDiagram S I).existsUnique.exists

private theorem inl_constOverDiagramJoinHom (S : SSet.{u}) (I : Type u) [SmallCategory I] :
    simplicialJoinInl S (nerve I) ≫ constOverDiagramJoinHom S I =
      prefixInclusion (constOverDiagram S I) :=
  (Classical.choose_spec (uniqueMixedSimplices_constOverDiagram S I).existsUnique.exists).1

private theorem inr_constOverDiagramJoinHom (S : SSet.{u}) (I : Type u) [SmallCategory I] :
    simplicialJoinInr S (nerve I) ≫ constOverDiagramJoinHom S I =
      nerveInclusion (constOverDiagram S I) :=
  (Classical.choose_spec (uniqueMixedSimplices_constOverDiagram S I).existsUnique.exists).2

/-- Naturality of `constOverDiagramJoinHom` with respect to maps `g : S ⟶ T` and `F : I ⥤ J`. -/
private theorem constOverDiagramJoinHom_naturality {S T : SSet.{u}} {I J : Type u}
    [SmallCategory I] [SmallCategory J] (g : S ⟶ T) (F : I ⥤ J) :
    simplicialJoinBifunctor.map (g ×ₘ nerveMap F) ≫ constOverDiagramJoinHom T J =
      constOverDiagramJoinHom S I ≫
        (DiagramHom.mk (F' := constOverDiagram S I) (F := constOverDiagram T J)
          g F (fun _ ↦ g) (fun _ ↦ by simp) (fun _ ↦ by simp)).map := by
  have hU : UniqueMixedSimplices (g ≫ prefixInclusion (constOverDiagram T J))
      (nerveMap F ≫ nerveInclusion (constOverDiagram T J)) := by
    intro p q x y
    simpa only [Category.assoc] using
      uniqueMixedSimplices_constOverDiagram T J (x ≫ g) (y ≫ nerveMap F)
  refine hU.existsUnique.unique ?_ ?_
  · constructor
    · rw [← Category.assoc]
      exact (congrArg (· ≫ constOverDiagramJoinHom T J)
        (simplicialJoinInl_naturality g (nerveMap F))).trans
        (by rw [Category.assoc, inl_constOverDiagramJoinHom])
    · rw [← Category.assoc]
      exact (congrArg (· ≫ constOverDiagramJoinHom T J)
        (simplicialJoinInr_naturality g (nerveMap F))).trans
        (by rw [Category.assoc, inr_constOverDiagramJoinHom])
  · constructor
    · rw [← Category.assoc]
      exact (congrArg (· ≫ _) (inl_constOverDiagramJoinHom S I)).trans
        (DiagramHom.prefixInclusion_comp_map _)
    · rw [← Category.assoc]
      exact (congrArg (· ≫ _) (inr_constOverDiagramJoinHom S I)).trans
        (DiagramHom.nerveInclusion_comp_map _)

/-- On a single object `i : I`, restricting `constOverDiagramJoinHom S I` to `S ★ Δ[0]` agrees
with `coneMap (constOverDiagram S I) i`. -/
private theorem constOverDiagramJoinHom_vertex (S : SSet.{u}) (I : Type u) [SmallCategory I]
    (i : I) :
    simplicialJoinBifunctor.map
        (𝟙 S ×ₘ (SSet.const (nerveEquiv.symm i) : (Δ[0] : SSet.{u}) ⟶ nerve I)) ≫
        constOverDiagramJoinHom S I =
      coneMap (constOverDiagram S I) i := by
  have hU : UniqueMixedSimplices (prefixInclusion (constOverDiagram S I))
      ((SSet.const (nerveEquiv.symm i) : (Δ[0] : SSet.{u}) ⟶ nerve I) ≫
        nerveInclusion (constOverDiagram S I)) := by
    intro p q x y
    simpa only [Category.assoc] using
      uniqueMixedSimplices_constOverDiagram S I x
        (y ≫ (SSet.const (nerveEquiv.symm i) : (Δ[0] : SSet.{u}) ⟶ nerve I))
  refine hU.existsUnique.unique ?_ ?_
  · constructor
    · rw [← Category.assoc]
      exact (congrArg (· ≫ constOverDiagramJoinHom S I)
        (simplicialJoinInl_naturality (𝟙 S)
          (SSet.const (nerveEquiv.symm i) : (Δ[0] : SSet.{u}) ⟶ nerve I))).trans
        (by rw [Category.id_comp, inl_constOverDiagramJoinHom])
    · rw [← Category.assoc]
      exact (congrArg (· ≫ constOverDiagramJoinHom S I)
        (simplicialJoinInr_naturality (𝟙 S)
          (SSet.const (nerveEquiv.symm i) : (Δ[0] : SSet.{u}) ⟶ nerve I))).trans
        (by rw [Category.assoc, inr_constOverDiagramJoinHom])
  · constructor
    · dsimp only [coneMap]; rw [← Category.assoc]
      exact (congrArg (· ≫ _) (simplicialJoinInl_coneComparison S)).trans
        ((DiagramHom.prefixInclusion_comp_map _).trans (Category.id_comp _))
    · dsimp only [coneMap]; rw [← Category.assoc]
      refine (congrArg (· ≫ _) (simplicialJoinInr_coneComparison S)).trans ?_
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
      exact (DiagramHom.map_vertex (DiagramDecomposition.pointHom (constOverDiagram S I) i) ⟨⟨⟩⟩).trans
        (congrArg (CutFamily.Simplex.mk (D := cutFamily (constOverDiagram S I))
          (.rightOnly 0) (Nat.zero_add 1)) (ComposableArrows.ext₀ rfl))

/-- Naturality of `coneMap` along a `DiagramHom`. -/
private theorem coneMap_comp_diagramHom {K K' : SSet.{u}} {I J : Type u}
    [SmallCategory I] [SmallCategory J] {F' : J ⥤ Over K'} {F : I ⥤ Over K}
    (h : DiagramHom F' F) (j : J) :
    coneMap F' j ≫ h.map =
      simplicialJoinBifunctor.map (h.lift j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneMap F (h.index.obj j) := by
  dsimp only [coneMap]
  rw [Category.assoc, ← DiagramHom.map_comp]
  have hConeNat : simplicialJoinBifunctor.map (h.lift j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      DiagramDecomposition.coneComparison (F.obj (h.index.obj j)).left =
      DiagramDecomposition.coneComparison (F'.obj j).left ≫
        (DiagramHom.mk (F' := pointDiagram (F'.obj j).left)
          (F := pointDiagram (F.obj (h.index.obj j)).left)
          (h.lift j) (𝟭 _) (fun _ ↦ h.lift j) (fun _ ↦ by simp) (fun _ ↦ by simp)).map := by
    have hU : UniqueMixedSimplices
        (h.lift j ≫ prefixInclusion (pointDiagram (F.obj (h.index.obj j)).left))
        (DiagramDecomposition.conePoint (F.obj (h.index.obj j)).left) := by
      intro p q x y
      simpa only [Category.assoc] using
        uniqueMixedSimplices_pointDiagram (K := (F.obj (h.index.obj j)).left) (x ≫ h.lift j) y
    refine hU.existsUnique.unique ?_ ?_
    · constructor
      · rw [← Category.assoc]
        exact (congrArg (· ≫ DiagramDecomposition.coneComparison _)
          (simplicialJoinInl_naturality (h.lift j) (𝟙 (Δ[0] : SSet.{u})))).trans
          (by rw [Category.assoc, simplicialJoinInl_coneComparison])
      · rw [← Category.assoc]
        exact (congrArg (· ≫ DiagramDecomposition.coneComparison _)
          (simplicialJoinInr_naturality (h.lift j) (𝟙 (Δ[0] : SSet.{u})))).trans
          (by rw [Category.id_comp, simplicialJoinInr_coneComparison])
    · constructor
      · rw [← Category.assoc]
        exact (congrArg (· ≫ _) (simplicialJoinInl_coneComparison _)).trans
          (DiagramHom.prefixInclusion_comp_map _)
      · rw [← Category.assoc]
        refine (congrArg (· ≫ _) (simplicialJoinInr_coneComparison _)).trans ?_
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const,
          DiagramHom.map_vertex]
  rw [← Category.assoc, hConeNat, Category.assoc, ← DiagramHom.map_comp]
  congr 1
  refine diagramHom_map_eq (h.lift_hom j).symm
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f ↦ by
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp) fun _ ↦ ?_
  simp [DiagramHom.comp, DiagramDecomposition.pointHom]

/-- Reversing `Δ[1]` twice is the identity. -/
private theorem stdSimplex_opIso_one_inv_comp_op_inv :
    (stdSimplex.opIso.{u} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{u} ⦋1⦌).inv ≫
      (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u})).hom = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext; intro i; fin_cases i <;> rfl

/-- Reversing `Δ[1] ⊗ Δ[1]` twice is the identity (`opFunctorCompOpFunctorIso`). -/
private theorem squareOpIso_inv_comp_op_squareOpIso_inv :
    squareOpIso.{u}.inv ≫ opFunctor.map squareOpIso.{u}.inv ≫
      (opFunctorCompOpFunctorIso.app ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom = 𝟙 _ := by
  have hFst : squareOpIso.{u}.inv ≫ opFunctor.map (fst (Δ[1] : SSet.{u}) Δ[1]) =
      fst (Δ[1] : SSet.{u}) Δ[1] ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x₁, x₂⟩; rfl
  have hSnd : squareOpIso.{u}.inv ≫ opFunctor.map (snd (Δ[1] : SSet.{u}) Δ[1]) =
      snd (Δ[1] : SSet.{u}) Δ[1] ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x₁, x₂⟩; rfl
  have hNatFst : (opFunctorCompOpFunctorIso.app ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom ≫
      fst (Δ[1] : SSet.{u}) Δ[1] =
      opFunctor.map (opFunctor.map (fst (Δ[1] : SSet.{u}) Δ[1])) ≫
        (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u})).hom :=
    ((opFunctorCompOpFunctorIso).hom.naturality (fst (Δ[1] : SSet.{u}) Δ[1])).symm
  have hNatSnd : (opFunctorCompOpFunctorIso.app ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom ≫
      snd (Δ[1] : SSet.{u}) Δ[1] =
      opFunctor.map (opFunctor.map (snd (Δ[1] : SSet.{u}) Δ[1])) ≫
        (opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u})).hom :=
    ((opFunctorCompOpFunctorIso).hom.naturality (snd (Δ[1] : SSet.{u}) Δ[1])).symm
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.id_comp, Category.assoc, Category.assoc, hNatFst,
      ← Category.assoc (opFunctor.map squareOpIso.inv), ← opFunctor.map_comp, hFst,
      opFunctor.map_comp, Category.assoc, ← Category.assoc squareOpIso.inv, hFst,
      Category.assoc, stdSimplex_opIso_one_inv_comp_op_inv, Category.comp_id]
  · rw [Category.id_comp, Category.assoc, Category.assoc, hNatSnd,
      ← Category.assoc (opFunctor.map squareOpIso.inv), ← opFunctor.map_comp, hSnd,
      opFunctor.map_comp, Category.assoc, ← Category.assoc squareOpIso.inv, hSnd,
      Category.assoc, stdSimplex_opIso_one_inv_comp_op_inv, Category.comp_id]

/-- Double-opposite cancellation for `simplicialJoinOpIso`. -/
private theorem simplicialJoinOpIso_inv_comp_op_inv (A B : SSet.{u}) :
    simplicialJoinBifunctor.map
        ((opFunctorCompOpFunctorIso.app A).inv ×ₘ (opFunctorCompOpFunctorIso.app B).inv) ≫
      (simplicialJoinOpIso B.op A.op).inv ≫
      opFunctor.map (simplicialJoinOpIso A B).inv ≫
      (opFunctorCompOpFunctorIso.app (simplicialJoin A B)).hom =
      𝟙 (simplicialJoin A B) := by
  refine simplicialJoin_hom_ext_of_factors (fl := 𝟙 A) (fr := 𝟙 B) ?_ ?_ (by simp) (by simp)
  · have hInl : simplicialJoinInl ((opFunctor ⋙ opFunctor).obj A) ((opFunctor ⋙ opFunctor).obj B) ≫
        (simplicialJoinOpIso B.op A.op).inv =
        opFunctor.map (simplicialJoinInr B.op A.op) := simplicialJoinOpIso_inv_inl B.op A.op
    have hComp : opFunctor.map (simplicialJoinInr B.op A.op) ≫
        opFunctor.map (simplicialJoinOpIso A B).inv =
        opFunctor.map (opFunctor.map (simplicialJoinInl A B)) := by
      rw [← opFunctor.map_comp, simplicialJoinOpIso_inv_inr]
    have hNat : opFunctor.map (opFunctor.map (simplicialJoinInl A B)) ≫
        (opFunctorCompOpFunctorIso.app (simplicialJoin A B)).hom =
        (opFunctorCompOpFunctorIso.app A).hom ≫ simplicialJoinInl A B :=
      (opFunctorCompOpFunctorIso).hom.naturality (simplicialJoinInl A B)
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), hInl,
      ← Category.assoc (opFunctor.map _), hComp, hNat,
      Iso.inv_hom_id_assoc]
    exact (Category.id_comp _).symm
  · have hInr : simplicialJoinInr ((opFunctor ⋙ opFunctor).obj A) ((opFunctor ⋙ opFunctor).obj B) ≫
        (simplicialJoinOpIso B.op A.op).inv =
        opFunctor.map (simplicialJoinInl B.op A.op) := simplicialJoinOpIso_inv_inr B.op A.op
    have hComp : opFunctor.map (simplicialJoinInl B.op A.op) ≫
        opFunctor.map (simplicialJoinOpIso A B).inv =
        opFunctor.map (opFunctor.map (simplicialJoinInr A B)) := by
      rw [← opFunctor.map_comp, simplicialJoinOpIso_inv_inl]
    have hNat : opFunctor.map (opFunctor.map (simplicialJoinInr A B)) ≫
        (opFunctorCompOpFunctorIso.app (simplicialJoin A B)).hom =
        (opFunctorCompOpFunctorIso.app B).hom ≫ simplicialJoinInr A B :=
      (opFunctorCompOpFunctorIso).hom.naturality (simplicialJoinInr A B)
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), hInr,
      ← Category.assoc (opFunctor.map _), hComp, hNat,
      Iso.inv_hom_id_assoc]
    exact (Category.id_comp _).symm

/-- The `opFunctor.map` of `SSet.const k : Δ[0] ⟶ K` composed with `(stdSimplex.opIso ⦋0⦌).inv`
is `SSet.const (opObjEquiv.symm k)`. -/
private theorem stdSimplex_opIso_zero_inv_comp_const {K : SSet.{u}} (k : K _⦋0⦌) :
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (SSet.const k) =
      SSet.const (opObjEquiv.symm k) := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
  apply opObjEquiv.injective; rfl

/-- Opposite of `stdSimplex.δ i : Δ[0] ⟶ Δ[1]` is `stdSimplex.δ i.rev`. -/
private theorem stdSimplex_opIso_one_inv_δ (i : Fin 2) :
    stdSimplex.δ i ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ i.rev) := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

/-- Recognizing an edge in `pointSlice X x` as `edgeConeResMap` when it extends to a `1`-simplex
of cones `Δ[1] ★ K' ⟶ X` from `R_φ(q)` to `q'`. -/
private theorem homMk_edge_eq_edgeConeResMap {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (f : Edge x y)
    {K' K : SSet.{u}} {π' : K' ⟶ (Δ[1] : SSet.{u})} {π : K ⟶ (Δ[1] : SSet.{u})}
    (φ : K' ⟶ K) (hφ : φ ≫ π = π')
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)
    (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = edgeDiagram f π)
    (q' : simplicialJoin (Δ[0] : SSet.{u}) K' ⟶ X)
    (hq' : simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫ q' = edgeDiagram f π')
    (hlim' : IsLimitDiagram q')
    (v₀ : K _⦋0⦌) (hv₀ : π.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0)
    (v' : K' _⦋0⦌) (hv' : π'.app (op ⦋0⦌) v' = stdSimplex.obj₀Equiv.symm 0)
    (hφv : φ.app (op ⦋0⦌) v' = v₀)
    (e : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      Edge (edgeConeEval f q hq v₀ hv₀) (edgeConeEval f q' hq' v' hv'))
    (η : simplicialJoin (Δ[1] : SSet.{u}) K' ⟶ X)
    (hη_inr : simplicialJoinInr (Δ[1] : SSet.{u}) K' ≫ η = edgeDiagram f π')
    (hη_src : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K') ≫ η =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ φ) ≫ q)
    (hη_tgt : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K') ≫ η = q')
    (hη_ev : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const v') ≫ η =
      (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[1] : SSet.{u})
        (SSet.yonedaEquiv.symm e.edge)).val) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk e = edgeConeResMap f q hq q' hq' hlim' φ hφ v₀ hv₀ v' hv' hφv := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram f π')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let ηMap : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (edgeDiagram f π') :=
    (simplicialOvercategoryHomEquiv (edgeDiagram f π') (Δ[1] : SSet.{u})).symm ⟨η, hη_inr⟩
  let srcV := (simplicialOvercategoryRestrict φ (edgeDiagram_precomp f φ hφ)).app (op ⦋0⦌)
    (coneSliceVertex q hq)
  let tgtV := coneSliceVertex q' hq'
  have hSrc : (simplicialOvercategory (edgeDiagram f π')).δ 1 (SSet.yonedaEquiv ηMap) = srcV := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality]
    have hVal : (simplicialOvercategoryHomEquiv (edgeDiagram f π') (Δ[1] : SSet.{u}) ηMap).val = η :=
      congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply ⟨η, hη_inr⟩)
    rw [hVal, hη_src]
    dsimp only [srcV]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
  have hTgt : (simplicialOvercategory (edgeDiagram f π')).δ 0 (SSet.yonedaEquiv ηMap) = tgtV := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality]
    have hVal : (simplicialOvercategoryHomEquiv (edgeDiagram f π') (Δ[1] : SSet.{u}) ηMap).val = η :=
      congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply ⟨η, hη_inr⟩)
    rw [hVal, hη_tgt]
    dsimp only [tgtV]
    rw [coneSliceVertex, Equiv.apply_symm_apply]
  let E : Edge srcV tgtV := ⟨SSet.yonedaEquiv ηMap, hSrc, hTgt⟩
  have hE : homMk E = (isTerminal_coneSliceVertex hq' hlim').some.from (HomotopyCategory.mk srcV) :=
    (isTerminal_coneSliceVertex hq' hlim').some.hom_ext _ _
  let R := simplicialOvercategoryRestrict (SSet.const v' : (Δ[0] : SSet.{u}) ⟶ K')
    (const_edgeDiagram_eq f v' hv')
  have hRE : (E.map R).edge = e.edge := by
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[1] : SSet.{u})).injective
    apply Subtype.ext
    rw [← hη_ev]
    change (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[1] : SSet.{u})
      (SSet.yonedaEquiv.symm (R.app (op ⦋1⦌) (SSet.yonedaEquiv ηMap)))).val = _
    rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply,
      simplicialOvercategoryHomEquiv_restrict]
    have hVal : (simplicialOvercategoryHomEquiv (edgeDiagram f π') (Δ[1] : SSet.{u}) ηMap).val = η :=
      congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply ⟨η, hη_inr⟩)
    rw [hVal]
  have hKey : ∀ {a b c : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌}
      (hab : a = b) (p : Edge a c) (q : Edge b c), p.edge = q.edge →
      homMk q = eqToHom (congrArg HomotopyCategory.mk hab.symm) ≫ homMk p := by
    rintro a _ c rfl p q hp; simp [Edge.ext hp]
  rw [edgeConeResMap, ← hE]
  change homMk e = eqToHom _ ≫ homMk (E.map R)
  exact hKey (edgeConeEval_restrict f φ hφ q hq v' hv' v₀ hv₀ hφv) (E.map R) e hRE

/-- Dualize a `1`-simplex of cocones `ηOp : K'.op ★ Δ[1] ⟶ X.op` into a `1`-simplex of cones
`Δ[1] ★ K' ⟶ X`. -/
private def dualizeConeEdge {X K' : SSet.{u}}
    (ηOp : simplicialJoin K'.op (Δ[1] : SSet.{u}) ⟶ X.op) :
    simplicialJoin (Δ[1] : SSet.{u}) K' ⟶ X :=
  simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K').inv) ≫
    (simplicialJoinOpIso K'.op (Δ[1] : SSet.{u})).inv ≫
    opFunctor.map ηOp ≫ (opFunctorCompOpFunctorIso.app X).hom

private theorem inr_dualizeConeEdge {X K' : SSet.{u}}
    (ηOp : simplicialJoin K'.op (Δ[1] : SSet.{u}) ⟶ X.op)
    (p : K' ⟶ X) (h : simplicialJoinInl K'.op (Δ[1] : SSet.{u}) ≫ ηOp = opFunctor.map p) :
    simplicialJoinInr (Δ[1] : SSet.{u}) K' ≫ dualizeConeEdge ηOp = p := by
  dsimp only [dualizeConeEdge]
  have hInr : simplicialJoinInr (Δ[1] : SSet.{u}).op ((opFunctor ⋙ opFunctor).obj K') ≫
      (simplicialJoinOpIso K'.op (Δ[1] : SSet.{u})).inv =
      opFunctor.map (simplicialJoinInl K'.op (Δ[1] : SSet.{u})) :=
    simplicialJoinOpIso_inv_inr K'.op (Δ[1] : SSet.{u})
  have hComp : opFunctor.map (simplicialJoinInl K'.op (Δ[1] : SSet.{u})) ≫ opFunctor.map ηOp =
      opFunctor.map (opFunctor.map p) := by
    rw [← opFunctor.map_comp, h]
  have hNat : opFunctor.map (opFunctor.map p) ≫ (opFunctorCompOpFunctorIso.app X).hom =
      (opFunctorCompOpFunctorIso.app K').hom ≫ p :=
    (opFunctorCompOpFunctorIso).hom.naturality p
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), hInr,
    ← Category.assoc (opFunctor.map _), hComp, hNat, Iso.inv_hom_id_assoc]

/-- Dualizing a single cocone `oppositeLimitConeDiagram q` recovers `q`. -/
private theorem dualize_oppositeLimitConeDiagram {X K : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
    simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K).inv) ≫
      (simplicialJoinOpIso K.op (Δ[0] : SSet.{u})).inv ≫
      opFunctor.map (oppositeLimitConeDiagram q) ≫ (opFunctorCompOpFunctorIso.app X).hom = q := by
  dsimp only [oppositeLimitConeDiagram, simplicialLeftConeOpIso]
  have h0 : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{u} ⦋0⦌).inv =
      (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).inv := by
    apply (cancel_mono (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).hom).1
    rw [Iso.inv_hom_id]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  have hNat : simplicialJoinBifunctor.map
      (opFunctor.map (stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ 𝟙 K.op.op) ≫
      (simplicialJoinOpIso K.op (Δ[0] : SSet.{u}).op).inv =
      (simplicialJoinOpIso K.op (Δ[0] : SSet.{u})).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).inv)) := by
    simpa only [opFunctor.map_id] using
      simplicialJoinOpIso_inv_naturality (𝟙 K.op) (stdSimplex.opIso.{u} ⦋0⦌).inv
  have hJoinComp : simplicialJoinBifunctor.map
      ((stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K).inv) ≫
      simplicialJoinBifunctor.map (opFunctor.map (stdSimplex.opIso.{u} ⦋0⦌).inv ×ₘ 𝟙 K.op.op) =
      simplicialJoinBifunctor.map
        ((opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).inv ×ₘ
          (opFunctorCompOpFunctorIso.app K).inv) := by
    rw [← simplicialJoinBifunctor.map_comp]
    congr 1; exact Prod.ext h0 (Category.comp_id _)
  rw [opFunctor.map_comp, Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv,
    opFunctor.map_comp]
  have hNatQ : opFunctor.map (opFunctor.map q) ≫ (opFunctorCompOpFunctorIso.app X).hom =
      (opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u}) K)).hom ≫ q :=
    (opFunctorCompOpFunctorIso).hom.naturality q
  calc
    simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K).inv) ≫
        (simplicialJoinOpIso K.op (Δ[0] : SSet.{u})).inv ≫
        (opFunctor.map (simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).inv)) ≫
          opFunctor.map (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).inv) ≫
        opFunctor.map (opFunctor.map q) ≫ (opFunctorCompOpFunctorIso.app X).hom
      = (simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K).inv) ≫
          ((simplicialJoinOpIso K.op (Δ[0] : SSet.{u})).inv ≫
            opFunctor.map (simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).inv)))) ≫
          opFunctor.map (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).inv ≫
          (opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u}) K)).hom ≫ q := by
        rw [hNatQ]; simp only [Category.assoc]
    _ = (simplicialJoinBifunctor.map
          ((opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).inv ×ₘ
            (opFunctorCompOpFunctorIso.app K).inv) ≫
        (simplicialJoinOpIso K.op (Δ[0] : SSet.{u}).op).inv ≫
        opFunctor.map (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).inv ≫
        (opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u}) K)).hom) ≫ q := by
        rw [← hNat, ← Category.assoc (simplicialJoinBifunctor.map _), hJoinComp]
        simp only [Category.assoc]
    _ = q := by
        rw [simplicialJoinOpIso_inv_comp_op_inv (Δ[0] : SSet.{u}) K]
        exact Category.id_comp q

/-- Dualizing `oppositeLimitConeDiagram c` precomposed with `φ.op` gives `c` precomposed with `φ`. -/
private theorem dualize_precomp_oppositeLimitCone {X S K : SSet.{u}}
    (φ : S ⟶ K) (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
    simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app S).inv) ≫
      (simplicialJoinOpIso S.op (Δ[0] : SSet.{u})).inv ≫
      opFunctor.map (simplicialJoinBifunctor.map (opFunctor.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram c) ≫ (opFunctorCompOpFunctorIso.app X).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ φ) ≫ c := by
  have hSplit : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ φ) ≫
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K).inv) =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app S).inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}).op ×ₘ opFunctor.map (opFunctor.map φ)) := by
    rw [← simplicialJoinBifunctor.map_comp, ← simplicialJoinBifunctor.map_comp]
    congr 1
  have hNat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}).op ×ₘ opFunctor.map (opFunctor.map φ)) ≫
      (simplicialJoinOpIso K.op (Δ[0] : SSet.{u})).inv =
      (simplicialJoinOpIso S.op (Δ[0] : SSet.{u})).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (opFunctor.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
    simpa only [opFunctor.map_id] using
      simplicialJoinOpIso_inv_naturality (opFunctor.map φ) (𝟙 (Δ[0] : SSet.{u}))
  conv_rhs =>
    rw [← dualize_oppositeLimitConeDiagram c, ← Category.assoc, hSplit, Category.assoc,
      ← Category.assoc _ (simplicialJoinOpIso _ _).inv, hNat, Category.assoc,
      ← Category.assoc (opFunctor.map _), ← opFunctor.map_comp]

/-- Restricting `dualizeConeEdge ηOp` at vertex `δ i` of `Δ[1]` dualizes `δ i.rev` of `ηOp`. -/
private theorem face_dualizeConeEdge {X K' : SSet.{u}}
    (ηOp : simplicialJoin K'.op (Δ[1] : SSet.{u}) ⟶ X.op) (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K') ≫ dualizeConeEdge ηOp =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K').inv) ≫
        (simplicialJoinOpIso K'.op (Δ[0] : SSet.{u})).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (𝟙 K'.op ×ₘ stdSimplex.δ i.rev) ≫ ηOp) ≫
        (opFunctorCompOpFunctorIso.app X).hom := by
  dsimp only [dualizeConeEdge]
  have hSplit : (stdSimplex.δ i ×ₘ 𝟙 K') ≫
      ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K').inv) =
      ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K').inv) ≫
      (opFunctor.map (stdSimplex.δ i.rev) ×ₘ 𝟙 K'.op.op) :=
    Prod.ext (stdSimplex_opIso_one_inv_δ i) (by simp)
  have hNat : simplicialJoinBifunctor.map (opFunctor.map (stdSimplex.δ i.rev) ×ₘ 𝟙 K'.op.op) ≫
      (simplicialJoinOpIso K'.op (Δ[1] : SSet.{u})).inv =
      (simplicialJoinOpIso K'.op (Δ[0] : SSet.{u})).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (𝟙 K'.op ×ₘ stdSimplex.δ i.rev)) := by
    simpa only [opFunctor.map_id] using
      simplicialJoinOpIso_inv_naturality (𝟙 K'.op) (stdSimplex.δ i.rev)
  rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp, hSplit, simplicialJoinBifunctor.map_comp, Category.assoc,
    ← Category.assoc _ (simplicialJoinOpIso _ _).inv, hNat, opFunctor.map_comp]
  simp only [Category.assoc]

/-- Evaluating `dualizeConeEdge ηOp` at a vertex `v' : K' _⦋0⦌` dualizes the restriction of `ηOp`
to `SSet.const (opObjEquiv.symm v')`. -/
private theorem eval_dualizeConeEdge {X K' : SSet.{u}}
    (ηOp : simplicialJoin K'.op (Δ[1] : SSet.{u}) ⟶ X.op) (v' : K' _⦋0⦌) :
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const v') ≫ dualizeConeEdge ηOp =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map
          (SSet.const (opObjEquiv.symm v') ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ ηOp) ≫
        (opFunctorCompOpFunctorIso.app X).hom := by
  dsimp only [dualizeConeEdge]
  have hv : SSet.const v' ≫ (opFunctorCompOpFunctorIso.app K').inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const (opObjEquiv.symm v')) := by
    have h0 : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{u} ⦋0⦌).inv =
        (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).inv := by
      apply (cancel_mono (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).hom).1
      rw [Iso.inv_hom_id]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [← stdSimplex_opIso_zero_inv_comp_const v', opFunctor.map_comp, ← Category.assoc, h0]
    exact ((opFunctorCompOpFunctorIso).inv.naturality (SSet.const v')).symm
  have hSplit : (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const v') ≫
      ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app K').inv) =
      ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
      (𝟙 (Δ[1] : SSet.{u}).op ×ₘ opFunctor.map (SSet.const (opObjEquiv.symm v'))) :=
    Prod.ext (by simp) hv
  have hNat : simplicialJoinBifunctor.map
      (𝟙 (Δ[1] : SSet.{u}).op ×ₘ opFunctor.map (SSet.const (opObjEquiv.symm v'))) ≫
      (simplicialJoinOpIso K'.op (Δ[1] : SSet.{u})).inv =
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map
          (SSet.const (opObjEquiv.symm v') ×ₘ 𝟙 (Δ[1] : SSet.{u}))) := by
    simpa only [opFunctor.map_id] using
      simplicialJoinOpIso_inv_naturality (SSet.const (opObjEquiv.symm v')) (𝟙 (Δ[1] : SSet.{u}))
  rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp, hSplit, simplicialJoinBifunctor.map_comp, Category.assoc,
    ← Category.assoc _ (simplicialJoinOpIso _ _).inv, hNat, opFunctor.map_comp]
  simp only [Category.assoc]

/-- Canonical isomorphism `Δ[1] ≅ nerve ArrowIdx`. -/
private def stdOneIsoNerveArrowIdx : (Δ[1] : SSet.{u}) ≅ nerve ArrowIdx.{u} where
  hom := SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (by decide : ArrowIdx.src ≤ ArrowIdx.tgt)))
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun c ↦
        stdSimplex.objEquiv.symm (SimplexCategory.mkHom
          ⟨fun i ↦ (c.obj i).toFin,
           fun i j hij ↦ by
             have hle : c.obj i ≤ c.obj j := (c.map (homOfLE hij)).down.down
             dsimp only
             cases hi : c.obj i <;> cases hj : c.obj j
             · exact le_rfl
             · simp [ArrowIdx.toFin]
             · rw [hi, hj] at hle; exact absurd hle (by decide)
             · exact le_rfl⟩)
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  hom_inv_id := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro c
    refine ComposableArrows.ext (fun i ↦ ?_) (fun i hi ↦ Subsingleton.elim _ _)
    change (ComposableArrows.mk₁ (homOfLE (by decide : ArrowIdx.src ≤ ArrowIdx.tgt))).obj
      ((c.obj i).toFin) = c.obj i
    cases hc : c.obj i <;> rfl

set_option maxHeartbeats 800000 in
/-- Helper for `eLeft` and `eTop`: dualizing a cone-apex edge `coneMap F s ★ Δ[0] ⟶ qBar`
identifies the corresponding side of `sqSlice` with `edgeConeResMap`. -/
private theorem homMk_side_from_coneMap {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (f : Edge x y)
    {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (_h : IsPushout u a b j)
    {S : SSet.{u}} {πS : S ⟶ (Δ[1] : SSet.{u})} {πK : K ⟶ (Δ[1] : SSet.{u})}
    (φ : S ⟶ K) (hφ : φ ≫ πK = πS)
    (cS : EdgeLimitCone f πS) (cK : EdgeLimitCone f πK)
    (kS : S _⦋0⦌) (hkS : πS.app (op ⦋0⦌) kS = stdSimplex.obj₀Equiv.symm 0)
    (kK : K _⦋0⦌) (hkK : πK.app (op ⦋0⦌) kK = stdSimplex.obj₀Equiv.symm 0)
    (hφk : φ.app (op ⦋0⦌) kS = kK)
    (hOp : IsPushout (opFunctor.map u) (opFunctor.map a) (opFunctor.map b) (opFunctor.map j))
    (q : decompositionSSet (spanDiagram hOp) ⟶ X.op)
    (qBar : simplicialJoin (decompositionSSet (spanDiagram hOp)) (Δ[0] : SSet.{u}) ⟶ X.op)
    (hqp : prefixInclusion (spanDiagram hOp) ≫ q = opFunctor.map (edgeDiagram f πK))
    (hqBar_inl : simplicialJoinInl _ _ ≫ qBar = q)
    (hqBar_prefix : simplicialJoinBifunctor.map
      (prefixInclusion (spanDiagram hOp) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar =
      oppositeLimitConeDiagram cK.cone)
    (idx : SpanIdx.{u})
    (hObj : ((spanDiagram hOp).obj idx).left = S.op)
    (hHom : ((spanDiagram hOp).obj idx).hom = eqToHom hObj ≫ opFunctor.map φ)
    (hCone : simplicialJoinBifunctor.map (eqToHom hObj.symm ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      coneMap (spanDiagram hOp) idx ≫ q = oppositeLimitConeDiagram cS.cone)
    (e : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      Edge (edgeConeEval f cK.cone cK.base_eq kK hkK) (edgeConeEval f cS.cone cS.base_eq kS hkS))
    (hEval : (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[1] : SSet.{u})
        (SSet.yonedaEquiv.symm e.edge)).val =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (SSet.const (opObjEquiv.symm kS) ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 S.op ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
          (simplicialJoinAssociator S.op (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          simplicialJoinBifunctor.map
            ((simplicialJoinBifunctor.map (eqToHom hObj.symm ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              coneMap (spanDiagram hOp) idx) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar) ≫
        (opFunctorCompOpFunctorIso.app X).hom) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk e = edgeConeResMap f cK.cone cK.base_eq cS.cone cS.base_eq cS.isLimit
      φ hφ kK hkK kS hkS hφk := by
  let F := spanDiagram hOp
  let cMap : simplicialJoin S.op (Δ[0] : SSet.{u}) ⟶ decompositionSSet F :=
    simplicialJoinBifunctor.map (eqToHom hObj.symm ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneMap F idx
  have hcMapInl : simplicialJoinInl S.op (Δ[0] : SSet.{u}) ≫ cMap =
      opFunctor.map φ ≫ prefixInclusion F := by
    dsimp only [cMap]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    have h1 := simplicialRightConeDiagram_coneMap F idx
    dsimp only [simplicialRightConeDiagram] at h1
    rw [h1, hHom, ← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  let ηOp : simplicialJoin S.op (Δ[1] : SSet.{u}) ⟶ X.op :=
    simplicialJoinBifunctor.map (𝟙 S.op ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
      (simplicialJoinAssociator S.op (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
      simplicialJoinBifunctor.map (cMap ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar
  refine homMk_edge_eq_edgeConeResMap f φ hφ cK.cone cK.base_eq cS.cone cS.base_eq cS.isLimit
    kK hkK kS hkS hφk e (dualizeConeEdge ηOp) ?_ ?_ ?_ ?_
  · refine inr_dualizeConeEdge ηOp (edgeDiagram f πS) ?_
    dsimp only [ηOp]
    have hNatInl : simplicialJoinInl (simplicialJoin S.op (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (cMap ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        cMap ≫ simplicialJoinInl (decompositionSSet F) (Δ[0] : SSet.{u}) :=
      simplicialJoinInl_naturality cMap (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      associator_inv_inl, Category.assoc,
      ← Category.assoc (simplicialJoinInl (simplicialJoin S.op (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u})),
      hNatInl, Category.assoc, hqBar_inl, ← Category.assoc, hcMapInl,
      Category.assoc, hqp, ← opFunctor.map_comp]
    congr 1; exact edgeDiagram_precomp f φ hφ
  · rw [face_dualizeConeEdge ηOp 1]
    have hrev1 : (1 : Fin 2).rev = 0 := rfl
    rw [hrev1]
    have h0 : simplicialJoinBifunctor.map (𝟙 S.op ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ ηOp =
        simplicialJoinBifunctor.map (opFunctor.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          oppositeLimitConeDiagram cK.cone := by
      dsimp only [ηOp]
      have hStep1 : simplicialJoinBifunctor.map (𝟙 S.op ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          simplicialJoinBifunctor.map (𝟙 S.op ×ₘ (simplicialJoinStdIso 0 0).inv) =
          simplicialJoinBifunctor.map (𝟙 S.op ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) := by
        rw [← simplicialJoinBifunctor.map_comp]
        congr 1; exact Prod.ext (Category.id_comp _) δ_zero_comp_simplicialJoinStdIso_inv
      have hStep2 : simplicialJoinBifunctor.map (simplicialJoinInl S.op (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (cMap ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          simplicialJoinBifunctor.map (opFunctor.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (prefixInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [← simplicialJoinBifunctor.map_comp, ← simplicialJoinBifunctor.map_comp]
        congr 1; exact Prod.ext hcMapInl rfl
      rw [← Category.assoc, hStep1, ← Category.assoc _ (simplicialJoinAssociator _ _ _).inv,
        associator_inv_mapInr, ← Category.assoc, hStep2, Category.assoc, hqBar_prefix]
    rw [h0]
    exact dualize_precomp_oppositeLimitCone φ cK.cone
  · rw [face_dualizeConeEdge ηOp 0]
    have hrev0 : (0 : Fin 2).rev = 1 := rfl
    rw [hrev0]
    have h1 : simplicialJoinBifunctor.map (𝟙 S.op ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ ηOp =
        oppositeLimitConeDiagram cS.cone := by
      dsimp only [ηOp]
      have hNatInl : simplicialJoinInl (simplicialJoin S.op (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (cMap ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          cMap ≫ simplicialJoinInl (decompositionSSet F) (Δ[0] : SSet.{u}) :=
        simplicialJoinInl_naturality cMap (𝟙 (Δ[0] : SSet.{u}))
      have hStep1 : simplicialJoinBifunctor.map (𝟙 S.op ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          simplicialJoinBifunctor.map (𝟙 S.op ×ₘ (simplicialJoinStdIso 0 0).inv) =
          simplicialJoinBifunctor.map (𝟙 S.op ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) := by
        rw [← simplicialJoinBifunctor.map_comp]
        congr 1; exact Prod.ext (Category.id_comp _) δ_one_comp_simplicialJoinStdIso_inv
      rw [← Category.assoc, hStep1, ← Category.assoc _ (simplicialJoinAssociator _ _ _).inv,
        associator_inv_mapInl, ← Category.assoc (simplicialJoinInl _ _), hNatInl,
        Category.assoc, hqBar_inl]
      exact hCone
    rw [h1]
    exact dualize_oppositeLimitConeDiagram cS.cone
  · rw [eval_dualizeConeEdge ηOp kS, hEval]

set_option maxHeartbeats 800000 in
/-- Helper for `eBot` and `eRight`: dualizing an arrow edge `constOverDiagram L₀.op ArrowIdx ⟶ F`
identifies the corresponding side of `sqSlice` with `edgeConeResMap`. -/
private theorem homMk_side_from_spanEmb {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (f : Edge x y)
    {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (_h : IsPushout u a b j)
    {S : SSet.{u}} {π₀ : L₀ ⟶ (Δ[1] : SSet.{u})} {πS : S ⟶ (Δ[1] : SSet.{u})}
    {πK : K ⟶ (Δ[1] : SSet.{u})}
    (φ : L₀ ⟶ S) (ψ : S ⟶ K) (hπφ : φ ≫ πS = π₀) (hπψ : ψ ≫ πK = πS)
    (c₀ : EdgeLimitCone f π₀) (cS : EdgeLimitCone f πS)
    (k₀ : L₀ _⦋0⦌) (hk₀ : π₀.app (op ⦋0⦌) k₀ = stdSimplex.obj₀Equiv.symm 0)
    (kS : S _⦋0⦌) (hkS : πS.app (op ⦋0⦌) kS = stdSimplex.obj₀Equiv.symm 0)
    (hφk : φ.app (op ⦋0⦌) k₀ = kS)
    (hOp : IsPushout (opFunctor.map u) (opFunctor.map a) (opFunctor.map b) (opFunctor.map j))
    (q : decompositionSSet (spanDiagram hOp) ⟶ X.op)
    (hqp : prefixInclusion (spanDiagram hOp) ≫ q = opFunctor.map (edgeDiagram f πK))
    (arrHom : DiagramHom (constOverDiagram L₀.op ArrowIdx.{u}) (spanDiagram hOp))
    (hBase : arrHom.base = opFunctor.map φ ≫ opFunctor.map ψ)
    (hConeSrc : simplicialJoinBifunctor.map (arrHom.lift .src ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      coneMap (spanDiagram hOp) (arrHom.index.obj .src) ≫ q = oppositeLimitConeDiagram c₀.cone)
    (hConeTgt : simplicialJoinBifunctor.map (arrHom.lift .tgt ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      coneMap (spanDiagram hOp) (arrHom.index.obj .tgt) ≫ q =
      simplicialJoinBifunctor.map (opFunctor.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram cS.cone)
    (e : letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      Edge (edgeConeEval f cS.cone cS.base_eq kS hkS) (edgeConeEval f c₀.cone c₀.base_eq k₀ hk₀))
    (hEval : (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[1] : SSet.{u})
        (SSet.yonedaEquiv.symm e.edge)).val =
      simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (SSet.const (opObjEquiv.symm k₀) ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdOneIsoNerveArrowIdx.hom) ≫
          constOverDiagramJoinHom L₀.op ArrowIdx.{u} ≫ arrHom.map ≫ q) ≫
        (opFunctorCompOpFunctorIso.app X).hom) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk e = edgeConeResMap f cS.cone cS.base_eq c₀.cone c₀.base_eq c₀.isLimit
      φ hπφ kS hkS k₀ hk₀ hφk := by
  let ηOp : simplicialJoin L₀.op (Δ[1] : SSet.{u}) ⟶ X.op :=
    simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdOneIsoNerveArrowIdx.hom) ≫
      constOverDiagramJoinHom L₀.op ArrowIdx.{u} ≫ arrHom.map ≫ q
  refine homMk_edge_eq_edgeConeResMap f φ hπφ cS.cone cS.base_eq c₀.cone c₀.base_eq c₀.isLimit
    kS hkS k₀ hk₀ hφk e (dualizeConeEdge ηOp) ?_ ?_ ?_ ?_
  · refine inr_dualizeConeEdge ηOp (edgeDiagram f π₀) ?_
    dsimp only [ηOp]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      inl_constOverDiagramJoinHom, ← Category.assoc, DiagramHom.prefixInclusion_comp_map,
      Category.assoc, hqp, hBase, ← opFunctor.map_comp, ← opFunctor.map_comp]
    congr 1; exact edgeDiagram_precomp f (φ ≫ ψ) (by rw [Category.assoc, hπψ, hπφ])
  · rw [face_dualizeConeEdge ηOp 1]
    have hrev1 : (1 : Fin 2).rev = 0 := rfl
    rw [hrev1]
    have h0 : simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ ηOp =
        simplicialJoinBifunctor.map (opFunctor.map φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          oppositeLimitConeDiagram cS.cone := by
      dsimp only [ηOp]
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ stdOneIsoNerveArrowIdx.hom =
          SSet.const (nerveEquiv.symm ArrowIdx.tgt) := by
        apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
      have hStep : simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdOneIsoNerveArrowIdx.hom) =
          simplicialJoinBifunctor.map
            (𝟙 L₀.op ×ₘ (SSet.const (nerveEquiv.symm ArrowIdx.tgt) : (Δ[0] : SSet.{u}) ⟶ nerve ArrowIdx.{u})) := by
        rw [← simplicialJoinBifunctor.map_comp]
        congr 1; exact Prod.ext (Category.id_comp _) hδ0
      rw [← Category.assoc, hStep, ← Category.assoc, constOverDiagramJoinHom_vertex,
        ← Category.assoc, coneMap_comp_diagramHom, Category.assoc]
      exact hConeTgt
    rw [h0]
    exact dualize_precomp_oppositeLimitCone φ cS.cone
  · rw [face_dualizeConeEdge ηOp 0]
    have hrev0 : (0 : Fin 2).rev = 1 := rfl
    rw [hrev0]
    have h1 : simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ ηOp =
        oppositeLimitConeDiagram c₀.cone := by
      dsimp only [ηOp]
      have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ stdOneIsoNerveArrowIdx.hom =
          SSet.const (nerveEquiv.symm ArrowIdx.src) := by
        apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
      have hStep : simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdOneIsoNerveArrowIdx.hom) =
          simplicialJoinBifunctor.map
            (𝟙 L₀.op ×ₘ (SSet.const (nerveEquiv.symm ArrowIdx.src) : (Δ[0] : SSet.{u}) ⟶ nerve ArrowIdx.{u})) := by
        rw [← simplicialJoinBifunctor.map_comp]
        congr 1; exact Prod.ext (Category.id_comp _) hδ1
      rw [← Category.assoc, hStep, ← Category.assoc, constOverDiagramJoinHom_vertex,
        ← Category.assoc, coneMap_comp_diagramHom, Category.assoc]
      exact hConeSrc
    rw [h1]
    exact dualize_oppositeLimitConeDiagram c₀.cone
  · rw [eval_dualizeConeEdge ηOp k₀, hEval]

/-- Standalone pointed `DiagramHom` from `constOverDiagram Δ[0] SpanIdx` into `spanDiagram hOp`. -/
private def spanPointDiagramHom
    {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (hOp : IsPushout (opFunctor.map u) (opFunctor.map a) (opFunctor.map b) (opFunctor.map j))
    (k₀ : L₀ _⦋0⦌) (k₁ : K' _⦋0⦌) (k₂ : L _⦋0⦌) (k₃ : K _⦋0⦌)
    (hk₁ : a.app (op ⦋0⦌) k₀ = k₁) (hk₂ : u.app (op ⦋0⦌) k₀ = k₂)
    (hk₃ : j.app (op ⦋0⦌) k₁ = k₃) (hk₃b : b.app (op ⦋0⦌) k₂ = k₃) :
    DiagramHom (constOverDiagram (Δ[0] : SSet.{u}) SpanIdx.{u}) (spanDiagram hOp) where
  base := SSet.const (opObjEquiv.symm k₃)
  index := 𝟭 SpanIdx.{u}
  lift := fun i ↦ match i with
    | .mid => SSet.const (opObjEquiv.symm k₀)
    | .left => SSet.const (opObjEquiv.symm k₁)
    | .right => SSet.const (opObjEquiv.symm k₂)
  lift_hom := fun i ↦ by
    cases i with
    | mid =>
      change SSet.const (opObjEquiv.symm k₀) ≫ (opFunctor.map a ≫ opFunctor.map j) =
        𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₃)
      rw [Category.id_comp, ← stdSimplex_opIso_zero_inv_comp_const, Category.assoc,
        ← opFunctor.map_comp, ← opFunctor.map_comp, SSet.const_comp]
      have h' : (a ≫ j).app (op ⦋0⦌) k₀ = k₃ := by
        change j.app (op ⦋0⦌) (a.app (op ⦋0⦌) k₀) = k₃; rw [hk₁, hk₃]
      rw [h']; exact stdSimplex_opIso_zero_inv_comp_const k₃
    | left =>
      change SSet.const (opObjEquiv.symm k₁) ≫ opFunctor.map j =
        𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₃)
      rw [Category.id_comp, ← stdSimplex_opIso_zero_inv_comp_const, Category.assoc,
        ← opFunctor.map_comp, SSet.const_comp, hk₃]
      exact stdSimplex_opIso_zero_inv_comp_const k₃
    | right =>
      change SSet.const (opObjEquiv.symm k₂) ≫ opFunctor.map b =
        𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₃)
      rw [Category.id_comp, ← stdSimplex_opIso_zero_inv_comp_const, Category.assoc,
        ← opFunctor.map_comp, SSet.const_comp, hk₃b]
      exact stdSimplex_opIso_zero_inv_comp_const k₃
  lift_naturality := fun {i i'} g ↦ by
    cases i <;> cases i'
    · change 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₀) =
        SSet.const (opObjEquiv.symm k₀) ≫ 𝟙 L₀.op; simp
    · change 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₁) =
        SSet.const (opObjEquiv.symm k₀) ≫ opFunctor.map a
      rw [Category.id_comp, ← stdSimplex_opIso_zero_inv_comp_const k₀, Category.assoc,
        ← opFunctor.map_comp, SSet.const_comp, hk₁]
      exact (stdSimplex_opIso_zero_inv_comp_const k₁).symm
    · change 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₂) =
        SSet.const (opObjEquiv.symm k₀) ≫ opFunctor.map u
      rw [Category.id_comp, ← stdSimplex_opIso_zero_inv_comp_const k₀, Category.assoc,
        ← opFunctor.map_comp, SSet.const_comp, hk₂]
      exact (stdSimplex_opIso_zero_inv_comp_const k₂).symm
    · exact absurd g.down.down (by rintro (h | h) <;> cases h)
    · change 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₁) =
        SSet.const (opObjEquiv.symm k₁) ≫ 𝟙 K'.op; simp
    · exact absurd g.down.down (by rintro (h | h) <;> cases h)
    · exact absurd g.down.down (by rintro (h | h) <;> cases h)
    · exact absurd g.down.down (by rintro (h | h) <;> cases h)
    · change 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₂) =
        SSet.const (opObjEquiv.symm k₂) ≫ 𝟙 L.op; simp

/-- Helper: evaluating `horn20RightConeIsoSquare.inv` on the four vertices of `Δ[1] ⊗ Δ[1]`. -/
private theorem horn20_vertex (i j : Fin 2) :
    SSet.yonedaEquiv.symm (squareShapeVertex.{u} i j) ≫ horn20RightConeIsoSquare.inv =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        (SSet.const (nerveEquiv.symm SpanIdx.mid) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        (SSet.const (nerveEquiv.symm SpanIdx.left) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        (SSet.const (nerveEquiv.symm SpanIdx.right) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]
      | ⟨1, _⟩, ⟨1, _⟩ => simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono horn20RightConeIsoSquare.hom).1
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  fin_cases i <;> fin_cases j
  · dsimp only; rw [Category.assoc, Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  · dsimp only; rw [Category.assoc, Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  · dsimp only; rw [Category.assoc, Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl
  · dsimp only; rw [Category.assoc, horn20RightConeIsoSquare_hom_inr]
    apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; rfl

private theorem horn20_edge_01 :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
      horn20RightConeIsoSquare.inv =
      stdOneIsoNerveArrowIdx.hom ≫ nerveMap spanRightEmb ≫ nerveSpanIsoHorn20.hom ≫
        simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono horn20RightConeIsoSquare.hom).1
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₁ <;> rfl

private theorem horn20_edge_10 :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      horn20RightConeIsoSquare.inv =
      stdOneIsoNerveArrowIdx.hom ≫ nerveMap spanLeftEmb ≫ nerveSpanIsoHorn20.hom ≫
        simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono horn20RightConeIsoSquare.hom).1
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
  apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₁ <;> rfl

private theorem horn20_edge_cone (s : SpanIdx.{u})
    (m : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
    (h0m : (m ≫ squareIsoNerve.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      ((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
        nerveSpanIsoHorn20.hom ≫
        simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0] ≫
        horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))
    (h1m : (m ≫ squareIsoNerve.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] ≫
        horn20RightConeIsoSquare.hom ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) :
    m ≫ horn20RightConeIsoSquare.inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
            nerveSpanIsoHorn20.hom) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  have hApp {n : ℕ} (g : (Δ[n] : SSet.{u}) ⟶ nerve SquarePoset.{u}) (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
      g.app (op ⦋0⦌) v = SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ g) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply (cancel_mono horn20RightConeIsoSquare.hom).1
  apply (cancel_mono squareIsoNerve.hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  apply nerve_poset_hom_ext; intro v
  generalize hv : stdSimplex.obj₀Equiv v = idx
  have hv' : v = stdSimplex.obj₀Equiv.symm idx := by rw [← hv, Equiv.symm_apply_apply]
  subst hv'; fin_cases idx <;> dsimp only
  · refine h0m.trans ?_
    have hV0 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have hV0' : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 (Δ[0] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hApp, hApp]; congr 1
    change SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ _ =
      SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ _
    rw [hV0, hV0', Category.id_comp]
    simp only [← Category.assoc]
    rw [δ_one_comp_simplicialJoinStdIso_inv, simplicialJoinInl_naturality]
  · refine h1m.trans ?_
    have hV1 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    have hV0' : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = 𝟙 (Δ[0] : SSet.{u}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    rw [hApp, hApp]; congr 1
    change SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ _ =
      SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ _
    rw [hV1, hV0', Category.id_comp]
    simp only [← Category.assoc]
    rw [δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality, Category.id_comp]

private theorem horn20_edge_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫
      horn20RightConeIsoSquare.inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (((SSet.const (nerveEquiv.symm SpanIdx.left) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
            nerveSpanIsoHorn20.hom) ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
  horn20_edge_cone SpanIdx.left
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})))
    (by rw [horn20RightConeIsoSquare_hom_inl]; apply ComposableArrows.ext₀; rfl)
    (by rw [horn20RightConeIsoSquare_hom_inr]; apply ComposableArrows.ext₀; rfl)

private theorem horn20_edge_right :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      horn20RightConeIsoSquare.inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (((SSet.const (nerveEquiv.symm SpanIdx.right) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
            nerveSpanIsoHorn20.hom) ×ₘ 𝟙 (Δ[0] : SSet.{u})) :=
  horn20_edge_cone SpanIdx.right
    (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))
    (by rw [horn20RightConeIsoSquare_hom_inl]; apply ComposableArrows.ext₀; rfl)
    (by rw [horn20RightConeIsoSquare_hom_inr]; apply ComposableArrows.ext₀; rfl)

private theorem prod_map_comp {C D : Type*} [Category C] [Category D]
    {X₁ Y₁ Z₁ : C} {X₂ Y₂ Z₂ : D}
    (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ×ₘ f₂) ≫ (g₁ ×ₘ g₂) = (f₁ ≫ g₁) ×ₘ (f₂ ≫ g₂) := rfl

set_option maxHeartbeats 600000 in
/-- Standalone vertex evaluation of the dualized span cone `qBar` along `ptHom`. -/
private theorem phiOp_span_eval {X K : SSet.{u}}
    (F : SpanIdx.{u} ⥤ Over K.op)
    (ptHom : DiagramHom (constOverDiagram (Δ[0] : SSet.{u}) SpanIdx.{u}) F)
    (q : decompositionSSet F ⟶ X.op)
    (qBar : simplicialJoin (decompositionSSet F) (Δ[0] : SSet.{u}) ⟶ X.op)
    (hqBar_inl : simplicialJoinInl _ _ ≫ qBar = q)
    (s : SpanIdx.{u}) :
    let baseJoin : simplicialJoin (Δ[0] : SSet.{u}) (nerve SpanIdx.{u}) ⟶ decompositionSSet F :=
      constOverDiagramJoinHom (Δ[0] : SSet.{u}) SpanIdx.{u} ≫ ptHom.map
    let baseJoinHorn : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) ⟶ decompositionSSet F :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      ((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
        nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
      simplicialJoinBifunctor.map (baseJoinHorn ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar =
    simplicialJoinBifunctor.map (ptHom.lift s ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      coneMap F (ptHom.index.obj s) ≫ q := by
  intro baseJoin baseJoinHorn
  have hAssoc : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      ((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
        nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).inv =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
          nerveSpanIsoHorn20.hom)) ≫
      simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u})) Δ[0] := by
    rw [show (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          ((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
            nerveSpanIsoHorn20.hom)) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) from by
          rw [prod_map_comp, Category.id_comp, Category.assoc],
      simplicialJoinBifunctor.map_comp, Category.assoc]
    congr 1; exact associator_inv_mapInl _ _ _
  have hNatInl : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
      simplicialJoinBifunctor.map (baseJoinHorn ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      baseJoinHorn ≫ simplicialJoinInl (decompositionSSet F) (Δ[0] : SSet.{u}) :=
    simplicialJoinInl_naturality baseJoinHorn (𝟙 (Δ[0] : SSet.{u}))
  have hInv : (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      ((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
        nerveSpanIsoHorn20.hom)) ≫
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) =
      𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) := by
    rw [prod_map_comp, Category.id_comp, Category.assoc,
      nerveSpanIsoHorn20.hom_inv_id, Category.comp_id]
  rw [← Category.assoc _ (simplicialJoinAssociator _ _ _).inv, hAssoc, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), hNatInl, Category.assoc, hqBar_inl]
  dsimp only [baseJoinHorn, baseJoin]
  rw [← Category.assoc, ← Category.assoc, ← simplicialJoinBifunctor.map_comp, hInv,
    ← Category.assoc, constOverDiagramJoinHom_vertex, coneMap_comp_diagramHom, Category.assoc]

set_option maxHeartbeats 600000 in
/-- Standalone cone-edge evaluation of `qBar` along `ptHom`, matching the syntactic form in
`homMk_side_from_coneMap`. -/
private theorem cone_edge_eval_eq {X K S : SSet.{u}}
    (F : SpanIdx.{u} ⥤ Over K.op)
    (ptHom : DiagramHom (constOverDiagram (Δ[0] : SSet.{u}) SpanIdx.{u}) F)
    (qBar : simplicialJoin (decompositionSSet F) (Δ[0] : SSet.{u}) ⟶ X.op)
    (s s' : SpanIdx.{u}) (hs' : ptHom.index.obj s = s')
    (hS : (F.obj s').left = S) (v : (Δ[0] : SSet.{u}) ⟶ S)
    (hv : ptHom.lift s ≫ eqToHom (by rw [hs', hS]) = v) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          (((SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
            nerveSpanIsoHorn20.hom) ×ₘ 𝟙 (Δ[0] : SSet.{u})))) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
      simplicialJoinBifunctor.map
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫
          constOverDiagramJoinHom (Δ[0] : SSet.{u}) SpanIdx.{u} ≫ ptHom.map) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) ≫ qBar =
    simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 S ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
      (simplicialJoinAssociator S (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
      simplicialJoinBifunctor.map
        ((simplicialJoinBifunctor.map (eqToHom hS.symm ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          coneMap F s') ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar := by
  subst hs'; subst hS
  rw [eqToHom_refl, Category.comp_id] at hv; subst hv
  let baseJoinHorn : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) ⟶ decompositionSSet F :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫
      constOverDiagramJoinHom (Δ[0] : SSet.{u}) SpanIdx.{u} ≫ ptHom.map
  let ptS : (Δ[0] : SSet.{u}) ⟶ (Λ[2, 0] : SSet.{u}) :=
    (SSet.const (nerveEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫ nerveSpanIsoHorn20.hom
  have hMapId : simplicialJoinBifunctor.map
        (eqToHom (rfl : (F.obj (ptHom.index.obj s)).left = (F.obj (ptHom.index.obj s)).left).symm ×ₘ
          𝟙 (Δ[0] : SSet.{u})) ≫ coneMap F (ptHom.index.obj s) =
      coneMap F (ptHom.index.obj s) := by
    rw [eqToHom_refl,
      show (𝟙 (F.obj (ptHom.index.obj s)).left ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        𝟙 ((F.obj (ptHom.index.obj s)).left, (Δ[0] : SSet.{u})) from rfl,
      CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  have hStepL : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (ptS ×ₘ 𝟙 (Δ[0] : SSet.{u})))) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map (ptS ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
    rw [← simplicialJoinBifunctor.map_comp, prod_map_comp, Category.id_comp]
  have hStepR : simplicialJoinBifunctor.map (ptHom.lift s ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 (F.obj (ptHom.index.obj s)).left ×ₘ (simplicialJoinStdIso 0 0).inv) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
      simplicialJoinBifunctor.map (ptHom.lift s ×ₘ
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
    rw [← simplicialJoinBifunctor.map_comp, ← simplicialJoinBifunctor.map_comp,
      prod_map_comp, prod_map_comp, Category.comp_id, Category.id_comp, Category.id_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 ((Δ[0] : SSet.{u}), (Δ[0] : SSet.{u})) from rfl,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hBaseEq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ptS) ≫ baseJoinHorn =
      simplicialJoinBifunctor.map (ptHom.lift s ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneMap F (ptHom.index.obj s) := by
    dsimp only [baseJoinHorn, ptS]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp, prod_map_comp, Category.id_comp,
      Category.assoc, nerveSpanIsoHorn20.hom_inv_id, Category.comp_id, ← Category.assoc,
      constOverDiagramJoinHom_vertex, coneMap_comp_diagramHom]
  have hMid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinBifunctor.map (ptS ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
        simplicialJoinBifunctor.map (baseJoinHorn ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map (ptHom.lift s ×ₘ
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (simplicialJoinAssociator (F.obj (ptHom.index.obj s)).left (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
        simplicialJoinBifunctor.map (coneMap F (ptHom.index.obj s) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    calc _ = (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          simplicialJoinBifunctor.map
            ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ptS) ≫ baseJoinHorn) ×ₘ
              𝟙 (Δ[0] : SSet.{u})) := by
          rw [← Category.assoc, associator_inv_naturality, Category.assoc,
            ← simplicialJoinBifunctor.map_comp, prod_map_comp, Category.id_comp]
      _ = (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          simplicialJoinBifunctor.map
            ((simplicialJoinBifunctor.map (ptHom.lift s ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              coneMap F (ptHom.index.obj s)) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
          rw [hBaseEq]
      _ = _ := by
          rw [← Category.assoc, associator_inv_naturality (ptHom.lift s)
            (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})), Category.assoc,
            ← simplicialJoinBifunctor.map_comp, prod_map_comp, Category.id_comp]
          rfl
  rw [hMapId]
  calc _ = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinBifunctor.map (ptS ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
        simplicialJoinBifunctor.map (baseJoinHorn ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ qBar := by
        rw [hStepL]; simp only [Category.assoc]; rfl
    _ = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
        (simplicialJoinBifunctor.map (ptHom.lift s ×ₘ
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
        (simplicialJoinAssociator (F.obj (ptHom.index.obj s)).left (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
        simplicialJoinBifunctor.map (coneMap F (ptHom.index.obj s) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ qBar := by
        rw [hMid]
    _ = _ := by
        rw [← Category.assoc, ← Category.assoc, ← hStepR]; simp only [Category.assoc]

set_option maxHeartbeats 600000 in
/-- Standalone arrow-edge evaluation of `qBar` along `ptHom` and an embedding `emb : ArrowIdx ⥤ SpanIdx`. -/
private theorem span_edge_eval_eq {X K L₀ : SSet.{u}}
    (F : SpanIdx.{u} ⥤ Over K.op)
    (ptHom : DiagramHom (constOverDiagram (Δ[0] : SSet.{u}) SpanIdx.{u}) F)
    (emb : ArrowIdx.{u} ⥤ SpanIdx.{u})
    (arrHom : DiagramHom (constOverDiagram L₀.op ArrowIdx.{u}) F)
    (k₀ : L₀ _⦋0⦌)
    (q : decompositionSSet F ⟶ X.op)
    (qBar : simplicialJoin (decompositionSSet F) (Δ[0] : SSet.{u}) ⟶ X.op)
    (hqBar_inl : simplicialJoinInl _ _ ≫ qBar = q)
    (hDiagEq : (ptHom.comp (DiagramHom.mk (F' := constOverDiagram (Δ[0] : SSet.{u}) ArrowIdx.{u})
          (F := constOverDiagram (Δ[0] : SSet.{u}) SpanIdx.{u})
          (𝟙 (Δ[0] : SSet.{u})) emb (fun _ ↦ 𝟙 (Δ[0] : SSet.{u})) (fun _ ↦ by simp) (fun _ ↦ by simp))).map =
      (arrHom.comp (DiagramHom.mk (F' := constOverDiagram (Δ[0] : SSet.{u}) ArrowIdx.{u})
          (F := constOverDiagram L₀.op ArrowIdx.{u})
          (SSet.const (opObjEquiv.symm k₀)) (𝟭 ArrowIdx.{u})
          (fun _ ↦ SSet.const (opObjEquiv.symm k₀)) (fun _ ↦ by simp) (fun _ ↦ by simp))).map) :
    let baseJoin : simplicialJoin (Δ[0] : SSet.{u}) (nerve SpanIdx.{u}) ⟶ decompositionSSet F :=
      constOverDiagramJoinHom (Δ[0] : SSet.{u}) SpanIdx.{u} ≫ ptHom.map
    let baseJoinHorn : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) ⟶ decompositionSSet F :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      (stdOneIsoNerveArrowIdx.hom ≫ nerveMap emb ≫ nerveSpanIsoHorn20.hom ≫
        simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
      simplicialJoinBifunctor.map (baseJoinHorn ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar =
    simplicialJoinBifunctor.map (SSet.const (opObjEquiv.symm k₀) ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdOneIsoNerveArrowIdx.hom) ≫
      constOverDiagramJoinHom L₀.op ArrowIdx.{u} ≫ arrHom.map ≫ q := by
  intro baseJoin baseJoinHorn
  have hAssoc : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      (stdOneIsoNerveArrowIdx.hom ≫ nerveMap emb ≫ nerveSpanIsoHorn20.hom ≫
        simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).inv =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (stdOneIsoNerveArrowIdx.hom ≫ nerveMap emb ≫ nerveSpanIsoHorn20.hom)) ≫
      simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u})) Δ[0] := by
    rw [show (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (stdOneIsoNerveArrowIdx.hom ≫ nerveMap emb ≫ nerveSpanIsoHorn20.hom ≫
          simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0])) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdOneIsoNerveArrowIdx.hom ≫ nerveMap emb ≫ nerveSpanIsoHorn20.hom)) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) from
          Prod.ext (Category.id_comp _).symm (by simp [Category.assoc]),
      simplicialJoinBifunctor.map_comp, Category.assoc]
    congr 1; exact associator_inv_mapInl _ _ _
  have hNatInl : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
      simplicialJoinBifunctor.map (baseJoinHorn ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      baseJoinHorn ≫ simplicialJoinInl (decompositionSSet F) (Δ[0] : SSet.{u}) :=
    simplicialJoinInl_naturality baseJoinHorn (𝟙 (Δ[0] : SSet.{u}))
  have hInv : (𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdOneIsoNerveArrowIdx.hom ≫ nerveMap emb ≫ nerveSpanIsoHorn20.hom)) ≫
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) =
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdOneIsoNerveArrowIdx.hom) ≫
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap emb) := by
    rw [prod_map_comp, prod_map_comp, Category.id_comp, Category.assoc, Category.assoc,
      nerveSpanIsoHorn20.hom_inv_id, Category.comp_id]
  have hSplit1 : (SSet.const (opObjEquiv.symm k₀) ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      (𝟙 L₀.op ×ₘ stdOneIsoNerveArrowIdx.hom) =
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdOneIsoNerveArrowIdx.hom) ≫
      (SSet.const (opObjEquiv.symm k₀) ×ₘ nerveMap (𝟭 ArrowIdx.{u})) := by
    rw [prod_map_comp, prod_map_comp, Category.comp_id, Category.id_comp, Category.id_comp]
    exact congrArg (SSet.const (opObjEquiv.symm k₀) ×ₘ ·) (Category.comp_id _).symm
  have hStep1 : simplicialJoinBifunctor.map (SSet.const (opObjEquiv.symm k₀) ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ stdOneIsoNerveArrowIdx.hom) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdOneIsoNerveArrowIdx.hom) ≫
      simplicialJoinBifunctor.map (SSet.const (opObjEquiv.symm k₀) ×ₘ nerveMap (𝟭 ArrowIdx.{u})) := by
    rw [← simplicialJoinBifunctor.map_comp, ← simplicialJoinBifunctor.map_comp, hSplit1]
  rw [← Category.assoc _ (simplicialJoinAssociator _ _ _).inv, hAssoc, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), hNatInl, Category.assoc, hqBar_inl]
  dsimp only [baseJoinHorn, baseJoin]
  rw [← Category.assoc, ← Category.assoc, ← simplicialJoinBifunctor.map_comp, hInv,
    simplicialJoinBifunctor.map_comp, Category.assoc,
    ← Category.assoc (simplicialJoinBifunctor.map (SSet.const _ ×ₘ _)), hStep1]
  simp only [Category.assoc]
  refine congrArg (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdOneIsoNerveArrowIdx.hom) ≫ ·) ?_
  rw [← Category.assoc _ (constOverDiagramJoinHom _ _),
    constOverDiagramJoinHom_naturality (𝟙 (Δ[0] : SSet.{u})) emb, Category.assoc,
    ← Category.assoc _ ptHom.map, ← DiagramHom.map_comp,
    ← Category.assoc _ (constOverDiagramJoinHom _ _),
    constOverDiagramJoinHom_naturality (SSet.const (opObjEquiv.symm k₀)) (𝟭 ArrowIdx.{u}),
    Category.assoc, ← Category.assoc _ arrHom.map, ← DiagramHom.map_comp, hDiagEq]

private def spanRightDiagramHom
    {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (h : IsPushout u a b j)
    (hOp : IsPushout (opFunctor.map u) (opFunctor.map a) (opFunctor.map b) (opFunctor.map j)) :
    DiagramHom (constOverDiagram L₀.op ArrowIdx.{u}) (spanDiagram hOp) where
  base := opFunctor.map u ≫ opFunctor.map b
  index := spanRightEmb
  lift := fun i ↦ match i with
    | ArrowIdx.src => 𝟙 L₀.op
    | ArrowIdx.tgt => opFunctor.map u
  lift_hom := fun i ↦ by
    cases i
    · change 𝟙 L₀.op ≫ (opFunctor.map a ≫ opFunctor.map j) =
        𝟙 L₀.op ≫ (opFunctor.map u ≫ opFunctor.map b)
      rw [Category.id_comp, Category.id_comp, ← opFunctor.map_comp, ← opFunctor.map_comp, h.w]
    · change opFunctor.map u ≫ opFunctor.map b =
        𝟙 L₀.op ≫ (opFunctor.map u ≫ opFunctor.map b)
      rw [Category.id_comp]
  lift_naturality := fun {i i'} g ↦ by
    cases i <;> cases i'
    · change 𝟙 L₀.op ≫ 𝟙 L₀.op = 𝟙 L₀.op ≫ 𝟙 L₀.op; rfl
    · change 𝟙 L₀.op ≫ opFunctor.map u = 𝟙 L₀.op ≫ opFunctor.map u; rfl
    · exact absurd g.down.down (by decide)
    · change 𝟙 L₀.op ≫ opFunctor.map u = opFunctor.map u ≫ 𝟙 L.op; simp

private def spanLeftDiagramHom
    {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (hOp : IsPushout (opFunctor.map u) (opFunctor.map a) (opFunctor.map b) (opFunctor.map j)) :
    DiagramHom (constOverDiagram L₀.op ArrowIdx.{u}) (spanDiagram hOp) where
  base := opFunctor.map a ≫ opFunctor.map j
  index := spanLeftEmb
  lift := fun i ↦ match i with
    | ArrowIdx.src => 𝟙 L₀.op
    | ArrowIdx.tgt => opFunctor.map a
  lift_hom := fun i ↦ by
    cases i
    · change 𝟙 L₀.op ≫ (opFunctor.map a ≫ opFunctor.map j) =
        𝟙 L₀.op ≫ (opFunctor.map a ≫ opFunctor.map j); rfl
    · change opFunctor.map a ≫ opFunctor.map j =
        𝟙 L₀.op ≫ (opFunctor.map a ≫ opFunctor.map j)
      rw [Category.id_comp]
  lift_naturality := fun {i i'} g ↦ by
    cases i <;> cases i'
    · change 𝟙 L₀.op ≫ 𝟙 L₀.op = 𝟙 L₀.op ≫ 𝟙 L₀.op; rfl
    · change 𝟙 L₀.op ≫ opFunctor.map a = 𝟙 L₀.op ≫ opFunctor.map a; rfl
    · exact absurd g.down.down (by decide)
    · change 𝟙 L₀.op ≫ opFunctor.map a = opFunctor.map a ≫ 𝟙 K'.op; simp

private theorem mLeft_squareOpIso_inv :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ squareOpIso.inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) := by
  apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
  apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i <;> rfl)

private theorem mTop_squareOpIso_inv :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ squareOpIso.inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))) := by
  apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
  apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i <;> rfl)

private theorem mBot_squareOpIso_inv :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ squareOpIso.inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))) := by
  apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
  apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i <;> rfl)

private theorem mRight_squareOpIso_inv :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ squareOpIso.inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) := by
  apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
  apply Prod.ext <;> (apply stdSimplex.ext; intro i; fin_cases i <;> rfl)

set_option maxHeartbeats 2400000 in
/-- Given a pushout square `h : IsPushout u a b j` (`[Mono u]`) of simplicial sets over `Δ[1]`
sharing a basepoint `k₀` over `0 ∈ Δ[1]`, and `EdgeLimitCone`s `c₀, c₁, c₂, c₃` for the four
corners over an edge `f : Edge x y` in a quasicategory `X` with pullbacks, there is a pullback
square `sq : Δ[1] ⊗ Δ[1] ⟶ pointSlice X x` whose corners are the evaluated vertices and whose four
sides represent the canonical restriction morphisms `edgeConeResMap` in `ho(pointSlice X x)`. -/
theorem exists_isPullbackSquare_edgeConeEval_of_isPushout
    {X : SSet.{u}} [X.Quasicategory] (hCart : IsCartesianFibration (arrowEndpoint X 1))
    {x y : X _⦋0⦌} (f : Edge x y)
    {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}
    (h : IsPushout u a b j) [Mono u]
    {π₀ : L₀ ⟶ (Δ[1] : SSet.{u})} {π₁ : K' ⟶ (Δ[1] : SSet.{u})}
    {π₂ : L ⟶ (Δ[1] : SSet.{u})} {π₃ : K ⟶ (Δ[1] : SSet.{u})}
    (hπa : a ≫ π₁ = π₀) (hπu : u ≫ π₂ = π₀) (hπj : j ≫ π₃ = π₁) (hπb : b ≫ π₃ = π₂)
    (k₀ : L₀ _⦋0⦌) (hk₀ : π₀.app (op ⦋0⦌) k₀ = stdSimplex.obj₀Equiv.symm 0)
    (c₀ : EdgeLimitCone f π₀) (c₁ : EdgeLimitCone f π₁)
    (c₂ : EdgeLimitCone f π₂) (c₃ : EdgeLimitCone f π₃) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let k₁ : K' _⦋0⦌ := a.app (op ⦋0⦌) k₀
    let k₂ : L _⦋0⦌ := u.app (op ⦋0⦌) k₀
    let k₃ : K _⦋0⦌ := j.app (op ⦋0⦌) k₁
    have hk₁ : π₁.app (op ⦋0⦌) k₁ = stdSimplex.obj₀Equiv.symm 0 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hπa (op ⦋0⦌)) k₀).trans hk₀
    have hk₂ : π₂.app (op ⦋0⦌) k₂ = stdSimplex.obj₀Equiv.symm 0 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hπu (op ⦋0⦌)) k₀).trans hk₀
    have hk₃ : π₃.app (op ⦋0⦌) k₃ = stdSimplex.obj₀Equiv.symm 0 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hπj (op ⦋0⦌)) k₁).trans hk₁
    have hk₃b : b.app (op ⦋0⦌) k₂ = k₃ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h.w (op ⦋0⦌)) k₀
    ∃ (sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶
        simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (eLeft : Edge (edgeConeEval f c₃.cone c₃.base_eq k₃ hk₃)
        (edgeConeEval f c₂.cone c₂.base_eq k₂ hk₂))
      (eTop : Edge (edgeConeEval f c₃.cone c₃.base_eq k₃ hk₃)
        (edgeConeEval f c₁.cone c₁.base_eq k₁ hk₁))
      (eBot : Edge (edgeConeEval f c₂.cone c₂.base_eq k₂ hk₂)
        (edgeConeEval f c₀.cone c₀.base_eq k₀ hk₀))
      (eRight : Edge (edgeConeEval f c₁.cone c₁.base_eq k₁ hk₁)
        (edgeConeEval f c₀.cone c₀.base_eq k₀ hk₀)),
      IsPullbackSquare sq ∧
      IsSquareWithSides sq eLeft eTop eBot eRight ∧
      homMk eLeft = edgeConeResMap f c₃.cone c₃.base_eq c₂.cone c₂.base_eq c₂.isLimit
        b hπb k₃ hk₃ k₂ hk₂ hk₃b ∧
      homMk eTop = edgeConeResMap f c₃.cone c₃.base_eq c₁.cone c₁.base_eq c₁.isLimit
        j hπj k₃ hk₃ k₁ hk₁ rfl ∧
      homMk eBot = edgeConeResMap f c₂.cone c₂.base_eq c₀.cone c₀.base_eq c₀.isLimit
        u hπu k₂ hk₂ k₀ hk₀ rfl ∧
      homMk eRight = edgeConeResMap f c₁.cone c₁.base_eq c₀.cone c₀.base_eq c₀.isLimit
        a hπa k₁ hk₁ k₀ hk₀ rfl := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let k₁ : K' _⦋0⦌ := a.app (op ⦋0⦌) k₀
  let k₂ : L _⦋0⦌ := u.app (op ⦋0⦌) k₀
  let k₃ : K _⦋0⦌ := j.app (op ⦋0⦌) k₁
  have hk₁ : π₁.app (op ⦋0⦌) k₁ = stdSimplex.obj₀Equiv.symm 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hπa (op ⦋0⦌)) k₀).trans hk₀
  have hk₂ : π₂.app (op ⦋0⦌) k₂ = stdSimplex.obj₀Equiv.symm 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hπu (op ⦋0⦌)) k₀).trans hk₀
  have hk₃ : π₃.app (op ⦋0⦌) k₃ = stdSimplex.obj₀Equiv.symm 0 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hπj (op ⦋0⦌)) k₁).trans hk₁
  have hk₃b : b.app (op ⦋0⦌) k₂ = k₃ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h.w (op ⦋0⦌)) k₀
  -- Step 1: Dualize the pushout `h` and the four limit cones into `X.op`.
  let : X.op.Quasicategory := quasicategory_op
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  have hOp : IsPushout (opFunctor.map u) (opFunctor.map a) (opFunctor.map b) (opFunctor.map j) :=
    h.map opFunctor
  have : Mono (opFunctor.map u) := inferInstance
  let pOp : K.op ⟶ X.op := opFunctor.map (edgeDiagram f π₃)
  let q₀Op : simplicialRightCone L₀.op ⟶ X.op := oppositeLimitConeDiagram c₀.cone
  let q₁Op : simplicialRightCone K'.op ⟶ X.op := oppositeLimitConeDiagram c₁.cone
  let q₂Op : simplicialRightCone L.op ⟶ X.op := oppositeLimitConeDiagram c₂.cone
  let q₃Op : simplicialRightCone K.op ⟶ X.op := oppositeLimitConeDiagram c₃.cone
  have hc₀Op : IsColimitDiagram q₀Op := (isLimitDiagram_iff_isColimitDiagram_opposite c₀.cone).1 c₀.isLimit
  have hc₁Op : IsColimitDiagram q₁Op := (isLimitDiagram_iff_isColimitDiagram_opposite c₁.cone).1 c₁.isLimit
  have hc₂Op : IsColimitDiagram q₂Op := (isLimitDiagram_iff_isColimitDiagram_opposite c₂.cone).1 c₂.isLimit
  have hc₃Op : IsColimitDiagram q₃Op := (isLimitDiagram_iff_isColimitDiagram_opposite c₃.cone).1 c₃.isLimit
  have hOppBase {S : SSet.{u}} {π : S ⟶ (Δ[1] : SSet.{u})} (c : EdgeLimitCone f π) :
      simplicialRightConeDiagram.app S.op ≫ oppositeLimitConeDiagram c.cone =
        opFunctor.map (edgeDiagram f π) := by
    dsimp only [oppositeLimitConeDiagram, simplicialRightConeDiagram, simplicialLeftConeOpIso]
    rw [← Category.assoc]
    have hInl : simplicialJoinInl S.op (Δ[0] : SSet.{u}) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) S ≪≫
          simplicialJoinBifunctor.mapIso ((Iso.refl S.op).prod (stdSimplex.opIso ⦋0⦌))).inv =
        opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) S) := by
      rw [Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv,
        ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
        simplicialJoinOpIso_inv_inl]
    rw [hInl, ← opFunctor.map_comp, c.base_eq]
  have hq₀Base : simplicialRightConeDiagram.app L₀.op ≫ q₀Op =
      (opFunctor.map a ≫ opFunctor.map j) ≫ pOp := by
    rw [hOppBase c₀, ← opFunctor.map_comp, ← opFunctor.map_comp]
    congr 1; exact (edgeDiagram_precomp f (a ≫ j) (by rw [Category.assoc, hπj, hπa])).symm
  have hq₁Base : simplicialRightConeDiagram.app K'.op ≫ q₁Op = opFunctor.map j ≫ pOp := by
    rw [hOppBase c₁, ← opFunctor.map_comp]
    congr 1; exact (edgeDiagram_precomp f j hπj).symm
  have hq₂Base : simplicialRightConeDiagram.app L.op ≫ q₂Op = opFunctor.map b ≫ pOp := by
    rw [hOppBase c₂, ← opFunctor.map_comp]
    congr 1; exact (edgeDiagram_precomp f b hπb).symm
  have hq₃Base : simplicialRightConeDiagram.app K.op ≫ q₃Op = pOp := hOppBase c₃
  -- Step 2: Apply HTT Proposition 4.4.2.2 in `X.op`.
  obtain ⟨⟨q, hqp, hqm, hql, hqr⟩, htriv⟩ :=
    exists_spanDecomposition_extension_and_trivialKanFibrations hOp pOp
      q₀Op hq₀Base hc₀Op q₁Op hq₁Base hc₁Op q₂Op hq₂Base hc₂Op
  obtain ⟨htrivP, -⟩ := htriv q hqp hqm hql hqr
  let c₃Vert : (simplicialUndercategory pOp) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv pOp).symm ⟨q₃Op, hq₃Base⟩
  have hLift : ∃ c : (simplicialUndercategory q) _⦋0⦌,
      (simplicialUndercategoryChange (r := pOp) q (prefixInclusion (spanDiagram hOp)) (𝟙 X.op)
        (by rw [Category.comp_id, hqp])).app (op ⦋0⦌) c = c₃Vert := by
    have hSurj : (MorphismProperty.monomorphisms SSet.{u}).rlp _ :=
      trivialKanFibrations_eq_rlp_monomorphisms ▸ htrivP
    have hMono : Mono (boundary 0 : SSet.Subcomplex (Δ[0] : SSet.{u})).ι := inferInstance
    let hInit : IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]; exact Subcomplex.isInitialBot
    have hSq : CommSq (hInit.to _) (boundary 0 : SSet.Subcomplex (Δ[0] : SSet.{u})).ι
        (simplicialUndercategoryChange (r := pOp) q (prefixInclusion (spanDiagram hOp)) (𝟙 X.op)
          (by rw [Category.comp_id, hqp]))
        (SSet.yonedaEquiv.symm c₃Vert) :=
      ⟨hInit.hom_ext _ _⟩
    have : HasLiftingProperty (boundary 0 : SSet.Subcomplex (Δ[0] : SSet.{u})).ι
        (simplicialUndercategoryChange (r := pOp) q (prefixInclusion (spanDiagram hOp)) (𝟙 X.op)
          (by rw [Category.comp_id, hqp])) :=
      hSurj _ hMono
    exact ⟨SSet.yonedaEquiv hSq.lift,
      by rw [← SSet.yonedaEquiv_comp, hSq.fac_right, Equiv.apply_symm_apply]⟩
  obtain ⟨cQ, hcQ⟩ := hLift
  let F := spanDiagram hOp
  let qBar : simplicialJoin (decompositionSSet F) (Δ[0] : SSet.{u}) ⟶ X.op :=
    (simplicialUndercategoryVertexEquiv q cQ).val
  have hqBar_inl : simplicialJoinInl _ _ ≫ qBar = q :=
    (simplicialUndercategoryVertexEquiv q cQ).property
  have hqBar_prefix : simplicialJoinBifunctor.map
      (prefixInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar = q₃Op := by
    have h1 := congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv pOp v).val) hcQ
    simpa only [c₃Vert, Equiv.apply_symm_apply, simplicialUndercategoryVertexEquiv_change,
      Category.comp_id, joinMapLeft_eq] using h1
  let sqOp : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X.op :=
    horn20RightConeIsoSquare.inv ≫
      simplicialJoinBifunctor.map (spanHornInclusion hOp ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar
  have hPushOp : IsPushoutSquare sqOp := by
    rw [IsPushoutSquare]; dsimp only [sqOp]
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hColim3 : IsInfinityColimit pOp c₃Vert := by
      rw [isInfinityColimit_iff_isColimitDiagram]
      simpa only [c₃Vert, Equiv.apply_symm_apply] using hc₃Op
    have hColimS := (isInfinityColimit_iff_isPushout_of_spanDecomposition hOp pOp q hqp
      (hqm.symm ▸ hc₀Op) (hql.symm ▸ hc₁Op) (hqr.symm ▸ hc₂Op) cQ).1 (hcQ.symm ▸ hColim3)
    rw [isInfinityColimit_iff_isColimitDiagram] at hColimS
    simpa only [simplicialUndercategoryVertexEquiv_change, Category.comp_id,
      joinMapLeft_eq] using hColimS
  -- Step 3: Build the pointed `DiagramHom` from `constOverDiagram Δ[0] SpanIdx` into `F`.
  let ptHom : DiagramHom (constOverDiagram (Δ[0] : SSet.{u}) SpanIdx.{u}) F :=
    spanPointDiagramHom hOp k₀ k₁ k₂ k₃ rfl rfl rfl hk₃b
  let baseJoin : simplicialJoin (Δ[0] : SSet.{u}) (nerve SpanIdx.{u}) ⟶ decompositionSSet F :=
    constOverDiagramJoinHom (Δ[0] : SSet.{u}) SpanIdx.{u} ≫ ptHom.map
  have hBaseInl : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SpanIdx.{u}) ≫ baseJoin =
      SSet.const (opObjEquiv.symm k₃) ≫ prefixInclusion F := by
    dsimp only [baseJoin]
    rw [← Category.assoc, inl_constOverDiagramJoinHom, DiagramHom.prefixInclusion_comp_map]
    rfl
  have hBaseInr : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SpanIdx.{u}) ≫ baseJoin =
      nerveInclusion F := by
    dsimp only [baseJoin]
    rw [← Category.assoc, inr_constOverDiagramJoinHom, DiagramHom.nerveInclusion_comp_map]
    exact Category.id_comp _
  let baseJoinHorn : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) ⟶ decompositionSSet F :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin
  let ΦOp : simplicialJoin (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ X.op :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) ≫
      (simplicialJoinAssociator (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
      simplicialJoinBifunctor.map (baseJoinHorn ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar
  have hΦOp_inr : simplicialJoinInr (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ ΦOp = sqOp := by
    dsimp only [ΦOp, baseJoinHorn, sqOp, spanHornInclusion]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    congr 1
    rw [← Category.assoc, associator_inv_inr, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    have hR : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin =
        nerveSpanIsoHorn20.inv ≫ nerveInclusion F := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hBaseInr]
    rw [show (simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin) ×ₘ
        𝟙 (Δ[0] : SSet.{u})) =
      (nerveSpanIsoHorn20.inv ≫ nerveInclusion F) ×ₘ 𝟙 (Δ[0] : SSet.{u}) from
      Prod.ext hR (Category.comp_id _)]
  have hΦOp_inl : simplicialJoinInl (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ≫ ΦOp =
      SSet.const (opObjEquiv.symm x) := by
    dsimp only [ΦOp, baseJoinHorn]
    have hNatInl : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u})) (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map
          ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin) ×ₘ
            𝟙 (Δ[0] : SSet.{u})) =
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin) ≫
          simplicialJoinInl (decompositionSSet F) (Δ[0] : SSet.{u}) :=
      simplicialJoinInl_naturality _ (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      associator_inv_inl, Category.assoc,
      ← Category.assoc (simplicialJoinInl (simplicialJoin _ _) _), hNatInl,
      Category.assoc, hqBar_inl, ← Category.assoc, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp, hBaseInl, Category.assoc, hqp]
    dsimp only [pOp]
    rw [← stdSimplex_opIso_zero_inv_comp_const, Category.assoc, ← opFunctor.map_comp,
      SSet.const_comp]
    have hx : (edgeDiagram f π₃).app (op ⦋0⦌) k₃ = x := by
      dsimp only [edgeDiagram]
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hk₃]
      have h0 := congrArg SSet.yonedaEquiv f.δ_one_yonedaEquiv_symm
      rwa [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at h0
    rw [hx, stdSimplex_opIso_zero_inv_comp_const]
  -- Dualize `ΦOp` to `Φ : (Δ[1] ⊗ Δ[1]) ★ Δ[0] ⟶ X` and form `sqSlice`.
  let Φ : simplicialJoin ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (Δ[0] : SSet.{u}) ⟶ X :=
    simplicialJoinBifunctor.map (squareOpIso.inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])).inv ≫
      opFunctor.map ΦOp ≫ (opFunctorCompOpFunctorIso.app X).hom
  have hΦ_inr : simplicialJoinInr ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (Δ[0] : SSet.{u}) ≫ Φ =
      SSet.const x := by
    dsimp only [Φ]
    have hInr : simplicialJoinInr (((Δ[1] : SSet.{u}) ⊗ Δ[1]).op) (Δ[0] : SSet.{u}).op ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])).inv =
        opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])) :=
      simplicialJoinOpIso_inv_inr (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])
    have hComp : opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])) ≫
        opFunctor.map ΦOp = opFunctor.map (SSet.const (opObjEquiv.symm x)) := by
      rw [← opFunctor.map_comp, hΦOp_inl]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _), hInr,
      ← Category.assoc (opFunctor.map _), hComp]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro z; rfl
  let sqSlice : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶
      simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
    (simplicialOvercategoryHomEquiv (SSet.const x) ((Δ[1] : SSet.{u}) ⊗ Δ[1])).symm ⟨Φ, hΦ_inr⟩
  have hSqVal : (simplicialOvercategoryHomEquiv (SSet.const x) ((Δ[1] : SSet.{u}) ⊗ Δ[1]) sqSlice).val = Φ :=
    congrArg Subtype.val ((simplicialOvercategoryHomEquiv _ _).apply_symm_apply ⟨Φ, hΦ_inr⟩)
  have hSqProj : sqSlice ≫ simplicialOvercategoryProjection (SSet.const x) =
      simplicialJoinInl ((Δ[1] : SSet.{u}) ⊗ Δ[1]) (Δ[0] : SSet.{u}) ≫ Φ := by
    rw [simplicialOvercategoryProjection_homEquiv, hSqVal]
  have hSqOp : squareOpIso.inv ≫ opFunctor.map (sqSlice ≫ simplicialOvercategoryProjection (SSet.const x)) =
      sqOp := by
    rw [hSqProj]; dsimp only [Φ]
    have hInl : simplicialJoinInl (((Δ[1] : SSet.{u}) ⊗ Δ[1]).op) (Δ[0] : SSet.{u}).op ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])).inv =
        opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])) :=
      simplicialJoinOpIso_inv_inl (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])
    have hComp : opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])) ≫
        opFunctor.map ΦOp = opFunctor.map sqOp := by
      rw [← opFunctor.map_comp, hΦOp_inr]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      ← Category.assoc (simplicialJoinInl _ _), hInl,
      ← Category.assoc (opFunctor.map _), hComp]
    have hOpX : opFunctor.map (opFunctorCompOpFunctorIso.app X).hom =
        (opFunctorCompOpFunctorIso.app X.op).hom := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro z; rfl
    have hNatSq : opFunctor.map (opFunctor.map sqOp) ≫ (opFunctorCompOpFunctorIso.app X.op).hom =
        (opFunctorCompOpFunctorIso.app ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom ≫ sqOp :=
      (opFunctorCompOpFunctorIso).hom.naturality sqOp
    calc squareOpIso.inv ≫
          opFunctor.map (squareOpIso.inv ≫ opFunctor.map sqOp ≫
            (opFunctorCompOpFunctorIso.app X).hom)
        = squareOpIso.inv ≫ opFunctor.map squareOpIso.inv ≫
            (opFunctor.map (opFunctor.map sqOp) ≫ (opFunctorCompOpFunctorIso.app X.op).hom) := by
          rw [opFunctor.map_comp, opFunctor.map_comp, hOpX]
      _ = (squareOpIso.inv ≫ opFunctor.map squareOpIso.inv ≫
            (opFunctorCompOpFunctorIso.app ((Δ[1] : SSet.{u}) ⊗ Δ[1])).hom) ≫ sqOp := by
          rw [hNatSq]; simp only [Category.assoc]
      _ = sqOp := by rw [squareOpIso_inv_comp_op_squareOpIso_inv, Category.id_comp]
  have hPbProj : IsPullbackSquare (sqSlice ≫ simplicialOvercategoryProjection (SSet.const x)) :=
    (isPullbackSquare_iff_isPushoutSquare_op _).2 (hSqOp.symm ▸ hPushOp)
  have hPbSlice : IsPullbackSquare sqSlice :=
    ((isRightFibration_simplicialOvercategoryProjection _).isPullbackSquare_comp_iff hCart
      sqSlice).1 hPbProj
  -- Step 4: Dual vertex/edge helpers and `horn20RightConeIsoSquare` evaluations.
  have hSideDual {m mOp : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
      (hm : m ≫ squareOpIso.inv = (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map mOp) :
      (simplicialOvercategoryHomEquiv (SSet.const x) (Δ[1] : SSet.{u}) (m ≫ sqSlice)).val =
        simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
          (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
          opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ mOp) ≫ ΦOp) ≫
          (opFunctorCompOpFunctorIso.app X).hom := by
    rw [simplicialOvercategoryHomEquiv_naturality, hSqVal]
    dsimp only [Φ]
    have hSplit : (m ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (squareOpIso.inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) =
        ((stdSimplex.opIso ⦋1⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (opFunctor.map mOp ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) :=
      Prod.ext hm (by simp)
    have hNat : simplicialJoinBifunctor.map (opFunctor.map mOp ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])).inv =
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫
          opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ mOp)) := by
      simpa only [opFunctor.map_id] using
        simplicialJoinOpIso_inv_naturality (𝟙 (Δ[0] : SSet.{u})) mOp
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp, hSplit,
      simplicialJoinBifunctor.map_comp, Category.assoc,
      ← Category.assoc _ (simplicialJoinOpIso _ _).inv, hNat, Category.assoc,
      ← Category.assoc (opFunctor.map _), ← opFunctor.map_comp]
  have hVertDual (i j : Fin 2) :
      (simplicialOvercategoryVertexEquiv (SSet.const x)
          (sqSlice.app (op ⦋0⦌) (squareShapeVertex i j))).val =
        simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
          (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          opFunctor.map (simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm (squareShapeVertex i.rev j.rev)) ≫ ΦOp) ≫
          (opFunctorCompOpFunctorIso.app X).hom := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_naturality, hSqVal]
    dsimp only [Φ]
    have hv : SSet.yonedaEquiv.symm (squareShapeVertex i j) ≫ squareOpIso.inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (SSet.yonedaEquiv.symm (squareShapeVertex i.rev j.rev)) := by
      apply SSet.yonedaEquiv.injective; apply opObjEquiv.injective
      apply Prod.ext <;> (apply stdSimplex.obj₀Equiv.injective; fin_cases i <;> fin_cases j <;> rfl)
    have hSplit : (SSet.yonedaEquiv.symm (squareShapeVertex i j) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (squareOpIso.inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) =
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (opFunctor.map (SSet.yonedaEquiv.symm (squareShapeVertex i.rev j.rev)) ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) :=
      Prod.ext hv (by simp)
    have hNat : simplicialJoinBifunctor.map
        (opFunctor.map (SSet.yonedaEquiv.symm (squareShapeVertex i.rev j.rev)) ×ₘ 𝟙 (Δ[0] : SSet.{u}).op) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) ((Δ[1] : SSet.{u}) ⊗ Δ[1])).inv =
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          opFunctor.map (simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm (squareShapeVertex i.rev j.rev))) := by
      simpa only [opFunctor.map_id] using
        simplicialJoinOpIso_inv_naturality (𝟙 (Δ[0] : SSet.{u}))
          (SSet.yonedaEquiv.symm (squareShapeVertex i.rev j.rev))
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp, hSplit,
      simplicialJoinBifunctor.map_comp, Category.assoc,
      ← Category.assoc _ (simplicialJoinOpIso _ _).inv, hNat, Category.assoc,
      ← Category.assoc (opFunctor.map _), ← opFunctor.map_comp]
  have hEvalDual {S : SSet.{u}} {π : S ⟶ (Δ[1] : SSet.{u})} (c : EdgeLimitCone f π)
      (v : S _⦋0⦌) (hv : π.app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 0) :
      (simplicialOvercategoryVertexEquiv (SSet.const x) (edgeConeEval f c.cone c.base_eq v hv)).val =
        simplicialJoinBifunctor.map ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
          (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          opFunctor.map (simplicialJoinBifunctor.map
            (SSet.const (opObjEquiv.symm v) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            oppositeLimitConeDiagram c.cone) ≫
          (opFunctorCompOpFunctorIso.app X).hom := by
    rw [edgeConeEval, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    dsimp only
    conv_lhs => rw [← dualize_oppositeLimitConeDiagram c.cone]
    have hv' : SSet.const v ≫ (opFunctorCompOpFunctorIso.app S).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const (opObjEquiv.symm v)) := by
      have h0 : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.opIso.{u} ⦋0⦌).inv =
          (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).inv := by
        apply (cancel_mono (opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).hom).1
        rw [Iso.inv_hom_id]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
      rw [← stdSimplex_opIso_zero_inv_comp_const v, opFunctor.map_comp, ← Category.assoc, h0]
      exact ((opFunctorCompOpFunctorIso).inv.naturality (SSet.const v)).symm
    have hSplit : (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) ≫
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (opFunctorCompOpFunctorIso.app S).inv) =
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
        (𝟙 (Δ[0] : SSet.{u}).op ×ₘ opFunctor.map (SSet.const (opObjEquiv.symm v))) :=
      Prod.ext (by simp) hv'
    have hNat : simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}).op ×ₘ opFunctor.map (SSet.const (opObjEquiv.symm v))) ≫
        (simplicialJoinOpIso S.op (Δ[0] : SSet.{u})).inv =
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          opFunctor.map (simplicialJoinBifunctor.map
            (SSet.const (opObjEquiv.symm v) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
      simpa only [opFunctor.map_id] using
        simplicialJoinOpIso_inv_naturality (SSet.const (opObjEquiv.symm v)) (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp, hSplit, simplicialJoinBifunctor.map_comp, Category.assoc,
      ← Category.assoc _ (simplicialJoinOpIso _ _).inv, hNat, opFunctor.map_comp]
    simp only [Category.assoc]
  -- Identify the 4 corners of `sqSlice`:
  have hrev0 : (0 : Fin 2).rev = 1 := rfl
  have hrev1 : (1 : Fin 2).rev = 0 := rfl
  have hCorner00 : sqSlice.app (op ⦋0⦌) (squareShapeVertex 0 0) =
      edgeConeEval f c₃.cone c₃.base_eq k₃ hk₃ := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [hVertDual 0 0, hEvalDual c₃ k₃ hk₃, hrev0]
    congr 2; dsimp only [ΦOp, baseJoinHorn]
    have hInlStep : (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        ((simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) =
        (SSet.const (opObjEquiv.symm k₃) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (prefixInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
      refine Prod.ext ?_ rfl
      change simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 0] : SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveSpanIsoHorn20.inv) ≫ baseJoin =
        SSet.const (opObjEquiv.symm k₃) ≫ prefixInclusion F
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, hBaseInl]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm (squareShapeVertex 1 1)) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr (Λ[2, 0] : SSet.{u}) Δ[0] from
        Prod.ext (Category.id_comp _) (horn20_vertex 1 1),
      ← Category.assoc _ (simplicialJoinAssociator _ _ _).inv, associator_inv_mapInr,
      ← Category.assoc, ← simplicialJoinBifunctor.map_comp, hInlStep,
      simplicialJoinBifunctor.map_comp, Category.assoc, hqBar_prefix]
  have hCorner10 : sqSlice.app (op ⦋0⦌) (squareShapeVertex 1 0) =
      edgeConeEval f c₂.cone c₂.base_eq k₂ hk₂ := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [hVertDual 1 0, hEvalDual c₂ k₂ hk₂, hrev1, hrev0]
    refine congrArg (fun t ↦ _ ≫ _ ≫ opFunctor.map t ≫ _) ?_
    dsimp only [ΦOp]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm (squareShapeVertex 0 1)) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ ((SSet.const (nerveEquiv.symm SpanIdx.right) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) from
        Prod.ext (Category.id_comp _) (horn20_vertex 0 1),
      phiOp_span_eval F ptHom q qBar hqBar_inl .right]
    exact congrArg (simplicialJoinBifunctor.map (SSet.const (opObjEquiv.symm k₂) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ·) hqr
  have hCorner01 : sqSlice.app (op ⦋0⦌) (squareShapeVertex 0 1) =
      edgeConeEval f c₁.cone c₁.base_eq k₁ hk₁ := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [hVertDual 0 1, hEvalDual c₁ k₁ hk₁, hrev0, hrev1]
    refine congrArg (fun t ↦ _ ≫ _ ≫ opFunctor.map t ≫ _) ?_
    dsimp only [ΦOp]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm (squareShapeVertex 1 0)) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ ((SSet.const (nerveEquiv.symm SpanIdx.left) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) from
        Prod.ext (Category.id_comp _) (horn20_vertex 1 0),
      phiOp_span_eval F ptHom q qBar hqBar_inl .left]
    exact congrArg (simplicialJoinBifunctor.map (SSet.const (opObjEquiv.symm k₁) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ·) hql
  have hCorner11 : sqSlice.app (op ⦋0⦌) (squareShapeVertex 1 1) =
      edgeConeEval f c₀.cone c₀.base_eq k₀ hk₀ := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [hVertDual 1 1, hEvalDual c₀ k₀ hk₀, hrev1]
    refine congrArg (fun t ↦ _ ≫ _ ≫ opFunctor.map t ≫ _) ?_
    dsimp only [ΦOp]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm (squareShapeVertex 0 0)) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ ((SSet.const (nerveEquiv.symm SpanIdx.mid) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) from
        Prod.ext (Category.id_comp _) (horn20_vertex 0 0),
      phiOp_span_eval F ptHom q qBar hqBar_inl .mid]
    exact congrArg (simplicialJoinBifunctor.map (SSet.const (opObjEquiv.symm k₀) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ·) hqm
  let hSrcTgt {a b : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌}
      (m : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (ha : (m ≫ sqSlice).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a)
      (hb : (m ≫ sqSlice).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b) :
      Edge a b :=
    ⟨SSet.yonedaEquiv (m ≫ sqSlice),
     by
       change (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).δ 1
         (SSet.yonedaEquiv (m ≫ sqSlice)) = a
       rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
         SSet.yonedaEquiv_const]
       exact ha,
     by
       change (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).δ 0
         (SSet.yonedaEquiv (m ≫ sqSlice)) = b
       rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
         SSet.yonedaEquiv_const]
       exact hb⟩
  let mLeft : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  let mTop : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))
  let mBot : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))
  let mRight : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  let eLeft : Edge (edgeConeEval f c₃.cone c₃.base_eq k₃ hk₃) (edgeConeEval f c₂.cone c₂.base_eq k₂ hk₂) :=
    hSrcTgt mLeft
      (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; exact hCorner00)
      (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; exact hCorner10)
  let eTop : Edge (edgeConeEval f c₃.cone c₃.base_eq k₃ hk₃) (edgeConeEval f c₁.cone c₁.base_eq k₁ hk₁) :=
    hSrcTgt mTop
      (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; exact hCorner00)
      (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; exact hCorner01)
  let eBot : Edge (edgeConeEval f c₂.cone c₂.base_eq k₂ hk₂) (edgeConeEval f c₀.cone c₀.base_eq k₀ hk₀) :=
    hSrcTgt mBot
      (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; exact hCorner10)
      (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; exact hCorner11)
  let eRight : Edge (edgeConeEval f c₁.cone c₁.base_eq k₁ hk₁) (edgeConeEval f c₀.cone c₀.base_eq k₀ hk₀) :=
    hSrcTgt mRight
      (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; exact hCorner01)
      (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply]; exact hCorner11)
  have hSqSides : IsSquareWithSides sqSlice eLeft eTop eBot eRight :=
    { left := by change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (mLeft ≫ sqSlice)) = _; rw [Equiv.symm_apply_apply]
      top := by change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (mTop ≫ sqSlice)) = _; rw [Equiv.symm_apply_apply]
      bottom := by change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (mBot ≫ sqSlice)) = _; rw [Equiv.symm_apply_apply]
      right := by change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (mRight ≫ sqSlice)) = _; rw [Equiv.symm_apply_apply] }
  refine ⟨sqSlice, eLeft, eTop, eBot, eRight, hPbSlice, hSqSides, ?_, ?_, ?_, ?_⟩
  · -- `eLeft`
    refine homMk_side_from_coneMap f h b hπb c₂ c₃ k₂ hk₂ k₃ hk₃ hk₃b hOp q qBar hqp
      hqBar_inl hqBar_prefix .right rfl (by simp [spanDiagram])
      (by
        rw [eqToHom_refl,
          show (𝟙 L.op ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 (L.op, (Δ[0] : SSet.{u})) from rfl,
          CategoryTheory.Functor.map_id, Category.id_comp]
        exact hqr) eLeft ?_
    rw [show SSet.yonedaEquiv.symm eLeft.edge = mLeft ≫ sqSlice from hSqSides.left,
      hSideDual mLeft_squareOpIso_inv]
    refine congrArg (fun t ↦ _ ≫ _ ≫ opFunctor.map t ≫ _) ?_
    dsimp only [ΦOp]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (((SSet.const (nerveEquiv.symm SpanIdx.right) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
              nerveSpanIsoHorn20.hom) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) from by
        rw [prod_map_comp, Category.id_comp, horn20_edge_right]]
    exact cone_edge_eval_eq F ptHom qBar .right .right rfl rfl (SSet.const (opObjEquiv.symm k₂))
      (by rw [eqToHom_refl, Category.comp_id]; rfl)
  · -- `eTop`
    refine homMk_side_from_coneMap f h j hπj c₁ c₃ k₁ hk₁ k₃ hk₃ rfl hOp q qBar hqp
      hqBar_inl hqBar_prefix .left rfl (by simp [spanDiagram])
      (by
        rw [eqToHom_refl,
          show (𝟙 K'.op ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 (K'.op, (Δ[0] : SSet.{u})) from rfl,
          CategoryTheory.Functor.map_id, Category.id_comp]
        exact hql) eTop ?_
    rw [show SSet.yonedaEquiv.symm eTop.edge = mTop ≫ sqSlice from hSqSides.top,
      hSideDual mTop_squareOpIso_inv]
    refine congrArg (fun t ↦ _ ≫ _ ≫ opFunctor.map t ≫ _) ?_
    dsimp only [ΦOp]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u}))) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map
            (((SSet.const (nerveEquiv.symm SpanIdx.left) : (Δ[0] : SSet.{u}) ⟶ nerve SpanIdx.{u}) ≫
              nerveSpanIsoHorn20.hom) ×ₘ 𝟙 (Δ[0] : SSet.{u}))) from by
        rw [prod_map_comp, Category.id_comp, horn20_edge_left]]
    exact cone_edge_eval_eq F ptHom qBar .left .left rfl rfl (SSet.const (opObjEquiv.symm k₁))
      (by rw [eqToHom_refl, Category.comp_id]; rfl)
  · -- `eBot`
    let rightHom := spanRightDiagramHom h hOp
    have hSrcBot : simplicialJoinBifunctor.map (rightHom.lift .src ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap (spanDiagram hOp) (rightHom.index.obj .src) ≫ q = oppositeLimitConeDiagram c₀.cone := by
      have hId : simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          𝟙 (simplicialJoin L₀.op (Δ[0] : SSet.{u})) :=
        CategoryTheory.Functor.map_id simplicialJoinBifunctor (L₀.op, (Δ[0] : SSet.{u}))
      change simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap (spanDiagram hOp) SpanIdx.mid ≫ q = oppositeLimitConeDiagram c₀.cone
      rw [hId]; exact (Category.id_comp _).trans hqm
    have hTgtBot : simplicialJoinBifunctor.map (rightHom.lift .tgt ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap (spanDiagram hOp) (rightHom.index.obj .tgt) ≫ q =
        simplicialJoinBifunctor.map (opFunctor.map u ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          oppositeLimitConeDiagram c₂.cone :=
      congrArg (simplicialJoinBifunctor.map (opFunctor.map u ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ·) hqr
    refine homMk_side_from_spanEmb f h u b hπu hπb c₀ c₂ k₀ hk₀ k₂ hk₂ rfl hOp q hqp
      rightHom rfl hSrcBot hTgtBot eBot ?_
    rw [show SSet.yonedaEquiv.symm eBot.edge = mBot ≫ sqSlice from hSqSides.bottom,
      hSideDual mBot_squareOpIso_inv]
    refine congrArg (fun t ↦ _ ≫ _ ≫ opFunctor.map t ≫ _) ?_
    dsimp only [ΦOp]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u}))) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdOneIsoNerveArrowIdx.hom ≫ nerveMap spanRightEmb ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) from by
        rw [prod_map_comp, Category.id_comp, horn20_edge_01]]
    refine span_edge_eval_eq F ptHom spanRightEmb rightHom k₀ q qBar hqBar_inl ?_
    symm
    refine diagramHom_map_eq ?_
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)
      fun idx ↦ ?_
    · change SSet.const (opObjEquiv.symm k₀) ≫ (opFunctor.map u ≫ opFunctor.map b) =
        𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₃)
      rw [Category.id_comp, ← stdSimplex_opIso_zero_inv_comp_const, Category.assoc,
        ← opFunctor.map_comp, ← opFunctor.map_comp, SSet.const_comp]
      have h' : (u ≫ b).app (op ⦋0⦌) k₀ = k₃ := hk₃b
      rw [h']; exact stdSimplex_opIso_zero_inv_comp_const k₃
    · cases idx
      · change SSet.const (opObjEquiv.symm k₀) ≫ 𝟙 L₀.op =
          (𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₀)) ≫ eqToHom rfl
        simp
      · change SSet.const (opObjEquiv.symm k₀) ≫ opFunctor.map u =
          (𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₂)) ≫ eqToHom rfl
        rw [Category.id_comp, eqToHom_refl, Category.comp_id,
          ← stdSimplex_opIso_zero_inv_comp_const, Category.assoc, ← opFunctor.map_comp,
          SSet.const_comp]
        exact stdSimplex_opIso_zero_inv_comp_const k₂
  · -- `eRight`
    let leftHom := spanLeftDiagramHom hOp
    have hSrcRight : simplicialJoinBifunctor.map (leftHom.lift .src ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap (spanDiagram hOp) (leftHom.index.obj .src) ≫ q = oppositeLimitConeDiagram c₀.cone := by
      have hId : simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          𝟙 (simplicialJoin L₀.op (Δ[0] : SSet.{u})) :=
        CategoryTheory.Functor.map_id simplicialJoinBifunctor (L₀.op, (Δ[0] : SSet.{u}))
      change simplicialJoinBifunctor.map (𝟙 L₀.op ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap (spanDiagram hOp) SpanIdx.mid ≫ q = oppositeLimitConeDiagram c₀.cone
      rw [hId]; exact (Category.id_comp _).trans hqm
    have hTgtRight : simplicialJoinBifunctor.map (leftHom.lift .tgt ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        coneMap (spanDiagram hOp) (leftHom.index.obj .tgt) ≫ q =
        simplicialJoinBifunctor.map (opFunctor.map a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          oppositeLimitConeDiagram c₁.cone :=
      congrArg (simplicialJoinBifunctor.map (opFunctor.map a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ ·) hql
    refine homMk_side_from_spanEmb f h a j hπa hπj c₀ c₁ k₀ hk₀ k₁ hk₁ rfl hOp q hqp
      leftHom rfl hSrcRight hTgtRight eRight ?_
    rw [show SSet.yonedaEquiv.symm eRight.edge = mRight ≫ sqSlice from hSqSides.right,
      hSideDual mRight_squareOpIso_inv]
    refine congrArg (fun t ↦ _ ≫ _ ≫ opFunctor.map t ≫ _) ?_
    dsimp only [ΦOp]
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp,
      show (𝟙 (Δ[0] : SSet.{u}) ×ₘ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ horn20RightConeIsoSquare.inv) =
        𝟙 (Δ[0] : SSet.{u}) ×ₘ (stdOneIsoNerveArrowIdx.hom ≫ nerveMap spanLeftEmb ≫
          nerveSpanIsoHorn20.hom ≫ simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]) from by
        rw [prod_map_comp, Category.id_comp, horn20_edge_10]]
    refine span_edge_eval_eq F ptHom spanLeftEmb leftHom k₀ q qBar hqBar_inl ?_
    symm
    refine diagramHom_map_eq ?_
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)
      fun idx ↦ ?_
    · change SSet.const (opObjEquiv.symm k₀) ≫ (opFunctor.map a ≫ opFunctor.map j) =
        𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₃)
      rw [Category.id_comp, ← stdSimplex_opIso_zero_inv_comp_const, Category.assoc,
        ← opFunctor.map_comp, ← opFunctor.map_comp, SSet.const_comp]
      have h' : (a ≫ j).app (op ⦋0⦌) k₀ = k₃ := rfl
      rw [h']; exact stdSimplex_opIso_zero_inv_comp_const k₃
    · cases idx
      · change SSet.const (opObjEquiv.symm k₀) ≫ 𝟙 L₀.op =
          (𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₀)) ≫ eqToHom rfl
        simp
      · change SSet.const (opObjEquiv.symm k₀) ≫ opFunctor.map a =
          (𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const (opObjEquiv.symm k₁)) ≫ eqToHom rfl
        rw [Category.id_comp, eqToHom_refl, Category.comp_id,
          ← stdSimplex_opIso_zero_inv_comp_const, Category.assoc, ← opFunctor.map_comp,
          SSet.const_comp]
        exact stdSimplex_opIso_zero_inv_comp_const k₁

end PushoutPullback

/-! ### Section 2: The degree-0 action shape `degZeroActShape` and its two pushout squares -/

section DegreeZeroActShape

/-- Lower-hemisphere arrow shape `arrowShape (equatorLower 0)` (`(∂Δ[1] ⊗ Δ[1]) ⨿_{∂Δ[1]} Lower 0`). -/
abbrev hemiLowShape : SSet.{u} := arrowShape (equatorLower.{u} 0)

/-- Lower-hemisphere basepoint arrow shape `arrowShape (lowerPoint 0)` (`(Δ[0] ⊗ Δ[1]) ⨿_{Δ[0]} Lower 0`). -/
abbrev lowPointShape : SSet.{u} := arrowShape (lowerPoint.{u} 0)

/-- Degree-0 action arrow shape `arrowShape (equatorUpper 0 ≫ upperSphere 0)`
(`(∂Δ[1] ⊗ Δ[1]) ⨿_{∂Δ[1]} ∂Δ[2]`). -/
abbrev degZeroActShape : SSet.{u} :=
  arrowShape (equatorUpper.{u} 0 ≫ upperSphere.{u} 0)

/-- Terminal arrow shape `arrowShape (𝟙 Δ[0])`. -/
abbrev idArrowShape : SSet.{u} := arrowShape (𝟙 (Δ[0] : SSet.{u}))

theorem finite_hemiLowShape : (hemiLowShape.{u}).Finite := by
  let : (Lower.{u} 0).Finite := finite_lower 0
  infer_instance

theorem finite_lowPointShape : (lowPointShape.{u}).Finite := by
  let : (Lower.{u} 0).Finite := finite_lower 0
  infer_instance

theorem finite_degZeroActShape : (degZeroActShape.{u}).Finite := inferInstance
theorem finite_idArrowShape : (idArrowShape.{u}).Finite := inferInstance

def hemiLowBase : (hemiLowShape.{u}) _⦋0⦌ :=
  (arrowShapeZero (equatorLower.{u} 0)).app (op ⦋0⦌) (boundaryLastVertex.{u} 0)

def lowPointBase : (lowPointShape.{u}) _⦋0⦌ :=
  (arrowShapeZero (lowerPoint.{u} 0)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

def degZeroActBase : (degZeroActShape.{u}) _⦋0⦌ :=
  (arrowShapeZero (equatorUpper.{u} 0 ≫ upperSphere.{u} 0)).app (op ⦋0⦌) (boundaryLastVertex.{u} 0)

def idArrowBase : (idArrowShape.{u}) _⦋0⦌ :=
  (arrowShapeZero (𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

theorem hemiLowBase_proj :
    (arrowShapeProj (equatorLower.{u} 0)).app (op ⦋0⦌) hemiLowBase = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem lowPointBase_proj :
    (arrowShapeProj (lowerPoint.{u} 0)).app (op ⦋0⦌) lowPointBase = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem degZeroActBase_proj :
    (arrowShapeProj (equatorUpper.{u} 0 ≫ upperSphere.{u} 0)).app (op ⦋0⦌) degZeroActBase =
      stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

theorem idArrowBase_proj :
    (arrowShapeProj (𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌) idArrowBase = stdSimplex.obj₀Equiv.symm 0 :=
  arrowShapeProj_zero_app _ _

/-- Shape maps into and out of `degZeroActShape`. -/
def domToHemiLow : domShape.{u} 0 ⟶ hemiLowShape.{u} :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) (equatorLower.{u} 0) (by simp)

def hemiTgtToAct : hemiTgtShape.{u} 0 ⟶ degZeroActShape.{u} :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) (upperSphere.{u} 0) (by simp)

def hemiLowToAct : hemiLowShape.{u} ⟶ degZeroActShape.{u} :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) (lowerSphere.{u} 0)
    (by rw [Category.id_comp]; exact (isPushout_hemispheres 0).w.symm)

def lowPointToPull : lowPointShape.{u} ⟶ pullShape.{u} 1 :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) (lowerSphere.{u} 0)
    (by
      rw [Category.id_comp, lowerPoint, Category.assoc]
      exact (RelativeHomotopyBoundary.equatorLastVertex_lowerSphere 0).symm)

def lowPointToHemiLow : lowPointShape.{u} ⟶ hemiLowShape.{u} :=
  arrowShapeMap (SSet.const (boundaryLastVertex.{u} 0)) (𝟙 (Lower.{u} 0))
    (by rw [Category.comp_id])

def pullToAct : pullShape.{u} 1 ⟶ degZeroActShape.{u} :=
  arrowShapeMap (SSet.const (boundaryLastVertex.{u} 0)) (𝟙 (Sphere.{u} 0))
    (by
      rw [Category.comp_id, ← (isPushout_hemispheres 0).w, ← Category.assoc]
      exact RelativeHomotopyBoundary.equatorLastVertex_lowerSphere 0)

def hemiLowToFibArrow : hemiLowShape.{u} ⟶ fibArrowShape.{u} 0 :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) (stdSimplex.isTerminalObj₀.from (Lower.{u} 0))
    (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)

def lowPointToId : lowPointShape.{u} ⟶ idArrowShape.{u} :=
  arrowShapeMap (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Lower.{u} 0))
    (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)

def actToFibArrow : degZeroActShape.{u} ⟶ fibArrowShape.{u} 0 :=
  arrowShapeMap (𝟙 (Equator.{u} 0)) (stdSimplex.isTerminalObj₀.from (Sphere.{u} 0))
    (by rw [Category.id_comp]; exact stdSimplex.isTerminalObj₀.hom_ext _ _)

def actToHemiSrc : degZeroActShape.{u} ⟶ hemiSrcShape.{u} 0 :=
  arrowShapeMap (equatorLower.{u} 0) (𝟙 (Sphere.{u} 0))
    (by rw [Category.comp_id]; exact (isPushout_hemispheres 0).w)

/-- Key factorization for the unit law: `hemiLowToAct ≫ actToFibArrow = hemiLowToFibArrow`. -/
theorem hemiLowToAct_comp_actToFibArrow :
    hemiLowToAct.{u} ≫ actToFibArrow = hemiLowToFibArrow := by
  dsimp only [hemiLowToAct, actToFibArrow, hemiLowToFibArrow]
  rw [arrowShapeMap_comp]; congr 1

/-- Key factorization for the unit law: `hemiTgtToAct ≫ actToFibArrow = hemiTgtToFibArrow 0`. -/
theorem hemiTgtToAct_comp_actToFibArrow :
    hemiTgtToAct.{u} ≫ actToFibArrow = hemiTgtToFibArrow 0 := by
  dsimp only [hemiTgtToAct, actToFibArrow, hemiTgtToFibArrow]
  rw [arrowShapeMap_comp]; congr 1

/-- Key factorization for the unit law: `pullToAct ≫ actToFibArrow` factors through `idArrowShape`. -/
theorem pullToAct_comp_actToFibArrow :
    pullToAct.{u} ≫ actToFibArrow =
      arrowShapeMap (i' := SSet.const (boundaryLastVertex 1)) (i := 𝟙 (Δ[0] : SSet.{u}))
        (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from (Sphere 0))
        (stdSimplex.isTerminalObj₀.hom_ext _ _) ≫
      arrowShapeMap (i' := 𝟙 (Δ[0] : SSet.{u})) (i := stdSimplex.isTerminalObj₀.from (Equator 0))
        (SSet.const (boundaryLastVertex 0)) (𝟙 (Δ[0] : SSet.{u}))
        (stdSimplex.isTerminalObj₀.hom_ext _ _) := by
  dsimp only [pullToAct, actToFibArrow]
  rw [arrowShapeMap_comp, arrowShapeMap_comp]; congr 1

/-- Key factorization for `δ₁`-compatibility: `pullToAct ≫ actToHemiSrc = pullToHemiSrc 0`. -/
theorem pullToAct_comp_actToHemiSrc :
    pullToAct.{u} ≫ actToHemiSrc = pullToHemiSrc 0 := by
  dsimp only [pullToAct, actToHemiSrc, pullToHemiSrc]
  rw [arrowShapeMap_comp]; congr 1

/-- Key factorization for `δ₁`-compatibility: `hemiTgtToAct ≫ actToHemiSrc = hemiTgtToHemiSrc 0`. -/
theorem hemiTgtToAct_comp_actToHemiSrc :
    hemiTgtToAct.{u} ≫ actToHemiSrc = hemiTgtToHemiSrc 0 := by
  dsimp only [hemiTgtToAct, actToHemiSrc, hemiTgtToHemiSrc]
  rw [arrowShapeMap_comp]; congr 1

/-- Key factorization for `δ₁`-compatibility: `hemiLowToAct ≫ actToHemiSrc` factors through
`arrowShape (𝟙 (Lower 0))`. -/
theorem hemiLowToAct_comp_actToHemiSrc :
    hemiLowToAct.{u} ≫ actToHemiSrc =
      arrowShapeMap (i' := equatorLower 0) (i := 𝟙 (Lower 0))
        (equatorLower 0) (𝟙 (Lower 0)) (by simp) ≫
      arrowShapeMap (i' := 𝟙 (Lower 0)) (i := lowerSphere 0)
        (𝟙 (Lower 0)) (lowerSphere 0) (by simp) := by
  dsimp only [hemiLowToAct, actToHemiSrc]
  rw [arrowShapeMap_comp, arrowShapeMap_comp]; congr 1

/-- Categorical equivalence of `simplicialOvercategoryRestrict (from (Lower 0))`. -/
theorem categoricalEquivalences_restrict_from_lower {C : SSet.{u}} [C.Quasicategory]
    (z : C _⦋0⦌) :
    categoricalEquivalences (simplicialOvercategoryRestrict
      (stdSimplex.isTerminalObj₀.from (Lower.{u} 0))
      (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z)) := by
  have hComp : simplicialOvercategoryRestrict (stdSimplex.isTerminalObj₀.from (Lower.{u} 0))
        (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z) ≫
      simplicialOvercategoryRestrict (lowerPoint.{u} 0)
        (p := SSet.const z) (r := SSet.const z) (SSet.comp_const _ z) =
      𝟙 _ := by
    rw [simplicialOvercategoryRestrict_comp_eq,
      simplicialOvercategoryRestrict_congr (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (SSet.comp_const _ z) (Category.id_comp _),
      simplicialOvercategoryRestrict_id]
  exact categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences_restrict_lowerPoint z 0)
    (hComp.symm ▸ categoricalEquivalences.id_mem _)

theorem categoricalEquivalences_restrict_hemiLowToFibArrow {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) :
    categoricalEquivalences (simplicialOvercategoryRestrict hemiLowToFibArrow
      (p := edgeDiagram f (arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator 0))))
      (r := edgeDiagram f (arrowShapeProj (equatorLower 0)))
      (edgeDiagram_precomp f _ (by unfold hemiLowToFibArrow; exact arrowShapeMap_proj _ _ _))) :=
  categoricalEquivalences_restrict_arrowShapeMap f (𝟙 (Equator 0))
    (stdSimplex.isTerminalObj₀.from (Lower 0)) _
    (by
      rw [simplicialOvercategoryRestrict_congr rfl (SSet.comp_const _ x) (Category.id_comp _),
        simplicialOvercategoryRestrict_id]
      exact categoricalEquivalences.id_mem _)
    (by
      rw [simplicialOvercategoryRestrict_congr rfl (SSet.comp_const _ y) (Category.id_comp _),
        simplicialOvercategoryRestrict_id]
      exact categoricalEquivalences.id_mem _)
    (categoricalEquivalences_restrict_from_lower y)

theorem categoricalEquivalences_restrict_lowPointToId {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (f : Edge x y) :
    categoricalEquivalences (simplicialOvercategoryRestrict lowPointToId
      (p := edgeDiagram f (arrowShapeProj (𝟙 (Δ[0] : SSet.{u}))))
      (r := edgeDiagram f (arrowShapeProj (lowerPoint 0)))
      (edgeDiagram_precomp f _ (by unfold lowPointToId; exact arrowShapeMap_proj _ _ _))) :=
  categoricalEquivalences_restrict_arrowShapeMap f (𝟙 (Δ[0] : SSet.{u}))
    (stdSimplex.isTerminalObj₀.from (Lower 0)) _
    (by
      rw [simplicialOvercategoryRestrict_congr rfl (SSet.comp_const _ x) (Category.id_comp _),
        simplicialOvercategoryRestrict_id]
      exact categoricalEquivalences.id_mem _)
    (by
      rw [simplicialOvercategoryRestrict_congr rfl (SSet.comp_const _ y) (Category.id_comp _),
        simplicialOvercategoryRestrict_id]
      exact categoricalEquivalences.id_mem _)
    (categoricalEquivalences_restrict_from_lower y)

/-- **Pushout decomposition 1:** `degZeroActShape ≅ hemiLowShape ⨿_{domShape 0} hemiTgtShape 0`. -/
theorem isPushout_degZeroAct_pair :
    IsPushout (domToHemiTgt.{u} 0) domToHemiLow hemiTgtToAct hemiLowToAct := by
  have hComm : domToHemiTgt.{u} 0 ≫ hemiTgtToAct = domToHemiLow ≫ hemiLowToAct := by
    dsimp only [domToHemiTgt, hemiTgtToAct, domToHemiLow, hemiLowToAct]
    rw [arrowShapeMap_comp, arrowShapeMap_comp]; congr 1
    exact (isPushout_hemispheres 0).w.symm
  refine ⟨⟨hComm⟩, ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    let hSphere := (isPushout_hemispheres.{u} 0).isColimit
    let coc : PushoutCocone (equatorLower.{u} 0) (equatorUpper.{u} 0) :=
      PushoutCocone.mk (arrowShapeInr (equatorLower 0) ≫ s.inr)
        (arrowShapeInr (equatorUpper 0) ≫ s.inl) (by
          have h := congrArg (arrowShapeInr (𝟙 (Equator.{u} 0)) ≫ ·) s.condition
          simpa only [domToHemiTgt, domToHemiLow, arrowShapeInr_map_assoc] using h.symm)
    refine pushout.desc (arrowShapeInl (equatorUpper 0) ≫ s.inl) (hSphere.desc coc) ?_
    rw [← Category.assoc,
      pushout.condition (f := SSet.ι₁) (g := equatorUpper.{u} 0), Category.assoc,
      Category.assoc]
    exact congrArg (equatorUpper.{u} 0 ≫ ·) (hSphere.fac coc WalkingSpan.right).symm
  · intro s
    apply pushout.hom_ext
    · rw [hemiTgtToAct, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp, pushout.inl_desc]
    · rw [hemiTgtToAct, arrowShapeInr_map_assoc, pushout.inr_desc]
      exact (isPushout_hemispheres.{u} 0).isColimit.fac _ WalkingSpan.right
  · intro s
    apply pushout.hom_ext
    · rw [hemiLowToAct, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp, pushout.inl_desc]
      have h := congrArg (arrowShapeInl (𝟙 (Equator.{u} 0)) ≫ ·) s.condition
      simpa only [domToHemiTgt, domToHemiLow, arrowShapeInl_map_assoc, id_whiskerRight,
        Category.id_comp] using h
    · rw [hemiLowToAct, arrowShapeInr_map_assoc, pushout.inr_desc]
      exact (isPushout_hemispheres.{u} 0).isColimit.fac _ WalkingSpan.left
  · intro s m hml hmr
    let coc : PushoutCocone (equatorLower.{u} 0) (equatorUpper.{u} 0) :=
      PushoutCocone.mk (arrowShapeInr (equatorLower 0) ≫ s.inr)
        (arrowShapeInr (equatorUpper 0) ≫ s.inl) (by
          have h := congrArg (arrowShapeInr (𝟙 (Equator.{u} 0)) ≫ ·) s.condition
          simpa only [domToHemiTgt, domToHemiLow, arrowShapeInr_map_assoc] using h.symm)
    apply pushout.hom_ext
    · rw [pushout.inl_desc]
      have h := congrArg (arrowShapeInl (equatorUpper.{u} 0) ≫ ·) hml
      simpa only [hemiTgtToAct, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp] using h
    · rw [pushout.inr_desc]
      refine (isPushout_hemispheres.{u} 0).isColimit.uniq coc
        (arrowShapeInr (equatorUpper.{u} 0 ≫ upperSphere.{u} 0) ≫ m) fun t ↦ ?_
      cases t with
      | none =>
        have h := congrArg (arrowShapeInr (equatorLower.{u} 0) ≫ ·) hmr
        simp only [hemiLowToAct, arrowShapeInr_map_assoc] at h
        change (equatorLower.{u} 0 ≫ lowerSphere.{u} 0) ≫
            arrowShapeInr (equatorUpper.{u} 0 ≫ upperSphere.{u} 0) ≫ m =
          equatorLower.{u} 0 ≫ arrowShapeInr (equatorLower.{u} 0) ≫ s.inr
        rw [Category.assoc, h]
      | some t =>
        cases t with
        | left =>
          have h := congrArg (arrowShapeInr (equatorLower.{u} 0) ≫ ·) hmr
          simp only [hemiLowToAct, arrowShapeInr_map_assoc] at h
          exact h
        | right =>
          have h := congrArg (arrowShapeInr (equatorUpper.{u} 0) ≫ ·) hml
          simp only [hemiTgtToAct, arrowShapeInr_map_assoc] at h
          exact h

instance mono_domToHemiTgt_zero : Mono (domToHemiTgt.{u} 0) := by
  have hInlIso : IsIso (arrowShapeInl (𝟙 (Equator.{u} 0))) := by
    refine ⟨pushout.desc (𝟙 _) SSet.ι₁ (by simp), by simp, ?_⟩
    apply pushout.hom_ext
    · simp
    · simp only [Category.comp_id, pushout.inr_desc_assoc]
      exact (pushout.condition (f := SSet.ι₁) (g := 𝟙 (Equator.{u} 0))).trans (Category.id_comp _)
  have hMonoEq : Mono (equatorUpper.{u} 0) := by
    dsimp only [equatorUpper, RelativeHomotopyBoundary.equatorUpper]
    infer_instance
  have hMonoInl : Mono (arrowShapeInl (equatorUpper.{u} 0)) :=
    Adhesive.mono_of_isPushout_of_mono_right (IsPushout.of_hasPushout SSet.ι₁ (equatorUpper.{u} 0))
  have hFac : arrowShapeInl (𝟙 (Equator.{u} 0)) ≫ domToHemiTgt.{u} 0 =
      arrowShapeInl (equatorUpper.{u} 0) := by
    rw [domToHemiTgt, arrowShapeInl_map, id_whiskerRight, Category.id_comp]
  have : Mono (arrowShapeInl (𝟙 (Equator.{u} 0)) ≫ domToHemiTgt.{u} 0) := hFac ▸ hMonoInl
  have hEq : inv (arrowShapeInl (𝟙 (Equator.{u} 0))) ≫
      (arrowShapeInl (𝟙 (Equator.{u} 0)) ≫ domToHemiTgt.{u} 0) = domToHemiTgt.{u} 0 := by
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [← hEq]
  exact mono_comp _ _

/-- **Pushout decomposition 2:** `degZeroActShape ≅ hemiLowShape ⨿_{lowPointShape} pullShape 1`. -/
theorem isPushout_degZeroAct_prod :
    IsPushout lowPointToPull.{u} lowPointToHemiLow pullToAct hemiLowToAct := by
  have hComm : lowPointToPull.{u} ≫ pullToAct = lowPointToHemiLow ≫ hemiLowToAct := by
    dsimp only [lowPointToPull, pullToAct, lowPointToHemiLow, hemiLowToAct]
    rw [arrowShapeMap_comp, arrowShapeMap_comp]; congr 1
  refine ⟨⟨hComm⟩, ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    refine pushout.desc (arrowShapeInl (equatorLower 0) ≫ s.inr)
      (arrowShapeInr (SSet.const (boundaryLastVertex 1)) ≫ s.inl) ?_
    rw [← Category.assoc,
      pushout.condition (f := SSet.ι₁) (g := equatorLower.{u} 0), Category.assoc,
      ← (isPushout_hemispheres 0).w, Category.assoc]
    have h := congrArg (arrowShapeInr (lowerPoint.{u} 0) ≫ ·) s.condition
    simp only [lowPointToPull, lowPointToHemiLow, arrowShapeInr_map_assoc, Category.id_comp] at h
    rw [h]
  · intro s
    apply pushout.hom_ext
    · rw [pullToAct, arrowShapeInl_map_assoc, pushout.inl_desc]
      have h := congrArg (arrowShapeInl (lowerPoint.{u} 0) ≫ ·) s.condition
      simpa only [lowPointToPull, lowPointToHemiLow, arrowShapeInl_map_assoc, id_whiskerRight,
        Category.id_comp] using h.symm
    · rw [pullToAct, arrowShapeInr_map_assoc, Category.id_comp, pushout.inr_desc]
  · intro s
    apply pushout.hom_ext
    · rw [hemiLowToAct, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp, pushout.inl_desc]
    · rw [hemiLowToAct, arrowShapeInr_map_assoc, pushout.inr_desc]
      have h := congrArg (arrowShapeInr (lowerPoint.{u} 0) ≫ ·) s.condition
      simpa only [lowPointToPull, lowPointToHemiLow, arrowShapeInr_map_assoc, Category.id_comp] using h
  · intro s m hml hmr
    apply pushout.hom_ext
    · rw [pushout.inl_desc]
      have h := congrArg (arrowShapeInl (equatorLower.{u} 0) ≫ ·) hmr
      simpa only [hemiLowToAct, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp] using h
    · rw [pushout.inr_desc]
      have h := congrArg (arrowShapeInr (SSet.const (boundaryLastVertex.{u} 1)) ≫ ·) hml
      simpa only [pullToAct, arrowShapeInr_map_assoc, Category.id_comp] using h

instance mono_lowPointToPull : Mono lowPointToPull.{u} := by
  have hMonoEq : Mono (equatorUpper.{u} 0) := by
    dsimp only [equatorUpper, RelativeHomotopyBoundary.equatorUpper]
    infer_instance
  have hMonoLow : Mono (lowerSphere.{u} 0) :=
    Adhesive.mono_of_isPushout_of_mono_right (isPushout_hemispheres.{u} 0)
  have hPo : IsPushout (lowerSphere.{u} 0) (arrowShapeInr (lowerPoint.{u} 0))
      (arrowShapeInr (SSet.const (boundaryLastVertex.{u} 1))) lowPointToPull.{u} := by
    refine ⟨⟨by rw [lowPointToPull, arrowShapeInr_map]⟩, ⟨PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro s
      refine pushout.desc (arrowShapeInl (lowerPoint 0) ≫ s.inr) s.inl ?_
      rw [← Category.assoc,
        pushout.condition (f := SSet.ι₁) (g := lowerPoint.{u} 0), Category.assoc,
        ← s.condition, ← Category.assoc]
      congr 1
      change (SSet.const (boundaryLastVertex.{u} 0) ≫ equatorLower.{u} 0) ≫ lowerSphere.{u} 0 = _
      rw [Category.assoc]
      exact RelativeHomotopyBoundary.equatorLastVertex_lowerSphere 0
    · intro s; exact pushout.inr_desc _ _ _
    · intro s
      apply pushout.hom_ext
      · rw [lowPointToPull, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp,
          pushout.inl_desc]
      · rw [lowPointToPull, arrowShapeInr_map_assoc, pushout.inr_desc, s.condition]
    · intro s m hml hmr
      apply pushout.hom_ext
      · rw [pushout.inl_desc]
        have h := congrArg (arrowShapeInl (lowerPoint.{u} 0) ≫ ·) hmr
        simpa only [lowPointToPull, arrowShapeInl_map_assoc, id_whiskerRight, Category.id_comp] using h
      · rw [pushout.inr_desc]; exact hml
  exact Adhesive.mono_of_isPushout_of_mono_left hPo

end DegreeZeroActShape

end

end

end HigherToposTheory.RelativeHomotopySequence
