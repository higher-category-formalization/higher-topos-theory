/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

Used unchanged, at revision add9228c0df77a23adcc9653d123929c556bdde1: the private helper
`mono_inl` of `LeanFormalizations/Quasicategories/SimplicialJoinQuasicategory.lean`, imported
through `import all`, and the private `overcategoryConeDiagram_homEquiv` of
`LeanFormalizations/Quasicategories/IteratedOvercategory.lean`, which is visible here because a
module in the import closure imports that file with `import all`.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter6.MonomorphismCriteria
public import HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter6.ColimitTransformations
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.ColimitTransformations
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import LeanFormalizations.Quasicategories.IteratedOvercategory
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Descent of equivalences and the monomorphism half of HTT 6.2.3.4

[HTT Proposition 6.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604)
(April 9, 2017, printed p. 586) has two parts. Let `V` be a colimit of the simplicial object `U•`
underlying a Čech nerve of `p : U → X`, and let `p₀ : V → X` be the induced map. The first part
says that `p₀` is a monomorphism. The second part, its universal property among monomorphisms
into `X`, is `CechTruncation.nonempty_edge_apex_iff`.

This module reduces the first part to a statement about the single object `U₀`, using the
universality of colimits once. All squares are edges of `Fun(Δ¹, C)` that are Cartesian for target
evaluation (HTT Lemma 6.1.1.1).

- `isEquivalenceEdge_apex_of_isCartesianTransformation`: **equivalences descend along universal
  colimits**. Let `β` be a Cartesian transformation whose target is a colimit diagram. If its
  arrows at the vertices of the diagram are equivalences, so is its arrow at the cone point. By
  universality the source of `β` is again a colimit diagram (HTT Lemma 6.1.3.3), and
  `isIso_apex_of_isColimitDiagram` compares the two colimits.
- `isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero`: over `N(Δ)ᵒᵖ` it is
  enough to know this at `[0]`. Every vertex `[n]` has an edge to `[0]`, and equivalences are
  stable under base change (`isEquivalenceEdge_source_of_isCartesianEdge`).
- `CechTruncation.isMonomorphism_apexEdge_of_exists`: in the setting of `CechTruncation`, the map
  `p₀ : V → X` is a monomorphism as soon as the base change of `p₀` along the map `U₀ → X` is an
  equivalence. Pull the whole diagram `U• → V → X` back along `p₀`. The arrow over `V` is the base
  change `V ×_X V → V` of `p₀` along itself, and it is an equivalence by descent from its value at
  `[0]`. Then `p₀` is a monomorphism by `isMonomorphism_of_isCartesianEdge`.

The base change is then shown to be an equivalence by the split route, which needs no
effectiveness hypothesis. Pulling `U• → V → X` back along `p` gives `V ×_X U₀` as a colimit of the
`U_n ×_X U₀` (universality). For a Čech nerve these form the shifted nerve `U•₊₁`, augmented over
`U₀`, which is split. So its colimit is `U₀` and `V ×_X U₀ → U₀` is an equivalence.

- `exists_isCartesianTransformation_extend`: a Cartesian transformation over a subdiagram
  `A ⋆ Δ⁰ ⊆ B ⋆ Δ⁰` extends over the whole diagram, since the inclusion is right anodyne.
- `CechTruncation.isEquivalenceEdge_apexEdge_of_isColimitDiagram`: if both cones of
  `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` are colimit diagrams, the edge between their cone points is an
  equivalence.
- `CechTruncation.isMonomorphism_apexEdge_of_isCartesianTransformation`: `p₀` is a monomorphism
  once there is a Cartesian transformation over the outer cone `U• → X`, with arrow `p` at the cone
  point, whose source is a colimit diagram.
- `CechTruncation.baseEdge_degreeVertex_zero_eq_of_isCechNerveOf`: for a Čech nerve `W` of `p`,
  the edge `[0] → X` of `Φ` is `p`. `CechTruncation.apex_eq_overcategoryVertex`: the cone point
  `apex Φ` of the diagram over `X` (clause 2) is the vertex of `C_{/X}` given by the edge `p₀`.
- `CechTruncation.isTruncatedObject_apex_of_isCechNerveOf` assembles these for the printed data.

`Chapter6/CechDecalage` builds the transformation `T` from the shifted Čech nerve, whose source
is a colimit diagram by HTT Lemma 6.1.3.16. `Chapter6/CechShiftedSquares` proves that `T` is
Cartesian, that is, that each square `U_{n+1} → U_n` over `U₀ → X` is a pullback.

The proof of `isEquivalenceEdge_apexEdge_of_isColimitDiagram` follows step 2 of
`isIso_apex_of_isColimitDiagram`. Private declarations reached through `import all`:
`isInfinityColimit_of_isColimitDiagram` (`Chapter6/ColimitTransformations`),
`arrowEndpoint_of_point` (`Chapter6/UniversalColimits`), `subsingleton_augIdx_hom` and
`augmentationEdge_obj_degree` (`Chapter6/EffectiveEpimorphisms`),
`overcategoryConeDiagram_sharedOvercategoryVertex` (`Chapter5/TruncatedMorphisms`), and from the
shared library `mono_inl` (`SimplicialJoinQuasicategory`) and `overcategoryConeDiagram_homEquiv`
(`IteratedOvercategory`). The proof of `simplicialOvercategoryVertexEquiv_overcategoryVertex` also
unfolds the non-exposed `simplicialJoinStdIso` of `Chapter1/SimplicialJoin`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- With universal `K`-indexed colimits, the source of a Cartesian transformation whose target is
a colimit diagram is a colimit diagram (HTT Lemma 6.1.3.3). -/
private theorem isColimitDiagram_source_of_isCartesianTransformation {K C : SSet.{u}}
    [C.Quasicategory] (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hβ : IsCartesianTransformation β) (hd : IsColimitDiagram (β ≫ arrowEndpoint C 1)) :
    IsColimitDiagram (β ≫ arrowEndpoint C 0) :=
  (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU β hβ hd

/-- **Equivalences descend along universal colimits.** Let `C` have universal `K`-indexed
colimits and let `β : K ⋆ Δ⁰ ⟶ Fun(Δ¹, C)` be a Cartesian transformation whose target
`β ≫ arrowEndpoint C 1` is a colimit diagram. If the arrows of `β` at the vertices of `K` are
equivalences, then so is the arrow of `β` at the cone point. -/
theorem isEquivalenceEdge_apex_of_isCartesianTransformation {K C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape K C) (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {β : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hβ : IsCartesianTransformation β) (hd : IsColimitDiagram (β ≫ arrowEndpoint C 1))
    (hK : ∀ k : K _⦋0⦌,
      IsEquivalenceEdge (arrowVertexEquiv C ((simplicialJoinInl K Δ[0] ≫ β).app (op ⦋0⦌) k))) :
    IsEquivalenceEdge
      (arrowVertexEquiv C (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ β))) := by
  have h₀ := isColimitDiagram_source_of_isCartesianTransformation hU hColim hβ hd
  rw [← isIso_homMk_arrowVertexEdge_iff]
  exact isIso_apex_of_isColimitDiagram β h₀ hd fun k ↦
    (isIso_homMk_arrowVertexEdge_iff _).2 (hK k)

/-- **Descent along `N(Δ)ᵒᵖ`-indexed colimits, tested at `[0]`.** In the setting of
`isEquivalenceEdge_apex_of_isCartesianTransformation` for `K = N(Δ)ᵒᵖ`, it suffices that the arrow
of `β` at the vertex `[0]` is an equivalence. -/
theorem isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero {C : SSet.{u}}
    [C.Quasicategory] (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {β : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj C}
    (hβ : IsCartesianTransformation β) (hd : IsColimitDiagram (β ≫ arrowEndpoint C 1))
    (h₀ : IsEquivalenceEdge (arrowVertexEquiv C
      ((simplicialJoinInl _ Δ[0] ≫ β).app (op ⦋0⦌) (CechTruncation.degreeVertex 0)))) :
    IsEquivalenceEdge
      (arrowVertexEquiv C (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ β))) := by
  refine isEquivalenceEdge_apex_of_isCartesianTransformation hU hColim hβ hd fun k ↦ ?_
  obtain ⟨g⟩ := CechTruncation.nonempty_edge_degreeVertex_zero k
  let e : (Δ[1] : SSet.{u}) ⟶ simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) :=
    SSet.yonedaEquiv.symm g.edge ≫ simplicialJoinInl _ Δ[0]
  have hc := (isCartesianTransformation_iff_cartesianEdges β).1 hβ e
  have hv (i : Fin 2) {x : (simplexCategoryNerve.{u}).op _⦋0⦌}
      (hx : (simplexCategoryNerve.{u}).op.δ i g.edge = x) :
      SSet.yonedaEquiv (stdSimplex.δ i ≫ e ≫ β) = (simplicialJoinInl _ Δ[0] ≫ β).app (op ⦋0⦌) x := by
    dsimp only [e]
    simp only [Category.assoc]
    rw [← Category.assoc (stdSimplex.δ i), stdSimplex.δ_comp_yonedaEquiv_symm, hx,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h := isEquivalenceEdge_source_of_isCartesianEdge hc (by rw [hv 0 g.tgt_eq]; exact h₀)
  rwa [hv 1 g.src_eq] at h

/-! ### Extending Cartesian transformations -/

/-- **Extending a Cartesian transformation from a subdiagram.** Let `C` admit pullbacks, let
`f : A ⟶ B` be a monomorphism and `d : B ⋆ Δ⁰ ⟶ C` a diagram. A Cartesian transformation `α` over
the restriction of `d` to `A ⋆ Δ⁰` extends to a Cartesian transformation over `d`. The map
`A ⋆ Δ⁰ ⟶ B ⋆ Δ⁰` is right anodyne, so this is the lifting property of HTT Proposition 3.1.1.6, as
in `exists_isCartesianTransformation_of_apex` (the case `A = ∅`). -/
theorem exists_isCartesianTransformation_extend {A B C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (f : A ⟶ B) [Mono f]
    (d : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C)
    {α : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hα : IsCartesianTransformation α)
    (hαd : α ≫ arrowEndpoint C 1 =
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ d) :
    ∃ β : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianTransformation β ∧ β ≫ arrowEndpoint C 1 = d ∧
        simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β = α := by
  let i := simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hi : MarkedSSet.markedAnodyne (MarkedSSet.sharp.map i) :=
    MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoin_map_point f)
  have : HasLiftingProperty (MarkedSSet.sharp.map i)
      (MarkedSSet.naturalHom (arrowEndpoint C 1) hp) :=
    MarkedSSet.rlp_markedAnodyne_naturalHom hp _ hi
  have hα' := (isCartesianTransformation_iff_cartesianEdges α).1 hα
  let top : MarkedSSet.sharp.obj (simplicialJoin A (Δ[0] : SSet.{u})) ⟶
      MarkedSSet.natural (arrowEndpoint C 1) hp :=
    ⟨α, fun {e} _ ↦ hα' e⟩
  let sq : CommSq top (MarkedSSet.sharp.map i) (MarkedSSet.naturalHom (arrowEndpoint C 1) hp)
      (MarkedSSet.sharp.map d) :=
    ⟨MarkedSSet.hom_ext hαd⟩
  let β : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := sq.lift.hom
  refine ⟨β, ?_, congrArg MarkedSSet.Hom.hom sq.fac_right,
    congrArg MarkedSSet.Hom.hom sq.fac_left⟩
  exact (isCartesianTransformation_iff_cartesianEdges β).2 fun e ↦ sq.lift.map_mem (e := e) trivial

namespace CechTruncation

variable {K C : SSet.{u}}

/-- The edge `V → X` of `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` from its inner cone point to its outer cone
point. In the setting of HTT Proposition 6.2.3.4 this is `p₀`. -/
@[expose] def apexEdge
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ

/-- The edge `k → X` of `Φ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` from a vertex `k` of `K` to the outer cone point.
In the setting of HTT Proposition 6.2.3.4, at `k = [0]` this is `p : U₀ → X`. -/
@[expose] def baseEdge
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ C :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map
      ((SSet.const k ≫ simplicialJoinInl K Δ[0]) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ

private theorem δ_zero_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private theorem δ_one_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

/-- The target of the edge of a join `L ⋆ Δ⁰` from a vertex `a` of `L` to the cone point. -/
private theorem δ_zero_comp_joinEdge {L : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ L) :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) = simplicialJoinInr L Δ[0] := by
  rw [← Category.assoc, δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality,
    Category.id_comp]

/-- The source of the edge of a join `L ⋆ Δ⁰` from a vertex `a` of `L` to the cone point. -/
private theorem δ_one_comp_joinEdge {L : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ L) :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) = a ≫ simplicialJoinInl L Δ[0] := by
  rw [← Category.assoc, δ_one_comp_simplicialJoinStdIso_inv, simplicialJoinInl_naturality]

open ColimitTransformation in
/-- **Two colimit cones under one diagram.** Let `Ψ : (K ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C` be a diagram whose inner
cone and outer cone are both colimit diagrams. Then the edge of `Ψ` between the two cone points is
an equivalence. Both cones are initial objects of the undercategory of the diagram on `K`, and `Ψ`
is an edge between them. -/
theorem isEquivalenceEdge_apexEdge_of_isColimitDiagram {K C : SSet.{u}}
    [C.Quasicategory]
    {Ψ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C}
    (h₀ : IsColimitDiagram (simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ))
    (h₁ : IsColimitDiagram
      (simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ)) :
    IsEquivalenceEdge (apexEdge Ψ) := by
  let a : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ≅
      simplicialJoin K (simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.simplicialJoinAssociator K (Δ[0] : SSet.{u}) Δ[0]
  have a₁ : simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ a.hom =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator K Δ[0] Δ[0]
  have a₂ : simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      a.hom = simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator K Δ[0] Δ[0]
  have a₃ : simplicialJoinBifunctor.map (simplicialJoinInr K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      a.hom = simplicialJoinInr K (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) :=
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator K Δ[0] Δ[0]
  let ψ₀ := simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] ≫ Ψ
  let ψ₁ := simplicialJoinBifunctor.map (simplicialJoinInl K Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ
  let d := simplicialJoinInl K Δ[0] ≫ ψ₀
  have hd₁ : simplicialJoinInl K Δ[0] ≫ ψ₁ = d := by
    dsimp only [ψ₁, d, ψ₀]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  let Θ : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).inv) ≫ a.inv ≫ Ψ
  have hinl : simplicialJoinInl K (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫ a.inv =
      simplicialJoinInl K Δ[0] ≫ simplicialJoinInl (simplicialJoin K Δ[0]) Δ[0] := by
    rw [Iso.comp_inv_eq, Category.assoc, a₁, simplicialJoinInl_naturality, Category.id_comp]
  have hΘl : simplicialJoinInl K Δ[1] ≫ Θ = d := by
    dsimp only [Θ, d, ψ₀]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc, hinl,
      Category.assoc]
  have hΘ₀ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ Θ = ψ₀ := by
    dsimp only [Θ, ψ₀]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, δ_one_comp_simplicialJoinStdIso_inv, ← a₁,
      Category.assoc, Iso.hom_inv_id_assoc]
  have hΘ₁ : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ Θ = ψ₁ := by
    dsimp only [Θ, ψ₁]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, δ_zero_comp_simplicialJoinStdIso_inv, ← a₂,
      Category.assoc, Iso.hom_inv_id_assoc]
  have hΘr : simplicialJoinInr K Δ[1] ≫ Θ = apexEdge Ψ := by
    dsimp only [Θ, apexEdge]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, ← a₃, Category.assoc,
      Iso.hom_inv_id_assoc]
  have : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
  let θ := (simplicialUndercategoryHomEquiv d Δ[1]).symm ⟨Θ, hΘl⟩
  let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨ψ₀, rfl⟩
  let c₁ := (simplicialUndercategoryVertexEquiv d).symm ⟨ψ₁, hd₁⟩
  have hend (i : Fin 2) (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
      (hf : simplicialJoinInl K Δ[0] ≫ f = d)
      (hi : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ i) ≫ Θ = f) :
      (simplicialUndercategory d).δ i (SSet.yonedaEquiv θ) =
        (simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩ := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, simplicialUndercategoryVertexEquiv_symm_apply]
    congr 1
    apply (simplicialUndercategoryHomEquiv d Δ[0]).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hi
  let E : (simplicialUndercategory d).Edge c₀ c₁ :=
    SSet.Edge.mk (SSet.yonedaEquiv θ) (hend 1 ψ₀ rfl hΘ₀) (hend 0 ψ₁ hd₁ hΘ₁)
  obtain ⟨hI₀⟩ := (IsInfinityColimit.isHInitial
    (isInfinityColimit_of_isColimitDiagram (f := ψ₀) rfl h₀)).isInitial_homotopyCategory
  obtain ⟨hI₁⟩ := (IsInfinityColimit.isHInitial
    (isInfinityColimit_of_isColimitDiagram hd₁ h₁)).isInitial_homotopyCategory
  have hE : IsIso (SSet.HomotopyCategory.homMk E) := by
    rw [hI₀.hom_ext (SSet.HomotopyCategory.homMk E) (hI₀.uniqueUpToIso hI₁).hom]
    infer_instance
  let ρ := simplicialUndercategoryProjection d
  have hρ : IsIso (SSet.HomotopyCategory.homMk (E.map ρ)) :=
    Functor.map_isIso (SSet.hoFunctor.map ρ).toFunctor (SSet.HomotopyCategory.homMk E)
  unfold IsEquivalenceEdge
  refine isIso_homMk_of_edge_eq _ _ ?_ hρ
  change ρ.app _ (SSet.yonedaEquiv θ) = _
  rw [← SSet.yonedaEquiv_comp, simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
    hΘr, SSet.Edge.mk'_edge]

/-- **HTT Proposition 6.2.3.4, first part, reduced to `U₀`.** Let `C` have universal
`N(Δ)ᵒᵖ`-indexed colimits and all `N(Δ)ᵒᵖ`-indexed colimits. Let `Φ : (N(Δ)ᵒᵖ ⋆ Δ⁰) ⋆ Δ⁰ ⟶ C`
be a diagram `U• → V → X` whose inner cone exhibits `V` as a colimit of `U•`. Suppose that the
base change of `p₀ : V → X` (`apexEdge Φ`) along `p : U₀ → X` (`baseEdge Φ [0]`) is an
equivalence: some edge `E` of `Fun(Δ¹, C)` over `p` into the arrow `p₀`, Cartesian for target
evaluation, has an equivalence as its source arrow. Then `p₀` is a monomorphism.

This holds for every simplicial object `U•` and every cone over it with apex `X`. Since Cartesian
lifts are unique up to equivalence (`isEquivalenceEdge_source_iff_of_isCartesianEdge`), the
hypothesis does not depend on the choice of `E`. -/
theorem isMonomorphism_apexEdge_of_exists [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (h : ∃ E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianEdge (arrowEndpoint C 1) E ∧
      E ≫ arrowEndpoint C 1 = baseEdge Φ (degreeVertex 0) ∧
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)) = apexEdge Φ ∧
      IsEquivalenceEdge (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E)))) :
    IsMonomorphism (SSet.Edge.mk' (SSet.yonedaEquiv (apexEdge Φ))) := by
  obtain ⟨E₁, hE₁, hE₁t, hE₁tgt, hE₁s⟩ := h
  let N := (simplexCategoryNerve.{u}).op
  let L := simplicialJoin N (Δ[0] : SSet.{u})
  let fv : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SSet.const ((arrowVertexEquiv C).symm (apexEdge Φ))
  have hfv : arrowVertexEquiv C (SSet.yonedaEquiv fv) = apexEdge Φ := by
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have hf : fv ≫ arrowEndpoint C 1 = simplicialJoinInr L Δ[0] ≫ Φ := by
    rw [arrowEndpoint_of_point, hfv, edgeEndpointPoint_one, apexEdge]
    simp only [← Category.assoc]
    rw [δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality, Category.id_comp]
  obtain ⟨β, hβ, hβt, hβapex⟩ := exists_isCartesianTransformation_of_apex hU.1 Φ fv hf
  have hcart (a : (Δ[0] : SSet.{u}) ⟶ L) : IsCartesianEdge (arrowEndpoint C 1)
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β) := by
    have := (isCartesianTransformation_iff_cartesianEdges β).1 hβ
      ((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})))
    simpa only [Category.assoc] using this
  have htgt (a : (Δ[0] : SSet.{u}) ⟶ L) : arrowVertexEquiv C (SSet.yonedaEquiv
      (stdSimplex.δ 0 ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β)) = apexEdge Φ := by
    simp only [← Category.assoc]
    rw [δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality, Category.id_comp,
      hβapex, hfv]
  have hsrc (a : (Δ[0] : SSet.{u}) ⟶ L) :
      stdSimplex.δ 1 ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (a ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β =
      a ≫ simplicialJoinInl L Δ[0] ≫ β := by
    simp only [← Category.assoc]
    rw [δ_one_comp_simplicialJoinStdIso_inv, simplicialJoinInl_naturality]
  -- The pullback of `p₀` along itself is the arrow of `β` over `V`.
  let βin := simplicialJoinInl L Δ[0] ≫ β
  have hβin : IsCartesianTransformation βin := fun e ↦ by
    simpa only [Category.assoc] using hβ (e ≫ simplicialJoinInl L Δ[0])
  have hβin_t : βin ≫ arrowEndpoint C 1 = simplicialJoinInl L Δ[0] ≫ Φ := by
    rw [Category.assoc, hβt]
  have hq := isEquivalenceEdge_apex_of_isCartesianTransformation_degreeVertex_zero hU hColim
    hβin (hβin_t ▸ hΦ) (by
      let a : (Δ[0] : SSet.{u}) ⟶ L := SSet.const (degreeVertex 0) ≫ simplicialJoinInl N Δ[0]
      have h' := (isEquivalenceEdge_source_iff_of_isCartesianEdge hE₁ (hcart a) (by
          apply SSet.yonedaEquiv.injective
          apply (arrowVertexEquiv C).injective
          rw [hE₁tgt, htgt]) (by
          rw [hE₁t, Category.assoc, Category.assoc, hβt]; rfl)).1 hE₁s
      rw [hsrc] at h'
      simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, a] at h'
      exact h')
  have hE := hcart (simplicialJoinInr N Δ[0])
  refine isMonomorphism_of_isCartesianEdge _ hE ?_ ?_ ?_
  · rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply, Category.assoc, Category.assoc, hβt]
    rfl
  · rw [htgt, SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
  · rw [hsrc]
    exact hq

/-- **HTT Proposition 6.2.3.4, first part, from a colimit over `U₀`.** In the setting of
`isMonomorphism_apexEdge_of_exists`, let `T` be a Cartesian transformation over the outer cone
`U• → X` of `Φ` whose arrow at the cone point is `p : U₀ → X`, and whose source is a colimit
diagram. Then `p₀ : V → X` is a monomorphism.

For a Čech nerve, `T` is the comparison of the shifted nerve `U•₊₁ → U₀` with `U• → X`. Extend `T`
to a Cartesian transformation over all of `Φ` (`exists_isCartesianTransformation_extend`). Its
source has two colimit cones: the inner one by universality and the outer one by hypothesis. So the
edge between their cone points, which is the base change `V ×_X U₀ → U₀` of `p₀` along `p`, is an
equivalence (`isEquivalenceEdge_apexEdge_of_isColimitDiagram`). Transposing the square gives the
edge that `isMonomorphism_apexEdge_of_exists` needs. -/
theorem isMonomorphism_apexEdge_of_isCartesianTransformation [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    {T : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj C}
    (hT : IsCartesianTransformation T)
    (hTt : T ≫ arrowEndpoint C 1 = simplicialJoinBifunctor.map
      (simplicialJoinInl (simplexCategoryNerve.{u}).op Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ)
    (hTs : IsColimitDiagram (T ≫ arrowEndpoint C 0))
    (hTapex : arrowVertexEquiv C (SSet.yonedaEquiv
      (simplicialJoinInr (simplexCategoryNerve.{u}).op Δ[0] ≫ T)) = baseEdge Φ (degreeVertex 0)) :
    IsMonomorphism (SSet.Edge.mk' (SSet.yonedaEquiv (apexEdge Φ))) := by
  let N := (simplexCategoryNerve.{u}).op
  let L := simplicialJoin N (Δ[0] : SSet.{u})
  have : Mono (simplicialJoinInl N (Δ[0] : SSet.{u})) :=
    LeanFormalizations.Quasicategories.mono_inl N Δ[0]
  obtain ⟨β, hβ, hβt, hβT⟩ :=
    exists_isCartesianTransformation_extend hU.1 (simplicialJoinInl N Δ[0]) Φ hT hTt
  let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (simplicialJoinInr N Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ β
  have hF : IsCartesianEdge (arrowEndpoint C 1) F := by
    have := (isCartesianTransformation_iff_cartesianEdges β).1 hβ
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (simplicialJoinInr N Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})))
    simpa only [Category.assoc] using this
  -- The source of `β` has two colimit cones.
  let Ψ := β ≫ arrowEndpoint C 0
  have hβin : IsCartesianTransformation (simplicialJoinInl L Δ[0] ≫ β) := fun e ↦ by
    simpa only [Category.assoc] using hβ (e ≫ simplicialJoinInl L Δ[0])
  have h₀ : IsColimitDiagram (simplicialJoinInl L Δ[0] ≫ Ψ) := by
    have hd : IsColimitDiagram ((simplicialJoinInl L Δ[0] ≫ β) ≫ arrowEndpoint C 1) := by
      rw [Category.assoc, hβt]; exact hΦ
    have h := isColimitDiagram_source_of_isCartesianTransformation hU hColim hβin hd
    rw [Category.assoc] at h
    exact h
  have h₁ : IsColimitDiagram
      (simplicialJoinBifunctor.map (simplicialJoinInl N Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ) := by
    dsimp only [Ψ]
    rw [← Category.assoc, hβT]
    exact hTs
  have hFs : IsEquivalenceEdge (F ≫ arrowEndpoint C 0) := by
    have h := isEquivalenceEdge_apexEdge_of_isColimitDiagram h₀ h₁
    simpa only [apexEdge, Ψ, F, Category.assoc] using h
  refine isMonomorphism_apexEdge_of_exists hU hColim hΦ
    ⟨arrowTranspose F, (isCartesianEdge_arrowTranspose_iff F).2 hF, ?_, ?_, ?_⟩
  · rw [arrowTranspose_comp_arrowEndpoint_one, ← hTapex]
    congr 2
    dsimp only [F]
    rw [← hβT]
    simp only [← Category.assoc]
    rw [δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality,
      simplicialJoinInr_naturality, Category.id_comp]
  · rw [arrowVertexEquiv_δ_zero_arrowTranspose]
    dsimp only [F, apexEdge]
    rw [Category.assoc, Category.assoc, hβt]
  · rw [arrowVertexEquiv_δ_one_arrowTranspose]
    exact hFs

/-! ### The edge `U₀ → X` of a Čech nerve -/

/-- The vertex `[0]` of `N(Δ)ᵒᵖ` goes to the vertex `[0]` of `N(Δ₊)ᵒᵖ`. -/
theorem const_degreeVertex_zero_comp_inclusion :
    (SSet.const (degreeVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      simplicialObjectAugmentationInclusion = SSet.const (augmentedSimplexVertex 0) := by
  have h := const_degreeVertex_zero_comp_forget (𝟙 augmentedSimplicialObjectIndex.{u})
  rw [AugmentedSimplicialObjectIn.forget_degree, AugmentedSimplicialObjectIn.forget_eq] at h
  simp only [Category.comp_id] at h
  exact h

/-- The edge `[0] → [-1]` of the cone `N(Δ)ᵒᵖ ⋆ Δ⁰ ≅ N(Δ₊)ᵒᵖ` is the augmentation edge. Both are
edges of `N(Δ₊)ᵒᵖ` from `[0]` to `[-1]`, and there is only one morphism between these objects. -/
theorem joinEdge_degreeVertex_zero_augmentation :
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((SSet.const (degreeVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ
        𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialObjectAugmentationIso.hom = augmentationEdgeMap := by
  let g := (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((SSet.const (degreeVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ
        𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialObjectAugmentationIso.hom
  have hv₁ : stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const (augmentedSimplexVertex 0) := by
    dsimp only [g]
    rw [← Category.assoc, δ_one_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInl_naturality, Category.assoc, simplicialObjectAugmentationIso_inl,
      const_degreeVertex_zero_comp_inclusion]
  have hv₀ : stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const augmentedEmptyVertex := by
    dsimp only [g]
    rw [← Category.assoc, δ_zero_comp_simplicialJoinStdIso_inv, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp, simplicialObjectAugmentationIso_inr]
    rfl
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have h₀ := congrArg SSet.yonedaEquiv hv₁
  have h₁ := congrArg SSet.yonedaEquiv hv₀
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h₀ h₁
  have hl : (SSet.yonedaEquiv g).left = augmentationEdge.left :=
    congrArg (fun x : ComposableArrows _ 0 ↦ x.obj 0) h₀
  have hr : (SSet.yonedaEquiv g).right = augmentationEdge.right :=
    congrArg (fun x : ComposableArrows _ 0 ↦ x.obj 0) h₁
  refine ComposableArrows.ext₁ hl hr ?_
  exact (subsingleton_augIdx_hom _ _ (by rw [hl]; exact augmentationEdge_obj_degree.{u} 0)
    (by rw [hr]; exact augmentationEdge_obj_degree.{u} 1)).elim _ _

/-- **The edge `p` in the diagram `Φ`.** If the outer cone of `Φ` is the cone of an augmented
simplicial object `W`, then the edge `[0] → X` of `Φ` is the augmentation edge `W₀ → W₋₁`. -/
theorem baseEdge_degreeVertex_zero_eq
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C} {W : AugmentedSimplicialObjectIn C}
    (hW : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W) :
    baseEdge Φ (degreeVertex 0) = augmentationEdgeMap ≫ W := by
  have hmap : simplicialJoinBifunctor.map
      (((SSet.const (degreeVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ simplicialJoinInl _ Δ[0]) ×ₘ
        𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinBifunctor.map ((SSet.const (degreeVertex.{u} 0) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ
        𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
    rw [← Functor.map_comp, prod_comp, Category.comp_id]
  rw [baseEdge, hmap, Category.assoc, hW, augmentedSimplicialObjectConeEquiv_apply,
    ← joinEdge_degreeVertex_zero_augmentation]
  simp only [Category.assoc]

/-- For a Čech nerve `W` of `p` (`IsCechNerveOf W p`), the edge `[0] → X` of `Φ` is `p`. -/
theorem baseEdge_degreeVertex_zero_eq_of_isCechNerveOf
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C} {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌}
    {p : SSet.Edge c d} (hW : IsCechNerveOf W p)
    (hΦ : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W) :
    baseEdge Φ (degreeVertex 0) = SSet.yonedaEquiv.symm p.edge := by
  rw [baseEdge_degreeVertex_zero_eq hΦ, augmentationEdgeMap_comp, hW.2]

/-! ### The object `p₀` of `C_{/X}` -/

/-- The vertex `overcategoryVertex f` of `C_{/d}` is the edge `f`, read as a map `Δ⁰ ⋆ Δ⁰ ⟶ C`. -/
theorem _root_.HigherToposTheory.simplicialOvercategoryVertexEquiv_overcategoryVertex
    {C : SSet.{u}} {c d : C _⦋0⦌}
    (f : SSet.Edge c d) :
    (simplicialOvercategoryVertexEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
      (overcategoryVertex f)).val = (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm f.edge := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryIsoShared_homEquiv]
  have h1 : SSet.yonedaEquiv.symm (overcategoryVertex f) ≫
      (simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).hom =
      SSet.const (sharedOvercategoryVertex f) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, overcategoryVertex]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryIsoShared (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).inv_hom_id
      (op ⦋0⦌)) _
  erw [h1, ← LeanFormalizations.Quasicategories.overcategoryConeDiagram_homEquiv,
    Equiv.symm_apply_apply]
  exact overcategoryConeDiagram_sharedOvercategoryVertex f

variable {K : SSet.{u}} in
/-- The edge `p₀ : V → X` of `Φ`, as an edge of `C` ending at the outer cone point `X`. -/
@[expose] def apexEdgeToTarget
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    SSet.Edge (C.δ 1 (SSet.yonedaEquiv (apexEdge Φ))) (target Φ) :=
  SSet.Edge.mk (SSet.yonedaEquiv (apexEdge Φ)) rfl (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, apexEdge]
    simp only [← Category.assoc]
    rw [δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality, Category.id_comp])

variable {K : SSet.{u}} in
/-- **The object `p₀` of `C_{/X}` is the edge `p₀`.** The cone point `apex Φ` of the diagram over
`X` is the vertex of `C_{/X}` given by the edge `apexEdge Φ` (`overcategoryVertex`). -/
theorem apex_eq_overcategoryVertex
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    apex Φ = overcategoryVertex (apexEdgeToTarget Φ) := by
  apply (simplicialOvercategoryVertexEquiv (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, simplicialOvercategoryVertexEquiv_apply_val,
    apex, Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality,
    simplicialOvercategoryHomEquiv_overDiagram]
  change _ = (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (apexEdge Φ))
  rw [Equiv.symm_apply_apply, apexEdge, Iso.hom_inv_id_assoc]

private theorem isMonomorphism_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    {e : SSet.Edge x y} {e' : SSet.Edge x' y'} (h : e.edge = e'.edge) (he : IsMonomorphism e) :
    IsMonomorphism e' := by
  have hx : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  have hy : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst hx; subst hy
  rwa [show e' = e from SSet.Edge.ext h.symm]

variable {K : SSet.{u}} in
/-- The edge `k → X` of `Φ`, as an edge of `C` ending at the outer cone point `X`. -/
@[expose] def baseEdgeToTarget
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) : SSet.Edge (C.δ 1 (SSet.yonedaEquiv (baseEdge Φ k))) (target Φ) :=
  SSet.Edge.mk (SSet.yonedaEquiv (baseEdge Φ k)) rfl (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, baseEdge]
    simp only [← Category.assoc]
    rw [δ_zero_comp_simplicialJoinStdIso_inv, simplicialJoinInr_naturality, Category.id_comp])

variable {K : SSet.{u}} in
/-- **The object at a vertex of the diagram over `X` is its edge.** The object `base Φ k` of
`C_{/X}` is the vertex given by the edge `k → X` of `Φ` (`overcategoryVertex`). -/
theorem base_eq_overcategoryVertex
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) : base Φ k = overcategoryVertex (baseEdgeToTarget Φ k) := by
  apply (simplicialOvercategoryVertexEquiv (SSet.const (target Φ) : (Δ[0] : SSet.{u}) ⟶ C)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, simplicialOvercategoryVertexEquiv_apply_val,
    simplicialOvercategoryHomEquiv_base Φ rfl k]
  change _ = (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (baseEdge Φ k))
  rw [Equiv.symm_apply_apply, baseEdge, Iso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp,
    prod_comp, Category.comp_id]

private theorem overcategoryVertex_congr {C : SSet.{u}} {a a' d : C _⦋0⦌} {f : SSet.Edge a d}
    {f' : SSet.Edge a' d} (h : f.edge = f'.edge) : overcategoryVertex f = overcategoryVertex f' := by
  have ha : a = a' := by rw [← f.src_eq, h, f'.src_eq]
  subst ha
  rw [show f = f' from SSet.Edge.ext h]

/-- **The object `p` of `C_{/X}` in clause (2).** For a Čech nerve `W` of `p : c → d` and a
diagram `Φ` whose outer cone is the cone of `W`, the outer cone point of `Φ` is `d`, and the
object `base Φ [0]` of `C_{/X}` is `p`, regarded as an edge into the outer cone point. -/
theorem base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C} {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌}
    {p : SSet.Edge c d} (hW : IsCechNerveOf W p)
    (hΦ : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W) :
    ∃ h : d = target Φ, base Φ (degreeVertex 0) = overcategoryVertex (p.ofEq rfl h) := by
  have hedge : (baseEdgeToTarget Φ (degreeVertex 0)).edge = p.edge := by
    change SSet.yonedaEquiv (baseEdge Φ (degreeVertex 0)) = p.edge
    rw [baseEdge_degreeVertex_zero_eq_of_isCechNerveOf hW hΦ, Equiv.apply_symm_apply]
  have h : d = target Φ := by
    rw [← p.tgt_eq, ← hedge]
    exact (baseEdgeToTarget Φ (degreeVertex 0)).tgt_eq
  exact ⟨h, (base_eq_overcategoryVertex Φ _).trans (overcategoryVertex_congr hedge)⟩

variable {K : SSet.{u}} in
/-- `p₀` is `(-1)`-truncated in `C_{/X}` exactly when the edge `p₀` is a monomorphism of `C`. -/
theorem isTruncatedObject_apex_iff [C.Quasicategory]
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    IsTruncatedObject (-1) (apex Φ) ↔ IsMonomorphism (SSet.Edge.mk' (SSet.yonedaEquiv (apexEdge Φ))) := by
  rw [apex_eq_overcategoryVertex, ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
  exact ⟨isMonomorphism_of_edge_eq rfl, isMonomorphism_of_edge_eq rfl⟩

/-- **HTT Proposition 6.2.3.4, first part, for a Čech nerve, given its shifted nerve.** Let `C` have
universal `N(Δ)ᵒᵖ`-indexed colimits and all `N(Δ)ᵒᵖ`-indexed colimits. Let `W` be a Čech nerve of
`p : U₀ → X`, and let `Φ` be a diagram `U• → V → X` whose inner cone is a colimit diagram and whose
outer cone is the cone of `W`, as built by `exists_of_isColimitDiagram`. Suppose there is a
Cartesian transformation `T` over the cone of `W` whose arrow at the cone point is `p` and whose
source is a colimit diagram. Then `p₀ : V → X` is `(-1)`-truncated in `C_{/X}`, that is, a
monomorphism.

For a Čech nerve, `T` is the comparison of the shifted nerve `U•₊₁ → U₀` with `W`
(`AugmentedSimplicialObjectIn.decalageTransformation` in `Chapter6/CechDecalage`). Its source is
split, hence a colimit diagram by HTT Lemma 6.1.3.16; it is Cartesian by
`AugmentedSimplicialObjectIn.isCartesianTransformation_decalageTransformation_of_isCechNerve`
(`Chapter6/CechShiftedSquares`). No effectiveness hypothesis is used. -/
theorem isTruncatedObject_apex_of_isCechNerveOf [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {W : AugmentedSimplicialObjectIn C} {c d : C _⦋0⦌} {p : SSet.Edge c d} (hW : IsCechNerveOf W p)
    {Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
      (Δ[0] : SSet.{u}) ⟶ C}
    (hΦ : IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ))
    (hout : simplicialJoinBifunctor.map (simplicialJoinInl _ Δ[0] ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Φ =
      augmentedSimplicialObjectConeEquiv C W)
    (hT : ∃ T : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶
        (ihom (Δ[1] : SSet.{u})).obj C,
      IsCartesianTransformation T ∧
      T ≫ arrowEndpoint C 1 = augmentedSimplicialObjectConeEquiv C W ∧
      IsColimitDiagram (T ≫ arrowEndpoint C 0) ∧
      arrowVertexEquiv C (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ T)) =
        SSet.yonedaEquiv.symm p.edge) :
    IsTruncatedObject (-1) (apex Φ) := by
  obtain ⟨T, hTc, hTt, hTs, hTa⟩ := hT
  rw [isTruncatedObject_apex_iff]
  exact isMonomorphism_apexEdge_of_isCartesianTransformation hU hColim hΦ hTc
    (hTt.trans hout.symm) hTs
    (hTa.trans (baseEdge_degreeVertex_zero_eq_of_isCechNerveOf hW hout).symm)

end CechTruncation

end

end HigherToposTheory
