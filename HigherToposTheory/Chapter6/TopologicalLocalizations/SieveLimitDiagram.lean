module

public import HigherToposTheory.Chapter6.PresheafConnectivity
public import HigherToposTheory.Chapter6.SheafPlusUnit
public import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheaf

import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.PresheafConnectivity
import all HigherToposTheory.Chapter6.SheafPlusUniversalProperty
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusDiagonal
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheaf

/-!
# The sieve-limit comparison diagram of HTT Remark 6.2.2.15

Part of [HTT Remark 6.2.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=600)
(April 9, 2017, printed p. 582). Let `C` be an ∞-category, `c` a vertex of `C`, and
`S = C⁽⁰⁾_{/c} ⊆ C_{/c}` a sieve on `c`, with `v₀ = id_c` the final vertex of `C_{/c}`.

- `sieveConeToOver`: the canonical cocone `S^▷ ⟶ C_{/c}` sending `S` by inclusion, the cone point
  to `id_c`, and projecting to `C` as the canonical cocone `sieveCocone c S`.
- `overSieveValueCone`: for any presheaf `G` on `C_{/c}`, the induced cone in `spaces` with base
  `G|_S` and apex `G(id_c)`. When `G = F|_{C_{/c}}`, this equals `sieveValueCone F c S`.
- `overSieveLimitCone` and `overSieveLimitFunctor`: the universal limit cone in
  `Fun(P(C_{/c}), spaces)` over `G ↦ G|_S` and its apex functor
  `G ↦ lim_{D ∈ S} G(D) : P(C_{/c}) ⟶ spaces`.
- `overSieveLimitComparisonHomotopy` and `overSieveLimitComparisonAt`: the natural transformation
  `G(id_c) ⟶ lim_{D ∈ S} G(D)` induced by the universal cone morphism from `overSieveValueCone` to
  `overSieveLimitCone`, with `isIso_overSieveLimitComparisonAt_iff` showing it is an equivalence if
  and only if `overSieveValueCone c S G` is a limit diagram, and `overSieveLimitComparisonAt_naturality`
  showing naturality in `h(P(C_{/c}))`.
- `sieveLimitDiagram_leftSquare`, `sieveLimitDiagram_rightSquare`, `sieveLimitDiagram_topComposite`,
  `sieveLimitDiagram_bottomComposite`, `sieveLimitDiagram_outerRectangle`: for a covering sieve `S`
  and `F ∈ P(C)`, the commutative diagram in `h(spaces)` comparing
  `F(c) ⟶ F₀(id_c) ⟶ F†(c)` with `lim_S F(D) ⟶ lim_S F₀(D) ⟶ lim_S F†(D)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory.CoveringSievePlus
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : SSet.{u}}

/-! ### The canonical cone `S^▷ ⟶ C_{/c}` -/

private theorem bookJoinStdIso_zero_zero_eq :
    HigherToposTheory.simplicialJoinStdIso.{u} 0 0 =
      LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0 := by
  apply Iso.ext
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · exact (HigherToposTheory.simplicialJoinStdIso_inl 0 0).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
  · exact (HigherToposTheory.simplicialJoinStdIso_inr 0 0).trans
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm

private theorem overcategoryHomEquiv_overcategoryVertex {a d : C _⦋0⦌} (f : C.Edge a d) :
    (simplicialOvercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) Δ[0]
        (SSet.yonedaEquiv.symm (overcategoryVertex f))).val =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        SSet.yonedaEquiv.symm f.edge := by
  have h1 : SSet.yonedaEquiv ((HigherToposTheory.simplicialJoinStdIso.{u} 0 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) Δ[0]
        (SSet.yonedaEquiv.symm (overcategoryVertex f))).val) = f.edge :=
    overVertexEdgeStruct_overcategoryVertex f
  have h2 := SSet.yonedaEquiv.injective (h1.trans (Equiv.apply_symm_apply _ f.edge).symm)
  rw [bookJoinStdIso_zero_zero_eq] at h2
  have h3 := congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫ ·) h2
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h3

/-- The canonical cocone `S^▷ ⟶ C_{/c}` sending `S` by inclusion and the cone point to `id_c`,
built by collapsing the two copies of `Δ[0]` in `(S ⋆ Δ[0]) ⋆ Δ[0] ≅ S ⋆ Δ[1]` via `σ₀ : Δ[1] ⟶ Δ[0]`. -/
def sieveConeToOver (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightCone (S.subcomplex : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) := by
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  let σ₀ : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.map (SimplexCategory.σ (0 : Fin 1))
  let collapse : LeanFormalizations.Quasicategories.simplicialJoin (simplicialRightCone K) Δ[0] ⟶
      simplicialRightCone K :=
    (simplicialJoinAssociator K Δ[0] Δ[0]).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ σ₀))
  refine (simplicialOvercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
    (simplicialRightCone K)).symm ⟨collapse ≫ sieveCocone c S, ?_⟩
  have hinr : LeanFormalizations.Quasicategories.simplicialJoinInr (simplicialRightCone K) Δ[0] ≫
      collapse = simplicialRightConePoint.app K := by
    dsimp only [collapse]
    have h1 : LeanFormalizations.Quasicategories.simplicialJoinInr
          (LeanFormalizations.Quasicategories.simplicialJoin K Δ[0]) Δ[0] =
        LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ×ₘ 𝟙 Δ[0]) := by
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
    have h2 : LeanFormalizations.Quasicategories.simplicialJoinInr K
          (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 K ×ₘ ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫ σ₀)) =
        ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫ σ₀) ≫
          LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] :=
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K) _
    change LeanFormalizations.Quasicategories.simplicialJoinInr
        (LeanFormalizations.Quasicategories.simplicialJoin K Δ[0]) Δ[0] ≫ _ = _
    rw [h1, Category.assoc,
      ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _),
      LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator, h2]
    have hpt : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫ σ₀ = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, hpt, Category.id_comp]
    rfl
  change (LeanFormalizations.Quasicategories.simplicialJoinInr (simplicialRightCone K) Δ[0] ≫
    collapse) ≫ sieveCocone c S = _
  rw [hinr]
  exact sieveCocone_point c S

theorem sieveConeToOver_diagram (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConeDiagram.app (S.subcomplex : SSet.{u}) ≫ sieveConeToOver c S =
      S.subcomplex.ι := by
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  apply (simplicialOvercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) K).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, sieveConeToOver, Equiv.apply_symm_apply]
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] ×ₘ 𝟙 Δ[0]) ≫
    ((simplicialJoinAssociator K Δ[0] Δ[0]).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin 1))))) ≫ sieveCocone c S = sieveCocone c S
  rw [← Category.assoc, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  have hpt : LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) = 𝟙 Δ[0] :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hpt, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem sieveConeToOver_point (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConePoint.app (S.subcomplex : SSet.{u}) ≫ sieveConeToOver c S =
      SSet.const (overcategoryVertex (Edge.id c)) := by
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  apply (simplicialOvercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) Δ[0]).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality, sieveConeToOver, Equiv.apply_symm_apply]
  have hL : (simplicialOvercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) Δ[0]
      (SSet.const (overcategoryVertex (Edge.id c)))).val =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.const c := by
    rw [← SSet.yonedaEquiv_symm_zero (overcategoryVertex (Edge.id c)),
      overcategoryHomEquiv_overcategoryVertex]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change C.σ (0 : Fin 1) c = SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const c)
    rw [stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rw [hL]
  have hnat : LeanFormalizations.Quasicategories.simplicialJoinInr K
        (LeanFormalizations.Quasicategories.simplicialJoin Δ[0] Δ[0]) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin 1)))) =
      ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] :=
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K) _
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ×ₘ 𝟙 Δ[0]) ≫
    ((simplicialJoinAssociator K Δ[0] Δ[0]).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin 1))))) ≫ sieveCocone c S = _
  rw [← Category.assoc, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator, hnat,
    Category.assoc, Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) (sieveCocone_point c S)

@[reassoc]
theorem sieveConeToOver_projection (c : C _⦋0⦌) (S : ObjectSieve c) :
    sieveConeToOver c S ≫ simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) =
      (simplicialOvercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) _
        S.subcomplex.ι).val := by
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  have hproj := simplicialOvercategoryProjection_homEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
    (sieveConeToOver c S)
  rw [hproj, sieveConeToOver, Equiv.apply_symm_apply]
  change LeanFormalizations.Quasicategories.simplicialJoinInl
      (LeanFormalizations.Quasicategories.simplicialJoin K Δ[0]) Δ[0] ≫
    ((simplicialJoinAssociator K Δ[0] Δ[0]).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin 1))))) ≫ sieveCocone c S = sieveCocone c S
  rw [← Category.assoc, ← Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  have hpt : LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) = 𝟙 Δ[0] :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hpt, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem projection_overcategoryVertex_id (c : C _⦋0⦌) :
    (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
      (overcategoryVertex (Edge.id c)) = c := by
  have h : (SSet.const (overcategoryVertex (Edge.id c)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      simplicialOvercategoryProjection (SSet.const c) = SSet.const c := by
    rw [← SSet.yonedaEquiv_symm_zero (overcategoryVertex (Edge.id c))]
    have hproj := simplicialOvercategoryProjection_homEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm (overcategoryVertex (Edge.id c)))
    rw [hproj, overcategoryHomEquiv_overcategoryVertex]
    change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫
        SSet.yonedaEquiv.symm (Edge.id c).edge = SSet.const c
    have hδ : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom =
        stdSimplex.δ (1 : Fin 2) := by
      rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      apply congrArg SSet.stdSimplex.map
      ext j; fin_cases j; rfl
    rw [← Category.assoc, hδ, stdSimplex.δ_comp_yonedaEquiv_symm, (Edge.id c).src_eq]
    exact SSet.yonedaEquiv_symm_zero c
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_const, SSet.const_comp, SSet.yonedaEquiv_const] at h'
  exact h'

/-! ### Value cones and the universal sieve-limit functor on `P(C_{/c})` -/

private abbrev ULiftU := SSet.uliftFunctor.{u + 1, u}

private theorem printedYonedaLiftedConeIso_point (K : SSet.{u}) :
    simplicialLeftConePoint.app (ULiftU.{u}.obj K) ≫ (printedYonedaLiftedConeIso K).inv =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ ULiftU.{u}.map (simplicialLeftConePoint.app K) := by
  rw [Iso.comp_inv_eq, Category.assoc]
  have h : ULiftU.{u}.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫
      (uliftStdJoinIso.{u, u + 1} ⦋0⦌ K).hom =
    (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialJoinInl (Δ[0] : SSet.{u + 1}) (ULiftU.{u}.obj K) :=
    uliftStdJoinIso_inl.{u, u + 1} ⦋0⦌ K
  change simplicialJoinInl (Δ[0] : SSet.{u + 1}) (ULiftU.{u}.obj K) =
    (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
      ULiftU.{u}.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫ (uliftStdJoinIso.{u, u + 1} ⦋0⦌ K).hom
  rw [h, Iso.inv_hom_id_assoc]

private theorem oppositeCoconeDiagram_point {K X : SSet.{u}}
    (f : simplicialRightCone K ⟶ X) {x : X _⦋0⦌}
    (hx : simplicialRightConePoint.app K ≫ f = SSet.const x) :
    simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram f =
      SSet.const (opObjEquiv.symm x) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  have hpt : (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ simplicialLeftConePoint.app K.op =
      opFunctor.map (simplicialRightConePoint.app K) ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).hom := by
    have h1 := LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr K (Δ[0] : SSet.{u})
    have h2 : (oppositeUnderJoinSimplexIso K ⦋0⦌).hom =
        (simplicialJoinOpIso K Δ[0]).hom ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            ((stdSimplex.opIso.{u} ⦋0⦌).hom ×ₘ 𝟙 K.op) := rfl
    change (stdSimplex.opIso.{u} ⦋0⦌).hom ≫
        LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op =
      opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) ≫
        (oppositeUnderJoinSimplexIso K ⦋0⦌).hom
    rw [h2, ← Category.assoc, h1, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality]
  have h2 : (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ simplicialLeftConePoint.app K.op ≫
      oppositeCoconeDiagram f = opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := by
    rw [← Category.assoc, hpt, oppositeCoconeDiagram, Category.assoc, Iso.hom_inv_id_assoc,
      ← opFunctor.map_comp, hx]
  let pt0 : (Δ[0] : SSet.{u}).op _⦋0⦌ := opObjEquiv.symm (SSet.yonedaEquiv (𝟙 Δ[0]))
  have h0 : (stdSimplex.opIso.{u} ⦋0⦌).hom.app (op ⦋0⦌) pt0 = SSet.yonedaEquiv (𝟙 Δ[0]) :=
    stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _
  have h3 := ConcreteCategory.congr_hom (congr_app h2 (op ⦋0⦌)) pt0
  have h4 : (opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).app (op ⦋0⦌) pt0 =
      opObjEquiv.symm x := by
    change opObjEquiv.symm ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 Δ[0]))) = opObjEquiv.symm x
    exact congrArg opObjEquiv.symm (SSet.yonedaEquiv_const x)
  rw [NatTrans.comp_app, types_comp_apply, h0, h4] at h3
  exact h3

private theorem uliftStdIso_inv_map_const {X : SSet.{u}} (x : X _⦋0⦌) :
    (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ ULiftU.{u}.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      SSet.const (ULift.up x : (ULiftU.{u}.obj X) _⦋0⦌) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  change ULift.up ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌) _) = ULift.up x
  congr 1
  have hpt : ∀ a : (Δ[0] : SSet.{u}) _⦋0⦌,
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌) a = x := fun a ↦ by
    have ha : a = SSet.yonedaEquiv (𝟙 Δ[0]) :=
      stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _
    rw [ha]
    exact SSet.yonedaEquiv_const x
  exact hpt _

/-- The cone on `U(Sᵒᵖ)` in `spaces` associated to any presheaf `G` on `C_{/c}`, with base `G|_S`
and apex `G(id_c)`. -/
def overSieveValueCone (c : C _⦋0⦌) (S : ObjectSieve c)
    (G : (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (S.subcomplex : SSet.{u}).op) ⟶
      spaces.{u} :=
  (printedYonedaLiftedConeIso (S.subcomplex : SSet.{u}).op).inv ≫
    ULiftU.{u}.map (oppositeCoconeDiagram (sieveConeToOver c S)) ≫
    presheaves.vertexEquiv _ G

theorem overSieveValueCone_diagram (c : C _⦋0⦌) (S : ObjectSieve c)
    (G : (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌) :
    simplicialLeftConeDiagram.app _ ≫ overSieveValueCone c S G =
      presheaves.vertexEquiv _ ((restrict S.subcomplex.ι).app (op ⦋0⦌) G) := by
  unfold overSieveValueCone
  rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Category.assoc, ← Functor.map_comp]
  change ULiftU.{u}.map (simplicialJoinInr Δ[0] _ ≫ oppositeCoconeDiagram (sieveConeToOver c S)) ≫
      presheaves.vertexEquiv _ G = _
  rw [oppositeCoconeDiagram_restrict]
  erw [sieveConeToOver_diagram]
  rw [restrict_vertex]

theorem overSieveValueCone_point (c : C _⦋0⦌) (S : ObjectSieve c)
    (G : (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌) :
    simplicialLeftConePoint.app _ ≫ overSieveValueCone c S G =
      SSet.const ((presheaves.evaluation (overcategoryVertex (Edge.id c))).app (op ⦋0⦌) G) := by
  unfold overSieveValueCone
  rw [← Category.assoc, printedYonedaLiftedConeIso_point, Category.assoc,
    ← Category.assoc (ULiftU.{u}.map _), ← Functor.map_comp,
    oppositeCoconeDiagram_point _ (sieveConeToOver_point c S),
    ← Category.assoc, uliftStdIso_inv_map_const, SSet.const_comp, presheaves.evaluation_vertex]

/-- For a presheaf `F` on `C`, `overSieveValueCone` of `F|_{C_{/c}}` is `sieveValueCone F c S`. -/
theorem overSieveValueCone_restrict (c : C _⦋0⦌) (S : ObjectSieve c) (F : (presheaves C) _⦋0⦌) :
    overSieveValueCone c S
        ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app
          (op ⦋0⦌) F) =
      sieveValueCone F c S := by
  unfold overSieveValueCone sieveValueCone
  rw [restrict_vertex, ← Category.assoc (ULiftU.{u}.map _), ← Functor.map_comp,
    ← oppositeCoconeDiagram_postcomp, sieveConeToOver_projection]
  rfl

/-- The universal evaluation map `U(Aᵒᵖ) ⟶ Fun(P(A), spaces)` sending `a ↦ ev_a`. -/
private def presheafEvalFamily (A : SSet.{u}) :
    ULiftU.{u}.obj A.op ⟶ functorSimplicialSet (presheaves A) spaces.{u} :=
  curry ((β_ (presheaves A) (ULiftU.{u}.obj A.op)).hom ≫
    uncurry (𝟙 ((ihom (ULiftU.{u}.obj A.op)).obj spaces.{u})))

private theorem presheafEvalFamily_eval (A : SSet.{u}) (G : (presheaves A) _⦋0⦌) :
    presheafEvalFamily A ≫ evalAtVertex G spaces.{u} = presheaves.vertexEquiv A G := by
  have hvertex : presheaves.vertexEquiv A G =
      (SSet.functionSpaceVertexEquiv (ULiftU.{u}.obj A.op) spaces.{u}).symm G := by
    apply (SSet.functionSpaceVertexEquiv _ spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    exact (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm.trans
      (Equiv.symm_apply_apply _ _)
  rw [hvertex]
  change curry ((β_ (presheaves A) (ULiftU.{u}.obj A.op)).hom ≫
      uncurry (𝟙 ((ihom (ULiftU.{u}.obj A.op)).obj spaces.{u}))) ≫ evalAtVertex G spaces.{u} = _
  rw [comp_evalAtVertex, uncurry_curry]
  apply (SSet.functionSpaceVertexEquiv _ spaces.{u}).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  let e := isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (lift (SSet.const G) (𝟙 _) ≫ (β_ (presheaves A) _).hom ≫
      uncurry (𝟙 ((ihom (ULiftU.{u}.obj A.op)).obj spaces.{u}))) ≫ 𝟙 _)) = SSet.yonedaEquiv.symm G
  rw [Equiv.symm_apply_apply, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, curry', uncurry_curry]
  have h1 : uncurry (SSet.yonedaEquiv.symm G : (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (ULiftU.{u}.obj A.op)).obj spaces.{u}) =
      (ULiftU.{u}.obj A.op ◁ (SSet.yonedaEquiv.symm G : (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (ULiftU.{u}.obj A.op)).obj spaces.{u})) ≫
        uncurry (𝟙 ((ihom (ULiftU.{u}.obj A.op)).obj spaces.{u})) := by
    rw [← uncurry_natural_left, Category.comp_id]
  change _ = uncurry (SSet.yonedaEquiv.symm G : (Δ[0] : SSet.{u + 1}) ⟶
      (ihom (ULiftU.{u}.obj A.op)).obj spaces.{u})
  rw [h1]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [rightUnitor_hom]
    exact (whiskerLeft_fst _ _).symm
  · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem presheafEvalFamily_vertex (A : SSet.{u}) (a : A _⦋0⦌) :
    (SSet.const (ULift.up (opObjEquiv.symm a) : (ULiftU.{u}.obj A.op) _⦋0⦌) :
        (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ presheafEvalFamily A =
      SSet.const (functionSpaceVertexEquiv (presheaves A) spaces.{u} (presheaves.evaluation a)) := by
  apply uncurry_injective
  rw [presheafEvalFamily, uncurry_natural_left, uncurry_curry]
  have hR : uncurry (SSet.const (functionSpaceVertexEquiv (presheaves A) spaces.{u}
      (presheaves.evaluation a)) : (Δ[0] : SSet.{u + 1}) ⟶ _) =
      fst (presheaves A) Δ[0] ≫ presheaves.evaluation a := by
    apply curry_injective
    rw [curry_uncurry]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  rw [hR, presheaves.evaluation, evalAtVertex, PointwiseIsomorphisms.evaluation,
    uncurry_id_eq_ev, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The universal diagram `U(Sᵒᵖ) ⟶ Fun(P(C_{/c}), spaces)` sending `d ∈ S` to evaluation at `d`. -/
def overSieveDiagramFamily (c : C _⦋0⦌) (S : ObjectSieve c) :
    (SSet.uliftFunctor.{u + 1, u}).obj (S.subcomplex : SSet.{u}).op ⟶
      functorSimplicialSet (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))
        spaces.{u} :=
  ULiftU.{u}.map (opFunctor.map S.subcomplex.ι) ≫ presheafEvalFamily _

/-- The universal value cone `(U(Sᵒᵖ))^◁ ⟶ Fun(P(C_{/c}), spaces)` whose evaluation at `G` is
`overSieveValueCone c S G` and whose apex is evaluation at `id_c`. -/
def overSieveValueConeUniversal (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (S.subcomplex : SSet.{u}).op) ⟶
      functorSimplicialSet (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))
        spaces.{u} :=
  (printedYonedaLiftedConeIso (S.subcomplex : SSet.{u}).op).inv ≫
    ULiftU.{u}.map (oppositeCoconeDiagram (sieveConeToOver c S)) ≫ presheafEvalFamily _

theorem overSieveValueConeUniversal_diagram (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialLeftConeDiagram.app _ ≫ overSieveValueConeUniversal c S =
      overSieveDiagramFamily c S := by
  unfold overSieveValueConeUniversal overSieveDiagramFamily
  rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Category.assoc, ← Functor.map_comp]
  change ULiftU.{u}.map (simplicialJoinInr Δ[0] _ ≫ oppositeCoconeDiagram (sieveConeToOver c S)) ≫
      presheafEvalFamily _ = _
  rw [oppositeCoconeDiagram_restrict]
  erw [sieveConeToOver_diagram]

theorem overSieveValueConeUniversal_point (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialLeftConePoint.app _ ≫ overSieveValueConeUniversal c S =
      SSet.const (functionSpaceVertexEquiv _ spaces.{u}
        (presheaves.evaluation (overcategoryVertex (Edge.id c)))) := by
  unfold overSieveValueConeUniversal
  rw [← Category.assoc, printedYonedaLiftedConeIso_point, Category.assoc,
    ← Category.assoc (ULiftU.{u}.map _), ← Functor.map_comp,
    oppositeCoconeDiagram_point _ (sieveConeToOver_point c S),
    ← Category.assoc, uliftStdIso_inv_map_const, presheafEvalFamily_vertex]

theorem overSieveValueConeUniversal_eval (c : C _⦋0⦌) (S : ObjectSieve c)
    (G : (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌) :
    overSieveValueConeUniversal c S ≫ evalAtVertex G spaces.{u} =
      overSieveValueCone c S G := by
  unfold overSieveValueConeUniversal overSieveValueCone
  rw [Category.assoc, Category.assoc, presheafEvalFamily_eval]

private instance small_ulift_op (K : SSet.{u}) : FunctorToTypes.Small.{u} (ULiftU.{u}.obj K.op) :=
  fun _ ↦ small_ulift _

/-- The universal limit cone `(U(Sᵒᵖ))^◁ ⟶ Fun(P(C_{/c}), spaces)` extending
`overSieveDiagramFamily c S`. Its apex is `overSieveLimitFunctor c S`. -/
def overSieveLimitCone (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj (S.subcomplex : SSet.{u}).op) ⟶
      functorSimplicialSet (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))
        spaces.{u} :=
  (presheaves.exists_limitDiagram_functorSpaces (overSieveDiagramFamily c S)).choose

theorem overSieveLimitCone_diagram (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialLeftConeDiagram.app _ ≫ overSieveLimitCone c S = overSieveDiagramFamily c S :=
  (presheaves.exists_limitDiagram_functorSpaces (overSieveDiagramFamily c S)).choose_spec.1

theorem isLimitDiagram_overSieveLimitCone (c : C _⦋0⦌) (S : ObjectSieve c) :
    IsLimitDiagram (overSieveLimitCone c S) :=
  (presheaves.exists_limitDiagram_functorSpaces (overSieveDiagramFamily c S)).choose_spec.2

/-- **The sieve-limit functor `G ↦ lim_{D ∈ S} G(D) : P(C_{/c}) ⟶ spaces`.** -/
def overSieveLimitFunctor (c : C _⦋0⦌) (S : ObjectSieve c) :
    presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ⟶ spaces.{u} :=
  (SSet.functionSpaceVertexEquiv _ spaces.{u}).symm
    (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ overSieveLimitCone c S))

theorem overSieveLimitCone_point (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialLeftConePoint.app _ ≫ overSieveLimitCone c S =
      SSet.const (functionSpaceVertexEquiv _ spaces.{u} (overSieveLimitFunctor c S)) := by
  unfold overSieveLimitFunctor
  rw [Equiv.apply_symm_apply]
  have h := SSet.yonedaEquiv_symm_zero
    (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ overSieveLimitCone c S))
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- Evaluating `overSieveLimitCone c S` at `G ∈ P(C_{/c})` gives a limit cone in `spaces` over
`G|_S` with apex `(overSieveLimitFunctor c S)(G)`. -/
theorem isLimitDiagram_overSieveLimitCone_eval (c : C _⦋0⦌) (S : ObjectSieve c)
    (G : (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌) :
    let q := overSieveLimitCone c S ≫ evalAtVertex G spaces.{u}
    simplicialLeftConeDiagram.app _ ≫ q =
        presheaves.vertexEquiv _ ((restrict S.subcomplex.ι).app (op ⦋0⦌) G) ∧
      simplicialLeftConePoint.app _ ≫ q =
        SSet.const ((overSieveLimitFunctor c S).app (op ⦋0⦌) G) ∧
      IsLimitDiagram q := by
  refine ⟨?_, ?_, (presheaves.isLimitDiagram_functorSpaces_iff _).1
    (isLimitDiagram_overSieveLimitCone c S) G⟩
  · rw [← Category.assoc, overSieveLimitCone_diagram, overSieveDiagramFamily, Category.assoc,
      presheafEvalFamily_eval, restrict_vertex]
  · rw [← Category.assoc, overSieveLimitCone_point, SSet.const_comp]
    congr 1
    exact eval_functionSpaceVertex (overSieveLimitFunctor c S) G

/-- For a presheaf `F` on `C`, `(overSieveLimitFunctor c S)(F|_{C_{/c}})` is the limit of `F`
over the sieve `S` in the sense of `IsSieveLimit`. -/
theorem isSieveLimit_overSieveLimitFunctor_restrict (c : C _⦋0⦌) (S : ObjectSieve c)
    (F : (presheaves C) _⦋0⦌) :
    IsSieveLimit S F ((overSieveLimitFunctor c S).app (op ⦋0⦌)
      ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app
        (op ⦋0⦌) F)) := by
  obtain ⟨hdiag, hpt, hlim⟩ := isLimitDiagram_overSieveLimitCone_eval c S
    ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app
      (op ⦋0⦌) F)
  unfold IsSieveLimit
  refine ⟨overSieveLimitCone c S ≫ evalAtVertex _ spaces.{u}, ?_, hpt, hlim⟩
  rw [hdiag, sieveRestrictionDiagram, restrict_vertex, restrict_vertex, restrict_vertex,
    ← Category.assoc, ← Functor.map_comp, ← opFunctor.map_comp]

/-! ### The canonical natural transformation `G(id_c) ⟶ lim_{D ∈ S} G(D)` -/

section ConeComparison

private abbrev coneVertex' {K D : SSet.{u + 1}} {p : K ⟶ D}
    (c : simplicialLeftCone K ⟶ D) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    (simplicialOvercategory p) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩

private theorem simplicialOvercategoryProjection_coneVertex' {K D : SSet.{u + 1}} {p : K ⟶ D}
    (c : simplicialLeftCone K ⟶ D) (hc : simplicialLeftConeDiagram.app K ≫ c = p) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) (coneVertex' c hc) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c) := by
  have h0 : SSet.yonedaEquiv.symm (coneVertex' c hc) ≫ simplicialOvercategoryProjection p =
      simplicialLeftConePoint.app K ≫ c := by
    rw [simplicialOvercategoryProjection_homEquiv]
    have hv : (simplicialOvercategoryHomEquiv p Δ[0]
        (SSet.yonedaEquiv.symm (coneVertex' c hc))).val = c := by
      have h1 := simplicialOvercategoryVertexEquiv_apply_val p (coneVertex' c hc)
      rw [coneVertex', Equiv.apply_symm_apply] at h1
      exact h1.symm
    rw [hv]
    rfl
  have h1 := congrArg SSet.yonedaEquiv h0
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

private theorem exists_coneEdge {K D : SSet.{u + 1}} [D.Quasicategory] {p : K ⟶ D}
    (c q : simplicialLeftCone K ⟶ D)
    (hc : simplicialLeftConeDiagram.app K ≫ c = p)
    (hq : simplicialLeftConeDiagram.app K ≫ q = p)
    (hqLim : IsLimitDiagram q) :
    Nonempty ((simplicialOvercategory p).Edge (coneVertex' c hc) (coneVertex' q hq)) := by
  have hFin : IsFinal (simplicialOvercategory p) (coneVertex' q hq) :=
    (isInfinityLimit_iff_isLimitDiagram p (coneVertex' q hq)).2 (by
      simpa only [coneVertex', Equiv.apply_symm_apply] using hqLim)
  obtain ⟨e, hsrc, htgt⟩ := hFin.exists_hom (coneVertex' c hc)
  exact ⟨Edge.mk e hsrc htgt⟩

private theorem isLimitDiagram_iff_isIso_coneEdge {K D : SSet.{u + 1}} [D.Quasicategory]
    {p : K ⟶ D} {c q : simplicialLeftCone K ⟶ D}
    {hc : simplicialLeftConeDiagram.app K ≫ c = p}
    {hq : simplicialLeftConeDiagram.app K ≫ q = p}
    (hqLim : IsLimitDiagram q)
    (e : (simplicialOvercategory p).Edge (coneVertex' c hc) (coneVertex' q hq)) :
    IsLimitDiagram c ↔
      IsIso (HomotopyCategory.homMk (e.map (simplicialOvercategoryProjection p))) := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have hcFin_iff : IsLimitDiagram c ↔ IsFinal (simplicialOvercategory p) (coneVertex' c hc) := by
    have h := isInfinityLimit_iff_isLimitDiagram p (coneVertex' c hc)
    rw [coneVertex', Equiv.apply_symm_apply] at h
    exact h.symm
  have hqFin : IsFinal (simplicialOvercategory p) (coneVertex' q hq) :=
    (isInfinityLimit_iff_isLimitDiagram p (coneVertex' q hq)).2 (by
      simpa only [coneVertex', Equiv.apply_symm_apply] using hqLim)
  have hProj : IsIso (HomotopyCategory.homMk e) ↔
      IsIso (HomotopyCategory.homMk (e.map (simplicialOvercategoryProjection p))) := by
    rw [← isTruncatedMorphism_neg_two_iff_isIso, ← isTruncatedMorphism_neg_two_iff_isIso]
    exact (isRightFibration_simplicialOvercategoryProjection p).isTruncatedMorphism_map_iff (-2) e
  rw [hcFin_iff, ← hProj]
  constructor
  · intro hcFin
    obtain ⟨hcTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hcFin).isTerminal_homotopyCategory
    obtain ⟨hqTerm⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hqFin).isTerminal_homotopyCategory
    exact isIso_of_isTerminal hcTerm hqTerm (HomotopyCategory.homMk e)
  · intro heIso
    exact (isTruncatedObject_neg_two_iff_isFinal (coneVertex' c hc)).1
      ((isTruncatedObject_iff_of_iso (asIso (HomotopyCategory.homMk e)) (-2)).2
        ((isTruncatedObject_neg_two_iff_isFinal (coneVertex' q hq)).2 hqFin))

/-- The universal cone morphism from `overSieveValueConeUniversal c S` to `overSieveLimitCone c S`
in the overcategory of cones in `Fun(P(C_{/c}), spaces)`. -/
private def overSieveLimitComparisonConeEdge (c : C _⦋0⦌) (S : ObjectSieve c) :
    (simplicialOvercategory (overSieveDiagramFamily c S)).Edge
      (coneVertex' (overSieveValueConeUniversal c S) (overSieveValueConeUniversal_diagram c S))
      (coneVertex' (overSieveLimitCone c S) (overSieveLimitCone_diagram c S)) := by
  let : (functorSimplicialSet
      (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))
      spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (exists_coneEdge (overSieveValueConeUniversal c S) (overSieveLimitCone c S)
    (overSieveValueConeUniversal_diagram c S) (overSieveLimitCone_diagram c S)
    (isLimitDiagram_overSieveLimitCone c S)).some

/-- The projected edge in `Fun(P(C_{/c}), spaces)` from `ev_{id_c}` to `overSieveLimitFunctor c S`. -/
def overSieveLimitComparisonFunctionEdge (c : C _⦋0⦌) (S : ObjectSieve c) :
    (functorSimplicialSet
      (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))
      spaces.{u}).Edge
      (functionSpaceVertexEquiv _ spaces.{u}
        (presheaves.evaluation (overcategoryVertex (Edge.id c))))
      (functionSpaceVertexEquiv _ spaces.{u} (overSieveLimitFunctor c S)) :=
  ((overSieveLimitComparisonConeEdge c S).map
    (simplicialOvercategoryProjection (overSieveDiagramFamily c S))).ofEq
    (by
      rw [simplicialOvercategoryProjection_coneVertex', overSieveValueConeUniversal_point,
        SSet.yonedaEquiv_const])
    (by
      rw [simplicialOvercategoryProjection_coneVertex', overSieveLimitCone_point,
        SSet.yonedaEquiv_const])

/-- **The canonical comparison natural transformation `G(id_c) ⟶ lim_{D ∈ S} G(D)`** as a
homotopy `ev_{id_c} ⟶ overSieveLimitFunctor c S` of functors `P(C_{/c}) ⟶ spaces`. -/
def overSieveLimitComparisonHomotopy (c : C _⦋0⦌) (S : ObjectSieve c) :
    SSet.Homotopy (presheaves.evaluation (overcategoryVertex (Edge.id c)))
      (overSieveLimitFunctor c S) :=
  PlusDiagonalAux.edgeHomotopy (overSieveLimitComparisonFunctionEdge c S)

/-- **The canonical comparison map `G(id_c) ⟶ lim_{D ∈ S} G(D)`** at a presheaf `G` on `C_{/c}`,
as an edge in `spaces`. -/
def overSieveLimitComparisonAt (c : C _⦋0⦌) (S : ObjectSieve c)
    (G : (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌) :
    spaces.{u}.Edge
      ((presheaves.evaluation (overcategoryVertex (Edge.id c))).app (op ⦋0⦌) G)
      ((overSieveLimitFunctor c S).app (op ⦋0⦌) G) :=
  Edge.ofSimplicialObjectHomotopy
    (overSieveLimitComparisonHomotopy c S).toSimplicialObjectHomotopy G

/-- **Equivalence criterion for `G(id_c) ⟶ lim_{D ∈ S} G(D)`.** The canonical comparison map at
`G ∈ P(C_{/c})` is an equivalence in `spaces` if and only if the value cone
`overSieveValueCone c S G` is a limit diagram in `spaces`. -/
theorem isIso_overSieveLimitComparisonAt_iff (c : C _⦋0⦌) (S : ObjectSieve c)
    (G : (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (overSieveLimitComparisonAt c S G)) ↔
      IsLimitDiagram (overSieveValueCone c S G) := by
  let p := overSieveDiagramFamily c S
  let evG := evalAtVertex G spaces.{u}
  let post := simplicialOvercategoryPostcomp p evG
  have hdiag : simplicialLeftConeDiagram.app _ ≫ (overSieveLimitCone c S ≫ evG) = p ≫ evG := by
    rw [← Category.assoc, overSieveLimitCone_diagram]
  have hvdiag : simplicialLeftConeDiagram.app _ ≫ overSieveValueCone c S G = p ≫ evG := by
    rw [← overSieveValueConeUniversal_eval, ← Category.assoc, overSieveValueConeUniversal_diagram]
  have hPostSrc : post.app (op ⦋0⦌)
      (coneVertex' (overSieveValueConeUniversal c S) (overSieveValueConeUniversal_diagram c S)) =
      coneVertex' (overSieveValueCone c S G) hvdiag := by
    apply (simplicialOvercategoryVertexEquiv (p ≫ evG)).injective
    apply Subtype.ext
    rw [coneVertex', Equiv.apply_symm_apply]
    have h1 := simplicialOvercategoryVertexEquiv_apply_val (p ≫ evG)
      (post.app (op ⦋0⦌) (coneVertex' (overSieveValueConeUniversal c S)
        (overSieveValueConeUniversal_diagram c S)))
    erw [h1, ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp]
    have h2 := simplicialOvercategoryVertexEquiv_apply_val p
      (coneVertex' (overSieveValueConeUniversal c S) (overSieveValueConeUniversal_diagram c S))
    rw [coneVertex', Equiv.apply_symm_apply] at h2
    rw [← h2]
    exact overSieveValueConeUniversal_eval c S G
  have hPostTgt : post.app (op ⦋0⦌)
      (coneVertex' (overSieveLimitCone c S) (overSieveLimitCone_diagram c S)) =
      coneVertex' (overSieveLimitCone c S ≫ evG) hdiag := by
    apply (simplicialOvercategoryVertexEquiv (p ≫ evG)).injective
    apply Subtype.ext
    rw [coneVertex', Equiv.apply_symm_apply]
    have h1 := simplicialOvercategoryVertexEquiv_apply_val (p ≫ evG)
      (post.app (op ⦋0⦌) (coneVertex' (overSieveLimitCone c S) (overSieveLimitCone_diagram c S)))
    erw [h1, ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp]
    have h2 := simplicialOvercategoryVertexEquiv_apply_val p
      (coneVertex' (overSieveLimitCone c S) (overSieveLimitCone_diagram c S))
    rw [coneVertex', Equiv.apply_symm_apply] at h2
    rw [← h2]
  let eG : (simplicialOvercategory (p ≫ evG)).Edge
      (coneVertex' (overSieveValueCone c S G) hvdiag)
      (coneVertex' (overSieveLimitCone c S ≫ evG) hdiag) :=
    ((overSieveLimitComparisonConeEdge c S).map post).ofEq hPostSrc hPostTgt
  have hlim := (isLimitDiagram_overSieveLimitCone_eval c S G).2.2
  have hiff := isLimitDiagram_iff_isIso_coneEdge hlim eG
  refine Iff.trans ?_ hiff.symm
  have hedge : (eG.map (simplicialOvercategoryProjection (p ≫ evG))).edge =
      (overSieveLimitComparisonAt c S G).edge := by
    have hproj : post ≫ simplicialOvercategoryProjection (p ≫ evG) =
        simplicialOvercategoryProjection p ≫ evG :=
      simplicialOvercategoryPostcomp_projection p evG
    have h1 : (eG.map (simplicialOvercategoryProjection (p ≫ evG))).edge =
        ((overSieveLimitComparisonConeEdge c S).map
          (simplicialOvercategoryProjection p ≫ evG)).edge := by
      change (simplicialOvercategoryProjection (p ≫ evG)).app (op ⦋1⦌)
        (post.app (op ⦋1⦌) (overSieveLimitComparisonConeEdge c S).edge) = _
      exact ConcreteCategory.congr_hom (congr_app hproj (op ⦋1⦌)) _
    have h2 : (overSieveLimitComparisonAt c S G).edge =
        (CoveringSievePlus.evalFunctionEdge G (overSieveLimitComparisonFunctionEdge c S)).edge :=
      congrArg Edge.edge (PlusDiagonalAux.evalFunctionEdge_eq
        (overSieveLimitComparisonFunctionEdge c S) G).symm
    rw [h1, h2]
    rfl
  exact ⟨fun h ↦ isIso_homMk_of_edge_eq _ _ hedge.symm h,
    fun h ↦ isIso_homMk_of_edge_eq _ _ hedge h⟩

/-- **Naturality of `G(id_c) ⟶ lim_{D ∈ S} G(D)`** for every morphism in the homotopy category of
presheaves on `C_{/c}`. -/
theorem overSieveLimitComparisonAt_naturality (c : C _⦋0⦌) (S : ObjectSieve c)
    {G₁ G₂ : (presheaves (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).HomotopyCategory}
    (φ : G₁ ⟶ G₂) :
    (SSet.mapHomotopyCategory (presheaves.evaluation (overcategoryVertex (Edge.id c)))).map φ ≫
        HomotopyCategory.homMk (overSieveLimitComparisonAt c S (HomotopyCategory.objEquiv G₂)) =
      HomotopyCategory.homMk (overSieveLimitComparisonAt c S (HomotopyCategory.objEquiv G₁)) ≫
        (SSet.mapHomotopyCategory (overSieveLimitFunctor c S)).map φ := by
  induction φ using SSet.HomotopyCategory.hom_rec with
  | homMk e =>
    have c₁ := Edge.CompStruct.ofSimplicialObjectHomotopy
      (overSieveLimitComparisonHomotopy c S).toSimplicialObjectHomotopy e
    have c₂ := Edge.CompStruct.ofSimplicialObjectHomotopy'
      (overSieveLimitComparisonHomotopy c S).toSimplicialObjectHomotopy e
    exact (HomotopyCategory.homMk_comp_homMk c₁).trans (HomotopyCategory.homMk_comp_homMk c₂).symm
  | comp f g hf hg =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf,
      Category.assoc]

end ConeComparison

/-! ### The commutative diagram of HTT Remark 6.2.2.15 -/

section Diagram

variable [C.Quasicategory]

omit [C.Quasicategory] in
private theorem restrict_evaluation_overcategoryVertex_id (c : C _⦋0⦌) :
    restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
        presheaves.evaluation (overcategoryVertex (Edge.id c)) =
      presheaves.evaluation c := by
  let p := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
  let v₀ : (ULiftU.{u}.obj (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).op) _⦋0⦌ :=
    ULift.up (opObjEquiv.symm (overcategoryVertex (Edge.id c)))
  let vc : (ULiftU.{u}.obj C.op) _⦋0⦌ := ULift.up (opObjEquiv.symm c)
  have h1 : (SSet.const v₀ : presheaves C ⟶ _) ≫ presheaves.oppositeLift p = SSet.const vc := by
    rw [SSet.const_comp]
    congr 1
    change ULift.up (opObjEquiv.symm (p.app (op ⦋0⦌) (overcategoryVertex (Edge.id c)))) = vc
    rw [projection_overcategoryVertex_id]
  have hpre := presheaves.restrict_uncurry p (𝟙 (presheaves C))
  rw [Category.id_comp] at hpre
  change restrict p ≫
      lift (SSet.const v₀) (𝟙 _) ≫
      uncurry (𝟙 (presheaves (simplicialOvercategory (SSet.const c)))) =
    lift (SSet.const vc) (𝟙 _) ≫ uncurry (𝟙 (presheaves C))
  have hL : restrict p ≫ lift (SSet.const v₀) (𝟙 _) =
      lift (SSet.const v₀) (𝟙 _) ≫ (_ ◁ restrict p) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [← Category.assoc, hL, Category.assoc, ← uncurry_natural_left, Category.comp_id]
  change _ ≫ uncurry (presheaves.restrict p) = _
  rw [hpre, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [h1]
  · simp

/-- **HTT Remark 6.2.2.15 (left square of the commutative diagram).** In `h(spaces)`, the square
comparing `F(c) ⟶ F₀(id_c)` with `lim_{D ∈ S} F(D) ⟶ lim_{D ∈ S} F₀(D)` commutes. -/
theorem sieveLimitDiagram_leftSquare (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    (SSet.mapHomotopyCategory (presheaves.evaluation (overcategoryVertex (Edge.id c)))).map
        (restrictToSieveLimit J S hS F) ≫
      HomotopyCategory.homMk (overSieveLimitComparisonAt c S (sieveLimitPresheaf J S hS F)) =
    HomotopyCategory.homMk (overSieveLimitComparisonAt c S
        ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app
          (op ⦋0⦌) F)) ≫
      (SSet.mapHomotopyCategory (overSieveLimitFunctor c S)).map (restrictToSieveLimit J S hS F) :=
  overSieveLimitComparisonAt_naturality c S (restrictToSieveLimit J S hS F)

/-- **HTT Remark 6.2.2.15 (right square of the commutative diagram).** In `h(spaces)`, the square
comparing `F₀(id_c) ⟶ F†(c)` with `lim_{D ∈ S} F₀(D) ⟶ lim_{D ∈ S} F†(D)` commutes. -/
theorem sieveLimitDiagram_rightSquare (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    (SSet.mapHomotopyCategory (presheaves.evaluation (overcategoryVertex (Edge.id c)))).map
        (HomotopyCategory.homMk (sieveLimitToPlus J S hS F)) ≫
      HomotopyCategory.homMk (overSieveLimitComparisonAt c S
        ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app
          (op ⦋0⦌) ((CoveringSievePlus.plus J).app (op ⦋0⦌) F))) =
    HomotopyCategory.homMk (overSieveLimitComparisonAt c S (sieveLimitPresheaf J S hS F)) ≫
      (SSet.mapHomotopyCategory (overSieveLimitFunctor c S)).map
        (HomotopyCategory.homMk (sieveLimitToPlus J S hS F)) :=
  overSieveLimitComparisonAt_naturality c S (HomotopyCategory.homMk (sieveLimitToPlus J S hS F))

/-- **HTT Remark 6.2.2.15 (top row composite).** The top row `F(c) ⟶ F₀(id_c) ⟶ F†(c)` composes
to the evaluation at `c` of the plus unit `F ⟶ F†` of Remark 6.2.2.13. -/
theorem sieveLimitDiagram_topComposite (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    (SSet.mapHomotopyCategory (presheaves.evaluation (overcategoryVertex (Edge.id c)))).map
        (restrictToSieveLimit J S hS F) ≫
      (SSet.mapHomotopyCategory (presheaves.evaluation (overcategoryVertex (Edge.id c)))).map
        (HomotopyCategory.homMk (sieveLimitToPlus J S hS F)) =
      (SSet.mapHomotopyCategory (restrict
        (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
          presheaves.evaluation (overcategoryVertex (Edge.id c)))).map
        (HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F)) := by
  rw [← Functor.map_comp, restrictToSieveLimit_comp_sieveLimitToPlus]
  rfl

private theorem mapHomotopyCategory_map_congr {X Y : SSet.{u + 1}} {f g : X ⟶ Y} (h : f = g)
    {x y : X.HomotopyCategory} (φ : x ⟶ y) :
    (SSet.mapHomotopyCategory f).map φ =
      eqToHom (by rw [h]) ≫ (SSet.mapHomotopyCategory g).map φ ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- **HTT Remark 6.2.2.15 (top row equals `F(c) ⟶ F†(c)` directly).** Since `p(id_c) = c`, the
top row composite agrees with `(presheaves.evaluation c)` applied to `plusUnitAt J F`. -/
theorem sieveLimitDiagram_topComposite_eq_eval (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌)
    (F : (presheaves C) _⦋0⦌) :
    (SSet.mapHomotopyCategory (restrict
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
        presheaves.evaluation (overcategoryVertex (Edge.id c)))).map
      (HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F)) =
    eqToHom (by rw [restrict_evaluation_overcategoryVertex_id]) ≫
      (SSet.mapHomotopyCategory (presheaves.evaluation c)).map
        (HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F)) ≫
      eqToHom (by rw [restrict_evaluation_overcategoryVertex_id]) :=
  mapHomotopyCategory_map_congr (restrict_evaluation_overcategoryVertex_id c)
    (HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F))

/-- **HTT Remark 6.2.2.15 (bottom row composite).** The bottom row
`lim_{D ∈ S} F(D) ⟶ lim_{D ∈ S} F₀(D) ⟶ lim_{D ∈ S} F†(D)` composes to the map on limits induced
by the plus unit `F ⟶ F†`. -/
theorem sieveLimitDiagram_bottomComposite (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    (SSet.mapHomotopyCategory (overSieveLimitFunctor c S)).map (restrictToSieveLimit J S hS F) ≫
      (SSet.mapHomotopyCategory (overSieveLimitFunctor c S)).map
        (HomotopyCategory.homMk (sieveLimitToPlus J S hS F)) =
      (SSet.mapHomotopyCategory (restrict
        (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
          overSieveLimitFunctor c S)).map
        (HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F)) := by
  rw [← Functor.map_comp, restrictToSieveLimit_comp_sieveLimitToPlus]
  rfl

/-- **HTT Remark 6.2.2.15 (outer rectangle of the commutative diagram).** The outer square
comparing `F(c) ⟶ F†(c)` with `lim_{D ∈ S} F(D) ⟶ lim_{D ∈ S} F†(D)` commutes in `h(spaces)`. -/
theorem sieveLimitDiagram_outerRectangle (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (F : (presheaves C) _⦋0⦌) :
    (SSet.mapHomotopyCategory (presheaves.evaluation (overcategoryVertex (Edge.id c)))).map
        ((SSet.mapHomotopyCategory (restrict
          (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))).map
          (HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F))) ≫
      HomotopyCategory.homMk (overSieveLimitComparisonAt c S
        ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app
          (op ⦋0⦌) ((CoveringSievePlus.plus J).app (op ⦋0⦌) F))) =
    HomotopyCategory.homMk (overSieveLimitComparisonAt c S
        ((restrict (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C))).app
          (op ⦋0⦌) F)) ≫
      (SSet.mapHomotopyCategory (overSieveLimitFunctor c S)).map
        ((SSet.mapHomotopyCategory (restrict
          (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))).map
          (HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F))) :=
  overSieveLimitComparisonAt_naturality c S
    ((SSet.mapHomotopyCategory (restrict
      (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))).map
        (HomotopyCategory.homMk (CoveringSievePlus.plusUnitAt J F)))

end Diagram

end

end HigherToposTheory
