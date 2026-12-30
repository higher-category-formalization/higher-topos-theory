module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitDiagram

import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.FiberwiseKanExtension
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.LeftKanExtensionBaseChange
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.LeftKanExtensionBaseChange
import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionFibers
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionPointwiseFormulas
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionUnit
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitDiagram
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheaf
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheafComparison

/-!
# The middle vertical equivalence of HTT Remark 6.2.2.15

Completes [HTT Remark 6.2.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=600)
(April 9, 2017, printed p. 582): for an ∞-category `C`, a presheaf `F ∈ P(C)`, a vertex `c` of `C`,
and a covering sieve `S = C⁽⁰⁾_{/c} ⊆ C_{/c}`, the middle vertical map
`F₀(id_c) ⟶ lim_{D ∈ C⁽⁰⁾_{/c}} F₀(D)` in the commutative diagram of `SieveLimitDiagram` is an
equivalence in `spaces` (and the same holds for `sieveLimitPresheafOfSieve S F` for an arbitrary
sieve `S`).

## Proof outline

1. On the sieve `S ⊆ C_{/c}`, every arrow `f : d ⟶ c` in `S` has pullback sieve `f^* S = ⊤`, so
   `σ|_S = s ∘ p|_S` (`sievePullbackSection_restrict_sieve`).
2. We build an explicit homotopy `Φ : S ⊗ Δ[1] ⟶ C⁺` (`sieveConePlusHomotopy`) from
   `s⁺ ∘ p|_S` (at `0`) to the fiber inclusion `S ≃ π⁻¹(c, S) ↪ C⁺` (at `1`), constant under the
   source projection `e : C⁺ ⟶ C`, and projecting along `π : C⁺ ⟶ Cov(C)` to the cylinder of
   `σ ∘ sieveConeToOver c S : S^▷ ⟶ Cov(C)`.
3. Feeding `Φ` into the left Kan extension cylinder `H` computing `π_* e^* F` (in `spacesᵒᵖ`)
   produces a square `Ψ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ spacesᵒᵖ` whose:
   - `t = 0` side is constant at `Fᵒᵖ|_S`;
   - `u = 0` side consists of equivalences in `spacesᵒᵖ` (the counit at final fiber objects
     `s⁺(d)`, by `isIso_prismEdge_of_isLeftKan_toTerminal_final`);
   - `u = 1` side is the left Kan extension along `K ⟶ Δ[0]` computing `(π_* e^* F)(c, S) = F₀(id_c)`;
   - `t = 1` side is the cone `overSieveValueCone c S F₀` in `spacesᵒᵖ`.
4. The two triangular homotopies `(s, r) ↦ (max s r, s)` and `(s, r) ↦ (s, max s r)` exhibit
   pointwise equivalences between the `u = 1` cylinder, the diagonal cylinder, and the `t = 1`
   cylinder (`isLeftKanExtensionAlong_of_cylinderSquare`), proving that `overSieveValueCone c S F₀`
   is a limit diagram in `spaces` (`isLimitDiagram_overSieveValueCone_sieveLimitPresheaf`) and hence
   that `overSieveLimitComparisonAt c S F₀` is an isomorphism in `spaces.HomotopyCategory`
   (`isIso_overSieveLimitComparisonAt_sieveLimitPresheaf`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open MorphismProperty Opposite SSet
open HigherToposTheory.CoveringSievePlus
open HigherToposTheory.LeftKanExtension
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe v u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Invariance and cylinder-square lemmas for left Kan extensions -/

section CylinderSquare

private theorem isLeftKanExtensionAlong_of_homotopyIso {A B D : SSet.{v}} [D.Quasicategory]
    {δ : A ⟶ B} {H₁ H₂ : LeftExtensionCylinder δ ⟶ D}
    (e : HomotopyCategory.mk (functionSpaceVertexEquiv _ D H₁) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ D H₂))
    (h₁ : IsLeftKanExtensionAlong H₁) :
    IsLeftKanExtensionAlong H₂ := by
  let : (Δ[1] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 1
  let fac := factorizationData innerAnodyneExtensions innerFibrations
    (LeftExtensionCylinder.projection δ)
  have hi : innerAnodyneExtensions fac.i := fac.hi
  let : InnerFibration fac.p := ⟨fac.hp⟩
  let : fac.Z.Quasicategory := quasicategory_of_innerFibration fac.p
  let : Mono fac.i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  obtain ⟨G₁, hG₁, hKan₁⟩ := h₁.exists_factorization_diagram fac.p fac.i
    hi.categoricalEquivalence fac.fac
  have hr_triv : trivialKanFibrations ((pre fac.i).app D) :=
    trivial_of_innerAnodyne_pre (D := D) hi
  have hr_rlp : (monomorphisms SSet.{v}).rlp ((pre fac.i).app D) := by
    change SSet.modelCategoryQuillen.I.rlp _ at hr_triv
    rwa [SSet.rlp_monomorphisms]
  have hr_cat : SSet.categoricalEquivalences ((pre fac.i).app D) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms hr_rlp
  let sq : CommSq (initial.to ((ihom fac.Z).obj D)) (initial.to (Δ[0] : SSet.{v}))
      ((pre fac.i).app D) (SSet.const (functionSpaceVertexEquiv _ D H₂)) :=
    ⟨initial.hom_ext _ _⟩
  let : HasLiftingProperty (initial.to (Δ[0] : SSet.{v})) ((pre fac.i).app D) :=
    hr_rlp _ (inferInstanceAs (Mono (initial.to (Δ[0] : SSet.{v}))))
  let g₂ : ((ihom fac.Z).obj D) _⦋0⦌ := SSet.yonedaEquiv sq.lift
  let G₂ : fac.Z ⟶ D := (functionSpaceVertexEquiv fac.Z D).symm g₂
  have hg₂_eq : functionSpaceVertexEquiv fac.Z D G₂ = g₂ := Equiv.apply_symm_apply _ _
  have hG₂ : fac.i ≫ G₂ = H₂ := by
    apply (functionSpaceVertexEquiv _ D).injective
    rw [← functionSpaceVertexEquiv_pre, hg₂_eq]
    have h := congrArg SSet.yonedaEquiv sq.fac_right
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact h
  have hG₁_app : ((pre fac.i).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv fac.Z D G₁) =
      functionSpaceVertexEquiv _ D H₁ := by
    rw [functionSpaceVertexEquiv_pre, hG₁]
  have hG₂_app : ((pre fac.i).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv fac.Z D G₂) =
      functionSpaceVertexEquiv _ D H₂ := by
    rw [functionSpaceVertexEquiv_pre, hG₂]
  let : (SSet.mapHomotopyCategory ((pre fac.i).app D)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hr_cat
  have eObj : (SSet.mapHomotopyCategory ((pre fac.i).app D)).obj
        (HomotopyCategory.mk (functionSpaceVertexEquiv fac.Z D G₁)) ≅
      (SSet.mapHomotopyCategory ((pre fac.i).app D)).obj
        (HomotopyCategory.mk (functionSpaceVertexEquiv fac.Z D G₂)) :=
    (eqToIso (congrArg HomotopyCategory.mk hG₁_app)) ≪≫ e ≪≫
      (eqToIso (congrArg HomotopyCategory.mk hG₂_app).symm)
  let eG : HomotopyCategory.mk (functionSpaceVertexEquiv fac.Z D G₁) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv fac.Z D G₂) :=
    (SSet.mapHomotopyCategory ((pre fac.i).app D)).preimageIso eObj
  let : (⊤_ SSet.{v}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hKan₂ : IsLeftKanFromZeroFiber fac.p G₂ := by
    rw [isLeftKanFromZeroFiber_iff_pointwise] at hKan₁ ⊢
    have h1 := (isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso
      (zeroVertices fac.p) (terminal.from D) eG).1
      (by simpa only [terminal.comp_from] using hKan₁)
    simpa only [terminal.comp_from] using h1
  exact ⟨⟨fac.Z, inferInstance, fac.p, fac.i, hi.categoricalEquivalence, fac.fac, G₂, hG₂, hKan₂⟩⟩

/-- The canonical comparison `LeftExtensionCylinder (from K) ⟶ simplicialRightCone K`. -/
private def cylToCone (K : SSet.{v}) :
    LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K) ⟶ simplicialRightCone K :=
  (leftExtensionCylinderPointIsoFatJoin_unit K).hom ≫ fatJoinComparison K Δ[0]

private theorem categoricalEquivalences_cylToCone (K : SSet.{v}) :
    SSet.categoricalEquivalences (cylToCone K) :=
  SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_fatJoinComparison K Δ[0])

private theorem sourceIn_cylToCone (K : SSet.{v}) :
    LeftExtensionCylinder.sourceIn (stdSimplex.isTerminalObj₀.from K) ≫ cylToCone K =
      simplicialRightConeDiagram.app K := by
  dsimp only [cylToCone, leftExtensionCylinderPointIsoFatJoin_unit,
    simplicialRightConeDiagram, simplicialRightCone, simplicialRightConeFunctor,
    Functor.comp_obj, Functor.prod'_obj, Functor.id_obj, Functor.const_obj_obj]
  rw [LeftExtensionCylinder.sourceIn, Category.assoc, ← Category.assoc (LeftExtensionCylinder.prismIn _),
    (LeftExtensionCylinder.isPushout _).inl_desc, ← Category.assoc, SSet.ι₀_comp_assoc,
    Category.assoc, Category.assoc, ι₀_fatJoinCylinder_assoc, fatJoinInl_comparison]
  rw [← Category.assoc, lift_fst, Category.id_comp]

private theorem targetIn_cylToCone (K : SSet.{v}) :
    LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) ≫ cylToCone K =
      simplicialRightConePoint.app K := by
  dsimp only [cylToCone, leftExtensionCylinderPointIsoFatJoin_unit,
    simplicialRightConePoint, simplicialRightCone, simplicialRightConeFunctor,
    Functor.comp_obj, Functor.prod'_obj, Functor.id_obj, Functor.const_obj_obj]
  rw [← Category.assoc, (LeftExtensionCylinder.isPushout _).inr_desc, fatJoinInr_comparison]

set_option maxHeartbeats 400000 in
private theorem cylToCone_color (K : SSet.{v}) :
    cylToCone K ≫ simplicialJoinColor K Δ[0] =
      LeftExtensionCylinder.projection (stdSimplex.isTerminalObj₀.from K) := by
  apply (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).hom_ext
  · have hnat : fatJoinComparison K Δ[0] ≫ simplicialJoinColor K Δ[0] =
        fatJoin.map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[0]) ≫
          fatJoinComparison Δ[0] Δ[0] ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom := by
      rw [simplicialJoinColor_eq, ← Category.assoc]
      have hfn : fatJoinComparison K Δ[0] ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (stdSimplex.isTerminalObj₀.from K ×ₘ stdSimplex.isTerminalObj₀.from Δ[0]) =
          fatJoin.map (stdSimplex.isTerminalObj₀.from K) (stdSimplex.isTerminalObj₀.from Δ[0]) ≫
            fatJoinComparison Δ[0] Δ[0] :=
        (fatJoinComparison_naturality (stdSimplex.isTerminalObj₀.from K)
          (stdSimplex.isTerminalObj₀.from Δ[0])).symm
      rw [hfn, Category.assoc]
      congr 2
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hΔ : (lift (𝟙 (Δ[0] : SSet.{v})) (𝟙 (Δ[0] : SSet.{v})) ▷ Δ[1]) ≫
        fatJoinCylinder Δ[0] Δ[0] ≫ fatJoinComparison Δ[0] Δ[0] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = snd Δ[0] Δ[1] := by
      let e : (Δ[1] : SSet.{v}) ≅ (Δ[0] : SSet.{v}) ⊗ Δ[1] :=
        { hom := lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1])
          inv := snd Δ[0] Δ[1]
          hom_inv_id := lift_snd _ _
          inv_hom_id := by
            apply CartesianMonoidalCategory.hom_ext
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp }
      apply (Iso.cancel_iso_hom_left e _ _).1
      apply stdSimplex_one_hom_ext
      · have h0 : stdSimplex.δ (1 : Fin 2) ≫ e.hom = SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp [e, SSet.ι₀, stdSimplex.δ_one_eq_const]
        rw [← Category.assoc, ← Category.assoc, h0, Category.assoc, SSet.ι₀_comp_assoc]
        have hStep : (SSet.ι₀ ≫ fatJoinCylinder (Δ[0] : SSet.{v}) Δ[0]) ≫ fatJoinComparison Δ[0] Δ[0] =
            fst (Δ[0] : SSet.{v}) Δ[0] ≫ simplicialJoinInl Δ[0] Δ[0] := by
          rw [Category.assoc, ι₀_fatJoinCylinder_assoc, fatJoinInl_comparison]
        rw [← Category.assoc SSet.ι₀, ← Category.assoc (SSet.ι₀ ≫ _), hStep, Category.assoc]
        have hInl : simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
            stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0
        rw [hInl]
        have h1 : stdSimplex.δ (1 : Fin 2) ≫ e.hom ≫ snd Δ[0] Δ[1] = stdSimplex.δ (1 : Fin 2) := by
          rw [e.hom_inv_id, Category.comp_id]
        rw [h1, ← Category.assoc (lift (𝟙 (Δ[0] : SSet.{v})) (𝟙 Δ[0])), lift_fst, Category.id_comp]
        apply congrArg SSet.stdSimplex.map; ext j; fin_cases j; rfl
      · have h1 : stdSimplex.δ (0 : Fin 2) ≫ e.hom = SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp [e, SSet.ι₁, stdSimplex.δ_zero_eq_const]
        rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, SSet.ι₁_comp_assoc]
        have hStep : (SSet.ι₁ ≫ fatJoinCylinder (Δ[0] : SSet.{v}) Δ[0]) ≫ fatJoinComparison Δ[0] Δ[0] =
            snd (Δ[0] : SSet.{v}) Δ[0] ≫ simplicialJoinInr Δ[0] Δ[0] := by
          rw [Category.assoc, ι₁_fatJoinCylinder_assoc, fatJoinInr_comparison]
        rw [← Category.assoc SSet.ι₁, ← Category.assoc (SSet.ι₁ ≫ _), hStep, Category.assoc]
        have hInr : simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom =
            stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
          LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0
        rw [hInr]
        have h2 : stdSimplex.δ (0 : Fin 2) ≫ e.hom ≫ snd Δ[0] Δ[1] = stdSimplex.δ (0 : Fin 2) := by
          rw [e.hom_inv_id, Category.comp_id]
        rw [h2, ← Category.assoc (lift (𝟙 (Δ[0] : SSet.{v})) (𝟙 Δ[0])), lift_snd, Category.id_comp]
        apply congrArg SSet.stdSimplex.map; ext j; fin_cases j; rfl
    dsimp only [cylToCone, leftExtensionCylinderPointIsoFatJoin_unit]
    rw [← Category.assoc, (LeftExtensionCylinder.isPushout _).inl_desc_assoc, Category.assoc]
    change (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ▷ Δ[1]) ≫
        fatJoinCylinder K Δ[0] ≫ fatJoinComparison K Δ[0] ≫ simplicialJoinColor K Δ[0] = _
    have hcyl := fatJoin.cylinder_map (stdSimplex.isTerminalObj₀.from K) (𝟙 (Δ[0] : SSet.{v}))
    rw [hnat, ← Category.assoc (fatJoinCylinder K Δ[0]), hcyl, Category.assoc]
    have hlift : (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ▷ Δ[1]) ≫
        (((stdSimplex.isTerminalObj₀.from K ⊗ₘ 𝟙 Δ[0]) ▷ Δ[1])) =
        (stdSimplex.isTerminalObj₀.from K ▷ Δ[1]) ≫
          (lift (𝟙 (Δ[0] : SSet.{v})) (𝟙 Δ[0]) ▷ Δ[1]) := by
      rw [← comp_whiskerRight, ← comp_whiskerRight]
      congr 1
    rw [← Category.assoc _ (_ ▷ Δ[1]), hlift, Category.assoc, hΔ,
      LeftExtensionCylinder.prismIn_projection, whiskerRight_snd]
  · rw [← Category.assoc, targetIn_cylToCone, LeftExtensionCylinder.targetIn_projection]
    have hInr : simplicialRightConePoint.app K ≫ simplicialJoinColor K Δ[0] =
        stdSimplex.δ (0 : Fin 2) := by
      have h1 : simplicialRightConePoint.app K ≫ simplicialJoinColor K Δ[0] =
          stdSimplex.isTerminalObj₀.from Δ[0] ≫ stdSimplex.δ (0 : Fin 2) :=
        simplicialJoinInr_color K Δ[0]
      have hId : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{v}) = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h1, hId, Category.id_comp]
    rw [hInr, stdSimplex.δ_zero_eq_const]

/-- If `c ≫ q` is a left Kan extension along `K ⟶ Δ[0]` (with `K` a quasicategory), for ANY
categorical equivalence `c : LeftExtensionCylinder (from K) ⟶ simplicialRightCone K` lying over
`Δ[1]` (`c ≫ simplicialJoinColor K Δ[0] = LeftExtensionCylinder.projection (from K)`), then
`q : simplicialRightCone K ⟶ D` is a colimit diagram. -/
private theorem isColimitDiagram_of_isLeftKanExtensionAlong_coneComparison {K D : SSet.{v}}
    [K.Quasicategory] [D.Quasicategory]
    (c : LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K) ⟶ simplicialRightCone K)
    (hc_cat : SSet.categoricalEquivalences c)
    (hc_color : c ≫ simplicialJoinColor K Δ[0] =
      LeftExtensionCylinder.projection (stdSimplex.isTerminalObj₀.from K))
    (q : simplicialRightCone K ⟶ D)
    (hq : IsLeftKanExtensionAlong (c ≫ q)) :
    IsColimitDiagram q := by
  let : (Δ[0] : SSet.{v}).Quasicategory := quasicategory_stdSimplex 0
  let : (simplicialRightCone K).Quasicategory := quasicategory_simplicialJoin K Δ[0]
  let fac := factorizationData innerAnodyneExtensions innerFibrations c
  have hi : innerAnodyneExtensions fac.i := fac.hi
  let : InnerFibration fac.p := ⟨fac.hp⟩
  let : fac.Z.Quasicategory := quasicategory_of_innerFibration fac.p
  let : Mono fac.i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  have hp_cat : SSet.categoricalEquivalences fac.p :=
    SSet.categoricalEquivalences.of_precomp fac.i fac.p hi.categoricalEquivalence
      (fac.fac.symm ▸ hc_cat)
  let pCone : simplicialRightCone K ⟶ Δ[1] := simplicialJoinColor K Δ[0]
  let pZ : fac.Z ⟶ Δ[1] := fac.p ≫ pCone
  have hk : fac.i ≫ pZ = LeftExtensionCylinder.projection (stdSimplex.isTerminalObj₀.from K) := by
    dsimp only [pZ]
    rw [← Category.assoc, fac.fac]
    exact hc_color
  obtain ⟨G, hG, hGkan⟩ := hq.exists_factorization_diagram pZ fac.i hi.categoricalEquivalence hk
  have hr_triv : trivialKanFibrations ((pre fac.i).app D) :=
    trivial_of_innerAnodyne_pre (D := D) hi
  have hr_rlp : (monomorphisms SSet.{v}).rlp ((pre fac.i).app D) := by
    change SSet.modelCategoryQuillen.I.rlp _ at hr_triv
    rwa [SSet.rlp_monomorphisms]
  have hEqApp : ((pre fac.i).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv fac.Z D G) =
      ((pre fac.i).app D).app (op ⦋0⦌) (functionSpaceVertexEquiv fac.Z D (fac.p ≫ q)) := by
    rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, hG, ← Category.assoc, fac.fac]
  obtain ⟨eG⟩ := isIsomorphic_of_rlp_of_app_eq hr_rlp hEqApp
  let : (⊤_ SSet.{v}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hKanPQ : IsLeftKanFromZeroFiber pZ (fac.p ≫ q) := by
    rw [isLeftKanFromZeroFiber_iff_pointwise] at hGkan ⊢
    have h1 := (isPointwiseRelativeLeftKanExtension_iff_of_homotopyIso
      (zeroVertices pZ) (terminal.from D) eG).1
      (by simpa only [terminal.comp_from] using hGkan)
    simpa only [terminal.comp_from] using h1
  have hKanQ : IsLeftKanFromZeroFiber pCone q :=
    (isLeftKanFromZeroFiber_iff_of_equivalence (r := fac.p) rfl hp_cat q).1 hKanPQ
  -- Evaluate `IsLeftKanFromZeroFiber pCone q` at `rightConeApex K` and restrict along `K ⟶ link`.
  let apex : (simplicialRightCone K) _⦋0⦌ := LeanFormalizations.Quasicategories.rightConeApex K
  have hColimApex : IsColimitDiagram (zeroFiberCone pCone q apex) := hKanQ apex
  -- Identify `K` with `zeroFiber pCone`.
  have hPb : IsPullback (LeanFormalizations.Quasicategories.simplicialJoinInl K (Δ[0] : SSet.{v}))
      (stdSimplex.isTerminalObj₀.from K) pCone zeroEndpoint := by
    rw [zeroEndpoint_eq_face]
    exact isPullback_simplicialJoinInl_color K Δ[0]
  let eZero : K ≅ zeroFiber pCone := hPb.isoPullback
  have heZero : eZero.hom ≫ zeroFiberInclusion pCone =
      LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] :=
    hPb.isoPullback_hom_fst
  have hApexInr : LeanFormalizations.Quasicategories.simplicialJoinInr K (Δ[0] : SSet.{v}) ≫
      𝟙 (LeanFormalizations.Quasicategories.simplicialJoin K Δ[0]) =
      SSet.yonedaEquiv.symm apex := by
    rw [Category.comp_id, SSet.yonedaEquiv_symm_zero]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]).app (op ⦋0⦌) _ =
      (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]).app (op ⦋0⦌) _
    congr 1
    exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
  let toOver : K ⟶ simplicialOvercategory (SSet.yonedaEquiv.symm apex) :=
    (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm apex) K).symm
      ⟨𝟙 (LeanFormalizations.Quasicategories.simplicialJoin K Δ[0]), hApexInr⟩
  have htoOver : toOver ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm apex) =
      eZero.hom ≫ zeroFiberInclusion pCone := by
    have h1 := simplicialOvercategoryProjection_homEquiv (SSet.yonedaEquiv.symm apex) toOver
    change _ = LeanFormalizations.Quasicategories.simplicialJoinInl K Δ[0] ≫
      ((simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm apex) K) toOver).val at h1
    rw [h1]
    dsimp only [toOver]
    rw [Equiv.apply_symm_apply, Category.comp_id, heZero]
  let s : K ⟶ relativeLink (zeroFiberInclusion pCone) (SSet.yonedaEquiv.symm apex) :=
    pullback.lift toOver eZero.hom htoOver
  have hProj_rlp : (monomorphisms SSet.{v}).rlp
      (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm apex)) := by
    have hSh := (isFinal_iff_rlp_leftJoinExtensionsProjection apex).1
      (LeanFormalizations.Quasicategories.isFinal_rightConeApex K)
    have hEqProj : ∀ {a b : (Δ[0] : SSet.{v}) ⟶ simplicialRightCone K} (hab : a = b),
        (eqToIso (congrArg leftJoinExtensions hab)).hom ≫ leftJoinExtensionsProjection b =
          leftJoinExtensionsProjection a := by
      rintro a _ rfl; simp
    have hIso : Arrow.mk (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm apex)) ≅
        Arrow.mk (leftJoinExtensionsProjection (SSet.const apex)) :=
      Arrow.isoMk
        (simplicialOvercategoryIsoShared (SSet.yonedaEquiv.symm apex) ≪≫
          eqToIso (congrArg leftJoinExtensions (SSet.yonedaEquiv_symm_zero apex)))
        (Iso.refl _) (by
          simp only [Arrow.mk_hom, Iso.trans_hom, Iso.refl_hom, Category.assoc]
          rw [hEqProj (SSet.yonedaEquiv_symm_zero apex), simplicialOvercategoryIsoShared_projection]
          exact (Category.comp_id _).symm)
    exact ((monomorphisms SSet.{v}).rlp.arrow_mk_iso_iff hIso).2 hSh
  have hπ_cat : SSet.categoricalEquivalences
      (linkProjection (zeroFiberInclusion pCone) (SSet.yonedaEquiv.symm apex)) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms
      ((monomorphisms SSet.{v}).rlp.of_isPullback
        (IsPullback.of_hasPullback (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm apex))
          (zeroFiberInclusion pCone)) hProj_rlp)
  have hs_cat : SSet.categoricalEquivalences s :=
    SSet.categoricalEquivalences.of_postcomp s _ hπ_cat (by
      change SSet.categoricalEquivalences (s ≫ pullback.snd _ _)
      rw [pullback.lift_snd]
      exact SSet.categoricalEquivalences.of_isIso eZero.hom)
  have hs_cof : IsCofinal s := isCofinal_of_isCategoricalEquivalence
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences s).2 hs_cat)
  have hEqQ : simplicialJoinBifunctor.map (s ×ₘ 𝟙 (Δ[0] : SSet.{v})) ≫
      zeroFiberCone pCone q apex = q := by
    rw [zeroFiberCone, ← Category.assoc]
    have hprobe := linkEvaluation_on_probe (zeroFiberInclusion pCone) (SSet.yonedaEquiv.symm apex) s
    rw [hprobe]
    have hfst : s ≫ pullback.fst _ _ = toOver := pullback.lift_fst _ _ _
    rw [hfst]
    dsimp only [toOver]
    rw [Equiv.apply_symm_apply]
    exact Category.id_comp q
  rw [← hEqQ]
  exact (isColimitDiagram_restrict_iff hs_cof _).1 hColimApex

/-- Pointwise `max : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
private def intervalMax' : (Δ[1] : SSet.{v}) ⊗ (Δ[1] : SSet.{v}) ⟶ (Δ[1] : SSet.{v}) where
  app d := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i ↦ max ((stdSimplex.objEquiv p.1).toOrderHom i)
          ((stdSimplex.objEquiv p.2).toOrderHom i), fun _ _ h ↦
        max_le_max ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    ext p
    apply stdSimplex.ext
    intro i
    rfl

private theorem intervalMax'_zero_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
      intervalMax' = 𝟙 Δ[1] := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change max (0 : Fin 2) ((stdSimplex.objEquiv x).toOrderHom i) =
    (stdSimplex.objEquiv x).toOrderHom i
  exact max_eq_right (Fin.zero_le _)

private theorem intervalMax'_zero_right :
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      intervalMax' = 𝟙 Δ[1] := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change max ((stdSimplex.objEquiv x).toOrderHom i) (0 : Fin 2) =
    (stdSimplex.objEquiv x).toOrderHom i
  exact max_eq_left (Fin.zero_le _)

private theorem intervalMax'_one_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{v})) ≫
      intervalMax' = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change max (1 : Fin 2) ((stdSimplex.objEquiv x).toOrderHom i) = 1
  exact max_eq_left (Fin.le_last _)

private theorem intervalMax'_one_right :
    lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      intervalMax' = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change max ((stdSimplex.objEquiv x).toOrderHom i) (1 : Fin 2) = 1
  exact max_eq_right (Fin.le_last _)

private theorem comp_intervalMax'_zero_left {X : SSet.{v}} (g : X ⟶ (Δ[1] : SSet.{v})) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) g ≫ intervalMax' = g := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) g =
      g ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h, Category.assoc, intervalMax'_zero_left, Category.comp_id]

private theorem comp_intervalMax'_zero_right {X : SSet.{v}} (g : X ⟶ (Δ[1] : SSet.{v})) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ intervalMax' = g := by
  have h : lift g (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
      g ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h, Category.assoc, intervalMax'_zero_right, Category.comp_id]

private theorem comp_intervalMax'_one_left {X : SSet.{v}} (g : X ⟶ (Δ[1] : SSet.{v})) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) g ≫ intervalMax' =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) g =
      g ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h, Category.assoc, intervalMax'_one_left, SSet.comp_const]

private theorem comp_intervalMax'_one_right {X : SSet.{v}} (g : X ⟶ (Δ[1] : SSet.{v})) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ intervalMax' =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  have h : lift g (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
      g ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  rw [h, Category.assoc, intervalMax'_one_right, SSet.comp_const]

/-- A homotopy `H : X ⊗ Δ[1] ⟶ D` from `F₀` to `F₁` that is a pointwise equivalence in `D` yields
an isomorphism `F₀ ≅ F₁` in `((ihom X).obj D).HomotopyCategory`. -/
private theorem nonempty_iso_of_pointwiseIso_homotopy {X D : SSet.{v}} [D.Quasicategory]
    {F₀ F₁ : X ⟶ D} (H : X ⊗ (Δ[1] : SSet.{v}) ⟶ D)
    (h0 : SSet.ι₀ ≫ H = F₀) (h1 : SSet.ι₁ ≫ H = F₁)
    (hpt : ∀ z : X _⦋0⦌, IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const z) (𝟙 Δ[1]) ≫ H))))) :
    Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv X D F₀) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv X D F₁)) := by
  let eH : ((ihom X).obj D).Edge (functionSpaceVertexEquiv X D F₀)
      (functionSpaceVertexEquiv X D F₁) :=
    Edge.mk (SSet.yonedaEquiv (curry H))
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]
        apply (functionSpaceVertexEquiv X D).symm.injective
        rw [Equiv.symm_apply_apply]
        apply (functionSpaceVertexEquiv X D).injective
        rw [Equiv.apply_symm_apply]
        apply SSet.yonedaEquiv.symm.injective
        apply uncurry_injective
        rw [Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry]
        have hR : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X D F₀)) =
            fst X Δ[0] ≫ F₀ := by
          apply curry_injective; rw [curry_uncurry]
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [hR, ← h0, ← Category.assoc]
        congr 1)
      (by
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]
        apply (functionSpaceVertexEquiv X D).symm.injective
        rw [Equiv.symm_apply_apply]
        apply (functionSpaceVertexEquiv X D).injective
        rw [Equiv.apply_symm_apply]
        apply SSet.yonedaEquiv.symm.injective
        apply uncurry_injective
        rw [Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry]
        have hR : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X D F₁)) =
            fst X Δ[0] ≫ F₁ := by
          apply curry_injective; rw [curry_uncurry]
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [hR, ← h1, ← Category.assoc]
        congr 1)
  have heIso : IsIso (HomotopyCategory.homMk eH) := by
    refine (PointwiseIsomorphisms.isIso_homMk_iff eH).2 fun z ↦ ?_
    let eEval : D.Edge _ _ := eH.map (PointwiseIsomorphisms.evaluation X D z)
    let eTarget := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H))
    have hedge : eEval.edge = eTarget.edge := by
      change (PointwiseIsomorphisms.evaluation X D z).app (op ⦋1⦌)
          (SSet.yonedaEquiv (curry H)) =
        SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H)
      rw [← SSet.yonedaEquiv_comp]
      congr 1
      unfold PointwiseIsomorphisms.evaluation
      rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
      have hL : lift (SSet.const z) (curry H) =
          lift (SSet.const z) (𝟙 Δ[1]) ≫ (X ◁ curry H) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hL, Category.assoc, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id,
        uncurry_curry]
    exact isIso_homMk_of_edge_eq eTarget eEval hedge.symm (hpt z)
  exact ⟨asIso (HomotopyCategory.homMk eH)⟩

private theorem cyl_vertex_cases {K : SSet.{v}}
    (z : (LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K)) _⦋0⦌) :
    (∃ x : K _⦋0⦌, z = (LeftExtensionCylinder.sourceIn (stdSimplex.isTerminalObj₀.from K)).app (op ⦋0⦌) x) ∨
    z = (LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) := by
  let tK := stdSimplex.isTerminalObj₀.from K
  obtain ⟨⟨x, i⟩, hxi⟩ | ⟨y, hy⟩ :=
    Types.eq_or_eq_of_isPushout ((LeftExtensionCylinder.isPushout tK).map ((evaluation _ _).obj (op ⦋0⦌))) z
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases j
    · left; exact ⟨x, hxi.symm⟩
    · right
      rw [← hxi]
      change (LeftExtensionCylinder.prismIn tK).app (op ⦋0⦌)
          ((SSet.ι₁ (X := K)).app (op ⦋0⦌) x) = _
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, LeftExtensionCylinder.timeOne_prismIn]
      change (LeftExtensionCylinder.targetIn tK).app (op ⦋0⦌) (tK.app (op ⦋0⦌) x) = _
      congr 1
  · right
    rw [← hy]
    congr 1
    exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

private theorem isIso_constEdge {D : SSet.{v}} [D.Quasicategory] (d : D _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (SSet.const d : (Δ[1] : SSet.{v}) ⟶ D)))) := by
  have hdeg : (Edge.mk' (SSet.yonedaEquiv (SSet.const d : (Δ[1] : SSet.{v}) ⟶ D))).edge =
      (Edge.id d).edge := by
    have hc : (SSet.const d : (Δ[1] : SSet.{v}) ⟶ D) =
        stdSimplex.σ (0 : Fin 1) ≫ SSet.const d := by rw [SSet.comp_const]
    rw [Edge.mk'_edge, hc, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl
  exact isIso_homMk_of_edge_eq (Edge.id d) _ hdeg.symm
    (by rw [HomotopyCategory.homMk_id]; infer_instance)

set_option maxHeartbeats 600000 in
/-- **Square-of-cylinders lemma.** Let `Ψ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D` be a square of diagrams in a
quasicategory `D` whose `t = 0` side is constant at `f`, whose `u = 0` side consists of pointwise
equivalences in `D`, and whose `u = 1` and `t = 1` sides factor through cylinder maps
`C₁, C₂ : LeftExtensionCylinder (from K) ⟶ D` with common apex `a`. If `C₁` is a left Kan
extension along `K ⟶ Δ[0]`, then so is `C₂`. -/
private theorem isLeftKanExtensionAlong_of_cylinderSquare {K D : SSet.{v}} [D.Quasicategory]
    (Ψ : (K ⊗ (Δ[1] : SSet.{v})) ⊗ (Δ[1] : SSet.{v}) ⟶ D)
    (f : K ⟶ D) (a : D _⦋0⦌)
    (C₁ C₂ : LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K) ⟶ D)
    (h_t0 : SSet.ι₀ ≫ Ψ = fst K Δ[1] ≫ f)
    (h_u0 : ∀ x : K _⦋0⦌, IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (lift (SSet.const x) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ Ψ)))))
    (hC₁_prism : LeftExtensionCylinder.prismIn (stdSimplex.isTerminalObj₀.from K) ≫ C₁ =
      (SSet.ι₁ ▷ Δ[1]) ≫ Ψ)
    (hC₁_tgt : LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) ≫ C₁ =
      SSet.const a)
    (hC₂_prism : LeftExtensionCylinder.prismIn (stdSimplex.isTerminalObj₀.from K) ≫ C₂ =
      SSet.ι₁ ≫ Ψ)
    (hC₂_tgt : LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) ≫ C₂ =
      SSet.const a)
    (hKan₁ : IsLeftKanExtensionAlong C₁) :
    IsLeftKanExtensionAlong C₂ := by
  let tK := stdSimplex.isTerminalObj₀.from K
  let Cyl := LeftExtensionCylinder tK
  have hPO := (LeftExtensionCylinder.isPushout tK).map (MonoidalCategory.tensorRight (Δ[1] : SSet.{v}))
  -- Corner (1, 1) is constant at `a`.
  have hCorner : SSet.ι₁ ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) ≫ Ψ = SSet.const a := by
    rw [← hC₁_prism, ← Category.assoc, LeftExtensionCylinder.timeOne_prismIn, Category.assoc,
      hC₁_tgt, SSet.comp_const]
  -- Diagonal cylinder `C_diag : (x, s) ↦ Ψ(x, s, s)`.
  let diagMap : K ⊗ (Δ[1] : SSet.{v}) ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (𝟙 (K ⊗ Δ[1])) (snd K Δ[1])
  have hdiag_t1 : SSet.ι₁ ≫ diagMap ≫ Ψ = tK ≫ SSet.const a := by
    have h1 : SSet.ι₁ ≫ diagMap = SSet.ι₁ ≫ (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [diagMap, SSet.ι₁]
      · simp [diagMap, SSet.ι₁]
    rw [← Category.assoc, h1, Category.assoc, hCorner, SSet.comp_const]
  let Cdiag : Cyl ⟶ D := (LeftExtensionCylinder.isPushout tK).desc (diagMap ≫ Ψ) (SSet.const a) hdiag_t1
  -- Homotopy 1: `H₁ : Cyl ⊗ Δ[1] ⟶ D` from `Cdiag` to `C₁`, via `(x, s, r) ↦ Ψ(x, max s r, s)`.
  let α₁ : (K ⊗ (Δ[1] : SSet.{v})) ⊗ (Δ[1] : SSet.{v}) ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst K Δ[1])
        (lift (fst _ _ ≫ snd K Δ[1]) (snd _ _) ≫ intervalMax'))
      (fst _ _ ≫ snd K Δ[1])
  have hα₁_push : (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) ≫ α₁ ≫ Ψ = (tK ▷ Δ[1]) ≫ SSet.const a := by
    have h1 : (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) ≫ α₁ =
        fst K Δ[1] ≫ SSet.ι₁ ≫ (SSet.ι₁ ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [α₁, SSet.ι₁]
        · simp only [α₁, SSet.ι₁, Category.assoc, lift_fst, lift_snd,
            whiskerRight_fst_assoc, SSet.comp_const]
          rw [← Category.assoc, comp_lift, whiskerRight_fst_assoc, lift_snd, whiskerRight_snd,
            SSet.comp_const, comp_intervalMax'_one_left]
      · simp [α₁, SSet.ι₁, SSet.comp_const]
    rw [← Category.assoc, h1, Category.assoc, Category.assoc, hCorner, SSet.comp_const,
      SSet.comp_const]
  let H₁ : Cyl ⊗ (Δ[1] : SSet.{v}) ⟶ D := hPO.desc (α₁ ≫ Ψ) (SSet.const a) hα₁_push
  have hH₁_inl : (LeftExtensionCylinder.prismIn tK ▷ Δ[1]) ≫ H₁ = α₁ ≫ Ψ := hPO.inl_desc _ _ _
  have hH₁_inr : (LeftExtensionCylinder.targetIn tK ▷ Δ[1]) ≫ H₁ = SSet.const a := hPO.inr_desc _ _ _
  have hH₁_0 : SSet.ι₀ ≫ H₁ = Cdiag := by
    apply (LeftExtensionCylinder.isPushout tK).hom_ext
    · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hH₁_inl,
        (LeftExtensionCylinder.isPushout tK).inl_desc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [α₁, diagMap, SSet.ι₀]
        · simp only [α₁, diagMap, SSet.ι₀, Category.assoc, lift_fst, lift_snd, Category.id_comp]
          rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, Category.id_comp,
            comp_intervalMax'_zero_right]
      · simp [α₁, diagMap, SSet.ι₀]
    · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hH₁_inr,
        (LeftExtensionCylinder.isPushout tK).inr_desc, SSet.comp_const]
  have hH₁_1 : SSet.ι₁ ≫ H₁ = C₁ := by
    apply (LeftExtensionCylinder.isPushout tK).hom_ext
    · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hH₁_inl, hC₁_prism,
        ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [α₁, SSet.ι₁]
        · simp only [α₁, SSet.ι₁, Category.assoc, lift_fst, lift_snd,
            whiskerRight_fst_assoc, SSet.comp_const]
          rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, Category.id_comp,
            comp_intervalMax'_one_right]
      · simp [α₁, SSet.ι₁]
    · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hH₁_inr, hC₁_tgt, SSet.comp_const]
  obtain ⟨e₁⟩ := nonempty_iso_of_pointwiseIso_homotopy H₁ hH₁_0 hH₁_1 fun z ↦ by
    rcases cyl_vertex_cases z with ⟨x, rfl⟩ | rfl
    · have hEdge : lift (SSet.const ((LeftExtensionCylinder.sourceIn tK).app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ H₁ =
          SSet.const (f.app (op ⦋0⦌) x) := by
        have hL : lift (SSet.const ((LeftExtensionCylinder.sourceIn tK).app (op ⦋0⦌) x)) (𝟙 Δ[1]) =
            lift (lift (SSet.const x) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫
              (LeftExtensionCylinder.prismIn tK ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
              LeftExtensionCylinder.sourceIn, ← SSet.const_comp, ← Category.assoc]
            congr 1
          · simp
        rw [hL, Category.assoc, hH₁_inl, ← Category.assoc]
        have hM : lift (lift (SSet.const x) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ α₁ =
            lift (SSet.const x) (𝟙 Δ[1]) ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp [α₁, SSet.ι₀]
            · simp only [α₁, SSet.ι₀, Category.assoc, lift_fst, lift_snd]
              rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, lift_snd,
                comp_intervalMax'_zero_left]
              simp
          · simp [α₁, SSet.ι₀, SSet.comp_const]
        rw [hM, Category.assoc, h_t0, lift_fst_assoc, SSet.const_comp]
      rw [hEdge]
      exact isIso_constEdge _
    · have hEdge : lift (SSet.const ((LeftExtensionCylinder.targetIn tK).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ H₁ = SSet.const a := by
        have hL : lift (SSet.const ((LeftExtensionCylinder.targetIn tK).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
              (LeftExtensionCylinder.targetIn tK ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp]
          · simp
        rw [hL, Category.assoc, hH₁_inr, SSet.comp_const]
      rw [hEdge]
      exact isIso_constEdge a
  -- Homotopy 2: `H₂ : Cyl ⊗ Δ[1] ⟶ D` from `Cdiag` to `C₂`, via `(x, s, r) ↦ Ψ(x, s, max s r)`.
  let α₂ : (K ⊗ (Δ[1] : SSet.{v})) ⊗ (Δ[1] : SSet.{v}) ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (fst _ _) (lift (fst _ _ ≫ snd K Δ[1]) (snd _ _) ≫ intervalMax')
  have hα₂_push : (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) ≫ α₂ ≫ Ψ = (tK ▷ Δ[1]) ≫ SSet.const a := by
    have h1 : (SSet.ι₁ ▷ (Δ[1] : SSet.{v})) ≫ α₂ =
        fst K Δ[1] ≫ SSet.ι₁ ≫ (SSet.ι₁ ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [α₂, SSet.ι₁, SSet.comp_const]
      · simp only [α₂, SSet.ι₁, Category.assoc, lift_snd, whiskerRight_snd, SSet.comp_const]
        rw [← Category.assoc, comp_lift, whiskerRight_fst_assoc, lift_snd, whiskerRight_snd,
          SSet.comp_const, comp_intervalMax'_one_left]
    rw [← Category.assoc, h1, Category.assoc, Category.assoc, hCorner, SSet.comp_const,
      SSet.comp_const]
  let H₂ : Cyl ⊗ (Δ[1] : SSet.{v}) ⟶ D := hPO.desc (α₂ ≫ Ψ) (SSet.const a) hα₂_push
  have hH₂_inl : (LeftExtensionCylinder.prismIn tK ▷ Δ[1]) ≫ H₂ = α₂ ≫ Ψ := hPO.inl_desc _ _ _
  have hH₂_inr : (LeftExtensionCylinder.targetIn tK ▷ Δ[1]) ≫ H₂ = SSet.const a := hPO.inr_desc _ _ _
  have hH₂_0 : SSet.ι₀ ≫ H₂ = Cdiag := by
    apply (LeftExtensionCylinder.isPushout tK).hom_ext
    · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hH₂_inl,
        (LeftExtensionCylinder.isPushout tK).inl_desc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [α₂, diagMap, SSet.ι₀]
      · simp only [α₂, diagMap, SSet.ι₀, Category.assoc, lift_snd]
        rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, Category.id_comp,
          comp_intervalMax'_zero_right]
    · rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc, hH₂_inr,
        (LeftExtensionCylinder.isPushout tK).inr_desc, SSet.comp_const]
  have hH₂_1 : SSet.ι₁ ≫ H₂ = C₂ := by
    apply (LeftExtensionCylinder.isPushout tK).hom_ext
    · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hH₂_inl, hC₂_prism,
        ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [α₂, SSet.ι₁]
      · simp only [α₂, SSet.ι₁, Category.assoc, lift_snd]
        rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, Category.id_comp,
          comp_intervalMax'_one_right]
    · rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc, hH₂_inr, hC₂_tgt, SSet.comp_const]
  obtain ⟨e₂⟩ := nonempty_iso_of_pointwiseIso_homotopy H₂ hH₂_0 hH₂_1 fun z ↦ by
    rcases cyl_vertex_cases z with ⟨x, rfl⟩ | rfl
    · have hEdge : lift (SSet.const ((LeftExtensionCylinder.sourceIn tK).app (op ⦋0⦌) x)) (𝟙 Δ[1]) ≫ H₂ =
          lift (lift (SSet.const x) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ Ψ := by
        have hL : lift (SSet.const ((LeftExtensionCylinder.sourceIn tK).app (op ⦋0⦌) x)) (𝟙 Δ[1]) =
            lift (lift (SSet.const x) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫
              (LeftExtensionCylinder.prismIn tK ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc,
              LeftExtensionCylinder.sourceIn, ← SSet.const_comp, ← Category.assoc]
            congr 1
          · simp
        rw [hL, Category.assoc, hH₂_inl, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [α₂]
        · simp only [α₂, Category.assoc, lift_snd]
          rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, lift_snd,
            comp_intervalMax'_zero_left]
      rw [hEdge]
      exact h_u0 x
    · have hEdge : lift (SSet.const ((LeftExtensionCylinder.targetIn tK).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ H₂ = SSet.const a := by
        have hL : lift (SSet.const ((LeftExtensionCylinder.targetIn tK).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
              (LeftExtensionCylinder.targetIn tK ▷ Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.const_comp]
          · simp
        rw [hL, Category.assoc, hH₂_inr, SSet.comp_const]
      rw [hEdge]
      exact isIso_constEdge a
  exact isLeftKanExtensionAlong_of_homotopyIso (e₁.symm ≪≫ e₂) hKan₁

end CylinderSquare

/-! ### Section 2: The homotopy `S ⊗ Δ[1] ⟶ C⁺` -/

section SieveConeHomotopy

variable {C : SSet.{u}} [C.Quasicategory]

/-- Pointwise `min : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
private def intervalMin' : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app d := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk ⟨fun i ↦ min ((stdSimplex.objEquiv p.1).toOrderHom i)
          ((stdSimplex.objEquiv p.2).toOrderHom i), fun _ _ h ↦
        min_le_min ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
          ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    ext p; apply stdSimplex.ext; intro i; rfl

private theorem intervalMin'_zero_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      intervalMin' = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change min (0 : Fin 2) ((stdSimplex.objEquiv x).toOrderHom i) = 0
  exact min_eq_left (Fin.zero_le _)

private theorem intervalMin'_zero_right :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫
      intervalMin' = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change min ((stdSimplex.objEquiv x).toOrderHom i) (0 : Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)

private theorem intervalMin'_one_left :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u})) ≫
      intervalMin' = 𝟙 Δ[1] := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change min (1 : Fin 2) ((stdSimplex.objEquiv x).toOrderHom i) =
    (stdSimplex.objEquiv x).toOrderHom i
  exact min_eq_right (Fin.le_last _)

private theorem intervalMin'_one_right :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫
      intervalMin' = 𝟙 Δ[1] := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change min ((stdSimplex.objEquiv x).toOrderHom i) (1 : Fin 2) =
    (stdSimplex.objEquiv x).toOrderHom i
  exact min_eq_left (Fin.le_last _)

/-- `maxSection J` and `maximalCoverSection J` coincide. -/
private theorem maxSection_eq_maximalCoverSection (J : InfinityGrothendieckTopology C) :
    maxSection J = CoveringSievePlus.maximalCoverSection J := by
  apply pullback.hom_ext
  · exact (maxSection_covForget J).trans (CoveringSievePlus.maximalCoverSection_covForget J).symm
  · unfold maxSection CoveringSievePlus.maximalCoverSection
    rw [pullback.lift_snd, pullback.lift_snd]
    rfl

/-- On a covering sieve `S ⊆ C_{/c}`, every arrow `f : d ⟶ c` in `S` has pullback sieve `f^* S = ⊤`,
so `σ|_S = s ∘ p|_S`. -/
theorem sievePullbackSection_restrict_sieve (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    S.subcomplex.ι ≫ sievePullbackSection J S hS =
      S.subcomplex.ι ≫ simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫
        maxSection J := by
  let p := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)
  apply pullback.hom_ext
  · change (S.subcomplex.ι ≫ sievePullbackSection J S hS) ≫ covForget J =
      (S.subcomplex.ι ≫ p ≫ maxSection J) ≫ covForget J
    rw [Category.assoc, sievePullbackSection_covForget, Category.assoc, Category.assoc,
      maxSection_covForget, Category.comp_id]
  · unfold sievePullbackSection maxSection
    rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, pullback.lift_snd]
    have hnat1 : S.subcomplex.ι ≫
          nerveAdjunction.unit.app (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) =
        nerveAdjunction.unit.app _ ≫ nerveMap (SSet.mapHomotopyCategory S.subcomplex.ι) :=
      nerveAdjunction.unit.naturality S.subcomplex.ι
    have hnat2 : p ≫ nerveAdjunction.unit.app C =
        nerveAdjunction.unit.app (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) ≫
          nerveMap (SSet.mapHomotopyCategory p) :=
      nerveAdjunction.unit.naturality p
    change S.subcomplex.ι ≫ nerveAdjunction.unit.app (simplicialOvercategory (SSet.const c)) ≫
        nerveMap (sievePullbackCovFunctor J S hS) =
      S.subcomplex.ι ≫ p ≫ nerveAdjunction.unit.app C ≫
        nerveMap (CovCat.maxSectionFunctor (infinityGrothendieckTopologyEquivHomotopy C J))
    rw [← Category.assoc S.subcomplex.ι, hnat1, ← Category.assoc p, hnat2,
      ← Category.assoc S.subcomplex.ι, ← Category.assoc S.subcomplex.ι, hnat1,
      Category.assoc, Category.assoc, Category.assoc]
    congr 1
    change nerveMap (SSet.mapHomotopyCategory S.subcomplex.ι ⋙ sievePullbackCovFunctor J S hS) =
      nerveMap ((SSet.mapHomotopyCategory S.subcomplex.ι ⋙ SSet.mapHomotopyCategory p) ⋙
        CovCat.maxSectionFunctor (infinityGrothendieckTopologyEquivHomotopy C J))
    congr 1
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun x y f ↦ ?_)
    · obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
      have hv : S.obj (HomotopyCategory.mk v.val) := (S.mem_subcomplex_obj_zero v.val).1 v.property
      have hmem : (homotopySieve S)
          ((overHomotopyFunctor c).obj (HomotopyCategory.mk v.val)).hom :=
        (sieveEquivObjectSieve_apply_obj c (homotopySieve S)
          (HomotopyCategory.mk v.val)).1
          (by simpa only [homotopySieve, OrderIso.apply_symm_apply] using hv)
      have htop : (homotopySieve S).pullback
          ((overHomotopyFunctor c).obj (HomotopyCategory.mk v.val)).hom = ⊤ := by
        ext d g
        exact iff_of_true ((homotopySieve S).downward_closed hmem g) trivial
      dsimp only [CategoryTheory.Functor.comp_obj, sievePullbackCovFunctor, CovCat.maxSectionFunctor]
      change CovCat.mk ((SSet.mapHomotopyCategory p).obj (HomotopyCategory.mk v.val))
          ((homotopySieve S).pullback ((overHomotopyFunctor c).obj (HomotopyCategory.mk v.val)).hom)
          _ =
        CovCat.mk ((SSet.mapHomotopyCategory p).obj (HomotopyCategory.mk v.val)) ⊤ _
      congr 1
    · apply CovCat.Hom.ext
      have hCompHom : ∀ {X Y Z : CovCat (infinityGrothendieckTopologyEquivHomotopy C J)}
          (a : X ⟶ Y) (b : Y ⟶ Z), (a ≫ b).hom = a.hom ≫ b.hom := fun _ _ ↦ rfl
      have hEqHom : ∀ {X Y : CovCat (infinityGrothendieckTopologyEquivHomotopy C J)} (h : X = Y),
          (eqToHom h).hom = eqToHom (congrArg CovCat.obj h) := by
        rintro _ _ rfl; rfl
      rw [hCompHom, hCompHom, hEqHom, hEqHom]
      simp [sievePullbackCovFunctor, CovCat.maxSectionFunctor]
      rfl

/-- At the final vertex `id_c` of `C_{/c}`, the covering sieve selected by `σ(id_c)` is `(c, S)`. -/
private theorem sigma_coverObjectSieve_id (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    (⟨(covForget J).app (op ⦋0⦌) ((sievePullbackSection J S hS).app (op ⦋0⦌)
        (overcategoryVertex (Edge.id c))),
      coverObjectSieve J ((sievePullbackSection J S hS).app (op ⦋0⦌)
        (overcategoryVertex (Edge.id c)))⟩ : Σ d : C _⦋0⦌, ObjectSieve d) = ⟨c, S⟩ := by
  rw [sigma_coverObjectSieve_sievePullbackSection J S hS (overcategoryVertex (Edge.id c))]
  have hedge : overVertexEdge c (overcategoryVertex (Edge.id c)) =
      SSet.yonedaEquiv.symm (Edge.id c).edge := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact overVertexEdgeStruct_overcategoryVertex (Edge.id c)
  have haux : ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (hf : edgeVertex f 1 = c),
      f = SSet.yonedaEquiv.symm (Edge.id c).edge →
      (⟨edgeVertex f 0, ObjectSieve.pullback f (hf.symm ▸ S)⟩ : Σ d : C _⦋0⦌, ObjectSieve d) =
        ⟨c, S⟩ := by
    rintro _ hf rfl
    have h1 := sigma_eq_of_edge (edgeOfMap (SSet.yonedaEquiv.symm (Edge.id c).edge)) (Edge.id c)
      (Equiv.apply_symm_apply _ _) hf (hf.symm ▸ S)
    have htr : ∀ {α : Type u} {P : α → Type _} {a b : α} (h : a = b) (x : P b),
        h ▸ (h.symm ▸ x) = x := by
      rintro _ _ _ _ rfl _; rfl
    rw [htr hf S, sieveEquivObjectSieve_pullback] at h1
    simpa only [homotopySieve, OrderIso.apply_symm_apply, HomotopyCategory.homMk_id,
      Sieve.pullback_id] using h1
  exact haux _ (overVertexEdge_target c _) hedge

omit [C.Quasicategory] in
/-- The uncurried arrow family `Δ[1] ⊗ S ⟶ C` agrees with `prismIn ≫ cylToCone ≫ sieveCocone`. -/
private theorem uncurry_overcategoryArrow_sieve {c : C _⦋0⦌} (S : ObjectSieve c) :
    uncurry (S.subcomplex.ι ≫ overcategoryArrow (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) =
      (β_ (Δ[1] : SSet.{u}) (S.subcomplex : SSet.{u})).hom ≫
        LeftExtensionCylinder.prismIn (stdSimplex.isTerminalObj₀.from (S.subcomplex : SSet.{u})) ≫
          cylToCone (S.subcomplex : SSet.{u}) ≫ sieveCocone c S := by
  rw [overcategoryArrow, overcategoryToFixedTargetArrowFiber]
  have h1 : S.subcomplex.ι ≫
      (fatOvercategoryComparison (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫
        (fatOvercategoryFixedTargetIso (SSet.const c)).hom) ≫
      pullback.fst (arrowEndpoint C 1) (SSet.const c) =
      (S.subcomplex.ι ≫ fatOvercategoryComparison (SSet.const c)) ≫
        (fatOvercategoryFixedTargetIso (SSet.const c)).hom ≫
        pullback.fst (arrowEndpoint C 1) (SSet.const c) := by
    simp only [Category.assoc]
  rw [h1, fatOvercategoryFixedTargetIso_hom_fst, fatOvercategoryHomEquiv_comparison]
  dsimp only [cylToCone, leftExtensionCylinderPointIsoFatJoin_unit]
  rw [← Category.assoc (LeftExtensionCylinder.prismIn _),
    (LeftExtensionCylinder.isPushout _).inl_desc_assoc, Category.assoc, Category.assoc]
  rw [← Category.assoc (β_ _ _).hom]
  congr 1

/-- Transport `plusFiberComparison J y_S` along `sigma_coverObjectSieve_id` to an explicit
categorical equivalence `S.subcomplex ⟶ Fiber (projection J) y_S` whose underlying arrow pair is
`(S.subcomplex.ι ≫ overcategoryArrow (const c), const y_S)`. -/
private theorem exists_sieveToFiber_id (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    let y_S := (sievePullbackSection J S hS).app (op ⦋0⦌) (overcategoryVertex (Edge.id c))
    ∃ g : (S.subcomplex : SSet.{u}) ⟶ FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y_S,
      SSet.categoricalEquivalences g ∧
      g ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
          (fullSubcategory (arrowPullback J) (objects J)).ι ≫
          pullback.fst (arrowEndpoint C 1) (covForget J) =
        S.subcomplex.ι ≫ overcategoryArrow (SSet.const c) ∧
      g ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
          (fullSubcategory (arrowPullback J) (objects J)).ι ≫
          pullback.snd (arrowEndpoint C 1) (covForget J) =
        SSet.const y_S := by
  intro y_S
  have hSig := sigma_coverObjectSieve_id J S hS
  have haux : ∀ (d : C _⦋0⦌) (T : ObjectSieve d)
      (h : (⟨d, T⟩ : Σ e : C _⦋0⦌, ObjectSieve e) = ⟨c, S⟩)
      (f : (T.subcomplex : SSet.{u}) ⟶ FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y_S),
      SSet.categoricalEquivalences f →
      (f ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
          (fullSubcategory (arrowPullback J) (objects J)).ι ≫
          pullback.fst (arrowEndpoint C 1) (covForget J) =
        T.subcomplex.ι ≫ overcategoryArrow (SSet.const d)) →
      (f ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
          (fullSubcategory (arrowPullback J) (objects J)).ι ≫
          pullback.snd (arrowEndpoint C 1) (covForget J) =
        SSet.const y_S) →
      ∃ g : (S.subcomplex : SSet.{u}) ⟶ FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) y_S,
        SSet.categoricalEquivalences g ∧
        g ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
            (fullSubcategory (arrowPullback J) (objects J)).ι ≫
            pullback.fst (arrowEndpoint C 1) (covForget J) =
          S.subcomplex.ι ≫ overcategoryArrow (SSet.const c) ∧
        g ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
            (fullSubcategory (arrowPullback J) (objects J)).ι ≫
            pullback.snd (arrowEndpoint C 1) (covForget J) =
          SSet.const y_S := by
    rintro d T h f hf hfst hsnd
    cases h
    exact ⟨f, hf, hfst, hsnd⟩
  refine haux _ _ hSig (plusFiberComparison J y_S) (categoricalEquivalences_plusFiberComparison J y_S) ?_ ?_
  · unfold plusFiberComparison
    dsimp only [FiberwiseKanMap.fiberIn]
    rw [pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc]
    have h1 : (overToArrowPullbackFiber J y_S ≫
        pullback.fst (pullback.snd (arrowEndpoint C 1) (covForget J))
          (FiberwiseKanMap.point y_S)) ≫
        pullback.fst (arrowEndpoint C 1) (covForget J) =
        overcategoryArrow (SSet.const ((covForget J).app (op ⦋0⦌) y_S)) := by
      rw [Category.assoc]
      exact overToArrowPullbackFiber_arrow J y_S
    rw [Category.assoc ((coverObjectSieve J y_S).subcomplex.ι)]
    exact congrArg ((coverObjectSieve J y_S).subcomplex.ι ≫ ·) h1
  · change plusFiberComparison J y_S ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
        CoveringSievePlus.projection J = SSet.const y_S
    dsimp only [FiberwiseKanMap.fiberIn]
    rw [pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The chosen equivalence `S.subcomplex ⟶ Fiber (projection J) (σ(id_c))`. -/
private def sieveToFiberId (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    (S.subcomplex : SSet.{u}) ⟶
      FiberwiseKanMap.Fiber (CoveringSievePlus.projection J)
        ((sievePullbackSection J S hS).app (op ⦋0⦌) (overcategoryVertex (Edge.id c))) :=
  (exists_sieveToFiber_id J S hS).choose

private theorem categoricalEquivalences_sieveToFiberId (J : InfinityGrothendieckTopology C)
    {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    SSet.categoricalEquivalences (sieveToFiberId J S hS) :=
  (exists_sieveToFiber_id J S hS).choose_spec.1

private theorem sieveToFiberId_fst (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sieveToFiberId J S hS ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) _ ≫
        (fullSubcategory (arrowPullback J) (objects J)).ι ≫
        pullback.fst (arrowEndpoint C 1) (covForget J) =
      S.subcomplex.ι ≫ overcategoryArrow (SSet.const c) :=
  (exists_sieveToFiber_id J S hS).choose_spec.2.1

private theorem sieveToFiberId_snd (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sieveToFiberId J S hS ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) _ ≫
        (fullSubcategory (arrowPullback J) (objects J)).ι ≫
        pullback.snd (arrowEndpoint C 1) (covForget J) =
      SSet.const ((sievePullbackSection J S hS).app (op ⦋0⦌) (overcategoryVertex (Edge.id c))) :=
  (exists_sieveToFiber_id J S hS).choose_spec.2.2

set_option maxHeartbeats 400000 in
/-- The explicit homotopy `Φ : S ⊗ Δ[1] ⟶ C⁺` from `s⁺ ∘ p|_S` (at `0`) to the fiber inclusion
`S ≃ π⁻¹(c, S) ↪ C⁺` (at `1`), constant under `source J` and projecting under `projection J` to
`prismIn ≫ cylToCone ≫ sieveConeToOver ≫ σ`. -/
private def sieveConePlusHomotopy (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    (S.subcomplex : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ plusSite J := by
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  let tK := stdSimplex.isTerminalObj₀.from K
  let B : K ⊗ (Δ[1] : SSet.{u}) ⟶ covInfinityCat J :=
    LeftExtensionCylinder.prismIn tK ≫ cylToCone K ≫ sieveConeToOver c S ≫
      sievePullbackSection J S hS
  let h₀ : K ⊗ (Δ[1] : SSet.{u}) ⟶ C :=
    LeftExtensionCylinder.prismIn tK ≫ cylToCone K ≫ sieveCocone c S
  let hTilde : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ C :=
    lift (snd Δ[1] _ ≫ fst K Δ[1])
      (lift (fst Δ[1] _) (snd Δ[1] _ ≫ snd K Δ[1]) ≫ intervalMin') ≫ h₀
  let A : K ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry hTilde
  have hAB : A ≫ arrowEndpoint C 1 = B ≫ covForget J := by
    rw [curry_arrowEndpoint]
    have hB : B ≫ covForget J = h₀ := by
      dsimp only [B, h₀]
      rw [Category.assoc, Category.assoc, Category.assoc, sievePullbackSection_covForget,
        sieveConeToOver_projection]
      rfl
    rw [hB]
    dsimp only [hTilde]
    rw [← Category.assoc]
    have h1 : leftCylinderEndpoint 1 (K ⊗ Δ[1]) ≫
        lift (snd Δ[1] _ ≫ fst K Δ[1])
          (lift (fst Δ[1] _) (snd Δ[1] _ ≫ snd K Δ[1]) ≫ intervalMin') = 𝟙 (K ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint]
      · rw [Category.assoc, lift_snd, ← Category.assoc, comp_lift, leftCylinderEndpoint, lift_fst,
          lift_snd_assoc, Category.id_comp]
        have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (snd K Δ[1]) =
            snd K Δ[1] ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 Δ[1]) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [h2, Category.assoc, intervalMin'_one_left, Category.comp_id]
    rw [h1, Category.id_comp]
  let Φ₀ : K ⊗ (Δ[1] : SSet.{u}) ⟶ arrowPullback J := pullback.lift A B hAB
  refine Subcomplex.lift Φ₀ (range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_)
  obtain ⟨v, i⟩ := z
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  fin_cases j
  · have hB0 : SSet.ι₀ ≫ B = S.subcomplex.ι ≫
        simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ maxSection J := by
      dsimp only [B]
      rw [← Category.assoc, ← Category.assoc, ← LeftExtensionCylinder.sourceIn,
        sourceIn_cylToCone, ← Category.assoc, sieveConeToOver_diagram,
        sievePullbackSection_restrict_sieve]
    have hcov : cover J (Φ₀.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 0)) =
        (maxSection J).app (op ⦋0⦌) ((S.subcomplex.ι ≫
          simplicialOvercategoryProjection (SSet.const c)).app (op ⦋0⦌) v) := by
      change (SSet.ι₀ ≫ Φ₀ ≫ pullback.snd (arrowEndpoint C 1) (covForget J)).app (op ⦋0⦌) v = _
      rw [pullback.lift_snd, hB0]
      rfl
    change arrowInCover J (Φ₀.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 0))
    unfold arrowInCover
    have htop : (chosenCover J (cover J (Φ₀.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 0)))).sieve = ⊤ := by
      rw [hcov, chosenCover_maxSection]
    have hmem : ∀ (X : CovCat (infinityGrothendieckTopologyEquivHomotopy C J)),
        X.sieve = ⊤ → ∀ {d : C.HomotopyCategory} (f : d ⟶ X.obj), X.sieve f := by
      intro X hX _ _; rw [hX]; trivial
    exact hmem _ htop _
  · let y_S := (sievePullbackSection J S hS).app (op ⦋0⦌) (overcategoryVertex (Edge.id c))
    have hB1 : SSet.ι₁ ≫ B = SSet.const y_S := by
      dsimp only [B]
      rw [← Category.assoc, LeftExtensionCylinder.timeOne_prismIn, Category.assoc,
        ← Category.assoc (LeftExtensionCylinder.targetIn _), targetIn_cylToCone,
        ← Category.assoc (simplicialRightConePoint.app _), sieveConeToOver_point,
        SSet.const_comp, SSet.comp_const]
    have hA1 : SSet.ι₁ ≫ A = S.subcomplex.ι ≫ overcategoryArrow (SSet.const c) := by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_overcategoryArrow_sieve]
      dsimp only [hTilde]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [SSet.ι₁, Category.assoc, lift_fst, whiskerLeft_snd_assoc, lift_fst]
        exact (CartesianMonoidalCategory.braiding_hom_fst (Δ[1] : SSet.{u}) K).symm
      · rw [Category.assoc, lift_snd, ← Category.assoc, comp_lift, whiskerLeft_fst,
          whiskerLeft_snd_assoc]
        simp only [SSet.ι₁, lift_snd]
        have h2 : lift (fst Δ[1] K) (snd Δ[1] K ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
            fst Δ[1] K ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [h2, Category.assoc, intervalMin'_one_right, Category.comp_id]
        exact (CartesianMonoidalCategory.braiding_hom_snd (Δ[1] : SSet.{u}) K).symm
    have hΦ1 : SSet.ι₁ ≫ Φ₀ =
        sieveToFiberId J S hS ≫ FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
          (fullSubcategory (arrowPullback J) (objects J)).ι := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hA1]
        exact (sieveToFiberId_fst J S hS).symm
      · rw [Category.assoc, pullback.lift_snd, hB1]
        exact (sieveToFiberId_snd J S hS).symm
    have hv1 : Φ₀.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 1) =
        (fullSubcategory (arrowPullback J) (objects J)).ι.app (op ⦋0⦌)
          ((sieveToFiberId J S hS ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S).app (op ⦋0⦌) v) := by
      change (SSet.ι₁ ≫ Φ₀).app (op ⦋0⦌) v = _
      rw [hΦ1]
      rfl
    change arrowInCover J (Φ₀.app (op ⦋0⦌) (v, stdSimplex.obj₀Equiv.symm 1))
    rw [hv1]
    exact (mem_fullSubcategory_obj_zero (objects J) _).1
      ((sieveToFiberId J S hS ≫
        FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S).app (op ⦋0⦌) v).2

private theorem sieveConePlusHomotopy_ι₀ (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    SSet.ι₀ ≫ sieveConePlusHomotopy J S hS =
      S.subcomplex.ι ≫ simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫
        maxPlusSection J := by
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  let tK := stdSimplex.isTerminalObj₀.from K
  apply (cancel_mono (fullSubcategory (arrowPullback J) (objects J)).ι).1
  rw [Category.assoc, sieveConePlusHomotopy, Subcomplex.lift_ι, Category.assoc, Category.assoc,
    maxPlusSection, Subcomplex.lift_ι]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, pullback.lift_fst]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, identityArrowMap, uncurry_natural_left,
      uncurry_natural_left, uncurry_curry]
    have h0 : SSet.ι₀ ≫ LeftExtensionCylinder.prismIn tK ≫ cylToCone K ≫ sieveCocone c S =
        S.subcomplex.ι ≫ simplicialOvercategoryProjection (SSet.const c) := by
      rw [← Category.assoc, ← Category.assoc, ← LeftExtensionCylinder.sourceIn, sourceIn_cylToCone,
        sieveCocone_diagram]
    rw [whiskerLeft_snd, whiskerLeft_snd_assoc, ← h0, ← Category.assoc (snd Δ[1] K),
      ← Category.assoc (Δ[1] ◁ SSet.ι₀)]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.ι₀]; rfl
    · rw [Category.assoc, lift_snd, ← Category.assoc, comp_lift, whiskerLeft_fst,
        whiskerLeft_snd_assoc]
      simp only [SSet.ι₀, lift_snd]
      have h2 : lift (fst Δ[1] K) (snd Δ[1] K ≫ SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
          fst Δ[1] K ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [h2, Category.assoc, intervalMin'_zero_right, SSet.comp_const]
      change SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        (snd Δ[1] K ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))) ≫ snd K Δ[1]
      rw [Category.assoc, lift_snd, SSet.comp_const]
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, pullback.lift_snd,
      ← Category.assoc, ← Category.assoc, ← LeftExtensionCylinder.sourceIn, sourceIn_cylToCone,
      ← Category.assoc, sieveConeToOver_diagram, sievePullbackSection_restrict_sieve]

private theorem sieveConePlusHomotopy_ι₁ (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    SSet.ι₁ ≫ sieveConePlusHomotopy J S hS =
      sieveToFiberId J S hS ≫
        FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J)
          ((sievePullbackSection J S hS).app (op ⦋0⦌) (overcategoryVertex (Edge.id c))) := by
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  let tK := stdSimplex.isTerminalObj₀.from K
  apply (cancel_mono (fullSubcategory (arrowPullback J) (objects J)).ι).1
  rw [Category.assoc, sieveConePlusHomotopy, Subcomplex.lift_ι]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, sieveToFiberId_fst]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_overcategoryArrow_sieve, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [SSet.ι₁, Category.assoc, lift_fst, whiskerLeft_snd_assoc, lift_fst]
      exact (CartesianMonoidalCategory.braiding_hom_fst (Δ[1] : SSet.{u}) K).symm
    · rw [Category.assoc, lift_snd, ← Category.assoc, comp_lift, whiskerLeft_fst,
        whiskerLeft_snd_assoc]
      simp only [SSet.ι₁, lift_snd]
      have h2 : lift (fst Δ[1] K) (snd Δ[1] K ≫ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
          fst Δ[1] K ≫ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [h2, Category.assoc, intervalMin'_one_right, Category.comp_id]
      exact (CartesianMonoidalCategory.braiding_hom_snd (Δ[1] : SSet.{u}) K).symm
  · rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, sieveToFiberId_snd,
      ← Category.assoc, LeftExtensionCylinder.timeOne_prismIn, Category.assoc,
      ← Category.assoc (LeftExtensionCylinder.targetIn _), targetIn_cylToCone,
      ← Category.assoc (simplicialRightConePoint.app _), sieveConeToOver_point,
      SSet.const_comp, SSet.comp_const]

private theorem sieveConePlusHomotopy_source (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sieveConePlusHomotopy J S hS ≫ CoveringSievePlus.source J =
      fst (S.subcomplex : SSet.{u}) Δ[1] ≫ S.subcomplex.ι ≫
        simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) := by
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  let tK := stdSimplex.isTerminalObj₀.from K
  rw [CoveringSievePlus.source, ← Category.assoc, sieveConePlusHomotopy, Subcomplex.lift_ι,
    pullback.lift_fst_assoc, curry_arrowEndpoint]
  have h0 : SSet.ι₀ ≫ LeftExtensionCylinder.prismIn tK ≫ cylToCone K ≫ sieveCocone c S =
      S.subcomplex.ι ≫ simplicialOvercategoryProjection (SSet.const c) := by
    rw [← Category.assoc, ← Category.assoc, ← LeftExtensionCylinder.sourceIn, sourceIn_cylToCone,
      sieveCocone_diagram]
  rw [← h0, ← Category.assoc (fst K Δ[1]), ← Category.assoc (leftCylinderEndpoint 0 _)]
  congr 1

private theorem sieveConePlusHomotopy_projection (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌}
    (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sieveConePlusHomotopy J S hS ≫ CoveringSievePlus.projection J =
      LeftExtensionCylinder.prismIn (stdSimplex.isTerminalObj₀.from (S.subcomplex : SSet.{u})) ≫
        cylToCone (S.subcomplex : SSet.{u}) ≫ sieveConeToOver c S ≫
          sievePullbackSection J S hS := by
  rw [CoveringSievePlus.projection, ← Category.assoc, sieveConePlusHomotopy, Subcomplex.lift_ι,
    pullback.lift_snd]

end SieveConeHomotopy

/-! ### Section 3: The middle vertical equivalence of HTT Remark 6.2.2.15 -/

section MiddleEquivalence

variable {C : SSet.{u}} [C.Quasicategory]

private abbrev ULiftU := SSet.uliftFunctor.{u + 1, u}

/-- Strict isomorphism `U(X) ⊗ U(Y) ≅ U(X ⊗ Y)`. -/
private def uliftTensorIso (X Y : SSet.{u}) :
    ULiftU.{u}.obj X ⊗ ULiftU.{u}.obj Y ≅ ULiftU.{u}.obj (X ⊗ Y) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ ULift.up (p.1.down, p.2.down)
      naturality := fun _ _ _ ↦ by ext p; rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ (ULift.up p.down.1, ULift.up p.down.2)
      naturality := fun _ _ _ ↦ by ext p; rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Strict isomorphism `(U(Kᵒᵖ))ᵒᵖ ⊗ Δ[1] ≅ U(K ⊗ Δ[1])`. -/
private def uliftOpOpTensorIntervalIso (K : SSet.{u}) :
    (ULiftU.{u}.obj K.op).op ⊗ (Δ[1] : SSet.{u + 1}) ≅
      ULiftU.{u}.obj (K ⊗ (Δ[1] : SSet.{u})) :=
  (uliftOpOpIso K ⊗ᵢ (uliftStdIso.{u, u + 1} ⦋1⦌).symm) ≪≫ uliftTensorIso K Δ[1]

private theorem uliftOpOpTensorIntervalIso_ι₀ (K : SSet.{u}) :
    SSet.ι₀ ≫ (uliftOpOpTensorIntervalIso K).hom =
      (uliftOpOpIso K).hom ≫ ULiftU.{u}.map SSet.ι₀ := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply ULift.ext; apply Prod.ext <;> rfl

private theorem uliftOpOpTensorIntervalIso_ι₁ (K : SSet.{u}) :
    SSet.ι₁ ≫ (uliftOpOpTensorIntervalIso K).hom =
      (uliftOpOpIso K).hom ≫ ULiftU.{u}.map SSet.ι₁ := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
  apply ULift.ext; apply Prod.ext <;> rfl

private theorem uliftOpOpTensorIntervalIso_fst (K : SSet.{u}) :
    (uliftOpOpTensorIntervalIso K).hom ≫ ULiftU.{u}.map (fst K Δ[1]) =
      fst _ Δ[1] ≫ (uliftOpOpIso K).hom := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
  apply ULift.ext; rfl

private theorem uliftOpOpTensorIntervalIso_snd (K : SSet.{u}) :
    (uliftOpOpTensorIntervalIso K).hom ≫ ULiftU.{u}.map (snd K Δ[1]) ≫
        (uliftStdIso.{u, u + 1} ⦋1⦌).hom = snd _ Δ[1] := by
  apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
  rfl

/-- Strict isomorphism `LeftExtensionCylinder (from K') ≅ U(LeftExtensionCylinder (from K))`
where `K' = (U(Kᵒᵖ))ᵒᵖ`. -/
private def uliftOpOpCylIso (K : SSet.{u}) :
    LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from ((ULiftU.{u}.obj K.op).op)) ≅
      ULiftU.{u}.obj (LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K)) := by
  let K' := (ULiftU.{u}.obj K.op).op
  let tK := stdSimplex.isTerminalObj₀.from K
  let tK' := stdSimplex.isTerminalObj₀.from K'
  let : PreservesColimit (span (SSet.ι₁ (X := K)) tK) ULiftU.{u} := by
    unfold ULiftU SSet.uliftFunctor; infer_instance
  have hPO := (LeftExtensionCylinder.isPushout tK).map ULiftU.{u}
  have hι1 : SSet.ι₁ ≫ (uliftOpOpTensorIntervalIso K).hom =
      (uliftOpOpIso K).hom ≫ ULiftU.{u}.map SSet.ι₁ :=
    uliftOpOpTensorIntervalIso_ι₁ K
  have hι1_inv : ULiftU.{u}.map SSet.ι₁ ≫ (uliftOpOpTensorIntervalIso K).inv =
      (uliftOpOpIso K).inv ≫ SSet.ι₁ := by
    rw [Iso.comp_inv_eq, Category.assoc, hι1, Iso.inv_hom_id_assoc]
  have htK : (uliftOpOpIso K).hom ≫ ULiftU.{u}.map tK = tK' ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).inv := by
    apply (cancel_mono (uliftStdIso.{u, u + 1} ⦋0⦌).hom).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have htK_inv : ULiftU.{u}.map tK ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).hom = (uliftOpOpIso K).inv ≫ tK' := by
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine
    { hom := (LeftExtensionCylinder.isPushout tK').desc
        ((uliftOpOpTensorIntervalIso K).hom ≫ ULiftU.{u}.map (LeftExtensionCylinder.prismIn tK))
        ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ ULiftU.{u}.map (LeftExtensionCylinder.targetIn tK))
        (by
          rw [← Category.assoc, hι1, Category.assoc, ← Functor.map_comp,
            LeftExtensionCylinder.timeOne_prismIn, Functor.map_comp, ← Category.assoc, htK,
            Category.assoc])
      inv := hPO.desc
        ((uliftOpOpTensorIntervalIso K).inv ≫ LeftExtensionCylinder.prismIn tK')
        ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ LeftExtensionCylinder.targetIn tK')
        (by
          rw [← Category.assoc, hι1_inv, Category.assoc, LeftExtensionCylinder.timeOne_prismIn,
            ← Category.assoc, ← htK_inv, Category.assoc])
      hom_inv_id := by
        apply (LeftExtensionCylinder.isPushout tK').hom_ext
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout tK').inl_desc, Category.assoc,
            hPO.inl_desc, Iso.hom_inv_id_assoc, Category.comp_id]
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout tK').inr_desc, Category.assoc,
            hPO.inr_desc, Iso.inv_hom_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply hPO.hom_ext
        · rw [← Category.assoc, hPO.inl_desc, Category.assoc,
            (LeftExtensionCylinder.isPushout tK').inl_desc, Iso.inv_hom_id_assoc, Category.comp_id]
        · rw [← Category.assoc, hPO.inr_desc, Category.assoc,
            (LeftExtensionCylinder.isPushout tK').inr_desc, Iso.hom_inv_id_assoc, Category.comp_id] }

private theorem uliftOpOpCylIso_prism (K : SSet.{u}) :
    LeftExtensionCylinder.prismIn (stdSimplex.isTerminalObj₀.from ((ULiftU.{u}.obj K.op).op)) ≫
        (uliftOpOpCylIso K).hom =
      (uliftOpOpTensorIntervalIso K).hom ≫
        ULiftU.{u}.map (LeftExtensionCylinder.prismIn (stdSimplex.isTerminalObj₀.from K)) :=
  (LeftExtensionCylinder.isPushout _).inl_desc _ _ _

private theorem uliftOpOpCylIso_target (K : SSet.{u}) :
    LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from ((ULiftU.{u}.obj K.op).op)) ≫
        (uliftOpOpCylIso K).hom =
      (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        ULiftU.{u}.map (LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K)) :=
  (LeftExtensionCylinder.isPushout _).inr_desc _ _ _

/-- The composite isomorphism `simplicialRightCone (U(Kᵒᵖ))ᵒᵖ ≅ (U((K^▷)ᵒᵖ))ᵒᵖ` matching
`oppositeLimitConeDiagram (overSieveValueCone ...)`. -/
private def opOpConeIso (K : SSet.{u}) :
    simplicialRightCone (ULiftU.{u}.obj K.op).op ≅
      (ULiftU.{u}.obj (simplicialRightCone K).op).op :=
  (simplicialLeftConeOpIso (ULiftU.{u}.obj K.op)).symm ≪≫
    opFunctor.mapIso (printedYonedaLiftedConeIso K.op).symm ≪≫
    opFunctor.mapIso (ULiftU.{u}.mapIso (oppositeUnderJoinSimplexIso K ⦋0⦌).symm)

set_option maxHeartbeats 400000 in
private theorem uliftJoinStdIso_inv_color (K : SSet.{u}) :
    (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
      ULiftU.{u}.map (simplicialJoinColor K Δ[0]) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom =
      simplicialJoinColor (ULiftU.{u}.obj K) Δ[0] := by
  rw [simplicialJoinColor_eq, simplicialJoinColor_eq, Functor.map_comp, ← Category.assoc]
  have hnat : (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
      ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from K ×ₘ stdSimplex.isTerminalObj₀.from Δ[0])) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (ULiftU.{u}.map (stdSimplex.isTerminalObj₀.from K) ×ₘ
          stdSimplex.isTerminalObj₀.from Δ[0]) ≫ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc]
    apply (Iso.eq_comp_inv _).2
    dsimp only [uliftJoinStdIso]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, ← Category.assoc]
    rw [uliftJoinIso_naturality.{u, u + 1}, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
    congr 1
  rw [← Category.assoc, hnat, Category.assoc]
  have hΔ : (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌).inv ≫
      ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
      (uliftStdIso.{u, u + 1} ⦋1⦌).hom =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ×ₘ 𝟙 Δ[0]) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom := by
    let e0 : LeanFormalizations.Quasicategories.simplicialJoin (ULiftU.{u}.obj (Δ[0] : SSet.{u}))
          (Δ[0] : SSet.{u + 1}) ≅
        LeanFormalizations.Quasicategories.simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.mapIso
        ((uliftStdIso.{u, u + 1} ⦋0⦌).prod (Iso.refl _))
    apply (Iso.cancel_iso_inv_left e0 _ _).1
    rw [← Category.assoc e0.inv]
    change (e0.inv ≫ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌).inv) ≫ _ =
      e0.inv ≫ e0.hom ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom
    rw [Iso.inv_hom_id_assoc]
    apply simplicialJoinStd_hom_ext
    · have h1 : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
          e0.inv ≫ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌).inv =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
            ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0]) := by
        apply (Iso.cancel_iso_hom_right _ _ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌)).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
        have hinl : ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinInl
              (Δ[0] : SSet.{u}) Δ[0]) ≫ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌).hom =
            LeanFormalizations.Quasicategories.simplicialJoinInl (ULiftU.{u}.obj Δ[0]) Δ[0] :=
          uliftJoinStdIso_inl.{u, u + 1} Δ[0] ⦋0⦌
        rw [hinl]
        exact LeanFormalizations.Quasicategories.simplicialJoinInl_naturality
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv (𝟙 Δ[0])
      rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc,
        ← Category.assoc (ULiftU.{u}.map _), ← Functor.map_comp,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      apply SSet.hom_ext; intro ⟨n⟩; apply ConcreteCategory.hom_ext; intro z; rfl
    · have h2 : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫
          e0.inv ≫ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌).inv =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
            ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0]) := by
        apply (Iso.cancel_iso_hom_right _ _ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌)).1
        rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
        have hinr : ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinInr
              (Δ[0] : SSet.{u}) Δ[0]) ≫ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌).hom =
            (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
              LeanFormalizations.Quasicategories.simplicialJoinInr (ULiftU.{u}.obj Δ[0]) Δ[0] := by
          dsimp only [uliftJoinStdIso]
          rw [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, ← Category.assoc,
            uliftJoinIso_inr]
          exact LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
            (𝟙 (ULiftU.{u}.obj Δ[0])) (uliftStdIso.{u, u + 1} ⦋0⦌).hom
        have hstep : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
            ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinInr
              (Δ[0] : SSet.{u}) Δ[0]) ≫ (uliftJoinStdIso.{u, u + 1} Δ[0] ⦋0⦌).hom =
            LeanFormalizations.Quasicategories.simplicialJoinInr (ULiftU.{u}.obj Δ[0]) Δ[0] := by
          rw [hinr, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        rw [hstep]
        exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv (𝟙 Δ[0])).trans (Category.id_comp _)
      rw [← Category.assoc, ← Category.assoc, h2, Category.assoc, Category.assoc,
        ← Category.assoc (ULiftU.{u}.map _), ← Functor.map_comp,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      apply SSet.hom_ext; intro ⟨n⟩; apply ConcreteCategory.hom_ext; intro z; rfl
  rw [Category.assoc, hΔ, ← Category.assoc,
    ← LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_comp]
  congr 1

set_option maxHeartbeats 400000 in
private theorem opOpConeIso_hom_comp_uliftOpOp_color (K : SSet.{u}) :
    (opOpConeIso K).hom ≫ (uliftOpOpIso (simplicialRightCone K)).hom ≫
        ULiftU.{u}.map (simplicialJoinColor K Δ[0]) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom =
      simplicialJoinColor (ULiftU.{u}.obj K.op).op Δ[0] := by
  let K' := (ULiftU.{u}.obj K.op).op
  let φ : simplicialRightCone K' ⟶ simplicialRightCone K' :=
    (opOpConeIso K).hom ≫ (uliftOpOpIso (simplicialRightCone K)).hom ≫
      (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom ≫
      simplicialRightConeFunctor.map (uliftOpOpIso K).inv
  have hφ_id : φ = 𝟙 (simplicialRightCone K') := by
    dsimp only [simplicialRightCone, simplicialRightConeFunctor, Functor.comp_obj,
      Functor.prod'_obj, Functor.id_obj, Functor.const_obj_obj]
    apply simplicialJoin_endomorphism_eq_id
    · -- On `inl K' Δ[0]`:
      have h1 : simplicialRightConeDiagram.app K' ≫ (opOpConeIso K).hom =
          opFunctor.map (ULiftU.{u}.map (opFunctor.map (simplicialRightConeDiagram.app K))) := by
        dsimp only [opOpConeIso]
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc]
        rw [simplicialLeftConeOpIso_inv_diagram, ← opFunctor.map_comp,
          printedYonedaLiftedConeIso_diagram, ← opFunctor.map_comp]
        have h2 : simplicialLeftConeDiagram.app K.op ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
            opFunctor.map (simplicialRightConeDiagram.app K) := by
          rw [Iso.comp_inv_eq]
          exact (oppositeUnderJoinSimplexIso_fixed K ⦋0⦌).symm
        change opFunctor.map (ULiftU.{u}.map (simplicialLeftConeDiagram.app K.op) ≫
            ULiftU.{u}.map (oppositeUnderJoinSimplexIso K ⦋0⦌).inv) = _
        rw [← Functor.map_comp, h2]
      change simplicialRightConeDiagram.app K' ≫ φ = simplicialRightConeDiagram.app K'
      dsimp only [φ]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h1, uliftOpOpIso_naturality,
        Category.assoc]
      have hinl : ULiftU.{u}.map (simplicialRightConeDiagram.app K) ≫
          (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom =
          simplicialRightConeDiagram.app (ULiftU.{u}.obj K) :=
        uliftJoinStdIso_inl.{u, u + 1} K ⦋0⦌
      change (uliftOpOpIso K).hom ≫ ULiftU.{u}.map (simplicialRightConeDiagram.app K) ≫
          (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom ≫
          simplicialRightConeFunctor.map (uliftOpOpIso K).inv = _
      rw [← Category.assoc (ULiftU.{u}.map _), hinl]
      have hnat : (uliftOpOpIso K).hom ≫ simplicialRightConeDiagram.app (ULiftU.{u}.obj K) ≫
          simplicialRightConeFunctor.map (uliftOpOpIso K).inv =
          (uliftOpOpIso K).hom ≫ (uliftOpOpIso K).inv ≫ simplicialRightConeDiagram.app K' := by
        congr 1
        exact (simplicialRightConeDiagram.naturality (uliftOpOpIso K).inv).symm
      rw [hnat, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    · -- On `inr K' Δ[0]`:
      have h1 : simplicialRightConePoint.app K' ≫ (opOpConeIso K).hom ≫
          (uliftOpOpIso (simplicialRightCone K)).hom =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ ULiftU.{u}.map (simplicialRightConePoint.app K) := by
        apply SSet.yonedaEquiv.injective
        let apexK : (simplicialRightCone K) _⦋0⦌ := simplicialRightConeVertex K
        have hPointEq : simplicialRightConePoint.app K = SSet.const apexK := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const]
          rfl
        have hL : simplicialRightConePoint.app K' ≫ (opOpConeIso K).hom =
            SSet.const (opULiftVertex apexK) := by
          apply (Iso.cancel_iso_hom_left (stdSimplex.opIso.{u + 1} ⦋0⦌) _ _).1
          dsimp only [opOpConeIso]
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc]
          have hpt : ((stdSimplex.opIso.{u + 1} ⦋0⦌).hom ≫ simplicialRightConePoint.app K') ≫
              (simplicialLeftConeOpIso (ULiftU.{u}.obj K.op)).inv =
              opFunctor.map (simplicialLeftConePoint.app (ULiftU.{u}.obj K.op)) := by
            rw [Iso.comp_inv_eq]
            exact (simplicialLeftConeOpIso_point (ULiftU.{u}.obj K.op)).symm
          rw [hpt, ← opFunctor.map_comp, printedYonedaLiftedConeIso_point, ← opFunctor.map_comp]
          have hop := oppositeCoconeDiagram_point (𝟙 (simplicialRightCone K))
            (by rw [Category.comp_id]; exact hPointEq)
          rw [oppositeCoconeDiagram] at hop
          have hop' : simplicialLeftConePoint.app K.op ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
              SSet.const (opObjEquiv.symm apexK) := by
            have hmid : (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫
                opFunctor.map (𝟙 (simplicialRightCone K)) =
                (oppositeUnderJoinSimplexIso K ⦋0⦌).inv := by
              change (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ 𝟙 _ = _
              exact Category.comp_id _
            rw [hmid] at hop
            exact hop
          change opFunctor.map ((uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
              ULiftU.{u}.map (simplicialLeftConePoint.app K.op) ≫
              ULiftU.{u}.map (oppositeUnderJoinSimplexIso K ⦋0⦌).inv) = _
          rw [← Functor.map_comp, hop', uliftStdIso_inv_map_const]
          apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro z
          rfl
        rw [← Category.assoc, hL, SSet.const_comp, hPointEq, uliftStdIso_inv_map_const,
          SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
        rfl
      change simplicialRightConePoint.app K' ≫ φ = simplicialRightConePoint.app K'
      dsimp only [φ]
      rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialRightConePoint.app K'),
        h1, Category.assoc]
      have hinr : ULiftU.{u}.map (simplicialRightConePoint.app K) ≫
          (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).hom =
          (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialRightConePoint.app (ULiftU.{u}.obj K) := by
        have hstep1 : ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) ≫
            (uliftJoinIso.{u, u + 1} K Δ[0]).hom =
            LeanFormalizations.Quasicategories.simplicialJoinInr (ULiftU.{u}.obj K)
              (ULiftU.{u}.obj Δ[0]) :=
          uliftJoinIso_inr.{u, u + 1} K Δ[0]
        have hstep2 : LeanFormalizations.Quasicategories.simplicialJoinInr (ULiftU.{u}.obj K)
              (ULiftU.{u}.obj Δ[0]) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (ULiftU.{u}.obj K) ×ₘ (uliftStdIso.{u, u + 1} ⦋0⦌).hom) =
            (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
              LeanFormalizations.Quasicategories.simplicialJoinInr (ULiftU.{u}.obj K) Δ[0] :=
          LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
            (𝟙 (ULiftU.{u}.obj K)) (uliftStdIso.{u, u + 1} ⦋0⦌).hom
        change ULiftU.{u}.map (LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0]) ≫
            (uliftJoinIso.{u, u + 1} K Δ[0]).hom ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
              (𝟙 (ULiftU.{u}.obj K) ×ₘ (uliftStdIso.{u, u + 1} ⦋0⦌).hom) =
            (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫
              LeanFormalizations.Quasicategories.simplicialJoinInr (ULiftU.{u}.obj K) Δ[0]
        rw [← Category.assoc, hstep1, hstep2]
      rw [← Category.assoc (ULiftU.{u}.map _), hinr]
      have hnat : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
          ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ simplicialRightConePoint.app (ULiftU.{u}.obj K)) ≫
          simplicialRightConeFunctor.map (uliftOpOpIso K).inv =
          simplicialRightConePoint.app K' := by
        rw [Category.assoc, Iso.inv_hom_id_assoc]
        have h2 := simplicialRightConePoint.naturality (uliftOpOpIso K).inv
        dsimp only [Functor.const_obj_map] at h2
        rw [← h2]
        exact Category.id_comp _
      exact hnat
  have hIsoEq : (opOpConeIso K).hom ≫ (uliftOpOpIso (simplicialRightCone K)).hom =
      simplicialRightConeFunctor.map (uliftOpOpIso K).hom ≫ (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv := by
    have h1 := congrArg (· ≫ simplicialRightConeFunctor.map (uliftOpOpIso K).hom ≫
        (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv) hφ_id
    dsimp only [φ] at h1
    simp only [Category.assoc, Category.id_comp] at h1
    have hinv : simplicialRightConeFunctor.map (uliftOpOpIso K).inv ≫
        simplicialRightConeFunctor.map (uliftOpOpIso K).hom = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [← Category.assoc (simplicialRightConeFunctor.map (uliftOpOpIso K).inv), hinv,
      Category.id_comp, Iso.hom_inv_id, Category.comp_id] at h1
    exact h1
  rw [← Category.assoc, hIsoEq, Category.assoc]
  have hcol' : simplicialRightConeFunctor.map (uliftOpOpIso K).hom ≫
      (uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫ ULiftU.{u}.map (simplicialJoinColor K Δ[0]) ≫
        (uliftStdIso.{u, u + 1} ⦋1⦌).hom =
      simplicialRightConeFunctor.map (uliftOpOpIso K).hom ≫
        simplicialJoinColor (ULiftU.{u}.obj K) Δ[0] :=
    congrArg (simplicialRightConeFunctor.map (uliftOpOpIso K).hom ≫ ·) (uliftJoinStdIso_inv_color K)
  rw [hcol']
  exact simplicialJoinColor_naturality (uliftOpOpIso K).hom (𝟙 Δ[0])

set_option maxHeartbeats 1200000 in
/-- **HTT Remark 6.2.2.15 (limit cone for `F₀`).** For a covering sieve `S = C⁽⁰⁾_{/c}` and a
presheaf `F ∈ P(C)`, the value cone `overSieveValueCone c S F₀` of `F₀ = sieveLimitPresheaf J S hS F`
with apex `F₀(id_c)` and base `F₀|_S` is a limit diagram in `spaces`. -/
theorem isLimitDiagram_overSieveValueCone_sieveLimitPresheaf (J : InfinityGrothendieckTopology C)
    {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    IsLimitDiagram (overSieveValueCone c S (sieveLimitPresheaf J S hS F)) := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let K : SSet.{u} := (S.subcomplex : SSet.{u})
  let : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : K.Quasicategory := fullSubcategory_quasicategory _
  let K' : SSet.{u + 1} := (ULiftU.{u}.obj K.op).op
  let : K.op.Quasicategory := quasicategory_op
  let : (ULiftU.{u}.obj K.op).Quasicategory := (quasicategory_ulift_iff K.op).2 inferInstance
  let : K'.Quasicategory := quasicategory_op
  let G : (presheaves (plusSite J)) _⦋0⦌ := (sourceRestriction J).app (op ⦋0⦌) F
  let δ := projectionOpIndexing J
  -- Obtain the left Kan extension cylinder `H` computing `π_* (e^* F)` in `spacesᵒᵖ`.
  obtain ⟨H, hHsrc, hHtgt, hHkan⟩ := exists_isLeftKan_projectionRightExtension J G
  -- Lift `Φ : K ⊗ Δ[1] ⟶ plusSite J` to `Φ' : K' ⊗ Δ[1] ⟶ (U((C⁺)ᵒᵖ))ᵒᵖ`.
  let Φ := sieveConePlusHomotopy J S hS
  let Φ' : K' ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ULiftU.{u}.obj (plusSite J).op).op :=
    (uliftOpOpTensorIntervalIso K).hom ≫ ULiftU.{u}.map Φ ≫ (uliftOpOpIso (plusSite J)).inv
  -- Build the square `Ψ : (K' ⊗ Δ[1]) ⊗ Δ[1] ⟶ spacesᵒᵖ`.
  let Ψ : (K' ⊗ (Δ[1] : SSet.{u + 1})) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}.op :=
    (Φ' ▷ (Δ[1] : SSet.{u + 1})) ≫ LeftExtensionCylinder.prismIn δ ≫ H
  -- Prepare the four boundary data for `isLeftKanExtensionAlong_of_cylinderSquare`:
  let y_S : (covInfinityCat J) _⦋0⦌ :=
    (sievePullbackSection J S hS).app (op ⦋0⦌) (overcategoryVertex (Edge.id c))
  let b_S : ((ULiftU.{u}.obj (covInfinityCat J).op).op) _⦋0⦌ := opULiftVertex y_S
  let a : spaces.{u}.op _⦋0⦌ :=
    (opFunctor.map (presheaves.vertexEquiv _ ((projectionRightExtension J).app (op ⦋0⦌) G))).app
      (op ⦋0⦌) b_S
  let f : K' ⟶ spaces.{u}.op :=
    opFunctor.map (ULiftU.{u}.map (opFunctor.map (S.subcomplex.ι ≫
      simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)))) ≫
      opFunctor.map (presheaves.vertexEquiv C F)
  -- Side `t = 0`: constant in `u` at `f`.
  have h_t0 : SSet.ι₀ ≫ Ψ = fst K' Δ[1] ≫ f := by
    dsimp only [Ψ]
    rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, ← LeftExtensionCylinder.sourceIn, hHsrc]
    have hsrcG : opFunctor.map (presheaves.vertexEquiv (plusSite J) G) =
        opFunctor.map (ULiftU.{u}.map (opFunctor.map (CoveringSievePlus.source J))) ≫
          opFunctor.map (presheaves.vertexEquiv C F) := by
      rw [restrict_vertex, Functor.map_comp]
    rw [hsrcG, ← Category.assoc, ← Category.assoc (fst K' Δ[1])]
    congr 1
    have hnat : (uliftOpOpIso (plusSite J)).inv ≫
        opFunctor.map (ULiftU.{u}.map (opFunctor.map (CoveringSievePlus.source J))) =
        ULiftU.{u}.map (CoveringSievePlus.source J) ≫ (uliftOpOpIso C).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← uliftOpOpIso_naturality, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    change ((uliftOpOpTensorIntervalIso K).hom ≫ ULiftU.{u}.map Φ ≫
        (uliftOpOpIso (plusSite J)).inv) ≫ _ = _
    rw [Category.assoc, Category.assoc, hnat, ← Category.assoc (ULiftU.{u}.map Φ),
      ← Functor.map_comp, sieveConePlusHomotopy_source, Functor.map_comp]
    change (((uliftOpOpTensorIntervalIso K).hom ≫ ULiftU.{u}.map (fst K Δ[1])) ≫
        ULiftU.{u}.map (S.subcomplex.ι ≫ simplicialOvercategoryProjection (SSet.const c))) ≫
        (uliftOpOpIso C).inv = _
    rw [uliftOpOpTensorIntervalIso_fst, Category.assoc, Category.assoc]
    congr 1
  -- Prepare fiberwise Kan property of `H`.
  let α : LeftExtension δ (opFunctor.map (presheaves.vertexEquiv _ G)) :=
    LeftExtension.cylinderEquiv.symm ⟨H, hHsrc⟩
  have hαcyl : α.toCylinder = H := by
    rw [← LeftExtension.cylinderEquiv_apply_val, Equiv.apply_symm_apply]
  have hαkan : α.IsLeftKan := by
    change IsLeftKanExtensionAlong α.toCylinder; rw [hαcyl]; exact hHkan
  have hδ : IsCocartesianFibration δ := isCocartesianFibration_projectionOpIndexing J
  have hId : IsCocartesianFibration (𝟙 ((ULiftU.{u}.obj (covInfinityCat J).op).op)) :=
    (isCocartesianFibration_iff_shared _).2
      (cocartesianFibrations_of_leftFibrations _ (leftFibrations.id_mem _))
  have hPres : ∀ e, IsCocartesianEdge δ e → IsCocartesianEdge (𝟙 _) (e ≫ δ) := fun e _ ↦
    (isCocartesianEdge_iff_shared _ _).2
      (isCocartesianEdge_of_leftFibrations _ (leftFibrations.id_mem _) (e ≫ δ))
  have hFibAll := (α.isLeftKan_iff_strictFibers (w := Category.comp_id δ) hδ hId hPres).1 hαkan
  -- Side `u = 0`: every vertex `x : K' _⦋0⦌` maps to `s⁺(d)`, which is final in its fiber!
  have h_u0 : ∀ x : K' _⦋0⦌, IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (lift (lift (SSet.const x) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ Ψ)))) := by
    intro x
    let v : K _⦋0⦌ := ((uliftOpOpIso K).hom.app (op ⦋0⦌) x).down
    let d : C _⦋0⦌ := (S.subcomplex.ι ≫
      simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v
    let yd : (covInfinityCat J) _⦋0⦌ := (maxSection J).app (op ⦋0⦌) d
    let bd : ((ULiftU.{u}.obj (covInfinityCat J).op).op) _⦋0⦌ := opULiftVertex yd
    let xd : (plusSite J) _⦋0⦌ := (maxPlusSection J).app (op ⦋0⦌) d
    let ad : ((ULiftU.{u}.obj (plusSite J).op).op) _⦋0⦌ := opULiftVertex xd
    -- Identify `Φ'(x, 0) = ad`.
    have hΦ'0 : lift (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ K')
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ Φ' = SSet.const ad := by
      have h1 : lift (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ K')
          (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
          (SSet.const x : (Δ[1] : SSet.{u + 1}) ⟶ K') ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
      rw [h1, Category.assoc]
      have hι0 : SSet.ι₀ ≫ Φ' = (uliftOpOpIso K).hom ≫ ULiftU.{u}.map (SSet.ι₀ ≫ Φ) ≫
          (uliftOpOpIso (plusSite J)).inv := by
        dsimp only [Φ']
        rw [← Category.assoc, uliftOpOpTensorIntervalIso_ι₀, Category.assoc,
          ← Category.assoc (ULiftU.{u}.map SSet.ι₀), ← Functor.map_comp]
      rw [hι0, sieveConePlusHomotopy_ι₀, ← Category.assoc, ← Category.assoc, SSet.const_comp]
      have hx : (uliftOpOpIso K).hom.app (op ⦋0⦌) x = ULift.up v := rfl
      rw [hx, SSet.const_comp, SSet.const_comp]
      rfl
    -- Identify `Fiber δ bd ≅ ULiftU.obj (Fiber (projection J) yd)` and apply `isIso_prismEdge_of_isLeftKan_toTerminal_final`.
    let : PreservesLimitsOfShape WalkingCospan ULiftU.{u} := by
      unfold ULiftU SSet.uliftFunctor; infer_instance
    have hConstY : SSet.const bd ≫ (uliftOpOpIso (covInfinityCat J)).hom =
        (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ ULiftU.{u}.map (SSet.const yd) := by
      apply SSet.hom_ext; intro ⟨n⟩; apply ConcreteCategory.hom_ext; intro z
      apply ULift.ext; rfl
    let pb1 := IsPullback.of_hasPullback δ (SSet.const bd : (Δ[0] : SSet.{u + 1}) ⟶ _)
    let pb2 := (IsPullback.of_hasPullback (CoveringSievePlus.projection J)
      (SSet.const yd : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)).map ULiftU.{u}
    have hPbFib : IsPullback
        (FiberwiseKanMap.fiberIn δ bd ≫ (uliftOpOpIso (plusSite J)).hom)
        (pullback.snd δ (SSet.const bd) ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).inv)
        (ULiftU.{u}.map (CoveringSievePlus.projection J))
        (ULiftU.{u}.map (SSet.const yd : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)) := by
      have hSq : IsPullback (uliftOpOpIso (plusSite J)).hom δ
          (ULiftU.{u}.map (CoveringSievePlus.projection J)) (uliftOpOpIso (covInfinityCat J)).hom :=
        IsPullback.of_horiz_isIso ⟨(uliftOpOpIso_naturality (CoveringSievePlus.projection J)).symm⟩
      refine (pb1.paste_horiz hSq).of_iso (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌).symm
        (Iso.refl _) (by simp) (by simp) (by simp) ?_
      simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, hConstY]
    let fibIso : FiberwiseKanMap.Fiber δ bd ≅
        ULiftU.{u}.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) yd) :=
      hPbFib.isoIsPullback _ _ pb2
    let : (plusSite J).Quasicategory := plusSite_quasicategory J
    let : InnerFibration (CoveringSievePlus.projection J) :=
      innerFibration_of_isCocartesianFibration (isCocartesianFibration_sieveProjection J)
    let : InnerFibration (pullback.snd (CoveringSievePlus.projection J)
        (SSet.const yd : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J)) :=
      ⟨innerFibrations.of_isPullback
        (IsPullback.of_hasPullback (CoveringSievePlus.projection J) (SSet.const yd))
        (mem_innerFibrations _)⟩
    let : (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) yd).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (CoveringSievePlus.projection J)
        (SSet.const yd : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J))
    let : (ULiftU.{u}.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) yd)).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    let : InnerFibration fibIso.hom := ⟨innerFibrations.of_isIso fibIso.hom⟩
    let : (FiberwiseKanMap.Fiber δ bd).Quasicategory := quasicategory_of_innerFibration fibIso.hom
    let : FunctorToTypes.Small.{u} (FiberwiseKanMap.Fiber δ bd) := fun n ↦ by
      let : Small.{u} ((ULiftU.{u}.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) yd)).obj n) :=
        small_ulift _
      exact small_of_injective ((mono_iff_injective (fibIso.hom.app n)).1 inferInstance)
    let aFib : (FiberwiseKanMap.Fiber δ bd) _⦋0⦌ :=
      fibIso.inv.app (op ⦋0⦌) (ULift.up (maxPlusSectionFiberVertex J d))
    have haFib_fin : IsFinal (FiberwiseKanMap.Fiber δ bd) aFib := by
      have h1 : IsFinal (ULiftU.{u}.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) yd))
          (ULift.up (maxPlusSectionFiberVertex J d)) := by
        intro n g hg
        let ff := fullyFaithfulSSetULift.{u, u + 1}
        let bIso := liftBoundaryIso.{u} (n + 1)
        let dIso := uliftStdIso.{u, u + 1} ⦋n + 1⦌
        let g' := ff.preimage (bIso.hom ≫ g)
        have hv := congrArg (fun m : ULiftU.{u}.obj (∂Δ[n + 1] : SSet.{u}) ⟶ ULiftU.{u}.obj _ ↦
          m.app (op ⦋0⦌) (ULift.up (boundaryLastVertex.{u} n))) (ff.map_preimage (bIso.hom ≫ g))
        change ULift.up (g'.app (op ⦋0⦌) (boundaryLastVertex n)) =
          g.app (op ⦋0⦌) (boundaryLastVertex n) at hv
        rw [hg] at hv
        obtain ⟨k, hk⟩ := isFinal_maxPlusSectionFiberVertex J d n g' (ULift.up.inj hv)
        refine ⟨dIso.inv ≫ ULiftU.{u}.map k, ?_⟩
        apply (cancel_epi bIso.hom).1
        have hi : bIso.hom ≫ (boundary (n + 1)).ι = ULiftU.{u}.map (boundary (n + 1)).ι ≫ dIso.hom := rfl
        rw [← Category.assoc, hi, Category.assoc, dIso.hom_inv_id_assoc, ← Functor.map_comp, hk]
        exact ff.map_preimage _
      exact h1.map_iso fibIso.symm
    have hT : IsTerminal (FiberwiseKanMap.Fiber (𝟙 ((ULiftU.{u}.obj (covInfinityCat J).op).op)) bd) :=
      stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 _) (SSet.const bd))).symm
    let β := FiberwiseKanMap.restrictExtension (Category.comp_id δ) bd α
    have hFrom : FiberwiseKanMap.fiberMap (Category.comp_id δ) bd = hT.from _ := hT.hom_ext _ _
    let transport : ∀ {X Y Z : SSet.{u + 1}} [Z.Quasicategory] {g₁ g₂ : X ⟶ Y} {F₀ : X ⟶ Z}
        (hg : g₁ = g₂) (e : LeftExtension g₁ F₀), e.IsLeftKan →
        { e' : LeftExtension g₂ F₀ //
          e'.IsLeftKan ∧
          LeftExtensionCylinder.prismIn g₂ ≫ e'.toCylinder =
            LeftExtensionCylinder.prismIn g₁ ≫ e.toCylinder } := by
      intro X Y Z _ g₁ g₂ F₀ hg e he; subst hg; exact ⟨e, he, rfl⟩
    obtain ⟨β', hβ'Kan, hβ'Prism⟩ := transport hFrom β (hFibAll bd)
    have hIsoPrism := isIso_prismEdge_of_isLeftKan_toTerminal_final hT β' hβ'Kan haFib_fin
    have haFib_in : (FiberwiseKanMap.fiberIn δ bd).app (op ⦋0⦌) aFib = ad := by
      apply (mono_iff_injective ((uliftOpOpIso (plusSite J)).hom.app (op ⦋0⦌))).1 inferInstance
      have hcomm : fibIso.inv ≫ FiberwiseKanMap.fiberIn δ bd ≫ (uliftOpOpIso (plusSite J)).hom =
          ULiftU.{u}.map (FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) yd) := by
        rw [Iso.inv_comp_eq]
        exact hPbFib.isoIsPullback_hom_fst _ _ pb2 |>.symm
      have h1 := congrArg (fun m : ULiftU.{u}.obj (FiberwiseKanMap.Fiber (CoveringSievePlus.projection J) yd) ⟶
          ULiftU.{u}.obj (plusSite J) ↦ m.app (op ⦋0⦌) (ULift.up (maxPlusSectionFiberVertex J d))) hcomm
      change (uliftOpOpIso (plusSite J)).hom.app (op ⦋0⦌)
        ((FiberwiseKanMap.fiberIn δ bd).app (op ⦋0⦌) aFib) =
        ULift.up ((FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) yd).app (op ⦋0⦌)
          (maxPlusSectionFiberVertex J d)) at h1
      rw [h1, maxPlusSectionFiberVertex_fiberIn]
      rfl
    have hEdgeEq : lift (SSet.const aFib) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        LeftExtensionCylinder.prismIn (hT.from _) ≫ β'.toCylinder =
        lift (lift (SSet.const x) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ Ψ := by
      rw [hβ'Prism, FiberwiseKanMap.restrictExtension_toCylinder, hαcyl,
        FiberwiseKanMap.cylinderIn_prism_assoc]
      dsimp only [Ψ]
      rw [← Category.assoc (lift (SSet.const aFib) _), ← Category.assoc (lift (lift _ _) _)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, haFib_in, hΦ'0]
      · simp
    have htr : ∀ {g₁ g₂ : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}.op}, g₁ = g₂ →
        IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv g₁))) →
        IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv g₂))) := by
      rintro _ _ rfl h; exact h
    exact htr hEdgeEq hIsoPrism
  -- Side `u = 1`: `C₁` is the restriction of `H` to the fiber over `y_S` along `sieveToFiberId`, hence left Kan!
  let tK' := stdSimplex.isTerminalObj₀.from K'
  let ψFib : K' ⟶ FiberwiseKanMap.Fiber δ b_S :=
    pullback.lift
      (opFunctor.map (ULiftU.{u}.map (opFunctor.map (sieveToFiberId J S hS ≫
        FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S))))
      tK'
      (by
        have hcomp : sieveToFiberId J S hS ≫
            FiberwiseKanMap.fiberIn (CoveringSievePlus.projection J) y_S ≫
            CoveringSievePlus.projection J = SSet.const y_S := by
          dsimp only [CoveringSievePlus.projection]
          exact sieveToFiberId_snd J S hS
        rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, hcomp]
        apply SSet.hom_ext; intro ⟨n⟩; apply ConcreteCategory.hom_ext; intro z
        rfl)
  have hψFib_cat : SSet.categoricalEquivalences ψFib := by
    obtain ⟨ψ₀, hψ₀_iso, hψ₀_fst⟩ := fiber_projectionOpIndexing_iso J y_S
    have hfac : ψFib = opFunctor.map (ULiftU.{u}.map (opFunctor.map (sieveToFiberId J S hS))) ≫ ψ₀ := by
      apply pullback.hom_ext
      · change ψFib ≫ FiberwiseKanMap.fiberIn δ b_S = _
        rw [pullback.lift_fst, Category.assoc, hψ₀_fst, ← Functor.map_comp, ← Functor.map_comp,
          ← Functor.map_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hfac]
    exact SSet.categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_op_iff _).2 (categoricalEquivalences_uliftFunctor_map
        ((categoricalEquivalences_op_iff _).2 (categoricalEquivalences_sieveToFiberId J S hS))))
      (SSet.categoricalEquivalences.of_isIso ψ₀)
  have hψFib_in : ψFib ≫ FiberwiseKanMap.fiberIn δ b_S = SSet.ι₁ ≫ Φ' := by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = SSet.ι₁ ≫ Φ'
    rw [pullback.lift_fst]
    have hι1 : SSet.ι₁ ≫ Φ' = (uliftOpOpIso K).hom ≫ ULiftU.{u}.map (SSet.ι₁ ≫ Φ) ≫
        (uliftOpOpIso (plusSite J)).inv := by
      dsimp only [Φ']
      rw [← Category.assoc, ← Category.assoc, uliftOpOpTensorIntervalIso_ι₁, Category.assoc,
        Category.assoc, ← Category.assoc (ULiftU.{u}.map SSet.ι₁), ← Functor.map_comp]
    rw [hι1, sieveConePlusHomotopy_ι₁, ← Category.assoc, ← uliftOpOpIso_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  let ptB : (Δ[0] : SSet.{u + 1}) ⟶ FiberwiseKanMap.Fiber (𝟙 ((ULiftU.{u}.obj (covInfinityCat J).op).op)) b_S :=
    pullback.lift (SSet.const b_S) (𝟙 Δ[0]) (by simp)
  have hptB_iso : IsIso ptB := by
    have hinv : ptB ≫ pullback.snd (𝟙 _) (SSet.const b_S) = 𝟙 Δ[0] := pullback.lift_snd _ _ _
    exact ⟨⟨pullback.snd (𝟙 _) (SSet.const b_S), hinv, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.comp_id (pullback.fst _ _),
          pullback.condition]
      · simp [ptB]⟩⟩
  have hSqFib : ψFib ≫ FiberwiseKanMap.fiberMap (Category.comp_id δ) b_S = tK' ≫ ptB := by
    apply pullback.hom_ext
    · rw [Category.assoc, FiberwiseKanMap.fiberMap_fst]
      dsimp only [FiberwiseKanMap.fiberIn]
      rw [Category.assoc, pullback.condition (f := δ) (g := SSet.const b_S),
        pullback.lift_snd_assoc]
      change tK' ≫ SSet.const b_S = tK' ≫ ptB ≫ pullback.fst _ _
      rw [pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let φCyl : LeftExtensionCylinder tK' ⟶
      LeftExtensionCylinder (FiberwiseKanMap.fiberMap (Category.comp_id δ) b_S) :=
    LeftExtensionCylinder.map hSqFib
  have hφCyl_cat : SSet.categoricalEquivalences φCyl := by
    have : Mono (SSet.ι₁ (X := K')) :=
      (SplitMono.mk (fst K' Δ[1]) (lift_fst _ _)).mono
    have : Mono (SSet.ι₁ (X := FiberwiseKanMap.Fiber δ b_S)) :=
      (SplitMono.mk (fst _ Δ[1]) (lift_fst _ _)).mono
    exact SSet.categoricalEquivalences_pushout_map_of_mono_left SSet.ι₁ tK' SSet.ι₁
      (FiberwiseKanMap.fiberMap (Category.comp_id δ) b_S) ψFib (ψFib ▷ Δ[1]) ptB
      (SSet.ι₁_comp ψFib) hSqFib.symm hψFib_cat
      (hψFib_cat.whiskerRight Δ[1]) (SSet.categoricalEquivalences.of_isIso ptB)
  let C₁ : LeftExtensionCylinder tK' ⟶ spaces.{u}.op :=
    φCyl ≫ FiberwiseKanMap.cylinderIn (Category.comp_id δ) b_S ≫ H
  have hC₁_prism : LeftExtensionCylinder.prismIn tK' ≫ C₁ = (SSet.ι₁ ▷ Δ[1]) ≫ Ψ := by
    dsimp only [C₁, φCyl, Ψ]
    rw [LeftExtensionCylinder.prismIn_map_assoc, FiberwiseKanMap.cylinderIn_prism_assoc,
      ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, hψFib_in, comp_whiskerRight,
      Category.assoc, Category.assoc]
  have hC₁_tgt : LeftExtensionCylinder.targetIn tK' ≫ C₁ = SSet.const a := by
    dsimp only [C₁, φCyl, a]
    rw [LeftExtensionCylinder.targetIn_map_assoc, FiberwiseKanMap.cylinderIn_target_assoc,
      ← Category.assoc, pullback.lift_fst, hHtgt, SSet.const_comp]
  have hKan₁ : IsLeftKanExtensionAlong C₁ := by
    have hFibKan : IsLeftKanExtensionAlong
        (FiberwiseKanMap.cylinderIn (Category.comp_id δ) b_S ≫ H) := by
      have h := hFibAll b_S
      change IsLeftKanExtensionAlong _ at h
      rwa [FiberwiseKanMap.restrictExtension_toCylinder, hαcyl] at h
    exact hFibKan.precomp φCyl hφCyl_cat (LeftExtensionCylinder.map_projection hSqFib)
  -- Side `t = 1`: `C₂ = c ≫ oppositeLimitConeDiagram (overSieveValueCone c S F₀)`!
  let cMap : LeftExtensionCylinder tK' ⟶ simplicialRightCone K' :=
    (uliftOpOpCylIso K).hom ≫ ULiftU.{u}.map (cylToCone K) ≫
      (uliftOpOpIso (simplicialRightCone K)).inv ≫ (opOpConeIso K).inv
  have hcMap_cat : SSet.categoricalEquivalences cMap :=
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map (categoricalEquivalences_cylToCone K))
        (SSet.categoricalEquivalences.comp_mem _ _
          (SSet.categoricalEquivalences.of_isIso _)
          (SSet.categoricalEquivalences.of_isIso _)))
  have hcMap_color : cMap ≫ simplicialJoinColor K' Δ[0] = LeftExtensionCylinder.projection tK' := by
    dsimp only [cMap]
    rw [Category.assoc, Category.assoc, Category.assoc,
      ← opOpConeIso_hom_comp_uliftOpOp_color K, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc (ULiftU.{u}.map (cylToCone K)), ← Functor.map_comp, cylToCone_color K]
    apply (LeftExtensionCylinder.isPushout tK').hom_ext
    · rw [← Category.assoc, uliftOpOpCylIso_prism, Category.assoc, ← Category.assoc (ULiftU.{u}.map _),
        ← Functor.map_comp, LeftExtensionCylinder.prismIn_projection,
        LeftExtensionCylinder.prismIn_projection, uliftOpOpTensorIntervalIso_snd]
    · rw [← Category.assoc, uliftOpOpCylIso_target, Category.assoc, ← Category.assoc (ULiftU.{u}.map _),
        ← Functor.map_comp, LeftExtensionCylinder.targetIn_projection,
        LeftExtensionCylinder.targetIn_projection]
      apply SSet.hom_ext; intro ⟨n⟩; apply ConcreteCategory.hom_ext; intro z; rfl
  let q₂ : simplicialRightCone K' ⟶ spaces.{u}.op :=
    oppositeLimitConeDiagram (overSieveValueCone c S (sieveLimitPresheaf J S hS F))
  let C₂ : LeftExtensionCylinder tK' ⟶ spaces.{u}.op := cMap ≫ q₂
  have hq₂_eq : (opOpConeIso K).inv ≫ q₂ =
      opFunctor.map (ULiftU.{u}.map (opFunctor.map (sieveConeToOver c S ≫
        sievePullbackSection J S hS))) ≫
      opFunctor.map (presheaves.vertexEquiv _ ((projectionRightExtension J).app (op ⦋0⦌) G)) := by
    dsimp only [q₂, oppositeLimitConeDiagram, overSieveValueCone, opOpConeIso, K]
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
      opFunctor.map_comp, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (opFunctor.map (printedYonedaLiftedConeIso _).hom),
      ← opFunctor.map_comp, Iso.hom_inv_id, opFunctor.map_id, Category.id_comp,
      ← opFunctor.map_comp, ← opFunctor.map_comp, ← opFunctor.map_comp]
    congr 1
    have hF0 : sieveLimitPresheaf J S hS F =
        (restrict (sievePullbackSection J S hS)).app (op ⦋0⦌)
          ((projectionRightExtension J).app (op ⦋0⦌) G) := rfl
    rw [hF0, restrict_vertex]
    change ULiftU.{u}.map (oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫
        ULiftU.{u}.map ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫
          opFunctor.map (sieveConeToOver c S)) ≫
        ULiftU.{u}.map (opFunctor.map (sievePullbackSection J S hS)) ≫ _ = _
    rw [← Category.assoc (ULiftU.{u}.map _), ← Functor.map_comp, Iso.hom_inv_id_assoc,
      ← Category.assoc (ULiftU.{u}.map _), ← Functor.map_comp, ← opFunctor.map_comp]
  have hUcomp : ∀ {X Y Z : SSet.{u}} (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) {W : SSet.{u + 1}}
      (f₃ : ULiftU.{u}.obj Z ⟶ W),
      ULiftU.{u}.map f₁ ≫ ULiftU.{u}.map f₂ ≫ f₃ = ULiftU.{u}.map (f₁ ≫ f₂) ≫ f₃ := by
    intro X Y Z f₁ f₂ W f₃
    rw [← Category.assoc, ← Functor.map_comp]
  have hC₂_prism : LeftExtensionCylinder.prismIn tK' ≫ C₂ = SSet.ι₁ ≫ Ψ := by
    dsimp only [C₂, cMap, Ψ]
    rw [Category.assoc, Category.assoc, Category.assoc, hq₂_eq]
    rw [← Category.assoc (LeftExtensionCylinder.prismIn tK'), uliftOpOpCylIso_prism, Category.assoc]
    rw [SSet.ι₁_comp_assoc, LeftExtensionCylinder.timeOne_prismIn_assoc, hHtgt]
    have hnat : (uliftOpOpIso (simplicialRightCone K)).inv ≫
        opFunctor.map (ULiftU.{u}.map (opFunctor.map (sieveConeToOver c S ≫
          sievePullbackSection J S hS))) =
        ULiftU.{u}.map (sieveConeToOver c S ≫ sievePullbackSection J S hS) ≫
          (uliftOpOpIso (covInfinityCat J)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← uliftOpOpIso_naturality, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc (uliftOpOpIso _).inv, hnat, Category.assoc, Category.assoc,
      hUcomp, hUcomp, Category.assoc (LeftExtensionCylinder.prismIn _),
      ← sieveConePlusHomotopy_projection J S hS]
    dsimp only [Φ', δ]
    have hnat2 : (uliftOpOpIso (plusSite J)).inv ≫ projectionOpIndexing J =
        ULiftU.{u}.map (CoveringSievePlus.projection J) ≫ (uliftOpOpIso (covInfinityCat J)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← uliftOpOpIso_naturality, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc (ULiftU.{u}.map Φ),
      ← Category.assoc (uliftOpOpIso (plusSite J)).inv, hnat2, Category.assoc, hUcomp]
  have hC₂_tgt : LeftExtensionCylinder.targetIn tK' ≫ C₂ = SSet.const a := by
    dsimp only [C₂, cMap, a]
    rw [Category.assoc, Category.assoc, Category.assoc, hq₂_eq,
      ← Category.assoc (LeftExtensionCylinder.targetIn tK'), uliftOpOpCylIso_target, Category.assoc]
    have hnat : (uliftOpOpIso (simplicialRightCone K)).inv ≫
        opFunctor.map (ULiftU.{u}.map (opFunctor.map (sieveConeToOver c S ≫
          sievePullbackSection J S hS))) =
        ULiftU.{u}.map (sieveConeToOver c S ≫ sievePullbackSection J S hS) ≫
          (uliftOpOpIso (covInfinityCat J)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← uliftOpOpIso_naturality, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc (uliftOpOpIso _).inv, hnat,
      ← Category.assoc (ULiftU.{u}.map (LeftExtensionCylinder.targetIn _)),
      ← Functor.map_comp, targetIn_cylToCone, Category.assoc, hUcomp,
      ← Category.assoc (simplicialRightConePoint.app K),
      sieveConeToOver_point, SSet.const_comp, ← Category.assoc, uliftStdIso_inv_map_const,
      SSet.const_comp]
    rfl
  -- Apply the cylinder-square lemma and conclude `IsLimitDiagram`!
  have hKan₂ : IsLeftKanExtensionAlong C₂ :=
    isLeftKanExtensionAlong_of_cylinderSquare Ψ f a C₁ C₂ h_t0 h_u0 hC₁_prism hC₁_tgt
      hC₂_prism hC₂_tgt hKan₁
  have hColim₂ : IsColimitDiagram q₂ :=
    isColimitDiagram_of_isLeftKanExtensionAlong_coneComparison cMap hcMap_cat hcMap_color q₂ hKan₂
  exact (isLimitDiagram_iff_isColimitDiagram_opposite _).2 hColim₂

/-- **HTT Remark 6.2.2.15 (middle vertical equivalence).** For a covering sieve `S = C⁽⁰⁾_{/c}`
and every presheaf `F ∈ P(C)`, the middle vertical map `F₀(id_c) ⟶ lim_{D ∈ C⁽⁰⁾_{/c}} F₀(D)` in
the commutative diagram of HTT Remark 6.2.2.15 is an isomorphism in `spaces.HomotopyCategory`. -/
theorem isIso_overSieveLimitComparisonAt_sieveLimitPresheaf (J : InfinityGrothendieckTopology C)
    {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c) (F : (presheaves C) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk
      (overSieveLimitComparisonAt c S (sieveLimitPresheaf J S hS F))) :=
  (isIso_overSieveLimitComparisonAt_iff c S (sieveLimitPresheaf J S hS F)).2
    (isLimitDiagram_overSieveValueCone_sieveLimitPresheaf J S hS F)

/-- **HTT Remark 6.2.2.15 (limit cone for `F₀` of an arbitrary sieve).** Without assuming a
Grothendieck topology, `overSieveValueCone c S (sieveLimitPresheafOfSieve S F)` is a limit
diagram in `spaces`. -/
theorem isLimitDiagram_overSieveValueCone_sieveLimitPresheafOfSieve {c : C _⦋0⦌}
    (S : ObjectSieve c) (F : (presheaves C) _⦋0⦌) :
    IsLimitDiagram (overSieveValueCone c S (sieveLimitPresheafOfSieve S F)) :=
  isLimitDiagram_overSieveValueCone_sieveLimitPresheaf (chaoticInfinityGrothendieckTopology C)
    S trivial F

/-- **HTT Remark 6.2.2.15 (middle vertical equivalence for an arbitrary sieve).** Without assuming
a Grothendieck topology, `F₀(id_c) ⟶ lim_{D ∈ C⁽⁰⁾_{/c}} F₀(D)` is an isomorphism in
`spaces.HomotopyCategory`. -/
theorem isIso_overSieveLimitComparisonAt_sieveLimitPresheafOfSieve {c : C _⦋0⦌}
    (S : ObjectSieve c) (F : (presheaves C) _⦋0⦌) :
    IsIso (HomotopyCategory.homMk
      (overSieveLimitComparisonAt c S (sieveLimitPresheafOfSieve S F))) :=
  (isIso_overSieveLimitComparisonAt_iff c S (sieveLimitPresheafOfSieve S F)).2
    (isLimitDiagram_overSieveValueCone_sieveLimitPresheafOfSieve S F)

end MiddleEquivalence

end

end HigherToposTheory
