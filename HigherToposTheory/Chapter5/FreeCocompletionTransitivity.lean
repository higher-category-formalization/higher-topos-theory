module

public import HigherToposTheory.Chapter5.FiniteCoproductCocompletion
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import HigherToposTheory.Chapter1.ClosedSelfEnrichment
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.RelativeColimitProductCones

/-!
# Transitivity of freely adjoining colimits on finite products

[HTT Proposition 5.3.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=434)
(April 9, 2017, printed pp. 416–417).

Given classes of shapes `𝒦 ≤ 𝒦'`, a finite sequence of quasicategories
`C : Fin n → SSet.{v}`, collections of cones `R i : DiagramCollection (C i)`
whose shapes belong to `𝒦`, and free cocompletion maps `j i : C i ⟶ P i`
satisfying `IsFreeCocompletion 𝒦 (R i) (j i)`, let `R' i` be the collection of
all `𝒦`-indexed colimit cones in `P i`.

Main results:
- `admitsColimitsIndexedBy_functorsCarryingToColimits` and
  `isColimitDiagram_functorsCarryingToColimits_iff`: for a target `D` having
  `𝒦'`-indexed colimits, `functorsCarryingToColimits R D ⊆ Fun(B, D)` is stable
  under `𝒦'`-indexed colimits (by HTT Lemma 5.5.2.3 and Corollary 5.1.2.3),
  so its `𝒦'`-indexed colimits exist and are detected objectwise in `D`.
- `categoricalEquivalences_finProduct_restriction`: for every target `D` having
  `𝒦'`-indexed colimits, precomposition with `Limits.Pi.map j : ∏ᶜ C ⟶ ∏ᶜ P`
  induces a categorical equivalence
  `functorsCarryingToColimits (finProductDiagramCollection P R') D ⟶`
  `functorsCarryingToColimits (finProductDiagramCollection C R) D`.
- `IsFreeCocompletion.finProduct_transitivity`: any `𝒦'`-free cocompletion
  `u : ∏ᶜ P ⟶ W` modulo `R'_1 ⊠ ... ⊠ R'_n` makes `Limits.Pi.map j ≫ u` a
  `𝒦'`-free cocompletion of `∏ᶜ C` modulo `R_1 ⊠ ... ⊠ R_n`.
- `IsFreeCocompletion.exists_finProduct_comparison`,
  `IsFreeCocompletion.categoricalEquivalences_finProduct_comparison`, and
  `IsFreeCocompletion.isCategoricalEquivalence_finProduct_comparison`:
  the canonical comparison between any two realizations of the iterated and
  single-step free cocompletions exists, is unique up to contractible choice,
  and is a categorical equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

universe v

noncomputable section

/-! ### Diagram collections on products -/

/-- The binary box product `R_A ⊠ R_B` on `A ⊗ B`, consisting of cones in `R_A` with constant
second coordinate and cones in `R_B` with constant first coordinate. -/
@[expose] def diagramCollectionProd {A B : SSet.{v}}
    (R_A : DiagramCollection A) (R_B : DiagramCollection B) : DiagramCollection (A ⊗ B) :=
  { d | (∃ (p : simplicialRightCone d.1 ⟶ A) (b : B _⦋0⦌),
          ⟨d.1, p⟩ ∈ R_A ∧ d.2 = lift p (SSet.const b)) ∨
        (∃ (a : A _⦋0⦌) (q : simplicialRightCone d.1 ⟶ B),
          ⟨d.1, q⟩ ∈ R_B ∧ d.2 = lift (SSet.const a) q) }

/-- The `n`-fold box product `R₁ ⊠ ... ⊠ Rₙ` on `∏ᶜ C`, consisting of all cones in `R i`
embedded along a slice with constant vertices in all coordinates `j ≠ i`. -/
@[expose] def finProductDiagramCollection {n : ℕ} (C : Fin n → SSet.{v})
    (R : ∀ i, DiagramCollection (C i)) : DiagramCollection (∏ᶜ C) :=
  { d | ∃ (i : Fin n) (p : simplicialRightCone d.1 ⟶ C i) (x : ∀ j, (C j) _⦋0⦌),
          ⟨d.1, p⟩ ∈ R i ∧
          d.2 = Pi.lift fun j ↦
            if h : j = i then p ≫ eqToHom (congrArg C h.symm) else SSet.const (x j) }

/-! ### Stability of `functorsCarryingToColimits` under colimits -/

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_of_fullSubcategory_trans {K C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v}))
    (hq : IsColimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsColimitDiagram q := by
  let i := (fullSubcategory C P).ι
  let p := simplicialJoinInl K (Δ[0] : SSet.{v}) ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d := (simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialUndercategoryVertexEquiv p c).val = q := by
    rw [Equiv.apply_symm_apply]
  have hd : (simplicialUndercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val, hc]
  rw [← hc]
  apply (isInfinityColimit_iff_isColimitDiagram p c).1
  apply isInfinityColimit_of_fullSubcategory P p c
  change IsInfinityColimit (p ≫ i) d
  rw [isInfinityColimit_iff_isColimitDiagram (p ≫ i) d, hd]
  exact hq

set_option backward.isDefEq.respectTransparency false in
private theorem factor_cone_into_fullSubcategory_trans {K C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory)
    (p : K ⟶ (fullSubcategory C P : SSet.{v}))
    (c : simplicialRightCone K ⟶ C)
    (hp : simplicialRightConeDiagram.app K ≫ c = p ≫ (fullSubcategory C P).ι)
    (hapex : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) ∈
      (fullSubcategory C P).obj (op ⦋0⦌)) :
    ∃ c' : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v}),
      simplicialRightConeDiagram.app K ≫ c' = p ∧ c' ≫ (fullSubcategory C P).ι = c := by
  have hrange : SSet.Subcomplex.range c ≤ fullSubcategory C P := by
    apply simplicialJoin_range_le_fullSubcategory P (c : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ C)
    · change SSet.Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ fullSubcategory C P
      rw [hp]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    · intro d x hx
      obtain ⟨z, rfl⟩ := hx
      change (simplicialRightConePoint.app K ≫ c).app d z ∈ (fullSubcategory C P).obj d
      have hconst : simplicialRightConePoint.app K ≫ c =
          SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      rw [hconst]
      exact (mem_fullSubcategory_obj P _).2 fun a ↦ by
        have hmap : C.map a.op ((SSet.const (SSet.yonedaEquiv
            (simplicialRightConePoint.app K ≫ c))).app d z) =
            SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) := by
          have h1 : (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))).app d z =
              C.map (SimplexCategory.const d.unop ⦋0⦌ 0).op
                (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := rfl
          rw [h1, ← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp]
          have h0 : a ≫ SimplexCategory.const d.unop ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
            ext i; fin_cases i; rfl
          rw [h0, op_id, C.map_id, ConcreteCategory.id_apply]
        rw [hmap]
        exact (mem_fullSubcategory_obj_zero P _).1 hapex
  let c' := SSet.Subcomplex.lift c hrange
  have hc' : c' ≫ (fullSubcategory C P).ι = c := SSet.Subcomplex.lift_ι c hrange
  refine ⟨c', (cancel_mono (fullSubcategory C P).ι).1 ?_, hc'⟩
  rw [Category.assoc, hc', hp]

private theorem uncurry_point_right {B D : SSet.{v}} (x : ((ihom B).obj D) _⦋0⦌) :
    lift (𝟙 B) (SSet.const x) ≫ (ihom.ev B).app D =
      (functionSpaceVertexEquiv B D).symm x := by
  let f := (functionSpaceVertexEquiv B D).symm x
  have hx : x = functionSpaceVertexEquiv B D f := (Equiv.apply_symm_apply _ x).symm
  have h1 : SSet.yonedaEquiv.symm x = curry (fst B (Δ[0] : SSet.{v}) ≫ f) := by
    rw [hx]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have h2 : lift (𝟙 B) (SSet.const x) =
      lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ (B ◁ SSet.yonedaEquiv.symm x) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [lift_snd, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      rw [SSet.yonedaEquiv_symm_zero]
      exact (SSet.comp_const _ _).symm
  rw [h2, Category.assoc, ← uncurry_eq, h1, uncurry_curry, ← Category.assoc, lift_fst,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem apex_mem_functorsCarryingToColimits {B D K : SSet.{v}} [D.Quasicategory]
    {R : DiagramCollection B}
    (c : simplicialRightCone K ⟶ (ihom B).obj D)
    (hbase : ∀ y : K _⦋0⦌,
      (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) y ∈
        (functorsCarryingToColimits R D).obj (op ⦋0⦌))
    (heval : ∀ b : B _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex b D)) :
    SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) ∈
      (functorsCarryingToColimits R D).obj (op ⦋0⦌) := by
  rw [functorsCarryingToColimits, mem_fullSubcategory_obj_zero]
  intro L q hq
  let : (⊤_ SSet.{v}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let term : D ⟶ ⊤_ SSet.{v} := terminal.from D
  have hterm : SimplicialMap.IsCategoricalFibration term :=
    SimplicialMap.IsCategoricalFibration.of_categoricalFibrations
      ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance)
  let p : simplicialJoin L (Δ[0] : SSet.{v}) ⊗ simplicialJoin K (Δ[0] : SSet.{v}) ⟶ D :=
    (q ⊗ₘ 𝟙 (simplicialRightCone K)) ≫ uncurry c
  have h1 : ∀ x : (Δ[0] : SSet.{v}) ⟶ simplicialJoin L (Δ[0] : SSet.{v}),
      IsRelativeColimitDiagram term
        (lift (stdSimplex.isTerminalObj₀.from (simplicialJoin K (Δ[0] : SSet.{v})) ≫ x)
          (𝟙 (simplicialJoin K (Δ[0] : SSet.{v}))) ≫ p) := by
    intro x
    rw [isRelativeColimitDiagram_terminal_iff]
    let b : B _⦋0⦌ := SSet.yonedaEquiv (x ≫ q)
    have hslice : lift (stdSimplex.isTerminalObj₀.from (simplicialJoin K (Δ[0] : SSet.{v})) ≫ x)
        (𝟙 (simplicialJoin K (Δ[0] : SSet.{v}))) ≫ p = c ≫ evalAtVertex b D := by
      rw [comp_evalAtVertex]
      dsimp only [p]
      rw [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
        have hx : x ≫ q = SSet.const b := by
          rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        rw [hx]
        exact SSet.comp_const _ _
      · simp
    rw [hslice]
    exact heval b
  have h2 : ∀ y : (Δ[0] : SSet.{v}) ⟶ K,
      IsRelativeColimitDiagram term
        (lift (𝟙 (simplicialJoin L (Δ[0] : SSet.{v})))
          (stdSimplex.isTerminalObj₀.from (simplicialJoin L (Δ[0] : SSet.{v})) ≫ y ≫
            simplicialJoinInl K (Δ[0] : SSet.{v})) ≫ p) := by
    intro y
    rw [isRelativeColimitDiagram_terminal_iff]
    let ky : K _⦋0⦌ := SSet.yonedaEquiv y
    let f : B ⟶ D :=
      (functionSpaceVertexEquiv B D).symm ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) ky)
    have hf : CarriesToColimits R f :=
      (mem_fullSubcategory_obj_zero _ _).1 (hbase ky)
    have hslice : lift (𝟙 (simplicialJoin L (Δ[0] : SSet.{v})))
        (stdSimplex.isTerminalObj₀.from (simplicialJoin L (Δ[0] : SSet.{v})) ≫ y ≫
          simplicialJoinInl K (Δ[0] : SSet.{v})) ≫ p = q ≫ f := by
      dsimp only [p, f]
      rw [← uncurry_point_right, uncurry_eq]
      simp only [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
        have hy : y = SSet.yonedaEquiv.symm ky := (Equiv.symm_apply_apply _ y).symm
        have hcomp : y ≫ simplicialRightConeDiagram.app K ≫ c =
            SSet.const ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) ky) := by
          rw [hy, ← SSet.yonedaEquiv_symm_zero]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl
        change (stdSimplex.isTerminalObj₀.from (simplicialJoin L (Δ[0] : SSet.{v})) ≫
          y ≫ simplicialRightConeDiagram.app K) ≫ c =
          q ≫ SSet.const ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) ky)
        rw [Category.assoc, Category.assoc, hcomp, SSet.comp_const, SSet.comp_const]
    rw [hslice]
    exact hf q hq
  have hapexColim := isRelativeColimitDiagram_productRightCones term hterm p h1 h2
  rw [isRelativeColimitDiagram_terminal_iff] at hapexColim
  have hslice : lift (𝟙 (simplicialJoin L (Δ[0] : SSet.{v})))
      (stdSimplex.isTerminalObj₀.from (simplicialJoin L (Δ[0] : SSet.{v})) ≫
        simplicialJoinInr K (Δ[0] : SSet.{v})) ≫ p =
      q ≫ (functionSpaceVertexEquiv B D).symm
        (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := by
    dsimp only [p]
    rw [← uncurry_point_right, uncurry_eq]
    simp only [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
      have hpt : simplicialRightConePoint.app K ≫ c =
          SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      change (stdSimplex.isTerminalObj₀.from (simplicialJoin L (Δ[0] : SSet.{v})) ≫
        simplicialRightConePoint.app K) ≫ c =
        q ≫ SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c))
      conv_lhs => rw [Category.assoc, hpt]
      rw [SSet.comp_const, SSet.comp_const]
  rwa [hslice] at hapexColim

/-- If `D` has `𝒦`-indexed colimits, then for any `B` and any `R : DiagramCollection B`,
the full subcategory `functorsCarryingToColimits R D ⊆ Fun(B, D)` also has `𝒦`-indexed
colimits, computed objectwise in `D`. -/
theorem admitsColimitsIndexedBy_functorsCarryingToColimits {𝒦 : ObjectProperty SSet.{v}}
    {B D : SSet.{v}} [D.Quasicategory] (R : DiagramCollection B)
    (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    AdmitsColimitsIndexedBy 𝒦 (functorsCarryingToColimits R D : SSet.{v}) := by
  intro K hK d
  let F := functorsCarryingToColimits R D
  have hev : ∀ b : B _⦋0⦌, ∃ c : simplicialRightCone K ⟶ D,
      simplicialRightConeDiagram.app K ≫ c = (d ≫ F.ι) ≫ evalAtVertex b D ∧ IsColimitDiagram c :=
    fun b ↦ hD hK ((d ≫ F.ι) ≫ evalAtVertex b D)
  obtain ⟨c, hc, hcolim⟩ := exists_colimitDiagram_functorSimplicialSet (d ≫ F.ι) hev
  have hevalColim : ∀ b : B _⦋0⦌, IsColimitDiagram (c ≫ evalAtVertex b D) :=
    (isColimitDiagram_functorSimplicialSet_iff c (fun b ↦ hD hK _)).1 hcolim
  have hapex : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) ∈ F.obj (op ⦋0⦌) :=
    apex_mem_functorsCarryingToColimits c (fun y ↦ by
      have h1 : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) y = (d.app (op ⦋0⦌) y).val :=
        congrArg (fun k : K ⟶ (ihom B).obj D ↦ k.app (op ⦋0⦌) y) hc
      exact h1 ▸ (d.app (op ⦋0⦌) y).property) hevalColim
  obtain ⟨c', hc', hc'ι⟩ := factor_cone_into_fullSubcategory_trans _ d c hc hapex
  exact ⟨c', hc', isColimitDiagram_of_fullSubcategory_trans _ c' (hc'ι.symm ▸ hcolim)⟩

set_option backward.isDefEq.respectTransparency false in
/-- When `D` has `𝒦`-indexed colimits, a `𝒦`-indexed cone in `functorsCarryingToColimits R D`
is a colimit diagram iff its image in `Fun(B, D)` is a colimit diagram. -/
theorem isColimitDiagram_functorsCarryingToColimits_iff {𝒦 : ObjectProperty SSet.{v}}
    {B D K : SSet.{v}} [D.Quasicategory] (R : DiagramCollection B)
    (hD : AdmitsColimitsIndexedBy 𝒦 D) (hK : 𝒦 K)
    (c : simplicialRightCone K ⟶ (functorsCarryingToColimits R D : SSet.{v})) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ (functorsCarryingToColimits R D).ι) := by
  let F := functorsCarryingToColimits R D
  let : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory B D
  let : (F : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  constructor
  · intro hc
    let d := simplicialRightConeDiagram.app K ≫ c
    have hev : ∀ b : B _⦋0⦌, ∃ q : simplicialRightCone K ⟶ D,
        simplicialRightConeDiagram.app K ≫ q = (d ≫ F.ι) ≫ evalAtVertex b D ∧ IsColimitDiagram q :=
      fun b ↦ hD hK _
    obtain ⟨q, hq, hqcolim⟩ := exists_colimitDiagram_functorSimplicialSet (d ≫ F.ι) hev
    have hevalColim : ∀ b : B _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex b D) :=
      (isColimitDiagram_functorSimplicialSet_iff q (fun b ↦ hD hK _)).1 hqcolim
    have hapex : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q) ∈ F.obj (op ⦋0⦌) :=
      apex_mem_functorsCarryingToColimits q (fun y ↦ by
        have h1 : (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) y = (d.app (op ⦋0⦌) y).val :=
          congrArg (fun k : K ⟶ (ihom B).obj D ↦ k.app (op ⦋0⦌) y) hq
        exact h1 ▸ (d.app (op ⦋0⦌) y).property) hevalColim
    obtain ⟨q', hq', hq'ι⟩ := factor_cone_into_fullSubcategory_trans _ d q hq hapex
    have hq'colim : IsColimitDiagram q' :=
      isColimitDiagram_of_fullSubcategory_trans _ q' (hq'ι.symm ▸ hqcolim)
    let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨c, rfl⟩
    let q₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨q', hq'⟩
    have hc₀_val : (simplicialUndercategoryVertexEquiv d c₀).val = c := by
      rw [Equiv.apply_symm_apply]
    have hq₀_val : (simplicialUndercategoryVertexEquiv d q₀).val = q' := by
      rw [Equiv.apply_symm_apply]
    have hc₀ : IsInfinityColimit d c₀ :=
      (isInfinityColimit_iff_isColimitDiagram d c₀).2 (hc₀_val.symm ▸ hc)
    have hq₀ : IsInfinityColimit d q₀ :=
      (isInfinityColimit_iff_isColimitDiagram d q₀).2 (hq₀_val.symm ▸ hq'colim)
    let : (simplicialUndercategory d).Quasicategory := quasicategory_simplicialUndercategory d
    let : (simplicialUndercategory (d ≫ F.ι)).Quasicategory :=
      quasicategory_simplicialUndercategory (d ≫ F.ι)
    obtain ⟨hcInit⟩ := ((isInfinityColimit_iff_isHInitial d c₀).1 hc₀).isInitial_homotopyCategory
    obtain ⟨hqInit⟩ := ((isInfinityColimit_iff_isHInitial d q₀).1 hq₀).isInitial_homotopyCategory
    let e : HomotopyCategory.mk c₀ ≅ HomotopyCategory.mk q₀ :=
      hcInit.uniqueUpToIso hqInit
    let e' : HomotopyCategory.mk ((simplicialUndercategoryPostcomp d F.ι).app (op ⦋0⦌) c₀) ≅
        HomotopyCategory.mk ((simplicialUndercategoryPostcomp d F.ι).app (op ⦋0⦌) q₀) :=
      (SSet.mapHomotopyCategory (simplicialUndercategoryPostcomp d F.ι)).mapIso e
    have hpost_val (u : (simplicialUndercategory d) _⦋0⦌) :
        (simplicialUndercategoryVertexEquiv (d ≫ F.ι)
          ((simplicialUndercategoryPostcomp d F.ι).app (op ⦋0⦌) u)).val =
          (simplicialUndercategoryVertexEquiv d u).val ≫ F.ι := by
      have hy : SSet.yonedaEquiv.symm ((simplicialUndercategoryPostcomp d F.ι).app (op ⦋0⦌) u) =
          SSet.yonedaEquiv.symm u ≫ simplicialUndercategoryPostcomp d F.ι := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
        ← simplicialUndercategoryVertexEquiv_apply_val]
    have hq₀' : SimplicialMap.IsHInitial
        ((simplicialUndercategoryPostcomp d F.ι).app (op ⦋0⦌) q₀) := by
      apply (isInfinityColimit_iff_isHInitial (d ≫ F.ι) _).1
      rw [isInfinityColimit_iff_isColimitDiagram, hpost_val, hq₀_val]
      dsimp only [F, functorsCarryingToColimits]
      rw [hq'ι]
      exact hqcolim
    have hc₀' : SimplicialMap.IsHInitial
        ((simplicialUndercategoryPostcomp d F.ι).app (op ⦋0⦌) c₀) :=
      (SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e').2 hq₀'
    have hfin := (isInfinityColimit_iff_isColimitDiagram (d ≫ F.ι) _).1
      ((isInfinityColimit_iff_isHInitial (d ≫ F.ι) _).2 hc₀')
    rwa [hpost_val, hc₀_val] at hfin
  · exact isColimitDiagram_of_fullSubcategory_trans _ c

/-- The full inclusion `functorsCarryingToColimits R D ↪ Fun(B, D)` preserves `𝒦`-indexed
colimits whenever `D` has `𝒦`-indexed colimits. -/
theorem preservesColimitsIndexedBy_functorsCarryingToColimits_ι {𝒦 : ObjectProperty SSet.{v}}
    {B D : SSet.{v}} [D.Quasicategory] (R : DiagramCollection B)
    (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    PreservesColimitsIndexedBy 𝒦 (functorsCarryingToColimits R D).ι :=
  fun _ hK c hc ↦ (isColimitDiagram_functorsCarryingToColimits_iff R hD hK c).1 hc

/-! ### Currying isomorphism for `diagramCollectionProd` -/

/-- The canonical currying isomorphism `(ihom (A ⊗ B)).obj D ≅ (ihom A).obj ((ihom B).obj D)`
carrying `F : A ⊗ B ⟶ D` to `curry ((β_ B A).hom ≫ F) : A ⟶ (ihom B).obj D`. -/
private def ihomProdCurryIso (A B D : SSet.{v}) :
    (ihom (A ⊗ B)).obj D ≅ (ihom A).obj ((ihom B).obj D) :=
  ({ hom := (pre (β_ B A).hom).app D
     inv := (pre (β_ B A).inv).app D
     hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
     inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl } :
      (ihom (A ⊗ B)).obj D ≅ (ihom (B ⊗ A)).obj D) ≪≫
    (selfEnrichmentTensorIso B A).app D

private theorem ihomProdCurryIso_vertex (A B D : SSet.{v}) (F : A ⊗ B ⟶ D) :
    (ihomProdCurryIso A B D).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv (A ⊗ B) D F) =
      functionSpaceVertexEquiv A ((ihom B).obj D) (curry ((β_ B A).hom ≫ F)) := by
  apply SSet.yonedaEquiv.symm.injective
  have hcomp : SSet.yonedaEquiv.symm
        ((ihomProdCurryIso A B D).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv (A ⊗ B) D F)) =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (A ⊗ B) D F) ≫
        (ihomProdCurryIso A B D).hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hL : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (A ⊗ B) D F) =
      curry (fst (A ⊗ B) (Δ[0] : SSet.{v}) ≫ F) := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
  have hR : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A ((ihom B).obj D)
        (curry ((β_ B A).hom ≫ F))) =
      curry (fst A (Δ[0] : SSet.{v}) ≫ curry ((β_ B A).hom ≫ F)) := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
  rw [hcomp, hL, hR]
  apply uncurry_injective
  apply uncurry_injective
  have huncurry_pre {X Y Z W : SSet.{v}} (h : X ⟶ Y) (k : Z ⟶ (ihom Y).obj W) :
      uncurry (k ≫ (pre h).app W) = (h ▷ Z) ≫ uncurry k := by
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
      ← uncurry_eq]
  change uncurry (uncurry
      ((curry (fst (A ⊗ B) (Δ[0] : SSet.{v}) ≫ F) ≫ (pre (β_ B A).hom).app D) ≫
        (selfEnrichmentTensorIso B A).hom.app D)) =
    uncurry (uncurry (curry (fst A (Δ[0] : SSet.{v}) ≫ curry ((β_ B A).hom ≫ F))))
  rw [selfEnrichmentTensorIso_uncurry, huncurry_pre, uncurry_curry, uncurry_curry,
    uncurry_natural_left, uncurry_curry]
  simp only [← Category.assoc]
  congr 1

private theorem ihomProdCurryIso_naturality {A₁ A₂ B₁ B₂ D : SSet.{v}}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    (pre (f ⊗ₘ g)).app D ≫ (ihomProdCurryIso A₁ B₁ D).hom =
      (ihomProdCurryIso A₂ B₂ D).hom ≫ (pre f).app ((ihom B₂).obj D) ≫
        (ihom A₁).map ((pre g).app D) := by
  have huncurry_pre {X Y Z W : SSet.{v}} (h : X ⟶ Y) (k : Z ⟶ (ihom Y).obj W) :
      uncurry (k ≫ (pre h).app W) = (h ▷ Z) ≫ uncurry k := by
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange, Category.assoc,
      ← uncurry_eq]
  apply NatTrans.ext
  funext ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.yonedaEquiv.symm.injective
  have hx : ∀ {X Y : SSet.{v}} (m : X ⟶ Y) (z : X.obj (op d)),
      SSet.yonedaEquiv.symm (m.app (op d) z) = SSet.yonedaEquiv.symm z ≫ m :=
    fun m z ↦ by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hx, hx]
  let u := SSet.yonedaEquiv.symm x
  apply uncurry_injective
  apply uncurry_injective
  change uncurry (uncurry (((u ≫ (pre (f ⊗ₘ g)).app D) ≫ (pre (β_ B₁ A₁).hom).app D) ≫
      (selfEnrichmentTensorIso B₁ A₁).hom.app D)) =
    uncurry (uncurry ((((u ≫ (pre (β_ B₂ A₂).hom).app D) ≫ (selfEnrichmentTensorIso B₂ A₂).hom.app D) ≫
      (pre f).app ((ihom B₂).obj D)) ≫ (ihom A₁).map ((pre g).app D)))
  rw [selfEnrichmentTensorIso_uncurry, huncurry_pre, huncurry_pre]
  rw [uncurry_natural_right, huncurry_pre, huncurry_pre,
    uncurry_natural_left, selfEnrichmentTensorIso_uncurry, huncurry_pre]
  simp only [← Category.assoc]
  congr 1

private theorem curry_slice_a {A B D : SSet.{v}} (F : A ⊗ B ⟶ D) (a : A _⦋0⦌) :
    (functionSpaceVertexEquiv B D).symm ((curry ((β_ B A).hom ≫ F)).app (op ⦋0⦌) a) =
      lift (SSet.const a) (𝟙 B) ≫ F := by
  apply (functionSpaceVertexEquiv B D).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  have hL : SSet.yonedaEquiv.symm ((curry ((β_ B A).hom ≫ F)).app (op ⦋0⦌) a) =
      SSet.yonedaEquiv.symm a ≫ curry ((β_ B A).hom ≫ F) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hR : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv B D (lift (SSet.const a) (𝟙 B) ≫ F)) =
      curry (fst B (Δ[0] : SSet.{v}) ≫ lift (SSet.const a) (𝟙 B) ≫ F) := by
    apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
  rw [hL, hR]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, braiding_hom_fst, whiskerLeft_snd, lift_fst]
    rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.comp_const]
  · simp

private theorem curry_evalAtVertex_b {A B D : SSet.{v}} (F : A ⊗ B ⟶ D) (b : B _⦋0⦌) :
    curry ((β_ B A).hom ≫ F) ≫ evalAtVertex b D = lift (𝟙 A) (SSet.const b) ≫ F := by
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem carriesToColimits_prod_iff {𝒦 : ObjectProperty SSet.{v}}
    {A B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    (R_B : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) (F : A ⊗ B ⟶ D) :
    CarriesToColimits (diagramCollectionProd R_A R_B) F ↔
      (Subcomplex.range (curry ((β_ B A).hom ≫ F)) ≤ functorsCarryingToColimits R_B D) ∧
        ∀ (K : SSet.{v}) (p : simplicialRightCone K ⟶ A), ⟨K, p⟩ ∈ R_A →
          IsColimitDiagram (p ≫ curry ((β_ B A).hom ≫ F)) := by
  let D' := functorsCarryingToColimits R_B D
  constructor
  · intro hF
    have hrange : Subcomplex.range (curry ((β_ B A).hom ≫ F)) ≤ D' := by
      apply range_le_fullSubcategory_of_vertices
      intro a
      change CarriesToColimits R_B
        ((functionSpaceVertexEquiv B D).symm ((curry ((β_ B A).hom ≫ F)).app (op ⦋0⦌) a))
      rw [curry_slice_a]
      intro K q hq
      exact hF (lift (SSet.const a) q) (Or.inr ⟨a, q, hq, rfl⟩)
    refine ⟨hrange, fun K p hp ↦ ?_⟩
    apply (isColimitDiagram_functorSimplicialSet_iff (p ≫ curry ((β_ B A).hom ≫ F))
      (fun b ↦ hD (hRA _ hp) _)).2
    intro b
    rw [Category.assoc, curry_evalAtVertex_b, ← Category.assoc]
    have hl : p ≫ lift (𝟙 A) (SSet.const b) = lift p (SSet.const b) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.comp_const]
    rw [hl]
    exact hF (lift p (SSet.const b)) (Or.inl ⟨p, b, hp, rfl⟩)
  · rintro ⟨hrange, hcol⟩ K d hd
    rcases hd with ⟨p, b, hp, hd⟩ | ⟨a, q, hq, hd⟩
    · dsimp only at hd
      rw [hd]
      have hc := (isColimitDiagram_functorSimplicialSet_iff (p ≫ curry ((β_ B A).hom ≫ F))
        (fun b' ↦ hD (hRA _ hp) _)).1 (hcol K p hp) b
      rw [Category.assoc, curry_evalAtVertex_b, ← Category.assoc] at hc
      have hl : p ≫ lift (𝟙 A) (SSet.const b) = lift p (SSet.const b) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.comp_const]
      rwa [hl] at hc
    · dsimp only at hd
      rw [hd]
      have ha : (curry ((β_ B A).hom ≫ F)).app (op ⦋0⦌) a ∈ D'.obj (op ⦋0⦌) :=
        hrange (op ⦋0⦌) ⟨a, rfl⟩
      have hcar : CarriesToColimits R_B (lift (SSet.const a) (𝟙 B) ≫ F) := by
        rw [← curry_slice_a]
        exact (mem_fullSubcategory_obj_zero _ _).1 ha
      have hl : q ≫ lift (SSet.const a) (𝟙 B) = lift (SSet.const a) q := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.comp_const]
        · simp
      rw [← hl, Category.assoc]
      exact hcar q hq

set_option backward.isDefEq.respectTransparency false in
private def functorsCarryingToColimitsProdInv {𝒦 : ObjectProperty SSet.{v}}
    {A B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    (R_B : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    (functorsCarryingToColimits R_A (functorsCarryingToColimits R_B D : SSet.{v}) : SSet.{v}) ⟶
      functorsCarryingToColimits (diagramCollectionProd R_A R_B) D := by
  let D' := functorsCarryingToColimits R_B D
  let L := functorsCarryingToColimits (diagramCollectionProd R_A R_B) D
  let R := functorsCarryingToColimits R_A (D' : SSet.{v})
  let e := ihomProdCurryIso A B D
  let j : (ihom A).obj (D' : SSet.{v}) ⟶ (ihom A).obj ((ihom B).obj D) := (ihom A).map D'.ι
  refine Subcomplex.lift (R.ι ≫ j ≫ e.inv) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_)
  obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv A (D' : SSet.{v})).surjective x.val
  have hgx : CarriesToColimits R_A g := by
    have hx := x.property
    rw [← hg, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at hx
    exact hx
  let F : A ⊗ B ⟶ D := (β_ A B).hom ≫ uncurry (g ≫ D'.ι)
  have hcur : curry ((β_ B A).hom ≫ F) = g ≫ D'.ι := by
    dsimp only [F]
    rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]
  have hpt : (R.ι ≫ j ≫ e.inv).app (op ⦋0⦌) x = functionSpaceVertexEquiv (A ⊗ B) D F := by
    apply ((isIso_iff_bijective (e.hom.app (op ⦋0⦌))).1 inferInstance).1
    have heq : (R.ι ≫ j ≫ e.inv) ≫ e.hom = R.ι ≫ j := by
      rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
    have h1 : e.hom.app (op ⦋0⦌) ((R.ι ≫ j ≫ e.inv).app (op ⦋0⦌) x) =
        (R.ι ≫ j).app (op ⦋0⦌) x :=
      congrArg (fun k : (R : SSet.{v}) ⟶ (ihom A).obj ((ihom B).obj D) ↦ k.app (op ⦋0⦌) x) heq
    rw [h1, ihomProdCurryIso_vertex, hcur]
    change j.app (op ⦋0⦌) x.val = _
    rw [← hg]
    exact (functionSpaceVertexEquiv_post g D'.ι).symm
  change CarriesToColimits (diagramCollectionProd R_A R_B)
    ((functionSpaceVertexEquiv (A ⊗ B) D).symm ((R.ι ≫ j ≫ e.inv).app (op ⦋0⦌) x))
  rw [hpt, Equiv.symm_apply_apply]
  refine (carriesToColimits_prod_iff hRA R_B hD F).2 ⟨?_, fun K p hp ↦ ?_⟩
  · rw [hcur]
    exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
  · rw [hcur, ← Category.assoc]
    exact (isColimitDiagram_functorsCarryingToColimits_iff R_B hD (hRA _ hp) (p ≫ g)).1 (hgx p hp)

private theorem functorsCarryingToColimitsProdInv_ι {𝒦 : ObjectProperty SSet.{v}}
    {A B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    (R_B : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    functorsCarryingToColimitsProdInv hRA R_B hD ≫
        (functorsCarryingToColimits (diagramCollectionProd R_A R_B) D).ι =
      (functorsCarryingToColimits R_A (functorsCarryingToColimits R_B D : SSet.{v})).ι ≫
        (ihom A).map (functorsCarryingToColimits R_B D).ι ≫ (ihomProdCurryIso A B D).inv :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
private theorem functorsCarryingToColimitsProd_lift_exists {𝒦 : ObjectProperty SSet.{v}}
    {A B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    (R_B : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D)
    (d : SimplexCategory)
    (x : (functorsCarryingToColimits (diagramCollectionProd R_A R_B) D : SSet.{v}).obj (op d)) :
    ∃ y : ((ihom A).obj (functorsCarryingToColimits R_B D : SSet.{v})).obj (op d),
      ((ihom A).map (functorsCarryingToColimits R_B D).ι).app (op d) y =
        ((functorsCarryingToColimits (diagramCollectionProd R_A R_B) D).ι ≫
          (ihomProdCurryIso A B D).hom).app (op d) x := by
  let D' := functorsCarryingToColimits R_B D
  let L := functorsCarryingToColimits (diagramCollectionProd R_A R_B) D
  let e := ihomProdCurryIso A B D
  let j : (ihom A).obj (D' : SSet.{v}) ⟶ (ihom A).obj ((ihom B).obj D) := (ihom A).map D'.ι
  let g : A ⊗ stdSimplex.obj d ⟶ (ihom B).obj D :=
    uncurry (SSet.yonedaEquiv.symm ((L.ι ≫ e.hom).app (op d) x))
  have hrange : Subcomplex.range g ≤ D' := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨a, t⟩
    let α : ⦋0⦌ ⟶ d := stdSimplex.objEquiv t
    have hα : SSet.yonedaEquiv.symm t = stdSimplex.map α := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply stdSimplex.objEquiv.injective
      exact (Category.id_comp α).symm
    let x₀ : (L : SSet.{v}) _⦋0⦌ := (L : SSet.{v}).map α.op x
    obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv (A ⊗ B) D).surjective x₀.val
    have hFcar : CarriesToColimits (diagramCollectionProd R_A R_B) F := by
      have hx₀ := x₀.property
      rw [← hF, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at hx₀
      exact hx₀
    have hval : g.app (op ⦋0⦌) (a, t) =
        (curry ((β_ B A).hom ≫ F)).app (op ⦋0⦌) a := by
      have hcomp : lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm t) ≫ g =
          SSet.yonedaEquiv.symm a ≫ curry ((β_ B A).hom ≫ F) := by
        dsimp only [g]
        have hlift : lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm t) =
            lift (SSet.yonedaEquiv.symm a) (𝟙 (Δ[0] : SSet.{v})) ≫ (A ◁ stdSimplex.map α) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [hα]
        rw [hlift, Category.assoc, ← uncurry_natural_left]
        have hnat : stdSimplex.map α ≫ SSet.yonedaEquiv.symm ((L.ι ≫ e.hom).app (op d) x) =
            SSet.yonedaEquiv.symm ((L.ι ≫ e.hom).app (op ⦋0⦌) x₀) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, ← hα, Equiv.apply_symm_apply]
          have h1 := ConcreteCategory.congr_hom ((L.ι ≫ e.hom).naturality α.op) x
          change ((L.ι ≫ e.hom).app (op ⦋0⦌)) x₀ =
            ((ihom A).obj ((ihom B).obj D)).map α.op ((L.ι ≫ e.hom).app (op d) x) at h1
          rw [h1]
          rfl
        rw [hnat]
        change lift (SSet.yonedaEquiv.symm a) (𝟙 _) ≫
          uncurry (SSet.yonedaEquiv.symm (e.hom.app (op ⦋0⦌) x₀.val)) = _
        rw [← hF, ihomProdCurryIso_vertex]
        have hpt : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A ((ihom B).obj D)
              (curry ((β_ B A).hom ≫ F))) =
            curry (fst A (Δ[0] : SSet.{v}) ≫ curry ((β_ B A).hom ≫ F)) := by
          apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
        rw [hpt, uncurry_curry, ← Category.assoc, lift_fst]
      have := congrArg SSet.yonedaEquiv hcomp
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
      have hpair : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm t)) =
          (a, t) := by
        apply Prod.ext
        · have hfst := SSet.yonedaEquiv_comp
            (lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm t))
            (fst A (stdSimplex.obj d))
          rw [lift_fst, Equiv.apply_symm_apply] at hfst
          exact hfst.symm
        · have hsnd := SSet.yonedaEquiv_comp
            (lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm t))
            (snd A (stdSimplex.obj d))
          rw [lift_snd, Equiv.apply_symm_apply] at hsnd
          exact hsnd.symm
      rwa [hpair] at this
    rw [hval]
    exact (mem_fullSubcategory_obj_zero _ _).1
      (((carriesToColimits_prod_iff hRA R_B hD F).1 hFcar).1 (op ⦋0⦌) ⟨a, rfl⟩)
  let g' : A ⊗ stdSimplex.obj d ⟶ (D' : SSet.{v}) := Subcomplex.lift g hrange
  refine ⟨SSet.yonedaEquiv (curry g'), ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  have hy : SSet.yonedaEquiv.symm (j.app (op d) (SSet.yonedaEquiv (curry g'))) =
      curry g' ≫ j := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rw [hy]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry]
  exact Subcomplex.lift_ι g hrange

private theorem functorsCarryingToColimitsProdInv_bijective {𝒦 : ObjectProperty SSet.{v}}
    {A B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    (R_B : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D)
    (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((functorsCarryingToColimitsProdInv hRA R_B hD).app d) := by
  rcases d with ⟨d⟩
  let D' := functorsCarryingToColimits R_B D
  let L := functorsCarryingToColimits (diagramCollectionProd R_A R_B) D
  let R := functorsCarryingToColimits R_A (D' : SSet.{v})
  let e := ihomProdCurryIso A B D
  let j : (ihom A).obj (D' : SSet.{v}) ⟶ (ihom A).obj ((ihom B).obj D) := (ihom A).map D'.ι
  have : Mono j := Functor.map_mono (ihom A) D'.ι
  have hinvMap : functorsCarryingToColimitsProdInv hRA R_B hD ≫ L.ι = R.ι ≫ j ≫ e.inv :=
    functorsCarryingToColimitsProdInv_ι hRA R_B hD
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · have h1 : (R.ι ≫ j ≫ e.inv).app (op d) a = (R.ι ≫ j ≫ e.inv).app (op d) b := by
      have ha := congrArg (fun k : (R : SSet.{v}) ⟶ (ihom (A ⊗ B)).obj D ↦ k.app (op d) a) hinvMap
      have hb := congrArg (fun k : (R : SSet.{v}) ⟶ (ihom (A ⊗ B)).obj D ↦ k.app (op d) b) hinvMap
      exact ha.symm.trans ((congrArg (L.ι.app (op d)) hab).trans hb)
    have hmono_je : Mono (j ≫ e.inv) := mono_comp j e.inv
    have hmono_all : Mono (R.ι ≫ j ≫ e.inv) := mono_comp R.ι (j ≫ e.inv)
    exact (mono_iff_injective ((R.ι ≫ j ≫ e.inv).app (op d))).1 inferInstance h1
  · obtain ⟨y, hy⟩ := functorsCarryingToColimitsProd_lift_exists hRA R_B hD d x
    have hyR : y ∈ R.obj (op d) := by
      refine (mem_fullSubcategory_obj _ (y : ((ihom A).obj (D' : SSet.{v})).obj (op d))).2 ?_
      intro a
      let x₀ : (L : SSet.{v}) _⦋0⦌ := (L : SSet.{v}).map a.op x
      obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv (A ⊗ B) D).surjective x₀.val
      have hFcar : CarriesToColimits (diagramCollectionProd R_A R_B) F := by
        have hx₀ := x₀.property
        rw [← hF, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at hx₀
        exact hx₀
      let y₀ : ((ihom A).obj (D' : SSet.{v})) _⦋0⦌ := ((ihom A).obj (D' : SSet.{v})).map a.op y
      obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv A (D' : SSet.{v})).surjective y₀
      change CarriesToColimits R_A ((functionSpaceVertexEquiv A (D' : SSet.{v})).symm y₀)
      rw [← hg, Equiv.symm_apply_apply]
      have hjy : j.app (op ⦋0⦌) y₀ =
          functionSpaceVertexEquiv A ((ihom B).obj D) (curry ((β_ B A).hom ≫ F)) := by
        have hnat_app {X Y : SSet.{v}} (f : X ⟶ Y) (u : X.obj (op d)) :
            f.app (op ⦋0⦌) (X.map a.op u) = Y.map a.op (f.app (op d) u) :=
          ConcreteCategory.congr_hom (f.naturality a.op) u
        have h1 : j.app (op ⦋0⦌) y₀ = ((ihom A).obj ((ihom B).obj D)).map a.op (j.app (op d) y) :=
          hnat_app j y
        have h2 : e.hom.app (op ⦋0⦌) x₀.val =
            ((ihom A).obj ((ihom B).obj D)).map a.op (e.hom.app (op d) x.val) :=
          hnat_app e.hom x.val
        have hy' : j.app (op d) y = e.hom.app (op d) x.val := hy
        rw [h1, hy', ← h2, ← hF, ihomProdCurryIso_vertex]
      have hgEq : g ≫ D'.ι = curry ((β_ B A).hom ≫ F) := by
        apply (functionSpaceVertexEquiv A ((ihom B).obj D)).injective
        rw [← functionSpaceVertexEquiv_post, hg, hjy]
      intro K p hp
      apply (isColimitDiagram_functorsCarryingToColimits_iff R_B hD (hRA _ hp) (p ≫ g)).2
      have hcomp : (p ≫ g) ≫ D'.ι = p ≫ curry ((β_ B A).hom ≫ F) := by
        rw [Category.assoc, hgEq]
      exact hcomp.symm ▸ ((carriesToColimits_prod_iff hRA R_B hD F).1 hFcar).2 K p hp
    refine ⟨⟨y, hyR⟩, Subtype.ext ?_⟩
    have h1 := congrArg
      (fun k : (R : SSet.{v}) ⟶ (ihom (A ⊗ B)).obj D ↦ k.app (op d) ⟨y, hyR⟩) hinvMap
    change (functorsCarryingToColimitsProdInv hRA R_B hD ≫ L.ι).app (op d) ⟨y, hyR⟩ = x.val
    rw [h1]
    change e.inv.app (op d) (j.app (op d) y) = x.val
    rw [hy]
    have hid : (L.ι ≫ e.hom) ≫ e.inv = L.ι := by
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    exact congrArg (fun k : (L : SSet.{v}) ⟶ (ihom (A ⊗ B)).obj D ↦ k.app (op d) x) hid

/-- Currying restricts to an isomorphism of simplicial sets
`Fun_{R_A ⊠ R_B}(A ⊗ B, D) ≅ Fun_{R_A}(A, Fun_{R_B}(B, D))` whenever `D` has `𝒦`-indexed
colimits and all shapes of `R_A` lie in `𝒦`. -/
private def functorsCarryingToColimitsProdIso {𝒦 : ObjectProperty SSet.{v}}
    {A B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    (R_B : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    (functorsCarryingToColimits (diagramCollectionProd R_A R_B) D : SSet.{v}) ≅
      (functorsCarryingToColimits R_A (functorsCarryingToColimits R_B D : SSet.{v}) : SSet.{v}) := by
  haveI : IsIso (functorsCarryingToColimitsProdInv hRA R_B hD) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦
      (isIso_iff_bijective _).2 (functorsCarryingToColimitsProdInv_bijective hRA R_B hD d)
  exact (asIso (functorsCarryingToColimitsProdInv hRA R_B hD)).symm

private theorem functorsCarryingToColimitsProdIso_inv_ι {𝒦 : ObjectProperty SSet.{v}}
    {A B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    (R_B : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    (functorsCarryingToColimitsProdIso hRA R_B hD).inv ≫
        (functorsCarryingToColimits (diagramCollectionProd R_A R_B) D).ι =
      (functorsCarryingToColimits R_A (functorsCarryingToColimits R_B D : SSet.{v})).ι ≫
        (ihom A).map (functorsCarryingToColimits R_B D).ι ≫ (ihomProdCurryIso A B D).inv :=
  functorsCarryingToColimitsProdInv_ι hRA R_B hD

private theorem functorsCarryingToColimitsProdIso_hom_ι {𝒦 : ObjectProperty SSet.{v}}
    {A B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    (R_B : DiagramCollection B) (hD : AdmitsColimitsIndexedBy 𝒦 D) :
    (functorsCarryingToColimitsProdIso hRA R_B hD).hom ≫
        (functorsCarryingToColimits R_A (functorsCarryingToColimits R_B D : SSet.{v})).ι ≫
        (ihom A).map (functorsCarryingToColimits R_B D).ι =
      (functorsCarryingToColimits (diagramCollectionProd R_A R_B) D).ι ≫
        (ihomProdCurryIso A B D).hom := by
  have h := functorsCarryingToColimitsProdIso_inv_ι hRA R_B hD
  have h' := congrArg (fun k ↦ (functorsCarryingToColimitsProdIso hRA R_B hD).hom ≫ k ≫
    (ihomProdCurryIso A B D).hom) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'.symm

/-! ### Postcomposition invariance on `functorsCarryingToColimits` -/

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_postcomp_functorsCarryingToColimits
    {A D₁ D₂ : SSet.{v}} [D₁.Quasicategory] [D₂.Quasicategory]
    (R : DiagramCollection A) {r : D₁ ⟶ D₂} (hr : categoricalEquivalences r) :
    ∃ r' : (functorsCarryingToColimits R D₁ : SSet.{v}) ⟶ functorsCarryingToColimits R D₂,
      r' ≫ (functorsCarryingToColimits R D₂).ι =
        (functorsCarryingToColimits R D₁).ι ≫ (ihom A).map r ∧
      categoricalEquivalences r' := by
  let F₁ := functorsCarryingToColimits R D₁
  let F₂ := functorsCarryingToColimits R D₂
  have hmap : categoricalEquivalences ((ihom A).map r) :=
    ((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences r hr).functorSimplicialSet_postcomp A).categoricalEquivalences
  let r' : (F₁ : SSet.{v}) ⟶ F₂ :=
    Subcomplex.lift (F₁.ι ≫ (ihom A).map r)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv A D₁).surjective x.val
        have hx := x.property
        rw [← hf, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at hx
        change CarriesToColimits R ((functionSpaceVertexEquiv A D₂).symm
          (((ihom A).map r).app (op ⦋0⦌) x.val))
        rw [← hf, functionSpaceVertexEquiv_post, Equiv.symm_apply_apply]
        intro K p hp
        rw [← Category.assoc]
        exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hr _).2 (hx p hp))
  have hr' : r' ≫ F₂.ι = F₁.ι ≫ (ihom A).map r := Subcomplex.lift_ι _ _
  have hr'w : categoricalEquivalences r' := by
    let : ((ihom A).obj D₁).Quasicategory := functorSimplicialSet_quasicategory A D₁
    let : ((ihom A).obj D₂).Quasicategory := functorSimplicialSet_quasicategory A D₂
    refine categoricalEquivalence_of_fullSubcategory_square _ _ ((ihom A).map r) hmap r' hr'
      (fun x hx ↦ ?_) (fun {x y} e hy ↦ ?_)
    · obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv A D₁).surjective x
      rw [functionSpaceVertexEquiv_post] at hx
      change CarriesToColimits R ((functionSpaceVertexEquiv A D₂).symm
        (functionSpaceVertexEquiv A D₂ (f ≫ r))) at hx
      rw [Equiv.symm_apply_apply] at hx
      change CarriesToColimits R ((functionSpaceVertexEquiv A D₁).symm
        (functionSpaceVertexEquiv A D₁ f))
      rw [Equiv.symm_apply_apply]
      intro K p hp
      have h1 := hx p hp
      rw [← Category.assoc] at h1
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hr _).1 h1
    · refine CarriesToColimits.of_areHomotopic ((areHomotopic_iff_nonempty_iso _ _).2 ?_) hy
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨e.symm⟩
  exact ⟨r', hr', hr'w⟩

/-! ### Binary product step and induction on `n` -/

private theorem categoricalEquivalences_binaryProd_restriction
    {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {A B P_A P_B D : SSet.{v}} [D.Quasicategory]
    {R_A : DiagramCollection A} (hRA : ∀ x ∈ R_A, 𝒦 x.1)
    {R_B : DiagramCollection B} {R_B' : DiagramCollection P_B}
    {j_A : A ⟶ P_A} (hjA : IsFreeCocompletion 𝒦 R_A j_A)
    {j_B : B ⟶ P_B}
    (hD : AdmitsColimitsIndexedBy 𝒦' D)
    (hB : ∃ rB : (functorsCarryingToColimits R_B' D : SSet.{v}) ⟶ functorsCarryingToColimits R_B D,
      rB ≫ (functorsCarryingToColimits R_B D).ι =
        (functorsCarryingToColimits R_B' D).ι ≫ (pre j_B).app D ∧
      categoricalEquivalences rB) :
    ∃ r : (functorsCarryingToColimits (diagramCollectionProd (colimitDiagramsIndexedBy 𝒦 P_A) R_B') D : SSet.{v}) ⟶
        functorsCarryingToColimits (diagramCollectionProd R_A R_B) D,
      r ≫ (functorsCarryingToColimits (diagramCollectionProd R_A R_B) D).ι =
        (functorsCarryingToColimits (diagramCollectionProd (colimitDiagramsIndexedBy 𝒦 P_A) R_B') D).ι ≫
          (pre (j_A ⊗ₘ j_B)).app D ∧
      categoricalEquivalences r := by
  let : P_A.Quasicategory := hjA.quasicategory
  have hRA' : ∀ x ∈ R_A, 𝒦' x.1 := fun x hx ↦ h𝒦 _ (hRA x hx)
  have hColA' : ∀ x ∈ colimitDiagramsIndexedBy 𝒦 P_A, 𝒦' x.1 := fun x hx ↦ h𝒦 _ hx.1
  let D_B := functorsCarryingToColimits R_B D
  let D_B' := functorsCarryingToColimits R_B' D
  let : (D_B : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let : (D_B' : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  let eSrc := functorsCarryingToColimitsProdIso hColA' R_B' hD
  let eTgt := functorsCarryingToColimitsProdIso hRA' R_B hD
  obtain ⟨rB, hrB, hrBw⟩ := hB
  obtain ⟨rPost, hrPost, hrPostw⟩ :=
    categoricalEquivalences_postcomp_functorsCarryingToColimits (colimitDiagramsIndexedBy 𝒦 P_A) hrBw
  have hDB_admits : AdmitsColimitsIndexedBy 𝒦 (D_B : SSet.{v}) :=
    fun K hK d ↦ admitsColimitsIndexedBy_functorsCarryingToColimits R_B hD (h𝒦 K hK) d
  obtain ⟨rPre, hrPre, hrPrew⟩ := hjA.equivalence (D_B : SSet.{v}) hDB_admits
  have hEqCol := functorsCarryingToColimits_colimitDiagramsIndexedBy 𝒦 P_A (D_B : SSet.{v})
  let eCol : (functorsCarryingToColimits (colimitDiagramsIndexedBy 𝒦 P_A) (D_B : SSet.{v}) : SSet.{v}) ≅
      (functorsPreservingColimits 𝒦 P_A (D_B : SSet.{v}) : SSet.{v}) :=
    { hom := Subcomplex.homOfLE hEqCol.le
      inv := Subcomplex.homOfLE hEqCol.ge
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have heCol_ι : eCol.hom ≫ (functorsPreservingColimits 𝒦 P_A (D_B : SSet.{v})).ι =
      (functorsCarryingToColimits (colimitDiagramsIndexedBy 𝒦 P_A) (D_B : SSet.{v})).ι :=
    Subcomplex.homOfLE_ι hEqCol.le
  let : IsIso eCol.hom := eCol.isIso_hom
  let r := eSrc.hom ≫ rPost ≫ eCol.hom ≫ rPre ≫ eTgt.inv
  have hrw : categoricalEquivalences r :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eSrc.hom)
      (categoricalEquivalences.comp_mem _ _ hrPostw
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eCol.hom)
          (categoricalEquivalences.comp_mem _ _ hrPrew
            (categoricalEquivalences.of_isIso eTgt.inv))))
  refine ⟨r, ?_, hrw⟩
  apply (cancel_mono (ihomProdCurryIso A B D).hom).1
  dsimp only [r, eTgt, eSrc]
  simp only [Category.assoc]
  rw [← Category.assoc (functorsCarryingToColimitsProdIso hRA' R_B hD).inv,
    functorsCarryingToColimitsProdIso_inv_ι hRA' R_B hD]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc rPre, hrPre]
  simp only [Category.assoc]
  rw [← Category.assoc eCol.hom, heCol_ι]
  have hnat_pre : (pre j_A).app (D_B : SSet.{v}) ≫ (ihom A).map D_B.ι =
      (ihom P_A).map D_B.ι ≫ (pre j_A).app ((ihom B).obj D) :=
    ((pre j_A).naturality D_B.ι).symm
  rw [hnat_pre]
  rw [← Category.assoc rPost, hrPost]
  simp only [Category.assoc]
  rw [← Category.assoc ((ihom P_A).map _), ← Functor.map_comp, hrB, Functor.map_comp,
    Category.assoc]
  have hnat_pre2 : (ihom P_A).map ((pre j_B).app D) ≫ (pre j_A).app ((ihom B).obj D) =
      (pre j_A).app ((ihom P_B).obj D) ≫ (ihom A).map ((pre j_B).app D) :=
    (pre j_A).naturality ((pre j_B).app D)
  rw [hnat_pre2]
  rw [← Category.assoc (functorsCarryingToColimitsProdIso hColA' R_B' hD).hom,
    ← Category.assoc ((functorsCarryingToColimitsProdIso hColA' R_B' hD).hom ≫ _),
    Category.assoc (functorsCarryingToColimitsProdIso hColA' R_B' hD).hom,
    functorsCarryingToColimitsProdIso_hom_ι hColA' R_B' hD]
  rw [Category.assoc, ← ihomProdCurryIso_naturality j_A j_B]

/-! ### Finite-product decomposition and induction -/

private def finProdConsIso {n : ℕ} (C : Fin (n + 1) → SSet.{v}) :
    (∏ᶜ C) ≅ C 0 ⊗ ∏ᶜ (fun i : Fin n ↦ C i.succ) where
  hom := lift (Pi.π C 0) (Pi.lift fun i ↦ Pi.π C i.succ)
  inv := Pi.lift fun j ↦ Fin.cases (fst _ _) (fun i ↦ snd _ _ ≫ Pi.π (fun k : Fin n ↦ C k.succ) i) j
  hom_inv_id := by
    apply Limits.Pi.hom_ext
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      apply Limits.Pi.hom_ext
      intro i
      simp

private theorem finProdConsIso_naturality {n : ℕ} {C P : Fin (n + 1) → SSet.{v}}
    (j : ∀ i, C i ⟶ P i) :
    Limits.Pi.map j ≫ (finProdConsIso P).hom =
      (finProdConsIso C).hom ≫ (j 0 ⊗ₘ Limits.Pi.map (fun i : Fin n ↦ j i.succ)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [finProdConsIso]
  · simp only [finProdConsIso, Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc]
    apply Limits.Pi.hom_ext
    intro i
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem carriesToColimits_finProdConsIso_iff {n : ℕ} (C : Fin (n + 1) → SSet.{v})
    (R : ∀ i, DiagramCollection (C i)) {D : SSet.{v}} (f : C 0 ⊗ ∏ᶜ (fun i : Fin n ↦ C i.succ) ⟶ D) :
    CarriesToColimits (finProductDiagramCollection C R) ((finProdConsIso C).hom ≫ f) ↔
      CarriesToColimits (diagramCollectionProd (R 0)
        (finProductDiagramCollection (fun i : Fin n ↦ C i.succ) (fun i ↦ R i.succ))) f := by
  constructor
  · intro h K d hd
    rcases hd with ⟨p, b, hp, hd⟩ | ⟨a, q, hq, hd⟩
    · dsimp only at hd
      rw [hd]
      let x : ∀ j : Fin (n + 1), (C j) _⦋0⦌ :=
        Fin.cases (p.app (op ⦋0⦌) ((simplicialJoinInr K (Δ[0] : SSet.{v})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)))
          (fun i ↦ (Pi.π (fun k : Fin n ↦ C k.succ) i).app (op ⦋0⦌) b)
      let p' : simplicialRightCone K ⟶ ∏ᶜ C :=
        Pi.lift fun j ↦
          if hj : j = 0 then p ≫ eqToHom (congrArg C hj.symm) else SSet.const (x j)
      have hp' : p' ≫ (finProdConsIso C).hom = lift p (SSet.const b) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [finProdConsIso, p']
        · simp only [finProdConsIso, Category.assoc, lift_snd]
          apply Limits.Pi.hom_ext
          intro i
          simp only [Category.assoc]
          dsimp only [p']
          rw [Pi.lift_comp_π, Pi.lift_comp_π, dite_eq_right (Fin.succ_ne_zero i)]
          dsimp only [x]
          rw [Fin.cases_succ]
          exact (SSet.const_comp _ _).symm
      rw [← hp', Category.assoc]
      exact h p' ⟨0, p, x, hp, rfl⟩
    · dsimp only at hd
      rw [hd]
      rcases hq with ⟨i, qi, xs, hqi, hqeq⟩
      dsimp only at hqeq
      rw [hqeq]
      let x : ∀ j : Fin (n + 1), (C j) _⦋0⦌ := Fin.cases a xs
      let q' : simplicialRightCone K ⟶ ∏ᶜ C :=
        Pi.lift fun j ↦
          if hj : j = i.succ then qi ≫ eqToHom (congrArg C hj.symm) else SSet.const (x j)
      have hq' : q' ≫ (finProdConsIso C).hom =
          lift (SSet.const a) (Pi.lift fun k : Fin n ↦
            if hk : k = i then qi ≫ eqToHom (congrArg (fun m : Fin n ↦ C m.succ) hk.symm)
            else SSet.const (xs k)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [finProdConsIso, Category.assoc, lift_fst]
          dsimp only [q']
          rw [Pi.lift_comp_π, dite_eq_right (Fin.succ_ne_zero i).symm]
          rfl
        · simp only [finProdConsIso, Category.assoc, lift_snd]
          apply Limits.Pi.hom_ext
          intro k
          simp only [Category.assoc]
          dsimp only [q']
          rw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
          by_cases hk : k = i
          · subst hk
            simp
          · rw [dite_eq_right (fun h ↦ hk (Fin.succ_injective _ h)), dite_eq_right hk]
            rfl
      rw [← hq', Category.assoc]
      exact h q' ⟨i.succ, qi, x, hqi, rfl⟩
  · intro h K d hd
    rcases hd with ⟨j, pj, x, hpj, hd⟩
    dsimp only at hd
    rw [hd]
    clear hd
    revert pj hpj
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · intro pj hpj
      let b : (∏ᶜ (fun k : Fin n ↦ C k.succ)) _⦋0⦌ :=
        SSet.yonedaEquiv (Pi.lift fun k : Fin n ↦ SSet.const (x k.succ))
      have heq : (Pi.lift fun m : Fin (n + 1) ↦
            if hm : m = 0 then pj ≫ eqToHom (congrArg C hm.symm) else SSet.const (x m)) ≫
            (finProdConsIso C).hom = lift pj (SSet.const b) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [finProdConsIso]
        · simp only [finProdConsIso, Category.assoc, lift_snd]
          apply Limits.Pi.hom_ext
          intro k
          simp only [Category.assoc]
          rw [Pi.lift_comp_π, Pi.lift_comp_π, dite_eq_right (Fin.succ_ne_zero k)]
          dsimp only [b]
          have hconst : (SSet.const (SSet.yonedaEquiv
              (Pi.lift fun m : Fin n ↦ SSet.const (x m.succ) : (Δ[0] : SSet.{v}) ⟶ _)) :
                simplicialRightCone K ⟶ _) ≫
              Pi.π (fun m : Fin n ↦ C m.succ) k = SSet.const (x k.succ) := by
            rw [SSet.const_comp]
            have h1 : (Pi.π (fun m : Fin n ↦ C m.succ) k).app (op ⦋0⦌)
                (SSet.yonedaEquiv (Pi.lift fun m : Fin n ↦ SSet.const (x m.succ))) = x k.succ := by
              rw [← SSet.yonedaEquiv_comp, Pi.lift_comp_π, ← SSet.yonedaEquiv_symm_zero,
                Equiv.apply_symm_apply]
            rw [h1]
          exact hconst.symm
      rw [← Category.assoc, heq]
      exact h (lift pj (SSet.const b)) (Or.inl ⟨pj, b, hpj, rfl⟩)
    · intro pj hpj
      let xs : ∀ k : Fin n, (C k.succ) _⦋0⦌ := fun k ↦ x k.succ
      let q : simplicialRightCone K ⟶ ∏ᶜ (fun k : Fin n ↦ C k.succ) :=
        Pi.lift fun k : Fin n ↦
          if hk : k = i then pj ≫ eqToHom (congrArg (fun m : Fin n ↦ C m.succ) hk.symm)
          else SSet.const (xs k)
      have heq : (Pi.lift fun m : Fin (n + 1) ↦
            if hm : m = i.succ then pj ≫ eqToHom (congrArg C hm.symm) else SSet.const (x m)) ≫
            (finProdConsIso C).hom = lift (SSet.const (x 0)) q := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [finProdConsIso, Category.assoc, lift_fst]
          rw [Pi.lift_comp_π, dite_eq_right (Fin.succ_ne_zero i).symm]
        · simp only [finProdConsIso, Category.assoc, lift_snd]
          apply Limits.Pi.hom_ext
          intro k
          simp only [Category.assoc]
          dsimp only [q]
          rw [Pi.lift_comp_π, Pi.lift_comp_π, Pi.lift_comp_π]
          by_cases hk : k = i
          · subst hk
            simp
          · rw [dite_eq_right (fun h ↦ hk (Fin.succ_injective _ h)), dite_eq_right hk]
      rw [← Category.assoc, heq]
      exact h (lift (SSet.const (x 0)) q) (Or.inr ⟨x 0, q, ⟨i, pj, xs, hpj, rfl⟩, rfl⟩)

private def functorsCarryingToColimitsFinConsIso {n : ℕ} (C : Fin (n + 1) → SSet.{v})
    (R : ∀ i, DiagramCollection (C i)) (D : SSet.{v}) :
    (functorsCarryingToColimits (diagramCollectionProd (R 0)
        (finProductDiagramCollection (fun i : Fin n ↦ C i.succ) (fun i ↦ R i.succ))) D : SSet.{v}) ≅
      (functorsCarryingToColimits (finProductDiagramCollection C R) D : SSet.{v}) := by
  let L := functorsCarryingToColimits (diagramCollectionProd (R 0)
    (finProductDiagramCollection (fun i : Fin n ↦ C i.succ) (fun i ↦ R i.succ))) D
  let M := functorsCarryingToColimits (finProductDiagramCollection C R) D
  let e := finProdConsIso C
  let toM : (L : SSet.{v}) ⟶ M :=
    Subcomplex.lift (L.ι ≫ (pre e.hom).app D) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv _ D).surjective x.val
      have hx := x.property
      rw [← hf, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at hx
      change CarriesToColimits (finProductDiagramCollection C R)
        ((functionSpaceVertexEquiv _ D).symm (((pre e.hom).app D).app (op ⦋0⦌) x.val))
      rw [← hf, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact (carriesToColimits_finProdConsIso_iff C R f).2 hx)
  let toL : (M : SSet.{v}) ⟶ L :=
    Subcomplex.lift (M.ι ≫ (pre e.inv).app D) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨g, hg⟩ := (functionSpaceVertexEquiv _ D).surjective x.val
      have hx := x.property
      rw [← hg, functionSpaceVertexEquiv_mem_functorsCarryingToColimits] at hx
      change CarriesToColimits _ ((functionSpaceVertexEquiv _ D).symm
        (((pre e.inv).app D).app (op ⦋0⦌) x.val))
      rw [← hg, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      apply (carriesToColimits_finProdConsIso_iff C R (e.inv ≫ g)).1
      rwa [← Category.assoc, e.hom_inv_id, Category.id_comp])
  have htoM : toM ≫ M.ι = L.ι ≫ (pre e.hom).app D := Subcomplex.lift_ι _ _
  have htoL : toL ≫ L.ι = M.ι ≫ (pre e.inv).app D := Subcomplex.lift_ι _ _
  exact
    { hom := toM
      inv := toL
      hom_inv_id := by
        apply (cancel_mono L.ι).1
        rw [Category.assoc, htoL, ← Category.assoc, htoM,
          Category.assoc, ← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]
        simp
      inv_hom_id := by
        apply (cancel_mono M.ι).1
        rw [Category.assoc, htoM, ← Category.assoc, htoL,
          Category.assoc, ← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]
        simp }

/-- **HTT Proposition 5.3.6.11 (functor-category equivalence).** For `𝒦 ≤ 𝒦'`,
a finite sequence `C : Fin n → SSet.{v}`, collections `R i` with shapes in `𝒦`,
free cocompletions `j i : C i ⟶ P i` of `C i` modulo `R i`, and any quasicategory
`D` having `𝒦'`-indexed colimits, precomposition with `Limits.Pi.map j : ∏ᶜ C ⟶ ∏ᶜ P`
restricts to a categorical equivalence
`Fun_{R'_1 ⊠ ... ⊠ R'_n}(∏ᶜ P, D) ⟶ Fun_{R_1 ⊠ ... ⊠ R_n}(∏ᶜ C, D)`. -/
theorem categoricalEquivalences_finProduct_restriction
    {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {D : SSet.{v}} [D.Quasicategory] (hD : AdmitsColimitsIndexedBy 𝒦' D) :
    ∃ r : (functorsCarryingToColimits
        (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) D : SSet.{v}) ⟶
      functorsCarryingToColimits (finProductDiagramCollection C R) D,
      r ≫ (functorsCarryingToColimits (finProductDiagramCollection C R) D).ι =
        (functorsCarryingToColimits
          (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) D).ι ≫
          (pre (Limits.Pi.map j)).app D ∧
      categoricalEquivalences r := by
  induction n with
  | zero =>
    have hPiIso : IsIso (Limits.Pi.map j) := by
      let inv0 : (∏ᶜ P) ⟶ (∏ᶜ C) := Pi.lift fun i ↦ Fin.elim0 i
      refine ⟨⟨inv0, ?_, ?_⟩⟩
      · apply Limits.Pi.hom_ext; intro i; exact Fin.elim0 i
      · apply Limits.Pi.hom_ext; intro i; exact Fin.elim0 i
    let ePi : (∏ᶜ C) ≅ (∏ᶜ P) := asIso (Limits.Pi.map j)
    let L := functorsCarryingToColimits
      (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) D
    let M := functorsCarryingToColimits (finProductDiagramCollection C R) D
    have hLtop : L = ⊤ := by
      apply le_antisymm le_top
      intro d x _
      exact fun _ _ _ ⟨i, _⟩ ↦ Fin.elim0 i
    have hMtop : M = ⊤ := by
      apply le_antisymm le_top
      intro d x _
      exact fun _ _ _ ⟨i, _⟩ ↦ Fin.elim0 i
    let r : (L : SSet.{v}) ⟶ M :=
      Subcomplex.lift (L.ι ≫ (pre (Limits.Pi.map j)).app D)
        (fun d x _ ↦ by rw [hMtop]; trivial)
    have hr : r ≫ M.ι = L.ι ≫ (pre (Limits.Pi.map j)).app D := Subcomplex.lift_ι _ _
    let : IsIso L.ι := by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦
        (isIso_iff_bijective _).2 ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, hLtop ▸ trivial⟩, rfl⟩⟩
    let : IsIso M.ι := by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦
        (isIso_iff_bijective _).2 ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, hMtop ▸ trivial⟩, rfl⟩⟩
    let : IsIso ((pre (Limits.Pi.map j)).app D) :=
      ⟨⟨(pre ePi.inv).app D, by
        rw [← NatTrans.comp_app, ← pre_map,
          show ePi.inv ≫ Limits.Pi.map j = 𝟙 _ from ePi.inv_hom_id, pre_id]; rfl,
        by rw [← NatTrans.comp_app, ← pre_map,
          show Limits.Pi.map j ≫ ePi.inv = 𝟙 _ from ePi.hom_inv_id, pre_id]; rfl⟩⟩
    let : IsIso r := by
      have : r = L.ι ≫ (pre (Limits.Pi.map j)).app D ≫ inv M.ι := by
        rw [← Category.assoc, ← hr, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [this]
      infer_instance
    exact ⟨r, hr, categoricalEquivalences.of_isIso r⟩
  | succ m ih =>
    have hTail := ih (C := fun i : Fin m ↦ C i.succ) (P := fun i : Fin m ↦ P i.succ)
      (R := fun i : Fin m ↦ R i.succ) (fun i x hx ↦ hR i.succ x hx)
      (j := fun i : Fin m ↦ j i.succ) (fun i ↦ hj i.succ)
    obtain ⟨rBin, hrBin, hrBinW⟩ := categoricalEquivalences_binaryProd_restriction h𝒦
      (hRA := hR 0) (hjA := hj 0) hD hTail
    let eP := functorsCarryingToColimitsFinConsIso P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i)) D
    let eC := functorsCarryingToColimitsFinConsIso C R D
    let r := eP.inv ≫ rBin ≫ eC.hom
    have hrw : categoricalEquivalences r :=
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eP.inv)
        (categoricalEquivalences.comp_mem _ _ hrBinW (categoricalEquivalences.of_isIso eC.hom))
    refine ⟨r, ?_, hrw⟩
    have heC_ι : eC.hom ≫ (functorsCarryingToColimits (finProductDiagramCollection C R) D).ι =
        (functorsCarryingToColimits (diagramCollectionProd (R 0)
          (finProductDiagramCollection (fun i : Fin m ↦ C i.succ) (fun i ↦ R i.succ))) D).ι ≫
          (pre (finProdConsIso C).hom).app D := by
      dsimp only [eC, functorsCarryingToColimitsFinConsIso]
      exact Subcomplex.lift_ι _ _
    have heP_ι : eP.inv ≫ (functorsCarryingToColimits (diagramCollectionProd
          (colimitDiagramsIndexedBy 𝒦 (P 0))
          (finProductDiagramCollection (fun i : Fin m ↦ P i.succ)
            (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i.succ)))) D).ι =
        (functorsCarryingToColimits
          (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) D).ι ≫
          (pre (finProdConsIso P).inv).app D := by
      dsimp only [eP, functorsCarryingToColimitsFinConsIso]
      exact Subcomplex.lift_ι _ _
    dsimp only [r]
    rw [Category.assoc, Category.assoc, heC_ι, ← Category.assoc rBin, hrBin, Category.assoc,
      ← Category.assoc eP.inv, heP_ι, Category.assoc]
    rw [← NatTrans.comp_app, ← pre_map, ← NatTrans.comp_app, ← pre_map]
    rw [← finProdConsIso_naturality j, Category.assoc, (finProdConsIso P).hom_inv_id,
      Category.comp_id]

/-! ### HTT Proposition 5.3.6.11 -/

namespace IsFreeCocompletion

/-- **HTT Proposition 5.3.6.11 (transitivity of universal property).**
Let `𝒦 ≤ 𝒦'`, let `j i : C i ⟶ P i` exhibit `P i` as `P^{𝒦}_{R i}(C i)` for `i : Fin n`
where every diagram in `R i` has shape in `𝒦`, and let `R' i = colimitDiagramsIndexedBy 𝒦 (P i)`.
If `u : ∏ᶜ P ⟶ W` exhibits `W` as `P^{𝒦'}_{R'_1 ⊠ ... ⊠ R'_n}(∏ᶜ P)`, then
`Limits.Pi.map j ≫ u : ∏ᶜ C ⟶ W` exhibits `W` as `P^{𝒦'}_{R_1 ⊠ ... ⊠ R_n}(∏ᶜ C)`. -/
theorem finProduct_transitivity
    {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W : SSet.{v}} {u : (∏ᶜ P) ⟶ W}
    (hu : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) u) :
    IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) (Limits.Pi.map j ≫ u) := by
  refine ⟨hu.quasicategory, hu.admits, fun D _ hD ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁w⟩ := hu.equivalence D hD
  obtain ⟨r₂, hr₂, hr₂w⟩ := categoricalEquivalences_finProduct_restriction h𝒦 hR hj hD
  refine ⟨r₁ ≫ r₂, ?_, categoricalEquivalences.comp_mem _ _ hr₁w hr₂w⟩
  rw [Category.assoc, hr₂, ← Category.assoc, hr₁, Category.assoc, ← NatTrans.comp_app, ← pre_map]

/-- **HTT Proposition 5.3.6.11 (existence of the canonical equivalence).**
Between any realization `u₁ : ∏ᶜ C ⟶ W₁` of `P^{𝒦'}_{R_1 ⊠ ... ⊠ R_n}(∏ᶜ C)` and
any realization `u₂ : ∏ᶜ P ⟶ W₂` of `P^{𝒦'}_{R'_1 ⊠ ... ⊠ R'_n}(∏ᶜ P)`, there exists
a `𝒦'`-colimit-preserving categorical equivalence `e : W₁ ⟶ W₂` satisfying
`AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂)`. -/
theorem exists_finProduct_comparison
    {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) u₂) :
    ∃ e : W₁ ⟶ W₂, PreservesColimitsIndexedBy 𝒦' e ∧
      categoricalEquivalences e ∧ AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂) :=
  hu₁.exists_comparison (finProduct_transitivity h𝒦 hR hj hu₂)

/-- **HTT Proposition 5.3.6.11 (canonical map is a categorical equivalence).**
Every `𝒦'`-colimit-preserving comparison `e : W₁ ⟶ W₂` making the square commute
up to homotopy is a categorical equivalence in `SSet.categoricalEquivalences`. -/
theorem categoricalEquivalences_finProduct_comparison
    {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) u₂)
    {e : W₁ ⟶ W₂} (he : PreservesColimitsIndexedBy 𝒦' e)
    (hcomm : AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂)) :
    categoricalEquivalences e :=
  hu₁.categoricalEquivalences_of_comparison (finProduct_transitivity h𝒦 hR hj hu₂) he hcomm

/-- **HTT Proposition 5.3.6.11** in terms of `SimplicialMap.IsCategoricalEquivalence`. -/
theorem isCategoricalEquivalence_finProduct_comparison
    {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) u₂)
    {e : W₁ ⟶ W₂} (he : PreservesColimitsIndexedBy 𝒦' e)
    (hcomm : AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂)) :
    SimplicialMap.IsCategoricalEquivalence e :=
  .of_categoricalEquivalences e
    (categoricalEquivalences_finProduct_comparison h𝒦 hR hj hu₁ hu₂ he hcomm)

/-- **HTT Proposition 5.3.6.11 (uniqueness of the comparison).** Any two
`𝒦'`-colimit-preserving comparisons are homotopic. -/
theorem finProduct_comparison_unique
    {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) u₂)
    {e e' : W₁ ⟶ W₂} (he : PreservesColimitsIndexedBy 𝒦' e)
    (he' : PreservesColimitsIndexedBy 𝒦' e')
    (hcomm : AreHomotopic (u₁ ≫ e) (Limits.Pi.map j ≫ u₂))
    (hcomm' : AreHomotopic (u₁ ≫ e') (Limits.Pi.map j ≫ u₂)) :
    AreHomotopic e e' :=
  hu₁.comparison_unique (finProduct_transitivity h𝒦 hR hj hu₂) he he' hcomm hcomm'

/-- **HTT Proposition 5.3.6.11 (contractible comparison space).** The space of
`𝒦'`-colimit-preserving comparisons equipped with coherent homotopies is a
contractible Kan complex. -/
theorem finProduct_comparisonSpace_contractibleKan
    {𝒦 𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦 ≤ 𝒦')
    {n : ℕ} {C P : Fin n → SSet.{v}}
    {R : ∀ i, DiagramCollection (C i)} (hR : ∀ i x, x ∈ R i → 𝒦 x.1)
    {j : ∀ i, C i ⟶ P i} (hj : ∀ i, IsFreeCocompletion 𝒦 (R i) (j i))
    {W₁ W₂ : SSet.{v}} {u₁ : (∏ᶜ C) ⟶ W₁} {u₂ : (∏ᶜ P) ⟶ W₂}
    (hu₁ : IsFreeCocompletion 𝒦' (finProductDiagramCollection C R) u₁)
    (hu₂ : IsFreeCocompletion 𝒦'
      (finProductDiagramCollection P (fun i ↦ colimitDiagramsIndexedBy 𝒦 (P i))) u₂) :
    (extensionSpace 𝒦' u₁ (Limits.Pi.map j ≫ u₂)).KanComplex ∧
      trivialKanFibrations (terminal.from (extensionSpace 𝒦' u₁ (Limits.Pi.map j ≫ u₂))) :=
  hu₁.comparisonSpace_contractibleKan (finProduct_transitivity h𝒦 hR hj hu₂)

end IsFreeCocompletion

end

end HigherToposTheory
