module

import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter4.RelativeColimits

/-!
# Examples and negative controls for HTT Propositions 4.3.1.6–4.3.1.8

Concrete witnesses for the theorems proved in
`HigherToposTheory.Chapter4.RelativeColimitInvariance`:

1. **Positive witness (HTT Proposition 4.3.1.6)**: transporting a relative colimit along the
   nontrivial categorical equivalence `const x₀ : Δ[0] ⟶ coherentIso` over `Δ[0]`.
2. **Positive witness (HTT Proposition 4.3.1.7, terminal base)**: checking `p`-colimit invariance
   along the cofinal inclusion `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]` over `Δ[0]`.
3. **Positive witness (HTT Proposition 4.3.1.8)**: lifting a relative colimit along the cofinal
   inclusion `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]` for the coCartesian fibration `Δ[1] ⟶ Δ[0]`.
4. **Nonterminal-base proper-cofinal witness (HTT Proposition 4.3.1.7)**: over the nonterminal
   base quasicategory `Δ[1]` and the nontrivial inner fibration
   `fst : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, restricting a moving-base cone along the proper cofinal
   subshape `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]` preserves the cone apex, restricts the base diagram
   from `𝟙 Δ[1]` to `stdSimplex.δ 0`, and satisfies both directions of
   `trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal` (on both a
   `fst`-colimit cone and a discriminating non-colimit cone sharing the same moving base cone).
5. **Negative control for HTT Proposition 4.3.1.8 without cofinality**: taking the coCartesian
   fibration `p : nerve (Discrete (ULift Bool)) ⟶ Δ[0]`, the non-cofinal vertex inclusion
   `i : Δ[0] ⟶ nerve (Discrete (ULift Bool))` at `false`, and `q = 𝟙 _`, the restricted diagram
   `i ≫ q` admits a `p`-colimit lifting `(i ⋆ 𝟙 Δ[0]) ≫ q'`, yet `q` admits no cone extending it
   at all (hence no `p`-colimit lifting `q'`).
6. **Negative control for HTT Proposition 4.3.1.7 without cofinality**: taking the inner fibration
   `p : Δ[1] ⟶ Δ[0]`, the non-cofinal vertex inclusion `i = stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]` (at
   vertex `0`), and the cone `q : Δ[1] ⋆ Δ[0] ⟶ Δ[1]` sending `0 ↦ 0, 1 ↦ 1, ∞ ↦ 1`, `q` is a
   `p`-colimit diagram whereas `(i ⋆ 𝟙 Δ[0]) ≫ q` (the edge `0 → 1`) is not.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MorphismProperty Opposite SSet
  HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace RelativeColimitInvarianceExamples

/-- Every isomorphism of simplicial sets is a trivial Kan fibration. -/
private theorem trivialKanFibrations_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    trivialKanFibrations f := by
  intro _ _ g hg
  infer_instance

/-- Every quasicategory projection `C ⟶ Δ[0]` is a coCartesian fibration. -/
private theorem isCocartesianFibration_toPoint (C : SSet.{u}) [C.Quasicategory] :
    IsCocartesianFibration (stdSimplex.isTerminalObj₀.from C) := by
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  exact (isCartesianFibration_iff_isCocartesianFibration_of_kanComplex
    (p := stdSimplex.isTerminalObj₀.from C)).1 (MarkedSSet.isCartesianFibration_toPoint C)

/-- A map of simplicial sets bijective in every degree is an isomorphism. -/
private theorem isIso_of_bijective_app {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : ∀ d : SimplexCategoryᵒᵖ, Function.Bijective (f.app d)) : IsIso f := by
  have : ∀ d : SimplexCategoryᵒᵖ, IsIso (f.app d) := fun d ↦
    (isIso_iff_bijective (f.app d)).2 (h d)
  exact NatIso.isIso_of_isIso_app f

/-- If `C_{q/}` and `C_{(i ≫ q)/}` are nonempty subsingletons in every degree, then the relative
comparison map over `p : C ⟶ Δ[0]` is a trivial Kan fibration. -/
private theorem trivialKanFibrations_relativeComparison_toPoint_of_unique
    {K L C : SSet.{u}} (i : K ⟶ L) (q : L ⟶ C)
    (hL : ∀ d : SimplexCategoryᵒᵖ,
      Nonempty ((simplicialUndercategory q).obj d) ∧
        Subsingleton ((simplicialUndercategory q).obj d))
    (hK : ∀ d : SimplexCategoryᵒᵖ,
      Nonempty ((simplicialUndercategory (i ≫ q)).obj d) ∧
        Subsingleton ((simplicialUndercategory (i ≫ q)).obj d)) :
    trivialKanFibrations
      (simplicialUndercategoryRelativeComparison i q (stdSimplex.isTerminalObj₀.from C)) := by
  let p := stdSimplex.isTerminalObj₀.from C
  have hBase : ∀ {M : SSet.{u}} (r : M ⟶ (Δ[0] : SSet.{u})) (d : SimplexCategoryᵒᵖ),
      Nonempty ((simplicialUndercategory r).obj d) ∧
        Subsingleton ((simplicialUndercategory r).obj d) := by
    intro M r d
    refine ⟨⟨SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv r Δ[d.unop.len]).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)⟩, ⟨fun x y ↦ ?_⟩⟩
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialUndercategoryHomEquiv r Δ[d.unop.len]).injective
    apply Subtype.ext
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hUniqueCod : ∀ d : SimplexCategoryᵒᵖ,
      Nonempty ((pullback
        (simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 K) p (by simp))
        (simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 Δ[0]) (by simp))).obj d) ∧
      Subsingleton ((pullback
        (simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 K) p (by simp))
        (simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 Δ[0]) (by simp))).obj d) := by
    intro d
    let P := pullback (simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 K) p (by simp))
      (simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 Δ[0]) (by simp))
    have hKs := (hK d).2
    have hBs := (hBase (q ≫ p) d).2
    have hB0s := (hBase (i ≫ q ≫ p) d).2
    have hpt : Nonempty (P.obj d) := by
      let u : (Δ[d.unop.len] : SSet.{u}) ⟶ simplicialUndercategory (i ≫ q) :=
        SSet.yonedaEquiv.symm (Classical.choice (hK d).1)
      let v : (Δ[d.unop.len] : SSet.{u}) ⟶ simplicialUndercategory (q ≫ p) :=
        SSet.yonedaEquiv.symm (Classical.choice (hBase (q ≫ p) d).1)
      have hw : u ≫ simplicialUndercategoryChange (r := i ≫ q ≫ p) (i ≫ q) (𝟙 K) p (by simp) =
          v ≫ simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 Δ[0]) (by simp) := by
        apply SSet.yonedaEquiv.injective
        exact @Subsingleton.elim _ hB0s _ _
      exact ⟨SSet.yonedaEquiv (pullback.lift u v hw)⟩
    refine ⟨hpt, ⟨fun x y ↦ ?_⟩⟩
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective; exact @Subsingleton.elim _ hKs _ _
    · apply SSet.yonedaEquiv.injective; exact @Subsingleton.elim _ hBs _ _
  have : IsIso (simplicialUndercategoryRelativeComparison i q p) := by
    apply isIso_of_bijective_app
    intro d
    have hLs := (hL d).2
    have hCs := (hUniqueCod d).2
    exact ⟨fun _ _ _ ↦ @Subsingleton.elim _ hLs _ _,
      fun _ ↦ ⟨Classical.choice (hL d).1, @Subsingleton.elim _ hCs _ _⟩⟩
  exact trivialKanFibrations_of_isIso _

/-! ### Positive witness 1: HTT Proposition 4.3.1.6 -/

/-- **Positive witness for HTT Proposition 4.3.1.6**: the nontrivial categorical equivalence
`const x₀ : Δ[0] ⟶ coherentIso` over `Δ[0]` preserves relative colimits. -/
example :
    let f : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.const SSet.coherentIso.x₀
    let p' : SSet.coherentIso.{u} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from SSet.coherentIso
    let q : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Δ[0] :=
      stdSimplex.isTerminalObj₀.from _
    trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl Δ[0] Δ[0]) (q ≫ f) p') := by
  intro f p' q
  let p : (Δ[0] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[0]
  have hw : p ≫ 𝟙 (Δ[0] : SSet.{u}) = f ≫ p' := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hp'_rlp : (monomorphisms SSet.{u}).rlp p' := by
    intro X Y g hg
    have : p' = terminal.from SSet.coherentIso.{u} ≫
        (terminalIsoIsTerminal stdSimplex.isTerminalObj₀).hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [this]
    have : HasLiftingProperty g (terminal.from SSet.coherentIso.{u}) :=
      SSet.coherentIso.rlp_terminal_from g hg
    infer_instance
  have hp'_eq : SSet.categoricalEquivalences p' :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms hp'_rlp
  have hf : SSet.categoricalEquivalences f :=
    SSet.categoricalEquivalences.of_postcomp f p' hp'_eq
      (by
        have hcomp : f ≫ p' = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hcomp]
        exact SSet.categoricalEquivalences.id_mem _)
  have hg : SSet.categoricalEquivalences (𝟙 (Δ[0] : SSet.{u})) :=
    SSet.categoricalEquivalences.id_mem _
  have : InnerFibration p := (MarkedSSet.isCartesianFibration_toPoint Δ[0]).1
  have : InnerFibration p' := (MarkedSSet.isCartesianFibration_toPoint SSet.coherentIso.{u}).1
  have hq : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl Δ[0] Δ[0]) q p) := by
    have hD : ∀ {M : SSet.{u}} (r : M ⟶ (Δ[0] : SSet.{u})) (d : SimplexCategoryᵒᵖ),
        Nonempty ((simplicialUndercategory r).obj d) ∧
          Subsingleton ((simplicialUndercategory r).obj d) := by
      intro M r d
      refine ⟨⟨SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv r Δ[d.unop.len]).symm
        ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)⟩, ⟨fun x y ↦ ?_⟩⟩
      apply SSet.yonedaEquiv.symm.injective
      apply (simplicialUndercategoryHomEquiv r Δ[d.unop.len]).injective
      apply Subtype.ext
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact trivialKanFibrations_relativeComparison_toPoint_of_unique
      (simplicialJoinInl Δ[0] Δ[0]) q (hD q) (hD _)
  exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_categoricalEquivalences
    hw hf hg q).1 hq

/-! ### Positive witnesses 2 & 3: HTT Propositions 4.3.1.7 and 4.3.1.8 -/

/-- Evaluating `SSet.stdSimplex.map φ ≫ e` on `0` gives the image of `φ 0` under `e`. -/
private theorem simplex1_map_comp_eval {n : ℕ} (φ : ⦋0⦌ ⟶ ⦋n⦌)
    (e : (Δ[n] : SSet.{u}) ⟶ Δ[1]) :
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map φ ≫ e))).toOrderHom 0 =
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom (φ.toOrderHom 0) := by
  have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map φ ≫ e) =
      (Δ[1] : SSet.{u}).map φ.op (SSet.yonedaEquiv e) := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (fun k ↦ k (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) (e.naturality φ.op)
  rw [h1]
  rfl

/-- Two morphisms `f, g : X ⟶ Δ[1]` are equal once they agree on all `0`-simplices. -/
private theorem hom_ext_simplex1 {X : SSet.{u}} {f g : X ⟶ (Δ[1] : SSet.{u})}
    (h : ∀ v : X _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply SSet.stdSimplex.objEquiv.injective
  ext j
  have hnat_f : (SSet.stdSimplex.objEquiv
      (f.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op s))).toOrderHom 0 =
      (SSet.stdSimplex.objEquiv (f.app d s)).toOrderHom j :=
    congrArg (fun a : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.stdSimplex.objEquiv a).toOrderHom 0)
      (congrArg (fun k ↦ k s) (f.naturality (SimplexCategory.const ⦋0⦌ d.unop j).op))
  have hnat_g : (SSet.stdSimplex.objEquiv
      (g.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op s))).toOrderHom 0 =
      (SSet.stdSimplex.objEquiv (g.app d s)).toOrderHom j :=
    congrArg (fun a : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.stdSimplex.objEquiv a).toOrderHom 0)
      (congrArg (fun k ↦ k s) (g.naturality (SimplexCategory.const ⦋0⦌ d.unop j).op))
  have hv := congrArg (fun a : (Δ[1] : SSet.{u}) _⦋0⦌ ↦
      (SSet.stdSimplex.objEquiv a).toOrderHom 0)
    (h (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op s))
  exact congrArg Fin.val (hnat_f.symm.trans (hv.trans hnat_g))

/-- For any diagram `q : K ⟶ Δ[1]` that hits the terminal vertex `1` at some `k₁ : Δ[0] ⟶ K`
and admits an extension `ext1 : K ⋆ Δ[n] ⟶ Δ[1]`, `Δ[1]_{q/}` has a unique `n`-simplex. -/
private theorem unique_undercategory_simplex1_of_top {K : SSet.{u}} (q : K ⟶ (Δ[1] : SSet.{u}))
    (k₁ : (Δ[0] : SSet.{u}) ⟶ K) (hk₁ : k₁ ≫ q = SSet.stdSimplex.δ (0 : Fin 2))
    (d : SimplexCategoryᵒᵖ)
    (hEx : ∃ f : simplicialJoin K (Δ[d.unop.len] : SSet.{u}) ⟶ Δ[1],
      simplicialJoinInl K Δ[d.unop.len] ≫ f = q) :
    Nonempty ((simplicialUndercategory q).obj d) ∧
      Subsingleton ((simplicialUndercategory q).obj d) := by
  obtain ⟨f₀, hf₀⟩ := hEx
  refine ⟨⟨SSet.yonedaEquiv
      ((simplicialUndercategoryHomEquiv q Δ[d.unop.len]).symm ⟨f₀, hf₀⟩)⟩, ⟨fun x y ↦ ?_⟩⟩
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv q Δ[d.unop.len]).injective
  apply Subtype.ext
  let f := (simplicialUndercategoryHomEquiv q Δ[d.unop.len] (SSet.yonedaEquiv.symm x)).val
  let g := (simplicialUndercategoryHomEquiv q Δ[d.unop.len] (SSet.yonedaEquiv.symm y)).val
  have hf : simplicialJoinInl K Δ[d.unop.len] ≫ f = q :=
    (simplicialUndercategoryHomEquiv q Δ[d.unop.len] (SSet.yonedaEquiv.symm x)).property
  have hg : simplicialJoinInl K Δ[d.unop.len] ≫ g = q :=
    (simplicialUndercategoryHomEquiv q Δ[d.unop.len] (SSet.yonedaEquiv.symm y)).property
  change f = g
  have hright : ∀ (h : simplicialJoin K (Δ[d.unop.len] : SSet.{u}) ⟶ Δ[1]),
      simplicialJoinInl K Δ[d.unop.len] ≫ h = q →
      ∀ w : (Δ[d.unop.len] : SSet.{u}) _⦋0⦌,
        (SSet.stdSimplex.objEquiv
          (h.app (op ⦋0⦌) ((simplicialJoinInr K Δ[d.unop.len]).app (op ⦋0⦌) w))).toOrderHom 0 =
          1 := by
    intro h hh w
    let e : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (k₁ ×ₘ SSet.yonedaEquiv.symm w) ≫ h
    let m : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv e)
    have hm0 : m.toOrderHom 0 = 1 := by
      have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ e =
          SSet.stdSimplex.δ (0 : Fin 2) := by
        dsimp only [e]
        rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
          ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hh, hk₁]
      have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
          (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 0) hu
      rw [simplex1_map_comp_eval] at hcomp
      exact hcomp
    have hm1 : m.toOrderHom 1 =
        (SSet.stdSimplex.objEquiv
          (h.app (op ⦋0⦌) ((simplicialJoinInr K Δ[d.unop.len]).app (op ⦋0⦌) w))).toOrderHom 0 := by
      have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ e =
          SSet.yonedaEquiv.symm w ≫ simplicialJoinInr K Δ[d.unop.len] ≫ h := by
        dsimp only [e]
        rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
          ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
          (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 0) hu
      rw [simplex1_map_comp_eval] at hcomp
      have hrhs : SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫
            simplicialJoinInr K Δ[d.unop.len] ≫ h) =
          h.app (op ⦋0⦌) ((simplicialJoinInr K Δ[d.unop.len]).app (op ⦋0⦌) w) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [hrhs] at hcomp
      exact hcomp
    have hle : m.toOrderHom 0 ≤ m.toOrderHom 1 := m.toOrderHom.monotone (by decide)
    rw [hm0] at hle
    exact hm1.symm.trans (le_antisymm (Fin.le_last _) hle)
  apply hom_ext_simplex1
  intro v
  rcases simplicialJoin_vertex_mem_range K Δ[d.unop.len] v with ⟨u, rfl⟩ | ⟨w, rfl⟩
  · have h1 := congrArg (fun t : K ⟶ Δ[1] ↦ t.app (op ⦋0⦌) u) hf
    have h2 := congrArg (fun t : K ⟶ Δ[1] ↦ t.app (op ⦋0⦌) u) hg
    exact h1.trans h2.symm
  · apply SSet.stdSimplex.objEquiv.injective
    ext j
    fin_cases j
    exact congrArg Fin.val ((hright f hf w).trans (hright g hg w).symm)

/-- The cone `coneMax1 : Δ[1] ⋆ Δ[0] ⟶ Δ[1]` sending `0 ↦ 0, 1 ↦ 1, ∞ ↦ 1`. -/
private noncomputable def coneMax1 : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  (simplicialJoinStdIso 1 0).hom ≫ SSet.stdSimplex.σ 1

private theorem coneMax1_inl :
    simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ coneMax1 = 𝟙 Δ[1] := by
  dsimp only [coneMax1]
  rw [← Category.assoc, simplicialJoinStdIso_inl]
  change SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
      SSet.stdSimplex.map (SimplexCategory.σ 1) = 𝟙 Δ[1]
  rw [← SSet.stdSimplex.map_comp]
  conv_rhs => rw [← SSet.stdSimplex.map_id]
  congr 1
  ext j
  fin_cases j <;> rfl

/-- The cone `coneMax1 : Δ[1] ⋆ Δ[0] ⟶ Δ[1]` is a `p`-colimit diagram for `p : Δ[1] ⟶ Δ[0]`. -/
private theorem isRelativeColimit_coneMax1 :
    trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0])
        coneMax1 (stdSimplex.isTerminalObj₀.from Δ[1])) := by
  have hEx1 : ∀ d : SimplexCategoryᵒᵖ,
      ∃ f : simplicialJoin (Δ[1] : SSet.{u}) Δ[d.unop.len] ⟶ Δ[1],
        simplicialJoinInl Δ[1] Δ[d.unop.len] ≫ f = 𝟙 Δ[1] := by
    intro d
    refine ⟨simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ stdSimplex.isTerminalObj₀.from _) ≫ coneMax1,
      ?_⟩
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, coneMax1_inl]
  have hEx2 : ∀ d : SimplexCategoryᵒᵖ,
      ∃ f : simplicialJoin (simplicialJoin (Δ[1] : SSet.{u}) Δ[0]) Δ[d.unop.len] ⟶ Δ[1],
        simplicialJoinInl (simplicialJoin Δ[1] Δ[0]) Δ[d.unop.len] ≫ f = coneMax1 := by
    intro d
    obtain ⟨f1, hf1⟩ := hEx1 d
    refine ⟨simplicialJoinBifunctor.map (coneMax1 ×ₘ 𝟙 Δ[d.unop.len]) ≫ f1, ?_⟩
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hf1, Category.comp_id]
  have hL : ∀ d : SimplexCategoryᵒᵖ,
      Nonempty ((simplicialUndercategory (coneMax1.{u})).obj d) ∧
        Subsingleton ((simplicialUndercategory (coneMax1.{u})).obj d) := fun d ↦
    unique_undercategory_simplex1_of_top coneMax1
      (SSet.stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInl Δ[1] Δ[0])
      (by rw [Category.assoc, coneMax1_inl, Category.comp_id]) d (hEx2 d)
  have hK : ∀ d : SimplexCategoryᵒᵖ,
      Nonempty ((simplicialUndercategory
        (simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ coneMax1)).obj d) ∧
      Subsingleton ((simplicialUndercategory
        (simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ coneMax1)).obj d) := by
    rw [coneMax1_inl]
    intro d
    exact unique_undercategory_simplex1_of_top (𝟙 Δ[1]) (SSet.stdSimplex.δ (0 : Fin 2))
      (Category.comp_id _) d (hEx1 d)
  exact trivialKanFibrations_relativeComparison_toPoint_of_unique
    (simplicialJoinInl Δ[1] Δ[0]) coneMax1 hL hK

/-- The vertex inclusion `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]` (picking the terminal vertex `1`) is
cofinal. -/
private theorem isCofinal_delta0 : IsCofinal (SSet.stdSimplex.δ (0 : Fin 2) :
    (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hInr : IsCofinal (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) :=
    isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point Δ[0]))
  have hEq : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) := by
    rw [simplicialJoinStdIso_inr]
    change SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    congr 1
    ext j
    fin_cases j
    rfl
  rw [← hEq]
  exact (isCofinal_comp_iff hInr (simplicialJoinStdIso 0 0).hom).2 (isCofinal_of_isIso _)

/-- **Positive witness for HTT Proposition 4.3.1.7**: restricting `coneMax1 : Δ[1] ⋆ Δ[0] ⟶ Δ[1]`
along the cofinal vertex `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]` yields a `p`-colimit diagram for
`p : Δ[1] ⟶ Δ[0]`. -/
example :
    trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
        (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          coneMax1)
        (stdSimplex.isTerminalObj₀.from Δ[1])) := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
    (MarkedSSet.isCartesianFibration_toPoint Δ[1]).1
  exact (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
    (stdSimplex.isTerminalObj₀.from Δ[1]) isCofinal_delta0 coneMax1).1 isRelativeColimit_coneMax1

/-- **Positive witness for HTT Proposition 4.3.1.8**: for the coCartesian fibration
`p : Δ[1] ⟶ Δ[0]` and cofinal `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]`, lifting the relative colimit of
`stdSimplex.δ 0 ≫ 𝟙 Δ[1]` produces a relative colimit of `𝟙 Δ[1]`. -/
example :
    let p : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
    let q' : simplicialJoin (Δ[1] : SSet.{u}) Δ[0] ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    ∃ qBar : simplicialJoin (Δ[1] : SSet.{u}) Δ[0] ⟶ Δ[1],
      simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] ≫ qBar = 𝟙 Δ[1] ∧
      qBar ≫ p = q' ∧
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl Δ[1] Δ[0]) qBar p) := by
  intro p q'
  have hp : IsCocartesianFibration p := isCocartesianFibration_toPoint Δ[1]
  have : InnerFibration p := (MarkedSSet.isCartesianFibration_toPoint Δ[1]).1
  have hr : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
        (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          coneMax1) p) :=
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      p isCofinal_delta0 coneMax1).1 isRelativeColimit_coneMax1
  refine exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
    p hp isCofinal_delta0 (𝟙 Δ[1]) q' (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine ⟨simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫ coneMax1, ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _, hr⟩
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneMax1_inl]

/-! ### Negative control 1: HTT Proposition 4.3.1.8 fails without `IsCofinal i` -/

/-- The discrete two-object ∞-category `nerve (Discrete (ULift Bool))`. -/
private abbrev BoolCat : SSet.{u} := nerve (Discrete (ULift.{u} Bool))

/-- Vertex of `BoolCat` corresponding to `b : Bool`. -/
private noncomputable def boolPt (b : Bool) : (Δ[0] : SSet.{u}) ⟶ BoolCat.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (Discrete.mk (ULift.up b)) : BoolCat.{u} _⦋0⦌)

private theorem yonedaEquiv_boolPt (b : Bool) :
    (SSet.yonedaEquiv (boolPt.{u} b) :
      ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0 = Discrete.mk (ULift.up b) :=
  congrArg (fun x : BoolCat.{u} _⦋0⦌ ↦
      (x : ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0)
    (SSet.yonedaEquiv.apply_symm_apply
      (ComposableArrows.mk₀ (Discrete.mk (ULift.up b)) : BoolCat.{u} _⦋0⦌))

/-- Evaluating `SSet.stdSimplex.map φ ≫ e` on `0` for `e : Δ[n] ⟶ BoolCat`. -/
private theorem boolCat_map_comp_eval {n : ℕ} (φ : ⦋0⦌ ⟶ ⦋n⦌)
    (e : (Δ[n] : SSet.{u}) ⟶ BoolCat.{u}) :
    (SSet.yonedaEquiv (SSet.stdSimplex.map φ ≫ e) :
      ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0 =
      (SSet.yonedaEquiv e :
        ComposableArrows (Discrete (ULift.{u} Bool)) n).obj (φ.toOrderHom 0) := by
  have h1 : SSet.yonedaEquiv (SSet.stdSimplex.map φ ≫ e) =
      BoolCat.{u}.map φ.op (SSet.yonedaEquiv e) := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (fun k ↦ k (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) (e.naturality φ.op)
  rw [h1]
  rfl

/-- Two morphisms `f, g : X ⟶ BoolCat` are equal once they agree on all `0`-simplices. -/
private theorem hom_ext_boolCat {X : SSet.{u}} {f g : X ⟶ BoolCat.{u}}
    (h : ∀ v : X _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  have hnat_f : (f.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op s) :
      ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0 =
      (f.app d s : ComposableArrows (Discrete (ULift.{u} Bool)) d.unop.len).obj j :=
    congrArg (fun a : ComposableArrows (Discrete (ULift.{u} Bool)) 0 ↦ a.obj 0)
      (congrArg (fun k ↦ k s) (f.naturality (SimplexCategory.const ⦋0⦌ d.unop j).op))
  have hnat_g : (g.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op s) :
      ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0 =
      (g.app d s : ComposableArrows (Discrete (ULift.{u} Bool)) d.unop.len).obj j :=
    congrArg (fun a : ComposableArrows (Discrete (ULift.{u} Bool)) 0 ↦ a.obj 0)
      (congrArg (fun k ↦ k s) (g.naturality (SimplexCategory.const ⦋0⦌ d.unop j).op))
  have hv := congrArg (fun a : ComposableArrows (Discrete (ULift.{u} Bool)) 0 ↦ a.obj 0)
    (h (X.map (SimplexCategory.const ⦋0⦌ d.unop j).op s))
  exact hnat_f.symm.trans (hv.trans hnat_g)

/-- For any nonempty `K` and constant diagram `r : K ⟶ BoolCat` at `b`, every extension
`K ⋆ Δ[n] ⟶ BoolCat` is constant at `b`, so `BoolCat_{r/}` has a unique `n`-simplex. -/
private theorem unique_undercategory_boolConst {K : SSet.{u}} (k₀ : (Δ[0] : SSet.{u}) ⟶ K)
    (b : Bool) (d : SimplexCategoryᵒᵖ) :
    Nonempty ((simplicialUndercategory (stdSimplex.isTerminalObj₀.from K ≫ boolPt b)).obj d) ∧
      Subsingleton
        ((simplicialUndercategory (stdSimplex.isTerminalObj₀.from K ≫ boolPt b)).obj d) := by
  let r : K ⟶ BoolCat.{u} := stdSimplex.isTerminalObj₀.from K ≫ boolPt b
  let c : simplicialJoin K (Δ[d.unop.len] : SSet.{u}) ⟶ BoolCat.{u} :=
    stdSimplex.isTerminalObj₀.from _ ≫ boolPt b
  have hc : simplicialJoinInl K Δ[d.unop.len] ≫ c = r := by
    dsimp only [c, r]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinInl _ _ ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)]
  refine ⟨⟨SSet.yonedaEquiv
      ((simplicialUndercategoryHomEquiv r Δ[d.unop.len]).symm ⟨c, hc⟩)⟩, ⟨fun x y ↦ ?_⟩⟩
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv r Δ[d.unop.len]).injective
  apply Subtype.ext
  let f := (simplicialUndercategoryHomEquiv r Δ[d.unop.len] (SSet.yonedaEquiv.symm x)).val
  let g := (simplicialUndercategoryHomEquiv r Δ[d.unop.len] (SSet.yonedaEquiv.symm y)).val
  have hf : simplicialJoinInl K Δ[d.unop.len] ≫ f = r :=
    (simplicialUndercategoryHomEquiv r Δ[d.unop.len] (SSet.yonedaEquiv.symm x)).property
  have hg : simplicialJoinInl K Δ[d.unop.len] ≫ g = r :=
    (simplicialUndercategoryHomEquiv r Δ[d.unop.len] (SSet.yonedaEquiv.symm y)).property
  change f = g
  have hright : ∀ (h : simplicialJoin K (Δ[d.unop.len] : SSet.{u}) ⟶ BoolCat.{u}),
      simplicialJoinInl K Δ[d.unop.len] ≫ h = r →
      ∀ w : (Δ[d.unop.len] : SSet.{u}) _⦋0⦌,
        (h.app (op ⦋0⦌) ((simplicialJoinInr K Δ[d.unop.len]).app (op ⦋0⦌) w) :
          ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0 = Discrete.mk (ULift.up b) := by
    intro h hh w
    let e : (Δ[1] : SSet.{u}) ⟶ BoolCat.{u} :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (k₀ ×ₘ SSet.yonedaEquiv.symm w) ≫ h
    let E : ComposableArrows (Discrete (ULift.{u} Bool)) 1 := SSet.yonedaEquiv e
    have h0 : E.obj 0 = Discrete.mk (ULift.up b) := by
      have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ e = boolPt b := by
        dsimp only [e]
        rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
          ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hh]
        dsimp only [r]
        rw [← Category.assoc,
          stdSimplex.isTerminalObj₀.hom_ext (k₀ ≫ stdSimplex.isTerminalObj₀.from K) (𝟙 _),
          Category.id_comp]
      have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ BoolCat.{u} ↦
          (SSet.yonedaEquiv u : ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0) hu
      rw [boolCat_map_comp_eval] at hcomp
      exact hcomp.trans (yonedaEquiv_boolPt b)
    have h1 : E.obj 1 =
        (h.app (op ⦋0⦌) ((simplicialJoinInr K Δ[d.unop.len]).app (op ⦋0⦌) w) :
          ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0 := by
      have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ e =
          SSet.yonedaEquiv.symm w ≫ simplicialJoinInr K Δ[d.unop.len] ≫ h := by
        dsimp only [e]
        rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
          ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
      have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ BoolCat.{u} ↦
          (SSet.yonedaEquiv u : ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0) hu
      rw [boolCat_map_comp_eval] at hcomp
      have hrhs : SSet.yonedaEquiv (SSet.yonedaEquiv.symm w ≫
            simplicialJoinInr K Δ[d.unop.len] ≫ h) =
          h.app (op ⦋0⦌) ((simplicialJoinInr K Δ[d.unop.len]).app (op ⦋0⦌) w) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      rw [hrhs] at hcomp
      exact hcomp
    have hhom : E.obj 0 ⟶ E.obj 1 := E.map' 0 1 (by decide)
    exact h1.symm.trans ((Discrete.ext (Discrete.eq_of_hom hhom)).symm.trans h0)
  apply hom_ext_boolCat
  intro v
  rcases simplicialJoin_vertex_mem_range K Δ[d.unop.len] v with ⟨u, rfl⟩ | ⟨w, rfl⟩
  · have h1 := congrArg (fun t : K ⟶ BoolCat.{u} ↦ t.app (op ⦋0⦌) u) hf
    have h2 := congrArg (fun t : K ⟶ BoolCat.{u} ↦ t.app (op ⦋0⦌) u) hg
    exact h1.trans h2.symm
  · refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases j
    exact (hright f hf w).trans (hright g hg w).symm

/-- **Negative control for HTT Proposition 4.3.1.8**: dropping `IsCofinal i` breaks the theorem.
For the coCartesian fibration `p : BoolCat ⟶ Δ[0]` and the non-cofinal inclusion
`i = boolPt false : Δ[0] ⟶ BoolCat`, `i ≫ 𝟙 BoolCat` admits a `p`-colimit diagram lifting
`(i ⋆ 𝟙 Δ[0]) ≫ q'`, yet `𝟙 BoolCat` admits no cone extending it at all (so no `p`-colimit
diagram lifting `q'`). -/
theorem prop_4_3_1_8_fails_without_isCofinal :
    let p : BoolCat.{u} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from BoolCat
    let i : (Δ[0] : SSet.{u}) ⟶ BoolCat := boolPt false
    let q : BoolCat.{u} ⟶ BoolCat := 𝟙 BoolCat
    let q' : simplicialJoin BoolCat.{u} Δ[0] ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
    IsCocartesianFibration p ∧
    (∃ r : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ BoolCat,
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r = i ≫ q ∧
      r ≫ p = simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q' ∧
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl Δ[0] Δ[0]) r p)) ∧
    ¬ ∃ qBar : simplicialJoin BoolCat.{u} Δ[0] ⟶ BoolCat,
      simplicialJoinInl BoolCat Δ[0] ≫ qBar = q ∧
      qBar ≫ p = q' ∧
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl BoolCat Δ[0]) qBar p) := by
  intro p i q q'
  refine ⟨isCocartesianFibration_toPoint BoolCat, ?_, ?_⟩
  · let r : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ BoolCat :=
      stdSimplex.isTerminalObj₀.from _ ≫ boolPt false
    have hr_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r = i ≫ q := by
      dsimp only [r, i, q]
      rw [Category.comp_id, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext
          (simplicialJoinInl _ _ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        Category.id_comp]
    refine ⟨r, hr_inl, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩
    have hK_eq : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r =
        stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ boolPt false := by
      rw [hr_inl, Category.comp_id,
        stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        Category.id_comp]
    have hK : ∀ d : SimplexCategoryᵒᵖ,
        Nonempty ((simplicialUndercategory
          (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r)).obj d) ∧
        Subsingleton ((simplicialUndercategory
          (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r)).obj d) := by
      rw [hK_eq]
      exact unique_undercategory_boolConst (𝟙 Δ[0]) false
    exact trivialKanFibrations_relativeComparison_toPoint_of_unique
      (simplicialJoinInl Δ[0] Δ[0]) r
      (unique_undercategory_boolConst (simplicialJoinInl Δ[0] Δ[0]) false) hK
  · rintro ⟨qBar, hqBar_inl, -, -⟩
    have edge_eq : ∀ b : Bool,
        Discrete.mk (ULift.up.{u} b) =
          (SSet.yonedaEquiv (simplicialJoinInr BoolCat (Δ[0] : SSet.{u}) ≫ qBar) :
            ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0 := by
      intro b
      let e : (Δ[1] : SSet.{u}) ⟶ BoolCat :=
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (boolPt b ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar
      let E : ComposableArrows (Discrete (ULift.{u} Bool)) 1 := SSet.yonedaEquiv e
      have h0 : E.obj 0 = Discrete.mk (ULift.up b) := by
        have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ e = boolPt b := by
          dsimp only [e]
          rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
            ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hqBar_inl,
            Category.comp_id]
        have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ BoolCat.{u} ↦
            (SSet.yonedaEquiv u : ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0) hu
        rw [boolCat_map_comp_eval] at hcomp
        exact hcomp.trans (yonedaEquiv_boolPt b)
      have h1 : E.obj 1 =
          (SSet.yonedaEquiv (simplicialJoinInr BoolCat (Δ[0] : SSet.{u}) ≫ qBar) :
            ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0 := by
        have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ e =
            simplicialJoinInr BoolCat (Δ[0] : SSet.{u}) ≫ qBar := by
          dsimp only [e]
          rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
            ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
        have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ BoolCat.{u} ↦
            (SSet.yonedaEquiv u : ComposableArrows (Discrete (ULift.{u} Bool)) 0).obj 0) hu
        rw [boolCat_map_comp_eval] at hcomp
        exact hcomp
      have hhom : E.obj 0 ⟶ E.obj 1 := E.map' 0 1 (by decide)
      exact h0.symm.trans ((Discrete.ext (Discrete.eq_of_hom hhom)).trans h1)
    have hft : Discrete.mk (ULift.up.{u} false) = Discrete.mk (ULift.up.{u} true) :=
      (edge_eq false).trans (edge_eq true).symm
    exact Bool.false_ne_true (congrArg (fun x ↦ x.as.down) hft)

/-! ### Negative control 2: HTT Proposition 4.3.1.7 fails without `IsCofinal i` -/

/-- **Negative control for HTT Proposition 4.3.1.7**: dropping `IsCofinal i` breaks the theorem.
For `p : Δ[1] ⟶ Δ[0]`, the non-cofinal inclusion `i = stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]` (at vertex
`0`), and `q = coneMax1 : Δ[1] ⋆ Δ[0] ⟶ Δ[1]` (`0 ↦ 0, 1 ↦ 1, ∞ ↦ 1`), `q` is a `p`-colimit
diagram, whereas `(i ⋆ 𝟙 Δ[0]) ≫ q` (the edge `0 → 1`) is not. -/
theorem prop_4_3_1_7_fails_without_isCofinal :
    let p : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[1]
    let i : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)
    trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0])
        coneMax1 p) ∧
    ¬ trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
        (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneMax1) p) := by
  intro p i
  refine ⟨isRelativeColimit_coneMax1, fun hTriv ↦ ?_⟩
  let r : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
    simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneMax1
  let inl0 := simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]
  have hr_inl : inl0 ≫ r = i := by
    dsimp only [inl0, r]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneMax1_inl,
      Category.comp_id]
  let c0 : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] :=
    stdSimplex.isTerminalObj₀.from _ ≫ i
  have hc0 : inl0 ≫ c0 = inl0 ≫ r := by
    rw [hr_inl]
    dsimp only [inl0, c0]
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (simplicialJoinInl _ _ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  let u0 : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (inl0 ≫ r) :=
    (simplicialUndercategoryHomEquiv (inl0 ≫ r) Δ[0]).symm ⟨c0, hc0⟩
  let v0 : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (r ≫ p) :=
    (simplicialUndercategoryHomEquiv (r ≫ p) Δ[0]).symm
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have huv : u0 ≫ simplicialUndercategoryChange (r := inl0 ≫ r ≫ p) (inl0 ≫ r) (𝟙 Δ[0]) p
      (by simp) =
      v0 ≫ simplicialUndercategoryChange (r := inl0 ≫ r ≫ p) (r ≫ p) inl0 (𝟙 Δ[0])
        (by simp) := by
    apply (simplicialUndercategoryHomEquiv (inl0 ≫ r ≫ p) Δ[0]).injective
    apply Subtype.ext
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let y0 : (Δ[0] : SSet.{u}) ⟶ pullback
      (simplicialUndercategoryChange (r := inl0 ≫ r ≫ p) (inl0 ≫ r) (𝟙 Δ[0]) p (by simp))
      (simplicialUndercategoryChange (r := inl0 ≫ r ≫ p) (r ≫ p) inl0 (𝟙 Δ[0]) (by simp)) :=
    pullback.lift u0 v0 huv
  have hLift : HasLiftingProperty (SSet.boundary (0 : ℕ)).ι
      (simplicialUndercategoryRelativeComparison inl0 r p) :=
    hTriv _ (MorphismProperty.ofHoms.mk 0)
  have hbot : (SSet.boundary (0 : ℕ) : Subcomplex (Δ[0] : SSet.{u})) = ⊥ := SSet.boundary_zero
  let emptyMap : (SSet.boundary (0 : ℕ) : SSet.{u}) ⟶ simplicialUndercategory r :=
    (eqToIso (congrArg Subcomplex.toSSet hbot)).hom ≫
      (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).to _
  have sq : CommSq emptyMap (SSet.boundary (0 : ℕ)).ι
      (simplicialUndercategoryRelativeComparison inl0 r p) y0 := by
    refine ⟨?_⟩
    apply (cancel_epi (eqToIso (congrArg Subcomplex.toSSet hbot)).inv).1
    exact (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).hom_ext _ _
  let x0 : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory r := sq.lift
  have hx0_u : x0 ≫ simplicialUndercategoryChange (r := inl0 ≫ r) r inl0 (𝟙 Δ[1])
      (by simp) = u0 := by
    calc x0 ≫ simplicialUndercategoryChange (r := inl0 ≫ r) r inl0 (𝟙 Δ[1]) (by simp)
        = x0 ≫ simplicialUndercategoryRelativeComparison inl0 r p ≫ pullback.fst _ _ := by
            rw [simplicialUndercategoryRelativeComparison_fst]
      _ = (x0 ≫ simplicialUndercategoryRelativeComparison inl0 r p) ≫ pullback.fst _ _ :=
            (Category.assoc _ _ _).symm
      _ = y0 ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst _ _) sq.fac_right
      _ = u0 := pullback.lift_fst _ _ _
  let F : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] ⟶ Δ[1] :=
    (simplicialUndercategoryHomEquiv r Δ[0] x0).val
  have hF_inl : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] ≫ F = r :=
    (simplicialUndercategoryHomEquiv r Δ[0] x0).property
  have hF_c0 : simplicialJoinBifunctor.map (inl0 ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ F = c0 := by
    have h := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (inl0 ≫ r) Δ[0] z).val) hx0_u
    rw [simplicialUndercategoryHomEquiv_change, Category.comp_id] at h
    dsimp only [u0] at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  -- Evaluate `F` on the single edge from the apex of `r` (vertex `1`) to the apex of `c0`
  -- (vertex `0`), obtaining an impossible edge `1 → 0` in `Δ[1]`.
  let e : (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ×ₘ 𝟙 Δ[0]) ≫ F
  let m : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv e)
  have hm0 : m.toOrderHom 0 = 1 := by
    have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ e =
        SSet.stdSimplex.δ (0 : Fin 2) := by
      dsimp only [e]
      rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hF_inl]
      dsimp only [r, coneMax1]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
        ← Category.assoc, simplicialJoinStdIso_inr]
      change SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
          SSet.stdSimplex.map (SimplexCategory.σ 1) =
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
      rw [← SSet.stdSimplex.map_comp]
      congr 1
      ext j
      fin_cases j
      rfl
    have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 0) hu
    rw [simplex1_map_comp_eval] at hcomp
    exact hcomp
  have hm1 : m.toOrderHom 1 = 0 := by
    have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ e = i := by
      dsimp only [e]
      rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      have h3 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map (inl0 ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] := by
        rw [simplicialJoinInr_naturality, Category.id_comp]
      rw [← h3, Category.assoc, hF_c0]
      dsimp only [c0]
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (simplicialJoinInr _ _ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
    have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 0) hu
    rw [simplex1_map_comp_eval] at hcomp
    exact hcomp
  have hle : m.toOrderHom 0 ≤ m.toOrderHom 1 := m.toOrderHom.monotone (by decide)
  rw [hm0, hm1] at hle
  exact absurd hle (by decide)

/-! ### Nonterminal-base cofinal relative-colimit invariance (HTT Proposition 4.3.1.7) -/

section NonterminalBase

/-- Nonterminal base quasicategory `Δ[1]` for the moving-base verification of
HTT Proposition 4.3.1.7. -/
private abbrev movingI : SSet.{u} := Δ[1]

/-- `movingI = Δ[1]` is nonterminal in `SSet`: its endpoint inclusions `δ 0` and `δ 1` from
`Δ[0]` are distinct. -/
private theorem not_nonempty_isTerminal_movingI :
    ¬ Nonempty (IsTerminal (movingI.{u})) := by
  rintro ⟨hT⟩
  have h01 : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ movingI) =
      SSet.stdSimplex.δ (1 : Fin 2) :=
    hT.hom_ext _ _
  have heval := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 0) h01
  exact absurd heval (by decide)

/-- The proper cofinal vertex inclusion `δ 0 : Δ[0] ⟶ Δ[1]` (picking vertex `1`). -/
private abbrev movingIota : (Δ[0] : SSet.{u}) ⟶ movingI :=
  SSet.stdSimplex.δ (0 : Fin 2)

/-- `movingIota` is a monomorphism. -/
private theorem mono_movingIota : Mono (movingIota.{u}) :=
  ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- `movingIota` is non-surjective on `0`-simplices (missing vertex `0` of `Δ[1]`), confirming
that `Δ[0] ↪ Δ[1]` is a genuine proper subshape. -/
private theorem not_surjective_movingIota_zero :
    ¬ Function.Surjective ((movingIota.{u}).app (op ⦋0⦌)) := by
  intro hsurj
  obtain ⟨v, hv⟩ := hsurj (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) :
    (Δ[0] : SSet.{u}) ⟶ movingI))
  have hv_eq : SSet.yonedaEquiv.symm v = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have happ : (movingIota.{u}).app (op ⦋0⦌) v = SSet.yonedaEquiv (movingIota.{u}) := by
    have hcomp : SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ movingIota.{u}) =
        (movingIota.{u}).app (op ⦋0⦌) v := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [← hcomp, hv_eq, Category.id_comp]
  have h10 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦
    (SSet.stdSimplex.objEquiv x).toOrderHom 0) (happ.symm.trans hv)
  exact absurd h10 (by decide)

/-- `movingIota` is not an isomorphism. -/
private theorem not_isIso_movingIota : ¬ IsIso (movingIota.{u}) := by
  intro hIso
  have hApp : IsIso ((movingIota.{u}).app (op ⦋0⦌)) := inferInstance
  exact not_surjective_movingIota_zero ((isIso_iff_bijective _).1 hApp).2

/-- Projection `fst : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` onto the first factor, serving as a nontrivial inner
fibration over the nonterminal base `movingI = Δ[1]`. -/
private noncomputable abbrev movingP : movingI.{u} ⊗ movingI.{u} ⟶ movingI.{u} :=
  CartesianMonoidalCategory.fst movingI movingI

/-- `movingP = fst Δ[1] Δ[1]` is the pullback of `Δ[1] ⟶ Δ[0]` along `Δ[1] ⟶ Δ[0]`. -/
private theorem isPullback_snd_movingP :
    IsPullback (CartesianMonoidalCategory.snd movingI.{u} movingI.{u}) movingP
      (stdSimplex.isTerminalObj₀.from movingI) (stdSimplex.isTerminalObj₀.from movingI) :=
  (IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct movingI movingI)
    stdSimplex.isTerminalObj₀).flip

/-- Diagonal moving-base cone `Δ[1] ⋆ Δ[0] ⟶ Δ[1] ⊗ Δ[1]` lifting `coneMax1` on both factors. -/
private noncomputable def movingQ :
    simplicialJoin (movingI.{u}) (Δ[0] : SSet.{u}) ⟶ movingI.{u} ⊗ movingI.{u} :=
  CartesianMonoidalCategory.lift coneMax1 coneMax1

/-- Cofinal restriction `(movingIota ⋆ 𝟙 Δ[0]) ≫ movingQ : Δ[0] ⋆ Δ[0] ⟶ Δ[1] ⊗ Δ[1]` of the
same cone `movingQ`. -/
private noncomputable def movingR :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ movingI.{u} ⊗ movingI.{u} :=
  simplicialJoinBifunctor.map (movingIota ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ movingQ

/-- Direct (4.3.1.7-free) verification that `movingP` is an inner fibration and `movingQ`
satisfies `IsRelativeColimitDiagram movingP movingQ`, obtained by base change from `coneMax1`. -/
private theorem innerFibration_movingP_and_isRelativeColimitDiagram_movingQ_direct :
    InnerFibration (movingP.{u}) ∧ IsRelativeColimitDiagram (movingP.{u}) (movingQ.{u}) := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (movingI.{u})) :=
    (MarkedSSet.isCartesianFibration_toPoint movingI).1
  have hq_snd : IsRelativeColimitDiagram (stdSimplex.isTerminalObj₀.from (movingI.{u}))
      (movingQ.{u} ≫ CartesianMonoidalCategory.snd movingI movingI) := by
    dsimp only [movingQ]
    rw [CartesianMonoidalCategory.lift_snd]
    exact isRelativeColimit_coneMax1
  exact innerFibration_and_isRelativeColimitDiagram_of_isPullback
    isPullback_snd_movingP movingQ hq_snd

/-- Direct (4.3.1.7-free) verification that the restricted cone `movingR` satisfies
`IsRelativeColimitDiagram movingP movingR`, obtained directly from vertex-`1` uniqueness on the
second factor and pullback stability without invoking `isCofinal_delta0`. -/
private theorem isRelativeColimitDiagram_movingR_direct :
    IsRelativeColimitDiagram (movingP.{u}) (movingR.{u}) := by
  have : InnerFibration (stdSimplex.isTerminalObj₀.from (movingI.{u})) :=
    (MarkedSSet.isCartesianFibration_toPoint movingI).1
  let r1 : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ movingI :=
    simplicialJoinBifunctor.map (movingIota ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneMax1
  have hr1_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r1 = movingIota := by
    dsimp only [r1]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneMax1_inl,
      Category.comp_id]
  have hExK : ∀ d : SimplexCategoryᵒᵖ,
      ∃ f : simplicialJoin (Δ[0] : SSet.{u}) Δ[d.unop.len] ⟶ movingI,
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[d.unop.len] ≫ f = movingIota := by
    intro d
    refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ movingIota, ?_⟩
    rw [← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext
        (simplicialJoinInl _ _ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      Category.id_comp]
  have hExL : ∀ d : SimplexCategoryᵒᵖ,
      ∃ f : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[d.unop.len] ⟶ movingI,
        simplicialJoinInl (simplicialJoin Δ[0] Δ[0]) Δ[d.unop.len] ≫ f = r1 := by
    intro d
    refine ⟨simplicialJoinBifunctor.map (r1 ×ₘ stdSimplex.isTerminalObj₀.from _) ≫ coneMax1, ?_⟩
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneMax1_inl,
      Category.comp_id]
  have hL : ∀ d : SimplexCategoryᵒᵖ,
      Nonempty ((simplicialUndercategory r1).obj d) ∧
        Subsingleton ((simplicialUndercategory r1).obj d) := fun d ↦
    unique_undercategory_simplex1_of_top r1 (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
      hr1_inl d (hExL d)
  have hK : ∀ d : SimplexCategoryᵒᵖ,
      Nonempty ((simplicialUndercategory
        (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r1)).obj d) ∧
      Subsingleton ((simplicialUndercategory
        (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ r1)).obj d) := by
    rw [hr1_inl]
    exact fun d ↦ unique_undercategory_simplex1_of_top movingIota (𝟙 (Δ[0] : SSet.{u}))
      (Category.id_comp _) d (hExK d)
  have hr1_colim : IsRelativeColimitDiagram (stdSimplex.isTerminalObj₀.from (movingI.{u})) r1 :=
    trivialKanFibrations_relativeComparison_toPoint_of_unique
      (simplicialJoinInl Δ[0] Δ[0]) r1 hL hK
  have hr_snd : IsRelativeColimitDiagram (stdSimplex.isTerminalObj₀.from (movingI.{u}))
      (movingR.{u} ≫ CartesianMonoidalCategory.snd movingI movingI) := by
    have heq : movingR.{u} ≫ CartesianMonoidalCategory.snd movingI movingI = r1 := by
      dsimp only [movingR, movingQ, r1]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
    rw [heq]
    exact hr1_colim
  exact (innerFibration_and_isRelativeColimitDiagram_of_isPullback
    isPullback_snd_movingP movingR hr_snd).2

/-- Second-factor cone `Δ[1] ⋆ Δ[0] ⟶ Δ[1]` sending `0 ↦ 0, 1 ↦ 0, ∞ ↦ 1`. -/
private noncomputable def coneZeroToOne :
    simplicialJoin (movingI.{u}) (Δ[0] : SSet.{u}) ⟶ movingI.{u} :=
  (simplicialJoinStdIso 1 0).hom ≫ SSet.stdSimplex.σ (0 : Fin 2)

private theorem coneZeroToOne_delta0_inl :
    (movingIota.{u} ≫ simplicialJoinInl movingI Δ[0]) ≫ coneZeroToOne =
      SSet.stdSimplex.δ (1 : Fin 2) := by
  dsimp only [movingIota, coneZeroToOne]
  rw [Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinStdIso_inl]
  change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
    SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
  rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
  congr 1
  ext j
  fin_cases j
  rfl

private theorem coneZeroToOne_inr :
    simplicialJoinInr (movingI.{u}) (Δ[0] : SSet.{u}) ≫ coneZeroToOne =
      SSet.stdSimplex.δ (0 : Fin 2) := by
  dsimp only [coneZeroToOne]
  rw [← Category.assoc, simplicialJoinStdIso_inr]
  change SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
    SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
  rw [← SSet.stdSimplex.map_comp]
  congr 1
  ext j
  fin_cases j
  rfl

/-- Non-colimit cone `Δ[1] ⋆ Δ[0] ⟶ Δ[1] ⊗ Δ[1]` over the same moving base cone `coneMax1` whose
fiber component sends `(0, 1, ∞) ↦ (0, 0, 1)`. -/
private noncomputable def movingNonColimQ :
    simplicialJoin (movingI.{u}) (Δ[0] : SSet.{u}) ⟶ movingI.{u} ⊗ movingI.{u} :=
  CartesianMonoidalCategory.lift coneMax1 coneZeroToOne

/-- Cofinal restriction `(movingIota ⋆ 𝟙 Δ[0]) ≫ movingNonColimQ` of `movingNonColimQ`. -/
private noncomputable def movingNonColimR :
    simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ movingI.{u} ⊗ movingI.{u} :=
  simplicialJoinBifunctor.map (movingIota ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ movingNonColimQ

/-- `movingNonColimR` fails `IsRelativeColimitDiagram movingP`: its apex is `(1, 1)`, which admits
no edge over `1` to the competing cone at `(1, 0)`. -/
private theorem not_isRelativeColimitDiagram_movingNonColimR :
    ¬ IsRelativeColimitDiagram (movingP.{u}) (movingNonColimR.{u}) := by
  intro hTriv
  let inl0 := simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]
  let rBase : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ movingI :=
    simplicialJoinBifunctor.map (movingIota ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneMax1
  have hrBase_inl : inl0 ≫ rBase = movingIota := by
    dsimp only [inl0, rBase]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneMax1_inl,
      Category.comp_id]
  have hR_fst : movingNonColimR.{u} ≫ movingP = rBase := by
    dsimp only [movingNonColimR, movingNonColimQ, movingP, rBase]
    rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
  have hR_snd_inl : inl0 ≫ movingNonColimR.{u} ≫
      CartesianMonoidalCategory.snd movingI movingI = SSet.stdSimplex.δ (1 : Fin 2) := by
    dsimp only [inl0, movingNonColimR, movingNonColimQ]
    rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
      simplicialJoinInl_naturality, coneZeroToOne_delta0_inl]
  let c0 : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ movingI ⊗ movingI :=
    CartesianMonoidalCategory.lift rBase
      (stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.δ (1 : Fin 2))
  have hc0 : inl0 ≫ c0 = inl0 ≫ movingNonColimR := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [c0]
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc, hR_fst]
    · dsimp only [c0]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc, hR_snd_inl,
        ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext
          (inl0 ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        Category.id_comp]
  let b0 : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] ⟶ movingI :=
    simplicialJoinBifunctor.map (rBase ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneMax1
  have hb0 : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] ≫ b0 =
      movingNonColimR ≫ movingP := by
    dsimp only [b0]
    rw [hR_fst, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc, coneMax1_inl,
      Category.comp_id]
  let u0 : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (inl0 ≫ movingNonColimR) :=
    (simplicialUndercategoryHomEquiv (inl0 ≫ movingNonColimR) Δ[0]).symm ⟨c0, hc0⟩
  let v0 : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (movingNonColimR ≫ movingP) :=
    (simplicialUndercategoryHomEquiv (movingNonColimR ≫ movingP) Δ[0]).symm ⟨b0, hb0⟩
  have huv : u0 ≫ simplicialUndercategoryChange (r := inl0 ≫ movingNonColimR ≫ movingP)
      (inl0 ≫ movingNonColimR) (𝟙 Δ[0]) movingP (by simp) =
      v0 ≫ simplicialUndercategoryChange (r := inl0 ≫ movingNonColimR ≫ movingP)
        (movingNonColimR ≫ movingP) inl0 (𝟙 movingI) (by simp) := by
    apply (simplicialUndercategoryHomEquiv (inl0 ≫ movingNonColimR ≫ movingP) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change]
    dsimp only [u0, v0]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
        𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) := by
      rw [← prod_id, CategoryTheory.Functor.map_id]
    rw [hid, Category.id_comp]
    dsimp only [c0, movingP, b0]
    rw [CartesianMonoidalCategory.lift_fst, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      prod_comp, Category.comp_id, hrBase_inl]
  let y0 : (Δ[0] : SSet.{u}) ⟶ pullback
      (simplicialUndercategoryChange (r := inl0 ≫ movingNonColimR ≫ movingP)
        (inl0 ≫ movingNonColimR) (𝟙 Δ[0]) movingP (by simp))
      (simplicialUndercategoryChange (r := inl0 ≫ movingNonColimR ≫ movingP)
        (movingNonColimR ≫ movingP) inl0 (𝟙 movingI) (by simp)) :=
    pullback.lift u0 v0 huv
  have hLift : HasLiftingProperty (SSet.boundary (0 : ℕ)).ι
      (simplicialUndercategoryRelativeComparison inl0 movingNonColimR movingP) :=
    hTriv _ (MorphismProperty.ofHoms.mk 0)
  have hbot : (SSet.boundary (0 : ℕ) : Subcomplex (Δ[0] : SSet.{u})) = ⊥ := SSet.boundary_zero
  let emptyMap : (SSet.boundary (0 : ℕ) : SSet.{u}) ⟶ simplicialUndercategory movingNonColimR :=
    (eqToIso (congrArg Subcomplex.toSSet hbot)).hom ≫
      (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).to _
  have sq : CommSq emptyMap (SSet.boundary (0 : ℕ)).ι
      (simplicialUndercategoryRelativeComparison inl0 movingNonColimR movingP) y0 := by
    refine ⟨?_⟩
    apply (cancel_epi (eqToIso (congrArg Subcomplex.toSSet hbot)).inv).1
    exact (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).hom_ext _ _
  let x0 : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory movingNonColimR := sq.lift
  have hx0_u : x0 ≫ simplicialUndercategoryChange (r := inl0 ≫ movingNonColimR)
      movingNonColimR inl0 (𝟙 (movingI ⊗ movingI)) (by simp) = u0 := by
    calc x0 ≫ simplicialUndercategoryChange (r := inl0 ≫ movingNonColimR)
          movingNonColimR inl0 (𝟙 (movingI ⊗ movingI)) (by simp)
        = x0 ≫ simplicialUndercategoryRelativeComparison inl0 movingNonColimR movingP ≫
            pullback.fst _ _ := by
            rw [simplicialUndercategoryRelativeComparison_fst]
      _ = (x0 ≫ simplicialUndercategoryRelativeComparison inl0 movingNonColimR movingP) ≫
            pullback.fst _ _ := (Category.assoc _ _ _).symm
      _ = y0 ≫ pullback.fst _ _ := congrArg (· ≫ pullback.fst _ _) sq.fac_right
      _ = u0 := pullback.lift_fst _ _ _
  let F : simplicialJoin (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] ⟶ movingI ⊗ movingI :=
    (simplicialUndercategoryHomEquiv movingNonColimR Δ[0] x0).val
  have hF_inl : simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] ≫ F =
      movingNonColimR :=
    (simplicialUndercategoryHomEquiv movingNonColimR Δ[0] x0).property
  have hF_c0 : simplicialJoinBifunctor.map (inl0 ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ F = c0 := by
    have h := congrArg
      (fun z ↦ (simplicialUndercategoryHomEquiv (inl0 ≫ movingNonColimR) Δ[0] z).val) hx0_u
    rw [simplicialUndercategoryHomEquiv_change, Category.comp_id] at h
    dsimp only [u0] at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  let e : (Δ[1] : SSet.{u}) ⟶ movingI :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ×ₘ 𝟙 Δ[0]) ≫
      F ≫ CartesianMonoidalCategory.snd movingI movingI
  let m : ⦋1⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv e)
  have hm0 : m.toOrderHom 0 = 1 := by
    have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) ≫ e =
        SSet.stdSimplex.δ (0 : Fin 2) := by
      dsimp only [e]
      rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInl _ _), hF_inl]
      dsimp only [movingNonColimR, movingNonColimQ]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        simplicialJoinInr_naturality, Category.id_comp, coneZeroToOne_inr]
    have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 0) hu
    rw [simplex1_map_comp_eval] at hcomp
    exact hcomp
  have hm1 : m.toOrderHom 1 = 0 := by
    have hu : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) ≫ e =
        SSet.stdSimplex.δ (1 : Fin 2) := by
      dsimp only [e]
      rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      have h3 : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
          simplicialJoinBifunctor.map (inl0 ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
          simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) Δ[0] := by
        rw [simplicialJoinInr_naturality, Category.id_comp]
      rw [← h3, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _), hF_c0]
      dsimp only [c0]
      rw [CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext
          (simplicialJoinInr _ _ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        Category.id_comp]
    have hcomp := congrArg (fun u : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
      (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv u)).toOrderHom 0) hu
    rw [simplex1_map_comp_eval] at hcomp
    exact hcomp
  have hle : m.toOrderHom 0 ≤ m.toOrderHom 1 := m.toOrderHom.monotone (by decide)
  rw [hm0, hm1] at hle
  exact absurd hle (by decide)

/-- Using the forward direction of HTT Proposition 4.3.1.7
(`trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal`),
failure of `IsRelativeColimitDiagram` on `movingNonColimR` implies failure on `movingNonColimQ`. -/
private theorem not_isRelativeColimitDiagram_movingNonColimQ :
    ¬ IsRelativeColimitDiagram (movingP.{u}) (movingNonColimQ.{u}) := by
  have : InnerFibration (movingP.{u}) :=
    innerFibration_movingP_and_isRelativeColimitDiagram_movingQ_direct.1
  have : (movingI.{u} ⊗ movingI.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration movingP
  intro hQ
  exact not_isRelativeColimitDiagram_movingNonColimR
    ((trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      movingP isCofinal_delta0 movingNonColimQ).1 hQ)

/-- `movingP : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` is not a trivial Kan fibration, since not every cone over it
satisfies `IsRelativeColimitDiagram movingP`. -/
private theorem not_trivialKanFibrations_movingP :
    ¬ trivialKanFibrations (movingP.{u}) := fun hTriv ↦
  not_isRelativeColimitDiagram_movingNonColimQ
    (isRelativeColimitDiagram_of_trivialKanFibrations hTriv movingNonColimQ)

/-- **Nonterminal-base proper-cofinal verification for HTT Proposition 4.3.1.7**:
over the nonterminal base quasicategory `movingI = Δ[1]`, with the nontrivial inner fibration
`movingP = fst : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` and the proper cofinal subshape
`movingIota = stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]`, restricting `movingQ` to
`movingR = (movingIota ⋆ 𝟙 Δ[0]) ≫ movingQ` preserves the cone apex, restricts the moving base
diagram from `𝟙 Δ[1]` to `movingIota`, and satisfies both directions of
`trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal` (while
discriminating against `movingNonColimQ` over the same base cone `coneMax1`). -/
theorem prop_4_3_1_7_nonterminalBase_properCofinal :
    InnerFibration (movingP.{u}) ∧
    ¬ trivialKanFibrations (movingP.{u}) ∧
    ¬ Nonempty (IsTerminal (movingI.{u})) ∧
    IsCofinal (movingIota.{u}) ∧
    Mono (movingIota.{u}) ∧
    ¬ Function.Surjective ((movingIota.{u}).app (op ⦋0⦌)) ∧
    ¬ IsIso (movingIota.{u}) ∧
    movingR.{u} =
      simplicialJoinBifunctor.map (movingIota ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ movingQ ∧
    (simplicialJoinInl movingI Δ[0] ≫ movingQ.{u}) ≫ movingP = 𝟙 movingI ∧
    (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ movingR.{u}) ≫ movingP = movingIota ∧
    movingR.{u} ≫ movingP =
      simplicialJoinBifunctor.map (movingIota ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (movingQ ≫ movingP) ∧
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ movingR.{u} =
      simplicialJoinInr movingI Δ[0] ≫ movingQ ∧
    (IsRelativeColimitDiagram (movingP.{u}) (movingQ.{u}) ↔
      IsRelativeColimitDiagram (movingP.{u}) (movingR.{u})) ∧
    IsRelativeColimitDiagram (movingP.{u}) (movingR.{u}) ∧
    IsRelativeColimitDiagram (movingP.{u}) (movingQ.{u}) ∧
    movingNonColimQ.{u} ≫ movingP = movingQ ≫ movingP ∧
    ¬ IsRelativeColimitDiagram (movingP.{u}) (movingNonColimQ.{u}) ∧
    ¬ IsRelativeColimitDiagram (movingP.{u}) (movingNonColimR.{u}) := by
  have hp : InnerFibration (movingP.{u}) :=
    innerFibration_movingP_and_isRelativeColimitDiagram_movingQ_direct.1
  have : (movingI.{u} ⊗ movingI.{u}).Quasicategory :=
    SSet.quasicategory_of_innerFibration movingP
  have hIff : IsRelativeColimitDiagram (movingP.{u}) (movingQ.{u}) ↔
      IsRelativeColimitDiagram (movingP.{u}) (movingR.{u}) :=
    trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
      movingP isCofinal_delta0 movingQ
  have hBaseQ : (simplicialJoinInl movingI Δ[0] ≫ movingQ.{u}) ≫ movingP = 𝟙 movingI := by
    dsimp only [movingQ, movingP]
    rw [Category.assoc, CartesianMonoidalCategory.lift_fst, coneMax1_inl]
  have hBaseR : (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ movingR.{u}) ≫ movingP =
      movingIota := by
    dsimp only [movingR]
    rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
      Category.assoc movingIota, Category.assoc movingIota, hBaseQ, Category.comp_id]
  have hConeBaseR : movingR.{u} ≫ movingP =
      simplicialJoinBifunctor.map (movingIota ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (movingQ ≫ movingP) :=
    Category.assoc _ _ _
  have hApex : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ movingR.{u} =
      simplicialJoinInr movingI Δ[0] ≫ movingQ := by
    dsimp only [movingR]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have hNonColimBase : movingNonColimQ.{u} ≫ movingP = movingQ ≫ movingP := by
    dsimp only [movingNonColimQ, movingQ, movingP]
    rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
  -- Exercise both `.1` (from the 4.3.1.7-free proof on `movingQ`) and `.2` (from the
  -- 4.3.1.7-free proof on `movingR`) of Proposition 4.3.1.7 on `movingQ`.
  have hR_via_forward : IsRelativeColimitDiagram (movingP.{u}) (movingR.{u}) :=
    hIff.1 innerFibration_movingP_and_isRelativeColimitDiagram_movingQ_direct.2
  have hQ_via_backward : IsRelativeColimitDiagram (movingP.{u}) (movingQ.{u}) :=
    hIff.2 isRelativeColimitDiagram_movingR_direct
  exact ⟨hp, not_trivialKanFibrations_movingP, not_nonempty_isTerminal_movingI,
    isCofinal_delta0, mono_movingIota, not_surjective_movingIota_zero, not_isIso_movingIota,
    rfl, hBaseQ, hBaseR, hConeBaseR, hApex, hIff, hR_via_forward, hQ_via_backward,
    hNonColimBase, not_isRelativeColimitDiagram_movingNonColimQ,
    not_isRelativeColimitDiagram_movingNonColimR⟩

end NonterminalBase

end RelativeColimitInvarianceExamples
