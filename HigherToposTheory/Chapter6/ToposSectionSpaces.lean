module

public import HigherToposTheory.Chapter6.ToposSectionLimits
public import HigherToposTheory.Chapter6.LTopLimits
public import HigherToposTheory.Chapter5.CocartesianSectionPullback
public import HigherToposTheory.Chapter5.AdjointColimitPreservation
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

import all HigherToposTheory.Chapter4.SectionSpaceGluing
import all HigherToposTheory.Chapter5.CocartesianSectionPullback
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.SkeletalCellGluing
import HigherToposTheory.Chapter3.CartesianExponentials
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Section ∞-topoi of topos fibrations (HTT Lemma 6.3.3.2)

This module formalizes
[HTT Lemma 6.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=622)
(April 2017, printed p. 604, §6.3.3 — Filtered Limits of ∞-Topoi):
for a topos fibration `p : X ⟶ S` over a small simplicial set `S`, the
∞-category `sectionSpace p (𝟙 S)` (more generally `sectionSpace p f` for any
diagram `f : K ⟶ S` from a degreewise-small simplicial set `K`) is an ∞-topos.

We prove two unconditional families directly on `main`:
- `isInfinityTopos_sectionSpace_of_isEmpty` and
  `isInfinityTopos_sectionSpace_of_discrete` (empty or 0-skeletal small base `K`);
- `isInfinityTopos_sectionSpace_of_trivialization` (any topos fibration
  isomorphic over `S` to a product projection `Y ⊗ S ⟶ S`, over an arbitrary
  degreewise-small base `K`).

For an arbitrary topos fibration `p : X ⟶ S` over an arbitrary degreewise-small
simplicial set `K`, we assemble the complete proof of HTT Lemma 6.3.3.2
(`isInfinityTopos_sectionSpace_of_pullbackTopos` and
`isInfinityTopos_sectionSpace_id_of_pullbackTopos`) via skeletal induction,
HTT Lemma 5.4.7.15 (`exists_categoricalEquivalence_cocartesianSectionPullback`),
inner-horn trivial fibrations, and the Joyal tower homotopy equalizer
(`exists_categoricalEquivalence_towerLimit_homotopyEqualizer`), isolating the
single upstream boundary `PullbackToposHypothesis` of
`HigherToposTheory.Chapter6.LTopLimits` (HTT Proposition 6.3.2.2(1): pullbacks of
∞-topoi along categorical fibrations in `LTop`), the same boundary as HTT
Proposition 6.3.2.3.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Unconditional special cases -/

/-- Sections of any topos fibration over an empty simplicial set form the
terminal ∞-topos `Δ[0]`. -/
theorem isInfinityTopos_sectionSpace_of_isEmpty {X S K : SSet.{u + 1}} {p : X ⟶ S}
    (f : K ⟶ S) (hK : ∀ d : SimplexCategoryᵒᵖ, IsEmpty (K.obj d)) :
    IsInfinityTopos.{u, u + 1} (sectionSpace p f) := by
  have hTerm : IsTerminal (sectionSpace p f) := by
    refine IsTerminal.ofUniqueHom (fun Z ↦ (sectionSpaceHomEquiv p f Z).symm
      ⟨{ app := fun d ↦ TypeCat.ofHom fun x ↦ False.elim ((hK d).false x.1)
         naturality := fun d₁ _ _ ↦ by ext x; exact False.elim ((hK d₁).false x.1) },
       by ext d x; exact False.elim ((hK d).false x.1)⟩) (fun Z m ↦ ?_)
    apply (sectionSpaceHomEquiv p f Z).injective
    apply Subtype.ext
    ext d x
    exact False.elim ((hK d).false x.1)
  exact isInfinityTopos_stdSimplex_zero.of_iso
    (hTerm.uniqueUpToIso stdSimplex.isTerminalObj₀)

/-- Sections of a topos fibration over a 0-skeletal (`K.HasDimensionLT 1`)
degreewise `u`-small simplicial set `K` form an ∞-topos (unconditionally). -/
theorem isInfinityTopos_sectionSpace_of_discrete {X S K : SSet.{u + 1}} {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) (f : K ⟶ S)
    [FunctorToTypes.Small.{u} K] [K.HasDimensionLT 1] :
    IsInfinityTopos.{u, u + 1} (sectionSpace p f) := by
  let V := Shrink.{u} (K _⦋0⦌)
  let eV : K _⦋0⦌ ≃ V := equivShrink (K _⦋0⦌)
  let inc (v : V) : (Δ[0] : SSet.{u + 1}) ⟶ K := SSet.const (eV.symm v)
  let c : Cofan (fun _ : V ↦ (Δ[0] : SSet.{u + 1})) := Cofan.mk K inc
  have hc : IsColimit c := by
    refine Cofan.IsColimit.mk c
      (fun s ↦
        { app := fun d ↦ TypeCat.ofHom fun x ↦
            (s.inj (eV (K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x))).app d
              (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))
          naturality := fun ⟨d₁⟩ ⟨d₂⟩ φ ↦ by
            apply ConcreteCategory.hom_ext; intro x
            have hdeg : K.map (SimplexCategory.const ⦋0⦌ d₂ 0).op (K.map φ x) =
                K.map (SimplexCategory.const ⦋0⦌ d₁ 0).op x := by
              obtain ⟨m, π, _, xm, hx⟩ := K.exists_nonDegenerate x
              subst hx
              have hm : m = 0 := by
                by_contra hne
                have hlt : 1 ≤ m := Nat.pos_of_ne_zero hne
                have hemp := K.nonDegenerate_eq_empty_of_hasDimensionLT 1 m hlt
                rw [hemp] at xm
                exact xm.2
              subst hm
              have h1 : (SimplexCategory.const ⦋0⦌ d₂ 0) ≫ φ.unop ≫ π = 𝟙 ⦋0⦌ :=
                Subsingleton.elim _ _
              have h2 : (SimplexCategory.const ⦋0⦌ d₁ 0) ≫ π = 𝟙 ⦋0⦌ :=
                Subsingleton.elim _ _
              have hcomp1 : K.map (SimplexCategory.const ⦋0⦌ d₂ 0).op (K.map φ (K.map π.op xm.1)) =
                  K.map ((SimplexCategory.const ⦋0⦌ d₂ 0) ≫ φ.unop ≫ π).op xm.1 := by
                rw [op_comp, op_comp, K.map_comp, K.map_comp]; rfl
              have hcomp2 : K.map (SimplexCategory.const ⦋0⦌ d₁ 0).op (K.map π.op xm.1) =
                  K.map ((SimplexCategory.const ⦋0⦌ d₁ 0) ≫ π).op xm.1 := by
                rw [op_comp, K.map_comp]; rfl
              rw [hcomp1, hcomp2, h1, h2]
            change (s.inj (eV (K.map (SimplexCategory.const ⦋0⦌ d₂ 0).op (K.map φ x)))).app (op d₂)
                (stdSimplex.objEquiv.symm (SimplexCategory.const d₂ ⦋0⦌ 0)) =
              s.pt.map φ ((s.inj (eV (K.map (SimplexCategory.const ⦋0⦌ d₁ 0).op x))).app (op d₁)
                (stdSimplex.objEquiv.symm (SimplexCategory.const d₁ ⦋0⦌ 0)))
            rw [hdeg]
            have hnat := ConcreteCategory.congr_hom
              ((s.inj (eV (K.map (SimplexCategory.const ⦋0⦌ d₁ 0).op x))).naturality φ)
              (stdSimplex.objEquiv.symm (SimplexCategory.const d₁ ⦋0⦌ 0))
            have hpt : (Δ[0] : SSet.{u + 1}).map φ
                (stdSimplex.objEquiv.symm (SimplexCategory.const d₁ ⦋0⦌ 0)) =
                stdSimplex.objEquiv.symm (SimplexCategory.const d₂ ⦋0⦌ 0) :=
              (stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _)
            simpa only [ConcreteCategory.comp_apply, hpt] using hnat })
      (fun s v ↦ by
        ext ⟨d⟩ x
        have h1 : K.map (SimplexCategory.const ⦋0⦌ d 0).op ((inc v).app (op d) x) = eV.symm v := by
          change K.map (SimplexCategory.const ⦋0⦌ d 0).op
            (K.map (SimplexCategory.const d ⦋0⦌ 0).op (eV.symm v)) = eV.symm v
          rw [← ConcreteCategory.comp_apply, ← K.map_comp, ← op_comp,
            show (SimplexCategory.const ⦋0⦌ d 0) ≫ SimplexCategory.const d ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
              Subsingleton.elim _ _,
            op_id, K.map_id]
          rfl
        change (s.inj (eV (K.map (SimplexCategory.const ⦋0⦌ d 0).op ((inc v).app (op d) x)))).app (op d) _ =
          (s.inj v).app (op d) x
        rw [h1, Equiv.apply_symm_apply]
        congr 1
        exact (stdSimplex.objEquiv (n := ⦋0⦌)).injective (Subsingleton.elim _ _))
      (fun s m hm ↦ by
        ext ⟨d⟩ x
        obtain ⟨k, π, _, xk, hx⟩ := K.exists_nonDegenerate x
        subst hx
        have hk : k = 0 := by
          by_contra hne
          have hlt : 1 ≤ k := Nat.pos_of_ne_zero hne
          have hemp := K.nonDegenerate_eq_empty_of_hasDimensionLT 1 k hlt
          rw [hemp] at xk
          exact xk.2
        subst hk
        have hx0 : K.map (SimplexCategory.const ⦋0⦌ d 0).op (K.map π.op xk.1) = xk.1 := by
          have h2 : (SimplexCategory.const ⦋0⦌ d 0) ≫ π = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
          calc K.map (SimplexCategory.const ⦋0⦌ d 0).op (K.map π.op xk.1)
              = K.map ((SimplexCategory.const ⦋0⦌ d 0) ≫ π).op xk.1 := by
                  rw [op_comp, K.map_comp]; rfl
            _ = xk.1 := by rw [h2, op_id, K.map_id]; rfl
        have hx_inc : K.map π.op xk.1 =
            (inc (eV xk.1)).app (op d) (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0)) := by
          have hpi : π = SimplexCategory.const d ⦋0⦌ 0 := Subsingleton.elim _ _
          rw [hpi]
          change K.map (SimplexCategory.const d ⦋0⦌ 0).op xk.1 =
            K.map (SimplexCategory.const d ⦋0⦌ 0).op (eV.symm (eV xk.1))
          rw [Equiv.symm_apply_apply]
        change m.app (op d) (K.map π.op xk.1) =
          (s.inj (eV (K.map (SimplexCategory.const ⦋0⦌ d 0).op (K.map π.op xk.1)))).app (op d) _
        rw [hx0, hx_inc]
        exact ConcreteCategory.congr_hom (congr_app (hm (eV xk.1)) (op d))
          (stdSimplex.objEquiv.symm (SimplexCategory.const d ⦋0⦌ 0)))
  let hLim := isLimitSectionSpaceFan hc p f
  let eProd : sectionSpace p f ≅ ∏ᶜ (fun v : V ↦ sectionSpace p (inc v ≫ f)) :=
    hLim.conePointUniqueUpToIso (limit.isLimit _)
  have hFib : ∀ v : V, IsInfinityTopos.{u, u + 1} (sectionSpace p (inc v ≫ f)) := fun v ↦ by
    have hpt : inc v ≫ f = SSet.const (f.app (op ⦋0⦌) (eV.symm v)) := SSet.const_comp _ f
    exact (hp.fiberTopos (f.app (op ⦋0⦌) (eV.symm v))).of_iso
      ((pointSectionSpaceIso p (inc v ≫ f)).trans
        (eqToIso (congrArg (fun i : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback p i) hpt)))
  exact (isInfinityTopos_pi_small hFib).of_iso eProd

/-- Sections of a trivializable fibration `p : X ⟶ S` (isomorphic over `S` to a
product projection `Y ⊗ S ⟶ S` for an ∞-topos `Y`) over ANY degreewise `u`-small
simplicial set `K` form an ∞-topos (unconditionally). -/
theorem isInfinityTopos_sectionSpace_of_trivialization {X Y S K : SSet.{u + 1}}
    {p : X ⟶ S} (hY : IsInfinityTopos.{u, u + 1} Y)
    (e : X ≅ Y ⊗ S) (he : e.hom ≫ snd Y S = p)
    (f : K ⟶ S) [FunctorToTypes.Small.{u} K] :
    IsInfinityTopos.{u, u + 1} (sectionSpace p f) := by
  let eSec : sectionSpace p f ≅ (ihom K).obj Y :=
    { hom := curry ((sectionSpaceHomEquiv p f _ (𝟙 _)).val ≫ e.hom ≫ fst Y S)
      inv := (sectionSpaceHomEquiv p f ((ihom K).obj Y)).symm
        ⟨lift ((ihom.ev K).app Y) (fst K ((ihom K).obj Y) ≫ f) ≫ e.inv, by
          rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
          exact lift_snd _ _⟩
      hom_inv_id := by
        apply (sectionSpaceHomEquiv p f (sectionSpace p f)).injective
        apply Subtype.ext
        rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
        apply (cancel_mono e.hom).1
        have h1 : (lift ((ihom.ev K).app Y) (fst K ((ihom K).obj Y) ≫ f) ≫ e.inv) ≫ e.hom =
            lift ((ihom.ev K).app Y) (fst K ((ihom K).obj Y) ≫ f) := by
          rw [Category.assoc, e.inv_hom_id]
          exact Category.comp_id _
        rw [Category.assoc, h1]
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, ← uncurry_eq, uncurry_curry, Category.assoc]
        · have hsnd : lift ((ihom.ev K).app Y) (fst K ((ihom K).obj Y) ≫ f) ≫ snd Y S =
              fst K ((ihom K).obj Y) ≫ f := lift_snd _ _
          rw [Category.assoc, hsnd, whiskerLeft_fst_assoc, Category.assoc, he,
            (sectionSpaceHomEquiv p f _ (𝟙 _)).property]
      inv_hom_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry, uncurry_eq, whiskerLeft_id, Category.id_comp,
          ← Category.assoc, ← sectionSpaceHomEquiv_comp_parameter,
          Category.comp_id (f := (sectionSpaceHomEquiv p f ((ihom K).obj Y)).symm _),
          Equiv.apply_symm_apply, Category.assoc, e.inv_hom_id_assoc, lift_fst] }
  exact (isInfinityTopos_functorSimplicialSet_of_small hY).of_iso eSec

/-! ### Explicit upstream boundary: HTT Proposition 6.3.2.2(1) -/

/- The single upstream boundary is `PullbackToposHypothesis` (HTT Proposition 6.3.2.2(1)),
stated in `HigherToposTheory.Chapter6.LTopLimits`: for `LTop`-morphisms `p : X ⟶ Y` and
`q : Z ⟶ Y` between ∞-topoi in `SSet.{u + 1}` with `p` a categorical fibration, the strict
pullback `pullback p q` (which computes the Joyal homotopy pullback) is an ∞-topos. -/

private theorem PullbackToposHypothesis.of_isPullback
    (hPull : PullbackToposHypothesis.{u})
    {P X Y Z : SSet.{u + 1}} {a : P ⟶ X} {b : P ⟶ Z} {p : X ⟶ Y} {q : Z ⟶ Y}
    (hpb : IsPullback a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (hp_fib : categoricalFibrations p)
    (hp_ltop : IsLTopMorphism.{u} p) (hq_ltop : IsLTopMorphism.{u} q) :
    IsInfinityTopos.{u, u + 1} P :=
  have : X.Quasicategory := hX.quasicategory
  have : Y.Quasicategory := hY.quasicategory
  have : Z.Quasicategory := hZ.quasicategory
  (hPull hX hZ hY p q hp_fib hp_ltop hq_ltop).of_iso hpb.isoPullback

private theorem PullbackToposHypothesis.of_isPullback_right
    (hPull : PullbackToposHypothesis.{u})
    {P X Y Z : SSet.{u + 1}} {a : P ⟶ X} {b : P ⟶ Z} {p : X ⟶ Y} {q : Z ⟶ Y}
    (hpb : IsPullback a b p q)
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (hq_fib : categoricalFibrations q)
    (hp_ltop : IsLTopMorphism.{u} p) (hq_ltop : IsLTopMorphism.{u} q) :
    IsInfinityTopos.{u, u + 1} P :=
  hPull.of_isPullback hpb.flip hZ hY hX hq_fib hq_ltop hp_ltop

/-! ### Base cases `Δ[0]` and `Δ[1]` (via HTT Lemma 5.4.7.15) -/

private theorem isInfinityTopos_sectionSpace_stdSimplex_zero
    {X S : SSet.{u + 1}} {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p)
    (g : (Δ[0] : SSet.{u + 1}) ⟶ S) :
    IsInfinityTopos.{u, u + 1} (sectionSpace p g) := by
  have hg : g = SSet.const (SSet.yonedaEquiv g) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  exact (hp.fiberTopos (SSet.yonedaEquiv g)).of_iso
    ((pointSectionSpaceIso p g).trans
      (eqToIso (congrArg (fun i : (Δ[0] : SSet.{u + 1}) ⟶ S ↦ pullback p i) hg)))

set_option backward.isDefEq.respectTransparency false in
private theorem isInfinityTopos_sectionSpace_stdSimplex_one
    (hPull : PullbackToposHypothesis.{u})
    {X S : SSet.{u + 1}} {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p)
    (g : (Δ[1] : SSet.{u + 1}) ⟶ S) :
    IsInfinityTopos.{u, u + 1} (sectionSpace p g) := by
  let q : pullback p g ⟶ (Δ[1] : SSet.{u + 1}) := pullback.snd p g
  let hq : IsToposFibration.{u, u + 1} q := hp.pullback g
  suffices hSec : IsInfinityTopos.{u, u + 1} (correspondenceSections q) from
    hSec.of_iso (sectionSpaceBaseChangeIso p g)
  -- Produce a section `s` of the trivial Kan fibration `markedCocartesianSectionEvaluation q 0`,
  -- yielding an associated left functor `F : correspondenceFiber q 0 ⟶ correspondenceFiber q 1`.
  have htriv : trivialKanFibrations (markedCocartesianSectionEvaluation q 0) :=
    trivialKanFibrations_markedCocartesianSectionEvaluation_source q hq.isCocartesian
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  let botIncl : ((⊥ : (correspondenceFiber q 0).Subcomplex) : SSet.{u + 1}) ⟶
      correspondenceFiber q 0 := (⊥ : (correspondenceFiber q 0).Subcomplex).ι
  have hSq : CommSq
      ({ app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.property
         naturality := fun _ _ _ ↦ by ext x; exact False.elim x.property } :
        ((⊥ : (correspondenceFiber q 0).Subcomplex) : SSet.{u + 1}) ⟶ markedCocartesianSections q)
      botIncl (markedCocartesianSectionEvaluation q 0) (𝟙 (correspondenceFiber q 0)) :=
    ⟨by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      exact False.elim x.property⟩
  obtain ⟨l⟩ := ((htriv botIncl inferInstance).sq_hasLift hSq).exists_lift
  let s : correspondenceFiber q 0 ⟶ markedCocartesianSections q := l.l
  have hs0 : s ≫ markedCocartesianSectionEvaluation q 0 = 𝟙 (correspondenceFiber q 0) := l.fac_right
  let F : correspondenceFiber q 0 ⟶ correspondenceFiber q 1 :=
    s ≫ markedCocartesianSectionEvaluation q 1
  let a : correspondenceFiber q 0 ⟶ correspondenceSections q :=
    s ≫ (cocartesianEdgeSections q (𝟙 _)).ι
  have hF : (strictSectionIntervalCorrespondence q).IsAssociatedLeft F := by
    refine ⟨{
      hom := sectionsCylinder a
      over := sectionsCylinder_comp a
      atSource := by
        have h0 := comp_correspondenceEvaluation_fst a 0
        have h1 : a ≫ correspondenceEvaluation q 0 = s ≫ markedCocartesianSectionEvaluation q 0 := rfl
        rw [← Category.assoc, h1, hs0, Category.id_comp] at h0
        exact h0.symm
      atTarget := by
        have h0 := comp_correspondenceEvaluation_fst a 1
        have h1 : a ≫ correspondenceEvaluation q 1 = F := rfl
        rw [← Category.assoc, h1] at h0
        exact h0.symm },
      fun x ↦ ?_⟩
    have hmem' : (s.app (op ⦋0⦌) x).val ∈ (cocartesianEdgeSections q (𝟙 _)).obj (op ⦋0⦌) :=
      (s.app (op ⦋0⦌) x).property
    have hcoc : LeanFormalizations.Quasicategories.IsCocartesianEdge q
        (sectionEdge q (𝟙 _) (a.app (op ⦋0⦌) x)) :=
      (mem_cocartesianEdgeSections_obj_zero q (𝟙 _) _).1 hmem'
    rw [section_edge_eq q a x] at hcoc
    exact (isCocartesianEdge_iff_shared _ _).2 hcoc
  -- Show `correspondenceFiber q 0` and `correspondenceFiber q 1` are ∞-topoi.
  have hTop0 : IsInfinityTopos.{u, u + 1} (correspondenceFiber q 0) :=
    hq.fiberTopos (stdSimplex.obj₀Equiv.symm 0)
  have hTop1 : IsInfinityTopos.{u, u + 1} (correspondenceFiber q 1) :=
    hq.fiberTopos (stdSimplex.obj₀Equiv.symm 1)
  have : (correspondenceFiber q 0).Quasicategory := hTop0.quasicategory
  have : (correspondenceFiber q 1).Quasicategory := hTop1.quasicategory
  -- Show `F` is an `LTop`-morphism: left exact from `hp.edgeLeftExact` and colimit-preserving
  -- from `hF.isColimitDiagram_comp hq.isCartesian`.
  have hF_colim : ∀ ⦃J : SSet.{u + 1}⦄, FunctorToTypes.Small.{u} J →
      ∀ ⦃c : simplicialRightCone J ⟶ correspondenceFiber q 0⦄,
        IsColimitDiagram c → IsColimitDiagram (c ≫ F) := by
    intro J _ c hc
    exact hF.isColimitDiagram_comp hq.isCartesian c hc
  have hF_leftExact : IsLeftExact F := hp.edgeLeftExact g F hF
  have hF_ltop : IsLTopMorphism.{u} F :=
    ⟨fun {_} _ c hc ↦ hF_colim inferInstance hc, fun _ hJ c hc ↦
      (isLeftExact_iff_preservesFiniteLimits hTop0.exists_finiteLimitDiagram F).1 hF_leftExact
        hJ hc⟩
  -- Show `targetFiberArrowSource q` is a categorical fibration and an `LTop`-morphism.
  have hSrc_fib : categoricalFibrations (targetFiberArrowSource q) :=
    categoricalFibrations_targetFiberArrowSource q inferInstance
  have hSrc_eq : targetFiberArrowSource q =
      evalAtVertex (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
        (correspondenceFiber q 1) := by
    rw [targetFiberArrowSource, pointCotensorNatIso_hom_app, ← Category.assoc]
    have h1 : (pre (stdSimplex.δ (1 : Fin 2))).app (correspondenceFiber q 1) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
          ((Δ[0] : SSet.{u + 1}) ◁ (pre (stdSimplex.δ (1 : Fin 2))).app (correspondenceFiber q 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [h1, Category.assoc, ← uncurry_eq, ← Category.id_comp ((pre _).app _), uncurry_pre_app,
      uncurry_id_eq_ev, ← Category.assoc, ← Category.id_comp (evalAtVertex _ _), comp_evalAtVertex,
      uncurry_id_eq_ev]
    congr 1
  have hSrc_ltop : IsLTopMorphism.{u} (targetFiberArrowSource q) := by
    rw [hSrc_eq]
    exact isLTopMorphism_evalAtVertex hTop1 (stdSimplex.obj₀Equiv.symm 0)
  have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) :=
    small_of_finite.{u, u + 1} Δ[1] inferInstance
  have hArrTop : IsInfinityTopos.{u, u + 1}
      ((ihom (Δ[1] : SSet.{u + 1})).obj (correspondenceFiber q 1)) :=
    isInfinityTopos_functorSimplicialSet_of_small hTop1
  -- Apply `hPull` to `cocartesianSectionPullback q F = pullback F (targetFiberArrowSource q)`.
  have hPBTop : IsInfinityTopos.{u, u + 1} (cocartesianSectionPullback q F) :=
    hPull.of_isPullback_right (IsPullback.of_hasPullback F (targetFiberArrowSource q))
      hTop0 hTop1 hArrTop hSrc_fib hF_ltop hSrc_ltop
  -- Transport via HTT Lemma 5.4.7.15 (`exists_categoricalEquivalence_cocartesianSectionPullback`).
  have : (correspondenceSections q).Quasicategory := hq.quasicategory_sectionSpace (𝟙 _)
  obtain ⟨_, aEq, haEq⟩ := exists_categoricalEquivalence_cocartesianSectionPullback q hq.isCocartesian F hF
  have : (cocartesianSectionPullback q F).Quasicategory := hPBTop.quasicategory
  exact isInfinityTopos_of_categoricalEquivalence haEq hPBTop

/-! ### Full HTT Lemma 6.3.3.2 via skeletal induction and tower homotopy equalizer -/

private theorem small_of_subcomplex {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (A : K.Subcomplex) : FunctorToTypes.Small.{u} (A : SSet.{u + 1}) := fun _ ↦
  small_of_injective Subtype.val_injective

private theorem small_relativeCell {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (d : ℕ) :
    Small.{u} (relativeCellComplexOfMono.Cell (⊥ : K.Subcomplex).ι d) :=
  small_of_injective (f := fun c ↦ c.simplex) (fun _ _ h ↦ relativeCellComplexOfMono.Cell.ext h)

private theorem range_bot_ι (K : SSet.{u + 1}) :
    Subcomplex.range (⊥ : K.Subcomplex).ι = ⊥ :=
  le_antisymm (fun _ _ ⟨x, _⟩ ↦ False.elim x.property) bot_le

private theorem hasDimensionLT_skeleton (K : SSet.{u + 1}) (m : ℕ) :
    (K.skeleton m : SSet.{u + 1}).HasDimensionLT m := by
  refine ⟨fun n hn ↦ ?_⟩
  rw [Subcomplex.degenerate_eq_top_iff, Set.inter_eq_right]
  intro x hx
  by_contra hnd
  have := (K.mem_skeleton_obj_iff_of_nonDegenerate ⟨x, hnd⟩ m).1 hx
  omega

private theorem hasDimensionLT_skeletonOfMono_bot (K : SSet.{u + 1}) (m : ℕ) :
    (skeletonOfMono (⊥ : K.Subcomplex).ι m : SSet.{u + 1}).HasDimensionLT m := by
  have heq : skeletonOfMono (⊥ : K.Subcomplex).ι m = K.skeleton m := by
    change Subcomplex.range (⊥ : K.Subcomplex).ι ⊔ K.skeleton m = K.skeleton m
    rw [range_bot_ι, bot_sup_eq]
  have : (K.skeleton m : SSet.{u + 1}).HasDimensionLT m := hasDimensionLT_skeleton K m
  exact (hasDimensionLT_iff_of_iso (Subcomplex.eqToIso heq) m).2 inferInstance

private theorem skeletonOfMono_bot_eq_top_of_hasDimensionLT (K : SSet.{u + 1}) (m : ℕ)
    [K.HasDimensionLT m] :
    skeletonOfMono (⊥ : K.Subcomplex).ι m = ⊤ := by
  change Subcomplex.range (⊥ : K.Subcomplex).ι ⊔ K.skeleton m = ⊤
  rw [range_bot_ι, bot_sup_eq]
  apply le_antisymm le_top
  rw [Subcomplex.le_iff_contains_nonDegenerate]
  intro d x _
  by_contra h
  have hge : m ≤ d := by
    by_contra hlt
    exact h (K.mem_skeleton x.1 (Nat.lt_of_not_le hlt))
  have hemp := K.nonDegenerate_eq_empty_of_hasDimensionLT m d hge
  rw [hemp] at x
  exact x.2

/-- **HTT Lemma 6.3.3.2 (general diagram form, modulo HTT Proposition 6.3.2.2(1)).**
Let `p : X ⟶ S` be a topos fibration in `SSet.{u + 1}` and `f : K ⟶ S` a map
from any degreewise `u`-small simplicial set `K`. Assuming `PullbackToposHypothesis`
(HTT Proposition 6.3.2.2(1)), the section ∞-category `sectionSpace p f` is an ∞-topos. -/
theorem isInfinityTopos_sectionSpace_of_pullbackTopos
    (hPull : PullbackToposHypothesis.{u})
    {X S : SSet.{u + 1}} {p : X ⟶ S} (hp : IsToposFibration.{u, u + 1} p)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (f : K ⟶ S) :
    IsInfinityTopos.{u, u + 1} (sectionSpace p f) := by
  -- Step 1: By induction on `m : ℕ`, prove the statement for all `u`-small `L`
  -- with `L.HasDimensionLT m`.
  have hDim : ∀ (m : ℕ) {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L] [L.HasDimensionLT m]
      (g : L ⟶ S), IsInfinityTopos.{u, u + 1} (sectionSpace p g) := by
    intro m
    induction m with
    | zero =>
      intro L _ _ g
      refine isInfinityTopos_sectionSpace_of_isEmpty g (fun ⟨d⟩ ↦ ⟨fun x ↦ ?_⟩)
      obtain ⟨k, _, _, xk, _⟩ := L.exists_nonDegenerate x
      have hemp := L.nonDegenerate_eq_empty_of_hasDimensionLT 0 k (Nat.zero_le k)
      rw [hemp] at xk
      exact xk.2
    | succ m ih =>
      -- Substep 1a: `sectionSpace p h` is an ∞-topos for every `h : Δ[m] ⟶ S`.
      have hSimplex : ∀ (h : (Δ[m] : SSet.{u + 1}) ⟶ S),
          IsInfinityTopos.{u, u + 1} (sectionSpace p h) := by
        cases m with
        | zero => exact isInfinityTopos_sectionSpace_stdSimplex_zero hp
        | succ m' =>
          cases m' with
          | zero => exact isInfinityTopos_sectionSpace_stdSimplex_one hPull hp
          | succ k =>
            intro h
            have hi0 : (0 : Fin (k + 3)) < 1 := by rw [Fin.lt_def]; simp
            have hin : (1 : Fin (k + 3)) < Fin.last (k + 2) := by
              rw [Fin.lt_def]; simp
            have : InnerFibration p := hp.isCartesian.innerFibration
            have hTriv : trivialKanFibrations (sectionSpaceRestriction (horn (k + 2) 1).ι p h) :=
              trivialKanFibrations_sectionSpaceRestriction_innerHorn hi0 hin h
            have hEq : categoricalEquivalences (sectionSpaceRestriction (horn (k + 2) 1).ι p h) :=
              categoricalEquivalence_of_rlp_monomorphisms
                (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
            have : FunctorToTypes.Small.{u} (horn (k + 2) 1 : SSet.{u + 1}) :=
              small_of_finite.{u, u + 1} _ inferInstance
            have hHornTop : IsInfinityTopos.{u, u + 1}
                (sectionSpace p ((horn (k + 2) 1).ι ≫ h)) :=
              ih ((horn (k + 2) 1).ι ≫ h)
            have : (sectionSpace p h).Quasicategory := hp.quasicategory_sectionSpace h
            have : (sectionSpace p ((horn (k + 2) 1).ι ≫ h)).Quasicategory :=
              hHornTop.quasicategory
            exact hHornTop.of_categoricalEquivalences_target hEq
      -- Substep 1b: For any `u`-small `L` with `L.HasDimensionLT (m + 1)`, use the
      -- skeletal attachment pushout from `skeletonOfMono (⊥).ι m` to `skeletonOfMono (⊥).ι (m + 1) = ⊤`.
      intro L _ _ g
      let i0 : ((⊥ : L.Subcomplex) : SSet.{u + 1}) ⟶ L := (⊥ : L.Subcomplex).ι
      have hTopEq : skeletonOfMono i0 (m + 1) = ⊤ :=
        skeletonOfMono_bot_eq_top_of_hasDimensionLT L (m + 1)
      let eTop : (skeletonOfMono i0 (m + 1) : SSet.{u + 1}) ≅ L :=
        (Subcomplex.eqToIso hTopEq).trans (Subcomplex.topIso L)
      have heTop_hom : eTop.hom = (skeletonOfMono i0 (m + 1)).ι := by
        ext d x; rfl
      suffices hSk : IsInfinityTopos.{u, u + 1}
          (sectionSpace p ((skeletonOfMono i0 (m + 1)).ι ≫ g)) by
        have hIso : sectionSpace p g ≅ sectionSpace p ((skeletonOfMono i0 (m + 1)).ι ≫ g) := by
          rw [← heTop_hom]
          have hEqG : eTop.inv ≫ eTop.hom ≫ g = g := by
            rw [← Category.assoc, eTop.inv_hom_id, Category.id_comp]
          have hcast : ∀ (g₁ g₂ : L ⟶ S) (hg : g₁ = g₂) (Z : SSet.{u + 1})
              (a : Z ⟶ sectionSpace p g₁),
              (sectionSpaceHomEquiv p g₂ Z (a ≫ eqToHom (congrArg (sectionSpace p) hg))).val =
                (sectionSpaceHomEquiv p g₁ Z a).val := by
            rintro _ _ rfl _ _; simp
          exact
            { hom := sectionSpaceRestriction eTop.hom p g
              inv := sectionSpaceRestriction eTop.inv p (eTop.hom ≫ g) ≫
                eqToHom (congrArg (sectionSpace p) hEqG)
              hom_inv_id := by
                apply (sectionSpaceHomEquiv p g _).injective
                apply Subtype.ext
                rw [← Category.assoc, hcast _ _ hEqG, sectionSpaceHomEquiv_comp_restriction,
                  ← Category.id_comp (sectionSpaceRestriction eTop.hom p g),
                  sectionSpaceHomEquiv_comp_restriction, ← Category.assoc,
                  ← comp_whiskerRight, eTop.inv_hom_id, id_whiskerRight, Category.id_comp]
              inv_hom_id := by
                apply (sectionSpaceHomEquiv p (eTop.hom ≫ g) _).injective
                apply Subtype.ext
                rw [sectionSpaceHomEquiv_comp_restriction, hcast _ _ hEqG,
                  ← Category.id_comp (sectionSpaceRestriction eTop.inv p (eTop.hom ≫ g)),
                  sectionSpaceHomEquiv_comp_restriction, ← Category.assoc,
                  ← comp_whiskerRight, eTop.hom_inv_id, id_whiskerRight, Category.id_comp] }
        exact hSk.of_iso hIso
      let po := relativeCellComplexOfMono.isPushout i0 m
      let g' : (skeletonOfMono i0 (m + 1) : SSet.{u + 1}) ⟶ S := (skeletonOfMono i0 (m + 1)).ι ≫ g
      let hPB := isPullback_sectionSpaceRestriction_of_isPushout po p g'
      -- Three corners of the pullback square are ∞-topoi:
      have hSmallSk : FunctorToTypes.Small.{u} (skeletonOfMono i0 m : SSet.{u + 1}) :=
        small_of_subcomplex _
      have hDimSk : (skeletonOfMono i0 m : SSet.{u + 1}).HasDimensionLT m :=
        hasDimensionLT_skeletonOfMono_bot L m
      have hTopSk : IsInfinityTopos.{u, u + 1}
          (sectionSpace p (relativeCellComplexOfMono.r i0 m ≫ g')) :=
        ih (relativeCellComplexOfMono.r i0 m ≫ g')
      have hSmallCell : Small.{u} (relativeCellComplexOfMono.Cell i0 m) :=
        small_relativeCell m
      let CellS := Shrink.{u} (relativeCellComplexOfMono.Cell i0 m)
      let eCell : relativeCellComplexOfMono.Cell i0 m ≃ CellS := equivShrink _
      -- `sectionSpace p (sigmaBoundary ⟶ S)` is a `u`-small product of ∞-topoi.
      have hTopBdy : IsInfinityTopos.{u, u + 1}
          (sectionSpace p (relativeCellComplexOfMono.t i0 m ≫ relativeCellComplexOfMono.r i0 m ≫ g')) := by
        let gBdy := relativeCellComplexOfMono.t i0 m ≫ relativeCellComplexOfMono.r i0 m ≫ g'
        let cBdy : Cofan (fun _ : CellS ↦ (∂Δ[m] : SSet.{u + 1})) :=
          Cofan.mk (relativeCellComplexOfMono.sigmaBoundary i0 m)
            (fun c ↦ (eCell.symm c).ιSigmaBoundary)
        have hcBdy : IsColimit cBdy :=
          Cofan.IsColimit.mk cBdy
            (fun s ↦ Limits.Sigma.desc fun c ↦ s.inj (eCell c))
            (fun s c ↦ by simp [cBdy, relativeCellComplexOfMono.Cell.ιSigmaBoundary])
            (fun s m' hm ↦
              Limits.Sigma.hom_ext (f := fun _ : relativeCellComplexOfMono.Cell i0 m ↦ (∂Δ[m] : SSet.{u + 1})) m' _ fun c ↦ by
                simpa [cBdy, relativeCellComplexOfMono.Cell.ιSigmaBoundary] using hm (eCell c))
        let eProd := (isLimitSectionSpaceFan hcBdy p gBdy).conePointUniqueUpToIso (limit.isLimit _)
        have : FunctorToTypes.Small.{u} (∂Δ[m] : SSet.{u + 1}) :=
          small_of_finite.{u, u + 1} _ inferInstance
        exact (isInfinityTopos_pi_small (fun c : CellS ↦ ih (cBdy.inj c ≫ gBdy))).of_iso eProd
      -- `sectionSpace p (sigmaStdSimplex ⟶ S)` is a `u`-small product of ∞-topoi.
      have hTopCell : IsInfinityTopos.{u, u + 1}
          (sectionSpace p (relativeCellComplexOfMono.b i0 m ≫ g')) := by
        let gCell := relativeCellComplexOfMono.b i0 m ≫ g'
        let cCell : Cofan (fun _ : CellS ↦ (Δ[m] : SSet.{u + 1})) :=
          Cofan.mk (relativeCellComplexOfMono.sigmaStdSimplex i0 m)
            (fun c ↦ (eCell.symm c).ιSigmaStdSimplex)
        have hcCell : IsColimit cCell :=
          Cofan.IsColimit.mk cCell
            (fun s ↦ Limits.Sigma.desc fun c ↦ s.inj (eCell c))
            (fun s c ↦ by simp [cCell, relativeCellComplexOfMono.Cell.ιSigmaStdSimplex])
            (fun s m' hm ↦
              Limits.Sigma.hom_ext (f := fun _ : relativeCellComplexOfMono.Cell i0 m ↦ (Δ[m] : SSet.{u + 1})) m' _ fun c ↦ by
                simpa [cCell, relativeCellComplexOfMono.Cell.ιSigmaStdSimplex] using hm (eCell c))
        let eProd := (isLimitSectionSpaceFan hcCell p gCell).conePointUniqueUpToIso (limit.isLimit _)
        exact (isInfinityTopos_pi_small (fun c : CellS ↦ hSimplex (cCell.inj c ≫ gCell))).of_iso eProd
      -- Apply `hPull` to the pullback square `hPB`: the right vertical leg is a categorical fibration
      -- (since `l i0 m` is a monomorphism) and both legs are `LTop`-morphisms.
      have hMono_l : Mono (relativeCellComplexOfMono.l i0 m) := inferInstance
      have hp_fib : categoricalFibrations p := hp.isCartesian.categoricalFibrations_of_arbitrary_base
      have hW : relativeCellComplexOfMono.l i0 m ≫ relativeCellComplexOfMono.b i0 m ≫ g' =
          relativeCellComplexOfMono.t i0 m ≫ relativeCellComplexOfMono.r i0 m ≫ g' := by
        rw [← Category.assoc, ← po.w, Category.assoc]
      have hLegR_fib : categoricalFibrations
          (sectionSpaceRestriction (relativeCellComplexOfMono.l i0 m) p
            (relativeCellComplexOfMono.b i0 m ≫ g') ≫ eqToHom (congrArg (sectionSpace p) hW)) :=
        categoricalFibrations.comp_mem _ _
          (categoricalFibrations_sectionSpaceRestriction hp_fib _)
          (categoricalFibrations.of_isIso _)
      have hLegR_ltop : IsLTopMorphism.{u}
          (sectionSpaceRestriction (relativeCellComplexOfMono.l i0 m) p
            (relativeCellComplexOfMono.b i0 m ≫ g') ≫ eqToHom (congrArg (sectionSpace p) hW)) := by
        have : (sectionSpace p (relativeCellComplexOfMono.l i0 m ≫ relativeCellComplexOfMono.b i0 m ≫ g')).Quasicategory :=
          hp.quasicategory_sectionSpace _
        have : (sectionSpace p (relativeCellComplexOfMono.t i0 m ≫ relativeCellComplexOfMono.r i0 m ≫ g')).Quasicategory :=
          hp.quasicategory_sectionSpace _
        exact (isLTopMorphism_sectionSpaceRestriction hp _ _).comp
          (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.of_isIso _))
      have hLegL_ltop : IsLTopMorphism.{u}
          (sectionSpaceRestriction (relativeCellComplexOfMono.t i0 m) p
            (relativeCellComplexOfMono.r i0 m ≫ g')) :=
        isLTopMorphism_sectionSpaceRestriction hp _ _
      exact hPull.of_isPullback_right hPB hTopSk hTopBdy hTopCell hLegR_fib hLegL_ltop hLegR_ltop
  -- Step 2: Express arbitrary `u`-small `K` as the sequential colimit `⨆ n, skeletonOfMono (⊥).ι n`,
  -- so `sectionSpace p f` is the limit of a tower of categorical fibrations and `LTop`-morphisms
  -- between ∞-topoi, then conclude via the Joyal tower homotopy equalizer.
  let i0 : ((⊥ : K.Subcomplex) : SSet.{u + 1}) ⟶ K := (⊥ : K.Subcomplex).ι
  let D : ℕ ⥤ SSet.{u + 1} :=
    { obj := fun n ↦ (skeletonOfMono i0 n : SSet.{u + 1})
      map := fun {m n} h ↦ Subcomplex.homOfLE ((skeletonOfMono i0).monotone (leOfHom h))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let coc : Cocone D :=
    { pt := K
      ι :=
        { app := fun n ↦ (skeletonOfMono i0 n).ι
          naturality := fun _ _ _ ↦ by
            dsimp only [D]
            exact (Subcomplex.homOfLE_ι _).trans (Category.comp_id _).symm } }
  have hCoc : IsColimit coc := by
    have hSup : ⨆ n : ℕ, skeletonOfMono i0 n = ⊤ := iSup_skeletonOfMono i0
    refine
      { desc := fun s ↦
          { app := fun d ↦ TypeCat.ofHom fun x ↦
              (s.ι.app (d.unop.len + 1)).app d ⟨x, by
                have := skeletonOfMono_obj_eq_top i0 (d := d.unop.len) (n := d.unop.len + 1) (Nat.lt_succ_self _)
                change x ∈ (skeletonOfMono i0 (d.unop.len + 1)).obj (op ⦋d.unop.len⦌)
                rw [this]; trivial⟩
            naturality := fun d₁ d₂ φ ↦ by
              apply ConcreteCategory.hom_ext; intro x
              let N := max (d₁.unop.len + 1) (d₂.unop.len + 1)
              have h1 : d₁.unop.len + 1 ≤ N := le_max_left _ _
              have h2 : d₂.unop.len + 1 ≤ N := le_max_right _ _
              have hw1 := ConcreteCategory.congr_hom (congr_app (s.w (homOfLE h1)) d₁)
                ⟨x, by
                  change x ∈ (skeletonOfMono i0 (d₁.unop.len + 1)).obj (op ⦋d₁.unop.len⦌)
                  rw [skeletonOfMono_obj_eq_top i0 (Nat.lt_succ_self _)]; trivial⟩
              have hw2 := ConcreteCategory.congr_hom (congr_app (s.w (homOfLE h2)) d₂)
                ⟨K.map φ x, by
                  change K.map φ x ∈ (skeletonOfMono i0 (d₂.unop.len + 1)).obj (op ⦋d₂.unop.len⦌)
                  rw [skeletonOfMono_obj_eq_top i0 (Nat.lt_succ_self _)]; trivial⟩
              have hnat := ConcreteCategory.congr_hom ((s.ι.app N).naturality φ)
                ⟨x, by
                  change x ∈ (skeletonOfMono i0 N).obj (op ⦋d₁.unop.len⦌)
                  rw [skeletonOfMono_obj_eq_top i0 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1)]; trivial⟩
              exact hw2.symm.trans (hnat.trans (congrArg (s.pt.map φ) hw1)) }
        fac := fun s n ↦ by
          ext d ⟨x, hx⟩
          let N := max n (d.unop.len + 1)
          have h1 : n ≤ N := le_max_left _ _
          have h2 : d.unop.len + 1 ≤ N := le_max_right _ _
          have hw1 := ConcreteCategory.congr_hom (congr_app (s.w (homOfLE h1)) d) ⟨x, hx⟩
          have hw2 := ConcreteCategory.congr_hom (congr_app (s.w (homOfLE h2)) d)
            ⟨x, by
              change x ∈ (skeletonOfMono i0 (d.unop.len + 1)).obj (op ⦋d.unop.len⦌)
              rw [skeletonOfMono_obj_eq_top i0 (Nat.lt_succ_self _)]; trivial⟩
          exact hw2.symm.trans hw1
        uniq := fun s m hm ↦ by
          ext d x
          exact ConcreteCategory.congr_hom (congr_app (hm (d.unop.len + 1)) d)
            ⟨x, by
              change x ∈ (skeletonOfMono i0 (d.unop.len + 1)).obj (op ⦋d.unop.len⦌)
              rw [skeletonOfMono_obj_eq_top i0 (Nat.lt_succ_self _)]; trivial⟩ }
  let Y : ℕᵒᵖ ⥤ SSet.{u + 1} := sectionSpaceDiagram coc p f
  let eLim : sectionSpace p f ≅ limit Y :=
    (isLimitSectionSpaceCone hCoc p f).conePointUniqueUpToIso (limit.isLimit Y)
  have hY_top : ∀ n : ℕ, IsInfinityTopos.{u, u + 1} (Y.obj (op n)) := fun n ↦ by
    have : FunctorToTypes.Small.{u} (skeletonOfMono i0 n : SSet.{u + 1}) :=
      small_of_subcomplex _
    have : (skeletonOfMono i0 n : SSet.{u + 1}).HasDimensionLT n :=
      hasDimensionLT_skeletonOfMono_bot K n
    exact hDim n (coc.ι.app n ≫ f)
  have : ∀ n : ℕ, (Y.obj (op n)).Quasicategory := fun n ↦ (hY_top n).quasicategory
  have hp_fib : categoricalFibrations p := hp.isCartesian.categoricalFibrations_of_arbitrary_base
  have hY_fib : ∀ n : ℕ, categoricalFibrations (Y.map (homOfLE (Nat.le_succ n)).op) := fun n ↦ by
    change categoricalFibrations
      (sectionSpaceRestrictTo p (D.map (homOfLE (Nat.le_succ n))) (coc.w_assoc (homOfLE (Nat.le_succ n)) f))
    rw [sectionSpaceRestrictTo_eq]
    have : Mono (D.map (homOfLE (Nat.le_succ n))) := inferInstance
    exact categoricalFibrations.comp_mem _ _
      (categoricalFibrations_sectionSpaceRestriction hp_fib _)
      (categoricalFibrations.of_isIso _)
  have hY_ltop : ∀ n : ℕ, IsLTopMorphism.{u} (Y.map (homOfLE (Nat.le_succ n)).op) := fun n ↦ by
    change IsLTopMorphism.{u}
      (sectionSpaceRestrictTo p (D.map (homOfLE (Nat.le_succ n))) (coc.w_assoc (homOfLE (Nat.le_succ n)) f))
    rw [sectionSpaceRestrictTo_eq]
    have : (sectionSpace p (coc.ι.app n ≫ f)).Quasicategory := hp.quasicategory_sectionSpace _
    have : (sectionSpace p (D.map (homOfLE (Nat.le_succ n)) ≫ coc.ι.app (n + 1) ≫ f)).Quasicategory :=
      hp.quasicategory_sectionSpace _
    exact (isLTopMorphism_sectionSpaceRestriction hp _ _).comp
      (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.of_isIso _))
  -- Apply `exists_categoricalEquivalence_towerLimit_homotopyEqualizer` and `hPull`!
  have hP_top : IsInfinityTopos.{u, u + 1} (towerProduct Y) :=
    isInfinityTopos_pi_small (fun n ↦ hY_top n.down)
  have hPP_top : IsInfinityTopos.{u, u + 1} (towerProduct Y ⊗ towerProduct Y) := by
    let e : (towerProduct Y ⊗ towerProduct Y) ≅ ∏ᶜ (fun _ : ULift.{u} Bool ↦ towerProduct Y) :=
      { hom := Pi.lift fun b ↦ if b.down then fst _ _ else snd _ _
        inv := lift (Pi.π _ ⟨true⟩) (Pi.π _ ⟨false⟩)
        hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
        inv_hom_id := by
          apply Limits.Pi.hom_ext; intro ⟨b⟩
          cases b <;> simp }
    exact (isInfinityTopos_pi_small (fun _ : ULift.{u} Bool ↦ hP_top)).of_iso e
  have : FunctorToTypes.Small.{u} SSet.coherentIso.{u + 1} := small_coherentIso
  have hJP_top : IsInfinityTopos.{u, u + 1}
      ((ihom SSet.coherentIso.{u + 1}).obj (towerProduct Y)) :=
    isInfinityTopos_functorSimplicialSet_of_small hP_top
  have hE_top : IsInfinityTopos.{u, u + 1} (towerHomotopyEqualizer Y) :=
    hPull.of_isPullback_right (IsPullback.of_hasPullback (towerDiagShift Y) (towerCoherentEval Y))
      hP_top hPP_top hJP_top
      (categoricalFibrations_towerCoherentEval Y)
      (isLTopMorphism_towerDiagShift Y hY_top hY_ltop)
      (isLTopMorphism_towerCoherentEval Y hY_top)
  have hEqTower : categoricalEquivalences (towerToHomotopyEqualizer Y) :=
    exists_categoricalEquivalence_towerLimit_homotopyEqualizer Y hY_fib
  have : (limit Y).Quasicategory := by
    have : (sectionSpace p f).Quasicategory := hp.quasicategory_sectionSpace f
    exact quasicategory_of_iso eLim.symm
  have : (towerHomotopyEqualizer Y).Quasicategory := hE_top.quasicategory
  have hLim_top : IsInfinityTopos.{u, u + 1} (limit Y) :=
    hE_top.of_categoricalEquivalences_target hEqTower
  exact hLim_top.of_iso eLim

/-- **HTT Lemma 6.3.3.2 (literal statement, modulo HTT Proposition 6.3.2.2(1)).**
Let `p : X ⟶ S` be a topos fibration in `SSet.{u + 1}`, where `S` is a
degreewise `u`-small simplicial set. Assuming `PullbackToposHypothesis`
(HTT Proposition 6.3.2.2(1)), the ∞-category `sectionSpace p (𝟙 S)` of sections
of `p` is an ∞-topos. -/
theorem isInfinityTopos_sectionSpace_id_of_pullbackTopos
    (hPull : PullbackToposHypothesis.{u})
    {X S : SSet.{u + 1}} [FunctorToTypes.Small.{u} S] {p : X ⟶ S}
    (hp : IsToposFibration.{u, u + 1} p) :
    IsInfinityTopos.{u, u + 1} (sectionSpace p (𝟙 S)) :=
  isInfinityTopos_sectionSpace_of_pullbackTopos hPull hp (𝟙 S)

end

end HigherToposTheory
