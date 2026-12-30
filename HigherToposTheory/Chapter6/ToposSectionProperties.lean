module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LTopProducts
public import HigherToposTheory.Chapter6.FilteredToposEvaluation
public import HigherToposTheory.Chapter5.CartesianCocartesianAdjoints
public import HigherToposTheory.Chapter5.RightExactInvariance
public import HigherToposTheory.Chapter5.RightExactColimits
public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter5.ProductColimits
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
public import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
public import HigherToposTheory.Chapter7.BasisSheafEquivalence
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences

import all HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Closure properties of ∞-topoi for section spaces of topos fibrations

This module establishes the unconditional closure properties of `IsInfinityTopos` needed
for [HTT Lemma 6.3.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=622):
the terminal ∞-topos `Δ[0]`, functor ∞-topoi `Fun(K, X)` for degreewise-small `K`
(conditions (b) and (c) of Proposition 5.4.7.11 for `LTop`), and `Type u`-indexed
products of ∞-topoi, transported from `isInfinityTopos_pi` (HTT Proposition 6.3.2.1).
Topos fibrations (`IsToposFibration`, HTT Definition 6.3.1.6), their base change
`IsToposFibration.pullback`, and equivalence invariance of `IsInfinityTopos` come from
`HigherToposTheory.Chapter6.ToposFibrations` and
`HigherToposTheory.Chapter6.FilteredToposEvaluation`. The morphism predicate
`IsLTopMorphism` is the one of `HigherToposTheory.Chapter6.LTopSubcategory`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Auxiliary helpers -/

/-- A simplicial set isomorphic to a quasicategory is a quasicategory. -/
theorem quasicategory_of_iso {X Y : SSet.{w}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  let : InnerFibration e.hom := (innerFibration_iff e.hom).2 (innerFibrations.of_isIso e.hom)
  exact SSet.quasicategory_of_innerFibration e.hom

private theorem finite_op {K : SSet.{w}} [K.Finite] : K.op.Finite :=
  ⟨Finite.of_injective _ (SSet.N.opEquiv (X := K)).injective⟩

/-- Every finite simplicial set is degreewise `u`-small. -/
theorem small_of_finite (K : SSet.{w}) (hK : K.Finite) : FunctorToTypes.Small.{u} K := by
  have : K.Finite := hK
  intro d
  obtain ⟨n⟩ := d
  have : Finite (K.obj (op n)) := inferInstance
  exact inferInstance

private def hornVertex {n : ℕ} (i : Fin (n + 3)) (hi0 : 0 < i) (hin : i < Fin.last (n + 2))
    (v : Fin (n + 3)) : (horn (n + 2) i : SSet.{w}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm v, (SSet.mem_horn_iff_notMem_range _ i).2 <| by
    by_cases hv : v = 0
    · refine ⟨Fin.last (n + 2), Fin.ne_of_val_ne (by simp; omega), ?_⟩
      rintro ⟨t, ht⟩
      have ht0 : t = 0 := Fin.eq_zero t
      subst ht0; subst hv
      change (0 : Fin (n + 3)) = Fin.last (n + 2) at ht
      exact Fin.ne_of_val_ne (by simp) ht
    · refine ⟨0, Fin.ne_of_val_ne (by omega), ?_⟩
      rintro ⟨t, ht⟩
      have ht0 : t = 0 := Fin.eq_zero t
      subst ht0
      change v = 0 at ht
      exact hv ht⟩

private theorem isIso_homMk_ofEq_iff {C : SSet.{w}} {x y x' y' : C _⦋0⦌}
    (e : SSet.Edge x y) (hx : x = x') (hy : y = y') :
    IsIso (SSet.HomotopyCategory.homMk (e.ofEq hx hy)) ↔
      IsIso (SSet.HomotopyCategory.homMk e) := by
  subst hx; subst hy; rfl

/-! ### Limits and colimits in ∞-topoi (at ambient level `u + 1`) -/

/-- `PresheafAmbient.presheaves.{u, u + 1} C` is canonically isomorphic to
`printedPresheaves C`. -/
def presheavesAmbientSelfIso (C : SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
  uliftFunctorSelfIso.{u + 1} (printedPresheaves C)

set_option backward.isDefEq.respectTransparency false in
/-- An ∞-topos in `SSet.{u + 1}` admits all `u`-small limits. -/
theorem IsInfinityTopos.exists_smallLimitDiagram {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : K ⟶ X) :
    ∃ c : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, _, _⟩ := hX
  let e := presheavesAmbientSelfIso C
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  let : (printedPresheaves C).Quasicategory := quasicategory_of_iso e.symm
  refine ReflectiveTargetLimits.exists_target_limit hAdj hR (fun p ↦ ?_) q
  obtain ⟨c, hc, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves (p ≫ e.hom)).1
  refine ⟨c ≫ e.inv, ?_,
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hlim⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ e.inv) hc).trans (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]))

set_option backward.isDefEq.respectTransparency false in
/-- An ∞-topos in `SSet.{u + 1}` admits all `u`-small colimits. -/
theorem IsInfinityTopos.exists_smallColimitDiagram {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (q : K ⟶ X) :
    ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = q ∧ IsColimitDiagram c := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, _, _⟩ := hX
  let e := presheavesAmbientSelfIso C
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  let : (printedPresheaves C).Quasicategory := quasicategory_of_iso e.symm
  obtain ⟨c, hc, hcol⟩ := (exists_limitAndColimitDiagrams_presheaves ((q ≫ R) ≫ e.hom)).2
  have hc' : simplicialJoinInl K Δ[0] ≫ (c ≫ e.inv) = q ≫ R :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.inv) hc).trans (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]))
  obtain ⟨_, _, _, E, _, _, _, hq, hcolE⟩ := hAdj.localizationColimit hR q (c ≫ e.inv) hc'
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) c).2 hcol)
  exact ⟨SSet.ι₁ ≫ E, hq, hcolE⟩

set_option backward.isDefEq.respectTransparency false in
/-- Dual of HTT Remark 5.3.2.3: if `X` admits finite limits, then `F : X ⟶ Y` is
left exact iff it preserves finite limit diagrams. -/
theorem isLeftExact_iff_preservesFiniteLimits {X Y : SSet.{w}}
    [X.Quasicategory] [Y.Quasicategory]
    (hX : ∀ ⦃K : SSet.{w}⦄, K.Finite → ∀ q : K ⟶ X,
      ∃ c : simplicialLeftCone K ⟶ X,
        simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c)
    (F : X ⟶ Y) :
    IsLeftExact F ↔ ∀ ⦃K : SSet.{w}⦄, K.Finite →
      ∀ ⦃c : simplicialJoin (Δ[0] : SSet.{w}) K ⟶ X⦄, IsLimitDiagram c → IsLimitDiagram (c ≫ F) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hClosed : IsKappaClosed X.op Cardinal.aleph0.{w} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} hK p ↦ ?_⟩
    have : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
    have : K.op.Finite := finite_op
    let p' : K.op ⟶ X := opFunctor.map p ≫ (SSet.opEquivalence.counitIso.app X).hom
    obtain ⟨c, hc, hlim⟩ := hX inferInstance p'
    let eK : K ≅ K.op.op := (SSet.opEquivalence.counitIso.app K).symm
    let c' : simplicialRightCone K ⟶ X.op :=
      simplicialRightConeFunctor.map eK.hom ≫ (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map c
    have hc'_base : simplicialRightConeDiagram.app K ≫ c' = p := by
      have h1 : simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map eK.hom =
          eK.hom ≫ simplicialRightConeDiagram.app K.op.op :=
        (simplicialRightConeDiagram.naturality eK.hom).symm
      have h2 : simplicialRightConeDiagram.app K.op.op ≫ (simplicialLeftConeOpIso K.op).inv =
          opFunctor.map (simplicialLeftConeDiagram.app K.op) :=
        simplicialLeftConeOpIso_inv_diagram K.op
      calc simplicialRightConeDiagram.app K ≫
            simplicialRightConeFunctor.map eK.hom ≫ (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map c
          = (simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map eK.hom) ≫
              (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map c := (Category.assoc _ _ _).symm
        _ = eK.hom ≫ (simplicialRightConeDiagram.app K.op.op ≫
              (simplicialLeftConeOpIso K.op).inv) ≫ opFunctor.map c := by
                rw [h1, Category.assoc, Category.assoc]
        _ = eK.hom ≫ opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ c) := by
              rw [h2, ← Functor.map_comp]
        _ = eK.hom ≫ opFunctor.map (opFunctor.map p ≫ (SSet.opEquivalence.counitIso.app X).hom) := by
              rw [hc]
        _ = p := by
              ext d x
              rfl
    have hc'_col : IsColimitDiagram c' := by
      have hcol0 : IsColimitDiagram (oppositeLimitConeDiagram c) :=
        (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hlim
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) _).1 hcol0
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c', hc'_base⟩,
      (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
    simpa only [Equiv.apply_symm_apply] using hc'_col
  rw [IsLeftExact, isKappaLeftExact_iff_op]
  change IsRightExact (opFunctor.map F) ↔ _
  rw [isRightExact_iff_preservesFiniteColimits hClosed]
  constructor
  · intro h K hK c hc
    have : K.Finite := hK
    have hKop : K.op.Finite := finite_op
    rw [isLimitDiagram_iff_isColimitDiagram_opposite]
    have hcomp : oppositeLimitConeDiagram (c ≫ F) =
        oppositeLimitConeDiagram c ≫ opFunctor.map F := by
      simp [oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
    rw [hcomp]
    exact h hKop ((isLimitDiagram_iff_isColimitDiagram_opposite c).1 hc)
  · intro h K hK c hc
    have : K.Finite := hK
    have hKop : K.op.Finite := finite_op
    let eK : K.op.op ≅ K := SSet.opEquivalence.counitIso.app K
    let c₀ : simplicialLeftCone K.op ⟶ X :=
      (SSet.opEquivalence.counitIso.app (simplicialLeftCone K.op)).inv ≫
        opFunctor.map ((simplicialLeftConeOpIso K.op).hom ≫ simplicialRightConeFunctor.map eK.hom ≫ c) ≫
        (SSet.opEquivalence.counitIso.app X).hom
    have hc₀ : oppositeLimitConeDiagram c₀ = simplicialRightConeFunctor.map eK.hom ≫ c := by
      have hinv : opFunctor.map c₀ =
          (simplicialLeftConeOpIso K.op).hom ≫ simplicialRightConeFunctor.map eK.hom ≫ c := by
        ext d x; rfl
      change (simplicialLeftConeOpIso K.op).inv ≫ opFunctor.map c₀ = _
      rw [hinv, Iso.inv_hom_id_assoc]
    have hlim₀ : IsLimitDiagram c₀ := by
      rw [isLimitDiagram_iff_isColimitDiagram_opposite, hc₀]
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) c).1 hc
    have hlimF : IsLimitDiagram (c₀ ≫ F) := h hKop hlim₀
    have hcomp : oppositeLimitConeDiagram (c₀ ≫ F) =
        simplicialRightConeFunctor.map eK.hom ≫ (c ≫ opFunctor.map F) := by
      calc oppositeLimitConeDiagram (c₀ ≫ F)
          = oppositeLimitConeDiagram c₀ ≫ opFunctor.map F := by
              simp [oppositeLimitConeDiagram, Functor.map_comp, Category.assoc]
        _ = simplicialRightConeFunctor.map eK.hom ≫ (c ≫ opFunctor.map F) := by
              rw [hc₀, Category.assoc]
    have hcolF := (isLimitDiagram_iff_isColimitDiagram_opposite _).1 hlimF
    rw [hcomp] at hcolF
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eK.hom) (c ≫ opFunctor.map F)).2 hcolF

/-- Every ∞-topos in `SSet.{u + 1}` admits all finite limits. -/
theorem IsInfinityTopos.exists_finiteLimitDiagram {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) ⦃K : SSet.{u + 1}⦄ (hK : K.Finite) (q : K ⟶ X) :
    ∃ c : simplicialLeftCone K ⟶ X,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c := by
  let : FunctorToTypes.Small.{u} K := small_of_finite.{u, u + 1} K hK
  exact hX.exists_smallLimitDiagram q

/-! ### The terminal ∞-topos `Δ[0]` -/

set_option backward.isDefEq.respectTransparency false in
/-- `Δ[0]` is an ∞-topos, presented by presheaves on the empty simplicial set. -/
theorem isInfinityTopos_stdSimplex_zero :
    IsInfinityTopos.{u, u + 1} (Δ[0] : SSet.{u + 1}) := by
  let B : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty (B.obj d) :=
    ⟨fun x ↦ x.property⟩
  have hB : B.Quasicategory := by
    refine ⟨fun n i σ hi0 hin ↦ ?_⟩
    exact False.elim ((hEmpty (op ⦋0⦌)).false (σ.app (op ⦋0⦌) (hornVertex i hi0 hin 0)))
  have hTermPresheaf : IsTerminal (printedPresheaves B) := by
    refine IsTerminal.ofUniqueHom (fun K ↦ curry
      { app := fun d ↦ TypeCat.ofHom fun x ↦ False.elim ((hEmpty _).false x.1.down)
        naturality := fun _ _ _ ↦ by ext x; exact False.elim ((hEmpty _).false x.1.down) })
      (fun K m ↦ by
        apply uncurry_injective
        ext d x
        exact False.elim ((hEmpty _).false x.1.down))
  let e : PresheafAmbient.presheaves.{u, u + 1} B ≅ (Δ[0] : SSet.{u + 1}) :=
    presheavesAmbientSelfIso B ≪≫ hTermPresheaf.uniqueUpToIso stdSimplex.isTerminalObj₀
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : (PresheafAmbient.presheaves.{u, u + 1} B).Quasicategory := quasicategory_of_iso e
  refine ⟨B, hB, e.hom, e.inv,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [e.hom_inv_id]; exact AreHomotopic.refl _)
      (by rw [e.inv_hom_id]; exact AreHomotopic.refl _),
    ((SimplicialMap.isGeometricEquivalence_iff e.inv).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1,
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom),
    Cardinal.aleph0.{u}, ?_⟩
  refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
  · intro K _ _ d
    let : (printedPresheaves B).Quasicategory :=
      quasicategory_of_iso (presheavesAmbientSelfIso B).symm
    obtain ⟨c', hc', hcol'⟩ := (exists_limitAndColimitDiagrams_presheaves
      (d ≫ (presheavesAmbientSelfIso B).hom)).2
    refine ⟨c' ≫ (presheavesAmbientSelfIso B).inv, ?_,
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (presheavesAmbientSelfIso B).inv) c').2
        hcol'⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (presheavesAmbientSelfIso B).inv) hc').trans
        (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  · intro K _ _ c hc
    have hcomp : c ≫ e.hom ≫ e.inv = c := by rw [e.hom_inv_id, Category.comp_id]
    exact hcomp.symm ▸ hc

/-! ### Functor ∞-topoi `Fun(K, X)` (HTT 5.4.7.11(b)-(c) for `LTop`) -/

/-- Evaluation at a vertex of `K` on `Fun(K, X)` is an `LTop`-morphism whenever
`X` is an ∞-topos. -/
theorem isLTopMorphism_evalAtVertex {K X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (k : K _⦋0⦌) :
    IsLTopMorphism.{u} (evalAtVertex k X : (ihom K).obj X ⟶ X) := by
  let : X.Quasicategory := hX.quasicategory
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  refine ⟨fun {J} hSmall c hc ↦ ?_, fun J hJ c hc ↦ ?_⟩
  · have : FunctorToTypes.Small.{u} J := hSmall
    exact (isColimitDiagram_functorSimplicialSet_iff c (fun a ↦
      hX.exists_smallColimitDiagram (K := J)
        ((simplicialRightConeDiagram.app J ≫ c) ≫ evalAtVertex a X))).1 hc k
  · exact (isLimitDiagram_functor_iff c (fun a ↦
      hX.exists_finiteLimitDiagram hJ ((simplicialLeftConeDiagram.app J ≫ c) ≫ evalAtVertex a X))).1
      hc k

/-- A functor `G : Z ⟶ Fun(K, X)` from a finitely complete quasicategory into
`Fun(K, X)` for an ∞-topos `X` is an `LTop`-morphism iff every vertex
evaluation `G ≫ evalAtVertex k X` is an `LTop`-morphism. -/
theorem isLTopMorphism_into_functorSimplicialSet_iff {Z K X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (G : Z ⟶ (ihom K).obj X) :
    IsLTopMorphism.{u} G ↔
      ∀ k : K _⦋0⦌, IsLTopMorphism.{u} (G ≫ evalAtVertex k X) := by
  let : X.Quasicategory := hX.quasicategory
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  constructor
  · intro hG k
    exact hG.comp (isLTopMorphism_evalAtVertex hX k)
  · intro h
    refine ⟨fun {J} hSmall c hc ↦ ?_, fun J _ c hc ↦ ?_⟩
    · have : FunctorToTypes.Small.{u} J := hSmall
      refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ G) (fun k ↦
        hX.exists_smallColimitDiagram (K := J) _)).2 (fun k ↦ ?_)
      have h1 : (c ≫ G) ≫ evalAtVertex k X = c ≫ (G ≫ evalAtVertex k X) := Category.assoc c G _
      exact h1.symm ▸ (h k).1 c hc
    · apply isLimitDiagram_functor_of_pointwise
      intro k
      have h1 : (c ≫ G) ≫ evalAtVertex k X = c ≫ (G ≫ evalAtVertex k X) := Category.assoc c G _
      exact h1.symm ▸ (h k).2 J c hc

/-- Postcomposition by a categorical equivalence on `Fun(K, -)` is a categorical
equivalence of quasicategories. -/
private theorem categoricalEquivalences_ihom_map {K C D : SSet.{w}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f) :
    categoricalEquivalences ((ihom K).map f) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (SimplicialMap.IsCategoricalEquivalence.functorSimplicialSet_postcomp
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 hf) K)

/-- A localization unit on `P` lifts pointwise to `Fun(K, P)`. -/
private def ihomLocalizationUnit {K P : SSet.{w}} {M : P ⟶ P} (η : LocalizationUnit M) :
    LocalizationUnit ((ihom K).map M) :=
  simplicialHomotopyOfCylinder
    (curry ((α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
      ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ η.h))
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h0' : (K ◁ (SSet.ι₀ : (ihom K).obj P ⟶ (ihom K).obj P ⊗ Δ[1])) ≫
          (α_ K ((ihom K).obj P) Δ[1]).inv ≫ ((ihom.ev K).app P ▷ Δ[1]) =
          (ihom.ev K).app P ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · have hf : (K ◁ (SSet.ι₀ : (ihom K).obj P ⟶ (ihom K).obj P ⊗ Δ[1])) ≫
              (α_ K ((ihom K).obj P) Δ[1]).inv ≫ fst (K ⊗ (ihom K).obj P) Δ[1] =
              𝟙 (K ⊗ (ihom K).obj P) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          calc ((K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
                ((ihom.ev K).app P ▷ Δ[1])) ≫ fst P Δ[1]
              = ((K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
                  fst (K ⊗ (ihom K).obj P) Δ[1]) ≫ (ihom.ev K).app P := by
                    simp only [Category.assoc, whiskerRight_fst]; rfl
            _ = (ihom.ev K).app P := by rw [hf, Category.id_comp]
            _ = ((ihom.ev K).app P ≫ SSet.ι₀) ≫ fst P Δ[1] := by simp [SSet.ι₀]
        · simp [SSet.ι₀, SSet.comp_const]
      calc (K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
            ((ihom.ev K).app P ▷ Δ[1]) ≫ η.h
          = ((K ◁ SSet.ι₀) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
              ((ihom.ev K).app P ▷ Δ[1])) ≫ η.h := by simp only [Category.assoc]
        _ = (ihom.ev K).app P ≫ SSet.ι₀ ≫ η.h := by rw [h0', Category.assoc]
        _ = (ihom.ev K).app P := by rw [η.h₀]; exact Category.comp_id _
        _ = uncurry (𝟙 ((ihom K).obj P)) := by rw [uncurry_eq, whiskerLeft_id, Category.id_comp])
    (by
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h1' : (K ◁ (SSet.ι₁ : (ihom K).obj P ⟶ (ihom K).obj P ⊗ Δ[1])) ≫
          (α_ K ((ihom K).obj P) Δ[1]).inv ≫ ((ihom.ev K).app P ▷ Δ[1]) =
          (ihom.ev K).app P ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · have hf : (K ◁ (SSet.ι₁ : (ihom K).obj P ⟶ (ihom K).obj P ⊗ Δ[1])) ≫
              (α_ K ((ihom K).obj P) Δ[1]).inv ≫ fst (K ⊗ (ihom K).obj P) Δ[1] =
              𝟙 (K ⊗ (ihom K).obj P) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          calc ((K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
                ((ihom.ev K).app P ▷ Δ[1])) ≫ fst P Δ[1]
              = ((K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
                  fst (K ⊗ (ihom K).obj P) Δ[1]) ≫ (ihom.ev K).app P := by
                    simp only [Category.assoc, whiskerRight_fst]; rfl
            _ = (ihom.ev K).app P := by rw [hf, Category.id_comp]
            _ = ((ihom.ev K).app P ≫ SSet.ι₁) ≫ fst P Δ[1] := by simp [SSet.ι₁]
        · simp [SSet.ι₁, SSet.comp_const]
      calc (K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
            ((ihom.ev K).app P ▷ Δ[1]) ≫ η.h
          = ((K ◁ SSet.ι₁) ≫ (α_ K ((ihom K).obj P) Δ[1]).inv ≫
              ((ihom.ev K).app P ▷ Δ[1])) ≫ η.h := by simp only [Category.assoc]
        _ = (ihom.ev K).app P ≫ SSet.ι₁ ≫ η.h := by rw [h1', Category.assoc]
        _ = (ihom.ev K).app P ≫ M := by rw [η.h₁]
        _ = uncurry ((ihom K).map M) := by
              rw [uncurry_eq]
              exact ((ihom.ev K).naturality M).symm)

private theorem ihomLocalizationUnit_eval {K P : SSet.{w}} {M : P ⟶ P} (η : LocalizationUnit M)
    (k : K _⦋0⦌) :
    (ihomLocalizationUnit (K := K) η).h ≫ evalAtVertex k P =
      (evalAtVertex k P ▷ (Δ[1] : SSet.{w})) ≫ η.h := by
  rw [comp_evalAtVertex]
  have hu : uncurry (ihomLocalizationUnit (K := K) η).h =
      (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
        ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ η.h :=
    uncurry_curry _
  rw [hu]
  have hev : lift (SSet.const k) (fst ((ihom K).obj P) (Δ[1] : SSet.{w})) ≫ (ihom.ev K).app P =
      fst ((ihom K).obj P) (Δ[1] : SSet.{w}) ≫ evalAtVertex k P := by
    rw [comp_evalAtVertex, uncurry_eq, ← Category.assoc]
    congr 1
  have hl : lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
      (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫ ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) =
      evalAtVertex k P ▷ (Δ[1] : SSet.{w}) := by
    apply CartesianMonoidalCategory.hom_ext
    · have hl1 : lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
          (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
            ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ fst P (Δ[1] : SSet.{w}) =
          lift (SSet.const k) (fst ((ihom K).obj P) (Δ[1] : SSet.{w})) ≫ (ihom.ev K).app P := by
        rw [whiskerRight_fst, ← Category.assoc, ← Category.assoc]
        congr 1
      calc (lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
            (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
              ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w}))) ≫ fst P (Δ[1] : SSet.{w})
          = lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
              (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
                ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ fst P (Δ[1] : SSet.{w}) := by
                  simp only [Category.assoc]
        _ = lift (SSet.const k) (fst ((ihom K).obj P) (Δ[1] : SSet.{w})) ≫ (ihom.ev K).app P := hl1
        _ = fst ((ihom K).obj P) (Δ[1] : SSet.{w}) ≫ evalAtVertex k P := hev
        _ = (evalAtVertex k P ▷ (Δ[1] : SSet.{w})) ≫ fst P (Δ[1] : SSet.{w}) :=
              (whiskerRight_fst _ _).symm
    · simp
  calc lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
        (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫ ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w})) ≫ η.h
      = (lift (SSet.const k) (𝟙 ((ihom K).obj P ⊗ (Δ[1] : SSet.{w}))) ≫
          (α_ K ((ihom K).obj P) (Δ[1] : SSet.{w})).inv ≫
            ((ihom.ev K).app P ▷ (Δ[1] : SSet.{w}))) ≫ η.h := by simp only [Category.assoc]
    _ = (evalAtVertex k P ▷ (Δ[1] : SSet.{w})) ≫ η.h := by rw [hl]

private theorem isEquivalenceEdge_of_edge {C : SSet.{w}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : SSet.Edge x y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) ↔ IsIso (SSet.HomotopyCategory.homMk e) := by
  unfold IsEquivalenceEdge
  have h1 : Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)) =
      e.ofEq (by simp [e.src_eq]) (by simp [e.tgt_eq]) := by
    apply Edge.ext
    exact Equiv.apply_symm_apply _ _
  rw [h1, isIso_homMk_ofEq_iff]

private theorem ihomLocalizationUnit_hasInvertibleWhiskerings {K P : SSet.{w}} [P.Quasicategory]
    {M : P ⟶ P} (η : LocalizationUnit M) (hη : η.HasInvertibleWhiskerings) :
    (ihomLocalizationUnit (K := K) η).HasInvertibleWhiskerings := by
  let : ((ihom K).obj P).Quasicategory := functorSimplicialSet_quasicategory K P
  intro f
  constructor
  · rw [← isEquivalenceEdge_of_edge, isEquivalenceEdge_iff_pointwise]
    intro k
    have heq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{w})) ≫
        uncurry (SSet.yonedaEquiv.symm (((ihomLocalizationUnit (K := K) η).app f).map
          ((ihom K).map M)).edge) =
        SSet.yonedaEquiv.symm ((η.app ((evalAtVertex k P).app (op ⦋0⦌) f)).map M).edge := by
      rw [← comp_evalAtVertex]
      rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
      calc (IntervalCorrespondence.intervalEdge f ≫ (ihomLocalizationUnit (K := K) η).h ≫
              (ihom K).map M) ≫ evalAtVertex k P
          = IntervalCorrespondence.intervalEdge f ≫ (ihomLocalizationUnit (K := K) η).h ≫
              ((ihom K).map M ≫ evalAtVertex k P) := by simp only [Category.assoc]
        _ = IntervalCorrespondence.intervalEdge f ≫
              ((ihomLocalizationUnit (K := K) η).h ≫ evalAtVertex k P) ≫ M := by
                rw [ihom_map_comp_evalAtVertex]; simp only [Category.assoc]
        _ = (IntervalCorrespondence.intervalEdge f ≫ (evalAtVertex k P ▷ (Δ[1] : SSet.{w}))) ≫
              η.h ≫ M := by rw [ihomLocalizationUnit_eval]; simp only [Category.assoc]
        _ = (IntervalCorrespondence.intervalEdge ((evalAtVertex k P).app (op ⦋0⦌) f) ≫ η.h) ≫ M := by
              rw [← Category.assoc]
              congr 2
              apply CartesianMonoidalCategory.hom_ext <;>
                simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [heq, isEquivalenceEdge_of_edge]
    exact (hη ((evalAtVertex k P).app (op ⦋0⦌) f)).1
  · rw [← isEquivalenceEdge_of_edge, isEquivalenceEdge_iff_pointwise]
    intro k
    have heq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{w})) ≫
        uncurry (SSet.yonedaEquiv.symm ((ihomLocalizationUnit (K := K) η).app
          (((ihom K).map M).app (op ⦋0⦌) f)).edge) =
        SSet.yonedaEquiv.symm (η.app (M.app (op ⦋0⦌) ((evalAtVertex k P).app (op ⦋0⦌) f))).edge := by
      rw [← comp_evalAtVertex]
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
      have hv : (evalAtVertex k P).app (op ⦋0⦌) (((ihom K).map M).app (op ⦋0⦌) f) =
          M.app (op ⦋0⦌) ((evalAtVertex k P).app (op ⦋0⦌) f) :=
        ConcreteCategory.congr_hom (congr_app (ihom_map_comp_evalAtVertex k M) (op ⦋0⦌)) f
      rw [← hv]
      calc (IntervalCorrespondence.intervalEdge (((ihom K).map M).app (op ⦋0⦌) f) ≫
              (ihomLocalizationUnit (K := K) η).h) ≫ evalAtVertex k P
          = IntervalCorrespondence.intervalEdge (((ihom K).map M).app (op ⦋0⦌) f) ≫
              ((ihomLocalizationUnit (K := K) η).h ≫ evalAtVertex k P) := Category.assoc _ _ _
        _ = (IntervalCorrespondence.intervalEdge (((ihom K).map M).app (op ⦋0⦌) f) ≫
              (evalAtVertex k P ▷ (Δ[1] : SSet.{w}))) ≫ η.h := by
                rw [ihomLocalizationUnit_eval, Category.assoc]
        _ = IntervalCorrespondence.intervalEdge
              ((evalAtVertex k P).app (op ⦋0⦌) (((ihom K).map M).app (op ⦋0⦌) f)) ≫ η.h := by
                congr 1
                apply CartesianMonoidalCategory.hom_ext <;>
                  simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [heq, isEquivalenceEdge_of_edge]
    exact (hη ((evalAtVertex k P).app (op ⦋0⦌) f)).2

/-- A vertex `x` of `P` belongs to `essentialImageProperty M` (for a localization
unit `η` with invertible whiskerings) iff `η.app x` is an isomorphism in `hP`. -/
private theorem mem_essentialImageProperty_iff_isIso_app {P : SSet.{w}} [P.Quasicategory]
    {M : P ⟶ P} (η : LocalizationUnit M) (hη : η.HasInvertibleWhiskerings) (x : P _⦋0⦌) :
    essentialImageProperty M (SSet.HomotopyCategory.mk x) ↔
      IsIso (SSet.HomotopyCategory.homMk (η.app x)) := by
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    obtain ⟨η', hη', hEq⟩ := η.exists_adjunctionUnit_of_hasInvertibleWhiskerings hη
    let a := ordinaryAdjunction η' hη'
    have hff := (isFullyFaithful_fullSubcategory_ι (essentialImageProperty M)).ordinary
    obtain ⟨ff⟩ := hff
    let : (SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).Full := ff.full
    have : (SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).Faithful := ff.faithful
    have : IsIso a.counit := inferInstance
    let z : (essentialImageSubcategory M : SSet.{w}) _⦋0⦌ :=
      ⟨x, (mem_fullSubcategory_obj_zero _ _).2 ⟨y, ⟨e⟩⟩⟩
    have htri := a.right_triangle_components (SSet.HomotopyCategory.mk z)
    have hIsoUnit : IsIso (a.unit.app ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).obj
        (SSet.HomotopyCategory.mk z))) := by
      have : IsIso ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).map
          (a.counit.app (SSet.HomotopyCategory.mk z))) := inferInstance
      have h1 : IsIso (a.unit.app ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).obj
          (SSet.HomotopyCategory.mk z)) ≫
          (SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).map
            (a.counit.app (SSet.HomotopyCategory.mk z))) := by
        rw [htri]; exact IsIso.id _
      exact IsIso.of_isIso_comp_right
        (a.unit.app ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).obj
          (SSet.HomotopyCategory.mk z)))
        ((SSet.mapHomotopyCategory (essentialImageSubcategory M).ι).map
          (a.counit.app (SSet.HomotopyCategory.mk z)))
    have hcomp : a.unit.app (SSet.HomotopyCategory.mk x) =
        SSet.HomotopyCategory.homMk (η'.component x) := ordinaryAdjunction_unit_app η' hη' x
    have hM : ((toEssentialImage M ≫ (essentialImageSubcategory M).ι).app (op ⦋0⦌) x) =
        M.app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (congr_app (toEssentialImage_ι M) (op ⦋0⦌)) x
    have hEdgeEq : η'.component x = (η.app x).ofEq rfl hM.symm := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [AdjunctionUnitTransformation.component_yoneda]
      change IntervalCorrespondence.intervalEdge x ≫ η'.h = SSet.yonedaEquiv.symm (η.app x).edge
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, hEq]
    have hIso' : IsIso (SSet.HomotopyCategory.homMk (η'.component x)) := by
      rw [← hcomp]
      exact hIsoUnit
    rw [hEdgeEq, isIso_homMk_ofEq_iff] at hIso'
    exact hIso'
  · intro hiso
    exact ⟨SSet.HomotopyCategory.mk x, ⟨(asIso (SSet.HomotopyCategory.homMk (η.app x))).symm⟩⟩

/-- For a localization unit `η` on `P`, `Fun(K, essIm M)` is isomorphic to
`essIm (Fun(K, M))` over `Fun(K, P)`. -/
private def ihomEssentialImageIso {K P : SSet.{w}} [P.Quasicategory]
    {M : P ⟶ P} (η : LocalizationUnit M) (hη : η.HasInvertibleWhiskerings) :
    (ihom K).obj (essentialImageSubcategory M : SSet.{w}) ≅
      (essentialImageSubcategory ((ihom K).map M) : SSet.{w}) := by
  let : ((ihom K).obj P).Quasicategory := functorSimplicialSet_quasicategory K P
  have hηK := ihomLocalizationUnit_hasInvertibleWhiskerings (K := K) η hη
  have hmem (f : ((ihom K).obj P) _⦋0⦌) :
      essentialImageProperty ((ihom K).map M) (SSet.HomotopyCategory.mk f) ↔
        ∀ k : K _⦋0⦌, essentialImageProperty M
          (SSet.HomotopyCategory.mk ((evalAtVertex k P).app (op ⦋0⦌) f)) := by
    rw [mem_essentialImageProperty_iff_isIso_app (ihomLocalizationUnit (K := K) η) hηK f,
      ← isEquivalenceEdge_of_edge, isEquivalenceEdge_iff_pointwise]
    refine forall_congr' fun k ↦ ?_
    rw [mem_essentialImageProperty_iff_isIso_app η hη, ← isEquivalenceEdge_of_edge]
    have heq : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{w})) ≫
        uncurry (SSet.yonedaEquiv.symm ((ihomLocalizationUnit (K := K) η).app f).edge) =
        SSet.yonedaEquiv.symm (η.app ((evalAtVertex k P).app (op ⦋0⦌) f)).edge := by
      rw [← comp_evalAtVertex]
      dsimp only [LocalizationUnit.app]
      rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
      calc (IntervalCorrespondence.intervalEdge f ≫ (ihomLocalizationUnit (K := K) η).h) ≫
              evalAtVertex k P
          = IntervalCorrespondence.intervalEdge f ≫
              ((ihomLocalizationUnit (K := K) η).h ≫ evalAtVertex k P) := Category.assoc _ _ _
        _ = (IntervalCorrespondence.intervalEdge f ≫ (evalAtVertex k P ▷ (Δ[1] : SSet.{w}))) ≫ η.h := by
              rw [ihomLocalizationUnit_eval, Category.assoc]
        _ = IntervalCorrespondence.intervalEdge ((evalAtVertex k P).app (op ⦋0⦌) f) ≫ η.h := by
              congr 1
              apply CartesianMonoidalCategory.hom_ext <;>
                simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [heq]
  have hrange : ∀ {d : SimplexCategoryᵒᵖ} (x : ((ihom K).obj P).obj d),
      (∃ y : ((ihom K).obj (essentialImageSubcategory M : SSet.{w})).obj d,
        ((ihom K).map (essentialImageSubcategory M).ι).app d y = x) ↔
      x ∈ (essentialImageSubcategory ((ihom K).map M)).obj d := by
    intro d x
    obtain ⟨n⟩ := d
    rw [mem_fullSubcategory_obj]
    constructor
    · rintro ⟨y, rfl⟩ i
      have h' : essentialImageProperty ((ihom K).map M)
          (SSet.HomotopyCategory.mk (((ihom K).map (essentialImageSubcategory M).ι).app (op ⦋0⦌)
            (((ihom K).obj (essentialImageSubcategory M : SSet.{w})).map i.op y))) := by
        rw [hmem]
        intro k
        have hv : (evalAtVertex k P).app (op ⦋0⦌)
            (((ihom K).map (essentialImageSubcategory M).ι).app (op ⦋0⦌)
              (((ihom K).obj (essentialImageSubcategory M : SSet.{w})).map i.op y)) =
            (essentialImageSubcategory M).ι.app (op ⦋0⦌)
              ((evalAtVertex k (essentialImageSubcategory M : SSet.{w})).app (op ⦋0⦌)
                (((ihom K).obj (essentialImageSubcategory M : SSet.{w})).map i.op y)) :=
          ConcreteCategory.congr_hom (congr_app (ihom_map_comp_evalAtVertex k
            (essentialImageSubcategory M).ι) (op ⦋0⦌)) _
        rw [hv]
        exact (mem_fullSubcategory_obj_zero _ _).1
          (((evalAtVertex k (essentialImageSubcategory M : SSet.{w})).app (op ⦋0⦌) _).property)
      have hnat := ConcreteCategory.congr_hom
        (((ihom K).map (essentialImageSubcategory M).ι).naturality i.op) y
      exact hnat ▸ h'
    · intro hx
      let f : K ⊗ stdSimplex.obj n ⟶ P := uncurry (SSet.yonedaEquiv.symm x)
      have hf : Subcomplex.range f ≤ essentialImageSubcategory M := by
        intro d' z hz
        obtain ⟨p, rfl⟩ := hz
        obtain ⟨m⟩ := d'
        rw [mem_fullSubcategory_obj]
        intro j
        let p₀ : (K ⊗ stdSimplex.obj n) _⦋0⦌ := (K ⊗ stdSimplex.obj n).map j.op p
        let k₀ : K _⦋0⦌ := (fst K (stdSimplex.obj n)).app (op ⦋0⦌) p₀
        let i₀ : ⦋0⦌ ⟶ n := stdSimplex.objEquiv ((snd K (stdSimplex.obj n)).app (op ⦋0⦌) p₀)
        have hxj := (hmem (((ihom K).obj P).map i₀.op x)).1 (hx i₀) k₀
        have heval : (evalAtVertex k₀ P).app (op ⦋0⦌) (((ihom K).obj P).map i₀.op x) =
            P.map j.op (f.app (op m) p) := by
          have h1 : SSet.yonedaEquiv.symm (((ihom K).obj P).map i₀.op x) =
              stdSimplex.map i₀ ≫ SSet.yonedaEquiv.symm x := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
            exact (ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm x).naturality i₀.op)
              (stdSimplex.objEquiv.symm (𝟙 n))).symm
          have h2 : SSet.yonedaEquiv.symm (P.map j.op (f.app (op m) p)) =
              SSet.yonedaEquiv.symm p₀ ≫ f := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
            simpa only [ConcreteCategory.comp_apply] using
              (ConcreteCategory.congr_hom (f.naturality j.op) p).symm
          apply SSet.yonedaEquiv.symm.injective
          rw [h2]
          have hpair : SSet.yonedaEquiv.symm p₀ =
              lift (SSet.const k₀) (stdSimplex.map i₀) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_fst, SSet.yonedaEquiv_const]
            · apply SSet.yonedaEquiv.injective
              rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, lift_snd]
              exact (stdSimplex.objEquiv.symm_apply_apply _).symm
          rw [hpair]
          have h3 : lift (SSet.const k₀) (stdSimplex.map i₀) ≫ f =
              (stdSimplex.map i₀ ≫ SSet.yonedaEquiv.symm x) ≫ evalAtVertex k₀ P := by
            rw [comp_evalAtVertex, uncurry_natural_left, ← Category.assoc]
            congr 1
          rw [h3, ← h1]
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rwa [← heval]
      let g : K ⊗ stdSimplex.obj n ⟶ (essentialImageSubcategory M : SSet.{w}) :=
        Subcomplex.lift f hf
      refine ⟨SSet.yonedaEquiv (curry g), ?_⟩
      apply SSet.yonedaEquiv.symm.injective
      have hcomp : SSet.yonedaEquiv.symm (((ihom K).map (essentialImageSubcategory M).ι).app (op n)
          (SSet.yonedaEquiv (curry g))) = curry g ≫ (ihom K).map (essentialImageSubcategory M).ι := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rw [hcomp]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry]
      exact Subcomplex.lift_ι f hf
  have hmono : Mono ((ihom K).map (essentialImageSubcategory M).ι) := inferInstance
  let toSub : (ihom K).obj (essentialImageSubcategory M : SSet.{w}) ⟶
      (essentialImageSubcategory ((ihom K).map M) : SSet.{w}) :=
    Subcomplex.lift ((ihom K).map (essentialImageSubcategory M).ι) (fun d x ⟨y, hy⟩ ↦
      (hrange x).1 ⟨y, hy⟩)
  have hbij (d : SimplexCategoryᵒᵖ) : Function.Bijective (toSub.app d) := by
    constructor
    · intro a b hab
      have h1 : ((ihom K).map (essentialImageSubcategory M).ι).app d a =
          ((ihom K).map (essentialImageSubcategory M).ι).app d b := by
        dsimp only [toSub] at hab
        exact congrArg Subtype.val hab
      exact (injective_of_mono (((ihom K).map (essentialImageSubcategory M).ι).app d)) h1
    · intro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (hrange x).2 hx
      exact ⟨y, Subtype.ext hy⟩
  haveI : ∀ d, IsIso (toSub.app d) := fun d ↦ (isIso_iff_bijective _).2 (hbij d)
  haveI : IsIso toSub := NatIso.isIso_of_isIso_app toSub
  exact asIso toSub

set_option backward.isDefEq.respectTransparency false in
/-- **Functor ∞-topoi (HTT 5.4.7.11(b) for `LTop`).** For every degreewise
`u`-small simplicial set `K` and every ∞-topos `X` in `SSet.{u + 1}`, the
functor ∞-category `Fun(K, X)` is an ∞-topos. -/
theorem isInfinityTopos_functorSimplicialSet_of_small {K X : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (hX : IsInfinityTopos.{u, u + 1} X) :
    IsInfinityTopos.{u, u + 1} ((ihom K).obj X) := by
  let : X.Quasicategory := hX.quasicategory
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory K X
  obtain ⟨C, hC, L, R, hAdj, hR, hL, κ, hκ⟩ := hX
  let P := PresheafAmbient.presheaves.{u, u + 1} C
  let : P.Quasicategory := by obtain ⟨M, _, _⟩ := hAdj; exact M.sourceQuasicategory
  let Ksmall : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : (SSet.uliftFunctor.{u + 1, u}).obj Ksmall ≅ K :=
    NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (equivShrink (K.obj d)).symm).toIso) (by
      intro d₁ d₂ f
      ext ⟨x⟩
      exact (equivShrink (K.obj d₂)).symm_apply_apply _)
  -- Replace `Ksmall.op` with a `u`-small quasicategory `Q` via Joyal factorization.
  let := joyalModelCategory.{u}
  let fac := factorizationData (HomotopicalAlgebra.trivialCofibrations SSet.{u})
    (HomotopicalAlgebra.fibrations SSet.{u}) (terminal.from Ksmall.op)
  let Q : SSet.{u} := fac.Z
  let iQ : Ksmall.op ⟶ Q := fac.i
  have hQ : Q.Quasicategory := by
    have hf : HomotopicalAlgebra.fibrations SSet.{u} (terminal.from Q) := by
      rw [terminal.hom_ext (terminal.from Q) fac.p]
      exact fac.hp
    have : HomotopicalAlgebra.IsFibrant Q := ⟨hf⟩
    exact (joyalModelCategory_isFibrant_iff Q).1 inferInstance
  have hiQ : categoricalEquivalences iQ := by
    have hw : HomotopicalAlgebra.WeakEquivalence iQ :=
      ((HomotopicalAlgebra.mem_trivialCofibrations_iff iQ).1 fac.hi).2
    rw [HomotopicalAlgebra.weakEquivalence_iff, joyalModelCategory_classes.{u}.2.1] at hw
    exact hw
  let D : SSet.{u} := Q ⊗ C
  have hD : D.Quasicategory := SSet.quasicategory_of_innerFibration (snd Q C)
  have hKC_eq : categoricalEquivalences (iQ ▷ C) := hiQ.whiskerRight C
  have hDop_eq : categoricalEquivalences (opFunctor.map (iQ ▷ C)) :=
    (categoricalEquivalences_op_iff _).2 hKC_eq
  have hLocEnd : IsLocalizationEndofunctor (L ≫ R) :=
    ⟨X, inferInstance, L, R, hAdj, hR, NaturallyEquivalent.refl _⟩
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion (L ≫ R)).out 1 3).1 hLocEnd
  obtain ⟨qX, _, hqX⟩ := exists_equivalence_to_essentialImage_of_localization hAdj hR
    (NaturallyEquivalent.refl _)
  have hηK := ihomLocalizationUnit_hasInvertibleWhiskerings (K := K) η hη
  let M : (ihom K).obj P ⟶ (ihom K).obj P := (ihom K).map (L ≫ R)
  have hAdjK : IsQuasicategoryLeftAdjoint (toEssentialImage M) (essentialImageSubcategory M).ι :=
    ((localizationUnitCriterion M).out 3 2).1
      (⟨ihomLocalizationUnit (K := K) η, hηK⟩ : ∃ η' : LocalizationUnit M, η'.HasInvertibleWhiskerings)
  let eX : (ihom K).obj X ⟶ (essentialImageSubcategory M : SSet.{u + 1}) :=
    (ihom K).map qX ≫ (ihomEssentialImageIso (K := K) η hη).hom
  have heX : categoricalEquivalences eX :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_ihom_map hqX.categoricalEquivalences)
      (categoricalEquivalences.of_isIso _)
  suffices hSub : IsInfinityTopos.{u, u + 1} (essentialImageSubcategory M : SSet.{u + 1}) by
    exact hSub.of_categoricalEquivalences_target heX
  have hP_fin : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ P,
      ∃ c : simplicialLeftCone J ⟶ P,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c := by
    intro J hJ q
    let : FunctorToTypes.Small.{u} J := small_of_finite.{u, u + 1} J hJ
    let eP := presheavesAmbientSelfIso C
    let : (printedPresheaves C).Quasicategory := quasicategory_of_iso eP.symm
    obtain ⟨c, hc, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves (q ≫ eP.hom)).1
    refine ⟨c ≫ eP.inv, ?_,
      (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eP.inv) c).2 hlim⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eP.inv) hc).trans (by rw [Category.assoc, eP.hom_inv_id, Category.comp_id]))
  have hPK_fin : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ q : J ⟶ (ihom K).obj P,
      ∃ c : simplicialLeftCone J ⟶ (ihom K).obj P,
        simplicialLeftConeDiagram.app J ≫ c = q ∧ IsLimitDiagram c := by
    intro J hJ q
    obtain ⟨c, hc, hlim, _⟩ := exists_pointwiseLimitDiagram q (fun k ↦ hP_fin hJ _)
    exact ⟨c, hc, hlim⟩
  have hLR_lim : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite →
      ∀ ⦃c : simplicialLeftCone J ⟶ P⦄, IsLimitDiagram c → IsLimitDiagram (c ≫ (L ≫ R)) := by
    intro J hJ c hc
    have hcL : IsLimitDiagram (c ≫ L) := (isLeftExact_iff_preservesFiniteLimits hP_fin L).1 hL hJ hc
    rw [← Category.assoc]
    exact hAdj.isLimitDiagram_comp (c ≫ L) hcL
  have hToEss_leftExact : IsLeftExact (toEssentialImage M) := by
    rw [isLeftExact_iff_preservesFiniteLimits hPK_fin]
    intro J hJ c hc
    apply isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _)
    have hcomp : (c ≫ toEssentialImage M) ≫ (essentialImageSubcategory M).ι = c ≫ M := by
      rw [Category.assoc, toEssentialImage_ι]
    rw [hcomp]
    apply isLimitDiagram_functor_of_pointwise
    intro k
    have hck : IsLimitDiagram (c ≫ evalAtVertex k P) :=
      (isLimitDiagram_functor_iff c (fun a ↦ hP_fin hJ _)).1 hc k
    have h1 : (c ≫ M) ≫ evalAtVertex k P = (c ≫ evalAtVertex k P) ≫ (L ≫ R) := by
      simp only [M, Category.assoc, ihom_map_comp_evalAtVertex]
    exact h1.symm ▸ hLR_lim hJ hck
  have hM_cont : IsKappaContinuousOfSize M κ := by
    refine ⟨inferInstance, inferInstance, hκ.isRegular, ?_, ?_⟩
    · intro J hSmall hJ d
      have : FunctorToTypes.Small.{u} J := hSmall
      obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSimplicialSet d (fun k ↦
        hκ.exists_colimit hJ (d ≫ evalAtVertex k P))
      exact ⟨c, hc, hcol⟩
    · intro J hSmall hJ c hc
      have : FunctorToTypes.Small.{u} J := hSmall
      refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ M) (fun k ↦ by
        obtain ⟨c', hc', hcol'⟩ := hκ.exists_colimit (K := J) hJ
          ((simplicialRightConeDiagram.app J ≫ c) ≫ evalAtVertex k P)
        refine ⟨c' ≫ (L ≫ R), ?_, hκ.preserves_colimit hJ c' hcol'⟩
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (L ≫ R)) hc').trans
          (by simp only [M, Category.assoc, ihom_map_comp_evalAtVertex])))).2
        (fun k ↦ ?_)
      have hck : IsColimitDiagram (c ≫ evalAtVertex k P) :=
        (isColimitDiagram_functorSimplicialSet_iff c (fun a ↦
          hκ.exists_colimit (K := J) hJ _)).1 hc k
      have heq : (c ≫ M) ≫ evalAtVertex k P = (c ≫ evalAtVertex k P) ≫ (L ≫ R) := by
        simp only [M, Category.assoc, ihom_map_comp_evalAtVertex]
      exact heq.symm ▸ hκ.preserves_colimit hJ _ hck
  let eD : PresheafAmbient.presheaves.{u, u + 1} D ≅
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D.op)).obj spaces.{u} :=
    presheavesAmbientSelfIso D
  let eP : P ≅ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).obj spaces.{u} :=
    presheavesAmbientSelfIso C
  let opProdIso (A B : SSet.{u}) : (A ⊗ B).op ≅ A.op ⊗ B.op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let opOpIso (A : SSet.{u}) : A.op.op ≅ A :=
    SSet.opEquivalence.counitIso.app A
  let uliftProdIso (A B : SSet.{u}) :
      (SSet.uliftFunctor.{u + 1, u}).obj (A ⊗ B) ≅
        (SSet.uliftFunctor.{u + 1, u}).obj A ⊗ (SSet.uliftFunctor.{u + 1, u}).obj B :=
    NatIso.ofComponents (fun d ↦
      { hom := TypeCat.ofHom fun x ↦ (ULift.up x.down.1, ULift.up x.down.2)
        inv := TypeCat.ofHom fun x ↦ ULift.up (x.1.down, x.2.down)
        hom_inv_id := rfl
        inv_hom_id := rfl }) (fun _ ↦ rfl)
  let baseMap : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⊗ K ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj D.op :=
    ((SSet.uliftFunctor.{u + 1, u}).obj C.op ◁ eK.inv) ≫
      (β_ _ _).hom ≫
      ((SSet.uliftFunctor.{u + 1, u}).map (opOpIso Ksmall).inv ▷ _) ≫
      (uliftProdIso Ksmall.op.op C.op).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (opProdIso Ksmall.op C).inv ≫
      (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (iQ ▷ C))
  have hBaseEq : categoricalEquivalences baseMap := by
    have h1 : categoricalEquivalences ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (iQ ▷ C))) :=
      categoricalEquivalences_uliftFunctor_map hDop_eq
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
            (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) h1))))
  let ePres : PresheafAmbient.presheaves.{u, u + 1} D ⟶ (ihom K).obj P :=
    eD.hom ≫ (pre baseMap).app spaces.{u} ≫
      (ihomCurryIso ((SSet.uliftFunctor.{u + 1, u}).obj C.op) K spaces.{u}).hom ≫
      (ihom K).map eP.inv
  have hePres : categoricalEquivalences ePres := by
    have hPre : categoricalEquivalences ((pre baseMap).app spaces.{u}) :=
      (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
        (SimplicialMap.IsCategoricalEquivalence.functorSimplicialSet_precomp
          ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences baseMap).2 hBaseEq)
          spaces.{u})
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hPre
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.of_isIso _)))
  let : (PresheafAmbient.presheaves.{u, u + 1} D).Quasicategory := quasicategory_of_iso eD
  obtain ⟨ePresInv, hP1, hP2⟩ := (categoricalEquivalences_iff_exists_inverse ePres).1 hePres
  have hAdjPres : IsQuasicategoryLeftAdjoint ePres ePresInv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hP1)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hP2)
  have hePresInvFF : SimplicialMap.IsFullyFaithful ePresInv :=
    ((SimplicialMap.isGeometricEquivalence_iff ePresInv).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences ePresInv).2
        ((categoricalEquivalences_iff_exists_inverse ePresInv).2 ⟨ePres, hP2, hP1⟩))).1
  refine ⟨D, hD, ePres ≫ toEssentialImage M, (essentialImageSubcategory M).ι ≫ ePresInv,
    isQuasicategoryLeftAdjoint_comp ePres (toEssentialImage M) ePresInv
      (essentialImageSubcategory M).ι hAdjPres hAdjK,
    SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _) hePresInvFF,
    (isLeftExact_of_categoricalEquivalences hePres).comp hToEss_leftExact, κ, ?_⟩
  refine ⟨inferInstance, inferInstance, hκ.isRegular, ?_, ?_⟩
  · intro J hSmall hJ d
    have : FunctorToTypes.Small.{u} J := hSmall
    let : (printedPresheaves D).Quasicategory :=
      quasicategory_of_iso (presheavesAmbientSelfIso D).symm
    obtain ⟨c, hc, hcol⟩ := (exists_limitAndColimitDiagrams_presheaves
      (d ≫ (presheavesAmbientSelfIso D).hom)).2
    refine ⟨c ≫ (presheavesAmbientSelfIso D).inv, ?_,
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (presheavesAmbientSelfIso D).inv) c).2
        hcol⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (presheavesAmbientSelfIso D).inv) hc).trans
        (by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  · intro J hSmall hJ c hc
    have : FunctorToTypes.Small.{u} J := hSmall
    have hc1 : IsColimitDiagram (c ≫ ePres) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences ePres).2 hePres) c).2 hc
    have hc2 : IsColimitDiagram ((c ≫ ePres) ≫ M) := hM_cont.preserves_colimit hJ _ hc1
    have hcomp : c ≫ (ePres ≫ toEssentialImage M) ≫ (essentialImageSubcategory M).ι ≫ ePresInv =
        ((c ≫ ePres) ≫ M) ≫ ePresInv := by
      simp only [Category.assoc, toEssentialImage_ι_assoc]
    exact hcomp.symm ▸ (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences ePresInv).2
        ((categoricalEquivalences_iff_exists_inverse ePresInv).2 ⟨ePres, hP2, hP1⟩)) _).2 hc2

/-! ### Small products of ∞-topoi (HTT Proposition 6.3.2.1) -/

/-- Universe-polymorphic product of quasicategories is a quasicategory. -/
theorem quasicategory_pi_of_factors_poly {ι : Type v} {C : ι → SSet.{w}}
    [HasProduct C] (h : ∀ i, (C i).Quasicategory) : (∏ᶜ C).Quasicategory := by
  refine ⟨fun n i σ hi0 hin ↦ ?_⟩
  choose τ hτ using fun j ↦ (h j).hornFilling hi0 hin (σ ≫ Pi.π C j)
  refine ⟨Pi.lift τ, ?_⟩
  apply Limits.Pi.hom_ext; intro j
  rw [Category.assoc, Pi.lift_comp_π, hτ j]

/-- Universe-polymorphic version of `isColimitDiagram_pi_iff` (for `ι : Type u`
indexing quasicategories in `SSet.{u + 1}`). -/
theorem isColimitDiagram_pi_iff_small {ι : Type u} {K : SSet.{u + 1}} {C : ι → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] (c : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ ∏ᶜ C) :
    IsColimitDiagram c ↔ ∀ i : ι, IsColimitDiagram (c ≫ Pi.π C i) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let C' : ULift.{u + 1} ι → SSet.{u + 1} := fun i ↦ C i.down
  let : ∀ i, (C' i).Quasicategory := fun i ↦ inferInstance
  let : (∏ᶜ C').Quasicategory := quasicategory_pi_of_factors (fun _ ↦ inferInstance)
  let e : ∏ᶜ C ≅ ∏ᶜ C' :=
    { hom := Pi.lift fun i : ULift.{u + 1} ι ↦ Pi.π C i.down
      inv := Pi.lift fun i : ι ↦ Pi.π C' (ULift.up i)
      hom_inv_id := by
        apply Limits.Pi.hom_ext; intro i
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
      inv_hom_id := by
        apply Limits.Pi.hom_ext; intro ⟨i⟩
        rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp] }
  have : IsIso e.hom := Iso.isIso_hom e
  rw [← isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) c,
    isColimitDiagram_pi_iff]
  constructor
  · intro h i
    have hπ : e.hom ≫ Pi.π C' (ULift.up i) = Pi.π C i := Pi.lift_comp_π _ (ULift.up i)
    simpa only [Category.assoc, hπ] using h (ULift.up i)
  · intro h ⟨i⟩
    have hπ : e.hom ≫ Pi.π C' (ULift.up i) = Pi.π C i := Pi.lift_comp_π _ (ULift.up i)
    simpa only [Category.assoc, hπ] using h i

private theorem yonedaEquiv_symm_δ {X : SSet.{w}} {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    SSet.yonedaEquiv.symm (X.δ i x) = stdSimplex.δ i ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]

private theorem yonedaEquiv_symm_σ_zero {X : SSet.{w}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (X.σ (0 : Fin 1) x) = stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hx : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = x :=
    Equiv.apply_symm_apply SSet.yonedaEquiv x
  have hσ : (Δ[0] : SSet.{w}).map (SimplexCategory.σ (0 : Fin 1)).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1)) := rfl
  have hnat : X.map (SimplexCategory.σ (0 : Fin 1)).op
      ((SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
      (SSet.yonedaEquiv.symm x).app (op ⦋0 + 1⦌)
        ((Δ[0] : SSet.{w}).map (SimplexCategory.σ (0 : Fin 1)).op (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) := by
    simpa only [ConcreteCategory.comp_apply] using
      (ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm x).naturality (SimplexCategory.σ (0 : Fin 1)).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).symm
  rw [hx, hσ] at hnat
  exact hnat

/-- An edge in a product of quasicategories is an equivalence iff each
projection is an equivalence. -/
theorem isEquivalenceEdge_pi_iff {ι : Type v} {C : ι → SSet.{w}} [∀ i, (C i).Quasicategory]
    [HasProduct C] (a : (Δ[1] : SSet.{w}) ⟶ ∏ᶜ C) :
    IsEquivalenceEdge a ↔ ∀ i : ι, IsEquivalenceEdge (a ≫ Pi.π C i) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  constructor
  · intro ha i
    unfold IsEquivalenceEdge at ha ⊢
    have hsrc : (C i).δ (1 : Fin 2) (SSet.yonedaEquiv (a ≫ Pi.π C i)) =
        (Pi.π C i).app (op ⦋0⦌) ((∏ᶜ C).δ (1 : Fin 2) (SSet.yonedaEquiv a)) := by
      rw [SSet.yonedaEquiv_comp]
      exact (ConcreteCategory.congr_hom ((Pi.π C i).naturality (SimplexCategory.δ (1 : Fin 2)).op) _).symm
    have htgt : (C i).δ (0 : Fin 2) (SSet.yonedaEquiv (a ≫ Pi.π C i)) =
        (Pi.π C i).app (op ⦋0⦌) ((∏ᶜ C).δ (0 : Fin 2) (SSet.yonedaEquiv a)) := by
      rw [SSet.yonedaEquiv_comp]
      exact (ConcreteCategory.congr_hom ((Pi.π C i).naturality (SimplexCategory.δ (0 : Fin 2)).op) _).symm
    have heq : Edge.mk' (SSet.yonedaEquiv (a ≫ Pi.π C i)) =
        ((Edge.mk' (SSet.yonedaEquiv a)).map (Pi.π C i)).ofEq hsrc.symm htgt.symm := by
      apply Edge.ext
      exact SSet.yonedaEquiv_comp a (Pi.π C i)
    rw [heq, isIso_homMk_ofEq_iff]
    exact (SSet.mapHomotopyCategory (Pi.π C i)).map_isIso
      (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv a)))
  · intro h
    unfold IsEquivalenceEdge
    rw [isIso_homMk_iff_nonempty_invStruct]
    have hinv (i : ι) : Nonempty (Edge.InvStruct (Edge.mk' (SSet.yonedaEquiv (a ≫ Pi.π C i)))) :=
      (isIso_homMk_iff_nonempty_invStruct _).1 (h i)
    let inv (i : ι) := Classical.choice (hinv i)
    let invMap : (Δ[1] : SSet.{w}) ⟶ ∏ᶜ C := Pi.lift fun i ↦ SSet.yonedaEquiv.symm (inv i).inv.edge
    have hinv_src : (∏ᶜ C).δ (1 : Fin 2) (SSet.yonedaEquiv invMap) =
        (∏ᶜ C).δ (0 : Fin 2) (SSet.yonedaEquiv a) := by
      apply SSet.yonedaEquiv.symm.injective
      apply Limits.Pi.hom_ext; intro i
      rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π, ← yonedaEquiv_symm_δ,
        (inv i).inv.src_eq, yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc]
    have hinv_tgt : (∏ᶜ C).δ (0 : Fin 2) (SSet.yonedaEquiv invMap) =
        (∏ᶜ C).δ (1 : Fin 2) (SSet.yonedaEquiv a) := by
      apply SSet.yonedaEquiv.symm.injective
      apply Limits.Pi.hom_ext; intro i
      rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π, ← yonedaEquiv_symm_δ,
        (inv i).inv.tgt_eq, yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc]
    refine ⟨{
      inv := (Edge.mk' (SSet.yonedaEquiv invMap)).ofEq hinv_src hinv_tgt
      homInvId :=
        { simplex := SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (inv i).homInvId.simplex)
          d₂ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).homInvId.d₂
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 2 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm (SSet.yonedaEquiv a) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Category.assoc, Pi.lift_comp_π]
            rw [yonedaEquiv_symm_δ] at h'
            exact h'.trans (Equiv.symm_apply_apply SSet.yonedaEquiv (a ≫ Pi.π C i))
          d₀ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).homInvId.d₀
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 0 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm (SSet.yonedaEquiv invMap) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
            simpa only [yonedaEquiv_symm_δ] using h'
          d₁ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).homInvId.d₁
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 1 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm ((∏ᶜ C).σ (0 : Fin 1) ((∏ᶜ C).δ 1 (SSet.yonedaEquiv a))) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π,
              yonedaEquiv_symm_σ_zero, yonedaEquiv_symm_δ, Equiv.symm_apply_apply,
              Category.assoc, Category.assoc]
            simpa only [yonedaEquiv_symm_δ, Edge.id_edge, yonedaEquiv_symm_σ_zero,
              Equiv.symm_apply_apply] using h' }
      invHomId :=
        { simplex := SSet.yonedaEquiv (Pi.lift fun i ↦ SSet.yonedaEquiv.symm (inv i).invHomId.simplex)
          d₂ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).invHomId.d₂
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 2 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm (SSet.yonedaEquiv invMap) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π]
            simpa only [yonedaEquiv_symm_δ] using h'
          d₀ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).invHomId.d₀
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 0 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm (SSet.yonedaEquiv a) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              Category.assoc, Pi.lift_comp_π]
            rw [yonedaEquiv_symm_δ] at h'
            exact h'.trans (Equiv.symm_apply_apply SSet.yonedaEquiv (a ≫ Pi.π C i))
          d₁ := by
            apply SSet.yonedaEquiv.symm.injective
            apply Limits.Pi.hom_ext; intro i
            have h' := congrArg SSet.yonedaEquiv.symm (inv i).invHomId.d₁
            change SSet.yonedaEquiv.symm ((∏ᶜ C).δ 1 _) ≫ Pi.π C i =
              SSet.yonedaEquiv.symm ((∏ᶜ C).σ (0 : Fin 1) ((∏ᶜ C).δ 0 (SSet.yonedaEquiv a))) ≫ Pi.π C i
            rw [yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Category.assoc, Pi.lift_comp_π,
              yonedaEquiv_symm_σ_zero, yonedaEquiv_symm_δ, Equiv.symm_apply_apply,
              Category.assoc, Category.assoc]
            simpa only [yonedaEquiv_symm_δ, Edge.id_edge, yonedaEquiv_symm_σ_zero,
              Equiv.symm_apply_apply] using h' } }⟩

/-- Limits in a `u`-small product of quasicategories in `SSet.{u + 1}` are pointwise. -/
theorem isLimitDiagram_pi_iff_small {ι : Type u} {K : SSet.{u + 1}} {C : ι → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] (c : simplicialLeftCone K ⟶ ∏ᶜ C) :
    IsLimitDiagram c ↔ ∀ i : ι, IsLimitDiagram (c ≫ Pi.π C i) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let : ∀ i, (C i).op.Quasicategory := fun _ ↦ quasicategory_op
  let : (∏ᶜ C).op.Quasicategory := quasicategory_op
  let : (∏ᶜ fun i ↦ (C i).op).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  let hLimOp := isLimitOfPreserves SSet.opEquivalence.functor (limit.isLimit (Discrete.functor C))
  let eOp1 : (∏ᶜ C).op ≅ limit (Discrete.functor C ⋙ SSet.opEquivalence.functor) :=
    hLimOp.conePointUniqueUpToIso (limit.isLimit (Discrete.functor C ⋙ SSet.opEquivalence.functor))
  let eOp2 : limit (Discrete.functor C ⋙ SSet.opEquivalence.functor) ≅ ∏ᶜ (fun i ↦ (C i).op) :=
    HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _)
  let eOp : (∏ᶜ C).op ≅ ∏ᶜ (fun i ↦ (C i).op) := eOp1 ≪≫ eOp2
  have : IsIso eOp.hom := Iso.isIso_hom eOp
  let d : simplicialJoin K.op (Δ[0] : SSet.{u + 1}) ⟶ (∏ᶜ C).op := oppositeLimitConeDiagram c
  refine (isLimitDiagram_iff_isColimitDiagram_opposite c).trans ?_
  change IsColimitDiagram d ↔ _
  rw [← isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eOp.hom) d,
    isColimitDiagram_pi_iff_small]
  refine forall_congr' fun i ↦ ?_
  have hπ : eOp.hom ≫ Pi.π (fun j ↦ (C j).op) i = opFunctor.map (Pi.π C i) := by
    change (eOp1.hom ≫ eOp2.hom) ≫ limit.π (Discrete.functor fun j ↦ (C j).op) (Discrete.mk i) = _
    rw [Category.assoc, HasLimit.isoOfNatIso_hom_π]
    change eOp1.hom ≫ limit.π (Discrete.functor C ⋙ SSet.opEquivalence.functor) (Discrete.mk i) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact IsLimit.conePointUniqueUpToIso_hom_comp hLimOp (limit.isLimit _) (Discrete.mk i)
  have hcomp : (d ≫ eOp.hom) ≫ Pi.π (fun j ↦ (C j).op) i =
      oppositeLimitConeDiagram (c ≫ Pi.π C i) := by
    rw [Category.assoc, hπ]
    dsimp only [d, oppositeLimitConeDiagram]
    rw [Functor.map_comp]
    exact Category.assoc _ _ _
  rw [hcomp]
  exact (isLimitDiagram_iff_isColimitDiagram_opposite (c ≫ Pi.π C i)).symm

/-- Existence of pointwise limits in a `u`-small product of quasicategories. -/
theorem exists_limitDiagram_pi {ι : Type u} {K : SSet.{u + 1}} {C : ι → SSet.{u + 1}}
    [∀ i, (C i).Quasicategory] (q : K ⟶ ∏ᶜ C)
    (h : ∀ i : ι, ∃ c : simplicialLeftCone K ⟶ C i,
      simplicialLeftConeDiagram.app K ≫ c = q ≫ Pi.π C i ∧ IsLimitDiagram c) :
    ∃ c : simplicialLeftCone K ⟶ ∏ᶜ C,
      simplicialLeftConeDiagram.app K ≫ c = q ∧ IsLimitDiagram c := by
  choose c hc hlim using h
  refine ⟨Pi.lift c, ?_, (isLimitDiagram_pi_iff_small _).2 (fun i ↦ ?_)⟩
  · apply Limits.Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, hc i]
  · have hπ : (Pi.lift c : simplicialLeftCone K ⟶ ∏ᶜ C) ≫ Pi.π C i = c i := Pi.lift_comp_π c i
    exact hπ.symm ▸ hlim i

/-- Each projection from a product of ∞-topoi is an `LTop`-morphism. -/
theorem isLTopMorphism_pi_proj_small {ι : Type u} {X : ι → SSet.{u + 1}}
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) (i : ι) :
    IsLTopMorphism.{u} (Pi.π X i) := by
  let : ∀ j, (X j).Quasicategory := fun j ↦ (hX j).quasicategory
  let : (∏ᶜ X).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  exact ⟨fun {_} _ c hc ↦ (isColimitDiagram_pi_iff_small c).1 hc i,
    fun _ _ c hc ↦ (isLimitDiagram_pi_iff_small c).1 hc i⟩

/-- A functor into a product of ∞-topoi is an `LTop`-morphism iff every
projection is an `LTop`-morphism. -/
theorem isLTopMorphism_into_pi_iff_small {ι : Type u} {Z : SSet.{u + 1}} {X : ι → SSet.{u + 1}}
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) (G : Z ⟶ ∏ᶜ X) :
    IsLTopMorphism.{u} G ↔ ∀ i : ι, IsLTopMorphism.{u} (G ≫ Pi.π X i) := by
  let : ∀ j, (X j).Quasicategory := fun j ↦ (hX j).quasicategory
  let : (∏ᶜ X).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  constructor
  · intro hG i
    exact hG.comp (isLTopMorphism_pi_proj_small hX i)
  · intro h
    refine ⟨fun {_} _ c hc ↦ ?_, fun J _ c hc ↦ ?_⟩
    · rw [isColimitDiagram_pi_iff_small]
      intro i
      have h1 : (c ≫ G) ≫ Pi.π X i = c ≫ (G ≫ Pi.π X i) := Category.assoc c G _
      exact h1.symm ▸ (h i).1 c hc
    · change IsLimitDiagram (c ≫ G : simplicialLeftCone J ⟶ ∏ᶜ X)
      rw [isLimitDiagram_pi_iff_small]
      intro i
      have h1 : (c ≫ G) ≫ Pi.π X i = c ≫ (G ≫ Pi.π X i) := Category.assoc c G _
      exact h1.symm ▸ (h i).2 J c hc

/-- **HTT Proposition 6.3.2.1** for a product indexed by `ι : Type u`, transported from
`isInfinityTopos_pi` applied to the index `ULift.{u + 1} ι`. -/
theorem isInfinityTopos_pi_small {ι : Type u} {X : ι → SSet.{u + 1}}
    (hX : ∀ i, IsInfinityTopos.{u, u + 1} (X i)) :
    IsInfinityTopos.{u, u + 1} (∏ᶜ X) :=
  (isInfinityTopos_pi (X := fun j : ULift.{u + 1} ι ↦ X j.down) fun j ↦ hX j.down).of_iso
    (Pi.reindex Equiv.ulift X).symm

end

end HigherToposTheory
