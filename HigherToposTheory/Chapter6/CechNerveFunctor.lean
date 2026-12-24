module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
public import HigherToposTheory.Chapter6.GroupoidResolutionMappings
public import HigherToposTheory.Chapter7.PointedGroupObjects
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.FibrationDuality
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.Basic.Finite.Sum

/-!
# The Čech nerve functor and effective groupoids

For an ∞-category `C` admitting the finite limits needed for degree-zero Čech nerves
(`HasZeroTruncationLimits C`), restriction along the augmentation edge
`Δ¹ ⟶ N(Δ_+)ᵒᵖ` from the full subcategory of Čech nerves to `Fun(Δ¹, C)` is a trivial Kan
fibration (dual to HTT Proposition 4.3.2.15). Choosing a strict section yields the Čech nerve
functor

`cechNerveFunctor : Fun(Δ¹, C) ⟶ C^{Δ_+ᵒᵖ}`

and its composite with forgetting the augmentation

`cechUnderlyingGroupoid : Fun(Δ¹, C) ⟶ C^{Δᵒᵖ}`,

which is the functor `p` of HTT Corollary 6.2.3.5 and Lemma 7.2.2.11.

When `C` also admits geometric realizations (`HasSimplicialRealizations C`), forgetting the
augmentation from the full subcategory of simplicial resolutions to `C^{Δᵒᵖ}` is likewise a
trivial Kan fibration. Restricting both trivial Kan fibrations to the intersection of Čech nerves
and simplicial resolutions shows that `cechUnderlyingGroupoid` induces a categorical equivalence
between effective epimorphisms and effective groupoids (and hence all groupoid objects when every
groupoid object of `C` is effective, HTT Corollary 6.2.3.5), as well as between any matching full
subcategories thereof.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: The augmentation edge isomorphism and finite comma limits -/

/-- The augmentation edge inclusion `Δ¹ ⟶ N(Δ_+^{≤ 0})ᵒᵖ` is an isomorphism of simplicial sets. -/
def truncatedAugmentationEdgeIso :
    (Δ[1] : SSet.{u}) ≅ (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u}) := by
  let f : (Δ[1] : SSet.{u}) ⟶ (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u}) :=
    truncatedAugmentationEdgeMap
  have hfac : f ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι = augmentationEdgeMap.{u} :=
    Subcomplex.lift_ι _ _
  have hmono : Mono f := mono_of_mono_fac hfac
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    exact ⟨(mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 hmono d),
      (epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app f).1 inferInstance d)⟩
  exact asIso f

@[simp, reassoc]
theorem truncatedAugmentationEdgeIso_hom_comp_ι :
    truncatedAugmentationEdgeIso.{u}.hom ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι =
      augmentationEdgeMap.{u} :=
  Subcomplex.lift_ι augmentationEdgeMap.{u} range_augmentationEdgeMap_le

private def zeroTruncationJoinIso (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ≅ (Δ[n + 1] : SSet.{u}) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n) ≪≫
    stdSimplex.mapIso (eqToIso (by rw [Nat.zero_add]))

private def zeroTruncationToArrows (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) (n : ℕ)
    (z : (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u} 0) x) _⦋n⦌) :
    ComposableArrows (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ (n + 1) :=
  let σ : (Δ[0] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} := SSet.yonedaEquiv.symm x
  let p := simplicialUndercategoryProjection σ
  let i := (fullSubcategory augmentedSimplicialObjectIndex.{u} (truncatedAugmentedSimplexProperty.{u} 0)).ι
  SSet.yonedaEquiv ((zeroTruncationJoinIso n).inv ≫
    (simplicialUndercategoryHomEquiv σ Δ[n]
      (SSet.yonedaEquiv.symm ((pullback.fst p i).app (op ⦋n⦌) z))).val)

private theorem zeroTruncationToArrows_injective
    (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) (n : ℕ) :
    Function.Injective (zeroTruncationToArrows x n) := by
  let B := augmentedSimplicialObjectIndex.{u}
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let p := simplicialUndercategoryProjection σ
  let i := (fullSubcategory B P).ι
  let : Mono (pullback.fst p i) := inferInstance
  have hp := (mono_iff_injective ((pullback.fst p i).app (op ⦋n⦌))).1
    ((NatTrans.mono_iff_mono_app _).1 inferInstance _)
  intro z z' h
  apply hp
  apply SSet.yonedaEquiv.symm.injective
  apply (simplicialUndercategoryHomEquiv σ Δ[n]).injective
  apply Subtype.ext
  apply (cancel_epi (zeroTruncationJoinIso n).inv).1
  exact SSet.yonedaEquiv.injective h

set_option backward.isDefEq.respectTransparency false in
private theorem zeroTruncationToArrows_deg
    (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) (n : ℕ)
    (z : (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u} 0) x) _⦋n⦌)
    (k : Fin (n + 1)) :
    augmentedSimplexDegree ((AsSmall.down).obj ((zeroTruncationToArrows x n z).obj k.succ).unop) ≤ 0 := by
  let B := augmentedSimplicialObjectIndex.{u}
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let p := simplicialUndercategoryProjection σ
  let i := (fullSubcategory B P).ι
  have hsnd := ((pullback.snd p i).app (op ⦋n⦌) z).property (SimplexCategory.const ⦋0⦌ ⦋n⦌ k)
  have hcomm : (pullback.fst p i ≫ p).app (op ⦋n⦌) z =
      (pullback.snd p i ≫ i).app (op ⦋n⦌) z :=
    ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p) (g := i)) (op ⦋n⦌)) z
  change augmentedSimplexDegree ((AsSmall.down).obj
    (((pullback.snd p i ≫ i).app (op ⦋n⦌) z).obj k).unop) ≤ 0 at hsnd
  have hobj : ((zeroTruncationToArrows x n z).obj k.succ) = ((pullback.fst p i ≫ p).app (op ⦋n⦌) z).obj k := by
    have h1 := simplicialUndercategoryProjection_homEquiv σ
      (SSet.yonedaEquiv.symm ((pullback.fst p i).app (op ⦋n⦌) z))
    have h2 : SSet.yonedaEquiv (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫
        (simplicialUndercategoryHomEquiv σ Δ[n]
          (SSet.yonedaEquiv.symm ((pullback.fst p i).app (op ⦋n⦌) z))).val) =
        (pullback.fst p i ≫ p).app (op ⦋n⦌) z := by
      rw [← h1, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    rw [← h2]
    have hinr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] =
        stdSimplex.map (SimplexCategory.Hom.mk ⟨Fin.succ, fun _ _ h ↦ Fin.succ_le_succ_iff.2 h⟩ :
          ⦋n⦌ ⟶ ⦋n + 1⦌) ≫ (zeroTruncationJoinIso n).inv := by
      rw [Iso.eq_comp_inv]
      dsimp only [zeroTruncationJoinIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc]
      have hjoin : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n).hom =
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌) :=
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 n
      change (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n).hom) ≫ _ = _
      rw [hjoin, ← Functor.map_comp]
      congr 1
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext a
      apply Fin.ext
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.val_succ, eqToIso.hom]
      have heq_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (b : Fin (m₁ + 1)),
          ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom b).val = b.val := by
        intro m₁ m₂ h b; subst h; rfl
      rw [heq_val (by rw [Nat.zero_add] : 0 + n + 1 = n + 1), AugmentedSimplexCategory.inr'_eval]
      simp [Nat.add_comm]
    rw [hinr, Category.assoc, ← SSet.yonedaEquiv_naturality]
    rfl
  rw [hobj, hcomm]
  exact hsnd

set_option backward.isDefEq.respectTransparency false in
private theorem zeroTruncationToArrows_obj_zero
    (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) (n : ℕ)
    (z : (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u} 0) x) _⦋n⦌) :
    (zeroTruncationToArrows x n z).obj 0 = x.obj 0 := by
  let B := augmentedSimplicialObjectIndex.{u}
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let p := simplicialUndercategoryProjection σ
  let i := (fullSubcategory B P).ι
  have hprop := (simplicialUndercategoryHomEquiv σ Δ[n]
    (SSet.yonedaEquiv.symm ((pullback.fst p i).app (op ⦋n⦌) z))).property
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n] =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ (zeroTruncationJoinIso n).inv := by
    rw [Iso.eq_comp_inv]
    dsimp only [zeroTruncationJoinIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc]
    have hjoin : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n).hom =
        stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌) :=
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 n
    change (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n] ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 n).hom) ≫ _ = _
    rw [hjoin, ← Functor.map_comp]
    congr 1
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext a
    fin_cases a
    apply Fin.ext
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      eqToIso.hom]
    have heq_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (b : Fin (m₁ + 1)),
        ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom b).val = b.val := by
      intro m₁ m₂ h b; subst h; rfl
    rw [heq_val (by rw [Nat.zero_add] : 0 + n + 1 = n + 1), AugmentedSimplexCategory.inl'_eval]
    rfl
  have hprop' : (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ (zeroTruncationJoinIso n).inv) ≫
      (simplicialUndercategoryHomEquiv σ Δ[n]
        (SSet.yonedaEquiv.symm ((pullback.fst p i).app (op ⦋n⦌) z))).val = σ := by
    rw [← hinl]; exact hprop
  rw [Category.assoc] at hprop'
  have hy := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ B ↦ (SSet.yonedaEquiv f).obj 0) hprop'
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply] at hy
  exact hy

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
private theorem hasDimensionLT_zeroTruncationRightCommaLink
    (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) :
    (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u} 0) x).HasDimensionLT 2 := by
  let B := augmentedSimplicialObjectIndex.{u}
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let L := PointwiseKanExtension.rightCommaLink P x
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let i := (fullSubcategory B P).ι
  let p := simplicialUndercategoryProjection σ
  refine ⟨fun n hn ↦ ?_⟩
  rw [eq_top_iff]
  intro z _
  have hlt1 : 1 < n + 1 := by omega
  have hlt2 : 2 < n + 1 := by omega
  let f0 : Fin (n + 1) := ⟨0, by omega⟩
  let f1 : Fin (n + 1) := ⟨1, hlt1⟩
  let f2 : Fin (n + 1) := ⟨2, hlt2⟩
  have hd0 := augDegree_cases _ (zeroTruncationToArrows_deg x n z f0)
  have hd1 := augDegree_cases _ (zeroTruncationToArrows_deg x n z f1)
  have hd2 := augDegree_cases _ (zeroTruncationToArrows_deg x n z f2)
  have heq_consec : ∃ k : Fin n,
      (zeroTruncationToArrows x n z).obj k.castSucc.succ =
        (zeroTruncationToArrows x n z).obj k.succ.succ := by
    rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1
    · exact ⟨⟨0, by omega⟩, h0.trans h1.symm⟩
    · rcases hd2 with h2 | h2
      · exfalso
        let g : op (AsSmall.up.obj WithInitial.star) ⟶
            op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
          eqToHom h0.symm ≫ (zeroTruncationToArrows x n z).map (homOfLE (Fin.le_def.2 (by
            simp only [Fin.val_succ, f0, f1]; omega))) ≫ eqToHom h1
        exact WithInitial.false_of_to_star g.unop.down
      · exact ⟨⟨1, by omega⟩, h1.trans h2.symm⟩
    · rcases hd2 with h2 | h2
      · exact ⟨⟨1, by omega⟩, h1.trans h2.symm⟩
      · exfalso
        let g : op (AsSmall.up.obj WithInitial.star) ⟶
            op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
          eqToHom h1.symm ≫ (zeroTruncationToArrows x n z).map (homOfLE (Fin.le_def.2 (by
            simp only [Fin.val_succ, f1, f2]; omega))) ≫ eqToHom h2
        exact WithInitial.false_of_to_star g.unop.down
    · exact ⟨⟨0, by omega⟩, h0.trans h1.symm⟩
  obtain ⟨k, hk⟩ := heq_consec
  refine (SSet.mem_degenerate_iff L z).2 ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨m, Nat.lt_succ_self m, SimplexCategory.σ k, inferInstance, L.δ k.succ z, ?_⟩
  apply zeroTruncationToArrows_injective x (m + 1)
  let liftHom (θ : ⦋m + 1⦌ ⟶ ⦋m + 1⦌) : ⦋m + 1 + 1⦌ ⟶ ⦋m + 1 + 1⦌ :=
    SimplexCategory.Hom.mk ⟨Fin.cases 0 (fun t ↦ (θ.toOrderHom t).succ), by
      intro a b hab
      cases a using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ a' =>
        cases b using Fin.cases with
        | zero => exfalso; exact absurd hab (by simp)
        | succ b' =>
          exact Fin.succ_le_succ_iff.2 (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hab))⟩
  have hnat (θ : ⦋m + 1⦌ ⟶ ⦋m + 1⦌) :
      zeroTruncationToArrows x (m + 1) (L.map θ.op z) =
        (zeroTruncationToArrows x (m + 1) z).whiskerLeft (liftHom θ).toOrderHom.monotone.functor := by
    dsimp only [zeroTruncationToArrows]
    have hfst : (pullback.fst p i).app (op ⦋m + 1⦌) (L.map θ.op z) =
        (simplicialUndercategory σ).map θ.op ((pullback.fst p i).app (op ⦋m + 1⦌) z) :=
      ConcreteCategory.congr_hom ((pullback.fst p i).naturality θ.op) z
    rw [hfst]
    have he : (simplicialUndercategoryHomEquiv σ Δ[m + 1]
          (SSet.yonedaEquiv.symm ((simplicialUndercategory σ).map θ.op
            ((pullback.fst p i).app (op ⦋m + 1⦌) z)))).val =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map θ) ≫
          (simplicialUndercategoryHomEquiv σ Δ[m + 1]
            (SSet.yonedaEquiv.symm ((pullback.fst p i).app (op ⦋m + 1⦌) z))).val := by
      have := simplicialUndercategoryHomEquiv_naturality σ (stdSimplex.map θ)
        (SSet.yonedaEquiv.symm ((pullback.fst p i).app (op ⦋m + 1⦌) z))
      have hmap : stdSimplex.map θ ≫
          SSet.yonedaEquiv.symm ((pullback.fst p i).app (op ⦋m + 1⦌) z) =
          SSet.yonedaEquiv.symm ((simplicialUndercategory σ).map θ.op
            ((pullback.fst p i).app (op ⦋m + 1⦌) z)) := by
        apply SSet.yonedaEquiv.injective
        rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [← hmap]
      exact this
    rw [he, ← Category.assoc]
    have hjoin : (zeroTruncationJoinIso (m + 1)).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map θ) =
        stdSimplex.map (liftHom θ) ≫ (zeroTruncationJoinIso (m + 1)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      dsimp only [zeroTruncationJoinIso, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc]
      have hnatJ : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map θ) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 (m + 1)).hom =
          (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 (m + 1)).hom ≫
            stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) θ) := by
        have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) θ
        have hid : (stdSimplex.map (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
          stdSimplex.map_id ⦋0⦌
        rwa [hid] at h
      rw [hnatJ, Category.assoc, Category.assoc]
      congr 1
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      have hheq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (b : Fin (m₁ + 1)),
          ((eqToHom (congrArg SimplexCategory.mk h)).toOrderHom b).val = b.val := by
        intro m₁ m₂ h b; subst h; rfl
      refine AugmentedSimplexCategory.tensorObj_hom_ext
        (x := .of ⦋0⦌) (y := .of ⦋m + 1⦌) (z := .of ⦋m + 1 + 1⦌) _ _ ?_ ?_
      · have h := AugmentedSimplexCategory.inl_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌)
          (x₂ := .of ⦋m + 1⦌) (y₂ := .of ⦋m + 1⦌) (𝟙 _) θ
        change AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m + 1⦌ ≫
          AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) θ =
          𝟙 ⦋0⦌ ≫ AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m + 1⦌ at h
        change AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m + 1⦌ ≫
          (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) θ ≫ _) =
          AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m + 1⦌ ≫ _
        rw [← Category.assoc, h, Category.id_comp]
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; apply Fin.ext
        have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.1 j.isLt))
        subst hj
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToIso.hom]
        have hzero : (eqToHom (by rw [Nat.zero_add] : (⦋0 + (m + 1) + 1⦌ : SimplexCategory) =
            ⦋m + 1 + 1⦌)).toOrderHom
            ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋m + 1⦌).toOrderHom 0) = 0 := by
          apply Fin.ext
          rw [hheq (by rw [Nat.zero_add] : 0 + (m + 1) + 1 = m + 1 + 1),
            AugmentedSimplexCategory.inl'_eval]
          rfl
        rw [hzero]
        rfl
      · have h := AugmentedSimplexCategory.inr_comp_tensorHom (x₁ := .of ⦋0⦌) (y₁ := .of ⦋0⦌)
          (x₂ := .of ⦋m + 1⦌) (y₂ := .of ⦋m + 1⦌) (𝟙 _) θ
        change AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m + 1⦌ ≫
          AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) θ =
          θ ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m + 1⦌ at h
        change AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m + 1⦌ ≫
          (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) θ ≫ _) =
          AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m + 1⦌ ≫ _
        rw [← Category.assoc, h]
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a'; apply Fin.ext
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          eqToIso.hom]
        have heq_a' : (eqToHom (by rw [Nat.zero_add] : (⦋0 + (m + 1) + 1⦌ : SimplexCategory) =
            ⦋m + 1 + 1⦌)).toOrderHom
            ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋m + 1⦌).toOrderHom a') = a'.succ := by
          apply Fin.ext
          rw [hheq (by rw [Nat.zero_add] : 0 + (m + 1) + 1 = m + 1 + 1),
            AugmentedSimplexCategory.inr'_eval]
          simp [Nat.add_comm]
        rw [heq_a', hheq (by rw [Nat.zero_add] : 0 + (m + 1) + 1 = m + 1 + 1),
          AugmentedSimplexCategory.inr'_eval]
        simp [liftHom, Nat.add_comm]
    rw [hjoin, Category.assoc, ← SSet.yonedaEquiv_naturality]
    rfl
  have hcomp_op : L.map (SimplexCategory.σ k).op (L.δ k.succ z) =
      L.map (SimplexCategory.σ k ≫ SimplexCategory.δ k.succ).op z := by
    change (L.map (SimplexCategory.δ k.succ).op ≫ L.map (SimplexCategory.σ k).op) z = _
    rw [← L.map_comp, ← op_comp]
  rw [hcomp_op, hnat]
  let θ := SimplexCategory.σ k ≫ SimplexCategory.δ k.succ
  let φ : Fin (m + 3) → Fin (m + 3) := Fin.cases 0 (fun t ↦ (θ.toOrderHom t).succ)
  have hθ_eq (t' : Fin (m + 2)) : θ.toOrderHom t' = if t' = k.succ then k.castSucc else t' := by
    change k.succ.succAbove (k.predAbove t') = if t' = k.succ then k.castSucc else t'
    rcases lt_trichotomy t' k.succ with hlt | rfl | hgt
    · rw [ite_eq_right fun h ↦ absurd h (ne_of_lt hlt), Fin.predAbove_of_lt_succ _ _ hlt,
        Fin.succAbove_of_castSucc_lt _ _ (by rwa [Fin.castSucc_castPred]), Fin.castSucc_castPred]
    · simp only [ite_true]
      rw [Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
    · rw [ite_eq_right fun h ↦ absurd h (ne_of_gt hgt),
        Fin.predAbove_of_succ_le _ _ (le_of_lt hgt),
        Fin.succAbove_of_le_castSucc _ _ (by
          rw [Fin.le_def, Fin.val_castSucc, Fin.val_pred, Fin.val_succ]
          have : k.val + 1 < t'.val := hgt
          omega),
        Fin.succ_pred]
  have hφ_obj (t : Fin (m + 3)) :
      (zeroTruncationToArrows x (m + 1) z).obj (φ t) = (zeroTruncationToArrows x (m + 1) z).obj t := by
    refine Fin.cases rfl (fun t' ↦ ?_) t
    change (zeroTruncationToArrows x (m + 1) z).obj (θ.toOrderHom t').succ =
      (zeroTruncationToArrows x (m + 1) z).obj t'.succ
    rw [hθ_eq]
    split_ifs with ht
    · rw [ht]; exact hk
    · rfl
  refine ComposableArrows.ext hφ_obj fun a ha ↦ ?_
  have ha' : a < m + 2 := ha
  have ha0 : a < m + 3 := Nat.lt_succ_of_lt ha
  have ha_lt : a + 1 < m + 3 := Nat.succ_lt_succ ha
  have hstep : (zeroTruncationToArrows x (m + 1) z).map (homOfLE (by
      show φ ⟨a, ha0⟩ ≤ φ ⟨a + 1, ha_lt⟩
      exact (liftHom θ).toOrderHom.monotone (Fin.le_def.2 (Nat.le_succ a)))) =
      eqToHom (hφ_obj ⟨a, ha0⟩) ≫
        (zeroTruncationToArrows x (m + 1) z).map (homOfLE (Fin.le_def.2 (Nat.le_succ a))) ≫
        eqToHom (hφ_obj ⟨a + 1, ha_lt⟩).symm := by
    cases a with
    | zero =>
      have hθ0 : θ.toOrderHom 0 = 0 := by
        rw [hθ_eq]
        have hne : (0 : Fin (m + 2)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        exact ite_eq_right_iff.2 fun h ↦ (hne h).elim
      have hφ0 : φ ⟨0, ha0⟩ = ⟨0, ha0⟩ := rfl
      have hφ1 : φ ⟨1, ha_lt⟩ = ⟨1, ha_lt⟩ := by
        change (θ.toOrderHom 0).succ = ⟨1, ha_lt⟩
        rw [hθ0]; rfl
      have haux : ∀ (u₀ u₁ : Fin (m + 3)) (hu₀ : u₀ = ⟨0, ha0⟩) (hu₁ : u₁ = ⟨1, ha_lt⟩)
          (h0 : (zeroTruncationToArrows x (m + 1) z).obj u₀ =
            (zeroTruncationToArrows x (m + 1) z).obj ⟨0, ha0⟩)
          (h1 : (zeroTruncationToArrows x (m + 1) z).obj u₁ =
            (zeroTruncationToArrows x (m + 1) z).obj ⟨1, ha_lt⟩)
          (hle : u₀ ≤ u₁),
          (zeroTruncationToArrows x (m + 1) z).map (homOfLE hle) =
            eqToHom h0 ≫ (zeroTruncationToArrows x (m + 1) z).map (homOfLE (Fin.le_def.2 (Nat.le_succ 0))) ≫
              eqToHom h1.symm := by
        intro u₀ u₁ hu₀ hu₁ h0 h1 hle
        subst hu₀ hu₁
        simp
      exact haux (φ ⟨0, ha0⟩) (φ ⟨1, ha_lt⟩) hφ0 hφ1 (hφ_obj ⟨0, ha0⟩) (hφ_obj ⟨1, ha_lt⟩) _
    | succ a' =>
      have hsub := subsingleton_augIdx_hom
        ((zeroTruncationToArrows x (m + 1) z).obj (φ ⟨a' + 1, by omega⟩))
        ((zeroTruncationToArrows x (m + 1) z).obj (φ ⟨a' + 2, by omega⟩))
        (by rw [hφ_obj]; exact zeroTruncationToArrows_deg x (m + 1) z ⟨a', by omega⟩)
        (by rw [hφ_obj]; exact zeroTruncationToArrows_deg x (m + 1) z ⟨a' + 1, by omega⟩)
      exact Subsingleton.elim _ _
  simpa using hstep

private theorem finite_nonDegenerate_zeroTruncationRightCommaLink
    (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) (i : ℕ) :
    Finite ((PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u} 0) x).nonDegenerate i) := by
  classical
  let L := PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u} 0) x
  let x₀ := (AsSmall.down).obj (x.obj 0).unop
  let Target := (WithInitial.of ⦋0⦌ ⟶ x₀) ⊕ Unit
  have hFinTarget : Finite Target := by
    dsimp only [Target]
    cases x₀ with
    | star =>
      have : IsEmpty (WithInitial.of ⦋0⦌ ⟶ WithInitial.star) :=
        ⟨fun f ↦ WithInitial.false_of_to_star f⟩
      infer_instance
    | of n =>
      have : Finite (WithInitial.of ⦋0⦌ ⟶ WithInitial.of n) := by
        refine Finite.of_injective (fun f : WithInitial.of ⦋0⦌ ⟶ WithInitial.of n ↦
          ((WithInitial.incl (C := SimplexCategory)).preimage f).toOrderHom 0) fun f g h ↦ ?_
        have hpre : (WithInitial.incl (C := SimplexCategory)).preimage f =
            (WithInitial.incl (C := SimplexCategory)).preimage g :=
          SimplexCategory.Hom.ext_zero_left _ _ h
        calc
          f = (WithInitial.incl (C := SimplexCategory)).map
              ((WithInitial.incl (C := SimplexCategory)).preimage f) :=
            ((WithInitial.incl (C := SimplexCategory)).map_preimage f).symm
          _ = (WithInitial.incl (C := SimplexCategory)).map
              ((WithInitial.incl (C := SimplexCategory)).preimage g) := congrArg _ hpre
          _ = g := (WithInitial.incl (C := SimplexCategory)).map_preimage g
      infer_instance
  let enc (z : L _⦋i⦌) (t : Fin (i + 1)) : Target :=
    if h : (zeroTruncationToArrows x i z).obj t.succ = op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) then
      Sum.inl ((AsSmall.down).map ((eqToHom (zeroTruncationToArrows_obj_zero x i z).symm ≫
        (zeroTruncationToArrows x i z).map (homOfLE (Fin.zero_le t.succ)) ≫ eqToHom h).unop))
    else
      Sum.inr ()
  have henc_inj : Function.Injective enc := by
    intro z z' h
    refine zeroTruncationToArrows_injective x i ?_
    have hobj_eq (t : Fin (i + 2)) :
        (zeroTruncationToArrows x i z).obj t = (zeroTruncationToArrows x i z').obj t := by
      refine Fin.cases ((zeroTruncationToArrows_obj_zero x i z).trans
        (zeroTruncationToArrows_obj_zero x i z').symm) (fun t' ↦ ?_) t
      have ht := congrFun h t'
      dsimp only [enc] at ht
      by_cases hz : (zeroTruncationToArrows x i z).obj t'.succ = op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) <;>
        by_cases hz' : (zeroTruncationToArrows x i z').obj t'.succ = op (AsSmall.up.obj (WithInitial.of ⦋0⦌))
      · exact hz.trans hz'.symm
      · rw [dite_eq_left_of_eq_true (eq_true hz), dite_eq_right_of_eq_false (eq_false hz')] at ht
        exact nomatch ht
      · rw [dite_eq_right_of_eq_false (eq_false hz), dite_eq_left_of_eq_true (eq_true hz')] at ht
        exact nomatch ht
      · rcases augDegree_cases _ (zeroTruncationToArrows_deg x i z t') with h1 | h1
        · rcases augDegree_cases _ (zeroTruncationToArrows_deg x i z' t') with h2 | h2
          · exact h1.trans h2.symm
          · exact absurd h2 hz'
        · exact absurd h1 hz
    refine ComposableArrows.ext hobj_eq fun a ha ↦ ?_
    cases a with
    | zero =>
      let idx1 : Fin (i + 2) := ⟨1, by omega⟩
      have ht := congrFun h ⟨0, by omega⟩
      dsimp only [enc] at ht
      by_cases h1 : (zeroTruncationToArrows x i z).obj idx1 = op (AsSmall.up.obj (WithInitial.of ⦋0⦌))
      · have h1' : (zeroTruncationToArrows x i z').obj idx1 = op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
          (hobj_eq idx1).symm.trans h1
        have hts : (if h : (zeroTruncationToArrows x i z).obj idx1 = op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) then
              Sum.inl ((AsSmall.down).map ((eqToHom (zeroTruncationToArrows_obj_zero x i z).symm ≫
                (zeroTruncationToArrows x i z).map (homOfLE (Fin.zero_le idx1)) ≫ eqToHom h).unop))
            else Sum.inr ()) =
            (if h : (zeroTruncationToArrows x i z').obj idx1 = op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) then
              Sum.inl ((AsSmall.down).map ((eqToHom (zeroTruncationToArrows_obj_zero x i z').symm ≫
                (zeroTruncationToArrows x i z').map (homOfLE (Fin.zero_le idx1)) ≫ eqToHom h).unop))
            else Sum.inr ()) := ht
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1')] at hts
        have hdown := Sum.inl.inj hts
        have hunop : (eqToHom (zeroTruncationToArrows_obj_zero x i z).symm ≫
            (zeroTruncationToArrows x i z).map (homOfLE (Fin.zero_le idx1)) ≫ eqToHom h1).unop =
            (eqToHom (zeroTruncationToArrows_obj_zero x i z').symm ≫
            (zeroTruncationToArrows x i z').map (homOfLE (Fin.zero_le idx1)) ≫ eqToHom h1').unop :=
          ULift.ext hdown
        have hop := Quiver.Hom.unop_inj hunop
        have hmid : (zeroTruncationToArrows x i z).map (homOfLE (Fin.zero_le idx1)) ≫ eqToHom h1 =
            eqToHom (zeroTruncationToArrows_obj_zero x i z) ≫
              eqToHom (zeroTruncationToArrows_obj_zero x i z').symm ≫
              (zeroTruncationToArrows x i z').map (homOfLE (Fin.zero_le idx1)) ≫ eqToHom h1' := by
          have := congrArg (eqToHom (zeroTruncationToArrows_obj_zero x i z) ≫ ·) hop
          rw [← Category.assoc (eqToHom (zeroTruncationToArrows_obj_zero x i z)),
            eqToHom_trans, eqToHom_refl, Category.id_comp] at this
          exact this
        have hfinal := congrArg (· ≫ eqToHom h1.symm) hmid
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hfinal
        have hfinal2 : (zeroTruncationToArrows x i z).map (homOfLE (Fin.zero_le idx1)) =
            eqToHom (hobj_eq ⟨0, by omega⟩) ≫
              (zeroTruncationToArrows x i z').map (homOfLE (Fin.zero_le idx1)) ≫
              eqToHom (hobj_eq idx1).symm := by
          rw [hfinal]
          simp only [Category.assoc, eqToHom_trans]
          rw [← Category.assoc, ← Category.assoc, eqToHom_trans, Category.assoc]
          rfl
        exact hfinal2
      · have hstar : (zeroTruncationToArrows x i z).obj idx1 = op (AsSmall.up.obj WithInitial.star) :=
          (augDegree_cases _ (zeroTruncationToArrows_deg x i z ⟨0, by omega⟩)).resolve_right h1
        have hsub : Subsingleton ((zeroTruncationToArrows x i z).obj ⟨0, by omega⟩ ⟶
            (zeroTruncationToArrows x i z).obj idx1) := by
          rw [hstar]
          refine ⟨fun f g ↦ Quiver.Hom.unop_inj ?_⟩
          exact ULift.ext (WithInitial.starInitial.hom_ext f.unop.down g.unop.down)
        exact Subsingleton.elim _ _
    | succ a' =>
      have hsub := subsingleton_augIdx_hom
        ((zeroTruncationToArrows x i z).obj ⟨a' + 1, by omega⟩)
        ((zeroTruncationToArrows x i z).obj ⟨a' + 2, by omega⟩)
        (zeroTruncationToArrows_deg x i z ⟨a', by omega⟩)
        (zeroTruncationToArrows_deg x i z ⟨a' + 1, by omega⟩)
      exact Subsingleton.elim _ _
  have : Finite Target := hFinTarget
  exact Finite.of_injective (fun z : L.nonDegenerate i ↦ enc z.val)
    (fun z z' h ↦ Subtype.ext (henc_inj h))

/-- Every outgoing comma shape `rightCommaLink (truncatedAugmentedSimplexProperty 0) x` is a
finite simplicial set (in fact 1-dimensional with finitely many simplices in degrees 0 and 1). -/
instance finite_zeroTruncationRightCommaLink
    (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) :
    (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u} 0) x).Finite := by
  have : (PointwiseKanExtension.rightCommaLink (truncatedAugmentedSimplexProperty.{u} 0) x).HasDimensionLT 2 :=
    hasDimensionLT_zeroTruncationRightCommaLink x
  exact SSet.finite_of_hasDimensionLT _ 2 fun i _ ↦
    finite_nonDegenerate_zeroTruncationRightCommaLink x i

/-- Any quasicategory admitting all finite limits admits the degree-zero Čech comma limits
`HasZeroTruncationLimits C`. -/
theorem hasZeroTruncationLimits_of_finiteLimits {C : SSet.{u}}
    (hFin : ∀ (K : SSet.{u}), [K.Finite] → ∀ (d : K ⟶ C),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C, simplicialJoinInr _ _ ≫ q = d ∧
        IsLimitDiagram q) :
    GroupoidResolution.HasZeroTruncationLimits C :=
  fun _ d ↦ hFin _ d

/-! ### Section 2: Full subcategories of Čech nerves, resolutions, and effective epimorphisms -/

/-- Restriction of an augmented simplicial object to its augmentation edge `Δ¹ ⟶ C`. -/
@[expose] def cechAugmentationRestriction (C : SSet.{u}) :
    augmentedSimplicialObjectCategory C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  (pre augmentationEdgeMap.{u}).app C

/-- The object property on `h(C^{Δ_+ᵒᵖ})` selecting Čech nerves. -/
@[expose] def cechNerveProperty (C : SSet.{u}) :
    ObjectProperty (augmentedSimplicialObjectCategory C).HomotopyCategory := fun X ↦
  IsCechNerve ((functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
    (SSet.HomotopyCategory.objEquiv X))

/-- The full subcategory of `C^{Δ_+ᵒᵖ}` spanned by the Čech nerves. -/
@[expose] def cechNerves (C : SSet.{u}) : (augmentedSimplicialObjectCategory C).Subcomplex :=
  fullSubcategory (augmentedSimplicialObjectCategory C) (cechNerveProperty C)

/-- The object property on `h(C^{Δ_+ᵒᵖ})` selecting simplicial resolutions. -/
@[expose] def simplicialResolutionProperty (C : SSet.{u}) :
    ObjectProperty (augmentedSimplicialObjectCategory C).HomotopyCategory := fun X ↦
  IsSimplicialResolution ((functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
    (SSet.HomotopyCategory.objEquiv X))

/-- The full subcategory of `C^{Δ_+ᵒᵖ}` spanned by the simplicial resolutions. -/
@[expose] def simplicialResolutions (C : SSet.{u}) :
    (augmentedSimplicialObjectCategory C).Subcomplex :=
  fullSubcategory (augmentedSimplicialObjectCategory C) (simplicialResolutionProperty C)

/-- The object property on `h(Fun(Δ¹, C))` selecting effective epimorphisms. -/
@[expose] def effectiveEpimorphismProperty (C : SSet.{u}) :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory := fun X ↦
  IsEffectiveEpimorphism (arrowVertexEdge (SSet.HomotopyCategory.objEquiv X))

/-- The full subcategory of `Fun(Δ¹, C)` spanned by the effective epimorphisms. -/
@[expose] def effectiveEpimorphisms (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) (effectiveEpimorphismProperty C)

/-- The object property on `h(C^{Δᵒᵖ})` selecting effective groupoids. -/
@[expose] def effectiveGroupoidProperty (C : SSet.{u}) :
    ObjectProperty (simplicialObjectCategory C).HomotopyCategory := fun X ↦
  IsEffectiveGroupoid (simplicialObjectVertexEquiv C (SSet.HomotopyCategory.objEquiv X))

/-- The full subcategory of `C^{Δᵒᵖ}` spanned by the effective groupoids. -/
@[expose] def effectiveGroupoids (C : SSet.{u}) : (simplicialObjectCategory C).Subcomplex :=
  fullSubcategory (simplicialObjectCategory C) (effectiveGroupoidProperty C)

/-- The object property on `h(C^{Δᵒᵖ})` selecting effective group objects (effective groupoids
whose degree-0 object is final). -/
@[expose] def effectiveGroupObjectProperty (C : SSet.{u}) :
    ObjectProperty (simplicialObjectCategory C).HomotopyCategory := fun X ↦
  IsEffectiveGroupoid (simplicialObjectVertexEquiv C (SSet.HomotopyCategory.objEquiv X)) ∧
    IsFinal C (SSet.yonedaEquiv
      ((simplicialObjectVertexEquiv C (SSet.HomotopyCategory.objEquiv X)).degree 0))

/-- The full subcategory of `C^{Δᵒᵖ}` spanned by the effective group objects. -/
@[expose] def effectiveGroupObjects (C : SSet.{u}) : (simplicialObjectCategory C).Subcomplex :=
  fullSubcategory (simplicialObjectCategory C) (effectiveGroupObjectProperty C)

/-! ### Section 3: Trivial Kan fibrations for Čech nerves and simplicial resolutions -/

private abbrev O := SSet.opFunctor.{u}

private instance : O.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
private instance : PreservesLimits O.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
private instance : MonoidalClosedFunctor O.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts O SSet.opEquivalence.toAdjunction

private def fnOpIso (B D : SSet.{u}) :
    ((ihom B).obj D).op ≅ (ihom B.op).obj D.op :=
  asIso ((expComparison O B).app D)

private theorem fnOpIso_pre {A B D : SSet.{u}} (i : A ⟶ B) :
    O.map ((pre i).app D) ≫ (fnOpIso A D).hom =
      (fnOpIso B D).hom ≫ (pre (O.map i)).app D.op :=
  (congrArg (fun t ↦ t.app D) (expComparison_whiskerLeft O i)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fnOpIso_vertex {B D : SSet.{u}} (f : B ⟶ D) :
    (fnOpIso B D).hom.app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv B D f)) =
      functionSpaceVertexEquiv B.op D.op (O.map f) := by
  let v := functionSpaceVertexEquiv B D f
  let q : (Δ[0] : SSet.{u}) ⟶ (ihom B).obj D := yonedaEquiv.symm v
  let E := fnOpIso B D
  let j := stdSimplex.opIso.{u} ⦋0⦌
  apply yonedaEquiv.symm.injective
  have hv : yonedaEquiv.symm (opObjEquiv.symm v) = j.inv ≫ O.map q := by
    rw [yonedaEquiv_symm_zero]
    change _ = j.inv ≫ O.map (yonedaEquiv.symm v)
    rw [yonedaEquiv_symm_zero, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have ha : yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) =
      yonedaEquiv.symm (opObjEquiv.symm v) ≫ E.hom := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
  change yonedaEquiv.symm (E.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) = _
  rw [ha, hv, Category.assoc]
  apply uncurry_injective
  rw [uncurry_natural_left]
  have hunc : uncurry (O.map q ≫ E.hom) =
      inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫ O.map (uncurry q) := by
    rw [uncurry_natural_left]
    change B.op ◁ O.map q ≫ uncurry ((expComparison O B).app D) = _
    rw [uncurry_expComparison,
      ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
      ← Functor.map_comp, ← uncurry_eq]
  rw [hunc, uncurry_functionSpaceVertex]
  change B.op ◁ j.inv ≫ inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫
    O.map (uncurry q) = _
  have hq : uncurry q = CartesianMonoidalCategory.fst B Δ[0] ≫ f := uncurry_functionSpaceVertex f
  have hf : inv (CartesianMonoidalCategory.prodComparison O B Δ[0]) ≫
      O.map (CartesianMonoidalCategory.fst B Δ[0]) =
      CartesianMonoidalCategory.fst B.op (Δ[0] : SSet.{u}).op := by
    rw [IsIso.inv_comp_eq]
    exact (CartesianMonoidalCategory.prodComparison_fst O B Δ[0]).symm
  rw [hq, Functor.map_comp,
    ← Category.assoc (inv (CartesianMonoidalCategory.prodComparison O B Δ[0])),
    hf, CartesianMonoidalCategory.whiskerLeft_fst_assoc, uncurry_functionSpaceVertex]

private def fullSubcategoryIsoOfAmbientIso {A B : SSet.{u}} (e : A ≅ B)
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (hPQ : ∀ x : A _⦋0⦌,
      e.hom.app (op ⦋0⦌) x ∈ (fullSubcategory B Q).obj (op ⦋0⦌) ↔
        x ∈ (fullSubcategory A P).obj (op ⦋0⦌)) :
    (fullSubcategory A P : SSet.{u}) ≅ (fullSubcategory B Q : SSet.{u}) where
  hom := Subcomplex.lift ((fullSubcategory A P).ι ≫ e.hom) (by
    apply range_le_fullSubcategory_of_vertices
    intro z
    exact (mem_fullSubcategory_obj_zero Q _).1 ((hPQ z.val).2 z.property))
  inv := Subcomplex.lift ((fullSubcategory B Q).ι ≫ e.inv) (by
    apply range_le_fullSubcategory_of_vertices
    intro z
    have h1 : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z.val) = z.val :=
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) z.val
    exact (mem_fullSubcategory_obj_zero P _).1 ((hPQ _).1 (h1.symm ▸ z.property)))
  hom_inv_id := (cancel_mono (fullSubcategory A P).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp])
  inv_hom_id := (cancel_mono (fullSubcategory B Q).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp])

@[reassoc]
private theorem fullSubcategoryIsoOfAmbientIso_hom_ι {A B : SSet.{u}} (e : A ≅ B)
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (hPQ : ∀ x : A _⦋0⦌,
      e.hom.app (op ⦋0⦌) x ∈ (fullSubcategory B Q).obj (op ⦋0⦌) ↔
        x ∈ (fullSubcategory A P).obj (op ⦋0⦌)) :
    (fullSubcategoryIsoOfAmbientIso e P Q hPQ).hom ≫ (fullSubcategory B Q).ι =
      (fullSubcategory A P).ι ≫ e.hom := by
  dsimp only [fullSubcategoryIsoOfAmbientIso]
  exact Subcomplex.lift_ι _ _

/-- Restriction of a simplicial map `q : E ⟶ B` to full subcategories `P ⊆ E` and `Q ⊆ B`
whenever `q` sends `P`-vertices into `Q`-vertices. -/
@[expose] def fullSubcategoryMap {E B : SSet.{u}} (q : E ⟶ B)
    (P : ObjectProperty E.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (hPQ : ∀ x : E _⦋0⦌, P (SSet.HomotopyCategory.mk x) → Q (SSet.HomotopyCategory.mk (q.app (op ⦋0⦌) x))) :
    (fullSubcategory E P : SSet.{u}) ⟶ (fullSubcategory B Q : SSet.{u}) :=
  Subcomplex.lift ((fullSubcategory E P).ι ≫ q)
    (range_le_fullSubcategory_of_vertices Q _ fun x ↦
      hPQ x.val ((mem_fullSubcategory_obj_zero P x.val).1 x.property))

@[simp, reassoc]
theorem fullSubcategoryMap_ι {E B : SSet.{u}} (q : E ⟶ B)
    (P : ObjectProperty E.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (hPQ : ∀ x : E _⦋0⦌, P (SSet.HomotopyCategory.mk x) → Q (SSet.HomotopyCategory.mk (q.app (op ⦋0⦌) x))) :
    fullSubcategoryMap q P Q hPQ ≫ (fullSubcategory B Q).ι = (fullSubcategory E P).ι ≫ q :=
  Subcomplex.lift_ι _ _

/-- Restricting a trivial Kan fibration to matching full subcategories yields a trivial Kan
fibration. -/
theorem trivialKanFibrations_fullSubcategory_of_iff {E B : SSet.{u}} {q : E ⟶ B}
    (hq : trivialKanFibrations q)
    (P : ObjectProperty E.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (hPQ : ∀ x : E _⦋0⦌, P (SSet.HomotopyCategory.mk x) ↔ Q (SSet.HomotopyCategory.mk (q.app (op ⦋0⦌) x))) :
    trivialKanFibrations (fullSubcategoryMap q P Q (fun x hx ↦ (hPQ x).1 hx)) := by
  let f := fullSubcategoryMap q P Q (fun x hx ↦ (hPQ x).1 hx)
  have hpb : IsPullback f (fullSubcategory E P).ι (fullSubcategory B Q).ι q := by
    refine IsPullback.mk' (Subcomplex.lift_ι _ _) ?_ ?_
    · intro T l r _ h2
      exact (cancel_mono (fullSubcategory E P).ι).1 h2
    · intro T a b h
      have hb_le : Subcomplex.range b ≤ fullSubcategory E P := by
        intro d y hy
        obtain ⟨t, rfl⟩ := hy
        refine (mem_fullSubcategory_obj P _).2 fun v ↦ ?_
        have hmem := (mem_fullSubcategory_obj Q _).1 (a.app d t).property v
        have hcomm := ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (T.map v.op t)
        have hqeq : q.app (op ⦋0⦌) (E.map v.op (b.app d t)) =
            B.map v.op ((a.app d t).val) := by
          have hb : q.app (op ⦋0⦌) (E.map v.op (b.app d t)) = (b ≫ q).app (op ⦋0⦌) (T.map v.op t) := by
            have hnb := ConcreteCategory.congr_hom (b.naturality v.op) t
            change q.app (op ⦋0⦌) (E.map v.op (b.app d t)) = q.app (op ⦋0⦌) (b.app (op ⦋0⦌) (T.map v.op t))
            exact congrArg (fun w ↦ q.app (op ⦋0⦌) w) hnb.symm
          rw [hb, ← hcomm]
          exact ConcreteCategory.congr_hom ((a ≫ (fullSubcategory B Q).ι).naturality v.op) t
        exact (hPQ _).2 (hqeq.symm ▸ hmem)
      refine ⟨Subcomplex.lift b hb_le, ?_, Subcomplex.lift_ι b hb_le⟩
      apply (cancel_mono (fullSubcategory B Q).ι).1
      rw [Category.assoc, fullSubcategoryMap_ι, ← Category.assoc, Subcomplex.lift_ι b hb_le, ← h]
  exact trivialKanFibrations.of_isPullback hpb.flip hq

open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **Čech nerve restriction is a trivial Kan fibration** (dual to HTT Proposition 4.3.2.15).
When `C` admits degree-zero Čech limits (`HasZeroTruncationLimits C`), restricting a Čech nerve
to its augmentation edge gives a trivial Kan fibration `cechNerves C ⟶ Fun(Δ¹, C)`. -/
theorem trivialKanFibrations_cechNervesRestriction {C : SSet.{u}} [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    trivialKanFibrations ((cechNerves C).ι ≫ cechAugmentationRestriction C) := by
  let B := augmentedSimplicialObjectIndex.{u}
  let : B.Quasicategory := by dsimp [B, augmentedSimplicialObjectIndex]; infer_instance
  let P := truncatedAugmentedSimplexProperty.{u} 0
  let i := (fullSubcategory B P).ι
  -- First reduce from `augmentationEdgeMap` to `i = (truncatedAugmentedSimplexIndex 0).ι`.
  have haug : cechAugmentationRestriction C =
      (pre i).app C ≫ (pre truncatedAugmentationEdgeIso.hom).app C := by
    dsimp only [cechAugmentationRestriction]
    rw [← NatTrans.comp_app, ← pre_map]
    exact congrArg (fun g ↦ (pre g).app C) truncatedAugmentationEdgeIso_hom_comp_ι.symm
  rw [haug, ← Category.assoc]
  have : IsIso ((pre truncatedAugmentationEdgeIso.hom).app C) := by
    exact ⟨(pre truncatedAugmentationEdgeIso.inv).app C,
      by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl,
      by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl⟩
  refine trivialKanFibrations.comp_mem _ _ ?_ (trivialKanFibrations.of_isIso _)
  -- Now pass to opposites via `rlp_monomorphisms_op_iff`!
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff,
    ← trivialKanFibrations_eq_rlp_monomorphisms]
  let Pop := oppositeObjectProperty P
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let p := terminal.from C.op
  let G := terminal.from B.op
  have hp : SSet.categoricalFibrations p :=
    (quasicategory_iff_categoricalFibrations_terminal_from C.op).1 inferInstance
  let eB := FullInclusionKanExtension.terminalSectionSpaceIso (D := C.op) G
  let eA := FullInclusionKanExtension.terminalSectionSpaceIso (D := C.op) ((fullSubcategory B.op Pop).ι ≫ G)
  let eSub := fullSubcategoryOppositeIso P
  -- `HasPointwiseExtensions Pop p G` from `hLimits`!
  have hExt : HasPointwiseExtensions Pop p G := by
    intro F₀ _
    let W₀ : (fullSubcategory B P : SSet.{u}) ⟶ C :=
      SSet.opEquivalence.fullyFaithfulFunctor.preimage (eSub.hom ≫ F₀)
    have hW₀ : O.map W₀ = eSub.hom ≫ F₀ :=
      SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
    obtain ⟨W, hPrefix, hCech⟩ := GroupoidResolution.exists_cechNerve_of_zeroTruncationLimits hLimits W₀
    have hR := (isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension P W).1 hCech
    have hL := (isPointwiseRelativeRightKanExtension_iff_opposite P (i ≫ W) (terminal.from C)
      (terminal.from B) W).1 (hPrefix ▸ hR)
    -- Transport `hL` along the terminal iso `(⊤_ SSet).op ≅ ⊤_ SSet` and `F₀`.
    have hF₀eq : oppositeFullSubcategoryDiagram P (i ≫ W) = F₀ := by
      have hP : i ≫ W = W₀ := hPrefix
      rw [hP]
      dsimp only [oppositeFullSubcategoryDiagram]
      rw [hW₀, Iso.inv_hom_id_assoc]
    rw [hF₀eq] at hL
    have hT : IsTerminal (O.{u}.obj (⊤_ SSet.{u})) :=
      Limits.IsTerminal.isTerminalObj O.{u} _ terminalIsTerminal
    refine ⟨O.{u}.map W, hL.prefix_eq, terminalIsTerminal.hom_ext _ _, fun y ↦ ?_⟩
    have hpt := hL.pointwise y
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hT] at hpt
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff]
    exact hpt
  -- Compare `O.map ((cechNerves C).ι ≫ (pre i).app C)` with the trivial Kan fibration
  -- `pointwiseRestriction Pop p G ≫ (commaColimitDiagramsIso Pop p G hExt).hom`!
  let r := pointwiseRestriction Pop p G ≫ (commaColimitDiagramsIso Pop p G hExt).hom
  have hrTriv : trivialKanFibrations r :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction Pop p G hp)
      (trivialKanFibrations.of_isIso _)
  let isoTarget : ((ihom (fullSubcategory B P : SSet.{u})).obj C).op ≅
      sectionSpace p ((fullSubcategory B.op Pop).ι ≫ G) :=
    fnOpIso _ C ≪≫
      { hom := (pre eSub.inv).app C.op
        inv := (pre eSub.hom).app C.op
        hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
        inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl } ≪≫
      eA.symm
  -- Identify the vertex membership of `(cechNerves C).op` with `pointwiseExtensions Pop p G`
  -- under `fnOpIso B C ≪≫ eB.symm`.
  let isoAmb : (augmentedSimplicialObjectCategory C).op ≅ sectionSpace p G :=
    fnOpIso B C ≪≫ eB.symm
  have hmem (z : (augmentedSimplicialObjectCategory C).op _⦋0⦌) :
      (isoAmb.hom.app (op ⦋0⦌) z) ∈ (pointwiseExtensions Pop p G).obj (op ⦋0⦌) ↔
        SSet.opObjEquiv z ∈ (cechNerves C).obj (op ⦋0⦌) := by
    obtain ⟨w, rfl⟩ := SSet.opObjEquiv.symm.surjective z
    obtain ⟨V, rfl⟩ := (functionSpaceVertexEquiv B C).surjective w
    rw [Equiv.apply_symm_apply, mem_pointwiseExtensions_vertex, cechNerves,
      mem_fullSubcategory_obj_zero]
    change IsPointwiseRelativeLeftKanExtension Pop _ p G
      (strictSectionVertexEquiv p G (isoAmb.hom.app (op ⦋0⦌) _)).val ↔ IsCechNerve V
    have hproj : (strictSectionVertexEquiv p G (isoAmb.hom.app (op ⦋0⦌)
        (opObjEquiv.symm (functionSpaceVertexEquiv B C V)))).val = O.{u}.map V := by
      apply (functionSpaceVertexEquiv B.op C.op).injective
      rw [strictSectionVertex_projection]
      change (isoAmb.hom ≫ eB.hom).app (op ⦋0⦌) (opObjEquiv.symm (functionSpaceVertexEquiv B C V)) = _
      dsimp only [isoAmb, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact fnOpIso_vertex V
    rw [hproj, isCechNerve_iff_isPointwiseRightKan,
      isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension,
      isPointwiseRelativeRightKanExtension_iff_opposite]
    have hT : IsTerminal (O.{u}.obj (⊤_ SSet.{u})) :=
      Limits.IsTerminal.isTerminalObj O.{u} _ terminalIsTerminal
    have hpref : (fullSubcategory B.op Pop).ι ≫ O.{u}.map V =
        oppositeFullSubcategoryDiagram P (i ≫ V) := by
      dsimp only [oppositeFullSubcategoryDiagram]
      rw [Functor.map_comp, ← Category.assoc, ← fullSubcategoryOppositeIso_hom_ι P,
        Iso.inv_hom_id_assoc]
    rw [hpref]
    constructor
    · intro hL
      refine ⟨hL.prefix_eq, hT.hom_ext _ _, fun y ↦ ?_⟩
      have hpt := hL.pointwise y
      rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_terminal_iff] at hpt
      rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hT]
      exact hpt
    · intro hL
      refine ⟨hL.prefix_eq, terminalIsTerminal.hom_ext _ _, fun y ↦ ?_⟩
      have hpt := hL.pointwise y
      rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hT] at hpt
      rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_terminal_iff]
      exact hpt
  let eCechOp := fullSubcategoryOppositeIso (cechNerveProperty C)
  let subOpIso : ((cechNerves C : SSet.{u}).op) ≅ (pointwiseExtensions Pop p G : SSet.{u}) :=
    eCechOp ≪≫ fullSubcategoryIsoOfAmbientIso isoAmb
      (oppositeObjectProperty (cechNerveProperty C)) (pointwiseExtensionObjects Pop p G) (fun z ↦ by
        refine (hmem z).trans ?_
        rw [cechNerves, mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
        rfl)
  have hsq : subOpIso.hom ≫ r = O.{u}.map ((cechNerves C).ι ≫ (pre i).app C) ≫ isoTarget.hom := by
    apply (cancel_mono eA.hom).1
    have h1 : subOpIso.hom ≫ r ≫ eA.hom =
        O.{u}.map (cechNerves C).ι ≫ (fnOpIso B C).hom ≫ (pre (fullSubcategory B.op Pop).ι).app C.op := by
      have hr_ι : r = (pointwiseExtensions Pop p G).ι ≫
          sectionSpaceRestriction (fullSubcategory B.op Pop).ι p G := by
        dsimp only [r, commaColimitDiagramsIso]
        exact pointwiseRestriction_ι Pop p G
      rw [hr_ι, Category.assoc, FullInclusionKanExtension.terminalSectionSpaceIso_restriction,
        ← Category.assoc]
      have hsub : subOpIso.hom ≫ (pointwiseExtensions Pop p G).ι =
          O.{u}.map (cechNerves C).ι ≫ isoAmb.hom := by
        dsimp only [subOpIso, Iso.trans_hom]
        rw [Category.assoc, fullSubcategoryIsoOfAmbientIso_hom_ι, ← Category.assoc,
          fullSubcategoryOppositeIso_hom_ι]
        rfl
      rw [hsub, Category.assoc]
      dsimp only [isoAmb, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id_assoc]
    have h2 : O.{u}.map ((cechNerves C).ι ≫ (pre i).app C) ≫ isoTarget.hom ≫ eA.hom =
        O.{u}.map (cechNerves C).ι ≫ (fnOpIso B C).hom ≫ (pre (fullSubcategory B.op Pop).ι).app C.op := by
      dsimp only [isoTarget, Iso.trans_hom, Iso.symm_hom]
      rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, ← Category.assoc (O.{u}.map ((pre i).app C)), fnOpIso_pre, Category.assoc,
        ← NatTrans.comp_app, ← pre_map, ← fullSubcategoryOppositeIso_hom_ι P, Iso.inv_hom_id_assoc]
    rw [Category.assoc, h1, Category.assoc, h2]
  exact (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk subOpIso isoTarget hsq)).2 hrTriv

/-! ### Section 4: The Čech nerve functor and its underlying groupoid -/

/-- A chosen strict section of `cechNerves C ⟶ Fun(Δ¹, C)` when `C` has degree-zero Čech limits. -/
def cechNerveSection (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cechNerves C : SSet.{u}) :=
  (exists_section_of_trivialKanFibrations (trivialKanFibrations_cechNervesRestriction hLimits)).choose

@[simp, reassoc]
theorem cechNerveSection_comp_restriction (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    cechNerveSection C hLimits ≫ (cechNerves C).ι ≫ cechAugmentationRestriction C = 𝟙 _ :=
  (exists_section_of_trivialKanFibrations
    (trivialKanFibrations_cechNervesRestriction hLimits)).choose_spec

/-- The Čech nerve functor `Č : Fun(Δ¹, C) ⟶ C^{Δ_+ᵒᵖ}` (HTT §6.2.3 and Lemma 7.2.2.11). -/
@[expose] def cechNerveFunctor (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    (ihom (Δ[1] : SSet.{u})).obj C ⟶ augmentedSimplicialObjectCategory C :=
  cechNerveSection C hLimits ≫ (cechNerves C).ι

@[simp, reassoc]
theorem cechNerveFunctor_comp_augmentationRestriction (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    cechNerveFunctor C hLimits ≫ cechAugmentationRestriction C = 𝟙 _ := by
  rw [cechNerveFunctor, Category.assoc, cechNerveSection_comp_restriction]

/-- The composite functor `p : Fun(Δ¹, C) ⟶ C^{Δ_+ᵒᵖ} ⟶ C^{Δᵒᵖ}` sending each morphism to the
underlying simplicial object (groupoid) of its Čech nerve (HTT Lemma 7.2.2.11). -/
@[expose] def cechUnderlyingGroupoid (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C) :
    (ihom (Δ[1] : SSet.{u})).obj C ⟶ simplicialObjectCategory C :=
  cechNerveFunctor C hLimits ≫ GroupoidResolution.forgetMap C

/-- The augmented simplicial object assigned by `cechNerveFunctor` to a vertex `v` of `Fun(Δ¹, C)`
is a Čech nerve of `arrowVertexEdge v`. -/
theorem isCechNerveOf_cechNerveFunctor (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    IsCechNerveOf
      ((functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
        ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v))
      (arrowVertexEdge v) := by
  let V : AugmentedSimplicialObjectIn C :=
    (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
      ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v)
  refine ⟨?_, ?_⟩
  · have hmem := ((cechNerveSection C hLimits).app (op ⦋0⦌) v).property
    exact (mem_fullSubcategory_obj_zero (cechNerveProperty C) _).1 hmem
  · have hsec := ConcreteCategory.congr_hom
      (congr_app (cechNerveFunctor_comp_augmentationRestriction C hLimits) (op ⦋0⦌)) v
    have hres : (cechAugmentationRestriction C).app (op ⦋0⦌)
        ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v) = v := hsec
    have heq : (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C) (augmentationEdgeMap ≫ V) = v := by
      have h1 := functionSpaceVertexEquiv_pre augmentationEdgeMap V
      change (cechAugmentationRestriction C).app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ C V) = _ at h1
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm.trans hres
    have hy : SSet.yonedaEquiv (augmentationEdgeMap ≫ V) = (arrowVertexEdge v).edge := by
      have h2 := congrArg (SSet.yonedaEquiv ∘ (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm) heq
      dsimp only [Function.comp_apply] at h2
      rw [Equiv.symm_apply_apply] at h2
      exact h2
    rw [augmentationEdgeMap_comp, Equiv.apply_symm_apply] at hy
    exact hy

private theorem simplicialObjectVertexEquiv_functionSpaceVertexEquiv {C : SSet.{u}}
    (U : SimplicialObjectIn C) :
    simplicialObjectVertexEquiv C (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C U) = U := by
  dsimp only [simplicialObjectVertexEquiv, Equiv.coe_fn_mk]
  rw [uncurry_functionSpaceVertex, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
    Category.id_comp]

/-- The simplicial object assigned by `cechUnderlyingGroupoid` to a vertex `v` is the underlying
simplicial object of `cechNerveFunctor` at `v`. -/
theorem cechUnderlyingGroupoid_vertex_eq (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    simplicialObjectVertexEquiv C ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v) =
      AugmentedSimplicialObjectIn.forget
        ((functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
          ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v)) := by
  let V : AugmentedSimplicialObjectIn C :=
    (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
      ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v)
  change simplicialObjectVertexEquiv C
    ((GroupoidResolution.forgetMap C).app (op ⦋0⦌)
      ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v)) = V.forget
  have h1 : (cechNerveFunctor C hLimits).app (op ⦋0⦌) v =
      functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V :=
    (Equiv.apply_symm_apply _ _).symm
  rw [h1]
  have h2 := functionSpaceVertexEquiv_pre simplicialObjectAugmentationInclusion.{u} V
  change (GroupoidResolution.forgetMap C).app (op ⦋0⦌)
    (functionSpaceVertexEquiv _ C V) =
    functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C (simplicialObjectAugmentationInclusion.{u} ≫ V) at h2
  rw [h2, ← AugmentedSimplicialObjectIn.forget_eq]
  exact simplicialObjectVertexEquiv_functionSpaceVertexEquiv V.forget

/-! ### Section 5: Trivial Kan fibration for simplicial resolutions -/

open PointwiseKanExtension in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **Simplicial resolution forgetful map is a trivial Kan fibration** (HTT Proposition 4.3.2.15).
When `C` admits geometric realizations (`HasSimplicialRealizations C`), forgetting the
augmentation gives a trivial Kan fibration `simplicialResolutions C ⟶ C^{Δᵒᵖ}`. -/
theorem trivialKanFibrations_simplicialResolutionsForget {C : SSet.{u}} [C.Quasicategory]
    (hReal : GroupoidResolution.HasSimplicialRealizations C) :
    trivialKanFibrations ((simplicialResolutions C).ι ≫ GroupoidResolution.forgetMap C) := by
  let K := (simplexCategoryNerve.{u}).op
  let : (simplexCategoryNerve.{u}).Quasicategory := by
    unfold simplexCategoryNerve; infer_instance
  let : K.Quasicategory := quasicategory_op
  let : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  let Q := simplicialJoin K (Δ[0] : SSet.{u})
  let : Q.Quasicategory := quasicategory_simplicialJoin K Δ[0]
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let P := rightConeBaseObjects K
  let j := (fullSubcategory Q P).ι
  let p := terminal.from C
  let G := terminal.from Q
  have hp : SSet.categoricalFibrations p :=
    (quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance
  let eQ := FullInclusionKanExtension.terminalSectionSpaceIso (D := C) G
  let eK := FullInclusionKanExtension.terminalSectionSpaceIso (D := C) (j ≫ G)
  let eAug := simplicialObjectAugmentationIso.{u}
  let eBase := rightConeBaseIso K
  have hExt : HasPointwiseExtensions P p G := by
    intro F₀ _
    let U : SimplicialObjectIn C := eBase.hom ≫ F₀
    obtain ⟨V, hV⟩ := hReal U
    let qBar : Q ⟶ C := augmentedSimplicialObjectConeEquiv C V
    have hqBar : simplicialJoinInl K Δ[0] ≫ qBar = U := by
      rw [augmentedSimplicialObjectConeEquiv_inl]
      exact hV.1
    have hpt := (isPointwiseRelativeLeftKanExtension_rightCone_iff p U G qBar hqBar
      (terminalIsTerminal.hom_ext _ _)).2 ((isRelativeColimitDiagram_terminal_iff qBar).2 hV.2)
    have hF₀ : eBase.inv ≫ U = F₀ := by
      dsimp only [U]
      rw [Iso.inv_hom_id_assoc]
    rw [hF₀] at hpt
    exact ⟨qBar, hpt⟩
  let r := pointwiseRestriction P p G ≫ (commaColimitDiagramsIso P p G hExt).hom
  have hrTriv : trivialKanFibrations r :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P p G hp)
      (trivialKanFibrations.of_isIso _)
  -- Compare `augmentedSimplicialObjectCategory C` with `sectionSpace p G` via `eAug.hom` and `eQ`,
  -- and `simplicialObjectCategory C` with `sectionSpace p (j ≫ G)` via `eBase.inv` and `eK`.
  let isoAmb : augmentedSimplicialObjectCategory C ≅ sectionSpace p G :=
    { hom := (pre eAug.hom).app C
      inv := (pre eAug.inv).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl } ≪≫
    eQ.symm
  let isoTarget : simplicialObjectCategory C ≅ sectionSpace p (j ≫ G) :=
    { hom := (pre eBase.inv).app C
      inv := (pre eBase.hom).app C
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl } ≪≫
    eK.symm
  have hmem (z : (augmentedSimplicialObjectCategory C) _⦋0⦌) :
      isoAmb.hom.app (op ⦋0⦌) z ∈ (pointwiseExtensions P p G).obj (op ⦋0⦌) ↔
        z ∈ (simplicialResolutions C).obj (op ⦋0⦌) := by
    obtain ⟨V, rfl⟩ := (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).surjective z
    rw [mem_pointwiseExtensions_vertex, simplicialResolutions, mem_fullSubcategory_obj_zero]
    change IsPointwiseRelativeLeftKanExtension P _ p G
      (strictSectionVertexEquiv p G (isoAmb.hom.app (op ⦋0⦌) _)).val ↔ IsSimplicialResolution V
    have hproj : (strictSectionVertexEquiv p G (isoAmb.hom.app (op ⦋0⦌)
        (functionSpaceVertexEquiv _ C V))).val = augmentedSimplicialObjectConeEquiv C V := by
      apply (functionSpaceVertexEquiv Q C).injective
      rw [strictSectionVertex_projection]
      change (isoAmb.hom ≫ eQ.hom).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V) = _
      dsimp only [isoAmb, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [functionSpaceVertexEquiv_pre, ← augmentedSimplicialObjectConeEquiv_apply]
    rw [hproj]
    have hpref : j ≫ augmentedSimplicialObjectConeEquiv C V =
        eBase.inv ≫ (simplicialJoinInl K Δ[0] ≫ augmentedSimplicialObjectConeEquiv C V) := by
      rw [← Category.assoc, rightConeBaseIso_inv_diagram]
    rw [hpref, isPointwiseRelativeLeftKanExtension_rightCone_iff p _ G _ rfl
      (terminalIsTerminal.hom_ext _ _), isRelativeColimitDiagram_terminal_iff]
    rfl
  let subIso : (simplicialResolutions C : SSet.{u}) ≅ (pointwiseExtensions P p G : SSet.{u}) :=
    fullSubcategoryIsoOfAmbientIso isoAmb
      (simplicialResolutionProperty C) (pointwiseExtensionObjects P p G) hmem
  have hsq : subIso.hom ≫ r =
      ((simplicialResolutions C).ι ≫ GroupoidResolution.forgetMap C) ≫ isoTarget.hom := by
    apply (cancel_mono eK.hom).1
    have h1 : subIso.hom ≫ r ≫ eK.hom =
        (simplicialResolutions C).ι ≫ (pre eAug.hom).app C ≫ (pre j).app C := by
      have hr_ι : r = (pointwiseExtensions P p G).ι ≫ sectionSpaceRestriction j p G := by
        dsimp only [r, commaColimitDiagramsIso]
        exact pointwiseRestriction_ι P p G
      rw [hr_ι, Category.assoc, FullInclusionKanExtension.terminalSectionSpaceIso_restriction,
        ← Category.assoc]
      have hsub : subIso.hom ≫ (pointwiseExtensions P p G).ι =
          (simplicialResolutions C).ι ≫ isoAmb.hom := fullSubcategoryIsoOfAmbientIso_hom_ι ..
      rw [hsub, Category.assoc]
      dsimp only [isoAmb, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, Iso.inv_hom_id_assoc]
    have h2 : ((simplicialResolutions C).ι ≫ GroupoidResolution.forgetMap C) ≫
        isoTarget.hom ≫ eK.hom =
        (simplicialResolutions C).ι ≫ (pre eAug.hom).app C ≫ (pre j).app C := by
      dsimp only [isoTarget, Iso.trans_hom, Iso.symm_hom, GroupoidResolution.forgetMap]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← NatTrans.comp_app, ← pre_map, ← NatTrans.comp_app, ← pre_map]
      have hcomp : j ≫ eAug.hom = eBase.inv ≫ simplicialObjectAugmentationInclusion := by
        dsimp only [j]
        rw [← rightConeBaseIso_inv_diagram K, Category.assoc, simplicialObjectAugmentationIso_inl]
      rw [hcomp]
    rw [Category.assoc, h1, Category.assoc, h2]
  exact (trivialKanFibrations.arrow_mk_iso_iff (Arrow.isoMk subIso isoTarget hsq)).2 hrTriv

/-! ### Section 6: Categorical equivalences induced by `cechUnderlyingGroupoid` -/

/-- For a simplicial resolution `V`, its underlying simplicial object `V.forget` is an effective
groupoid if and only if `V` itself is a Čech nerve. -/
theorem isEffectiveGroupoid_forget_iff_isCechNerve {C : SSet.{u}} [C.Quasicategory]
    (hReal : GroupoidResolution.HasSimplicialRealizations C) {V : AugmentedSimplicialObjectIn C}
    (hV : IsSimplicialResolution V) :
    IsEffectiveGroupoid V.forget ↔ IsCechNerve V := by
  refine ⟨fun ⟨W, ⟨hWf, hWres⟩, hWcech⟩ ↦ ?_, fun hCech ↦ ⟨V, ⟨rfl, hV⟩, hCech⟩⟩
  -- Both `V` and `W` lie in `simplicialResolutions C` and map to the same vertex `V.forget`
  -- under the trivial Kan fibration `(simplicialResolutions C).ι ≫ forgetMap C`.
  let q := (simplicialResolutions C).ι ≫ GroupoidResolution.forgetMap C
  have hq : trivialKanFibrations q := trivialKanFibrations_simplicialResolutionsForget hReal
  have hrlp : (monomorphisms SSet.{u}).rlp q := by rwa [SSet.rlp_monomorphisms]
  let vV : (simplicialResolutions C : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsSimplicialResolution ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C V))
        rw [Equiv.symm_apply_apply]; exact hV)⟩
  let vW : (simplicialResolutions C : SSet.{u}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C W,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsSimplicialResolution ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C W))
        rw [Equiv.symm_apply_apply]; exact hWres)⟩
  have hqeq : q.app (op ⦋0⦌) vV = q.app (op ⦋0⦌) vW := by
    change (GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V) =
      (GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C W)
    rw [GroupoidResolution.forgetMap, functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre,
      ← AugmentedSimplicialObjectIn.forget_eq, ← AugmentedSimplicialObjectIn.forget_eq, hWf]
  -- Lift the constant `coherentIso` over `q vV` connecting `vW` to `vV`.
  let a : (boundary.{u} 1 : SSet.{u}) ⟶ (simplicialResolutions C : SSet.{u}) :=
    by
      -- Even simpler: lift `coherentIso`? No, `q` is a categorical equivalence (`rlp_monomorphisms`)
      -- so `mapHomotopyCategory q` is an equivalence, hence reflects isos!
      exact SSet.const vW
  have hcat : SimplicialMap.IsCategoricalEquivalence q :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).2
      (categoricalEquivalence_of_rlp_monomorphisms hrlp)
  let : (simplicialResolutions C : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory (simplicialResolutionProperty C)
  let : (simplicialObjectCategory C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (SSet.mapHomotopyCategory q).IsEquivalence := hcat.isEquivalence_mapHomotopyCategory
  let iso : SSet.HomotopyCategory.mk vW ≅ SSet.HomotopyCategory.mk vV :=
    (SSet.mapHomotopyCategory q).preimageIso (eqToIso (congrArg SSet.HomotopyCategory.mk hqeq.symm))
  have hhom : AreHomotopic W V := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    exact Quotient.sound ⟨(SSet.mapHomotopyCategory (simplicialResolutions C).ι).mapIso iso⟩
  exact hWcech.of_areHomotopic hhom

/-- The restriction of `cechUnderlyingGroupoid C hLimits` to matching full subcategories `P` and `Q`. -/
@[expose] def cechUnderlyingGroupoidSubcomplex
    {C : SSet.{u}} [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (P : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory)
    (Q : ObjectProperty (simplicialObjectCategory C).HomotopyCategory)
    (hPQ : ∀ v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      P (SSet.HomotopyCategory.mk v) →
        Q (SSet.HomotopyCategory.mk ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v))) :
    (fullSubcategory ((ihom (Δ[1] : SSet.{u})).obj C) P : SSet.{u}) ⟶
      (fullSubcategory (simplicialObjectCategory C) Q : SSet.{u}) :=
  Subcomplex.lift ((fullSubcategory _ P).ι ≫ cechUnderlyingGroupoid C hLimits)
    (range_le_fullSubcategory_of_vertices Q _ fun v ↦
      hPQ v.val ((mem_fullSubcategory_obj_zero P v.val).1 v.property))

@[simp, reassoc]
theorem cechUnderlyingGroupoidSubcomplex_ι
    {C : SSet.{u}} [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (P : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory)
    (Q : ObjectProperty (simplicialObjectCategory C).HomotopyCategory)
    (hPQ : ∀ v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      P (SSet.HomotopyCategory.mk v) →
        Q (SSet.HomotopyCategory.mk ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v))) :
    cechUnderlyingGroupoidSubcomplex hLimits P Q hPQ ≫ (fullSubcategory _ Q).ι =
      (fullSubcategory _ P).ι ≫ cechUnderlyingGroupoid C hLimits :=
  Subcomplex.lift_ι _ _

private def nestedFullSubcategoryIso {X : SSet.{u}}
    (P1 P2 : ObjectProperty X.HomotopyCategory)
    (Q1 : ObjectProperty (fullSubcategory X P1 : SSet.{u}).HomotopyCategory)
    (Q2 : ObjectProperty (fullSubcategory X P2 : SSet.{u}).HomotopyCategory)
    (h12 : ∀ x : (fullSubcategory X P1 : SSet.{u}) _⦋0⦌,
      Q1 (SSet.HomotopyCategory.mk x) → P2 (SSet.HomotopyCategory.mk x.val))
    (h21 : ∀ x : (fullSubcategory X P2 : SSet.{u}) _⦋0⦌,
      Q2 (SSet.HomotopyCategory.mk x) → P1 (SSet.HomotopyCategory.mk x.val))
    (hQ12 : ∀ (x : (fullSubcategory X P1 : SSet.{u}) _⦋0⦌) (hx : Q1 (SSet.HomotopyCategory.mk x)),
      Q2 (SSet.HomotopyCategory.mk ⟨x.val, (mem_fullSubcategory_obj_zero P2 x.val).2 (h12 x hx)⟩))
    (hQ21 : ∀ (x : (fullSubcategory X P2 : SSet.{u}) _⦋0⦌) (hx : Q2 (SSet.HomotopyCategory.mk x)),
      Q1 (SSet.HomotopyCategory.mk ⟨x.val, (mem_fullSubcategory_obj_zero P1 x.val).2 (h21 x hx)⟩)) :
    (fullSubcategory (fullSubcategory X P1 : SSet.{u}) Q1 : SSet.{u}) ≅
      (fullSubcategory (fullSubcategory X P2 : SSet.{u}) Q2 : SSet.{u}) where
  hom :=
    Subcomplex.lift
      (Subcomplex.lift ((fullSubcategory _ Q1).ι ≫ (fullSubcategory X P1).ι)
        (range_le_fullSubcategory_of_vertices P2 _ fun x ↦
          h12 x.val ((mem_fullSubcategory_obj_zero Q1 x.val).1 x.property)))
      (range_le_fullSubcategory_of_vertices Q2 _ fun x ↦
        hQ12 x.val ((mem_fullSubcategory_obj_zero Q1 x.val).1 x.property))
  inv :=
    Subcomplex.lift
      (Subcomplex.lift ((fullSubcategory _ Q2).ι ≫ (fullSubcategory X P2).ι)
        (range_le_fullSubcategory_of_vertices P1 _ fun x ↦
          h21 x.val ((mem_fullSubcategory_obj_zero Q2 x.val).1 x.property)))
      (range_le_fullSubcategory_of_vertices Q1 _ fun x ↦
        hQ21 x.val ((mem_fullSubcategory_obj_zero Q2 x.val).1 x.property))
  hom_inv_id := (cancel_mono ((fullSubcategory _ Q1).ι ≫ (fullSubcategory X P1).ι)).1 (by
    rw [Category.assoc, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, Category.id_comp])
  inv_hom_id := (cancel_mono ((fullSubcategory _ Q2).ι ≫ (fullSubcategory X P2).ι)).1 (by
    rw [Category.assoc, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, Category.id_comp])

@[reassoc]
private theorem nestedFullSubcategoryIso_hom_ι {X : SSet.{u}}
    (P1 P2 : ObjectProperty X.HomotopyCategory)
    (Q1 : ObjectProperty (fullSubcategory X P1 : SSet.{u}).HomotopyCategory)
    (Q2 : ObjectProperty (fullSubcategory X P2 : SSet.{u}).HomotopyCategory)
    (h12 : ∀ x : (fullSubcategory X P1 : SSet.{u}) _⦋0⦌,
      Q1 (SSet.HomotopyCategory.mk x) → P2 (SSet.HomotopyCategory.mk x.val))
    (h21 : ∀ x : (fullSubcategory X P2 : SSet.{u}) _⦋0⦌,
      Q2 (SSet.HomotopyCategory.mk x) → P1 (SSet.HomotopyCategory.mk x.val))
    (hQ12 : ∀ (x : (fullSubcategory X P1 : SSet.{u}) _⦋0⦌) (hx : Q1 (SSet.HomotopyCategory.mk x)),
      Q2 (SSet.HomotopyCategory.mk ⟨x.val, (mem_fullSubcategory_obj_zero P2 x.val).2 (h12 x hx)⟩))
    (hQ21 : ∀ (x : (fullSubcategory X P2 : SSet.{u}) _⦋0⦌) (hx : Q2 (SSet.HomotopyCategory.mk x)),
      Q1 (SSet.HomotopyCategory.mk ⟨x.val, (mem_fullSubcategory_obj_zero P1 x.val).2 (h21 x hx)⟩)) :
    (nestedFullSubcategoryIso P1 P2 Q1 Q2 h12 h21 hQ12 hQ21).hom ≫
        (fullSubcategory _ Q2).ι ≫ (fullSubcategory X P2).ι =
      (fullSubcategory _ Q1).ι ≫ (fullSubcategory X P1).ι := by
  dsimp only [nestedFullSubcategoryIso]
  rw [Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

private theorem isCategoricalEquivalence_of_trivialFibration_span {A B M₁ M₂ : SSet.{u}}
    (f : A ⟶ B) (sec : A ⟶ M₁) (rLeft : M₁ ⟶ A) (mid : M₁ ≅ M₂) (rRight : M₂ ⟶ B)
    (hsec : sec ≫ rLeft = 𝟙 A) (hfac : f = sec ≫ mid.hom ≫ rRight)
    (hrLeft : trivialKanFibrations rLeft) (hrRight : trivialKanFibrations rRight) :
    SimplicialMap.IsCategoricalEquivalence f := by
  rw [hfac]
  have hcat_rLeft : SimplicialMap.IsCategoricalEquivalence rLeft :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences rLeft).2
      (categoricalEquivalence_of_rlp_monomorphisms (SSet.rlp_monomorphisms ▸ hrLeft))
  have hcat_sec : SimplicialMap.IsCategoricalEquivalence sec :=
    hcat_rLeft.of_postcomp (by rw [hsec]; exact .id _)
  have hcat_mid : SimplicialMap.IsCategoricalEquivalence mid.hom := .of_isIso mid.hom
  have hcat_rRight : SimplicialMap.IsCategoricalEquivalence rRight :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences rRight).2
      (categoricalEquivalence_of_rlp_monomorphisms (SSet.rlp_monomorphisms ▸ hrRight))
  exact hcat_sec.comp (hcat_mid.comp hcat_rRight)

private theorem isCechNerveOf_augmentationRestriction {C : SSet.{u}}
    {V : AugmentedSimplicialObjectIn C} (hVcech : IsCechNerve V) :
    IsCechNerveOf V (arrowVertexEdge ((cechAugmentationRestriction C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V))) := by
  refine ⟨hVcech, ?_⟩
  have h1 := functionSpaceVertexEquiv_pre augmentationEdgeMap V
  change (cechAugmentationRestriction C).app (op ⦋0⦌)
    (functionSpaceVertexEquiv _ C V) = _ at h1
  have hy := congrArg (SSet.yonedaEquiv ∘ (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm) h1
  dsimp only [Function.comp_apply] at hy
  rw [Equiv.symm_apply_apply, augmentationEdgeMap_comp, Equiv.apply_symm_apply] at hy
  exact hy.symm

private theorem simplicialObjectVertexEquiv_forgetMap {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) :
    simplicialObjectVertexEquiv C
      ((GroupoidResolution.forgetMap C).app (op ⦋0⦌)
        (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V)) = V.forget := by
  have h1 := functionSpaceVertexEquiv_pre simplicialObjectAugmentationInclusion.{u} V
  change (GroupoidResolution.forgetMap C).app (op ⦋0⦌)
    (functionSpaceVertexEquiv _ C V) = _ at h1
  rw [h1, ← AugmentedSimplicialObjectIn.forget_eq]
  exact simplicialObjectVertexEquiv_functionSpaceVertexEquiv V.forget

set_option backward.isDefEq.respectTransparency false in
private theorem isCategoricalEquivalence_of_subcomplex_span
    {X A B : SSet.{u}}
    {pA : X ⟶ A} {pB : X ⟶ B}
    (P1 P2 : ObjectProperty X.HomotopyCategory)
    (hpA : trivialKanFibrations ((fullSubcategory X P1).ι ≫ pA))
    (hpB : trivialKanFibrations ((fullSubcategory X P2).ι ≫ pB))
    (sec : A ⟶ (fullSubcategory X P1 : SSet.{u}))
    (hsec : sec ≫ (fullSubcategory X P1).ι ≫ pA = 𝟙 A)
    (PA : ObjectProperty A.HomotopyCategory)
    (PB : ObjectProperty B.HomotopyCategory)
    (f : (fullSubcategory A PA : SSet.{u}) ⟶ (fullSubcategory B PB : SSet.{u}))
    (hf : f ≫ (fullSubcategory B PB).ι =
      (fullSubcategory A PA).ι ≫ sec ≫ (fullSubcategory X P1).ι ≫ pB)
    (h12 : ∀ x : X _⦋0⦌, P1 (SSet.HomotopyCategory.mk x) →
      PA (SSet.HomotopyCategory.mk (pA.app (op ⦋0⦌) x)) → P2 (SSet.HomotopyCategory.mk x))
    (h21 : ∀ x : X _⦋0⦌, P2 (SSet.HomotopyCategory.mk x) →
      PB (SSet.HomotopyCategory.mk (pB.app (op ⦋0⦌) x)) → P1 (SSet.HomotopyCategory.mk x))
    (hMatch : ∀ x : X _⦋0⦌, P1 (SSet.HomotopyCategory.mk x) → P2 (SSet.HomotopyCategory.mk x) →
      (PA (SSet.HomotopyCategory.mk (pA.app (op ⦋0⦌) x)) ↔
        PB (SSet.HomotopyCategory.mk (pB.app (op ⦋0⦌) x)))) :
    SimplicialMap.IsCategoricalEquivalence f := by
  let Q1 : ObjectProperty (fullSubcategory X P1 : SSet.{u}).HomotopyCategory := fun x ↦
    PA (SSet.HomotopyCategory.mk
      (((fullSubcategory X P1).ι ≫ pA).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x)))
  let Q2 : ObjectProperty (fullSubcategory X P2 : SSet.{u}).HomotopyCategory := fun x ↦
    PB (SSet.HomotopyCategory.mk
      (((fullSubcategory X P2).ι ≫ pB).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x)))
  let rLeft := fullSubcategoryMap ((fullSubcategory X P1).ι ≫ pA) Q1 PA (fun _ h ↦ h)
  let rRight := fullSubcategoryMap ((fullSubcategory X P2).ι ≫ pB) Q2 PB (fun _ h ↦ h)
  have hrLeft : trivialKanFibrations rLeft :=
    trivialKanFibrations_fullSubcategory_of_iff hpA Q1 PA (fun _ ↦ Iff.rfl)
  have hrRight : trivialKanFibrations rRight :=
    trivialKanFibrations_fullSubcategory_of_iff hpB Q2 PB (fun _ ↦ Iff.rfl)
  let sec' := fullSubcategoryMap sec PA Q1 (fun v hv ↦ by
    change PA (SSet.HomotopyCategory.mk
      (((fullSubcategory X P1).ι ≫ pA).app (op ⦋0⦌) (sec.app (op ⦋0⦌) v)))
    have h1 : (((fullSubcategory X P1).ι ≫ pA).app (op ⦋0⦌) (sec.app (op ⦋0⦌) v)) = v :=
      ConcreteCategory.congr_hom (congr_app hsec (op ⦋0⦌)) v
    rwa [h1])
  have hsec_rLeft : sec' ≫ rLeft = 𝟙 (fullSubcategory A PA : SSet.{u}) := by
    apply (cancel_mono (fullSubcategory A PA).ι).1
    dsimp only [sec', rLeft]
    rw [Category.assoc, fullSubcategoryMap_ι, fullSubcategoryMap_ι_assoc,
      hsec, Category.comp_id, Category.id_comp]
  let mid := nestedFullSubcategoryIso P1 P2 Q1 Q2
    (fun x hx ↦ h12 x.val ((mem_fullSubcategory_obj_zero P1 x.val).1 x.property) hx)
    (fun x hx ↦ h21 x.val ((mem_fullSubcategory_obj_zero P2 x.val).1 x.property) hx)
    (fun x hx ↦ (hMatch x.val ((mem_fullSubcategory_obj_zero P1 x.val).1 x.property)
      (h12 x.val ((mem_fullSubcategory_obj_zero P1 x.val).1 x.property) hx)).1 hx)
    (fun x hx ↦ (hMatch x.val (h21 x.val ((mem_fullSubcategory_obj_zero P2 x.val).1 x.property) hx)
      ((mem_fullSubcategory_obj_zero P2 x.val).1 x.property)).2 hx)
  have hfac : f = sec' ≫ mid.hom ≫ rRight := by
    apply (cancel_mono (fullSubcategory B PB).ι).1
    dsimp only [sec', mid, rRight]
    rw [hf, Category.assoc, Category.assoc, fullSubcategoryMap_ι,
      nestedFullSubcategoryIso_hom_ι_assoc, fullSubcategoryMap_ι_assoc]
  exact isCategoricalEquivalence_of_trivialFibration_span f sec' rLeft mid rRight
    hsec_rLeft hfac hrLeft hrRight

/-- **Master equivalence for `cechUnderlyingGroupoid` on matching full subcategories.**
Given full subcategories `P ⊆ Fun(Δ¹, C)` (contained in effective epimorphisms) and
`Q ⊆ C^{Δᵒᵖ}` (contained in effective groupoids) that correspond on every effective Čech nerve
`V` (i.e. `IsCechNerve V ∧ IsSimplicialResolution V`), the restriction of
`cechUnderlyingGroupoid C hLimits` induces a categorical equivalence
`fullSubcategory (Fun(Δ¹, C)) P ⟶ fullSubcategory (C^{Δᵒᵖ}) Q`. -/
theorem isCategoricalEquivalence_cechUnderlyingGroupoid_subcomplex
    {C : SSet.{u}} [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (hReal : GroupoidResolution.HasSimplicialRealizations C)
    (P : ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj C).HomotopyCategory)
    (Q : ObjectProperty (simplicialObjectCategory C).HomotopyCategory)
    (hP_eff : ∀ v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      P (SSet.HomotopyCategory.mk v) → IsEffectiveEpimorphism (arrowVertexEdge v))
    (hQ_eff : ∀ u : (simplicialObjectCategory C) _⦋0⦌,
      Q (SSet.HomotopyCategory.mk u) → IsEffectiveGroupoid (simplicialObjectVertexEquiv C u))
    (hMatch : ∀ V : AugmentedSimplicialObjectIn C,
      IsCechNerve V → IsSimplicialResolution V →
        (P (SSet.HomotopyCategory.mk
            ((cechAugmentationRestriction C).app (op ⦋0⦌)
              (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V))) ↔
          Q (SSet.HomotopyCategory.mk
            ((GroupoidResolution.forgetMap C).app (op ⦋0⦌)
              (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V)))))
    (hPQ : ∀ v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      P (SSet.HomotopyCategory.mk v) →
        Q (SSet.HomotopyCategory.mk ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v))) :
    SimplicialMap.IsCategoricalEquivalence
      (cechUnderlyingGroupoidSubcomplex hLimits P Q hPQ) := by
  refine isCategoricalEquivalence_of_subcomplex_span
    (cechNerveProperty C) (simplicialResolutionProperty C)
    (trivialKanFibrations_cechNervesRestriction hLimits)
    (trivialKanFibrations_simplicialResolutionsForget hReal)
    (cechNerveSection C hLimits)
    (cechNerveSection_comp_restriction C hLimits)
    P Q (cechUnderlyingGroupoidSubcomplex hLimits P Q hPQ)
    (by
      rw [cechUnderlyingGroupoidSubcomplex_ι, cechUnderlyingGroupoid, cechNerveFunctor,
        Category.assoc]
      rfl)
    (fun x hx1 hxP ↦ ?_) (fun x hx2 hxQ ↦ ?_) (fun x hx1 hx2 ↦ ?_)
  · let V : AugmentedSimplicialObjectIn C :=
      (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm x
    have hVx : functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V = x :=
      Equiv.apply_symm_apply _ _
    have hVcech : IsCechNerve V := hx1
    have hVof : IsCechNerveOf V (arrowVertexEdge ((cechAugmentationRestriction C).app (op ⦋0⦌) x)) :=
      hVx ▸ isCechNerveOf_augmentationRestriction hVcech
    exact (hP_eff _ hxP).isSimplicialResolution hVof
  · let V : AugmentedSimplicialObjectIn C :=
      (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm x
    have hVx : functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V = x :=
      Equiv.apply_symm_apply _ _
    have hVres : IsSimplicialResolution V := hx2
    have hU : simplicialObjectVertexEquiv C ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) x) =
        V.forget := hVx ▸ simplicialObjectVertexEquiv_forgetMap V
    have hEff : IsEffectiveGroupoid V.forget := hU ▸ hQ_eff _ hxQ
    exact (isEffectiveGroupoid_forget_iff_isCechNerve hReal hVres).1 hEff
  · let V : AugmentedSimplicialObjectIn C :=
      (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm x
    have hVx : functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C V = x :=
      Equiv.apply_symm_apply _ _
    simpa only [hVx] using hMatch V hx1 hx2

/-- The restriction of `cechUnderlyingGroupoid` to effective epimorphisms induces a categorical
equivalence from `effectiveEpimorphisms C` to `effectiveGroupoids C`. -/
theorem isCategoricalEquivalence_cechUnderlyingGroupoid_effectiveEpimorphisms
    (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (hReal : GroupoidResolution.HasSimplicialRealizations C) :
    SimplicialMap.IsCategoricalEquivalence
      (cechUnderlyingGroupoidSubcomplex hLimits
        (effectiveEpimorphismProperty C) (effectiveGroupoidProperty C) (fun v hv ↦ by
          let V : AugmentedSimplicialObjectIn C :=
            (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
              ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v)
          have hV := isCechNerveOf_cechNerveFunctor C hLimits v
          have hres := hv.isSimplicialResolution hV
          change IsEffectiveGroupoid (simplicialObjectVertexEquiv C
            ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v))
          rw [cechUnderlyingGroupoid_vertex_eq]
          exact ⟨V, ⟨rfl, hres⟩, hV.1⟩)) :=
  isCategoricalEquivalence_cechUnderlyingGroupoid_subcomplex hLimits hReal
    (effectiveEpimorphismProperty C) (effectiveGroupoidProperty C)
    (fun _ h ↦ h) (fun _ h ↦ h)
    (fun V hVcech hVres ↦ by
      have h1 : IsCechNerveOf V (arrowVertexEdge ((cechAugmentationRestriction C).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ C V))) := by
        refine ⟨hVcech, ?_⟩
        have hpre := functionSpaceVertexEquiv_pre augmentationEdgeMap V
        change (cechAugmentationRestriction C).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ C V) = _ at hpre
        have hy := congrArg (SSet.yonedaEquiv ∘ (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm) hpre
        dsimp only [Function.comp_apply] at hy
        rw [Equiv.symm_apply_apply, augmentationEdgeMap_comp, Equiv.apply_symm_apply] at hy
        exact hy.symm
      have h2 : simplicialObjectVertexEquiv C
          ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)) =
          V.forget := by
        have hpre := functionSpaceVertexEquiv_pre simplicialObjectAugmentationInclusion.{u} V
        change (GroupoidResolution.forgetMap C).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ C V) = _ at hpre
        rw [hpre, ← AugmentedSimplicialObjectIn.forget_eq]
        exact simplicialObjectVertexEquiv_functionSpaceVertexEquiv V.forget
      have hobj_eq (X : SSet.{u}) (x : X _⦋0⦌) :
          SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk x) = x := rfl
      change IsEffectiveEpimorphism (arrowVertexEdge
        (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk _))) ↔
        IsEffectiveGroupoid (simplicialObjectVertexEquiv C
          (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk _)))
      rw [hobj_eq, hobj_eq, h1.isEffectiveEpimorphism_iff, h2]
      exact ⟨fun _ ↦ ⟨V, ⟨rfl, hVres⟩, hVcech⟩, fun _ ↦ hVres⟩) _

/-- **HTT Corollary 6.2.3.5 (equivalence between effective epimorphisms and groupoid objects).**
When every groupoid object in `C` is effective, `cechUnderlyingGroupoid` restricts to a
categorical equivalence from `effectiveEpimorphisms C` to `groupoidObjects C`. -/
theorem isCategoricalEquivalence_cechUnderlyingGroupoid_groupoidObjects
    (C : SSet.{u}) [C.Quasicategory]
    (hLimits : GroupoidResolution.HasZeroTruncationLimits C)
    (hReal : GroupoidResolution.HasSimplicialRealizations C)
    (hEffective : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U) :
    SimplicialMap.IsCategoricalEquivalence
      (cechUnderlyingGroupoidSubcomplex hLimits
        (effectiveEpimorphismProperty C) (groupoidObjectProperty C) (fun v _ ↦ by
          let V : AugmentedSimplicialObjectIn C :=
            (functionSpaceVertexEquiv augmentedSimplicialObjectIndex.{u} C).symm
              ((cechNerveFunctor C hLimits).app (op ⦋0⦌) v)
          have hV := isCechNerveOf_cechNerveFunctor C hLimits v
          change IsGroupoidObject (simplicialObjectVertexEquiv C
            ((cechUnderlyingGroupoid C hLimits).app (op ⦋0⦌) v))
          rw [cechUnderlyingGroupoid_vertex_eq]
          exact ((isCechNerve_iff V).1 hV.1).1)) :=
  isCategoricalEquivalence_cechUnderlyingGroupoid_subcomplex hLimits hReal
    (effectiveEpimorphismProperty C) (groupoidObjectProperty C)
    (fun _ h ↦ h) (fun _ h ↦ hEffective _ h)
    (fun V hVcech hVres ↦ by
      have h1 : IsCechNerveOf V (arrowVertexEdge ((cechAugmentationRestriction C).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ C V))) := by
        refine ⟨hVcech, ?_⟩
        have hpre := functionSpaceVertexEquiv_pre augmentationEdgeMap V
        change (cechAugmentationRestriction C).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ C V) = _ at hpre
        have hy := congrArg (SSet.yonedaEquiv ∘ (functionSpaceVertexEquiv (Δ[1] : SSet.{u}) C).symm) hpre
        dsimp only [Function.comp_apply] at hy
        rw [Equiv.symm_apply_apply, augmentationEdgeMap_comp, Equiv.apply_symm_apply] at hy
        exact hy.symm
      have h2 : simplicialObjectVertexEquiv C
          ((GroupoidResolution.forgetMap C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C V)) =
          V.forget := by
        have hpre := functionSpaceVertexEquiv_pre simplicialObjectAugmentationInclusion.{u} V
        change (GroupoidResolution.forgetMap C).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ C V) = _ at hpre
        rw [hpre, ← AugmentedSimplicialObjectIn.forget_eq]
        exact simplicialObjectVertexEquiv_functionSpaceVertexEquiv V.forget
      have hobj_eq (X : SSet.{u}) (x : X _⦋0⦌) :
          SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk x) = x := rfl
      change IsEffectiveEpimorphism (arrowVertexEdge
        (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk _))) ↔
        IsGroupoidObject (simplicialObjectVertexEquiv C
          (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk _)))
      rw [hobj_eq, hobj_eq, h1.isEffectiveEpimorphism_iff, h2]
      exact ⟨fun _ ↦ ((isCechNerve_iff V).1 hVcech).1, fun _ ↦ hVres⟩) _

end

end HigherToposTheory
