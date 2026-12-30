/-
The shifted horn lifting argument in fibration_pointOvercategoryRelativeProjection
is adapted from LeanFormalizations/Quasicategories/RightMappingSpaceFibrations.lean
at add9228c0df77a23adcc9653d123929c556bdde1.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter5.CompactGeneratorSlices
import all HigherToposTheory.Chapter5.CompactGeneratorSlices
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter1.HomotopyPullback
import HigherToposTheory.Chapter1.CofibrantPushoutWeakEquivalence
import HigherToposTheory.Chapter1.GeometricKanComparison
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.RightAnodyneJoins
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
import LeanFormalizations.Quasicategories.SuffixPointJoinHornPushout
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits

/-!
# Cofinality of compact-generator presentations

The comma over a generator arrow consists of its factorizations through the
original cone. The relative point overcategory of the corepresenting left
fibration gives a Kan fibration on these factorizations.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet HomotopicalAlgebra
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u v shape

namespace HigherToposTheory.FunctorAccessibility

noncomputable section

open LeanFormalizations.Quasicategories
  (suffixPointJoinHornToHorn suffixPointJoinBaseToHorn suffixPointJoinHorn_isPushout
    suffixPointJoinHornToHorn_ι suffixPointJoinBaseToHorn_ι suffixPointJoinStdIso_base
    leftHornInclusions leftFibrations)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative slice of a left fibration at a specified point is a Kan
fibration over the corresponding pullback of the base slice. -/
theorem fibration_pointOvercategoryRelativeProjection {E B : SSet.{u}}
    (p : E ⟶ B) (hp : leftFibrations p) (a : (Δ[0] : SSet.{u}) ⟶ E) :
    Fibration (simplicialOvercategoryRelativeProjection a p) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro _ _ j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {f g} sq ↦ ?_⟩
  let H := (Λ[n + 1, i] : SSet.{u})
  let D := (Δ[n + 1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let ι : H ⟶ D := (horn (n + 1) i).ι
  let J := simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P)
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} (n + 1) 0
  let s := suffixPointJoinHornToHorn.{u} i
  let t := suffixPointJoinBaseToHorn.{u} i
  let k := (horn (n + 2) i.castSucc).ι
  let po := suffixPointJoinHorn_isPushout.{u} i
  let fJ := simplicialOvercategoryHomEquiv a H f
  let gJ := simplicialOvercategoryHomEquiv (a ≫ p) D (g ≫ pullback.snd _ _)
  let b := g ≫ pullback.fst p (simplicialOvercategoryProjection (a ≫ p))
  have h₀ : f ≫ simplicialOvercategoryProjection a = ι ≫ b := by
    have h := congrArg (· ≫ pullback.fst p (simplicialOvercategoryProjection (a ≫ p))) sq.w
    simpa only [Category.assoc, simplicialOvercategoryRelativeProjection_fst] using h
  have agree : simplicialJoinInl H P ≫ fJ.val = ι ≫ b :=
    (simplicialOvercategoryProjection_homEquiv a f).symm.trans h₀
  let m := po.desc fJ.val b agree
  have hs : s ≫ k = J ≫ e.hom := suffixPointJoinHornToHorn_ι i
  have ht : t ≫ k = simplicialJoinInl D P ≫ e.hom :=
    (suffixPointJoinBaseToHorn_ι i).trans (suffixPointJoinStdIso_base (n + 1)).symm
  have hmap : fJ.val ≫ p = J ≫ gJ.val := by
    have he : f ≫ simplicialOvercategoryPostcomp a p = ι ≫ g ≫ pullback.snd _ _ := by
      have h := congrArg (· ≫ pullback.snd p (simplicialOvercategoryProjection (a ≫ p))) sq.w
      simpa only [Category.assoc, simplicialOvercategoryRelativeProjection_snd] using h
    have h := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (a ≫ p) H z).val) he
    rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality] at h
    exact h
  let rel : CommSq m k p (e.inv ≫ gJ.val) := ⟨by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, hmap, ← Category.assoc, hs, Category.assoc,
        Iso.hom_inv_id_assoc]
    · rw [← Category.assoc, po.inr_desc, ← Category.assoc, ht, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, ← simplicialOvercategoryProjection_homEquiv]
      change (g ≫ pullback.fst _ _) ≫ p = (g ≫ pullback.snd _ _) ≫ _
      simp only [Category.assoc, pullback.condition]⟩
  obtain ⟨lift⟩ := ((hp k (leftHornInclusions.intro i.castSucc i.castSucc_lt_last)).sq_hasLift rel).exists_lift
  let l := e.hom ≫ lift.l
  have hBase : simplicialJoinInl D P ≫ l = b := by
    rw [← Category.assoc, ← ht, Category.assoc, lift.fac_left]
    exact po.inr_desc _ _ _
  have hJoin : J ≫ l = fJ.val := by
    rw [← Category.assoc, ← hs, Category.assoc, lift.fac_left]
    exact po.inl_desc _ _ _
  have hTarget : simplicialJoinInr D P ≫ l = a := by
    have h := simplicialJoinInr_naturality ι (𝟙 P)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, hJoin]
    exact fJ.property
  have hDown : l ≫ p = gJ.val := by simp only [l, Category.assoc, lift.fac_right, Iso.hom_inv_id_assoc]
  let z := (simplicialOvercategoryHomEquiv a D).symm ⟨l, hTarget⟩
  have hz : (simplicialOvercategoryHomEquiv a D z).val = l := by
    rw [Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨z, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv a H).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hz]
    exact hJoin
  · apply pullback.hom_ext
    · rw [Category.assoc, simplicialOvercategoryRelativeProjection_fst,
        simplicialOvercategoryProjection_homEquiv, hz]
      exact hBase
    · rw [Category.assoc, simplicialOvercategoryRelativeProjection_snd]
      apply (simplicialOvercategoryHomEquiv (a ≫ p) D).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, hz]
      exact hDown

attribute [local instance] simplicialGeometricModelCategory

/-- Base change along a Kan fibration preserves geometric weak equivalences
on the original maps. The limit-preserving Ex∞ reduces this to the
pullback of fibrant objects. -/
theorem geometric_of_isPullback_of_fibration {W X Y Z : SSet.{u}}
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {p : Y ⟶ Z}
    (sq : IsPullback a b f p) [Fibration p] (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences b := by
  let F := LeanFormalizations.Quasicategories.exInfinity.{u}
  have h (A : SSet.{u}) : IsFibrant (F.obj A) := by
    let : (F.obj A).KanComplex := LeanFormalizations.Quasicategories.kanComplex_exInfinity A
    infer_instance
  let : IsFibrant (F.obj X) := h X
  let : IsFibrant (F.obj Z) := h Z
  let : Fibration (F.map p) := LeanFormalizations.Quasicategories.fibration_exInfinity_map p
  let : WeakEquivalence (F.map f) := (weakEquivalence_iff _).2
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_exInfinity_map_iff f).2
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hf)))
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  apply (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_exInfinity_map_iff b).1
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  change (weakEquivalences SSet.{u}) (F.map b)
  apply (weakEquivalence_iff _).1
  let : Cofibration (F.map p).op := (cofibration_op_iff _).2 inferInstance
  let : WeakEquivalence (F.map f).op := (weakEquivalences_op_iff _).2 inferInstance
  let : IsCofibrant (op (F.obj X)) := (isCofibrant_op_iff_isFibrant _).2 inferInstance
  let : IsCofibrant (op (F.obj Z)) := (isCofibrant_op_iff_isFibrant _).2 inferInstance
  exact (weakEquivalences_op_iff _).1 (weakEquivalence_of_isPushout_of_cofibrant (sq.map F).op)

section StageFactors

variable {J E : SSet.{u}} (p : E ⟶ simplicialRightCone J)
    (a : (Δ[0] : SSet.{u}) ⟶ E) (ha : a ≫ p = simplicialRightConePoint.app J)

/-- The original stages as arrows to the apex of their right cone. -/
def stageArrows : J ⟶ simplicialOvercategory (a ≫ p) :=
  (simplicialOvercategoryHomEquiv (a ≫ p) J).symm ⟨𝟙 _, (Category.comp_id _).trans ha.symm⟩

@[reassoc (attr := simp)]
theorem stageArrows_projection :
    stageArrows p a ha ≫ simplicialOvercategoryProjection (a ≫ p) =
      simplicialRightConeDiagram.app J := by
  rw [simplicialOvercategoryProjection_homEquiv, stageArrows, Equiv.apply_symm_apply]
  exact Category.comp_id _

/-- Lifts of the fixed stage arrows to arrows ending at the particular point
of the total space. -/
abbrev stageFactors :=
  pullback (simplicialOvercategoryPostcomp a p) (stageArrows p a ha)

include ha in
set_option backward.isDefEq.respectTransparency false in
private theorem trivialKanFibrations_stageApex :
    trivialKanFibrations (simplicialOvercategoryProjection (a ≫ p)) := by
  have hp : (SSet.const (LeanFormalizations.Quasicategories.rightConeApex J) :
      Δ[0] ⟶ simplicialRightCone J) = simplicialRightConePoint.app J := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    change _ = SSet.yonedaEquiv (simplicialJoinInr J Δ[0])
    rw [← Category.id_comp (simplicialJoinInr J Δ[0]), SSet.yonedaEquiv_comp]
    change (simplicialJoinInr J (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    exact congrArg ((simplicialJoinInr J (Δ[0] : SSet.{u})).app (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [ha, ← hp]
  exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1
    (LeanFormalizations.Quasicategories.isFinal_rightConeApex J)

/-- The actual stage factorization category is weakly contractible when
the corepresenting total space over the stages has the homotopy type of
the total space over the cone. -/
theorem isWeaklyContractible_stageFactors [E.Quasicategory] (hp : leftFibrations p)
    (hbase : simplicialGeometricWeakEquivalences
      (pullback.fst p (simplicialRightConeDiagram.app J))) :
    IsWeaklyContractible (stageFactors p a ha) := by
  let u := stageArrows p a ha
  let π := simplicialOvercategoryProjection (a ≫ p)
  let k := simplicialRightConeDiagram.app J
  let t := simplicialOvercategoryPostcomp a p
  let r := simplicialOvercategoryRelativeProjection a p
  let s : pullback p k ⟶ pullback p π :=
    pullback.lift (pullback.fst p k) (pullback.snd p k ≫ u) (by
      simp only [Category.assoc, u, π, k, stageArrows_projection, pullback.condition]
      rfl)
  have hs₁ : s ≫ pullback.fst p π = pullback.fst p k := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd p π = pullback.snd p k ≫ u := pullback.lift_snd _ _ _
  have hs : simplicialGeometricWeakEquivalences s := by
    have ht := simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations.pullback_fst p π (trivialKanFibrations_stageApex p a ha))
    let : WeakEquivalence (pullback.fst p π) := (weakEquivalence_iff _).2 ht
    let : WeakEquivalence (s ≫ pullback.fst p π) := (weakEquivalence_iff _).2 (hs₁.symm ▸ hbase)
    exact (weakEquivalence_iff s).1 (weakEquivalence_of_postcomp s (pullback.fst p π))
  have hbot : IsPullback s (pullback.snd p k) (pullback.snd p π) u := by
    apply IsPullback.of_right (h₁₂ := pullback.fst p π) (h₂₂ := π) (v₁₃ := p) _ hs₂
      (IsPullback.of_hasPullback p π)
    rw [hs₁, stageArrows_projection]
    exact IsPullback.of_hasPullback p k
  let m : stageFactors p a ha ⟶ pullback p k :=
    hbot.lift (pullback.fst t u ≫ r) (pullback.snd t u) (by
      rw [Category.assoc, simplicialOvercategoryRelativeProjection_snd, pullback.condition])
  have hm₁ : m ≫ s = pullback.fst t u ≫ r := hbot.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd p k = pullback.snd t u := hbot.lift_snd _ _ _
  have htop : IsPullback m (pullback.fst t u) s r := by
    apply IsPullback.of_right _ hm₁ hbot.flip
    rw [hm₂, simplicialOvercategoryRelativeProjection_snd]
    exact (IsPullback.of_hasPullback t u).flip
  let : Fibration r := fibration_pointOvercategoryRelativeProjection p hp a
  have hw := geometric_of_isPullback_of_fibration htop hs
  apply (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hw).2
  let y := SSet.yonedaEquiv a
  have hy : (SSet.const y : Δ[0] ⟶ E) = a := by
    apply SSet.yonedaEquiv.injective
    exact SSet.yonedaEquiv_const y
  rw [← hy]
  let e := simplicialOvercategoryIsoShared (SSet.const y : Δ[0] ⟶ E)
  apply (isWeaklyContractible_iff_of_iso e).2
  exact isWeaklyContractible_of_anodyne_vertex _
    (LeanFormalizations.Quasicategories.rightAnodyneExtensions_le_anodyneExtensions _
      (LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity y).rightAnodyneExtensions_point)

end StageFactors

section OvercategoryPullback

variable {W X Y Z T : SSet.{u}}

private abbrev overMap (a : T ⟶ W) (f : W ⟶ X) {b : T ⟶ X} (h : a ≫ f = b) :=
  simplicialOvercategoryChange a (𝟙 T) f ((Category.id_comp _).trans h)

private theorem overMap_homEquiv (a : T ⟶ W) (f : W ⟶ X) {b : T ⟶ X} (h : a ≫ f = b)
    {A : SSet.{u}} (s : A ⟶ simplicialOvercategory a) :
    (simplicialOvercategoryHomEquiv b A (s ≫ overMap a f h)).val =
      (simplicialOvercategoryHomEquiv a A s).val ≫ f := by
  rw [overMap, simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem overMap_self (a : T ⟶ W) (f : W ⟶ X) :
    overMap a f rfl = simplicialOvercategoryPostcomp a f := rfl

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_overMap {f : W ⟶ X} {g : W ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}
    (pb : IsPullback f g p q) (a : T ⟶ W) {b : T ⟶ X} {c : T ⟶ Y} {d : T ⟶ Z}
    (hb : a ≫ f = b) (hc : a ≫ g = c) (hd : b ≫ p = d) (hd' : c ≫ q = d) :
    IsPullback (overMap a f hb) (overMap a g hc) (overMap b p hd) (overMap c q hd') := by
  let F := overMap a f hb
  let G := overMap a g hc
  let P := overMap b p hd
  let Q := overMap c q hd'
  have w : F ≫ P = G ≫ Q := by
    apply (simplicialOvercategoryHomEquiv d _).injective
    apply Subtype.ext
    rw [overMap_homEquiv, overMap_homEquiv, ← Category.id_comp F, ← Category.id_comp G,
      overMap_homEquiv, overMap_homEquiv, Category.assoc, Category.assoc, pb.w]
  let ex₁ (s : PullbackCone P Q) := simplicialOvercategoryHomEquiv b s.pt s.fst
  let ex₂ (s : PullbackCone P Q) := simplicialOvercategoryHomEquiv c s.pt s.snd
  have hs (s : PullbackCone P Q) : (ex₁ s).val ≫ p = (ex₂ s).val ≫ q := by
    dsimp only [ex₁, ex₂]
    rw [← overMap_homEquiv b p hd, ← overMap_homEquiv c q hd']
    exact congrArg (fun k ↦ (simplicialOvercategoryHomEquiv d s.pt k).val) s.condition
  let z (s : PullbackCone P Q) := pb.lift (ex₁ s).val (ex₂ s).val (hs s)
  have hz (s : PullbackCone P Q) : simplicialJoinInr s.pt T ≫ z s = a := by
    apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst, hb]
      exact (ex₁ s).property
    · rw [Category.assoc, pb.lift_snd, hc]
      exact (ex₂ s).property
  let l (s : PullbackCone P Q) := (simplicialOvercategoryHomEquiv a s.pt).symm ⟨z s, hz s⟩
  have hl (s : PullbackCone P Q) : (simplicialOvercategoryHomEquiv a s.pt (l s)).val = z s :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w l ?_ ?_ ?_)
  · intro s
    apply (simplicialOvercategoryHomEquiv b s.pt).injective
    apply Subtype.ext
    rw [overMap_homEquiv, hl, pb.lift_fst]
  · intro s
    apply (simplicialOvercategoryHomEquiv c s.pt).injective
    apply Subtype.ext
    rw [overMap_homEquiv, hl, pb.lift_snd]
  · intro s m hm₁ hm₂
    apply (simplicialOvercategoryHomEquiv a s.pt).injective
    apply Subtype.ext
    apply pb.hom_ext
    · rw [hl, pb.lift_fst, ← overMap_homEquiv a f hb]
      exact congrArg (fun k ↦ (simplicialOvercategoryHomEquiv b s.pt k).val) hm₁
    · rw [hl, pb.lift_snd, ← overMap_homEquiv a g hc]
      exact congrArg (fun k ↦ (simplicialOvercategoryHomEquiv c s.pt k).val) hm₂

end OvercategoryPullback

section RestrictedSlice

variable {C J T : SSet.{u}} (P : ObjectProperty C.HomotopyCategory)
  (x : (Δ[0] : SSet.{u}) ⟶ C)

set_option quotPrecheck false in
local notation "ι₀" => (fullSubcategory C P).ι
local notation "S" => joinComma ι₀ x
local notation "π" => pullback.fst (simplicialOvercategoryProjection x) ι₀

private theorem underPostcomp_projection {A X Y : SSet.{u}} (a : A ⟶ X) (f : X ⟶ Y) :
    simplicialUndercategoryPostcomp a f ≫ simplicialUndercategoryProjection (a ≫ f) =
      simplicialUndercategoryProjection a ≫ f :=
  simplicialUndercategoryChange_projection a (𝟙 A) f (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_underPostcomp {A X Y : SSet.{u}} (a : A ⟶ X) (f : X ⟶ Y) [IsIso f] :
    IsIso (simplicialUndercategoryPostcomp a f) := by
  let Q := simplicialUndercategory (a ≫ f)
  let ext := simplicialUndercategoryHomEquiv (a ≫ f) Q (𝟙 Q)
  let b := (simplicialUndercategoryHomEquiv a Q).symm
    ⟨ext.val ≫ inv f, by rw [← Category.assoc, ext.property, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
  have hb : b ≫ simplicialUndercategoryPostcomp a f = 𝟙 Q := by
    apply (simplicialUndercategoryHomEquiv (a ≫ f) Q).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, Equiv.apply_symm_apply, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have : Mono (simplicialUndercategoryPostcomp a f) := ⟨fun g h eq ↦ by
    apply (simplicialUndercategoryHomEquiv a _).injective
    apply Subtype.ext
    apply (cancel_mono f).1
    rw [← simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryHomEquiv_postcomp, eq]⟩
  refine ⟨⟨b, (cancel_mono (simplicialUndercategoryPostcomp a f)).1 ?_, hb⟩⟩
  rw [Category.assoc, hb, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_underRestrictedSlice (y : T ⟶ S) :
    IsPullback (simplicialUndercategoryPostcomp y π) (simplicialUndercategoryProjection y)
      (simplicialUndercategoryProjection (y ≫ π)) π := by
  let e := joinCommaIsoFullSlice P x
  let i := (fullSubcategory (simplicialOvercategory x) (sliceSourceProperty P x)).ι
  let f := simplicialUndercategoryPostcomp y e.hom
  let g := simplicialUndercategoryPostcomp (y ≫ e.hom) i
  let h := joinCommaIsoFullSlice_projection P x
  let Q := simplicialUndercategory y
  let R := simplicialUndercategory (y ≫ π)
  have harg : (y ≫ e.hom) ≫ i = y ≫ π := by rw [Category.assoc, h]
  let j : simplicialUndercategory ((y ≫ e.hom) ≫ i) ⟶ R :=
    eqToHom (congrArg simplicialUndercategory harg)
  have transport {A W : SSet.{u}} {a b : A ⟶ W} (he : a = b)
      (l : Q ⟶ simplicialUndercategory a) :
      (simplicialUndercategoryHomEquiv b Q (l ≫ eqToHom (congrArg simplicialUndercategory he))).val =
        (simplicialUndercategoryHomEquiv a Q l).val := by
    subst b
    rw [eqToHom_refl, Category.comp_id]
  let : IsIso j := inferInstanceAs (IsIso (eqToHom _))
  have : IsIso f := isIso_underPostcomp y e.hom
  have pb := (IsPullback.of_horiz_isIso
    (CommSq.mk (underPostcomp_projection y e.hom))).paste_horiz
      (isPullback_simplicialUndercategory_fullSubcategory (sliceSourceProperty P x) (y ≫ e.hom))
  have hproj : j ≫ simplicialUndercategoryProjection (y ≫ π) =
      simplicialUndercategoryProjection ((y ≫ e.hom) ≫ i) := by
    have proj {A W : SSet.{u}} {a b : A ⟶ W} (he : a = b) :
        eqToHom (congrArg simplicialUndercategory he) ≫ simplicialUndercategoryProjection b =
          simplicialUndercategoryProjection a := by subst b; simp
    exact proj harg
  have hcomp : (f ≫ g) ≫ j = simplicialUndercategoryPostcomp y π := by
    apply (simplicialUndercategoryHomEquiv (y ≫ π) Q).injective
    apply Subtype.ext
    rw [transport harg, simplicialUndercategoryHomEquiv_postcomp]
    have hf := simplicialUndercategoryHomEquiv_postcomp y e.hom (𝟙 Q)
    have hg := simplicialUndercategoryHomEquiv_postcomp y π (𝟙 Q)
    rw [Category.id_comp] at hf hg
    rw [hf, hg, Category.assoc, h]
  have sq : IsPullback j (simplicialUndercategoryProjection ((y ≫ e.hom) ≫ i))
      (simplicialUndercategoryProjection (y ≫ π)) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨hproj.trans (Category.comp_id _).symm⟩
  have res := pb.paste_horiz sq
  rwa [hcomp, Category.comp_id, h] at res

variable (d : J ⟶ (fullSubcategory C P : SSet.{u})) (c : simplicialRightCone J ⟶ C)
  (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ (fullSubcategory C P).ι)
  (htip : simplicialRightConePoint.app J ≫ c = x)
  (y : T ⟶ joinComma (fullSubcategory C P).ι x)

/-- The ambient source diagram of the given diagram in the generator slice. -/
abbrev generatorArrowSource (P : ObjectProperty C.HomotopyCategory)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (y : T ⟶ joinComma (fullSubcategory C P).ι x) :
    T ⟶ C :=
  (y ≫ pullback.fst (simplicialOvercategoryProjection x) (fullSubcategory C P).ι) ≫
    simplicialOvercategoryProjection x

/-- The original join extension transposed into the undercategory of its source. -/
abbrev generatorArrow (P : ObjectProperty C.HomotopyCategory)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (y : T ⟶ joinComma (fullSubcategory C P).ι x) :=
  overcategoryDiagramTranspose x (y ≫ pullback.fst (simplicialOvercategoryProjection x) (fullSubcategory C P).ι)

/-- The undercategory of a source diagram pulled back over the original cone. -/
abbrev generatorDiagramLeftFibration {A : SSet.{u}} (p : A ⟶ C)
    (c : simplicialRightCone J ⟶ C) : Over (simplicialRightCone J) :=
  Over.mk (pullback.snd (simplicialUndercategoryProjection p) c)

/-- The point of the corepresenting left fibration given by the actual arrow
at the original apex. -/
def generatorArrowAtApex (P : ObjectProperty C.HomotopyCategory)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone J ⟶ C)
    (htip : simplicialRightConePoint.app J ≫ c = x)
    (y : T ⟶ joinComma (fullSubcategory C P).ι x) :
    (Δ[0] : SSet.{u}) ⟶ (generatorDiagramLeftFibration (generatorArrowSource P x y) c).left :=
  pullback.lift (generatorArrow P x y) (simplicialRightConePoint.app J)
    ((overcategoryDiagramTranspose_projection x
      (y ≫ pullback.fst (simplicialOvercategoryProjection x) (fullSubcategory C P).ι)).trans htip.symm)

theorem generatorArrowAtApex_over :
    generatorArrowAtApex P x c htip y ≫
      (generatorDiagramLeftFibration (generatorArrowSource P x y) c).hom =
        simplicialRightConePoint.app J :=
  pullback.lift_snd _ _ _

theorem generatorArrowAtApex_arrow :
    generatorArrowAtApex P x c htip y ≫
      pullback.fst (simplicialUndercategoryProjection (generatorArrowSource P x y)) c =
        generatorArrow P x y :=
  pullback.lift_fst _ _ _

/-- The category of factorizations of the original arrow through the given
stages, using lifts of the literal stage arrows. -/
abbrev generatorStageFactors :=
  stageFactors (generatorDiagramLeftFibration (generatorArrowSource P x y) c).hom
    (generatorArrowAtApex P x c htip y) (generatorArrowAtApex_over P x c htip y)

/-- The actual comma over the specified diagram, tested on the original stages. -/
abbrev presentationArrowComma :=
  pullback (joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip)
    (simplicialUndercategoryProjection y)

/-- Projection of a lifted triangle to the original point undercategory. -/
def triangleProjection :
    simplicialOvercategory (generatorArrowAtApex P x c htip y) ⟶ simplicialOvercategory (generatorArrow P x y) :=
  overMap (generatorArrowAtApex P x c htip y)
    (pullback.fst (simplicialUndercategoryProjection (generatorArrowSource P x y)) c)
    (generatorArrowAtApex_arrow P x c htip y)

private abbrev triangleToTargetSlice : simplicialOvercategory (generatorArrow P x y) ⟶ simplicialOvercategory x :=
  overMap (generatorArrow P x y) (simplicialUndercategoryProjection (generatorArrowSource P x y))
    (overcategoryDiagramTranspose_projection _ _)

private abbrev stageToTargetSlice :
    simplicialOvercategory (generatorArrowAtApex P x c htip y ≫
      (generatorDiagramLeftFibration (generatorArrowSource P x y) c).hom) ⟶
        simplicialOvercategory x :=
  overMap _ c (by rw [generatorArrowAtApex_over P x c htip y, htip])

set_option backward.isDefEq.respectTransparency false in
private theorem stageToTargetSlice_eq :
    stageArrows (generatorDiagramLeftFibration (generatorArrowSource P x y) c).hom
        (generatorArrowAtApex P x c htip y) (generatorArrowAtApex_over P x c htip y) ≫
      stageToTargetSlice P x c htip y =
        joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip ≫ pullback.fst _ _ := by
  apply (simplicialOvercategoryHomEquiv x J).injective
  apply Subtype.ext
  rw [overMap_homEquiv, stageArrows, Equiv.apply_symm_apply, Category.id_comp]
  unfold joinCommaOfCone
  rw [pullback.lift_fst, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_generatorStageFactors :
    IsPullback (pullback.fst _ _ ≫ triangleProjection P x c htip y :
        generatorStageFactors P x c htip y ⟶ simplicialOvercategory (generatorArrow P x y))
      (pullback.snd _ _) (triangleToTargetSlice P x y)
      (joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip ≫ pullback.fst _ _) := by
  have pb := isPullback_overMap
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection (generatorArrowSource P x y)) c)
    (generatorArrowAtApex P x c htip y)
    (generatorArrowAtApex_arrow P x c htip y) rfl
    (overcategoryDiagramTranspose_projection _ _)
    ((congrArg (· ≫ c) (generatorArrowAtApex_over P x c htip y)).trans htip)
  rw [overMap_self] at pb
  let stages := stageArrows (generatorDiagramLeftFibration (generatorArrowSource P x y) c).hom
    (generatorArrowAtApex P x c htip y) (generatorArrowAtApex_over P x c htip y)
  have h := (IsPullback.of_hasPullback _ stages).paste_horiz pb
  change IsPullback _ _ _
    (stageArrows (generatorDiagramLeftFibration (generatorArrowSource P x y) c).hom
      (generatorArrowAtApex P x c htip y) (generatorArrowAtApex_over P x c htip y) ≫
        stageToTargetSlice P x c htip y) at h
  rw [stageToTargetSlice_eq P x d c hbase htip y] at h
  exact h

/-- The actual triangle in the point undercategory determined by the comma. -/
abbrev commaTriangle :
    presentationArrowComma P x d c hbase htip y ⟶ simplicialOvercategory (generatorArrow P x y) :=
  pullback.snd _ _ ≫ simplicialUndercategoryPostcomp y (pullback.fst (simplicialOvercategoryProjection x) (fullSubcategory C P).ι) ≫
    (simplicialUndercategoryOvercategoryIso x (y ≫ (pullback.fst (simplicialOvercategoryProjection x) (fullSubcategory C P).ι))).hom

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_presentationArrowComma :
    IsPullback (commaTriangle P x d c hbase htip y) (pullback.fst _ _)
      (triangleToTargetSlice P x y)
      (joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip ≫ pullback.fst _ _) := by
  let diagram := y ≫ pullback.fst (simplicialOvercategoryProjection x) (fullSubcategory C P).ι
  let e := simplicialUndercategoryOvercategoryIso x diagram
  have h : e.hom ≫ triangleToTargetSlice P x y = simplicialUndercategoryProjection diagram :=
    simplicialUndercategoryOvercategoryIso_hom_change x diagram
  have sq : IsPullback e.hom (simplicialUndercategoryProjection diagram)
      (triangleToTargetSlice P x y) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨h.trans (Category.comp_id _).symm⟩
  let presentation := joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip
  have pb := ((IsPullback.of_hasPullback presentation (simplicialUndercategoryProjection y)).flip.paste_horiz
    (isPullback_underRestrictedSlice P x y)).paste_horiz sq
  simpa only [Category.comp_id, Category.assoc] using pb

/-- The actual comma under the generator arrow is isomorphic to the category
of its factorizations through the given stages. -/
def presentationArrowCommaIsoStageFactors :
    presentationArrowComma P x d c hbase htip y ≅ generatorStageFactors P x c htip y :=
  (isPullback_presentationArrowComma P x d c hbase htip y).isoPullback ≪≫
    (isPullback_generatorStageFactors P x d c hbase htip y).isoPullback.symm

@[reassoc (attr := simp)]
theorem presentationArrowCommaIsoStageFactors_stage :
    (presentationArrowCommaIsoStageFactors P x d c hbase htip y).hom ≫ pullback.snd _ _ =
      pullback.fst _ _ := by
  rw [presentationArrowCommaIsoStageFactors, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    IsPullback.isoPullback_inv_snd, IsPullback.isoPullback_hom_snd]

/-- The triangle leg after the comparison is the original mixed-slice
transpose of the comma's undercategory leg. -/
@[reassoc (attr := simp)]
theorem presentationArrowCommaIsoStageFactors_triangle :
    (presentationArrowCommaIsoStageFactors P x d c hbase htip y).hom ≫
        pullback.fst _ _ ≫ triangleProjection P x c htip y =
      commaTriangle P x d c hbase htip y := by
  let u := isPullback_presentationArrowComma P x d c hbase htip y
  let v := isPullback_generatorStageFactors P x d c hbase htip y
  change (u.isoPullback.hom ≫ v.isoPullback.inv) ≫ pullback.fst _ _ ≫
    triangleProjection P x c htip y = _
  calc
    _ = u.isoPullback.hom ≫ (v.isoPullback.inv ≫
        (pullback.fst _ _ ≫ triangleProjection P x c htip y)) := Category.assoc _ _ _
    _ = _ := by rw [v.isoPullback_inv_fst, u.isoPullback_hom_fst]

set_option backward.isDefEq.respectTransparency false in
/-- The geometric comparison for the actual undercategory of the source
diagram implies weak contractibility of the original comma over that diagram. -/
theorem isWeaklyContractible_presentationArrowComma_of_geometric [C.Quasicategory] [J.Quasicategory]
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (simplicialUndercategoryProjection (generatorArrowSource P x y)) c)
        (simplicialRightConeDiagram.app J))) :
    IsWeaklyContractible (presentationArrowComma P x d c hbase htip y) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
  let : (simplicialRightCone J).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin J (Δ[0] : SSet.{u})
  let p := pullback.snd (simplicialUndercategoryProjection (generatorArrowSource P x y)) c
  have hp : leftFibrations p := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
  let : InnerFibration p :=
    ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ hp⟩
  let : (generatorDiagramLeftFibration (generatorArrowSource P x y) c).left.Quasicategory :=
    quasicategory_of_innerFibration p
  exact (isWeaklyContractible_iff_of_iso
    (presentationArrowCommaIsoStageFactors P x d c hbase htip y)).2
      (isWeaklyContractible_stageFactors _ _ _ hp h)

variable (y₀ : (Δ[0] : SSet.{u}) ⟶ joinComma (fullSubcategory C P).ι x)

set_option backward.isDefEq.respectTransparency false in
/-- The original Quillen A comma is geometrically weakly contractible
when the source of its arrow satisfies the relative compactness test. -/
theorem isWeaklyContractible_presentationArrowComma [C.Quasicategory]
    [FunctorToTypes.Small.{shape} J] {τ : Cardinal.{v}}
    (hJ : IsKappaFiltered J τ) (hc : IsColimitDiagram c)
    (hcompact : IsKappaCompactObject.{u, v, shape} τ (SSet.yonedaEquiv (generatorArrowSource P x y₀))) :
    IsWeaklyContractible (presentationArrowComma P x d c hbase htip y₀) := by
  let : J.Quasicategory := hJ.1
  apply isWeaklyContractible_presentationArrowComma_of_geometric P x d c hbase htip y₀
  exact (isColimitDiagram_corepresentingSpaces_iff (generatorArrowSource P x y₀) c).1
    ((isKappaCompactObject_iff_corepresentingSpaces hcompact.1 _).1 hcompact hJ c hc)

omit y y₀ in
set_option backward.isDefEq.respectTransparency false in
/-- A chosen small filtered colimit of compact generators is cofinal in
the literal slice of those generators over its original apex. -/
theorem isCofinal_joinCommaOfCone_of_smallCompact [C.Quasicategory] [FunctorToTypes.Small.{shape} J]
    {τ : Cardinal.{v}} (hJ : IsKappaFiltered J τ) (hc : IsColimitDiagram c)
    (hcompact : ∀ z : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}),
      IsKappaCompactObject.{u, v, shape} τ (SSet.yonedaEquiv (z ≫ (fullSubcategory C P).ι))) :
    IsCofinal (joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip) := by
  let : (joinComma (fullSubcategory C P).ι x).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection x))).1
  apply (isCofinal_iff_isWeaklyContractible_pullback (joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip)).2
  intro s
  let a := (SSet.const s : Δ[0] ⟶ (joinComma (fullSubcategory C P).ι x))
  apply isWeaklyContractible_presentationArrowComma P x d c hbase htip a hJ hc
  change IsKappaCompactObject.{u, v, shape} τ (SSet.yonedaEquiv
    ((a ≫ (pullback.fst (simplicialOvercategoryProjection x) (fullSubcategory C P).ι)) ≫
      simplicialOvercategoryProjection x))
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact hcompact (a ≫ pullback.snd _ _)

omit y y₀ in
/-- Recognition of the canonical generator slice cone, with the same small
filtered stages and the exact original ambient cone. -/
theorem canonicalSlice_of_smallCompactPresentation [C.Quasicategory] [FunctorToTypes.Small.{shape} J]
    {τ : Cardinal.{v}} (hJ : IsKappaFiltered J τ) (hc : IsColimitDiagram c)
    (hcompact : ∀ z : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}),
      IsKappaCompactObject.{u, v, shape} τ (SSet.yonedaEquiv (z ≫ (fullSubcategory C P).ι))) :
    IsCofinal (joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip) ∧
      IsColimitDiagram (joinCommaCone (fullSubcategory C P).ι x) := by
  have h := isCofinal_joinCommaOfCone_of_smallCompact P x d c hbase htip hJ hc hcompact
  exact ⟨h, (isColimitDiagram_joinCommaCone_iff_of_cofinal_presentation
    (fullSubcategory C P).ι x d c hbase htip h).2 hc⟩

omit y y₀ in
include d hbase htip in
/-- The canonical slice is filtered if the original corepresenting comparisons
hold for sources of its small diagrams. A vertex of the actual comma supplies
the extension, with its cone point at a stage of the chosen presentation. -/
theorem isKappaFiltered_joinComma_of_diagramComparisons [C.Quasicategory] [J.Quasicategory]
    {τ : Cardinal.{v}} (hτ : τ.IsRegular)
    (htests : ∀ {L : SSet.{u}}, HasCardinalLT L.N τ →
      ∀ b : L ⟶ joinComma (fullSubcategory C P).ι x,
        simplicialGeometricWeakEquivalences
          (pullback.fst (pullback.snd (simplicialUndercategoryProjection (generatorArrowSource P x b)) c)
            (simplicialRightConeDiagram.app J))) :
    IsKappaFiltered (joinComma (fullSubcategory C P).ι x) τ := by
  let : (joinComma (fullSubcategory C P).ι x).Quasicategory :=
    (SSet.quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection x))).1
  apply (isKappaFiltered_iff_nonempty_simplicialUndercategory _ hτ).2
  intro L hL b
  obtain ⟨z⟩ := (isWeaklyContractible_presentationArrowComma_of_geometric
    P x d c hbase htip b (htests hL b)).nonempty
  exact ⟨(pullback.snd (joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip)
    (simplicialUndercategoryProjection b)).app _ z⟩

end RestrictedSlice

end

end HigherToposTheory.FunctorAccessibility
