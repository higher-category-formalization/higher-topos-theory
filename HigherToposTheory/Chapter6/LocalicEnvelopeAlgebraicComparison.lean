module

public import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms
public import HigherToposTheory.Chapter6.GerbeDeloopingBoundary
public import HigherToposTheory.Chapter6.LocalicAlgebraicComparison
public import HigherToposTheory.Chapter6.LocalicCorollaryContract
public import HigherToposTheory.Chapter6.LocalicEnvelopes
public import HigherToposTheory.Chapter6.LocalicPresheafCharacterization

import all HigherToposTheory.Chapter6.LocalicEnvelopes
import all HigherToposTheory.Chapter6.LocalicTopoi
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.ZeroTopoiGeometricMorphisms

/-! # Algebraicity of the 2-localic envelope

For HTT Remark 6.3.6.9 (p. 638), construct the morphism of Proposition 6.4.5.7
using Definition 6.4.5.8 and apply Corollary 6.3.6.7 for every finite n.
The final question about essential surjectivity on discrete objects is excluded.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalicAlgebraicComparison
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Localic envelopes and the wired Remark 6.3.6.9 bridge -/

/-- Monotonicity of `IsLocalic` in the localic degree: if `n ≤ m` and `X` is `n`-localic, then `X`
is `m`-localic (by HTT Proposition 6.4.5.7 / 6.4.5.9, `localicPresheafCharacterization`). -/
theorem IsLocalic.of_le {n m : ℕ} (hnm : n ≤ m) {X : SSet.{max (u + 1) v}}
    (hX : IsLocalic.{u, v} n X) : IsLocalic.{u, v} m X := by
  let : X.Quasicategory := hX.isInfinityTopos.quasicategory
  obtain ⟨C, hC, hCn, hCfin, L, hL⟩ := (localicPresheafCharacterization.{u, v} n X).1 hX
  exact (localicPresheafCharacterization.{u, v} m X).2
    ⟨C, hC, hCn.of_le (by exact_mod_cast hnm), hCfin, L, hL⟩

namespace LocalicEnvelopeAlgebraicComparison

section LocalicEnvelopesWiring

private theorem geometricPostcomp_vertex {A X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory]
    (e : X ⟶ Y) (he : categoricalEquivalences e) (g : A ⟶ X) (hg : IsGeometricPushforward g) :
    (geometricPostcomp (A := A) e he).app (op ⦋0⦌) (geometricVertex g hg) =
      geometricVertex (g ≫ e) (hg.comp (isGeometricPushforward_of_categoricalEquivalences he)) := by
  apply Subtype.ext
  have h := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (geometricVertex g hg))
    (geometricPostcomp_ι (A := A) e he)
  exact h.trans (functionSpaceVertexEquiv_post g e)

private theorem infinityLocalicComparison_vertex (m : ℕ) {Z X Y : SSet.{max (u + 1) v}}
    (hZ : IsInfinityTopos.{u, v} Z) (hX : IsInfinityTopos.{u, v} X) [Y.Quasicategory]
    (e : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (he : categoricalEquivalences e)
    (g : Z ⟶ X) (hg : IsGeometricPushforward g) :
    let : X.Quasicategory := hX.quasicategory
    let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
    (infinityLocalicComparison m hZ hX e he).app (op ⦋0⦌) (geometricVertex g hg) =
      geometricVertex
        (truncatedObjectsMap g ((m : ℤ) - 1) (hg.isTruncatedObject_map hZ.admitsFiniteColimits_op _) ≫ e)
        ((hg.restrict_truncatedObjects hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op _).comp
          (isGeometricPushforward_of_categoricalEquivalences he)) := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  change (geometricPostcomp e he).app (op ⦋0⦌)
    ((truncationRestriction hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op
      ((m : ℤ) - 1)).app (op ⦋0⦌) (geometricVertex g hg)) = _
  rw [truncationRestriction_vertex, geometricPostcomp_vertex]

private theorem localicComparison_vertex {n : ℕ} (m : ℕ) {Z X Y : SSet.{max (u + 1) v}}
    (hZ : IsNTopos.{u, v} n Z) (hX : IsNTopos.{u, v} n X) [Y.Quasicategory]
    (e : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (he : categoricalEquivalences e)
    (g : Z ⟶ X) (hg : IsGeometricPushforward g) :
    let : X.Quasicategory := hX.quasicategory
    let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
    (localicComparison m hZ hX e he).app (op ⦋0⦌) (geometricVertex g hg) =
      geometricVertex
        (truncatedObjectsMap g ((m : ℤ) - 1) (hg.isTruncatedObject_map hZ.admitsFiniteColimits_op _) ≫ e)
        ((hg.restrict_truncatedObjects hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op _).comp
          (isGeometricPushforward_of_categoricalEquivalences he)) := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  change (geometricPostcomp e he).app (op ⦋0⦌)
    ((truncationRestriction hZ.admitsFiniteColimits_op hX.admitsFiniteColimits_op
      ((m : ℤ) - 1)).app (op ⦋0⦌) (geometricVertex g hg)) = _
  rw [truncationRestriction_vertex, geometricPostcomp_vertex]

/-- The ∞-topos `X` constructed by HTT Proposition 6.4.5.7 (`HasInfinityLocalicEnvelope m Y`) is
`m`-localic in the sense of HTT Definition 6.4.5.8 (`IsLocalic m X`). -/
theorem isLocalic_of_infinityLocalicComparison {m : ℕ} {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) [Y.Quasicategory]
    (e : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (he : categoricalEquivalences e)
    (hθ : ∀ (Z : SSet.{max (u + 1) v}) (hZ : IsInfinityTopos.{u, v} Z),
      categoricalEquivalences (infinityLocalicComparison m hZ hX e he)) :
    IsLocalic.{u, v} m X := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨hX, fun Z hZ ↦ ?_⟩
  exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_geometricPostcomp e he)
    (hθ Z hZ)

/-- The `n`-topos `X` constructed by HTT Proposition 6.4.5.7 (`HasLocalicEnvelope m n Y`) is
`m`-localic in the sense of HTT Definition 6.4.5.8 (`IsNLocalic m n X`). -/
theorem isNLocalic_of_localicComparison {m n : ℕ} (hmn : m ≤ n) {X Y : SSet.{max (u + 1) v}}
    (hX : IsNTopos.{u, v} n X) [Y.Quasicategory]
    (e : (truncatedObjects ((m : ℤ) - 1) X : SSet) ⟶ Y) (he : categoricalEquivalences e)
    (hθ : ∀ (Z : SSet.{max (u + 1) v}) (hZ : IsNTopos.{u, v} n Z),
      categoricalEquivalences (localicComparison m hZ hX e he)) :
    IsNLocalic.{u, v} m n X := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨hmn, hX, fun Z hZ ↦ ?_⟩
  exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_geometricPostcomp e he)
    (hθ Z hZ)

/-- **Canonical `m`-localic envelope morphism of an ∞-topos (HTT Proposition 6.4.5.7 & Definition
6.4.5.8).** For every ∞-topos `X : SSet.{u + 1}` and every finite `m : ℕ`, there exist an
`m`-localic ∞-topos `Y`, a categorical equivalence `e : τ≤m-1 Y ⟶ τ≤m-1 X`, and a geometric
morphism `f : X → Y` such that `τ≤m-1 f_* ≫ e ≈ 𝟙`, both `τ≤m-1 f_*` and `τ≤m-1 f^*` are
categorical equivalences, and `f` is unique up to homotopy with this property. -/
theorem exists_localicEnvelopeMorphism (m : ℕ) {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    letI : X.Quasicategory := hX.quasicategory
    letI : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} m Y)
      (e : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}) ⟶
        (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f ((m : ℤ) - 1) ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f ((m : ℤ) - 1)) ∧
      categoricalEquivalences (truncatedInverseImage f ((m : ℤ) - 1)) ∧
      ∀ f' : GeometricMorphism.{u, u + 1} X Y,
        AreHomotopic (truncatedPushforward f' ((m : ℤ) - 1) ≫ e) (𝟙 _) →
          AreHomotopic f'.pushforward f.pushforward ∧
          AreHomotopic f'.inverseImage f.inverseImage := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hτX : IsNTopos.{u, u + 1} m (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}) :=
    hX.isNTopos_truncatedObjects m
  obtain ⟨Y, hY, e, he, hθ⟩ := hτX.hasInfinityLocalicEnvelope
  let : Y.Quasicategory := hY.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hYloc : IsLocalic.{u, u + 1} m Y := isLocalic_of_infinityLocalicComparison hY e he hθ
  have hθEq : (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hθ X hX)).isEquivalence_mapHomotopyCategory
  have hidG : IsGeometricPushforward (𝟙 (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1})) :=
    isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
  obtain ⟨v, ⟨hvIso⟩⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (infinityLocalicComparison m hX hY e he))
    (HomotopyCategory.mk (geometricVertex _ hidG))
  induction v using HomotopyCategory.rec with
  | mk v =>
    let g : X ⟶ Y := (functionSpaceVertexEquiv X Y).symm v.val
    have hg : IsGeometricPushforward g := isGeometricPushforward_vertex v
    have hvEq : v = geometricVertex g hg := Subtype.ext (Equiv.apply_symm_apply _ _).symm
    obtain ⟨f, hfg⟩ := (isGeometricPushforward_iff_exists_geometricMorphism hX hY g).1 hg
    have hfG : IsGeometricPushforward f.pushforward := hfg.symm ▸ hg
    have hComp : AreHomotopic (truncatedPushforward f ((m : ℤ) - 1) ≫ e) (𝟙 _) := by
      have hApp : (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f.pushforward hfG)) =
          HomotopyCategory.mk (geometricVertex (truncatedPushforward f ((m : ℤ) - 1) ≫ e)
            ((hfG.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
              _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
        rw [mapHomotopyCategory_obj_mk, infinityLocalicComparison_vertex]
        rfl
      have hVertEq : v = geometricVertex f.pushforward hfG :=
        Subtype.ext (show v.val = functionSpaceVertexEquiv X Y f.pushforward by
          rw [hfg]
          exact (Equiv.apply_symm_apply _ _).symm)
      exact (nonempty_iso_geometricVertex_iff _ _).1
        ⟨eqToIso hApp.symm ≪≫
          (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).mapIso
            (eqToIso (congrArg HomotopyCategory.mk hVertEq.symm)) ≪≫ hvIso⟩
    have hPushEq : categoricalEquivalences (truncatedPushforward f ((m : ℤ) - 1)) := by
      have hIdEq : categoricalEquivalences (truncatedPushforward f ((m : ℤ) - 1) ≫ e) :=
        categoricalEquivalences_of_areHomotopic hComp.symm (categoricalEquivalences.of_isIso _)
      exact categoricalEquivalences.of_postcomp _ _ he hIdEq
    have hInvEq : categoricalEquivalences (truncatedInverseImage f ((m : ℤ) - 1)) :=
      categoricalEquivalences_truncatedInverseImage_of_truncatedPushforward f _ hPushEq
    refine ⟨Y, hYloc, e, he, f, hComp, hPushEq, hInvEq, fun f' hf' ↦ ?_⟩
    have hf'G : IsGeometricPushforward f'.pushforward :=
      ⟨f'.inverseImage, f'.adjunction, f'.leftExact⟩
    have hBoth : AreHomotopic (truncatedPushforward f' ((m : ℤ) - 1) ≫ e)
        (truncatedPushforward f ((m : ℤ) - 1) ≫ e) := hf'.trans hComp.symm
    have hIsoImg : Nonempty
        ((mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f'.pushforward hf'G)) ≅
          (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f.pushforward hfG))) := by
      have h1 : (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f'.pushforward hf'G)) =
          HomotopyCategory.mk (geometricVertex (truncatedPushforward f' ((m : ℤ) - 1) ≫ e)
            ((hf'G.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
              _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
        rw [mapHomotopyCategory_obj_mk, infinityLocalicComparison_vertex]
        rfl
      have h2 : (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex f.pushforward hfG)) =
          HomotopyCategory.mk (geometricVertex (truncatedPushforward f ((m : ℤ) - 1) ≫ e)
            ((hfG.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
              _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
        rw [mapHomotopyCategory_obj_mk, infinityLocalicComparison_vertex]
        rfl
      obtain ⟨iso⟩ := (nonempty_iso_geometricVertex_iff _ _).2 hBoth
      exact ⟨eqToIso h1 ≪≫ iso ≪≫ eqToIso h2.symm⟩
    have hPushHom : AreHomotopic f'.pushforward f.pushforward := by
      obtain ⟨iso⟩ := hIsoImg
      exact (nonempty_iso_geometricVertex_iff hf'G hfG).1
        ⟨Functor.preimageIso (mapHomotopyCategory (infinityLocalicComparison m hX hY e he)) iso⟩
    have hInvHom : AreHomotopic f'.inverseImage f.inverseImage :=
      (f'.adjunction.of_areHomotopic_right hPushHom).areHomotopic_of_commonRightAdjoint f.adjunction
    exact ⟨hPushHom, hInvHom⟩

/-- **Canonical `m`-localic envelope pushforward of an `n`-topos (HTT Proposition 6.4.5.7 &
Definition 6.4.5.8, finite `m ≤ n`).** For every `n`-topos `X : SSet.{u + 1}` and `m ≤ n`, there
exist an `m`-localic `n`-topos `Y`, a categorical equivalence `e : τ≤m-1 Y ⟶ τ≤m-1 X`, and a
geometric pushforward `g : X ⟶ Y` whose restriction `τ≤m-1 g` satisfies `τ≤m-1 g ≫ e ≈ 𝟙` and is a
categorical equivalence, unique up to homotopy. -/
theorem exists_nLocalicEnvelopePushforward {m n : ℕ} (hmn : m ≤ n) {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) :
    letI : X.Quasicategory := hX.quasicategory
    letI : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsNLocalic.{u, u + 1} m n Y)
      (e : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}) ⟶
        (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (g : X ⟶ Y) (hg : IsGeometricPushforward g),
      AreHomotopic (truncatedObjectsMap g ((m : ℤ) - 1)
        (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedObjectsMap g ((m : ℤ) - 1)
        (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _)) ∧
      ∀ (g' : X ⟶ Y) (hg' : IsGeometricPushforward g'),
        AreHomotopic (truncatedObjectsMap g' ((m : ℤ) - 1)
          (hg'.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e) (𝟙 _) →
        AreHomotopic g' g := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hτX : IsNTopos.{u, u + 1} m (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}) :=
    hX.truncatedObjects_of_le hmn
  obtain ⟨Y, hY, e, he, hθ⟩ := hτX.hasLocalicEnvelope hmn
  let : Y.Quasicategory := hY.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hYloc : IsNLocalic.{u, u + 1} m n Y := isNLocalic_of_localicComparison hmn hY e he hθ
  have hθEq : (mapHomotopyCategory (localicComparison m hX hY e he)).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hθ X hX)).isEquivalence_mapHomotopyCategory
  have hidG : IsGeometricPushforward (𝟙 (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1})) :=
    isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
  obtain ⟨v, ⟨hvIso⟩⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (localicComparison m hX hY e he))
    (HomotopyCategory.mk (geometricVertex _ hidG))
  induction v using HomotopyCategory.rec with
  | mk v =>
    let g : X ⟶ Y := (functionSpaceVertexEquiv X Y).symm v.val
    have hg : IsGeometricPushforward g := isGeometricPushforward_vertex v
    have hvEq : v = geometricVertex g hg := Subtype.ext (Equiv.apply_symm_apply _ _).symm
    have hComp : AreHomotopic (truncatedObjectsMap g ((m : ℤ) - 1)
        (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e) (𝟙 _) := by
      have hApp : (mapHomotopyCategory (localicComparison m hX hY e he)).obj
            (HomotopyCategory.mk (geometricVertex g hg)) =
          HomotopyCategory.mk (geometricVertex
            (truncatedObjectsMap g ((m : ℤ) - 1)
              (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e)
            ((hg.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
              _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
        rw [mapHomotopyCategory_obj_mk, localicComparison_vertex]
      exact (nonempty_iso_geometricVertex_iff _ _).1
        ⟨eqToIso hApp.symm ≪≫
          (mapHomotopyCategory (localicComparison m hX hY e he)).mapIso
            (eqToIso (congrArg HomotopyCategory.mk hvEq.symm)) ≪≫ hvIso⟩
    have hPushEq : categoricalEquivalences (truncatedObjectsMap g ((m : ℤ) - 1)
        (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _)) :=
      categoricalEquivalences.of_postcomp _ _ he
        (categoricalEquivalences_of_areHomotopic hComp.symm (categoricalEquivalences.of_isIso _))
    refine ⟨Y, hYloc, e, he, g, hg, hComp, hPushEq, fun g' hg' hComp' ↦ ?_⟩
    have hBoth := hComp'.trans hComp.symm
    obtain ⟨iso⟩ := (nonempty_iso_geometricVertex_iff
      ((hg'.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op _).comp
        (isGeometricPushforward_of_categoricalEquivalences he))
      ((hg.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op _).comp
        (isGeometricPushforward_of_categoricalEquivalences he))).2 hBoth
    have h1 : (mapHomotopyCategory (localicComparison m hX hY e he)).obj
          (HomotopyCategory.mk (geometricVertex g' hg')) =
        HomotopyCategory.mk (geometricVertex
          (truncatedObjectsMap g' ((m : ℤ) - 1)
            (hg'.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e)
          ((hg'.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
            _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
      rw [mapHomotopyCategory_obj_mk, localicComparison_vertex]
    have h2 : (mapHomotopyCategory (localicComparison m hX hY e he)).obj
          (HomotopyCategory.mk (geometricVertex g hg)) =
        HomotopyCategory.mk (geometricVertex
          (truncatedObjectsMap g ((m : ℤ) - 1)
            (hg.isTruncatedObject_map hX.admitsFiniteColimits_op _) ≫ e)
          ((hg.restrict_truncatedObjects hX.admitsFiniteColimits_op hY.admitsFiniteColimits_op
            _).comp (isGeometricPushforward_of_categoricalEquivalences he))) := by
      rw [mapHomotopyCategory_obj_mk, localicComparison_vertex]
    exact (nonempty_iso_geometricVertex_iff hg' hg).1
      ⟨Functor.preimageIso (mapHomotopyCategory (localicComparison m hX hY e he))
        (eqToIso h1 ≪≫ iso ≪≫ eqToIso h2.symm)⟩

/-- If `X` and `Y` are both `m`-localic ∞-topoi and `f : X → Y` induces a categorical equivalence
`τ≤m-1 f_* : τ≤m-1 X ⟶ τ≤m-1 Y`, then `f^*` and `f_*` are categorical equivalences. -/
theorem categoricalEquivalences_of_isLocalic_both {m : ℕ} {X Y : SSet.{u + 1}}
    (hX : IsLocalic.{u, u + 1} m X) (hY : IsLocalic.{u, u + 1} m Y)
    (f : GeometricMorphism.{u, u + 1} X Y)
    (hEq : categoricalEquivalences (truncatedPushforward f ((m : ℤ) - 1))) :
    categoricalEquivalences f.inverseImage ∧ categoricalEquivalences f.pushforward := by
  let : X.Quasicategory := hX.isInfinityTopos.quasicategory
  let : Y.Quasicategory := hY.isInfinityTopos.quasicategory
  let : (truncatedObjects ((m : ℤ) - 1) X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects ((m : ℤ) - 1) Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hXfin := hX.isInfinityTopos.admitsFiniteColimits_op
  have hYfin := hY.isInfinityTopos.admitsFiniteColimits_op
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hEq
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨_, hs₂, hs₁⟩
  have hs₁' : AreHomotopic (truncatedPushforward f ((m : ℤ) - 1) ≫ s) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₁
  have hs₂' : AreHomotopic (s ≫ truncatedPushforward f ((m : ℤ) - 1)) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs₂
  have hsG : IsGeometricPushforward s := isGeometricPushforward_of_categoricalEquivalences hs
  -- Lift `s : τ≤m-1 Y ⟶ τ≤m-1 X` along `truncationRestriction : Fun_*(Y, X) ⟶ Fun_*(τ≤m-1 Y, τ≤m-1 X)`.
  have hEqYX : (mapHomotopyCategory (truncationRestriction hYfin hXfin ((m : ℤ) - 1))).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (hX.2 Y hY.isInfinityTopos)).isEquivalence_mapHomotopyCategory
  obtain ⟨v, ⟨hvIso⟩⟩ := Functor.EssSurj.mem_essImage
    (F := mapHomotopyCategory (truncationRestriction hYfin hXfin ((m : ℤ) - 1)))
    (HomotopyCategory.mk (geometricVertex s hsG))
  induction v using HomotopyCategory.rec with
  | mk v =>
    let h : Y ⟶ X := (functionSpaceVertexEquiv Y X).symm v.val
    have hhG : IsGeometricPushforward h := isGeometricPushforward_vertex v
    have hvEq : v = geometricVertex h hhG := Subtype.ext (Equiv.apply_symm_apply _ _).symm
    have hResH : AreHomotopic
        (truncatedObjectsMap h ((m : ℤ) - 1) (hhG.isTruncatedObject_map hYfin _)) s := by
      have hApp : (mapHomotopyCategory (truncationRestriction hYfin hXfin ((m : ℤ) - 1))).obj
            (HomotopyCategory.mk v) =
          HomotopyCategory.mk (geometricVertex
            (truncatedObjectsMap h ((m : ℤ) - 1) (hhG.isTruncatedObject_map hYfin _))
            (hhG.restrict_truncatedObjects hYfin hXfin _)) := by
        rw [mapHomotopyCategory_obj_mk, hvEq, truncationRestriction_vertex]
      exact (nonempty_iso_geometricVertex_iff _ _).1 ⟨eqToIso hApp.symm ≪≫ hvIso⟩
    have hfG : IsGeometricPushforward f.pushforward :=
      ⟨f.inverseImage, f.adjunction, f.leftExact⟩
    have hidXG : IsGeometricPushforward (𝟙 X) :=
      isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
    have hidYG : IsGeometricPushforward (𝟙 Y) :=
      isGeometricPushforward_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)
    have hfhG : IsGeometricPushforward (f.pushforward ≫ h) := hfG.comp hhG
    have hhfG : IsGeometricPushforward (h ≫ f.pushforward) := hhG.comp hfG
    -- `τ≤m-1 (f_* ≫ h) ≈ 𝟙`, hence `f_* ≫ h ≈ 𝟙 X` by `m`-localicity of `X`.
    have hτfh : truncatedObjectsMap (f.pushforward ≫ h) ((m : ℤ) - 1)
        (hfhG.isTruncatedObject_map hXfin _) =
        truncatedPushforward f ((m : ℤ) - 1) ≫
          truncatedObjectsMap h ((m : ℤ) - 1) (hhG.isTruncatedObject_map hYfin _) := by
      apply (cancel_mono (truncatedObjects ((m : ℤ) - 1) X).ι).1
      simp only [truncatedPushforward, Category.assoc, truncatedObjectsMap_ι,
        truncatedObjectsMap_ι_assoc]
    have hτidX : truncatedObjectsMap (𝟙 X) ((m : ℤ) - 1) (hidXG.isTruncatedObject_map hXfin _) =
        𝟙 _ := by
      apply (cancel_mono (truncatedObjects ((m : ℤ) - 1) X).ι).1
      rw [truncatedObjectsMap_ι, Category.id_comp, Category.comp_id]
    have hfh_id : AreHomotopic (f.pushforward ≫ h) (𝟙 X) := by
      have hEqXX : (mapHomotopyCategory
          (truncationRestriction hXfin hXfin ((m : ℤ) - 1))).IsEquivalence :=
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (hX.2 X hX.isInfinityTopos)).isEquivalence_mapHomotopyCategory
      obtain ⟨iso⟩ := (nonempty_iso_geometricVertex_iff
        (hfhG.restrict_truncatedObjects hXfin hXfin _)
        (hidXG.restrict_truncatedObjects hXfin hXfin _)).2
        (by rw [hτfh, hτidX]; exact (hResH.comp_left _).trans hs₁')
      refine (nonempty_iso_geometricVertex_iff hfhG hidXG).1
        ⟨Functor.preimageIso
          (mapHomotopyCategory (truncationRestriction hXfin hXfin ((m : ℤ) - 1))) ?_⟩
      rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk,
        truncationRestriction_vertex, truncationRestriction_vertex]
      exact iso
    -- `τ≤m-1 (h ≫ f_*) ≈ 𝟙`, hence `h ≫ f_* ≈ 𝟙 Y` by `m`-localicity of `Y`.
    have hτhf : truncatedObjectsMap (h ≫ f.pushforward) ((m : ℤ) - 1)
        (hhfG.isTruncatedObject_map hYfin _) =
        truncatedObjectsMap h ((m : ℤ) - 1) (hhG.isTruncatedObject_map hYfin _) ≫
          truncatedPushforward f ((m : ℤ) - 1) := by
      apply (cancel_mono (truncatedObjects ((m : ℤ) - 1) Y).ι).1
      simp only [truncatedPushforward, Category.assoc, truncatedObjectsMap_ι,
        truncatedObjectsMap_ι_assoc]
    have hτidY : truncatedObjectsMap (𝟙 Y) ((m : ℤ) - 1) (hidYG.isTruncatedObject_map hYfin _) =
        𝟙 _ := by
      apply (cancel_mono (truncatedObjects ((m : ℤ) - 1) Y).ι).1
      rw [truncatedObjectsMap_ι, Category.id_comp, Category.comp_id]
    have hhf_id : AreHomotopic (h ≫ f.pushforward) (𝟙 Y) := by
      have hEqYY : (mapHomotopyCategory
          (truncationRestriction hYfin hYfin ((m : ℤ) - 1))).IsEquivalence :=
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (hY.2 Y hY.isInfinityTopos)).isEquivalence_mapHomotopyCategory
      obtain ⟨iso⟩ := (nonempty_iso_geometricVertex_iff
        (hhfG.restrict_truncatedObjects hYfin hYfin _)
        (hidYG.restrict_truncatedObjects hYfin hYfin _)).2
        (by rw [hτhf, hτidY]; exact (hResH.comp_right _).trans hs₂')
      refine (nonempty_iso_geometricVertex_iff hhfG hidYG).1
        ⟨Functor.preimageIso
          (mapHomotopyCategory (truncationRestriction hYfin hYfin ((m : ℤ) - 1))) ?_⟩
      rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk,
        truncationRestriction_vertex, truncationRestriction_vertex]
      exact iso
    have hPushEq : categoricalEquivalences f.pushforward :=
      (categoricalEquivalences_iff_exists_inverse f.pushforward).2
        ⟨h, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfh_id,
          (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hhf_id⟩
    have hInvEq : categoricalEquivalences f.inverseImage := by
      have hAdjH : IsQuasicategoryLeftAdjoint h f.pushforward :=
        isQuasicategoryLeftAdjoint_of_areHomotopic_id hhf_id hfh_id
      have hFH : AreHomotopic f.inverseImage h :=
        f.adjunction.areHomotopic_of_commonRightAdjoint hAdjH
      have hhCat : categoricalEquivalences h :=
        (categoricalEquivalences_iff_exists_inverse h).2
          ⟨f.pushforward, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hhf_id,
            (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfh_id⟩
      exact categoricalEquivalences_of_areHomotopic hFH.symm hhCat
    exact ⟨hInvEq, hPushEq⟩

/-- **HTT Remark 6.3.6.9 wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (via
`SatisfiesCorollary6367`).** For any ∞-topos `X : SSet.{u + 1}` satisfying Corollary 6.3.6.7, there
exist a `2`-localic ∞-topos `Y` associated to `τ≤1 X`, an equivalence `e : τ≤1 Y ⟶ τ≤1 X`, and a
geometric morphism `f : X → Y` (whose uniqueness up to homotopy is recorded in
`exists_localicEnvelopeMorphism`) inducing equivalences on `τ≤1` and satisfying `f.IsAlgebraic`. -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (h6367 : SatisfiesCorollary6367.{u} X) :
    letI : X.Quasicategory := hX.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic := by
  let : X.Quasicategory := hX.quasicategory
  let : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨Y, hY, e, he, f, hComp, hPushEq, hInvEq, -⟩ := exists_localicEnvelopeMorphism 2 hX
  have hPush1 : categoricalEquivalences (truncatedPushforward f 1) := by
    simpa using hPushEq
  have hInv1 : categoricalEquivalences (truncatedInverseImage f 1) := by
    simpa using hInvEq
  exact ⟨Y, hY, e, he, f, by simpa using hComp, hPush1, hInv1,
    isAlgebraic_of_truncatedPushforward_one_equiv h6367 f hPush1⟩

/-- **HTT Remark 6.3.6.9 wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (unconditional for
`n ≤ 2`).** Let `X : SSet.{u + 1}` be an `n`-localic ∞-topos with `n ≤ 2`. Then there exist a
`2`-localic ∞-topos `Y` associated to `τ≤1 X`, an equivalence `e : τ≤1 Y ⟶ τ≤1 X`, and a canonical
geometric morphism `f : X → Y` such that `f` is algebraic — and in fact `f^*` and `f_*` are
categorical equivalences (since `X` is itself `2`-localic). -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_le_two
    {X : SSet.{u + 1}} {n : ℕ} (hn : n ≤ 2) (hX : IsLocalic.{u, u + 1} n X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      f.IsAlgebraic ∧
      categoricalEquivalences f.inverseImage ∧
      categoricalEquivalences f.pushforward := by
  let : X.Quasicategory := hX.isInfinityTopos.quasicategory
  let : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨Y, hY, e, he, f, hComp, hPushEq, -, hAlg⟩ :=
    exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367 hX.isInfinityTopos
      (satisfiesCorollary6367_of_isLocalic_of_le_two hn hX)
  have hX2 : IsLocalic.{u, u + 1} 2 X := hX.of_le hn
  obtain ⟨hInv, hPush⟩ := categoricalEquivalences_of_isLocalic_both hX2 hY f (by simpa using hPushEq)
  exact ⟨Y, hY, e, he, f, hComp, hPushEq, hAlg, hInv, hPush⟩

/-- **HTT Remark 6.3.6.9 wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (arbitrary `n`,
relative to `HasGerbeDelooping X`).** Let `X : SSet.{u + 1}` be an `n`-localic ∞-topos satisfying
`HasGerbeDelooping X`. Then the `2`-localic envelope `Y` of `τ≤1 X` and the canonical geometric
morphism `f : X → Y` satisfy `f.IsAlgebraic`. -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_hasGerbeDelooping
    {X : SSet.{u + 1}} {n : ℕ} (hX : IsLocalic.{u, u + 1} n X) (hDeloop : HasGerbeDelooping X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367 hX.isInfinityTopos
    (satisfiesCorollary6367_of_isLocalic_of_hasGerbeDelooping hX hDeloop)

/-- **HTT Remark 6.3.6.9 (`k > 2`) wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (arbitrary `n`,
relative to HTT Proposition 6.3.6.6 `TruncatedEssentialSurjectivity`).** See
`exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional` for the unconditional
form discharging `h6366` via mounted `HigherToposTheory.truncatedEssentialSurjectivity`. -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic
    (h6366 : TruncatedEssentialSurjectivity.{u, u + 1})
    {X : SSet.{u + 1}} {n : ℕ} (hX : IsLocalic.{u, u + 1} n X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367 hX.isInfinityTopos
    (satisfiesCorollary6367_of_isLocalic h6366 hX)

/-- **HTT Remark 6.3.6.9 (`k > 2`) wired to Proposition 6.4.5.7 & Definition 6.4.5.8 (unconditional
for arbitrary finite `n`).** Let `X : SSet.{u + 1}` be an `n`-localic ∞-topos for any `n : ℕ`.
Then there exist a `2`-localic ∞-topos `Y` associated to `τ≤1 X`, a categorical equivalence
`e : τ≤1 Y ⟶ τ≤1 X`, and a geometric morphism `f : X → Y` (whose uniqueness up to homotopy is
recorded in `exists_localicEnvelopeMorphism`) such that `τ≤1 f_* ≫ e ≈ 𝟙`, both `τ≤1 f_*` and
`τ≤1 f^*` are categorical equivalences, and `f.IsAlgebraic`. Discharges the
`TruncatedEssentialSurjectivity` premise via mounted HTT Proposition 6.3.6.6
(`HigherToposTheory.truncatedEssentialSurjectivity`). -/
theorem exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional
    {X : SSet.{u + 1}} {n : ℕ} (hX : IsLocalic.{u, u + 1} n X) :
    letI : X.Quasicategory := hX.isInfinityTopos.quasicategory
    letI : (truncatedObjects 1 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (Y : SSet.{u + 1}) (_ : IsLocalic.{u, u + 1} 2 Y)
      (e : (truncatedObjects 1 Y : SSet.{u + 1}) ⟶ (truncatedObjects 1 X : SSet.{u + 1}))
      (_ : categoricalEquivalences e)
      (f : GeometricMorphism.{u, u + 1} X Y),
      AreHomotopic (truncatedPushforward f 1 ≫ e) (𝟙 _) ∧
      categoricalEquivalences (truncatedPushforward f 1) ∧
      categoricalEquivalences (truncatedInverseImage f 1) ∧
      f.IsAlgebraic :=
  exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic truncatedEssentialSurjectivity hX

end LocalicEnvelopesWiring

end LocalicEnvelopeAlgebraicComparison

end

end HigherToposTheory
