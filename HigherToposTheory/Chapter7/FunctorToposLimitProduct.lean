module

public import HigherToposTheory.Chapter7.ProperFilteredColimits
public import HigherToposTheory.Chapter7.SheafToposRTopProduct

import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.EssentialImageClosure
import all HigherToposTheory.Chapter7.PresheafToposProducts
import all HigherToposTheory.Chapter7.ProperFilteredColimits
import all HigherToposTheory.Chapter7.SheafToposRTopProduct
import all HigherToposTheory.Chapter7.SheafToposProducts

/-!
# HTT Lemma 7.3.3.8 for an arbitrary small index, with a limit leg

HTT Lemma 7.3.3.8 identifies `P(C; X)` with the product of `X` and `P(C)` in `RTop` when `C`
has finite limits: for every ∞-topos `Y`, composition with evaluation at the final object
`P(C; X) ⟶ X` and with `P_* : P(C; X) ⟶ P(C)` is an equivalence
`Fun_*(Y, P(C; X)) ⟶ Fun_*(Y, X) × Fun_*(Y, P(C))`.

This file proves the same equivalence for **every** small quasicategory `C`, with the evaluation
functor replaced by any geometric morphism `ℓ : P(C; X) ⟶ X` right adjoint to the
constant-diagram functor (`categoricalEquivalences_limitProductComparison`). When `C` has a
final object, evaluation there is such an `ℓ`.

## Method

Write `X` as a left exact localization `L ⊣ G` of a presheaf ∞-topos `P(D)`.

* For `X = P(D)` the swap `P(C; P(D)) ≅ P(D; P(C))` turns the statement into HTT Lemma 7.3.3.8
  for the index `D` (which may be chosen with finite limits) and coefficients `P(C)`; the leg
  `ℓ` becomes the pointwise direct image of the limit geometric morphism `P(C) ⟶ S`.
* The comparison for `X` embeds fully faithfully into the comparison for `P(D)`, and a geometric
  morphism `Y ⟶ P(C; P(D))` whose limit leg factors through `X` takes values in `X` pointwise
  (`mem_essImage_eval_of_pushforward_essImage`). This locality step uses only that `P(C) ⟶ S`
  is a geometric morphism, not that it is an evaluation.

The route was proposed by `u9lyfish` in
<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3903#issuecomment-8129925798>;
the locality step is adapted from `PresheafToposProducts`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial HasSimplicialHomotopyInverse quasicategory_ulift_iff
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.PresheafToposProducts
open HigherToposTheory.PresheafProductTopoi
  (geometricPushforwardPostcomposition geometricPushforwardPostcomposition_ι
    geometricPushforwardPostcomposition_vertex geometricPushforwardVertex)
open HigherToposTheory.ToposSpaceTensoring
open HigherToposTheory.CellLikePullback
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.FunctorToposLimitProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Swap

/-- The swap isomorphisms `P(C; P(D)) ≅ P(D; P(C))` and `P(D; P(C)) ≅ P(C; P(D))` are mutually
inverse. -/
theorem presheavesWithPresheavesSwapIso_hom_hom (C D : SSet.{u}) :
    (presheavesWithPresheavesSwapIso C D).hom ≫ (presheavesWithPresheavesSwapIso D C).hom =
      𝟙 _ := by
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  change ((ihomCurrySwapIso C' D' spaces.{u}).hom ≫
      (pre (β_ C' D').hom).app spaces.{u} ≫
      (ihomCurrySwapIso D' C' spaces.{u}).inv) ≫
      ((ihomCurrySwapIso D' C' spaces.{u}).hom ≫
      (pre (β_ D' C').hom).app spaces.{u} ≫
      (ihomCurrySwapIso C' D' spaces.{u}).inv) = 𝟙 _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← NatTrans.comp_app_assoc, ← pre_map]
  simp

/-- The swap isomorphism carries the pointwise constant-diagram functor to the constant-diagram
functor. -/
theorem ihom_map_diagonalFunctor_comp_swap (C D : SSet.{u}) :
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D.op)).map
        (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) spaces.{u}) ≫
      (presheavesWithPresheavesSwapIso D C).hom =
      diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) (presheaves D) := by
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  change (ihom D').map (diagonalFunctor C' spaces.{u}) ≫
      ((ihomCurrySwapIso D' C' spaces.{u}).hom ≫
      (pre (β_ D' C').hom).app spaces.{u} ≫
      (ihomCurrySwapIso C' D' spaces.{u}).inv) =
    diagonalFunctor C' ((ihom D').obj spaces.{u})
  dsimp only [ihomCurrySwapIso]
  rw [curry_pre_app_assoc]
  apply uncurry_injective
  apply uncurry_injective
  rw [← Category.assoc, uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
    associator_inv_naturality_right_assoc, ← uncurry_natural_left, Category.comp_id,
    uncurry_natural_left, uncurry_curry, diagonalFunctor, diagonalFunctor, uncurry_curry]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← uncurry_natural_left,
    ← uncurry_natural_left, Category.comp_id]
  have hm : uncurry ((ihom D').map (curry (snd C' spaces.{u}))) =
      uncurry (𝟙 ((ihom D').obj spaces.{u})) ≫ curry (snd C' spaces.{u}) := by
    rw [← uncurry_natural_right, Category.id_comp]
  rw [hm, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
    uncurry_eq (snd C' ((ihom D').obj spaces.{u})), ← uncurry_id_eq_ev]
  simp only [← Category.assoc]
  congr 1

end Swap

section Comparison

/-- The pointwise direct image `P(C; P(D)) ≅ P(D; P(C)) ⟶ P(D)` of a functor `P(C) ⟶ S`. -/
abbrev pointwisePushforward (C D : SSet.{u}) (pR : presheaves C ⟶ spaces.{u}) :
    presheavesWith.{u + 1, u} (presheaves D) C ⟶ presheaves D :=
  (presheavesWithPresheavesSwapIso C D).hom ≫ presheavesPostcomp D pR

private theorem geometricPushforwardPostcomposition_congr {Y A B : SSet.{v}} {f g : A ⟶ B}
    (h : f = g) (hf : IsGeometricPushforward f) (hg : IsGeometricPushforward g) :
    geometricPushforwardPostcomposition f hf Y = geometricPushforwardPostcomposition g hg Y := by
  subst h
  rfl

/-- The comparison functor `Fun_*(Y, P(C; X)) ⟶ Fun_*(Y, X) × Fun_*(Y, P(C))` given by
composition with a geometric morphism `ℓ : P(C; X) ⟶ X` and with `P_* : P(C; X) ⟶ P(C)`.
For `ℓ` evaluation at a final object of `C` this is `presheafToposProductComparison`. -/
def limitProductComparison (C : SSet.{u}) [C.Quasicategory] {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {ℓ : presheavesWith.{u + 1, u} X C ⟶ X} (hℓ : IsGeometricPushforward ℓ)
    {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) (Y : SSet.{u + 1}) :
    (geometricMorphisms Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}) ⟶
      (geometricMorphisms Y X : SSet.{u + 1}) ⊗
        (geometricMorphisms Y (presheaves C) : SSet.{u + 1}) :=
  have := hX.quasicategory_ambient
  lift (geometricPushforwardPostcomposition ℓ hℓ Y)
    (geometricPushforwardPostcomposition (presheavesPostcomp C pR)
      (isGeometricPushforward_presheavesPostcomp C hpR) Y)

/-- **Locality step without a final object.** Let `p_* : P(C) ⟶ S` be any geometric morphism, let
`L ⊣ G : X ⟶ P(D)` be a localization with `G` fully faithful, and let `q_* : Y ⟶ P(C; P(D))` be a
geometric morphism such that the pointwise direct image `Y ⟶ P(C; P(D)) ≅ P(D; P(C)) ⟶ P(D)`
lands in the essential image of `G`. Then every value `q_*(y)(c)` lies in the essential image of
`G`. -/
private theorem mem_essImage_eval_of_pushforward_essImage
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (pZ : GeometricMorphism.{u, u + 1} (presheaves C) spaces.{u})
    {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    {L : presheaves D ⟶ X} {G : X ⟶ presheaves D}
    (hLG : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    {qL : presheavesWith.{u + 1, u} (presheaves D) C ⟶ Y}
    {qR : Y ⟶ presheavesWith.{u + 1, u} (presheaves D) C}
    (hqAdj : IsQuasicategoryLeftAdjoint qL qR) (hqL : IsLeftExact qL)
    (hEss : ∀ y : Y _⦋0⦌, ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk
          ((qR ≫ pointwisePushforward C D pZ.pushforward).app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x)))
    (y : Y _⦋0⦌) (c : C _⦋0⦌) :
    ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((qR ≫ evalAtFinal C c (presheaves D)).app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x)) := by
  let sw := presheavesWithPresheavesSwapIso C D
  let qL' : presheavesWith.{u + 1, u} (presheaves C) D ⟶ Y := sw.inv ≫ qL
  let qR' : Y ⟶ presheavesWith.{u + 1, u} (presheaves C) D := qR ≫ sw.hom
  have hqAdj' : IsQuasicategoryLeftAdjoint qL' qR' := by
    have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso sw.symm) hqAdj
    simpa only [qL', qR', Iso.symm_hom, Iso.symm_inv] using h
  have hqL' : IsLeftExact qL' := (isLeftExact_of_isIso sw.inv).comp hqL
  let cT := tensoringCone_geometricMorphism pZ
  have hcT : IsTensoringCone pZ.inverseImage cT := isTensoringCone_tensoringCone_geometricMorphism pZ
  let D' := (SSet.uliftFunctor.{u + 1, u}).obj D.op
  let F : presheaves D ⟶ presheavesWith.{u + 1, u} (presheaves C) D :=
    ToposSpaceTensoring.tensorLeft (presheavesTensoring D (tensoringFunctor cT))
      (constPresheafWith D (printedYonedaVertex c))
  let Gc : presheavesWith.{u + 1, u} (presheaves C) D ⟶ presheaves D :=
    (ihom D').map (evalAtFinal C c spaces.{u})
  have hFc : IsQuasicategoryLeftAdjoint F Gc :=
    isQuasicategoryLeftAdjoint_presheavesTensorLeft D pZ hcT
      (isCorepresentedInSmallSpaces_evalAtVertex c)
  have hFqAdj : IsQuasicategoryLeftAdjoint (F ≫ qL') (qR' ≫ Gc) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hFc hqAdj'
  let rL : presheaves D ⟶ presheavesWith.{u + 1, u} (presheaves C) D :=
    (ihom D').map pZ.inverseImage
  let rR : presheavesWith.{u + 1, u} (presheaves C) D ⟶ presheaves D :=
    (ihom D').map pZ.pushforward
  have hrAdj : IsQuasicategoryLeftAdjoint rL rR :=
    FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map pZ.adjunction D'
  have hrqAdj : IsQuasicategoryLeftAdjoint (rL ≫ qL') (qR' ≫ rR) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hrAdj hqAdj'
  have hEss' : ∀ y' : Y _⦋0⦌, ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((qR' ≫ rR).app (op ⦋0⦌) y') ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x)) := by
    intro y'
    have hEq : qR' ≫ rR = qR ≫ pointwisePushforward C D pZ.pushforward := Category.assoc _ _ _
    rw [hEq]
    exact hEss y'
  have hEqc : qR' ≫ Gc = qR ≫ evalAtFinal C c (presheaves D) := by
    dsimp only [qR', Gc]
    rw [Category.assoc, presheavesWithPresheavesSwapIso_eval]
  rw [← hEqc, ← isLocal_invertedArrows_iff_mem_essImage hLG hG]
  have hSub : invertedArrows L ⊆ invertedArrows (F ≫ qL') := fun s hs ↦ by
    have hs' : IsEquivalenceEdge (s ≫ L) := (isIso_homMk_iff_nonempty_invStruct _).2 hs
    have hFs : IsEquivalenceEdge (s ≫ F ≫ qL') :=
      isEquivalenceEdge_of_tensorLeft_leftExact pZ hcT (printedYonedaVertex c) hqL'
        (isEquivalenceEdge_comp_of_essImage_rightAdjoint hLG hrqAdj hEss' hs')
    exact (isIso_homMk_iff_nonempty_invStruct _).1
      (by unfold IsEquivalenceEdge at hFs; simpa only [Category.assoc] using hFs)
  exact IsSLocalObject.anti hSub (isLocal_invertedArrows_rightAdjoint hFqAdj y)

/-- The presheaf case: for `D` with finite limits and final object `d₀`, the comparison for
`P(C; P(D))` whose first leg is the pointwise direct image
`P(C; P(D)) ≅ P(D; P(C)) ⟶ P(D)` of a geometric morphism `P(C) ⟶ S` is a categorical
equivalence. It is HTT Lemma 7.3.3.8 for `D` with coefficients in `P(C)`, read through the swap
isomorphism. -/
private theorem categoricalEquivalences_limitProductComparison_presheaves
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y)
    (pZ : GeometricMorphism.{u, u + 1} (presheaves C) spaces.{u})
    (hℓ : IsGeometricPushforward (pointwisePushforward C D pZ.pushforward))
    (hev : IsGeometricPushforward (evalAtFinal D d₀ spaces.{u})) :
    SSet.categoricalEquivalences
      (limitProductComparison C (isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D)
        hℓ hev Y) := by
  have hPC := isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} C
  have hPD := isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D
  have := hY.quasicategory_ambient
  have : (presheaves C).Quasicategory := hPC.quasicategory_ambient
  have : (presheaves D).Quasicategory := hPD.quasicategory_ambient
  let sw := presheavesWithPresheavesSwapIso C D
  have hpZ : IsGeometricPushforward pZ.pushforward :=
    ⟨pZ.inverseImage, pZ.adjunction, pZ.leftExact⟩
  have h7338 : SSet.categoricalEquivalences (presheafToposProductComparison D hd₀ hPC hpZ Y) :=
    categoricalEquivalences_presheafToposProductComparison hD hd₀ hPC hY hpZ
  have hsw : IsGeometricPushforward sw.hom := SheafToposProducts.isGeometricPushforward_of_iso sw
  have hkey : sw.hom ≫ evalAtFinal D d₀ (presheaves C) =
      presheavesPostcomp C (evalAtFinal D d₀ spaces.{u}) := by
    have h := presheavesWithPresheavesSwapIso_eval D C d₀
    rw [← h, ← Category.assoc]
    change (sw.hom ≫ (presheavesWithPresheavesSwapIso D C).hom) ≫ _ = _
    rw [presheavesWithPresheavesSwapIso_hom_hom, Category.id_comp]
  have hEq : limitProductComparison C hPD hℓ hev Y =
      geometricPushforwardPostcomposition sw.hom hsw Y ≫
        presheafToposProductComparison D hd₀ hPC hpZ Y ≫ (β_ _ _).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [limitProductComparison, presheafToposProductComparison]
      rw [lift_fst, Category.assoc, Category.assoc]
      erw [braiding_hom_fst, lift_snd]
      exact (SheafToposProducts.geometricPushforwardPostcomposition_comp hsw _ hℓ).symm
    · dsimp only [limitProductComparison, presheafToposProductComparison]
      rw [lift_snd, Category.assoc, Category.assoc]
      erw [braiding_hom_snd, lift_fst]
      have h' : IsGeometricPushforward (sw.hom ≫ evalAtFinal D d₀ (presheaves C)) :=
        hkey ▸ isGeometricPushforward_presheavesPostcomp C hev
      exact (geometricPushforwardPostcomposition_congr hkey.symm _ h').trans
        (SheafToposProducts.geometricPushforwardPostcomposition_comp hsw _ h').symm
  rw [hEq]
  have hIso : IsIso (geometricPushforwardPostcomposition sw.hom hsw Y) :=
    (SheafToposProducts.geometricPushforwardPostcompositionIso (Y := Y) sw).isIso_hom
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ h7338 (SSet.categoricalEquivalences.of_isIso _))

/-- Extracting membership of the first leg in the essential image of `G` from an isomorphism in
`h(Fun_*(Y, P) × Fun_*(Y, P(C)))`. -/
private theorem essImage_leg_of_comparison_iso
    {C : SSet.{u}} [C.Quasicategory] {X P Y : SSet.{u + 1}}
    (hP : IsInfinityTopos.{u, u + 1} P)
    {ℓ : presheavesWith.{u + 1, u} P C ⟶ P} (hℓ : IsGeometricPushforward ℓ)
    {pR : P ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR)
    {G : X ⟶ P} (hG_geom : IsGeometricPushforward G)
    {q₀ : HomotopyCategory (geometricMorphisms Y (presheavesWith.{u + 1, u} P C) : SSet.{u + 1})}
    {z : HomotopyCategory ((geometricMorphisms Y X : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1}))}
    (iq : (mapHomotopyCategory (limitProductComparison C hP hℓ hpR Y)).obj q₀ ≅
      (mapHomotopyCategory (geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
        𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1}))).obj z)
    (y : Y _⦋0⦌) :
    ∃ x : X _⦋0⦌,
      Nonempty (HomotopyCategory.mk
          ((geometricVertexFunctor (HomotopyCategory.objEquiv q₀) ≫ ℓ).app (op ⦋0⦌) y) ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) x)) := by
  have := hP.quasicategory_ambient
  let qV := HomotopyCategory.objEquiv q₀
  let zu : (geometricMorphisms Y X : SSet.{u + 1}) _⦋0⦌ ×
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1}) _⦋0⦌ :=
    HomotopyCategory.objEquiv z
  let w := zu.1
  have hz : HomotopyCategory.mk zu = z := HomotopyCategory.objEquiv.symm_apply_apply z
  let pr₁ := fst (geometricMorphisms Y P : SSet.{u + 1})
    (geometricMorphisms Y (presheaves C) : SSet.{u + 1})
  let i1 := (mapHomotopyCategory (pr₁ ≫ (geometricMorphisms Y P).ι ≫
      evalAtVertex y P)).mapIso iq
  have hsrc : (mapHomotopyCategory (pr₁ ≫ (geometricMorphisms Y P).ι ≫
        evalAtVertex y P)).obj
        ((mapHomotopyCategory (limitProductComparison C hP hℓ hpR Y)).obj q₀) =
      HomotopyCategory.mk ((geometricVertexFunctor qV ≫ ℓ).app (op ⦋0⦌) y) := by
    have hq₀ : HomotopyCategory.mk qV = q₀ := HomotopyCategory.objEquiv.symm_apply_apply q₀
    rw [← hq₀]
    change HomotopyCategory.mk ((evalAtVertex y P).app (op ⦋0⦌)
      (((limitProductComparison C hP hℓ hpR Y).app (op ⦋0⦌) qV).1.val)) = _
    rw [evalAtVertex_app_vertexEquiv]
    have hvb : geometricVertexFunctor
        ((limitProductComparison C hP hℓ hpR Y).app (op ⦋0⦌) qV).1 =
        geometricVertexFunctor qV ≫ ℓ := geometricPushforwardPostcomposition_vertex _ _ qV
    exact congrArg (fun f ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) y)) hvb
  have htgt : (mapHomotopyCategory (pr₁ ≫ (geometricMorphisms Y P).ι ≫
        evalAtVertex y P)).obj
        ((mapHomotopyCategory (geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
          𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1}))).obj z) =
      HomotopyCategory.mk (G.app (op ⦋0⦌) ((geometricVertexFunctor w).app (op ⦋0⦌) y)) := by
    rw [← hz]
    change HomotopyCategory.mk ((evalAtVertex y P).app (op ⦋0⦌)
      ((geometricPushforwardPostcomposition G hG_geom Y).app (op ⦋0⦌) w).val) = _
    rw [evalAtVertex_app_vertexEquiv]
    have hvw := geometricPushforwardPostcomposition_vertex G hG_geom w
    exact congrArg (fun f ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) y)) hvw
  exact ⟨(geometricVertexFunctor w).app (op ⦋0⦌) y,
    ⟨(eqToIso hsrc).symm ≪≫ i1 ≪≫ eqToIso htgt⟩⟩

/-- Descent along a left exact localization `L ⊣ G : X ⟶ P(D)` with `D` finitely complete: the
comparison for `X` with first leg any right adjoint of the constant-diagram functor is a
categorical equivalence. -/
private theorem categoricalEquivalences_limitProductComparison_of_localization
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {L : presheaves D ⟶ X} {G : X ⟶ presheaves D}
    (hLG : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (hL : IsLeftExact L)
    {ℓ : presheavesWith.{u + 1, u} X C ⟶ X} (hℓ : IsGeometricPushforward ℓ)
    (hℓAdj : IsQuasicategoryLeftAdjoint
      (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) X) ℓ)
    (hpR' : IsGeometricPushforward (G ≫ (evalAtFinal D d₀ spaces.{u} : presheaves D ⟶ spaces.{u}))) :
    SSet.categoricalEquivalences (limitProductComparison C hX hℓ hpR' Y) := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  let C' := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : FunctorToTypes.Small.{u} C' := fun _ ↦ small_of_injective ULift.down_injective
  let : C'.Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  have hPC : IsInfinityTopos.{u, u + 1} (presheaves C) :=
    isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} C
  have hPD : IsInfinityTopos.{u, u + 1} (presheaves D) :=
    isInfinityTopos_presheavesWith isInfinityTopos_spaces.{u} D
  have : (presheaves C).Quasicategory := hPC.quasicategory_ambient
  have : (presheaves D).Quasicategory := hPD.quasicategory_ambient
  have hPCPD : IsInfinityTopos.{u, u + 1} (presheavesWith.{u + 1, u} (presheaves D) C) :=
    isInfinityTopos_presheavesWith hPD C
  have hPCX : IsInfinityTopos.{u, u + 1} (presheavesWith.{u + 1, u} X C) :=
    isInfinityTopos_presheavesWith hX C
  have : (presheavesWith.{u + 1, u} (presheaves D) C).Quasicategory := hPCPD.quasicategory_ambient
  have : (presheavesWith.{u + 1, u} X C).Quasicategory := hPCX.quasicategory_ambient
  let : (geometricMorphisms Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y X : SSet.{u + 1}).Quasicategory := geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y (presheaves C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Y X : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let : (geometricMorphisms Y (presheavesWith.{u + 1, u} (presheaves D) C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y (presheaves D) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Y (presheaves D) : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  let evD : presheaves D ⟶ spaces.{u} := evalAtFinal D d₀ spaces.{u}
  have hG_geom : IsGeometricPushforward G := ⟨L, hLG, hL⟩
  have hev_geom : IsGeometricPushforward evD :=
    isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op
  have hGC_geom : IsGeometricPushforward (presheavesWithPostcomp C G) :=
    ⟨(ihom C').map L, FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hLG C',
      FilteredDiagonalBaseChange.isLeftExact_ihom_map hPD.admitsFiniteColimits_op hL⟩
  -- The first leg for `P(D)`: the pointwise limit functor, read through the swap isomorphism.
  let pZ : GeometricMorphism.{u, u + 1} (presheaves C) spaces.{u} :=
    limitGeometricMorphism isInfinityTopos_spaces.{u} C'
  let sw := presheavesWithPresheavesSwapIso C D
  let ℓPD : presheavesWith.{u + 1, u} (presheaves D) C ⟶ presheaves D :=
    pointwisePushforward C D pZ.pushforward
  have hℓPDAdj : IsQuasicategoryLeftAdjoint (diagonalFunctor C' (presheaves D)) ℓPD := by
    have hswinv : sw.inv = (presheavesWithPresheavesSwapIso D C).hom := by
      rw [← cancel_epi sw.hom, Iso.hom_inv_id, presheavesWithPresheavesSwapIso_hom_hom]
    have h1 : IsQuasicategoryLeftAdjoint
        ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj D.op)).map (diagonalFunctor C' spaces.{u}))
        (presheavesPostcomp D pZ.pushforward) :=
      FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map pZ.adjunction _
    have h2 := isQuasicategoryLeftAdjoint_comp _ _ _ _ h1 (isQuasicategoryLeftAdjoint_of_iso sw.symm)
    have h3 : (ihom ((SSet.uliftFunctor.{u + 1, u}).obj D.op)).map
        (diagonalFunctor C' spaces.{u}) ≫ sw.symm.hom = diagonalFunctor C' (presheaves D) := by
      rw [Iso.symm_hom, hswinv]
      exact ihom_map_diagonalFunctor_comp_swap C D
    rw [h3] at h2
    exact h2
  have hℓPD : IsGeometricPushforward ℓPD :=
    ⟨_, hℓPDAdj, isLeftExact_diagonalFunctor C' _ hPD.admitsFiniteColimits_op⟩
  let t := limitProductComparison C hX hℓ hpR' Y
  let b := limitProductComparison C hPD hℓPD hev_geom Y
  let vL := geometricPushforwardPostcomposition (presheavesWithPostcomp C G) hGC_geom Y
  let vR := geometricPushforwardPostcomposition G hG_geom Y ⊗ₘ
    𝟙 (geometricMorphisms Y (presheaves C) : SSet.{u + 1})
  have hb : SSet.categoricalEquivalences b :=
    categoricalEquivalences_limitProductComparison_presheaves hD hd₀ hY pZ hℓPD hev_geom
  -- The two composites to `P(D)` are right adjoint to the same functor.
  have hHom1 : AreHomotopic (ℓ ≫ G) (presheavesWithPostcomp C G ≫ ℓPD) := by
    have h1 : IsQuasicategoryLeftAdjoint (L ≫ diagonalFunctor C' X) (ℓ ≫ G) :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ hLG hℓAdj
    have h2 : IsQuasicategoryLeftAdjoint (diagonalFunctor C' (presheaves D) ≫ (ihom C').map L)
        (presheavesWithPostcomp C G ≫ ℓPD) :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ hℓPDAdj
        (FilteredDiagonalBaseChange.isQuasicategoryLeftAdjoint_ihom_map hLG C')
    rw [diagonalFunctor_naturality] at h2
    exact h1.areHomotopic_rightAdjoint h2
  have hℓG : IsGeometricPushforward (ℓ ≫ G) := by
    obtain ⟨a, ha, ha'⟩ := hℓ
    exact ⟨L ≫ a, isQuasicategoryLeftAdjoint_comp _ _ _ _ hLG ha, hL.comp ha'⟩
  have hGℓ : IsGeometricPushforward (presheavesWithPostcomp C G ≫ ℓPD) := by
    obtain ⟨a, ha, ha'⟩ := hℓPD
    obtain ⟨c, hc, hc'⟩ := hGC_geom
    exact ⟨a ≫ c, isQuasicategoryLeftAdjoint_comp _ _ _ _ ha hc, ha'.comp hc'⟩
  have hSq : AreHomotopic (t ≫ vR) (vL ≫ b) := by
    have e1 : t ≫ vR = lift (geometricPushforwardPostcomposition (ℓ ≫ G) hℓG Y)
        (geometricPushforwardPostcomposition (presheavesPostcomp C (G ≫ evD))
          (isGeometricPushforward_presheavesPostcomp C hpR') Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [t, vR, limitProductComparison]
        rw [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
        exact SheafToposProducts.geometricPushforwardPostcomposition_comp hℓ hG_geom hℓG
      · dsimp only [t, vR, limitProductComparison]
        rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
    have e2 : vL ≫ b = lift (geometricPushforwardPostcomposition
          (presheavesWithPostcomp C G ≫ ℓPD) hGℓ Y)
        (geometricPushforwardPostcomposition (presheavesPostcomp C (G ≫ evD))
          (isGeometricPushforward_presheavesPostcomp C hpR') Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · dsimp only [b, vL, limitProductComparison]
        rw [Category.assoc, lift_fst, lift_fst]
        exact SheafToposProducts.geometricPushforwardPostcomposition_comp hGC_geom hℓPD hGℓ
      · dsimp only [b, vL, limitProductComparison]
        rw [Category.assoc, lift_snd, lift_snd]
        have hc : presheavesWithPostcomp C G ≫ presheavesPostcomp C evD =
            presheavesPostcomp C (G ≫ evD) := ((ihom C').map_comp G evD).symm
        have h' : IsGeometricPushforward (presheavesWithPostcomp C G ≫ presheavesPostcomp C evD) :=
          hc ▸ isGeometricPushforward_presheavesPostcomp C hpR'
        exact (SheafToposProducts.geometricPushforwardPostcomposition_comp hGC_geom _ h').trans
          (geometricPushforwardPostcomposition_congr hc h' _)
    rw [e1, e2]
    exact AreHomotopic.lift (areHomotopic_geometricPushforwardPostcomposition _ _ hHom1)
      (AreHomotopic.refl _)
  have hvL_ff : SimplicialMap.IsFullyFaithful vL :=
    isFullyFaithful_geometricPushforwardPostcomposition hGC_geom
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hG)
  have hvR_ff : SimplicialMap.IsFullyFaithful vR :=
    isFullyFaithful_tensorHom (isFullyFaithful_geometricPushforwardPostcomposition hG_geom hG)
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso (𝟙 _))).1
  have ⟨hb_ff, hb_ess⟩ := isFullyFaithful_and_essSurj_of_categoricalEquivalences hb
  have ht_ff : SimplicialMap.IsFullyFaithful t :=
    isFullyFaithful_of_comp_right hvR_ff
      (isFullyFaithful_of_areHomotopic hSq.symm (SimplicialMap.IsFullyFaithful.comp hvL_ff hb_ff))
  have ht_ess : (mapHomotopyCategory t).EssSurj := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨q₀, ⟨iq⟩⟩ := hb_ess.mem_essImage ((mapHomotopyCategory vR).obj z)
    let qV := HomotopyCategory.objEquiv q₀
    obtain ⟨qL, hqAdj, hqL⟩ := (mem_geometricMorphisms_vertex qV.val).1 qV.property
    have hEssLeg := essImage_leg_of_comparison_iso hPD hℓPD hev_geom hG_geom iq
    have hEssAll := mem_essImage_eval_of_pushforward_essImage pZ hLG hG hqAdj hqL hEssLeg
    obtain ⟨q'R, hq'R_geom, hq'Hom⟩ :=
      exists_factorization_of_essImage hX.admitsFiniteColimits_op hLG hG hqAdj hqL hEssAll
    obtain ⟨ivL⟩ := iso_geometricPushforwardPostcomposition_of_areHomotopic hGC_geom hq'R_geom hq'Hom
    let a := geometricPushforwardVertex q'R hq'R_geom
    obtain ⟨i0⟩ := AreHomotopic.iso_app_zero hSq a
    obtain ⟨hvR_ord⟩ := hvR_ff.ordinary
    have i0' : (mapHomotopyCategory vR).obj ((mapHomotopyCategory t).obj (HomotopyCategory.mk a)) ≅
        (mapHomotopyCategory b).obj ((mapHomotopyCategory vL).obj (HomotopyCategory.mk a)) := i0
    exact ⟨HomotopyCategory.mk a,
      ⟨hvR_ord.preimageIso (i0' ≪≫ (mapHomotopyCategory b).mapIso ivL ≪≫ iq)⟩⟩
  rw [categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
  exact ⟨ht_ess,
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap t).1 ht_ff⟩

/-- **Product comparison for an arbitrary small index (generalizing HTT Lemma 7.3.3.8).**
Let `C` be a small ∞-category (no finite limits are assumed), let `X` and `Y` be ∞-topoi, let
`p_* : X ⟶ S` be a geometric morphism, and let `ℓ : P(C; X) ⟶ X` be right adjoint to the
constant-diagram functor (a limit functor). Then composition with `ℓ` and with
`P_* : P(C; X) ⟶ P(C)` is a categorical equivalence
`Fun_*(Y, P(C; X)) ⟶ Fun_*(Y, X) × Fun_*(Y, P(C))`. When `C` has a final object `1_C`, evaluation
at `1_C` is such an `ℓ` and this is HTT Lemma 7.3.3.8. -/
theorem categoricalEquivalences_limitProductComparison
    {C : SSet.{u}} [C.Quasicategory]
    {X Y : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {ℓ : presheavesWith.{u + 1, u} X C ⟶ X} (hℓ : IsGeometricPushforward ℓ)
    (hℓAdj : IsQuasicategoryLeftAdjoint
      (diagonalFunctor ((SSet.uliftFunctor.{u + 1, u}).obj C.op) X) ℓ)
    {pR : X ⟶ spaces.{u}} (hpR : IsGeometricPushforward pR) :
    SSet.categoricalEquivalences (limitProductComparison C hX hℓ hpR Y) := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  let : (geometricMorphisms Y (presheavesWith.{u + 1, u} X C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y X : SSet.{u + 1}).Quasicategory := geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Y (presheaves C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Y X : SSet.{u + 1}) ⊗
      (geometricMorphisms Y (presheaves C) : SSet.{u + 1})).Quasicategory :=
    SSet.quasicategory_of_innerFibration (snd _ _)
  obtain ⟨_, hUniv, hDisj, hEff⟩ := SiteSheafUniversalProperty.giraud hX
  have hPres : IsPresentableQuasicategory.{u, u + 1} X := hX.isPresentableQuasicategory
  obtain ⟨⟨D, hD_qcat, hD, L₀, G₀, hAdj₀, hG₀, hL₀, _⟩, _⟩ :=
    exists_finiteLimitPresheafLocalization_of_isPresentableQuasicategory hPres hUniv hDisj hEff
  let : D.Quasicategory := hD_qcat
  let eD : PresheafAmbient.presheaves.{u, 0} D ≅ presheaves D :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (fun _ ↦ rfl)
  let : (PresheafAmbient.presheaves.{u, 0} D).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let L : presheaves D ⟶ X := eD.inv ≫ L₀
  let G : X ⟶ presheaves D := G₀ ≫ eD.hom
  have hLG : IsQuasicategoryLeftAdjoint L G := by
    have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso eD.symm) hAdj₀
    simpa only [L, G, Iso.symm_hom, Iso.symm_inv] using h
  have hG : SimplicialMap.IsFullyFaithful G :=
    SimplicialMap.IsFullyFaithful.comp hG₀
      (isFullyFaithful_and_essSurj_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso eD.hom)).1
  have hL : IsLeftExact L := (isLeftExact_of_isIso eD.inv).comp hL₀
  obtain ⟨d₀, hd₀⟩ := exists_isFinal_of_admitsFiniteColimits_op hD
  let pR' : X ⟶ spaces.{u} := G ≫ evalAtFinal D d₀ spaces.{u}
  have hev_geom : IsGeometricPushforward (evalAtFinal D d₀ spaces.{u}) :=
    isGeometricPushforward_evalAtFinal D hd₀ isInfinityTopos_spaces.{u}.admitsFiniteColimits_op
  have hpR' : IsGeometricPushforward pR' := by
    obtain ⟨gL, hgAdj, hgLex⟩ := hev_geom
    exact ⟨gL ≫ L, isQuasicategoryLeftAdjoint_comp _ _ _ _ hgAdj hLG, hgLex.comp hL⟩
  have hpHom : AreHomotopic pR pR' := by
    obtain ⟨pL, hpAdj, hpLex⟩ := hpR
    obtain ⟨pL', hpAdj', hpLex'⟩ := hpR'
    exact areHomotopic_pushforward_to_spaces
      ⟨hX, isInfinityTopos_spaces.{u}, pR, pL, hpAdj, hpLex⟩
      ⟨hX, isInfinityTopos_spaces.{u}, pR', pL', hpAdj', hpLex'⟩
  have hCompHom : AreHomotopic (limitProductComparison C hX hℓ hpR Y)
      (limitProductComparison C hX hℓ hpR' Y) :=
    AreHomotopic.lift (AreHomotopic.refl _)
      (areHomotopic_geometricPushforwardPostcomposition _ _ (areHomotopic_ihom_map _ hpHom))
  rw [categoricalEquivalences_iff_of_areHomotopic hCompHom]
  exact categoricalEquivalences_limitProductComparison_of_localization
    hD hd₀ hX hY hLG hG hL hℓ hℓAdj hpR'

end Comparison

end

end HigherToposTheory.FunctorToposLimitProduct
