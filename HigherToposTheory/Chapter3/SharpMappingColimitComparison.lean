module

public import HigherToposTheory.Chapter3.MarkedSliceMappingGluing
public import HigherToposTheory.Chapter3.CartesianTrivialFibrations
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import all HigherToposTheory.Chapter2.UndercategoryFiberLimitHomotopy
import LeanFormalizations.Quasicategories.KanPullbackCospans

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S : SSet.{u}}

/-- The represented sharp mapping simplicial sets with their literal
precomposition maps. -/
def sharpMapOverPrecompFunctor (Y : MarkedSSetOver S) : (MarkedSSetOver S)ᵒᵖ ⥤ SSet.{u} where
  obj X := sharpMapOver X.unop Y
  map f := sharpMapOverPrecomp f.unop Y
  map_id X := sharpMapOverPrecomp_id_aux X.unop Y
  map_comp f g := sharpMapOverPrecomp_comp_aux g.unop f.unop Y

private theorem sharp_mapCocone_family_naturality
    {J : Type v} [Category.{w} J] {F : J ⥤ MarkedSSetOver S} (Y : MarkedSSetOver S)
    (s : Cone (F.op ⋙ sharpMapOverPrecompFunctor Y)) (j k : J) (f : j ⟶ k) :
    sharp.obj s.pt ◁ (F.map f).left ≫
      (sharpMapOverEquiv s.pt (F.obj k) Y (s.π.app (op k))).val =
    (sharpMapOverEquiv s.pt (F.obj j) Y (s.π.app (op j))).val := by
  have h := s.w f.op
  change s.π.app (op k) ≫ sharpMapOverPrecomp (F.map f) Y = s.π.app (op j) at h
  rw [← sharpMapOverEquiv_precomp, h]

private def sharp_mapCocone_families
    {J : Type v} [Category.{w} J] {F : J ⥤ MarkedSSetOver S} (Y : MarkedSSetOver S)
    (s : Cone (F.op ⋙ sharpMapOverPrecompFunctor Y)) :
    Cocone (F ⋙ Over.forget _ ⋙ tensorLeft (sharp.obj s.pt)) where
  pt := Y.left
  ι := {
    app j := (sharpMapOverEquiv s.pt (F.obj j) Y (s.π.app (op j))).val
    naturality j k f := by
      change _ = _ ≫ 𝟙 Y.left
      rw [Category.comp_id]
      exact sharp_mapCocone_family_naturality Y s j k f }

/-- The actual sharp mapping functor sends a colimit of marked slice source
objects to the corresponding limit. -/
def isLimit_sharpMapOverFunctor_of_isColimit
    {J : Type v} [Category.{w} J] {F : J ⥤ MarkedSSetOver S} {c : Cocone F}
    (Y : MarkedSSetOver S) (hc : IsColimit c) :
    IsLimit ((sharpMapOverPrecompFunctor Y).mapCone c.op) := by
  let G := sharpMapOverPrecompFunctor Y
  let c' := G.mapCone c.op
  let hCol (s : Cone (F.op ⋙ G)) :=
    isColimitOfPreserves (Over.forget _ ⋙ tensorLeft (sharp.obj s.pt)) hc
  let desc (s : Cone (F.op ⋙ G)) := (hCol s).desc (sharp_mapCocone_families Y s)
  have hfac (s : Cone (F.op ⋙ G)) (j : J) :
      sharp.obj s.pt ◁ (c.ι.app j).left ≫ desc s =
      (sharpMapOverEquiv s.pt (F.obj j) Y (s.π.app (op j))).val :=
    (hCol s).fac (sharp_mapCocone_families Y s) j
  have hover (s : Cone (F.op ⋙ G)) : desc s ≫ Y.hom = snd _ _ ≫ c.pt.hom := by
    apply (hCol s).hom_ext
    intro j
    change (sharp.obj s.pt ◁ (c.ι.app j).left) ≫ desc s ≫ Y.hom =
      (sharp.obj s.pt ◁ (c.ι.app j).left) ≫ snd _ _ ≫ c.pt.hom
    rw [← Category.assoc, hfac, whiskerLeft_snd_assoc]
    exact ((sharpMapOverEquiv s.pt (F.obj j) Y (s.π.app (op j))).2).trans
      (congrArg (snd (sharp.obj s.pt) (F.obj j).left ≫ ·) (Over.w (c.ι.app j))).symm
  let l (s : Cone (F.op ⋙ G)) :=
    (sharpMapOverEquiv s.pt c.pt Y).symm ⟨desc s, hover s⟩
  have hl (s : Cone (F.op ⋙ G)) :
      (sharpMapOverEquiv s.pt c.pt Y (l s)).val = desc s :=
    congrArg Subtype.val ((sharpMapOverEquiv s.pt c.pt Y).apply_symm_apply _)
  refine { lift := l, fac := ?_, uniq := ?_ }
  · intro s j
    apply (sharpMapOverEquiv s.pt (F.obj j.unop) Y).injective
    apply Subtype.ext
    change (sharpMapOverEquiv s.pt (F.obj j.unop) Y
      (l s ≫ sharpMapOverPrecomp (c.ι.app j.unop) Y)).val = _
    rw [sharpMapOverEquiv_precomp, hl]
    exact hfac s j.unop
  · intro s f hf
    apply (sharpMapOverEquiv s.pt c.pt Y).injective
    apply Subtype.ext
    rw [hl]
    apply (hCol s).hom_ext
    intro j
    change sharp.obj s.pt ◁ (c.ι.app j).left ≫ _ = sharp.obj s.pt ◁ (c.ι.app j).left ≫ _
    have h : f ≫ sharpMapOverPrecomp (c.ι.app j) Y = s.π.app (op j) := hf (op j)
    exact (sharpMapOverEquiv_precomp (c.ι.app j) Y f).symm.trans
      ((congrArg (fun k ↦ (sharpMapOverEquiv s.pt (F.obj j) Y k).val) h).trans (hfac s j).symm)

private theorem sharpMapOverPrecomp_square
    {A B C D : MarkedSSetOver S} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (Y : MarkedSSetOver S) (w : f ≫ i = g ≫ j) :
    sharpMapOverPrecomp i Y ≫ sharpMapOverPrecomp f Y =
      sharpMapOverPrecomp j Y ≫ sharpMapOverPrecomp g Y := by
  rw [← sharpMapOverPrecomp_comp_aux, ← sharpMapOverPrecomp_comp_aux, w]

/-- For two pushouts of marked slice objects with one cofibrant leg in each
span, a comparison that is Cartesian equivalent on the three span objects
is Cartesian equivalent on the pushouts. -/
theorem isCartesianEquivalence_of_markedSlicePushoutComparison
    {A B C X A' B' C' X' : MarkedSSetOver S}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ X} {j : C ⟶ X}
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {i' : B' ⟶ X'} {j' : C' ⟶ X'}
    (p : IsPushout f g i j) (p' : IsPushout f' g' i' j')
    (hf : cofibrationsOver S f) (hf' : cofibrationsOver S f')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : X ⟶ X')
    (wf : f ≫ b = a ≫ f') (wg : g ≫ c = a ≫ g')
    (wi : i ≫ d = b ≫ i') (wj : j ≫ d = c ≫ j')
    (ha : IsCartesianEquivalence a) (hb : IsCartesianEquivalence b) (hc : IsCartesianEquivalence c) :
    IsCartesianEquivalence d := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro Z q hq
  let Y := MarkedSSetOver.mk (natural q hq) q
  let H (P : MarkedSSetOver S) : SSet.{u} := sharpMapOver P Y
  have kan (P : MarkedSSetOver S) : (H P).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural P hq).1
  let := kan A
  let := kan B
  let := kan C
  let := kan X
  let := kan A'
  let := kan B'
  let := kan C'
  let := kan X'
  let r := sharpMapOverPrecomp f Y
  let s := sharpMapOverPrecomp g Y
  let r' := sharpMapOverPrecomp f' Y
  let s' := sharpMapOverPrecomp g' Y
  have : Fibration r := fibration_sharpMapOverPrecomp_natural f hf hq
  have : Fibration r' := fibration_sharpMapOverPrecomp_natural f' hf' hq
  let m := pullback.map r' s' r s (sharpMapOverPrecomp b Y) (sharpMapOverPrecomp c Y)
    (sharpMapOverPrecomp a Y) (sharpMapOverPrecomp_square Y wf).symm
      (sharpMapOverPrecomp_square Y wg).symm
  have hm : HasSimplicialHomotopyInverse m :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans _ _ _
      (sharpMapOverPrecomp_square Y wg) (sharpMapOverPrecomp_square Y wf)
      ((isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 hc q hq)
      ((isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 hb q hq)
      ((isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 ha q hq)
  let e := (isPullback_sharpMapOverPrecomp_of_isPushout p Y).isoPullback
  let e' := (isPullback_sharpMapOverPrecomp_of_isPushout p' Y).isoPullback
  have w : sharpMapOverPrecomp d Y ≫ e.hom = e'.hom ≫ m := by
    apply pullback.hom_ext
    · simpa [e, e', m, r, r', s, s'] using sharpMapOverPrecomp_square Y wi
    · simpa [e, e', m, r, r', s, s'] using sharpMapOverPrecomp_square Y wj
  let : Fibration (pullback.snd r s) := kanFibration_pullback_snd r s
  let : Fibration (pullback.snd r' s') := kanFibration_pullback_snd r' s'
  let : (pullback r s).KanComplex := isFibrant_of_fibration (pullback.snd r s)
  let : (pullback r' s').KanComplex := isFibrant_of_fibration (pullback.snd r' s')
  exact hasSimplicialHomotopyInverse_of_iso_square m (sharpMapOverPrecomp d Y) e'.inv e.inv
    (by rw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]) hm


private def sharpMapOverNatTrans
    {J : Type v} [Category.{w} J] {F G : J ⥤ MarkedSSetOver S} (a : F ⟶ G)
    (Y : MarkedSSetOver S) :
    G.op ⋙ sharpMapOverPrecompFunctor Y ⟶ F.op ⋙ sharpMapOverPrecompFunctor Y :=
  Functor.whiskerRight (NatTrans.op a) (sharpMapOverPrecompFunctor Y)

private theorem sharpMapOverNatTrans_naturality
    {J : Type v} [Category.{w} J] {F G : J ⥤ MarkedSSetOver S} (a : F ⟶ G)
    {c : Cocone F} {d : Cocone G} (k : c.pt ⟶ d.pt)
    (hk : ∀ j, c.ι.app j ≫ k = a.app j ≫ d.ι.app j) (Y : MarkedSSetOver S) (j : Jᵒᵖ) :
    sharpMapOverPrecomp k Y ≫ ((sharpMapOverPrecompFunctor Y).mapCone c.op).π.app j =
      ((sharpMapOverPrecompFunctor Y).mapCone d.op).π.app j ≫ (sharpMapOverNatTrans a Y).app j :=
  sharpMapOverPrecomp_square Y (hk j.unop)

/-- A comparison between countable colimits of marked slice objects built
along cofibrations is a Cartesian equivalence if every stage is. -/
theorem isCartesianEquivalence_of_markedSliceNatColimitComparison
    {F G : ℕ ⥤ MarkedSSetOver S} (a : F ⟶ G) {c : Cocone F} {d : Cocone G}
    (hc : IsColimit c) (hd : IsColimit d) (k : c.pt ⟶ d.pt)
    (hk : ∀ j, c.ι.app j ≫ k = a.app j ≫ d.ι.app j)
    (hF : ∀ n : ℕ, cofibrationsOver S (F.map (homOfLE (Nat.le_add_right n 1))))
    (hG : ∀ n : ℕ, cofibrationsOver S (G.map (homOfLE (Nat.le_add_right n 1))))
    (ha : ∀ n, IsCartesianEquivalence (a.app n)) : IsCartesianEquivalence k := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro Z q hq
  let Y := MarkedSSetOver.mk (natural q hq) q
  let C := (sharpMapOverPrecompFunctor Y).mapCone c.op
  let D := (sharpMapOverPrecompFunctor Y).mapCone d.op
  have kan (P : MarkedSSetOver S) : (sharpMapOver P Y : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver_natural P hq).1
  have : C.pt.KanComplex := kan c.pt
  have : D.pt.KanComplex := kan d.pt
  let L := sharpMapOverNatTrans a Y
  have hh : HasSimplicialHomotopyInverse (limMap L) :=
    hasSimplicialHomotopyInverse_limMap_of_kanTowers L
      (fun n ↦ kan (G.obj n)) (fun n ↦ kan (F.obj n))
      (fun n ↦ fibration_sharpMapOverPrecomp_natural _ (hG n) hq)
      (fun n ↦ fibration_sharpMapOverPrecomp_natural _ (hF n) hq)
      (fun n ↦ (isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 (ha n) q hq)
  exact hasSimplicialHomotopyInverse_of_coneCompare
    (isLimit_sharpMapOverFunctor_of_isColimit Y hd)
    (isLimit_sharpMapOverFunctor_of_isColimit Y hc) L
    (sharpMapOverPrecomp k Y) (sharpMapOverNatTrans_naturality a k hk Y) hh

/-- A comparison of coproducts of marked slice objects is a Cartesian
equivalence if each of its summand comparisons is. -/
theorem isCartesianEquivalence_of_markedSliceDiscreteColimitComparison
    {J : Type v} {F G : Discrete J ⥤ MarkedSSetOver S} (a : F ⟶ G)
    {c : Cocone F} {d : Cocone G} (hc : IsColimit c) (hd : IsColimit d) (k : c.pt ⟶ d.pt)
    (hk : ∀ j, c.ι.app j ≫ k = a.app j ≫ d.ι.app j)
    (ha : ∀ j, IsCartesianEquivalence (a.app j)) : IsCartesianEquivalence k := by
  apply (isCartesianEquivalence_iff_sharpMapOverPrecomp _).2
  intro Z q hq
  let Y := MarkedSSetOver.mk (natural q hq) q
  exact hasSimplicialHomotopyInverse_of_discreteLimitComparison
    (isLimit_sharpMapOverFunctor_of_isColimit Y hd)
    (isLimit_sharpMapOverFunctor_of_isColimit Y hc)
    (sharpMapOverNatTrans a Y) (sharpMapOverPrecomp k Y)
    (sharpMapOverNatTrans_naturality a k hk Y)
    (fun j ↦ (isCartesianEquivalence_iff_sharpMapOverPrecomp _).1 (ha j.unop) q hq)


end

end HigherToposTheory.MarkedSSet
