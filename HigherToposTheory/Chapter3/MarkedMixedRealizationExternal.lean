module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationAdjunction
public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
import all HigherToposTheory.Chapter3.MarkedMixedRealizationAdjunction

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

open LeanFormalizations.CompleteSegalSpaces

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P : SSet.{u} ⥤ MarkedSSet.{u}}
variable (P)
private abbrev standardWeight := stdSimplex ⋙ P
variable {P}

private abbrev box (K A : SSet.{u}) :=
  (simplicialSpaceExternalProduct.obj K).obj A

private abbrev boxMap {K L A B : SSet.{u}} (k : K ⟶ L) (a : A ⟶ B) : box K A ⟶ box L B :=
  (simplicialSpaceExternalProduct.map k).app A ≫ (simplicialSpaceExternalProduct.obj L).map a

variable {K A : SSet.{u}} {Z : MarkedSSet.{u}}

private def weightedTensorSection (f : P.obj K ⊗ sharp.obj A ⟶ Z) (q : SimplexCategory)
    (k : K.obj (op q)) : A ⟶ (ihom (P.obj (stdSimplex.obj q)) ⋙ markedCoreFunctor).obj Z :=
  (weightedSharpAdjunction (P.obj (stdSimplex.obj q))).homEquiv A Z
    (P.map (SSet.yonedaEquiv.symm k) ▷ sharp.obj A ≫ f)

private def weightedTensorChart (f : P.obj K ⊗ sharp.obj A ⟶ Z) (q : SimplexCategory) :
    (box K A).obj (op q) ⟶ (ihom (P.obj (stdSimplex.obj q)) ⋙ markedCoreFunctor).obj Z where
  app d := ↾fun (k, a) ↦ (weightedTensorSection f q k).app d a
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨k, x⟩
    let t := weightedTensorSection f q k
    change t.app e (A.map a x) = ((ihom (P.obj (stdSimplex.obj q)) ⋙ markedCoreFunctor).obj Z).map a (t.app d x)
    exact ConcreteCategory.congr_hom (t.naturality a) x

private def fromWeightedTensor (f : P.obj K ⊗ sharp.obj A ⟶ Z) :
    box K A ⟶ (mixedMarkedMatching (standardWeight P)).obj Z where
  app q := weightedTensorChart f q.unop
  naturality q r k := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, a⟩
    let u := P.map (SSet.yonedaEquiv.symm v)
    let w := P.map (stdSimplex.map k.unop)
    let adj := weightedSharpAdjunction (P.obj (stdSimplex.obj r.unop))
    let adj' := weightedSharpAdjunction (P.obj (stdSimplex.obj q.unop))
    have hh : P.map (SSet.yonedaEquiv.symm (K.map k v)) = w ≫ u := by
      change P.map (SSet.yonedaEquiv.symm (K.map k.unop.op v)) = _
      rw [← SSet.yonedaEquiv_symm_naturality_left, Functor.map_comp]
    have h : adj.homEquiv A Z (P.map (SSet.yonedaEquiv.symm (K.map k v)) ▷ sharp.obj A ≫ f) =
        adj'.homEquiv A Z (u ▷ sharp.obj A ≫ f) ≫
          markedCoreFunctor.map ((MonoidalClosed.pre w).app Z) := by
      rw [hh, comp_whiskerRight, Category.assoc]
      exact weightedSharpAdjunction_pre w _
    change (weightedTensorSection f r.unop (K.map k v)).app d a =
      (markedCoreFunctor.map ((MonoidalClosed.pre w).app Z)).app d
        ((weightedTensorSection f q.unop v).app d a)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) a

private def boxSection (h : box K A ⟶ (mixedMarkedMatching (standardWeight P)).obj Z)
    (q : SimplexCategory) (k : K.obj (op q)) :
    A ⟶ (ihom (P.obj (stdSimplex.obj q)) ⋙ markedCoreFunctor).obj Z where
  app d := ↾fun a ↦ (h.app (op q)).app d (k, a)
  naturality d e j := by
    apply ConcreteCategory.hom_ext
    intro a
    let ka : ((box K A).obj (op q)).obj d := (k, a)
    exact ConcreteCategory.congr_hom ((h.app (op q)).naturality j) ka

private theorem boxSection_naturality (h : box K A ⟶ (mixedMarkedMatching (standardWeight P)).obj Z)
    {q r : SimplexCategory} (j : q ⟶ r) (k : K.obj (op r)) :
    boxSection h q (K.map j.op k) = boxSection h r k ≫
      markedCoreFunctor.map ((MonoidalClosed.pre (P.map (stdSimplex.map j))).app Z) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  let ka : ((box K A).obj (op r)).obj d := (k, a)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h.naturality j.op) d) ka

variable {Q : MarkedSSet.{u} ⥤ SSet.{u}} (adj : P ⊣ Q)

private def fixedSharpAdjunction (A : SSet.{u}) :
    P ⋙ tensorRight (sharp.obj A) ⊣ ihom (sharp.obj A) ⋙ Q :=
  adj.comp ((ihom.adjunction (sharp.obj A)).ofNatIsoLeft (tensorLeftIsoTensorRight _))

private def externalClassifyingMap (h : box K A ⟶ (mixedMarkedMatching (standardWeight P)).obj Z) :
    K ⟶ (ihom (sharp.obj A) ⋙ Q).obj Z where
  app q := ↾fun k ↦ SSet.yonedaEquiv
    ((fixedSharpAdjunction adj A).homEquiv (stdSimplex.obj q.unop) Z
      (((weightedSharpAdjunction (P.obj (stdSimplex.obj q.unop))).homEquiv A Z).symm
        (boxSection h q.unop k)))
  naturality q r j := by
    apply ConcreteCategory.hom_ext
    intro k
    let a := fixedSharpAdjunction adj A
    let b := weightedSharpAdjunction (P.obj (stdSimplex.obj r.unop))
    let c := weightedSharpAdjunction (P.obj (stdSimplex.obj q.unop))
    let w := P.map (stdSimplex.map j.unop)
    let g := (c.homEquiv A Z).symm (boxSection h q.unop k)
    change SSet.yonedaEquiv (a.homEquiv _ _ ((b.homEquiv A Z).symm (boxSection h r.unop (K.map j k)))) =
      ((ihom (sharp.obj A) ⋙ Q).obj Z).map j (SSet.yonedaEquiv (a.homEquiv _ _ g))
    have hbox := boxSection_naturality h j.unop k
    change boxSection h r.unop (K.map j k) =
      boxSection h q.unop k ≫ markedCoreFunctor.map ((MonoidalClosed.pre w).app Z) at hbox
    have h₁ : (b.homEquiv A Z).symm (boxSection h r.unop (K.map j k)) = w ▷ sharp.obj A ≫ g := by
      apply (b.homEquiv A Z).injective
      rw [Equiv.apply_symm_apply, weightedSharpAdjunction_pre]
      change _ = c.homEquiv _ _ ((c.homEquiv _ _).symm (boxSection h q.unop k)) ≫ _
      rw [Equiv.apply_symm_apply]
      exact hbox
    rw [h₁]
    have h₂ := Adjunction.homEquiv_naturality_left a (stdSimplex.map j.unop) g
    change a.homEquiv _ _ (w ▷ sharp.obj A ≫ g) =
      stdSimplex.map j.unop ≫ a.homEquiv _ _ g at h₂
    rw [h₂]
    exact (SSet.yonedaEquiv_naturality j.unop _).symm

private def toWeightedTensor (h : box K A ⟶ (mixedMarkedMatching (standardWeight P)).obj Z) :
    P.obj K ⊗ sharp.obj A ⟶ Z :=
  ((fixedSharpAdjunction adj A).homEquiv K Z).symm (externalClassifyingMap adj h)

private theorem toWeightedTensor_restrict (h : box K A ⟶ (mixedMarkedMatching (standardWeight P)).obj Z)
    (q : SimplexCategory) (k : K.obj (op q)) :
    P.map (SSet.yonedaEquiv.symm k) ▷ sharp.obj A ≫ toWeightedTensor adj h =
      ((weightedSharpAdjunction (P.obj (stdSimplex.obj q))).homEquiv A Z).symm
        (boxSection h q k) := by
  let a := fixedSharpAdjunction adj A
  let b := weightedSharpAdjunction (P.obj (stdSimplex.obj q))
  let m := externalClassifyingMap adj h
  apply (a.homEquiv _ Z).injective
  change a.homEquiv _ _ ((P ⋙ tensorRight (sharp.obj A)).map (SSet.yonedaEquiv.symm k) ≫
    (a.homEquiv _ _).symm m) = _
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (a.homEquiv _ _ ((b.homEquiv _ _).symm
    (boxSection h q k)))) = _
  rw [Equiv.symm_apply_apply]

private theorem boxSection_fromWeightedTensor (f : P.obj K ⊗ sharp.obj A ⟶ Z)
    (q : SimplexCategory) (k : K.obj (op q)) :
    boxSection (fromWeightedTensor f) q k =
      (weightedSharpAdjunction (P.obj (stdSimplex.obj q))).homEquiv A Z
        (P.map (SSet.yonedaEquiv.symm k) ▷ sharp.obj A ≫ f) := by
  rfl

private def weightedTensorBoxEquiv :
    (P.obj K ⊗ sharp.obj A ⟶ Z) ≃ (box K A ⟶ (mixedMarkedMatching (standardWeight P)).obj Z) where
  toFun := fromWeightedTensor
  invFun := toWeightedTensor adj
  left_inv f := by
    let e := (fixedSharpAdjunction adj A).homEquiv K Z
    apply e.injective
    change e (e.symm (externalClassifyingMap adj (fromWeightedTensor f))) = e f
    rw [Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro k
    change SSet.yonedaEquiv ((fixedSharpAdjunction adj A).homEquiv (stdSimplex.obj d.unop) Z
      (((weightedSharpAdjunction (P.obj (stdSimplex.obj d.unop))).homEquiv A Z).symm
        (boxSection (fromWeightedTensor f) d.unop k))) = (e f).app d k
    rw [boxSection_fromWeightedTensor, Equiv.symm_apply_apply]
    have hh := Adjunction.homEquiv_naturality_left (fixedSharpAdjunction adj A) (SSet.yonedaEquiv.symm k) f
    change (fixedSharpAdjunction adj A).homEquiv _ _ (P.map (SSet.yonedaEquiv.symm k) ▷ sharp.obj A ≫ f) =
      SSet.yonedaEquiv.symm k ≫ e f at hh
    rw [hh, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  right_inv g := by
    apply NatTrans.ext
    funext q
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨k, a⟩
    change ((weightedSharpAdjunction (P.obj (stdSimplex.obj q.unop))).homEquiv A Z
      (P.map (SSet.yonedaEquiv.symm k) ▷ sharp.obj A ≫ toWeightedTensor adj g)).app d a = _
    rw [toWeightedTensor_restrict, Equiv.apply_symm_apply]
    rfl

private theorem fromWeightedTensor_postcompose {Y : MarkedSSet.{u}}
    (f : P.obj K ⊗ sharp.obj A ⟶ Z) (g : Z ⟶ Y) :
    fromWeightedTensor (f ≫ g) =
      fromWeightedTensor f ≫ (mixedMarkedMatching (standardWeight P)).map g := by
  apply NatTrans.ext
  funext q
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, a⟩
  let t := weightedSharpAdjunction (P.obj (stdSimplex.obj q.unop))
  have h := Adjunction.homEquiv_naturality_right t (P.map (SSet.yonedaEquiv.symm k) ▷ sharp.obj A ≫ f) g
  rw [Category.assoc] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) a

private theorem fromWeightedTensor_precompose {L B : SSet.{u}}
    (f : P.obj L ⊗ sharp.obj B ⟶ Z) (k : K ⟶ L) (a : A ⟶ B) :
    boxMap k a ≫ fromWeightedTensor f =
      fromWeightedTensor ((P.map k ⊗ₘ sharp.map a) ≫ f) := by
  apply NatTrans.ext
  funext q
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨v, b⟩
  let t := weightedSharpAdjunction (P.obj (stdSimplex.obj q.unop))
  let m := P.map (SSet.yonedaEquiv.symm v)
  let m' := P.map (SSet.yonedaEquiv.symm (k.app q v))
  have hm : m' = m ≫ P.map k := by
    change P.map (SSet.yonedaEquiv.symm (k.app q v)) = _
    rw [← SSet.yonedaEquiv_symm_comp, Functor.map_comp]
  have h := Adjunction.homEquiv_naturality_left t a (m' ▷ sharp.obj B ≫ f)
  change t.homEquiv _ _ ((P.obj (stdSimplex.obj q.unop) ◁ sharp.map a) ≫ m' ▷ sharp.obj B ≫ f) =
    a ≫ t.homEquiv _ _ (m' ▷ sharp.obj B ≫ f) at h
  have h' : (P.obj (stdSimplex.obj q.unop) ◁ sharp.map a) ≫ m' ▷ sharp.obj B ≫ f =
      m ▷ sharp.obj A ≫ (P.map k ⊗ₘ sharp.map a) ≫ f := by
    rw [hm, comp_whiskerRight]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, tensorHom_def]
    rw [Category.assoc, whisker_exchange_assoc (P.map k) (sharp.map a)]
  rw [h'] at h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h d) b).symm

private def mixedBoxHom (P : SSet.{u} ⥤ MarkedSSet.{u}) (K A : SSet.{u}) :
    (mixedMarkedRealization (standardWeight P)).obj (box K A) ⟶ P.obj K ⊗ sharp.obj A :=
  ((mixedMarkedRealizationAdjunction (standardWeight P)).homEquiv _ _).symm (fromWeightedTensor (𝟙 _))

private theorem mixedBoxHom_composition (f : P.obj K ⊗ sharp.obj A ⟶ Z) :
    (mixedMarkedRealizationAdjunction (standardWeight P)).homEquiv (box K A) Z
      (mixedBoxHom P K A ≫ f) = fromWeightedTensor f := by
  rw [Adjunction.homEquiv_naturality_right, mixedBoxHom, Equiv.apply_symm_apply, ← fromWeightedTensor_postcompose,
    Category.id_comp]

/-- The original coend realizes an exterior product as the marked
weight tensored with the sharply marked row parameter. -/
def mixedMarkedRealizationBoxIso (adj : P ⊣ Q) (K A : SSet.{u}) :
    (mixedMarkedRealization (stdSimplex ⋙ P)).obj ((simplicialSpaceExternalProduct.obj K).obj A) ≅
      P.obj K ⊗ sharp.obj A := by
  let L := mixedMarkedRealization (standardWeight P)
  let e := mixedMarkedRealizationAdjunction (standardWeight P)
  let V := L.obj (box K A)
  let h := mixedBoxHom P K A
  let g := (weightedTensorBoxEquiv adj).symm (e.homEquiv (box K A) V (𝟙 V))
  have hg : fromWeightedTensor g = e.homEquiv _ _ (𝟙 V) :=
    Equiv.apply_symm_apply (weightedTensorBoxEquiv adj) _
  have hL : h ≫ g = 𝟙 V := (e.homEquiv _ _).injective ((mixedBoxHom_composition g).trans hg)
  refine ⟨h, g, hL, ?_⟩
  apply (weightedTensorBoxEquiv adj).injective
  change fromWeightedTensor (g ≫ h) = fromWeightedTensor (𝟙 _)
  rw [fromWeightedTensor_postcompose, hg, ← Adjunction.homEquiv_naturality_right,
    Category.id_comp]
  exact Equiv.apply_symm_apply (e.homEquiv _ _) _

/-- The exterior-product comparison commutes with both parameter maps. -/
theorem mixedMarkedRealizationBoxIso_naturality (adj : P ⊣ Q)
    {L B : SSet.{u}} (k : K ⟶ L) (a : A ⟶ B) :
    (mixedMarkedRealization (stdSimplex ⋙ P)).map
        ((simplicialSpaceExternalProduct.map k).app A ≫ (simplicialSpaceExternalProduct.obj L).map a) ≫
      (mixedMarkedRealizationBoxIso adj L B).hom =
        (mixedMarkedRealizationBoxIso adj K A).hom ≫ (P.map k ⊗ₘ sharp.map a) := by
  let e := mixedMarkedRealizationAdjunction (standardWeight P)
  change (mixedMarkedRealization (standardWeight P)).map (boxMap k a) ≫ mixedBoxHom P L B =
    mixedBoxHom P K A ≫ (P.map k ⊗ₘ sharp.map a)
  apply (e.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, mixedBoxHom_composition]
  change boxMap k a ≫ e.homEquiv _ _
    ((e.homEquiv _ _).symm (fromWeightedTensor (𝟙 _))) = _
  rw [Equiv.apply_symm_apply, fromWeightedTensor_precompose, Category.comp_id]

end

end HigherToposTheory.MarkedSSet
