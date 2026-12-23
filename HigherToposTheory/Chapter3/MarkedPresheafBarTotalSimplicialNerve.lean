module

public import HigherToposTheory.Chapter3.MarkedPresheafBarTotalNerveRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedBisimplicial
import all HigherToposTheory.Chapter3.OrdinaryCategoryCoproductComparison
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalNerveHomotopy

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D) (x : D)

private theorem overPointEta (A : Over D) : Over.mk A.hom = A := by
  rcases A with ⟨a, ⟨⟩, f⟩
  rfl

private def totalDegreeOverIso (A : Over D) (d : SimplexCategoryᵒᵖ) :
    Cat.of (MarkedBarRelativeCategory A.hom F x d) ≅ totalDegreeFactorization F x d A :=
  totalDegreeFactorizationIso F x d A.hom ≪≫ eqToIso (congrArg (totalDegreeFactorization F x d) (overPointEta A))

private theorem totalDegreeOverIso_mk {A : SmallSimplicialCategory.{u}} (a : A ⟶ D) (d : SimplexCategoryᵒᵖ) :
    totalDegreeOverIso F x (Over.mk a) d = totalDegreeFactorizationIso F x d a := by
  apply Iso.ext
  change (totalDegreeFactorizationIso F x d a).hom ≫ (eqToIso _).hom =
    (totalDegreeFactorizationIso F x d a).hom
  have h : (eqToIso (congrArg (totalDegreeFactorization F x d) (overPointEta (Over.mk a)))).hom =
      𝟙 (totalDegreeFactorization F x d (Over.mk a)) := rfl
  exact (congrArg ((totalDegreeFactorizationIso F x d a).hom ≫ ·) h).trans (Category.comp_id _)

private theorem totalDegreeOverIso_relabel {A B : SmallSimplicialCategory.{u}} (b : B ⟶ D) (p : A ⟶ B)
    (d : SimplexCategoryᵒᵖ) :
    (totalDegreeOverIso F x (Over.mk (p ≫ b)) d).hom ≫
      totalDegreeFactorizationMap F x d (Over.homMk p rfl : Over.mk (p ≫ b) ⟶ Over.mk b) =
    (markedBarRelativeRelabel b F x p d).toCatHom ≫ (totalDegreeOverIso F x (Over.mk b) d).hom := by
  rw [totalDegreeOverIso_mk, totalDegreeOverIso_mk]
  exact totalDegreeFactorizationIso_relabel b p F x d

private def totalDegreeVerticalMap (A : Over D) {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    totalDegreeFactorization F x d A ⟶ totalDegreeFactorization F x e A :=
  (totalDegreeOverIso F x A d).inv ≫ (markedBarRelativeDegreeMap A.hom F x k).toCatHom ≫
    (totalDegreeOverIso F x A e).hom

private theorem totalDegreeVerticalMap_naturalityAux {A B : SmallSimplicialCategory.{u}}
    (a : A ⟶ D) (b : B ⟶ D) (p : A ⟶ B) (w : p ≫ b = a) {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    totalDegreeFactorizationMap F x d (Over.homMk p w : Over.mk a ⟶ Over.mk b) ≫
        totalDegreeVerticalMap F x (Over.mk b) k =
      totalDegreeVerticalMap F x (Over.mk a) k ≫
        totalDegreeFactorizationMap F x e (Over.homMk p w : Over.mk a ⟶ Over.mk b) := by
  subst a
  let ρ : Over.mk (p ≫ b) ⟶ Over.mk b := Over.homMk p rfl
  let t := totalDegreeOverIso F x (Over.mk (p ≫ b)) d
  let t' := totalDegreeOverIso F x (Over.mk (p ≫ b)) e
  let u := totalDegreeOverIso F x (Over.mk b) d
  let u' := totalDegreeOverIso F x (Over.mk b) e
  let s := (markedBarRelativeRelabel b F x p d).toCatHom
  let s' := (markedBarRelativeRelabel b F x p e).toCatHom
  let v := (markedBarRelativeDegreeMap (p ≫ b) F x k).toCatHom
  let v' := (markedBarRelativeDegreeMap b F x k).toCatHom
  let f := totalDegreeFactorizationMap F x d ρ
  let g := totalDegreeFactorizationMap F x e ρ
  have h : t.hom ≫ f = s ≫ u.hom := totalDegreeOverIso_relabel F x b p d
  have h' : t'.hom ≫ g = s' ≫ u'.hom := totalDegreeOverIso_relabel F x b p e
  have hn : s ≫ v' = v ≫ s' := Cat.ext (markedBarRelativeRelabel_vertical b F x p k)
  change f ≫ u.inv ≫ v' ≫ u'.hom = (t.inv ≫ v ≫ t'.hom) ≫ g
  apply (cancel_epi t.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc t.hom f, h, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hn,
    Category.assoc, ← h']

private theorem totalDegreeVerticalMap_naturality {A B : Over D} (p : A ⟶ B)
    {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    totalDegreeFactorizationMap F x d p ≫ totalDegreeVerticalMap F x B k =
      totalDegreeVerticalMap F x A k ≫ totalDegreeFactorizationMap F x e p := by
  rcases A with ⟨A, ⟨⟩, a⟩
  rcases B with ⟨B, ⟨⟩, b⟩
  have h : Over.homMk p.left (Over.w p) = p := Over.homMk_eta p _
  exact h ▸ totalDegreeVerticalMap_naturalityAux F x a b p.left (Over.w p) k

private def relativeTotalCatRows (A : Over D) : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj d := totalDegreeFactorization F x d A
  map k := totalDegreeVerticalMap F x A k
  map_id d := by
    unfold totalDegreeVerticalMap
    have h : (markedBarRelativeDegreeMap A.hom F x (𝟙 d)).toCatHom = 𝟙 _ :=
      Cat.ext (markedBarRelativeDegreeMap_id A.hom F x (d := d))
    rw [h, Category.id_comp, Iso.inv_hom_id]
  map_comp {d e p} k l := by
    unfold totalDegreeVerticalMap
    have h : (markedBarRelativeDegreeMap A.hom F x (k ≫ l)).toCatHom =
        (markedBarRelativeDegreeMap A.hom F x k).toCatHom ≫
          (markedBarRelativeDegreeMap A.hom F x l).toCatHom :=
      Cat.ext (markedBarRelativeDegreeMap_comp A.hom F x k l)
    rw [h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

private def relativeTotalCatRowsMap {A B : Over D} (p : A ⟶ B) :
    relativeTotalCatRows F x A ⟶ relativeTotalCatRows F x B where
  app d := totalDegreeFactorizationMap F x d p
  naturality _ _ k := (totalDegreeVerticalMap_naturality F x p k).symm

/-- The total degreewise relative factorization nerves on the entire
label slice, with the actual vertical operators and relabelings. -/
def relativeTotalNerveDiagram : Over D ⥤ SimplicialObject SSet.{u} where
  obj A := relativeTotalCatRows F x A ⋙ nerveFunctor.{u, u}
  map p := whiskerRight (relativeTotalCatRowsMap F x p) nerveFunctor.{u, u}
  map_id A := by
    apply NatTrans.ext
    funext d
    change nerveFunctor.map (totalDegreeFactorizationMap F x d (𝟙 A)) = 𝟙 _
    have h : totalDegreeFactorizationMap F x d (𝟙 A) = 𝟙 _ := by
      apply catUnion_hom_ext
      intro v
      let K := relativeDegreeFactorizationFunctor F x d v
      have w := catUnionMap_naturality (fun v ↦ (relativeDegreeFactorizationFunctor F x d v).map (𝟙 A)) v
      change _ = K.map (𝟙 A) ≫ _ at w
      rw [K.map_id, Category.id_comp] at w
      exact w.trans (Category.comp_id _).symm
    rw [h, CategoryTheory.Functor.map_id]
  map_comp {A B C} p q := by
    apply NatTrans.ext
    funext d
    change nerveFunctor.map (totalDegreeFactorizationMap F x d (p ≫ q)) =
      nerveFunctor.map (totalDegreeFactorizationMap F x d p) ≫ nerveFunctor.map (totalDegreeFactorizationMap F x d q)
    rw [← Functor.map_comp]
    apply congrArg nerveFunctor.map
    apply catUnion_hom_ext
    intro v
    let K := relativeDegreeFactorizationFunctor F x d v
    have h := catUnionMap_naturality (fun v ↦ (relativeDegreeFactorizationFunctor F x d v).map (p ≫ q)) v
    have h₀ := catUnionMap_naturality (fun v ↦ (relativeDegreeFactorizationFunctor F x d v).map p) v
    have h₁ := catUnionMap_naturality (fun v ↦ (relativeDegreeFactorizationFunctor F x d v).map q) v
    let J (T : Over D) := (catUnionCofan fun w ↦ (relativeDegreeFactorizationFunctor F x d w).obj T).inj v
    change J A ≫ totalDegreeFactorizationMap F x d (p ≫ q) =
      J A ≫ totalDegreeFactorizationMap F x d p ≫ totalDegreeFactorizationMap F x d q
    calc
      _ = K.map (p ≫ q) ≫ J C := h
      _ = K.map p ≫ (K.map q ≫ J C) :=
        (congrArg (· ≫ J C) (K.map_comp p q)).trans (Category.assoc _ _ _)
      _ = K.map p ≫ J B ≫ totalDegreeFactorizationMap F x d q := congrArg (K.map p ≫ ·) h₁.symm
      _ = (K.map p ≫ J B) ≫ totalDegreeFactorizationMap F x d q := (Category.assoc _ _ _).symm
      _ = _ := (congrArg (· ≫ totalDegreeFactorizationMap F x d q) h₀.symm).trans (Category.assoc _ _ _)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
