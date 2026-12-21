module

public import HigherToposTheory.Chapter3.EnrichedModel.TotalTests

@[expose] public section

open CategoryTheory Limits ConcreteCategory

universe w u v s t

namespace HigherToposTheory.EnrichedModel

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {C : Type u} [Category.{v} C] {C' : Type s} [Category.{t} C']
  {B : C ⥤ Type w} {B' : C' ⥤ Type w} {F : C ⥤ C'}
  (τ : B ⟶ F ⋙ B')

def elementTransform : B.Elements ⥤ B'.Elements where
  obj x := B'.elementsMk (F.obj x.obj) (τ.app x.obj x.val)
  map f := Functor.Elements.homMk (F.map f.hom) (by
    exact (congr_hom (τ.naturality f.hom) _).symm.trans
      (congrArg (τ.app _) f.map_val))
  map_id x := Functor.Elements.hom_ext (F.map_id x.obj)
  map_comp f g := Functor.Elements.hom_ext (F.map_comp f.hom g.hom)

variable {J : Type w} [SmallCategory J] {D : J ⥤ C}
  (c : Cocone D) {j : J} (b : B.obj (D.obj j))

theorem stageEq (k : Under j) :
    (elementTransform τ).obj ((pointedTail b).obj k) =
      (pointedTail (B := B') (D := D ⋙ F) (τ.app (D.obj j) b)).obj k := by
  refine Functor.Elements.ext _ _ rfl ?_
  change B'.map (𝟙 _) (τ.app (D.obj k.right) (B.map (D.map k.hom) b)) =
    B'.map (F.map (D.map k.hom)) (τ.app (D.obj j) b)
  rw [B'.map_id]
  exact congr_hom (τ.naturality (D.map k.hom)) b

theorem pointEq :
    (elementTransform τ).obj (pointedTailCocone c b).pt =
      (pointedTailCocone (B := B') (F.mapCocone c) (τ.app (D.obj j) b)).pt := by
  refine Functor.Elements.ext _ _ rfl ?_
  change B'.map (𝟙 _) (τ.app c.pt (B.map (c.ι.app j) b)) =
    B'.map (F.map (c.ι.app j)) (τ.app (D.obj j) b)
  rw [B'.map_id]
  exact congr_hom (τ.naturality (c.ι.app j)) b

theorem elementEq_hom {A : Type*} [Category* A] {B : A ⥤ Type w}
    {x y : B.Elements} (h : x = y) (e : x.obj = y.obj) :
    (eqToHom h).hom = eqToHom e := by
  subst y
  rfl

def pointedTailTransform :
    pointedTail b ⋙ elementTransform τ ≅
      pointedTail (B := B') (D := D ⋙ F) (τ.app (D.obj j) b) :=
  NatIso.ofComponents (fun k ↦ eqToIso (stageEq τ b k)) (fun {k l} f ↦ by
    apply Functor.Elements.hom_ext
    change F.map (D.map f.right) ≫ (eqToHom (stageEq τ b _)).hom =
      (eqToHom (stageEq τ b _)).hom ≫ F.map (D.map f.right)
    have hk : (eqToHom (stageEq τ b k)).hom = 𝟙 (F.obj (D.obj k.right)) :=
      (elementEq_hom (stageEq τ b k) rfl).trans (eqToHom_refl _ _)
    have hl : (eqToHom (stageEq τ b l)).hom = 𝟙 (F.obj (D.obj l.right)) :=
      (elementEq_hom (stageEq τ b l) rfl).trans (eqToHom_refl _ _)
    exact (congrArg (F.map (D.map f.right) ≫ ·) hl).trans
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
        (congrArg (· ≫ F.map (D.map f.right)) hk).symm)))

def isColimit_pointedTransform {E : Type*} [Category* E] (T : B'.Elements ⥤ E)
    (hT : IsColimit (T.mapCocone
      (pointedTailCocone (F.mapCocone c) (τ.app (D.obj j) b)))) :
    IsColimit ((elementTransform τ ⋙ T).mapCocone (pointedTailCocone c b)) := by
  let S := T.mapCocone ((elementTransform τ).mapCocone (pointedTailCocone c b))
  let U := T.mapCocone (pointedTailCocone (B := B') (F.mapCocone c) (τ.app (D.obj j) b))
  let e := Functor.isoWhiskerRight (pointedTailTransform τ b) T
  refine (IsColimit.equivOfNatIsoOfIso e S U
    (Cocone.ext (T.mapIso (eqToIso (pointEq τ c b))) (fun k ↦ ?_))).symm hT
  change (T.map (eqToHom (stageEq τ b k).symm) ≫
    T.map ((elementTransform τ).map ((pointedTailCocone c b).ι.app k))) ≫
    T.map (eqToHom (pointEq τ c b)) = T.map _
  rw [← T.map_comp, ← T.map_comp]
  apply congrArg T.map
  apply Functor.Elements.hom_ext
  change ((eqToHom (stageEq τ b k).symm).hom ≫ F.map (c.ι.app k.right)) ≫
    (eqToHom (pointEq τ c b)).hom = F.map (c.ι.app k.right)
  have a : (eqToHom (stageEq τ b k).symm).hom = 𝟙 (F.obj (D.obj k.right)) :=
    (elementEq_hom (stageEq τ b k).symm rfl).trans (eqToHom_refl _ _)
  have b' : (eqToHom (pointEq τ c b)).hom = 𝟙 (F.obj c.pt) :=
    (elementEq_hom (pointEq τ c b) rfl).trans (eqToHom_refl _ _)
  exact (congrArg (fun f ↦ (f ≫ F.map (c.ι.app k.right)) ≫ _) a).trans
    ((congrArg (· ≫ _) (Category.id_comp _)).trans
      ((congrArg (F.map (c.ι.app k.right) ≫ ·) b').trans (Category.comp_id _)))

def isColimit_totalTransform (T : B'.Elements ⥤ Type w)
    (hB : IsColimit (B.mapCocone c))
    [IsFiltered J]
    (hT : ∀ (i : J) (x : B.obj (D.obj i)),
      IsColimit (T.mapCocone (pointedTailCocone (F.mapCocone c) (τ.app (D.obj i) x)))) :
    IsColimit ((total (elementTransform τ ⋙ T)).mapCocone c) :=
  isColimit_total c _ hB (fun i x ↦ isColimit_pointedTransform τ c x T (hT i x))

end

end HigherToposTheory.EnrichedModel
