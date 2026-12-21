module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGeneratorSizes
public import HigherToposTheory.Chapter3.EnrichedModel.TotalTests
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

@[expose] public section

open CategoryTheory Limits ConcreteCategory MonoidalCategory
open HigherToposTheory.EnrichedModel.FilteredRepresentatives HigherToposTheory.EnrichedModel.FilteredEnrichedColimits

universe w u

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

abbrev Enr := EnrichedCat.{w,u,w} V

def pairs : Enr (V := V) ⥤ Type w where
  obj C := C × C
  map f := ↾fun p ↦ (f.obj p.1, f.obj p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Pairs (V : Type u) [Category.{w} V] [MonoidalCategory V] :=
  (pairs (V := V)).Elements

def onPair {C D : Enr (V := V)} (f : C ⟶ D) (p : C × C) (q : D × D)
    (e : (f.obj p.1, f.obj p.2) = q) :
    (pairs (V := V)).elementsMk C p ⟶ (pairs (V := V)).elementsMk D q :=
  Functor.Elements.homMk f e

def pairHoms : Pairs V ⥤ V where
  obj p := p.val.1 ⟶[V] p.val.2
  map f := mapHom f.hom (congrArg Prod.fst f.map_val) (congrArg Prod.snd f.map_val)
  map_id _ := mapHom_rfl _ _ _
  map_comp f g := (mapHom_comp rfl (congrArg Prod.fst f.map_val) (congrArg Prod.snd f.map_val)
    (congrArg Prod.fst g.map_val) (congrArg Prod.snd g.map_val)
    (congrArg Prod.fst (f ≫ g).map_val) (congrArg Prod.snd (f ≫ g).map_val)).symm

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem pairHoms_map_rfl {C D : Enr (V := V)} (f : C ⟶ D) (a b : C) :
    pairHoms.map (onPair f (a,b) (f.obj a, f.obj b) rfl) = f.map a b :=
  mapHom_rfl f a b

variable [HasColimitsOfSize.{w,w} V]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]
  {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ Enr (V := V)}

set_option backward.isDefEq.respectTransparency false in
def objectCoconeColimit (S : Cocone D) (hS : IsColimit S) :
    IsColimit (objects.mapCocone S) := by
  let i := (enrichedIsColimit D).coconePointUniqueUpToIso hS
  exact IsColimit.ofIsoColimit (colimit.isColimit (objDiagram D))
    (Cocone.ext (objects.mapIso i) fun j ↦ by
      change objects.map (stageLeg D j) ≫ objects.map i.hom = objects.map (S.ι.app j)
      exact ((objects (V := V)).map_comp _ _).symm.trans
        (congrArg objects.map (IsColimit.comp_coconePointUniqueUpToIso_hom
          (enrichedIsColimit D) hS j)))

instance objects_preservesFiltered : PreservesFilteredColimitsOfSize.{w,w} (objects (V := V)) where
  preserves_filtered_colimits _ _ _ := ⟨fun {_} ↦ ⟨fun {_} hS ↦ ⟨objectCoconeColimit _ hS⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
instance pairs_preservesFiltered : PreservesFilteredColimitsOfSize.{w,w} (pairs (V := V)) where
  preserves_filtered_colimits _ _ _ := by
    refine ⟨fun {D} ↦ ⟨fun {S} hS ↦ ⟨?_⟩⟩⟩
    let hO := objectCoconeColimit S hS
    apply Types.FilteredColimit.isColimitOf'
    · rintro ⟨a, b⟩
      obtain ⟨j, x, y, hx, hy⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂ hO a b
      exact ⟨j, (x,y), Prod.ext hx.symm hy.symm⟩
    · rintro j ⟨a,b⟩ ⟨c,d⟩ h
      have ha : (objects.map (S.ι.app j)) a = objects.map (S.ι.app j) c := congrArg Prod.fst h
      have hb : (objects.map (S.ι.app j)) b = objects.map (S.ι.app j) d := congrArg Prod.snd h
      obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hO a c).1 ha
      let v := objects.map (D.map f)
      have hw (x : D.obj j) : objects.map (S.ι.app k) (v x) = objects.map (S.ι.app j) x :=
        congr_hom (((objects (V := V)).map_comp _ _).symm.trans (congrArg objects.map (S.w f))) x
      obtain ⟨l, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hO (v b) (v d)).1
        ((hw b).trans (hb.trans (hw d).symm))
      refine ⟨l, f ≫ g, ?_⟩
      change pairs.map (D.map (f ≫ g)) (a,b) = pairs.map (D.map (f ≫ g)) (c,d)
      rw [D.map_comp, pairs.map_comp]
      exact Prod.ext (congrArg (objects.map (D.map g)) hf) hg

set_option backward.isDefEq.respectTransparency false in
def pairHoms_canonicalColimit (j : J) (a b : D.obj j) :
    IsColimit (pairHoms.mapCocone
      (pointedTailCocone (B := pairs) (enrichedCocone D) (i := j) (a,b))) := by
  let S := pairHoms.mapCocone
    (pointedTailCocone (B := pairs) (enrichedCocone D) (i := j) (a,b))
  let T := pairTailCocone D (a := a) (b := b) rfl rfl
  let e : (pointedTail (B := pairs) (D := D) (i := j) (a,b) ⋙ pairHoms) ≅
      pairTail D (a := a) (b := b) rfl rfl :=
    NatIso.ofComponents (fun _ ↦ by exact Iso.refl _) (fun {k l} f ↦ by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl)
  refine (IsColimit.equivOfNatIsoOfIso e S T
    (Cocone.ext (Iso.refl _) (fun k ↦ ?_))).symm (isColimitPairTail D rfl rfl)
  change (𝟙 _ ≫ S.ι.app k) ≫ 𝟙 _ = T.ι.app k
  rw [Category.comp_id, Category.id_comp, pairTailLeg]
  let l := (pointedTailCocone (B := pairs) (enrichedCocone D) (i := j) (a,b)).ι.app k
  exact homι_transport D rfl rfl (congrArg Prod.fst l.map_val) (congrArg Prod.snd l.map_val)

set_option backward.isDefEq.respectTransparency false in
def pairHoms_colimit {S : Cocone D} (hS : IsColimit S) (j : J) (a b : D.obj j) :
    IsColimit (pairHoms.mapCocone (pointedTailCocone (B := pairs) S (i := j) (a,b))) := by
  let K := enrichedCocone D
  let i := (enrichedIsColimit D).coconePointUniqueUpToIso hS
  have he : (pairs (V := V)).map i.hom ((pairs (V := V)).map (K.ι.app j) (a,b)) =
      (pairs (V := V)).map (S.ι.app j) (a,b) := by
    exact congrArg (fun f : pairs.obj (D.obj j) ⟶ pairs.obj S.pt ↦ f (a,b))
      (((pairs (V := V)).map_comp _ _).symm.trans
        (congrArg pairs.map (IsColimit.comp_coconePointUniqueUpToIso_hom
          (enrichedIsColimit D) hS j)))
  let l := onPair i.hom _ _ he
  let _ : IsIso l := by
    let q := onPair i.inv ((pairs (V := V)).map (S.ι.app j) (a,b))
      ((pairs (V := V)).map (K.ι.app j) (a,b)) (by
        refine (congrArg (pairs.map i.inv) he).symm.trans ?_
        exact congr_hom (((pairs (V := V)).map_comp _ _).symm.trans
          ((congrArg pairs.map i.hom_inv_id).trans (pairs.map_id _))) _)
    exact ⟨q, Functor.Elements.hom_ext i.hom_inv_id, Functor.Elements.hom_ext i.inv_hom_id⟩
  refine (pairHoms_canonicalColimit (V := V) (D := D) j a b).ofIsoColimit
    (Cocone.ext ((pairHoms (V := V)).mapIso (asIso l)) (fun k ↦ ?_))
  simp only [Functor.mapIso_hom, Functor.mapCocone_ι_app, ← Functor.map_comp]
  exact congrArg pairHoms.map (Functor.Elements.hom_ext
    (IsColimit.comp_coconePointUniqueUpToIso_hom (enrichedIsColimit D) hS k.right))

end

end HigherToposTheory.EnrichedModel
