module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedColimitConstruction

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.FilteredRepresentatives

namespace HigherToposTheory.EnrichedModel.FilteredEnrichedColimits

noncomputable section
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

def castHom {C : EnrichedCat.{w,u,w} V} {a b c d : C} (ha : a = c) (hb : b = d) :
    (a ⟶[V] b) ⟶ (c ⟶[V] d) :=
  eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) ha hb)

def mapHom {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) {a b : C} {c d : D}
    (ha : f.obj a = c) (hb : f.obj b = d) : (a ⟶[V] b) ⟶ (c ⟶[V] d) :=
  f.map a b ≫ castHom ha hb

theorem mapHom_rfl {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) (a b : C) :
    mapHom f (rfl : f.obj a = _) (rfl : f.obj b = _) = f.map a b :=
  Category.comp_id _

theorem mapHom_transport {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) {a b : C}
    {c d c' d' : D} (ha : f.obj a = c) (hb : f.obj b = d) (hc : c = c') (hd : d = d') :
    mapHom f ha hb ≫ castHom hc hd = mapHom f (ha.trans hc) (hb.trans hd) := by
  subst c' d'
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
theorem mapHom_comp {C D E : EnrichedCat.{w,u,w} V} {f : C ⟶ D} {g : D ⟶ E} {h : C ⟶ E}
    (e : f ≫ g = h) {a b : C} {c d : D} {s t : E}
    (ha : f.obj a = c) (hb : f.obj b = d) (hc : g.obj c = s) (hd : g.obj d = t)
    (hs : h.obj a = s) (ht : h.obj b = t) :
    mapHom f ha hb ≫ mapHom g hc hd = mapHom h hs ht := by
  subst h
  subst c d s t
  simp only [mapHom_rfl]
  rfl

theorem mapHom_id {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) {a : C} {b : D}
    (ha : f.obj a = b) : eId V a ≫ mapHom f ha ha = eId V b := by
  subst b
  rw [mapHom_rfl, EnrichedFunctor.map_id]

theorem mapHom_eComp {C D : EnrichedCat.{w,u,w} V} (f : C ⟶ D) {a b c : C} {x y z : D}
    (ha : f.obj a = x) (hb : f.obj b = y) (hc : f.obj c = z) :
    eComp V a b c ≫ mapHom f ha hc = (mapHom f ha hb ⊗ₘ mapHom f hb hc) ≫ eComp V x y z := by
  subst x y z
  simp only [mapHom_rfl, EnrichedFunctor.map_comp]

variable {J : Type w} [SmallCategory J] [IsFiltered J] (F : J ⥤ EnrichedCat.{w,u,w} V)
  [HasColimitsOfSize.{w,w} V]

abbrev objDesc (S : Cocone F) : Obj F → S.pt :=
  colimit.desc (objDiagram F) (objects.mapCocone S)

omit [IsFiltered J] [HasColimitsOfSize.{w,w} V] in
theorem objDesc_ι (S : Cocone F) (j : J) (a : F.obj j) :
    objDesc F S (objι F j a) = (S.ι.app j).obj a :=
  ConcreteCategory.congr_hom (colimit.ι_desc (objects.mapCocone S) j) a

omit [IsFiltered J] [HasColimitsOfSize.{w,w} V] in
theorem objDesc_eq (S : Cocone F) {j : J} {a : F.obj j} {x : Obj F} (ha : objι F j a = x) :
    (S.ι.app j).obj a = objDesc F S x :=
  (objDesc_ι F S j a).symm.trans (congrArg (objDesc F S) ha)

set_option backward.isDefEq.respectTransparency false in
def homDescCocone (S : Cocone F) (x y : Obj F) :
    Cocone (homStages F (pair x y) ⟨false⟩ ⟨true⟩) where
  pt := objDesc F S x ⟶[V] objDesc F S y
  ι.app p := mapHom (S.ι.app p.obj) (objDesc_eq F S (p.val.property ⟨false⟩))
    (objDesc_eq F S (p.val.property ⟨true⟩))
  ι.naturality p q f := by
    let a := vertex F p ⟨false⟩
    let b := vertex F p ⟨true⟩
    let c := vertex F q ⟨false⟩
    let d := vertex F q ⟨true⟩
    have ha : (F.map f.hom).obj a = c := congrArg (fun t ↦ t.val ⟨false⟩) f.map_val
    have hb : (F.map f.hom).obj b = d := congrArg (fun t ↦ t.val ⟨true⟩) f.map_val
    change mapHom (F.map f.hom) ha hb ≫ mapHom (S.ι.app q.obj)
      (objDesc_eq F S (q.val.property ⟨false⟩)) (objDesc_eq F S (q.val.property ⟨true⟩)) =
      mapHom (S.ι.app p.obj) (objDesc_eq F S (p.val.property ⟨false⟩))
        (objDesc_eq F S (p.val.property ⟨true⟩)) ≫ 𝟙 _
    rw [Category.comp_id]
    exact mapHom_comp (S.w f.hom) ha hb _ _ _ _

abbrev homDesc (S : Cocone F) (x y : Obj F) : hom F x y ⟶ (objDesc F S x ⟶[V] objDesc F S y) :=
  colimit.desc _ (homDescCocone F S x y)

omit [IsFiltered J] in
@[reassoc]
theorem homDesc_ι (S : Cocone F) {j : J} {x y : Obj F} (a b : F.obj j)
    (ha : objι F j a = x) (hb : objι F j b = y) :
    homι F j a b ha hb ≫ homDesc F S x y =
      mapHom (S.ι.app j) (objDesc_eq F S ha) (objDesc_eq F S hb) :=
  colimit.ι_desc _ (pairRep F j a b ha hb)

variable [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
  [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)]

set_option backward.isDefEq.respectTransparency false in
def enrichedDesc (S : Cocone F) : enrichedColimit F ⟶ S.pt where
  obj := objDesc F S
  map := homDesc F S
  map_id x := by
    obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (objDiagram F)) x
    change ident F (objι F j a) ≫ homDesc F S (objι F j a) (objι F j a) = _
    rw [ident_eq F j a, Category.assoc, homDesc_ι]
    exact mapHom_id (S.ι.app j) _
  map_comp x y z := by
    change compose F x y z ≫ homDesc F S x z =
      (homDesc F S x y ⊗ₘ homDesc F S y z) ≫ eComp V _ _ _
    apply homTensor_hom_ext F
    intro j a b c ha hb hc
    erw [reassoc_of% compose_ι F j a b c ha hb hc, homDesc_ι,
      tensorHom_comp_tensorHom_assoc, homDesc_ι, homDesc_ι]
    exact mapHom_eComp (S.ι.app j) _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The displayed enriched cocone is the colimit, with its specified object and hom legs. -/
def enrichedIsColimit : IsColimit (enrichedCocone F) where
  desc := enrichedDesc F
  fac S j := by
    refine EnrichedFunctor.ext V (objDesc_ι F S j) ?_
    intro a b
    change (homι F j a b rfl rfl ≫ homDesc F S _ _) ≫
      castHom (objDesc_ι F S j a) (objDesc_ι F S j b) = _
    exact congrArg (fun f ↦ f ≫ castHom (objDesc_ι F S j a) (objDesc_ι F S j b))
      (homDesc_ι F S a b rfl rfl) |>.trans
      ((mapHom_transport (S.ι.app j) _ _ _ _).trans (mapHom_rfl _ _ _))
  uniq S m hm := by
    have ho (x : Obj F) : m.obj x = objDesc F S x := by
      obtain ⟨j, a, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (objDiagram F)) x
      exact (congrArg (fun f : F.obj j ⟶ S.pt ↦ f.obj a) (hm j)).trans
        (objDesc_ι F S j a).symm
    refine EnrichedFunctor.ext V ho ?_
    intro x y
    change mapHom m (ho x) (ho y) = homDesc F S x y
    apply hom_hom_ext F
    intro j a b ha hb
    have e : mapHom (stageLeg F j) ha hb = homι F j a b ha hb :=
      homι_transport F rfl rfl ha hb
    rw [homDesc_ι, ← e]
    exact mapHom_comp (hm j) ha hb (ho x) (ho y) _ _

end

end HigherToposTheory.EnrichedModel.FilteredEnrichedColimits
