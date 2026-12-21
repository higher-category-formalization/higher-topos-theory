module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPresentability
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredRepresentatives
public import Mathlib.CategoryTheory.Monoidal.Limits.Colimits

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.FilteredRepresentatives

namespace HigherToposTheory.EnrichedModel.FilteredEnrichedColimits

noncomputable section

universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {J : Type w} [SmallCategory J] [IsFiltered J] (F : J ⥤ EnrichedCat.{w,u,w} V)
  [HasColimitsOfSize.{w,w} V]

abbrev objDiagram := F ⋙ objects
abbrev Obj := colimit (objDiagram F)
abbrev objι (j : J) (a : F.obj j) : Obj F := colimit.ι (objDiagram F) j a

def pair {A : Type*} (a b : A) : ULift.{w} Bool → A
  | ⟨false⟩ => a
  | ⟨true⟩ => b

def pairRep {x y : Obj F} (j : J) (a b : F.obj j) (ha : objι F j a = x) (hb : objι F j b = y) :
    Index (objDiagram F) (pair x y) :=
  rep j (pair a b) (fun t ↦ match t with | ⟨false⟩ => ha | ⟨true⟩ => hb)

omit [HasColimitsOfSize.{w,w} V] in
private theorem map_eq_of_eq {C D : EnrichedCat.{w,u,w} V} {f g : C ⟶ D} (h : f = g)
    (a b : C) :
    f.map a b ≫ eqToHom (by subst g; rfl) = g.map a b := by
  subst g
  simp

omit [IsFiltered J] [HasColimitsOfSize.{w,w} V] in
variable {F} in
theorem endpointEq {I : Type w} {x : I → Obj F} {p q : Index (objDiagram F) x}
    (f : p ⟶ q) (t : I) : (F.map f.hom).obj (p.val.val t) = q.val.val t :=
  congrArg (fun a : (tupleFiber (objDiagram F) x).obj q.obj ↦ a.val t) f.map_val

abbrev vertex {I : Type w} {x : I → Obj F} (p : Index (objDiagram F) x) (a : I) :
    F.obj p.obj := p.val.val a

set_option backward.isDefEq.respectTransparency false in
def homStages {I : Type w} (x : I → Obj F) (a b : I) : Index (objDiagram F) x ⥤ V where
  obj p := vertex F p a ⟶[V] vertex F p b
  map {p q} f := (F.map f.hom).map (p.val.val a) (p.val.val b) ≫
    eqToHom (congrArg₂ (fun i j : F.obj q.obj ↦ i ⟶[V] j) (endpointEq f a) (endpointEq f b))
  map_id p := by
    change (F.map (𝟙 p.obj)).map _ _ ≫ eqToHom _ = _
    exact map_eq_of_eq (F.map_id _) _ _
  map_comp {p q r} f g := by
    let A := F.map f.hom
    let B := F.map g.hom
    have e := map_eq_of_eq (F.map_comp f.hom g.hom) (p.val.val a) (p.val.val b)
    have move {c c' d d' : F.obj q.obj} (hc : c = c') (hd : d = d') :
        eqToHom (congrArg₂ (fun i j : F.obj q.obj ↦ i ⟶[V] j) hc hd) ≫ B.map c' d' =
          B.map c d ≫ eqToHom (by rw [hc, hd]) := by
      subst c' d'
      simp
    change (F.map (f.hom ≫ g.hom)).map _ _ ≫ eqToHom _ =
      (A.map _ _ ≫ eqToHom _) ≫ B.map _ _ ≫ eqToHom _
    slice_rhs 2 3 => rw [move (endpointEq f a) (endpointEq f b)]
    slice_rhs 3 4 => rw [eqToHom_trans]
    rw [← Category.assoc]
    change (F.map (f.hom ≫ g.hom)).map _ _ ≫ eqToHom _ = (A ≫ B).map _ _ ≫ eqToHom _
    rw [← e, Category.assoc]
    slice_rhs 2 3 => rw [eqToHom_trans]

abbrev hom (x y : Obj F) : V := colimit (homStages F (pair x y) ⟨false⟩ ⟨true⟩)

abbrev homι {x y : Obj F} (j : J) (a b : F.obj j) (ha : objι F j a = x) (hb : objι F j b = y) :
    (a ⟶[V] b) ⟶ hom F x y :=
  colimit.ι (homStages F (pair x y) ⟨false⟩ ⟨true⟩) (pairRep F j a b ha hb)

/-- Hom diagrams obtained by selecting two coordinates from any finite tuple
compute the same colimit as the two-coordinate diagram. -/
def selectPair {I : Type w} (x : I → Obj F) (a b : I) :
    Index (objDiagram F) x ⥤ Index (objDiagram F) (pair (x a) (x b)) where
  obj p := pairRep F p.obj (p.val.val a) (p.val.val b) (p.val.property a) (p.val.property b)
  map f := homMk f.hom (fun t ↦ match t with | ⟨false⟩ => endpointEq f a | ⟨true⟩ => endpointEq f b)
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

omit [HasColimitsOfSize.{w,w} V] in
theorem selectPair_final {I : Type w} [Finite I] (x : I → Obj F) (a b : I) :
    (selectPair F x a b).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro q
    let p : Index (objDiagram F) x := IsFiltered.nonempty.some
    let p' := (selectPair F x a b).obj p
    obtain ⟨j, f, g, h⟩ := joint_refinement (objDiagram F) p'.val.val q.val.val
      (fun t ↦ (p'.val.property t).trans (q.val.property t).symm)
    let r := rep (x := x) j (fun t ↦ (objDiagram F).map f (p.val.val t))
      (fun t ↦ (leg_map (objDiagram F) f _).trans (p.val.property t))
    refine ⟨r, ⟨homMk g (fun t ↦ ?_)⟩⟩
    rcases t with ⟨_ | _⟩
    · exact (h ⟨false⟩).symm
    · exact (h ⟨true⟩).symm
  · intro _ c f g
    obtain ⟨j, r, hr⟩ := IsFilteredOrEmpty.cocone_maps f.hom g.hom
    let d := rep (x := x) j (fun t ↦ (objDiagram F).map r (c.val.val t))
      (fun t ↦ (leg_map (objDiagram F) r _).trans (c.val.property t))
    exact ⟨d, homMk r (fun _ ↦ rfl), Functor.Elements.hom_ext hr⟩

def tupleHomCocone {I : Type w} (x : I → Obj F) (a b : I) :
    Cocone (homStages F x a b) where
  pt := hom F (x a) (x b)
  ι.app p := homι F p.obj (p.val.val a) (p.val.val b) (p.val.property a) (p.val.property b)
  ι.naturality _ _ f := (colimit.w (homStages F (pair (x a) (x b)) ⟨false⟩ ⟨true⟩)
    ((selectPair F x a b).map f)).trans (Category.comp_id _).symm

noncomputable def tupleHomIsColimit {I : Type w} [Finite I] (x : I → Obj F) (a b : I) :
    IsColimit (tupleHomCocone F x a b) := by
  have := selectPair_final F x a b
  exact (Functor.Final.isColimitWhiskerEquiv (selectPair F x a b) _).2 (colimit.isColimit _)

end

end HigherToposTheory.EnrichedModel.FilteredEnrichedColimits
