module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPresentations
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedColimitUniversal

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers HigherToposTheory.EnrichedModel.EnrichedPresentations
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits (castHom mapHom mapHom_comp mapHom_rfl)

namespace HigherToposTheory.EnrichedModel.EnrichedCoequalizers

noncomputable section
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {A B : EnrichedCat.{w,u,w} V} (f g : A ⟶ B)

def Identification (x y : B) : Prop := ∃ a : A, f.obj a = x ∧ g.obj a = y

abbrev Obj := Quot (Identification f g)

abbrev objπ (x : B) : Obj f g := Quot.mk _ x

theorem obj_condition (a : A) : objπ f g (f.obj a) = objπ f g (g.obj a) :=
  Quot.sound ⟨a, rfl, rfl⟩

abbrev graph : Graph V (Obj f g) where
  Edge := B × B
  src e := objπ f g e.1
  tgt e := objπ f g e.2
  label e := e.1 ⟶[V] e.2

inductive Equation (A B : Type w)
  | unit (x : B)
  | comp (x y z : B)
  | identify (a b : A)

abbrev relations : Graph V (Obj f g) where
  Edge := Equation A B
  src
    | .unit x | .comp x _ _ => objπ f g x
    | .identify a _ => objπ f g (g.obj a)
  tgt
    | .unit x | .comp _ _ x => objπ f g x
    | .identify _ b => objπ f g (g.obj b)
  label
    | .unit _ => 𝟙_ V
    | .comp x y z => (x ⟶[V] y) ⊗ (y ⟶[V] z)
    | .identify a b => a ⟶[V] b

variable {f g}
variable (F : Free (graph f g)) (T : Free ((graph f g).sum (relations f g)))

def cast {X : Type w} (E : EnrichedCategory V X) {a b c d : X} (h : a = c) (k : b = d) :
    E.Hom a b ⟶ E.Hom c d := eqToHom (congrArg₂ E.Hom h k)

theorem cast_map {X Y : Type w} {C : EnrichedCategory V X} {D : EnrichedCategory V Y}
    {j : X → Y} (H : Over C D j) {a b c d : X} (h : a = c) (k : b = d) :
    cast C h k ≫ H.map c d = H.map a b ≫ cast D (congrArg j h) (congrArg j k) := by
  subst c d
  simp [cast]

def left : (relations f g).Map F.enr id
  | .unit x => eId V x ≫ F.edge (x, x)
  | .comp x y z => eComp V x y z ≫ F.edge (x, z)
  | .identify a b => f.map a b ≫ F.edge (f.obj a, f.obj b) ≫
      cast F.enr (obj_condition f g a) (obj_condition f g b)

def right : (relations f g).Map F.enr id
  | .unit x => F.enr.id (objπ f g x)
  | .comp x y z => (F.edge (x, y) ⊗ₘ F.edge (y, z)) ≫
      F.enr.comp (objπ f g x) (objπ f g y) (objπ f g z)
  | .identify a b => g.map a b ≫ F.edge (g.obj a, g.obj b)

variable [HasCoequalizers V]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorRight Z)]

def result : EnrichedCat.{w,u,w} V :=
  @EnrichedCat.of V _ _ (Obj f g) (presented F T (left F) (right F))

abbrev gen (x y : B) : (x ⟶[V] y) ⟶
    (presented F T (left F) (right F)).Hom (objπ f g x) (objπ f g y) :=
  generator F T (left F) (right F) (x, y)

set_option backward.isDefEq.respectTransparency false in
def resultLeg : B ⟶ result F T where
  obj := objπ f g
  map := gen F T
  map_id x := by
    have h := relation F T (left F) (right F) (.unit x)
    change (eId V x ≫ F.edge (x, x)) ≫ (projection F T (left F) (right F)).map _ _ =
      F.enr.id (objπ f g x) ≫ (projection F T (left F) (right F)).map _ _ at h
    rw [Category.assoc, (projection F T (left F) (right F)).id] at h
    exact h
  map_comp x y z := by
    let p := projection F T (left F) (right F)
    have h := relation F T (left F) (right F) (.comp x y z)
    change (eComp V x y z ≫ F.edge (x, z)) ≫ p.map (objπ f g x) (objπ f g z) =
      ((F.edge (x, y) ⊗ₘ F.edge (y, z)) ≫
        F.enr.comp (objπ f g x) (objπ f g y) (objπ f g z)) ≫
          p.map (objπ f g x) (objπ f g z) at h
    erw [Category.assoc, Category.assoc, p.comp, tensorHom_comp_tensorHom_assoc] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
theorem result_condition : f ≫ resultLeg F T = g ≫ resultLeg F T := by
  refine EnrichedFunctor.ext V (obj_condition f g) ?_
  intro a b
  let p := projection F T (left F) (right F)
  have h := relation F T (left F) (right F) (.identify a b)
  change (f.map a b ≫ F.edge (f.obj a, f.obj b) ≫
    cast F.enr (obj_condition f g a) (obj_condition f g b)) ≫ p.map _ _ =
    (g.map a b ≫ F.edge (g.obj a, g.obj b)) ≫ p.map _ _ at h
  rw [Category.assoc, Category.assoc, cast_map p, ← Category.assoc,
    ← Category.assoc, Category.assoc (g.map a b)] at h
  change (f.map a b ≫ gen F T (f.obj a) (f.obj b)) ≫
    cast (presented F T (left F) (right F)) (obj_condition f g a) (obj_condition f g b) =
      g.map a b ≫ gen F T (g.obj a) (g.obj b)
  change (f.map a b ≫ (F.edge (f.obj a, f.obj b) ≫ p.map _ _)) ≫
      cast (presented F T (left F) (right F)) (obj_condition f g a) (obj_condition f g b) =
      g.map a b ≫ F.edge (g.obj a, g.obj b) ≫ p.map _ _
  erw [Category.assoc, Category.assoc]
  simp only [Category.assoc] at h
  exact h

def resultCofork : Cofork f g := Cofork.ofπ (resultLeg F T) (result_condition F T)

variable (S : Cofork f g)

def objDesc : Obj f g → S.pt :=
  Quot.lift S.π.obj (by
    rintro _ _ ⟨a, rfl, rfl⟩
    exact congrArg (fun h : A ⟶ S.pt => h.obj a) S.condition)

abbrev edgeDesc : (graph f g).Map (inferInstance : EnrichedCategory V S.pt) (objDesc S) :=
  fun (x, y) => S.π.map x y

omit [HasCoequalizers V]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorRight Z)] in
set_option backward.isDefEq.respectTransparency false in
theorem edgeDesc_rel (e : (relations f g).Edge) :
    left F e ≫ (F.extend (edgeDesc S)).map ((relations f g).src e) ((relations f g).tgt e) =
    right F e ≫ (F.extend (edgeDesc S)).map ((relations f g).src e) ((relations f g).tgt e) := by
  let p := F.extend (edgeDesc S)
  have edge (x y : B) : F.edge (x,y) ≫ p.map (objπ f g x) (objπ f g y) = S.π.map x y :=
    F.extend_edge (edgeDesc S) (x,y)
  cases e with
  | unit x =>
    change (eId V x ≫ F.edge (x,x)) ≫ p.map _ _ = F.enr.id _ ≫ p.map _ _
    erw [Category.assoc, edge, p.id, EnrichedFunctor.map_id]
    rfl
  | comp x y z =>
    change (eComp V x y z ≫ F.edge (x,z)) ≫ p.map _ _ =
      ((F.edge (x,y) ⊗ₘ F.edge (y,z)) ≫ F.enr.comp _ _ _) ≫ p.map _ _
    erw [Category.assoc, edge, Category.assoc, p.comp,
      tensorHom_comp_tensorHom_assoc, edge, edge, EnrichedFunctor.map_comp]
    rfl
  | identify a b =>
    change (f.map a b ≫ F.edge (f.obj a, f.obj b) ≫
        cast F.enr (obj_condition f g a) (obj_condition f g b)) ≫ p.map _ _ =
      (g.map a b ≫ F.edge (g.obj a, g.obj b)) ≫ p.map _ _
    erw [Category.assoc, Category.assoc, cast_map p]
    simp only [Category.assoc]
    slice_lhs 2 3 => erw [edge (f.obj a) (f.obj b)]
    erw [edge (g.obj a) (g.obj b)]
    have homEq := mapHom_comp (S.condition : f ≫ S.π = g ≫ S.π)
        (a := a) (b := b) rfl rfl (congrArg (objDesc S) (obj_condition f g a))
        (congrArg (objDesc S) (obj_condition f g b)) rfl rfl
    simp only [mapHom_rfl] at homEq
    exact homEq

def toDesc : result F T ⟶ S.pt where
  obj := objDesc S
  map := (descend F T (left F) (right F) (edgeDesc S) (edgeDesc_rel F S)).map
  map_id := (descend F T (left F) (right F) (edgeDesc S) (edgeDesc_rel F S)).id
  map_comp := (descend F T (left F) (right F) (edgeDesc S) (edgeDesc_rel F S)).comp

set_option backward.isDefEq.respectTransparency false in
def resultIsCoequalizer : IsColimit (resultCofork F T) := by
  apply Cofork.IsColimit.mk _ (toDesc F T)
  · intro S
    refine EnrichedFunctor.ext V (fun _ => rfl) ?_
    intro x y
    change (gen F T x y ≫ (toDesc F T S).map _ _) ≫ eqToHom _ = S.π.map x y
    rw [eqToHom_refl, Category.comp_id]
    exact generator_descend F T (left F) (right F) (edgeDesc S) (edgeDesc_rel F S) (x,y)
  · intro S m hm
    have ho : ∀ x, m.obj x = objDesc S x := by
      intro x
      refine Quot.inductionOn x ?_
      intro b
      exact congrArg (fun h : B ⟶ S.pt => h.obj b) hm
    let n : EnrichedReflexiveCoequalizers.Over (presented F T (left F) (right F)) (inferInstance : EnrichedCategory V S.pt) (objDesc S) :=
      { map := fun x y => mapHom m (ho x) (ho y)
        id := fun x => HigherToposTheory.EnrichedModel.FilteredEnrichedColimits.mapHom_id m (ho x)
        comp := fun x y z => HigherToposTheory.EnrichedModel.FilteredEnrichedColimits.mapHom_eComp m (ho x) (ho y) (ho z) }
    have hn : n = descend F T (left F) (right F) (edgeDesc S) (edgeDesc_rel F S) := by
      apply generator_ext F T (left F) (right F)
      rintro ⟨x,y⟩
      rw [generator_descend]
      change (resultLeg F T).map x y ≫ mapHom m (ho _) (ho _) = S.π.map x y
      have hh := mapHom_comp hm (a := x) (b := y) rfl rfl (ho _) (ho _) rfl rfl
      simp only [mapHom_rfl] at hh
      exact hh
    refine EnrichedFunctor.ext V ho ?_
    intro x y
    exact congrArg (fun h : EnrichedReflexiveCoequalizers.Over _ _ (objDesc S) => h.map x y) hn

end

end HigherToposTheory.EnrichedModel.EnrichedCoequalizers
