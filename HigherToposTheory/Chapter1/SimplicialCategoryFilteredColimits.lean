module

public import LeanFormalizations.Quasicategories.RightMappingComparison
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import Mathlib.CategoryTheory.Filtered.Final

import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import LeanFormalizations.Quasicategories.CoherentInnerHornRealization
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Monoidal.Limits.Colimits

/-!
# Filtered colimits of simplicial categories

For a small filtered diagram of simplicial categories with injective object maps,
we construct its colimit using the filtered colimit of its object sets. At a
stage, the diagram computing a particular Hom uses the actual Hom of the
representatives if present and is empty otherwise. This Hom formula allows one
to pass geometric equivalences to filtered colimits of enriched cell attachments.
The printed filtered-colimit argument in the proof of HTT Proposition A.3.2.4
concerns the individual mapping spaces.
-/

public section

noncomputable section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory

universe u

namespace HigherToposTheory.SimplicialCategoryFilteredColimits

open LeanFormalizations.Quasicategories
open RightMappingComparison

attribute [local instance] enrichedFunctorCategory

variable {J : Type u} [SmallCategory J] [IsFiltered J]

variable (F : J ⥤ SCat.{u})

/-- All diagram maps are injective on objects. -/
@[expose] def InjectiveOnObjects : Prop :=
  ∀ ⦃n m : J⦄ (f : n ⟶ m), Function.Injective (F.map f).obj

/-- The objects of the filtered colimit. -/
abbrev Obj := colimit (F ⋙ objects)

/-- The object map of the colimit cocone at stage `n`. -/
abbrev objι (n : J) (x : F.obj n) : Obj F := colimit.ι (F ⋙ objects) n x

omit [IsFiltered J] in
@[simp]
theorem objι_map {n m : J} (f : n ⟶ m) (x : F.obj n) :
    objι F m ((F.map f).obj x) = objι F n x :=
  ConcreteCategory.congr_hom (colimit.w (F ⋙ objects) f) x

theorem injective_objι (hF : InjectiveOnObjects F) (n : J) :
    Function.Injective (objι F n) := by
  intro x y h
  obtain ⟨m, f, e⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (colimit.isColimit (F ⋙ objects)) x y).mp h
  exact hF f e

omit [IsFiltered J] in
theorem jointly_surjective_objι (x : Obj F) : ∃ n a, objι F n a = x := by
  obtain ⟨n, a, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (F ⋙ objects)) x
  exact ⟨n, a, rfl⟩

private structure Representatives (n : J) (x y : Obj F) where
  source : F.obj n
  target : F.obj n
  source_eq : objι F n source = x
  target_eq : objι F n target = y

private theorem representatives_eq (hF : InjectiveOnObjects F) {n : J} {x y : Obj F}
    (p q : Representatives F n x y) : p = q := by
  have h₁ := injective_objι F hF n (p.source_eq.trans q.source_eq.symm)
  have h₂ := injective_objι F hF n (p.target_eq.trans q.target_eq.symm)
  cases p
  cases q
  cases h₁
  cases h₂
  rfl

private def Representatives.map {n m : J} {x y : Obj F} (f : n ⟶ m)
    (p : Representatives F n x y) : Representatives F m x y :=
  ⟨(F.map f).obj p.source, (F.map f).obj p.target,
    (objι_map F f p.source).trans p.source_eq, (objι_map F f p.target).trans p.target_eq⟩

private def stageHom (n : J) (x y : Obj F) : SSet.{u} where
  obj d := Σ r : Representatives F n x y, (r.source ⟶[SSet.{u}] r.target).obj d
  map f := TypeCat.ofHom fun ⟨r, a⟩ ↦ ⟨r, (r.source ⟶[SSet.{u}] r.target).map f a⟩
  map_id d := by
    apply ConcreteCategory.hom_ext
    rintro ⟨r, a⟩
    simp only [TypeCat.ofHom_apply, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨r, a⟩
    simp only [TypeCat.ofHom_apply, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

private def stageι {n : J} {x y : Obj F} (p : Representatives F n x y) :
    (p.source ⟶[SSet.{u}] p.target) ⟶ stageHom F n x y where
  app d := TypeCat.ofHom fun a => ⟨p, a⟩
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    rfl

omit [IsFiltered J] in
private theorem stageHom_hom_ext {n : J} {x y : Obj F} {X : SSet.{u}}
    {f g : stageHom F n x y ⟶ X}
    (h : ∀ p : Representatives F n x y, stageι F p ≫ f = stageι F p ≫ g) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨p, a⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (h p) d) a
  change (f.app d) ⟨p, a⟩ = (g.app d) ⟨p, a⟩ at e
  exact e

private def stageMap {n m : J} {x y : Obj F} (f : n ⟶ m) :
    stageHom F n x y ⟶ stageHom F m x y where
  app d := TypeCat.ofHom fun ⟨p, a⟩ =>
    ⟨p.map F f, ((F.map f).map p.source p.target).app d a⟩
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨p, a⟩
    exact congrArg (Sigma.mk (p.map F f)) (ConcreteCategory.congr_hom
      (((F.map f).map p.source p.target).naturality g) a)

omit [IsFiltered J] in
private theorem stageι_map {n m : J} {x y : Obj F} (f : n ⟶ m)
    (p : Representatives F n x y) (q : Representatives F m x y)
    (h₁ : (F.map f).obj p.source = q.source) (h₂ : (F.map f).obj p.target = q.target) :
    stageι F p ≫ stageMap F f = homMap (F.map f) h₁ h₂ ≫ stageι F q := by
  have h : p.map F f = q := by
    cases q
    cases h₁
    cases h₂
    rfl
  subst q
  have e : homMap (F.map f) h₁ h₂ = (F.map f).map p.source p.target ≫ 𝟙 _ := rfl
  rw [e, Category.comp_id]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private theorem eq_homMap_id {C : SCat.{u}} {f : C ⟶ C} (e : f = 𝟙 C)
    {x y : C} (hx : f.obj x = x) (hy : f.obj y = y) : homMap f hx hy = 𝟙 _ := by
  subst f
  exact Category.comp_id _

private theorem homMap_refl {C D : SCat.{u}} (f : C ⟶ D) (x y : C) :
    homMap f (a := x) (b := y) rfl rfl = f.map x y := Category.comp_id _

omit [IsFiltered J] in
@[reassoc]
private theorem stageι_map_map {n m : J} {x y : Obj F} (f : n ⟶ m)
    (p : Representatives F n x y) :
    stageι F p ≫ stageMap F f = (F.map f).map p.source p.target ≫ stageι F (p.map F f) :=
  (stageι_map F f p (p.map F f) rfl rfl).trans
    (congrArg (· ≫ stageι F (p.map F f)) (homMap_refl (F.map f) p.source p.target))

private def homStages (x y : Obj F) : J ⥤ SSet.{u} where
  obj n := stageHom F n x y
  map f := stageMap F f
  map_id n := by
    apply stageHom_hom_ext F
    intro p
    have e := F.map_id n
    have h₁ : (F.map (𝟙 n)).obj p.source = p.source :=
      congrArg (fun k : F.obj n ⟶ F.obj n => k.obj p.source) e
    have h₂ : (F.map (𝟙 n)).obj p.target = p.target :=
      congrArg (fun k : F.obj n ⟶ F.obj n => k.obj p.target) e
    rw [stageι_map F _ p p h₁ h₂, Category.comp_id, eq_homMap_id e h₁ h₂, Category.id_comp]
  map_comp f g := by
    apply stageHom_hom_ext F
    intro p
    let q := p.map F f
    let r := q.map F g
    have e := (F.map_comp f g).symm
    have h₁ : (F.map (f ≫ g)).obj p.source = r.source :=
      congrArg (fun k => k.obj p.source) (F.map_comp f g)
    have h₂ : (F.map (f ≫ g)).obj p.target = r.target :=
      congrArg (fun k => k.obj p.target) (F.map_comp f g)
    rw [stageι_map F _ p r h₁ h₂, ← Category.assoc, stageι_map F f p q rfl rfl,
      Category.assoc, stageι_map F g q r rfl rfl, ← Category.assoc]
    exact congrArg (· ≫ stageι F r) (homMap_comp e rfl rfl rfl rfl h₁ h₂).symm

private def Representatives.comp {n : J} {x y z : Obj F}
    (p : Representatives F n x y) (q : Representatives F n y z) :
    Representatives F n x z :=
  ⟨p.source, q.target, p.source_eq, q.target_eq⟩

private def repComp {n : J} {x y z : Obj F}
    (p : Representatives F n x y) (q : Representatives F n y z)
    (e : p.target = q.source) :
    ((p.source ⟶[SSet.{u}] p.target) ⊗ (q.source ⟶[SSet.{u}] q.target)) ⟶
      (p.source ⟶[SSet.{u}] q.target) :=
  (_ ◁ eqToHom (by rw [e])) ≫ eComp SSet.{u} p.source p.target q.target

private def stageComp (hF : InjectiveOnObjects F) (n : J) (x y z : Obj F) :
    (stageHom F n x y ⊗ stageHom F n y z) ⟶ stageHom F n x z where
  app d := TypeCat.ofHom fun ⟨⟨p, a⟩, ⟨q, b⟩⟩ =>
    ⟨p.comp F q, (repComp F p q (injective_objι F hF n
      (p.target_eq.trans q.source_eq.symm))).app d (a, b)⟩
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨p, a⟩, ⟨q, b⟩⟩
    let h := injective_objι F hF n (p.target_eq.trans q.source_eq.symm)
    let ab : ((p.source ⟶[SSet.{u}] p.target) ⊗ (q.source ⟶[SSet.{u}] q.target)).obj d := (a, b)
    exact congrArg (Sigma.mk (p.comp F q))
      (ConcreteCategory.congr_hom ((repComp F p q h).naturality f) ab)

private theorem stageι_comp (hF : InjectiveOnObjects F) {n : J} {x y z : Obj F}
    (p : Representatives F n x y) (q : Representatives F n y z) (e : p.target = q.source) :
    (stageι F p ⊗ₘ stageι F q) ≫ stageComp F hF n x y z =
      repComp F p q e ≫ stageι F (p.comp F q) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  rfl

omit [IsFiltered J] in
private theorem stageTensor_hom_ext {n : J} {x y z : Obj F} {X : SSet.{u}}
    {f g : stageHom F n x y ⊗ stageHom F n y z ⟶ X}
    (h : ∀ (p : Representatives F n x y) (q : Representatives F n y z),
      (stageι F p ⊗ₘ stageι F q) ≫ f = (stageι F p ⊗ₘ stageι F q) ≫ g) : f = g := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨p, a⟩, ⟨q, b⟩⟩
  let ab : ((p.source ⟶[SSet.{u}] p.target) ⊗ (q.source ⟶[SSet.{u}] q.target)).obj d := (a, b)
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (h p q) d) ab
  change (f.app d) ((⟨p, a⟩, ⟨q, b⟩)) = (g.app d) ((⟨p, a⟩, ⟨q, b⟩)) at e
  exact e

omit [IsFiltered J] in
private theorem repComp_map {n m : J} {x y z : Obj F} (f : n ⟶ m)
    (p : Representatives F n x y) (q : Representatives F n y z) (e : p.target = q.source)
    (e' : (p.map F f).target = (q.map F f).source) :
    repComp F p q e ≫ (F.map f).map p.source q.target =
      ((F.map f).map p.source p.target ⊗ₘ (F.map f).map q.source q.target) ≫
        repComp F (p.map F f) (q.map F f) e' := by
  cases p
  cases q
  cases e
  change ((_ ◁ 𝟙 _) ≫ eComp SSet.{u} _ _ _) ≫ _ =
    (_ ⊗ₘ _) ≫ (_ ◁ 𝟙 _) ≫ eComp SSet.{u} _ _ _
  simp only [whiskerLeft_id, Category.id_comp, EnrichedFunctor.map_comp]

private def homComp (hF : InjectiveOnObjects F) (x y z : Obj F) :
    homStages F x y ⊗ homStages F y z ⟶ homStages F x z where
  app n := stageComp F hF n x y z
  naturality n m f := by
    apply stageTensor_hom_ext F
    intro p q
    let e := injective_objι F hF n (p.target_eq.trans q.source_eq.symm)
    let e' := congrArg (F.map f).obj e
    change (stageι F p ⊗ₘ stageι F q) ≫ (stageMap F f ⊗ₘ stageMap F f) ≫
      stageComp F hF m x y z = (stageι F p ⊗ₘ stageι F q) ≫
        stageComp F hF n x y z ≫ stageMap F f
    rw [tensorHom_comp_tensorHom_assoc, stageι_map_map F f p, stageι_map_map F f q,
      ]
    erw [← tensorHom_comp_tensorHom_assoc, stageι_comp F hF (p.map F f) (q.map F f) e',
      ← Category.assoc, ← repComp_map F f p q e e', ← Category.assoc,
      stageι_comp F hF p q e, Category.assoc,
      stageι_map_map F f (p.comp F q), Category.assoc]

private abbrev limitHom (x y : Obj F) : SSet.{u} := colimit (homStages F x y)

private def homι {n : J} {x y : Obj F} (p : Representatives F n x y) :
    (p.source ⟶[SSet.{u}] p.target) ⟶ limitHom F x y :=
  stageι F p ≫ colimit.ι (homStages F x y) n

omit [IsFiltered J] in
@[reassoc]
private theorem homι_map {n m : J} {x y : Obj F} (f : n ⟶ m)
    (p : Representatives F n x y) :
    (F.map f).map p.source p.target ≫ homι F (p.map F f) = homι F p := by
  change (F.map f).map p.source p.target ≫
    stageι F (p.map F f) ≫ colimit.ι (homStages F x y) m =
      stageι F p ≫ colimit.ι (homStages F x y) n
  erw [← stageι_map_map_assoc F f p]
  exact congrArg (stageι F p ≫ ·) (colimit.w (homStages F x y) f)

omit [IsFiltered J] in
private theorem homι_hom_ext {x y : Obj F} {X : SSet.{u}}
    {f g : limitHom F x y ⟶ X}
    (h : ∀ n (p : Representatives F n x y), homι F p ≫ f = homι F p ≫ g) : f = g := by
  apply colimit.hom_ext
  intro n
  apply stageHom_hom_ext F
  intro p
  change stageι F p ≫ colimit.ι (homStages F x y) n ≫ f =
    stageι F p ≫ colimit.ι (homStages F x y) n ≫ g
  erw [← Category.assoc, ← Category.assoc]
  exact h n p

local instance {J : Type u} [SmallCategory J] [IsFiltered J] : IsSifted J :=
  IsFiltered.isSifted

private abbrev tensorColimit (A B : J ⥤ SSet.{u}) :
    IsColimit ((colimit.cocone A).tensor (colimit.cocone B)) :=
  (colimit.isColimit A).tensor (colimit.isColimit B)

private theorem colimitTensor_hom_ext {A B : J ⥤ SSet.{u}} {X : SSet.{u}}
    {f g : colimit A ⊗ colimit B ⟶ X}
    (h : ∀ n, (colimit.ι A n ⊗ₘ colimit.ι B n) ≫ f =
      (colimit.ι A n ⊗ₘ colimit.ι B n) ≫ g) : f = g := by
  exact (tensorColimit A B).hom_ext h

private theorem homιTensor_hom_ext {x y z : Obj F} {X : SSet.{u}}
    {f g : limitHom F x y ⊗ limitHom F y z ⟶ X}
    (h : ∀ n (p : Representatives F n x y) (q : Representatives F n y z),
      (homι F p ⊗ₘ homι F q) ≫ f = (homι F p ⊗ₘ homι F q) ≫ g) : f = g := by
  apply colimitTensor_hom_ext
  intro n
  apply stageTensor_hom_ext F
  intro p q
  change (stageι F p ⊗ₘ stageι F q) ≫
      (colimit.ι (homStages F x y) n ⊗ₘ colimit.ι (homStages F y z) n) ≫ f =
    (stageι F p ⊗ₘ stageι F q) ≫
      (colimit.ι (homStages F x y) n ⊗ₘ colimit.ι (homStages F y z) n) ≫ g
  erw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  exact h n p q

private def limitComp (hF : InjectiveOnObjects F) (x y z : Obj F) :
    limitHom F x y ⊗ limitHom F y z ⟶ limitHom F x z :=
  (tensorColimit (homStages F x y) (homStages F y z)).desc
    ((Cocone.precompose (homComp F hF x y z)).obj (colimit.cocone (homStages F x z)))

@[reassoc]
private theorem limitComp_homι (hF : InjectiveOnObjects F) {n : J} {x y z : Obj F}
    (p : Representatives F n x y) (q : Representatives F n y z) (e : p.target = q.source) :
    (homι F p ⊗ₘ homι F q) ≫ limitComp F hF x y z =
      repComp F p q e ≫ homι F (p.comp F q) := by
  have h : (colimit.ι (homStages F x y) n ⊗ₘ colimit.ι (homStages F y z) n) ≫
      limitComp F hF x y z = stageComp F hF n x y z ≫ colimit.ι (homStages F x z) n :=
    (tensorColimit (homStages F x y) (homStages F y z)).fac _ n
  simp only [homι]
  erw [← tensorHom_comp_tensorHom_assoc, h, ← Category.assoc, stageι_comp F hF p q e,
    Category.assoc]

private def diagonalRep {n : J} {x : Obj F} (a : F.obj n) (h : objι F n a = x) :
    Representatives F n x x := ⟨a, a, h, h⟩

private def stageId {n : J} {x : Obj F} (a : F.obj n) (h : objι F n a = x) :
    𝟙_ SSet.{u} ⟶ limitHom F x x := eId SSet.{u} a ≫ homι F (diagonalRep F a h)

omit [IsFiltered J] in
private theorem stageId_map {n m : J} {x : Obj F} (a : F.obj n) (ha : objι F n a = x)
    (f : n ⟶ m) :
    stageId F ((F.map f).obj a) ((objι_map F f a).trans ha) = stageId F a ha := by
  change eId SSet.{u} ((F.map f).obj a) ≫ homι F ((diagonalRep F a ha).map F f) =
    eId SSet.{u} a ≫ homι F (diagonalRep F a ha)
  erw [← (F.map f).map_id a, Category.assoc, homι_map]

private theorem stageId_eq (hF : InjectiveOnObjects F) {n m : J} {x : Obj F}
    (a : F.obj n) (b : F.obj m) (ha : objι F n a = x) (hb : objι F m b = x) :
    stageId F a ha = stageId F b hb := by
  let f : n ⟶ IsFiltered.max n m := IsFiltered.leftToMax n m
  let g : m ⟶ IsFiltered.max n m := IsFiltered.rightToMax n m
  have ea := (objι_map F f a).trans ha
  have eb := (objι_map F g b).trans hb
  have e := injective_objι F hF _ (ea.trans eb.symm)
  rw [← stageId_map F a ha f, ← stageId_map F b hb g]
  let p : {c : F.obj (IsFiltered.max n m) // objι F (IsFiltered.max n m) c = x} := ⟨(F.map f).obj a, ea⟩
  let q : {c : F.obj (IsFiltered.max n m) // objι F (IsFiltered.max n m) c = x} := ⟨(F.map g).obj b, eb⟩
  have epq : p = q := Subtype.ext e
  exact congrArg (fun p => stageId F p.val p.property) epq

private def limitId (x : Obj F) : 𝟙_ SSet.{u} ⟶ limitHom F x x :=
  stageId F (jointly_surjective_objι F x).choose_spec.choose
    (jointly_surjective_objι F x).choose_spec.choose_spec

private theorem limitId_eq_stageId (hF : InjectiveOnObjects F) {n : J} {x : Obj F}
    (a : F.obj n) (ha : objι F n a = x) : limitId F x = stageId F a ha :=
  stageId_eq F hF _ a _ ha

private theorem homιTensorTriple_hom_ext {v x y z : Obj F} {X : SSet.{u}}
    {f g : limitHom F v x ⊗ (limitHom F x y ⊗ limitHom F y z) ⟶ X}
    (h : ∀ n (p : Representatives F n v x) (q : Representatives F n x y)
      (r : Representatives F n y z),
      (homι F p ⊗ₘ (homι F q ⊗ₘ homι F r)) ≫ f =
        (homι F p ⊗ₘ (homι F q ⊗ₘ homι F r)) ≫ g) : f = g := by
  let A := homStages F v x
  let B := homStages F x y
  let C := homStages F y z
  apply ((colimit.isColimit A).tensor (tensorColimit B C)).hom_ext
  intro n
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨p, a⟩, ⟨q, b⟩, ⟨r, c⟩⟩
  let input : ((p.source ⟶[SSet.{u}] p.target) ⊗ ((q.source ⟶[SSet.{u}] q.target) ⊗
    (r.source ⟶[SSet.{u}] r.target))).obj d := (a, b, c)
  have tested := ConcreteCategory.congr_hom (NatTrans.congr_app (h n p q r) d) input
  exact tested

private theorem limit_id_comp (hF : InjectiveOnObjects F) (x y : Obj F) :
    (λ_ (limitHom F x y)).inv ≫ limitId F x ▷ _ ≫ limitComp F hF x x y = 𝟙 _ := by
  apply homι_hom_ext F
  intro n p
  let a := diagonalRep F p.source p.source_eq
  have hcomp : repComp F a p rfl = eComp SSet.{u} p.source p.source p.target := by
    change (_ ◁ 𝟙 _) ≫ eComp SSet.{u} p.source p.source p.target = _
    rw [whiskerLeft_id, Category.id_comp]
  have hap : a.comp F p = p := by
    cases p
    rfl
  rw [Category.comp_id, limitId_eq_stageId F hF p.source p.source_eq,
    leftUnitor_inv_naturality_assoc]
  have h :
      (𝟙_ SSet.{u} ◁ homι F p) ≫ stageId F p.source p.source_eq ▷ limitHom F x y =
        (eId SSet.{u} p.source ▷ (p.source ⟶[SSet.{u}] p.target)) ≫
          (homι F a ⊗ₘ homι F p) := by
    change (𝟙_ SSet.{u} ◁ homι F p) ≫ (eId SSet.{u} p.source ≫ homι F a) ▷ _ = _
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    exact (congrArg ((eId SSet.{u} p.source ≫ homι F a) ⊗ₘ ·)
      (Category.id_comp (homι F p)).symm).trans
        (tensorHom_comp_tensorHom (eId SSet.{u} p.source) (𝟙 _) (homι F a) (homι F p)).symm
  erw [reassoc_of% h, limitComp_homι F hF a p rfl, hcomp, e_id_comp_assoc]
  rfl

private theorem limit_comp_id (hF : InjectiveOnObjects F) (x y : Obj F) :
    (ρ_ (limitHom F x y)).inv ≫ _ ◁ limitId F y ≫ limitComp F hF x y y = 𝟙 _ := by
  apply homι_hom_ext F
  intro n p
  let b := diagonalRep F p.target p.target_eq
  have hcomp : repComp F p b rfl = eComp SSet.{u} p.source p.target p.target := by
    change (_ ◁ 𝟙 _) ≫ eComp SSet.{u} p.source p.target p.target = _
    rw [whiskerLeft_id, Category.id_comp]
  have hpb : p.comp F b = p := by
    cases p
    rfl
  rw [Category.comp_id, limitId_eq_stageId F hF p.target p.target_eq,
    rightUnitor_inv_naturality_assoc]
  have h :
      (homι F p ▷ 𝟙_ SSet.{u}) ≫ limitHom F x y ◁ stageId F p.target p.target_eq =
        ((p.source ⟶[SSet.{u}] p.target) ◁ eId SSet.{u} p.target) ≫
          (homι F p ⊗ₘ homι F b) := by
    change (homι F p ▷ 𝟙_ SSet.{u}) ≫ _ ◁ (eId SSet.{u} p.target ≫ homι F b) = _
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    exact (congrArg (· ⊗ₘ (eId SSet.{u} p.target ≫ homι F b))
      (Category.id_comp (homι F p)).symm).trans
        (tensorHom_comp_tensorHom (𝟙 _) (eId SSet.{u} p.target) (homι F p) (homι F b)).symm
  erw [reassoc_of% h, limitComp_homι F hF p b rfl, hcomp, e_comp_id_assoc]
  rfl

private theorem limit_assoc (hF : InjectiveOnObjects F) (v x y z : Obj F) :
    (α_ (limitHom F v x) (limitHom F x y) (limitHom F y z)).inv ≫
      limitComp F hF v x y ▷ _ ≫ limitComp F hF v y z =
      _ ◁ limitComp F hF x y z ≫ limitComp F hF v x z := by
  apply homιTensorTriple_hom_ext F
  intro n p q r
  have epq := injective_objι F hF n (p.target_eq.trans q.source_eq.symm)
  have eqr := injective_objι F hF n (q.target_eq.trans r.source_eq.symm)
  rcases p with ⟨a, b, ha, hb⟩
  rcases q with ⟨b', c, hb', hc⟩
  rcases r with ⟨c', d, hc', hd⟩
  dsimp only at epq eqr
  subst b'
  subst c'
  let p : Representatives F n v x := ⟨a, b, ha, hb⟩
  let q : Representatives F n x y := ⟨b, c, hb', hc⟩
  let r : Representatives F n y z := ⟨c, d, hc', hd⟩
  let pq := p.comp F q
  let qr := q.comp F r
  let pqr := pq.comp F r
  have hpq : (homι F p ⊗ₘ homι F q) ≫ limitComp F hF v x y =
      eComp SSet.{u} a b c ≫ homι F pq := by
    erw [limitComp_homι F hF p q rfl]
    change ((_ ◁ 𝟙 _) ≫ eComp SSet.{u} a b c) ≫ homι F pq = _
    rw [whiskerLeft_id, Category.id_comp]
  have hqr : (homι F q ⊗ₘ homι F r) ≫ limitComp F hF x y z =
      eComp SSet.{u} b c d ≫ homι F qr := by
    erw [limitComp_homι F hF q r rfl]
    change ((_ ◁ 𝟙 _) ≫ eComp SSet.{u} b c d) ≫ homι F qr = _
    rw [whiskerLeft_id, Category.id_comp]
  have hpqr₁ : (homι F pq ⊗ₘ homι F r) ≫ limitComp F hF v y z =
      eComp SSet.{u} a c d ≫ homι F pqr := by
    erw [limitComp_homι F hF pq r rfl]
    change ((_ ◁ 𝟙 _) ≫ eComp SSet.{u} a c d) ≫ homι F pqr = _
    rw [whiskerLeft_id, Category.id_comp]
  have hpqr₂ : (homι F p ⊗ₘ homι F qr) ≫ limitComp F hF v x z =
      eComp SSet.{u} a b d ≫ homι F pqr := by
    erw [limitComp_homι F hF p qr rfl]
    change ((_ ◁ 𝟙 _) ≫ eComp SSet.{u} a b d) ≫ homι F pqr = _
    rw [whiskerLeft_id, Category.id_comp]
  have hL : (eComp SSet.{u} a b c ≫ homι F pq) ⊗ₘ homι F r =
      (eComp SSet.{u} a b c ▷ (c ⟶[SSet.{u}] d)) ≫ (homι F pq ⊗ₘ homι F r) := by
    change _ = (eComp SSet.{u} a b c ⊗ₘ 𝟙 _) ≫ _
    erw [tensorHom_comp_tensorHom, Category.id_comp]
  have hR : homι F p ⊗ₘ (eComp SSet.{u} b c d ≫ homι F qr) =
      ((a ⟶[SSet.{u}] b) ◁ eComp SSet.{u} b c d) ≫ (homι F p ⊗ₘ homι F qr) := by
    change _ = (𝟙 _ ⊗ₘ eComp SSet.{u} b c d) ≫ _
    erw [tensorHom_comp_tensorHom, Category.id_comp]
  change (homι F p ⊗ₘ (homι F q ⊗ₘ homι F r)) ≫ _ = _
  erw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, hpq,
    tensorHom_comp_whiskerLeft_assoc, hqr, hL, hR, Category.assoc, Category.assoc, hpqr₁, hpqr₂]
  exact e_assoc_assoc SSet.{u} a b c d (homι F pqr)

/-- The simplicial category built from the actual object and Hom colimits. -/
def filteredColimit (hF : InjectiveOnObjects F) : SCat.{u} :=
  @EnrichedCat.of SSet.{u} _ _ (Obj F)
    { Hom := limitHom F
      id := limitId F
      comp := limitComp F hF
      id_comp := limit_id_comp F hF
      comp_id := limit_comp_id F hF
      assoc := limit_assoc F hF }

private def stageLeg (hF : InjectiveOnObjects F) (n : J) :
    F.obj n ⟶ filteredColimit F hF where
  obj := objι F n
  map a b := homι F ⟨a, b, rfl, rfl⟩
  map_id a := (limitId_eq_stageId F hF a rfl).symm
  map_comp a b c := by
    let p : Representatives F n (objι F n a) (objι F n b) := ⟨a, b, rfl, rfl⟩
    let q : Representatives F n (objι F n b) (objι F n c) := ⟨b, c, rfl, rfl⟩
    change eComp SSet.{u} a b c ≫ homι F (p.comp F q) =
      (homι F p ⊗ₘ homι F q) ≫ limitComp F hF _ _ _
    erw [limitComp_homι F hF p q rfl]
    change _ = ((_ ◁ 𝟙 _) ≫ eComp SSet.{u} a b c) ≫ homι F (p.comp F q)
    rw [whiskerLeft_id, Category.id_comp]

omit [IsFiltered J] in
private theorem homι_transport {n : J} {x y x' y' : Obj F} {a b : F.obj n}
    (ha : objι F n a = x) (hb : objι F n b = y) (ex : x = x') (ey : y = y') :
    homι F ⟨a, b, ha, hb⟩ ≫ eqToHom (congrArg₂ (limitHom F) ex ey) =
      homι F ⟨a, b, ha.trans ex, hb.trans ey⟩ := by
  cases ex
  cases ey
  exact Category.comp_id _

/-- The colimit cocone with its original object and Hom inclusions. -/
def filteredCocone (hF : InjectiveOnObjects F) : Cocone F where
  pt := filteredColimit F hF
  ι.app := stageLeg F hF
  ι.naturality n m f := by
    refine EnrichedFunctor.ext SSet.{u} (objι_map F f) ?_
    intro a b
    change ((F.map f).map a b ≫ homι F ⟨(F.map f).obj a, (F.map f).obj b, rfl, rfl⟩) ≫
      eqToHom _ = 𝟙 _ ≫ homι F ⟨a, b, rfl, rfl⟩
    rw [Category.assoc, Category.id_comp]
    let p : Representatives F n (objι F n a) (objι F n b) := ⟨a, b, rfl, rfl⟩
    have h := homι_transport F (a := (F.map f).obj a) (b := (F.map f).obj b) rfl rfl
      (objι_map F f a) (objι_map F f b)
    exact (congrArg ((F.map f).map a b ≫ ·) h).trans (homι_map F f p)

private abbrev objDesc (S : Cocone F) : Obj F → S.pt :=
  colimit.desc (F ⋙ objects) (objects.mapCocone S)

omit [IsFiltered J] in
private theorem objDesc_objι (S : Cocone F) (n : J) (a : F.obj n) :
    objDesc F S (objι F n a) = (S.ι.app n).obj a :=
  ConcreteCategory.congr_hom (colimit.ι_desc (objects.mapCocone S) n) a

private def descAt (S : Cocone F) (n : J) (x y : Obj F) :
    stageHom F n x y ⟶ (objDesc F S x ⟶[SSet.{u}] objDesc F S y) where
  app d := TypeCat.ofHom fun ⟨p, a⟩ => (homMap (S.ι.app n)
    ((objDesc_objι F S n p.source).symm.trans (congrArg (objDesc F S) p.source_eq))
    ((objDesc_objι F S n p.target).symm.trans (congrArg (objDesc F S) p.target_eq))).app d a
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨p, a⟩
    exact ConcreteCategory.congr_hom ((homMap (S.ι.app n)
      ((objDesc_objι F S n p.source).symm.trans (congrArg (objDesc F S) p.source_eq))
      ((objDesc_objι F S n p.target).symm.trans (congrArg (objDesc F S) p.target_eq))).naturality f) a

omit [IsFiltered J] in
private theorem stageι_descAt (S : Cocone F) {n : J} {x y : Obj F}
    (p : Representatives F n x y) :
    stageι F p ≫ descAt F S n x y = homMap (S.ι.app n)
      ((objDesc_objι F S n p.source).symm.trans (congrArg (objDesc F S) p.source_eq))
      ((objDesc_objι F S n p.target).symm.trans (congrArg (objDesc F S) p.target_eq)) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private def homDescCocone (S : Cocone F) (x y : Obj F) : Cocone (homStages F x y) where
  pt := objDesc F S x ⟶[SSet.{u}] objDesc F S y
  ι.app n := descAt F S n x y
  ι.naturality n m f := by
    apply stageHom_hom_ext F
    intro p
    change stageι F p ≫ stageMap F f ≫ descAt F S m x y =
      stageι F p ≫ descAt F S n x y ≫ 𝟙 _
    erw [stageι_map_map_assoc F f p, Category.assoc,
      stageι_descAt F S (p.map F f), Category.comp_id, stageι_descAt F S p]
    have e := homMap_comp (S.w f) (a := p.source) (b := p.target)
      rfl rfl
      ((objDesc_objι F S m (p.map F f).source).symm.trans
        (congrArg (objDesc F S) (p.map F f).source_eq))
      ((objDesc_objι F S m (p.map F f).target).symm.trans
        (congrArg (objDesc F S) (p.map F f).target_eq))
      ((objDesc_objι F S n p.source).symm.trans (congrArg (objDesc F S) p.source_eq))
      ((objDesc_objι F S n p.target).symm.trans (congrArg (objDesc F S) p.target_eq))
    exact (congrArg (· ≫ _) (homMap_refl (F.map f) p.source p.target).symm).trans e

private def homDesc (S : Cocone F) (x y : Obj F) :
    limitHom F x y ⟶ (objDesc F S x ⟶[SSet.{u}] objDesc F S y) :=
  colimit.desc (homStages F x y) (homDescCocone F S x y)

omit [IsFiltered J] in
@[reassoc]
private theorem homι_desc (S : Cocone F) {n : J} {x y : Obj F}
    (p : Representatives F n x y) :
    homι F p ≫ homDesc F S x y = homMap (S.ι.app n)
      ((objDesc_objι F S n p.source).symm.trans (congrArg (objDesc F S) p.source_eq))
      ((objDesc_objι F S n p.target).symm.trans (congrArg (objDesc F S) p.target_eq)) := by
  change (stageι F p ≫ colimit.ι (homStages F x y) n) ≫ colimit.desc _ _ = _
  erw [Category.assoc, colimit.ι_desc]
  exact stageι_descAt F S p

private theorem eId_homMap {C D : SCat.{u}} (f : C ⟶ D) {a : C} {b : D}
    (e : f.obj a = b) : eId SSet.{u} a ≫ homMap f e e = eId SSet.{u} b := by
  cases e
  exact (congrArg (eId SSet.{u} a ≫ ·) (homMap_refl f a a)).trans (f.map_id a)

omit [IsFiltered J] in
private theorem repComp_homMap {n : J} {x y z : Obj F} {D : SCat.{u}}
    (f : F.obj n ⟶ D) (p : Representatives F n x y) (q : Representatives F n y z)
    (e : p.target = q.source) {a b c : D}
    (ha : f.obj p.source = a) (hb : f.obj p.target = b)
    (hb' : f.obj q.source = b) (hc : f.obj q.target = c) :
    repComp F p q e ≫ homMap f ha hc =
      (homMap f ha hb ⊗ₘ homMap f hb' hc) ≫ eComp SSet.{u} a b c := by
  cases p
  cases q
  cases e
  cases ha
  cases hb
  cases hc
  change ((_ ◁ 𝟙 _) ≫ eComp SSet.{u} _ _ _) ≫ _ = _
  erw [whiskerLeft_id, Category.id_comp, homMap_refl, homMap_refl, homMap_refl]
  exact f.map_comp _ _ _

private def filteredDesc (hF : InjectiveOnObjects F) (S : Cocone F) :
    filteredColimit F hF ⟶ S.pt where
  obj := objDesc F S
  map := homDesc F S
  map_id x := by
    obtain ⟨n, a, ha⟩ := jointly_surjective_objι F x
    change limitId F x ≫ homDesc F S x x = _
    erw [limitId_eq_stageId F hF a ha]
    change eId SSet.{u} a ≫ homι F (diagonalRep F a ha) ≫ homDesc F S x x = _
    erw [homι_desc]
    exact eId_homMap (S.ι.app n) _
  map_comp x y z := by
    change limitComp F hF x y z ≫ homDesc F S x z =
      (homDesc F S x y ⊗ₘ homDesc F S y z) ≫ eComp SSet.{u} _ _ _
    apply homιTensor_hom_ext F
    intro n p q
    let e := injective_objι F hF n (p.target_eq.trans q.source_eq.symm)
    erw [limitComp_homι_assoc F hF p q e, Category.assoc, homι_desc, tensorHom_comp_tensorHom_assoc,
      homι_desc, homι_desc]
    exact repComp_homMap F (S.ι.app n) p q e _ _ _ _

private theorem homMap_comp_eqToHom {C D : SCat.{u}} (f : C ⟶ D)
    {a b : C} {c d c' d' : D} (ha : f.obj a = c) (hb : f.obj b = d)
    (hc : c = c') (hd : d = d') :
    homMap f ha hb ≫ eqToHom (congrArg₂ (EnrichedCategory.Hom (V := SSet.{u})) hc hd) =
      homMap f (ha.trans hc) (hb.trans hd) := by
  cases hc
  cases hd
  exact Category.comp_id _

/-- The object and Hom colimits assemble to the colimit of the given diagram
in the category of simplicial categories. -/
def isColimitFilteredCocone (hF : InjectiveOnObjects F) :
    IsColimit (filteredCocone F hF) where
  desc := filteredDesc F hF
  fac S n := by
    refine EnrichedFunctor.ext SSet.{u} (objDesc_objι F S n) ?_
    intro a b
    let p : Representatives F n (objι F n a) (objι F n b) := ⟨a, b, rfl, rfl⟩
    change (homι F p ≫ homDesc F S _ _) ≫ eqToHom _ = (S.ι.app n).map a b
    erw [homι_desc F S p, homMap_comp_eqToHom _ _ _
      (objDesc_objι F S n a) (objDesc_objι F S n b), homMap_refl]
  uniq S m hm := by
    have ho (x : Obj F) : m.obj x = objDesc F S x := by
      obtain ⟨n, a, rfl⟩ := jointly_surjective_objι F x
      rw [objDesc_objι F S n a]
      exact congrArg (fun f : F.obj n ⟶ S.pt => f.obj a) (hm n)
    refine EnrichedFunctor.ext SSet.{u} ho ?_
    intro x y
    change homMap m (ho x) (ho y) = homDesc F S x y
    apply homι_hom_ext F
    intro n p
    let ha : objι F n p.source = x := p.source_eq
    let hb : objι F n p.target = y := p.target_eq
    have e : homMap (stageLeg F hF n) ha hb = homι F p := by
      change homι F ⟨p.source, p.target, rfl, rfl⟩ ≫ eqToHom _ = homι F p
      exact homι_transport F rfl rfl ha hb
    erw [homι_desc F S p, ← e]
    exact homMap_comp (hm n) ha hb (ho x) (ho y) _ _

private def homDescCoconeIsColimit (hF : InjectiveOnObjects F)
    (S : Cocone F) (hS : IsColimit S) (x y : Obj F) :
    IsColimit (homDescCocone F S x y) := by
  let e := (isColimitFilteredCocone F hF).coconePointUniqueUpToIso hS
  have h := CoherentWeight.isIso_homMap_iso e (x := x) (y := y) (s := objDesc F S x)
    (t := objDesc F S y) rfl rfl
  have hIso : IsIso (homDesc F S x y) := by
    change IsIso (homDesc F S x y ≫ 𝟙 _) at h
    simpa only [Category.comp_id] using h
  exact (colimit.isColimit (homStages F x y)).ofIsoColimit
    (Cocone.ext (@asIso _ _ _ _ (homDesc F S x y) hIso)
      (fun n ↦ colimit.ι_desc (homDescCocone F S x y) n))

private theorem stageι_isIso (hF : InjectiveOnObjects F) {n : J} {x y : Obj F}
    (p : Representatives F n x y) : IsIso (stageι F p) := by
  have h (d : SimplexCategoryᵒᵖ) : IsIso ((stageι F p).app d) := by
    apply (CategoryTheory.isIso_iff_bijective _).2
    constructor
    · intro a b h
      change (⟨p, a⟩ : Σ r : Representatives F n x y, (r.source ⟶[SSet.{u}] r.target).obj d) =
        ⟨p, b⟩ at h
      injection h
    · rintro ⟨q, a⟩
      obtain rfl := representatives_eq F hF q p
      exact ⟨a, rfl⟩
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h

/-- The image of a marked object at a later stage. -/
abbrev tailObject {n : J} (a : F.obj n) (k : Under n) : F.obj k.right :=
  (F.map k.hom).obj a

private def tailRep {n : J} (a b : F.obj n) (k : Under n) :
    Representatives F k.right (objι F n a) (objι F n b) :=
  (⟨a, b, rfl, rfl⟩ : Representatives F n (objι F n a) (objι F n b)).map F
    k.hom

private def tailStageIso (hF : InjectiveOnObjects F) {n : J} (a b : F.obj n) (k : Under n) :
    (tailObject F a k ⟶[SSet.{u}] tailObject F b k) ≅
      (Under.forget n ⋙ homStages F (objι F n a) (objι F n b)).obj k :=
  @asIso _ _ _ _ (stageι F (tailRep F a b k)) (stageι_isIso F hF (tailRep F a b k))

/-- The diagram of the original Homs after stage `n`, on the actual images of
`a` and `b` at each later stage. -/
def tailHoms (hF : InjectiveOnObjects F) {n : J} (a b : F.obj n) : Under n ⥤ SSet.{u} :=
  (Under.forget n ⋙ homStages F (objι F n a) (objι F n b)).copyObj
    (fun k ↦ tailObject F a k ⟶[SSet.{u}] tailObject F b k)
    (fun k ↦ (tailStageIso F hF a b k).symm)

private def tailIso (hF : InjectiveOnObjects F) {n : J} (a b : F.obj n) :
    tailHoms F hF a b ≅ Under.forget n ⋙ homStages F (objι F n a) (objι F n b) :=
  ((Under.forget n ⋙ homStages F (objι F n a) (objι F n b)).isoCopyObj _ _).symm

omit [IsFiltered J] in
/-- Transport of a fixed stage object respects the actual transition maps. -/
theorem tailObject_map {n : J} (a : F.obj n) {i j : Under n} (f : i ⟶ j) :
    (F.map ((Under.forget n).map f)).obj (tailObject F a i) = tailObject F a j :=
  congrArg (fun t : F.obj n ⟶ F.obj j.right => t.obj a)
    ((F.map_comp i.hom ((Under.forget n).map f)).symm.trans
      (congrArg F.map (Under.w f)))

private theorem tailHoms_map' (hF : InjectiveOnObjects F) {n : J} (a b : F.obj n) {i j : Under n} (f : i ⟶ j) :
    (tailHoms F hF a b).map f = homMap (F.map ((Under.forget n).map f))
      (tailObject_map F a f) (tailObject_map F b f) := by
  have hIso := stageι_isIso F hF (tailRep F a b j)
  apply (cancel_mono (stageι F (tailRep F a b j))).mp
  have e := (tailIso F hF a b).hom.naturality f
  change (tailHoms F hF a b).map f ≫ stageι F (tailRep F a b j) =
    stageι F (tailRep F a b i) ≫ stageMap F ((Under.forget n).map f) at e
  exact e.trans (stageι_map F ((Under.forget n).map f) _ _ _ _)

/-- At a later stage the tail diagram has the original enriched Hom. -/
theorem tailHoms_obj (hF : InjectiveOnObjects F) {n : J} (a b : F.obj n) (k : Under n) :
    (tailHoms F hF a b).obj k = (tailObject F a k ⟶[SSet.{u}] tailObject F b k) := by
  unfold tailHoms
  exact Functor.copyObj_obj _ _ _ k

/-- The original maps on Homs, with just the two transports from composing
the stage transition maps. -/
theorem tailHoms_map (hF : InjectiveOnObjects F) {n : J} (a b : F.obj n) {i j : Under n} (f : i ⟶ j) :
    eqToHom (tailHoms_obj F hF a b i).symm ≫ (tailHoms F hF a b).map f ≫
      eqToHom (tailHoms_obj F hF a b j) =
      homMap (F.map ((Under.forget n).map f)) (tailObject_map F a f) (tailObject_map F b f) := by
  change 𝟙 _ ≫ (tailHoms F hF a b).map f ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, tailHoms_map']

private abbrev tailCoconeBeforeTransport (hF : InjectiveOnObjects F) (S : Cocone F)
    {n : J} (a b : F.obj n) : Cocone (tailHoms F hF a b) :=
  (Cocone.precompose (tailIso F hF a b).hom).obj
    ((homDescCocone F S (objι F n a) (objι F n b)).whisker (Under.forget n))

/-- The actual Hom cocone of a given filtered colimit cocone, based at
the original stage images of `a` and `b`. -/
def tailHomCocone (hF : InjectiveOnObjects F) (S : Cocone F)
    {n : J} (a b : F.obj n) : Cocone (tailHoms F hF a b) :=
  (tailCoconeBeforeTransport F hF S a b).extend
    (eqToHom (congrArg₂ (EnrichedCategory.Hom (V := SSet.{u}))
      (objDesc_objι F S n a) (objDesc_objι F S n b)))

private theorem tailHomCocone_ι_app' (hF : InjectiveOnObjects F) (S : Cocone F)
    {n : J} (a b : F.obj n) (k : Under n) :
    (tailHomCocone F hF S a b).ι.app k =
      homMap (S.ι.app k.right)
        (congrArg (fun f : F.obj n ⟶ S.pt => f.obj a) (S.w k.hom))
        (congrArg (fun f : F.obj n ⟶ S.pt => f.obj b) (S.w k.hom)) := by
  change (stageι F (tailRep F a b k) ≫ descAt F S k.right (objι F n a) (objι F n b)) ≫
    eqToHom (congrArg₂ (EnrichedCategory.Hom (V := SSet.{u}))
      (objDesc_objι F S n a) (objDesc_objι F S n b)) = _
  erw [stageι_descAt F S (tailRep F a b k), homMap_comp_eqToHom _ _ _
    (objDesc_objι F S n a) (objDesc_objι F S n b)]
  rfl

/-- The point of the tail Hom cocone is the actual enriched Hom in the specified cocone. -/
theorem tailHomCocone_pt (hF : InjectiveOnObjects F) (S : Cocone F) {n : J} (a b : F.obj n) :
    (tailHomCocone F hF S a b).pt = ((S.ι.app n).obj a ⟶[SSet.{u}] (S.ι.app n).obj b) := by
  unfold tailHomCocone
  exact Cocone.extend_pt _ _

/-- The legs are the actual enriched maps of the given cocone, with their
endpoint images identified with the original stage images. -/
theorem tailHomCocone_ι_app (hF : InjectiveOnObjects F) (S : Cocone F)
    {n : J} (a b : F.obj n) (k : Under n) :
    eqToHom (tailHoms_obj F hF a b k).symm ≫ (tailHomCocone F hF S a b).ι.app k ≫
      eqToHom (tailHomCocone_pt F hF S a b) =
      homMap (S.ι.app k.right)
        (congrArg (fun f : F.obj n ⟶ S.pt => f.obj a) (S.w k.hom))
        (congrArg (fun f : F.obj n ⟶ S.pt => f.obj b) (S.w k.hom)) := by
  change 𝟙 _ ≫ (tailHomCocone F hF S a b).ι.app k ≫ 𝟙 _ = _
  erw [Category.id_comp, Category.comp_id, tailHomCocone_ι_app']

/-- The literal ordered Hom of any filtered colimit is the colimit of the
tail diagram with its actual enriched cocone maps. -/
def isColimitTailHomCocone (hF : InjectiveOnObjects F) (S : Cocone F) (hS : IsColimit S)
    {n : J} (a b : F.obj n) : IsColimit (tailHomCocone F hF S a b) := by
  let c := homDescCocone F S (objι F n a) (objι F n b)
  have h := (Functor.Final.isColimitWhiskerEquiv (Under.forget n) c).symm
    (homDescCoconeIsColimit F hF S hS (objι F n a) (objι F n b))
  have h' := (IsColimit.precomposeHomEquiv (tailIso F hF a b) (c.whisker (Under.forget n))).symm h
  exact h'.ofIsoColimit (Cocone.ext (eqToIso (congrArg₂ (EnrichedCategory.Hom (V := SSet.{u}))
    (objDesc_objι F S n a) (objDesc_objι F S n b))) (fun _ ↦ rfl))

/-- Any two objects in a filtered colimit are jointly represented at one
stage, via the given cocone legs. -/
theorem exists_stage_pair (hF : InjectiveOnObjects F) (S : Cocone F) (hS : IsColimit S)
    (x y : S.pt) :
    ∃ (n : J) (a b : F.obj n), (S.ι.app n).obj a = x ∧ (S.ι.app n).obj b = y := by
  let e := (isColimitFilteredCocone F hF).coconePointUniqueUpToIso hS
  obtain ⟨n, a, b, ha, hb⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (colimit.isColimit (F ⋙ objects)) (e.inv.obj x) (e.inv.obj y)
  refine ⟨n, a, b, ?_, ?_⟩
  · rw [← objDesc_objι F S n a]
    exact (congrArg e.hom.obj ha).trans (congrArg (fun f : S.pt ⟶ S.pt ↦ f.obj x) e.inv_hom_id)
  · rw [← objDesc_objι F S n b]
    exact (congrArg e.hom.obj hb).trans (congrArg (fun f : S.pt ⟶ S.pt ↦ f.obj y) e.inv_hom_id)

variable {F} {G : J ⥤ SCat.{u}}

omit [IsFiltered J] in
private theorem tailObject_naturality (η : F ⟶ G) {n : J} (a : F.obj n) (k : Under n) :
    (η.app k.right).obj (tailObject F a k) = tailObject G ((η.app n).obj a) k :=
  congrArg (fun t : F.obj n ⟶ G.obj k.right => t.obj a)
    (η.naturality k.hom)

private def tailHomComparison (hF : InjectiveOnObjects F) (hG : InjectiveOnObjects G)
    (η : F ⟶ G) {n : J} (a b : F.obj n) :
    tailHoms F hF a b ⟶ tailHoms G hG ((η.app n).obj a) ((η.app n).obj b) where
  app k := homMap (η.app k.right) (tailObject_naturality η a k) (tailObject_naturality η b k)
  naturality i j f := by
    erw [tailHoms_map' F hF a b f, tailHoms_map' G hG ((η.app n).obj a) ((η.app n).obj b) f]
    let h (l : F.obj n) :=
      (congrArg (G.map ((Under.forget n).map f)).obj (tailObject_naturality η l i)).trans
        (tailObject_map G ((η.app n).obj l) f)
    exact (homMap_comp (η.naturality ((Under.forget n).map f)) _ _ _ _ (h a) (h b)).trans
      (homMap_comp rfl _ _ _ _ (h a) (h b)).symm

private theorem tailHomComparison_comm (hF : InjectiveOnObjects F) (hG : InjectiveOnObjects G)
    (η : F ⟶ G) (S : Cocone F) (T : Cocone G) (δ : S.pt ⟶ T.pt)
    (w : ∀ n, S.ι.app n ≫ δ = η.app n ≫ T.ι.app n) {n : J} (a b : F.obj n)
    (k : Under n) :
    (tailHomCocone F hF S a b).ι.app k ≫ homMap δ
      (congrArg (fun f : F.obj n ⟶ T.pt => f.obj a) (w n))
      (congrArg (fun f : F.obj n ⟶ T.pt => f.obj b) (w n)) =
    (tailHomComparison hF hG η a b).app k ≫
      (tailHomCocone G hG T ((η.app n).obj a) ((η.app n).obj b)).ι.app k := by
  erw [tailHomCocone_ι_app' F hF S a b k,
    tailHomCocone_ι_app' G hG T ((η.app n).obj a) ((η.app n).obj b) k]
  change _ = homMap (η.app k.right) (tailObject_naturality η a k)
    (tailObject_naturality η b k) ≫ _
  let h (l : F.obj n) : (η.app k.right ≫ T.ι.app k.right).obj (tailObject F l k) =
      (η.app n ≫ T.ι.app n).obj l :=
    (congrArg (T.ι.app k.right).obj (tailObject_naturality η l k)).trans
      (congrArg (fun f : G.obj n ⟶ T.pt => f.obj ((η.app n).obj l))
        (T.w k.hom))
  exact (homMap_comp (w k.right) _ _ _ _ (h a) (h b)).trans
    (homMap_comp rfl _ _ _ _ (h a) (h b)).symm

open LeanFormalizations.Quasicategories.SimplicialComponents

/-- Levelwise geometric equivalence implies geometric equivalence of the actual
comparison of filtered colimits of simplicial categories. -/
theorem isGeometricEquivalence_of_filteredColimit (hF : InjectiveOnObjects F)
    (hG : InjectiveOnObjects G) (η : F ⟶ G) (S : Cocone F) (T : Cocone G)
    (hS : IsColimit S) (hT : IsColimit T) (δ : S.pt ⟶ T.pt)
    (w : ∀ n, S.ι.app n ≫ δ = η.app n ≫ T.ι.app n)
    (hη : ∀ n, SimplicialFunctor.IsGeometricEquivalence (η.app n)) :
    SimplicialFunctor.IsGeometricEquivalence δ := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff δ).2
  constructor
  · apply (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory δ).2
    intro x y
    obtain ⟨n, a, b, rfl, rfl⟩ := exists_stage_pair F hF S hS x y
    let τ := tailHomComparison hF hG η a b
    let hx := congrArg (fun f : F.obj n ⟶ T.pt => f.obj a) (w n)
    let hy := congrArg (fun f : F.obj n ⟶ T.pt => f.obj b) (w n)
    have h : IsIso (toKanHomotopyCategory.map (homMap δ hx hy)) :=
      isIso_toKanHomotopyCategory_map_of_filtered_isColimit τ
        (isColimitTailHomCocone F hF S hS a b)
        (isColimitTailHomCocone G hG T hT ((η.app n).obj a) ((η.app n).obj b))
        (homMap δ hx hy) (tailHomComparison_comm hF hG η S T δ w a b) (by
          intro k
          have ff := (SimplicialFunctor.isGeometricEquivalence_iff _).1 (hη k.right)
          have u := (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 ff.1
            (tailObject F a k) (tailObject F b k)
          change IsIso (toKanHomotopyCategory.map (homMap (η.app k.right)
            (tailObject_naturality η a k) (tailObject_naturality η b k)))
          unfold homMap
          rw [Functor.map_comp, isIso_comp_right_iff]
          exact u)
    unfold homMap at h
    rw [Functor.map_comp, isIso_comp_right_iff] at h
    exact h
  · constructor
    intro y
    obtain ⟨n, b, _, hb, _⟩ := exists_stage_pair G hG T hT (show T.pt from y) (show T.pt from y)
    have es := (SimplicialFunctor.isGeometricEquivalence_iff _).1 (hη n)
    obtain ⟨a, ⟨e⟩⟩ := es.2.mem_essImage (of b)
    refine ⟨of ((S.ι.app n).obj (show F.obj n from a)), ⟨?_⟩⟩
    let ha := congrArg (fun f : F.obj n ⟶ T.pt => f.obj (show F.obj n from a)) (w n)
    exact eqToIso (congrArg of ha) ≪≫ (componentFunctor (T.ι.app n)).mapIso e ≪≫
      eqToIso (congrArg of hb)

end HigherToposTheory.SimplicialCategoryFilteredColimits
