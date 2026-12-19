module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Coproducts of small simplicial categories

For a family of small simplicial categories, an object of the coproduct has
its summand index and its original object. A simplex of a Hom has two
endpoints in one summand and its original Hom simplex there.

The case of adjoining isolated objects is the first generating cofibration
case in the proof of [HTT Proposition A.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=877).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace SimplicialCategoryCoproduct

variable {I : Type u} (C : I → SmallSimplicialCategory.{u})

/-- The objects of the chosen coproduct. -/
abbrev Objects := Σ i, C i

/-- A Hom simplex retains its original summand endpoints and simplex. -/
inductive HomSimplex (d : SimplexCategoryᵒᵖ) : Objects C → Objects C → Type u where
  | mk {i : I} {x y : C i} (f : (x ⟶[SSet.{u}] y).obj d) :
      HomSimplex d ⟨i, x⟩ ⟨i, y⟩

/-- The original simplicial Hom in a common summand, empty between summands. -/
@[expose]
def hom (x y : Objects C) : SSet.{u} where
  obj d := HomSimplex C d x y
  map f := TypeCat.ofHom (by
    intro a
    cases a with
    | @mk i a b g => exact .mk ((a ⟶[SSet.{u}] b).map f g))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f⟩
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨h⟩
    simp

/-- The given summand Hom identifies with the corresponding coproduct Hom. -/
@[expose]
def homIso (i : I) (x y : C i) :
    (x ⟶[SSet.{u}] y) ≅ hom C ⟨i, x⟩ ⟨i, y⟩ where
  hom := { app d := TypeCat.ofHom (fun f : (x ⟶[SSet.{u}] y).obj d => HomSimplex.mk f)
           naturality _ _ _ := rfl }
  inv := { app d := TypeCat.ofHom (by rintro ⟨f⟩; exact f)
           naturality _ _ _ := by
             apply ConcreteCategory.hom_ext
             rintro ⟨f⟩
             rfl }
  hom_inv_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro f
    rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f⟩
    rfl

/-- There are no Hom simplices between distinct summands. -/
noncomputable def isInitial_hom_of_ne {x y : Objects C} (h : x.1 ≠ y.1) : IsInitial (hom C x y) :=
  SSet.isInitialOfNotNonempty (by
    rintro ⟨f⟩
    cases f
    exact h rfl)

@[expose]
def homId (x : Objects C) : 𝟙_ SSet.{u} ⟶ hom C x x :=
  eId SSet.{u} x.2 ≫ (homIso C x.1 x.2 x.2).hom

@[expose]
def homComp (x y z : Objects C) : hom C x y ⊗ hom C y z ⟶ hom C x z where
  app d := TypeCat.ofHom (by
    rintro ⟨⟨f⟩, ⟨g⟩⟩
    exact HomSimplex.mk ((eComp SSet.{u} _ _ _).app d (f, g)))
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨f⟩, ⟨g⟩⟩
    apply congrArg HomSimplex.mk
    exact congr($( (eComp SSet.{u} _ _ _).naturality k) (f, g))

/-- The disjoint union with the original compositions in each summand. -/
@[expose, instance_reducible]
def enrichment : EnrichedCategory SSet.{u} (Objects C) where
  Hom := hom C
  id := homId C
  comp := homComp C
  id_comp x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f⟩
    apply congrArg HomSimplex.mk
    exact congr($(e_id_comp SSet.{u} _ _).app d f)
  comp_id x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f⟩
    apply congrArg HomSimplex.mk
    exact congr($(e_comp_id SSet.{u} _ _).app d f)
  assoc w x y z := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨f⟩, ⟨g⟩, ⟨h⟩⟩
    apply congrArg HomSimplex.mk
    exact congr($(e_assoc SSet.{u} _ _ _ _).app d (f, g, h))

/-- The chosen small simplicial category of the coproduct. -/
@[expose]
def obj : SmallSimplicialCategory.{u} :=
  letI := enrichment C
  EnrichedCat.of SSet.{u} (Objects C)

/-- The inclusion of a summand uses its original objects and Hom simplices. -/
@[expose]
def ι (i : I) : C i ⟶ obj C where
  obj x := ⟨i, x⟩
  map x y := (homIso C i x y).hom
  map_id _ := rfl
  map_comp x y z := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    rfl

variable {D : SmallSimplicialCategory.{u}}

/-- Glue the original enriched functors over the disjoint summands. -/
@[expose]
def desc (F : ∀ i, C i ⟶ D) : obj C ⟶ D where
  obj x := (F x.1).obj x.2
  map x y := {
    app d := TypeCat.ofHom (by
      intro a
      cases a with
      | @mk i a b g => exact ((F i).map a b).app d g)
    naturality d e f := by
      apply ConcreteCategory.hom_ext
      intro a
      cases a with
      | @mk i a b g => exact congr($(((F i).map a b).naturality f) g) }
  map_id x := by
    obtain ⟨i, x⟩ := x
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro p
    exact congr($((F i).map_id x).app d p)
  map_comp x y z := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨f⟩, ⟨g⟩⟩
    exact congr($((F _).map_comp _ _ _).app d (f, g))

@[reassoc (attr := simp)]
theorem ι_desc (F : ∀ i, C i ⟶ D) (i : I) : ι C i ≫ desc C F = F i := by
  apply EnrichedFunctor.ext SSet.{u} (fun _ => rfl)
  intro a b
  erw [Category.comp_id]

private theorem map_eq_of_eq {A B : SmallSimplicialCategory.{u}} {F G : A ⟶ B}
    (h : F = G) (a b : A) :
    F.map a b ≫ eqToHom (congrArg₂ (fun x y : B ↦ x ⟶[SSet.{u}] y)
      (congrArg (fun f : A ⟶ B ↦ f.obj a) h) (congrArg (fun f : A ⟶ B ↦ f.obj b) h)) =
      G.map a b := by
  subst G
  exact Category.comp_id _

/-- Agreement on each summand implies equality of the enriched functors. -/
theorem hom_ext {F G : obj C ⟶ D}
    (h : ∀ i, ι C i ≫ F = ι C i ≫ G) : F = G := by
  let e (a : obj C) : F.obj a = G.obj a :=
    congrArg (fun f : C a.1 ⟶ D => f.obj a.2) (h a.1)
  apply EnrichedFunctor.ext SSet.{u} e
  intro a b
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  cases f with
  | @mk i a b f =>
    have hh := map_eq_of_eq (h i) a b
    exact congr($(hh).app d f)

/-- The disjoint union exhibits the given objects as a strict enriched coproduct. -/
def isColimit : IsColimit (Cofan.mk (obj C) (ι C)) :=
  Cofan.IsColimit.mk _ (fun s => desc C s.inj) (fun s => ι_desc C s.inj)
    (fun s _ fac => hom_ext C fun i => (fac i).trans (ι_desc C s.inj i).symm)

variable {C} {E : I → SmallSimplicialCategory.{u}}

/-- The induced coproduct functor applies the given functor in each summand. -/
@[expose]
def map (F : ∀ i, C i ⟶ E i) : obj C ⟶ obj E :=
  desc C (fun i => F i ≫ ι E i)

@[reassoc (attr := simp)]
theorem ι_map (F : ∀ i, C i ⟶ E i) (i : I) : ι C i ≫ map F = F i ≫ ι E i :=
  ι_desc C _ i

/-- On the canonical Hom spaces of a summand the comparison is the original Hom map. -/
@[reassoc]
theorem homIso_map (F : ∀ i, C i ⟶ E i) (i : I) (x y : C i) :
    (homIso C i x y).hom ≫ (map F).map ⟨i, x⟩ ⟨i, y⟩ =
      (F i).map x y ≫ (homIso E i ((F i).obj x) ((F i).obj y)).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  rfl

/-- A coproduct of locally geometric equivalences is locally a geometric equivalence. -/
theorem map_fullyFaithful (F : ∀ i, C i ⟶ E i)
    (hF : ∀ i, SimplicialFunctor.IsFullyFaithful (F i)) :
    SimplicialFunctor.IsFullyFaithful (map F) := by
  let L := simplicialGeometricWeakEquivalences.{u}.Q
  intro a b
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  by_cases hij : i = j
  · subst j
    change IsIso (L.map ((map F).map ⟨i, x⟩ ⟨i, y⟩))
    apply (isIso_comp_left_iff (L.map (homIso C i x y).hom) _).1
    erw [← L.map_comp, homIso_map, L.map_comp]
    have hOld : IsIso (L.map ((F i).map x y)) := hF i x y
    have hNew : IsIso (L.map (homIso E i ((F i).obj x) ((F i).obj y)).hom) :=
      L.map_isIso _
    exact IsIso.comp_isIso' hOld hNew
  · have : IsIso ((map F).map ⟨i, x⟩ ⟨j, y⟩) :=
      isIso_of_isInitial (isInitial_hom_of_ne C hij) (isInitial_hom_of_ne E hij) _
    infer_instance

/-- The coproduct map of a family of geometric equivalences is a geometric equivalence. -/
theorem map_isGeometricEquivalence (F : ∀ i, C i ⟶ E i)
    (hF : ∀ i, SimplicialFunctor.IsGeometricEquivalence (F i)) :
    SimplicialFunctor.IsGeometricEquivalence (map F) := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  refine ⟨map_fullyFaithful F (fun i => ((SimplicialFunctor.isGeometricEquivalence_iff _).1 (hF i)).1),
    ?_⟩
  constructor
  intro y
  change obj E at y
  obtain ⟨i, a⟩ := y
  have hi := ((SimplicialFunctor.isGeometricEquivalence_iff _).1 (hF i)).2
  obtain ⟨x, ⟨e⟩⟩ := hi.mem_essImage (SimplicialComponents.of.{u} a)
  exact ⟨SimplicialComponents.of.{u} (show obj C from ⟨i, x⟩),
    ⟨(SimplicialComponents.componentFunctor (ι E i)).mapIso e⟩⟩

/-- One object with its unit simplicial endomorphism space. -/
@[expose]
def singleton : SmallSimplicialCategory.{u} :=
  letI : EnrichedCategory SSet.{u} PUnit.{u + 1} :=
    { Hom _ _ := 𝟙_ SSet.{u}
      id _ := 𝟙 _
      comp _ _ _ := (λ_ _).hom
      id_comp _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
      comp_id _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
      assoc _ _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _ }
  EnrichedCat.of SSet.{u} PUnit.{u + 1}

/-- The discrete simplicial category on the given set of vertices. -/
abbrev discrete (J : Type u) : SmallSimplicialCategory.{u} :=
  obj (fun _ : J => singleton)

/-- The discrete simplicial category on the empty set is initial. -/
def emptyIsInitial : IsInitial (discrete PEmpty.{u + 1}) :=
  IsInitial.ofUniqueHom (fun _ => desc _ (fun i => nomatch i))
    (fun _ _ => hom_ext _ (fun i => nomatch i))

/-- The summand indexed by `none` is the old category. Each `some` index
is an isolated object. -/
@[expose]
def isolatedFamily (A : SmallSimplicialCategory.{u}) {J : Type u} (i : Option J) :
    SmallSimplicialCategory.{u} :=
  match i with
  | none => A
  | some _ => singleton

/-- Adjoin a set of isolated objects to a small simplicial category. -/
abbrev adjoinIsolated (A : SmallSimplicialCategory.{u}) (J : Type u) : SmallSimplicialCategory.{u} :=
  obj (isolatedFamily A (J := J))

/-- The map from the original category to its enlargement. -/
abbrev oldInclusion (A : SmallSimplicialCategory.{u}) (J : Type u) : A ⟶ adjoinIsolated A J :=
  ι (isolatedFamily A (J := J)) none

/-- The map of the discrete set of new objects to the enlarged category. -/
@[expose]
def isolatedInclusion (A : SmallSimplicialCategory.{u}) (J : Type u) :
    discrete J ⟶ adjoinIsolated A J :=
  desc _ (fun j => ι (isolatedFamily A) (some j))

@[reassoc (attr := simp)]
theorem ι_isolatedInclusion (A : SmallSimplicialCategory.{u}) {J : Type u} (j : J) :
    ι (fun _ : J => singleton) j ≫ isolatedInclusion A J = ι (isolatedFamily A) (some j) :=
  ι_desc _ _ j

/-- The adjoined category has the universal property of the coproduct of
the old category and the new discrete category. -/
def adjoinIsolatedIsColimit (A : SmallSimplicialCategory.{u}) (J : Type u) :
    IsColimit (BinaryCofan.mk (oldInclusion A J) (isolatedInclusion A J)) := by
  let lift {T : SmallSimplicialCategory.{u}} (f : A ⟶ T) (g : discrete J ⟶ T) :
      adjoinIsolated A J ⟶ T :=
    desc _ (fun i => match i with
      | none => f
      | some j => ι (fun _ : J => singleton) j ≫ g)
  have h₁ {T : SmallSimplicialCategory.{u}} (f : A ⟶ T) (g : discrete J ⟶ T) :
      oldInclusion A J ≫ lift f g = f := ι_desc _ _ none
  have h₂ {T : SmallSimplicialCategory.{u}} (f : A ⟶ T) (g : discrete J ⟶ T) :
      isolatedInclusion A J ≫ lift f g = g := by
    apply hom_ext
    intro j
    erw [← Category.assoc, ι_isolatedInclusion]
  refine BinaryCofan.IsColimit.mk _ (fun f g => lift f g) h₁ h₂ ?_
  intro T f g m hm₁ hm₂
  apply hom_ext
  rintro (_ | j)
  · exact hm₁.trans (h₁ f g).symm
  · change adjoinIsolated A J ⟶ T at m
    change isolatedInclusion A J ≫ m = g at hm₂
    have hm : ι (isolatedFamily A) (some j) ≫ m = ι (fun _ : J => singleton) j ≫ g := by
      erw [← ι_isolatedInclusion A j, Category.assoc, hm₂]
      rfl
    have hl : ι (isolatedFamily A) (some j) ≫ lift f g = ι (fun _ : J => singleton) j ≫ g := by
      erw [← ι_isolatedInclusion A j, Category.assoc, h₂ f g]
    exact hm.trans hl.symm

variable {A B : SmallSimplicialCategory.{u}}

@[expose]
def isolatedFamilyMap (F : A ⟶ B) {J : Type u} (i : Option J) :
    isolatedFamily A i ⟶ isolatedFamily B i :=
  match i with
  | none => F
  | some _ => 𝟙 _

/-- The induced map changes only the old category and fixes every new object. -/
@[expose]
def adjoinMap (F : A ⟶ B) (J : Type u) : adjoinIsolated A J ⟶ adjoinIsolated B J :=
  map (isolatedFamilyMap F (J := J))

@[reassoc (attr := simp)]
theorem oldInclusion_adjoinMap (F : A ⟶ B) (J : Type u) :
    oldInclusion A J ≫ adjoinMap F J = F ≫ oldInclusion B J :=
  ι_map _ none

@[reassoc (attr := simp)]
theorem isolatedInclusion_adjoinMap (F : A ⟶ B) (J : Type u) :
    isolatedInclusion A J ≫ adjoinMap F J = isolatedInclusion B J := by
  apply hom_ext
  intro j
  erw [← Category.assoc, ι_isolatedInclusion]

/-- The square with the old inclusion and the comparison adjoining isolated
objects is the actual cobase change. -/
theorem isPushout_adjoinMap (F : A ⟶ B) (J : Type u) :
    IsPushout (oldInclusion A J) F (adjoinMap F J) (oldInclusion B J) := by
  have t := IsPushout.of_isColimit_binaryCofan_of_isInitial (adjoinIsolatedIsColimit A J)
    emptyIsInitial
  have s := IsPushout.of_isColimit_binaryCofan_of_isInitial (adjoinIsolatedIsColimit B J)
    emptyIsInitial
  have h := emptyIsInitial.hom_ext (emptyIsInitial.to A ≫ F) (emptyIsInitial.to B)
  exact (h.symm ▸ (isolatedInclusion_adjoinMap F J).symm ▸ s).of_top
    (oldInclusion_adjoinMap F J) t

/-- Freely adjoining a set of isolated objects preserves geometric equivalences. -/
theorem adjoinMap_isGeometricEquivalence (F : A ⟶ B) (J : Type u)
    (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    SimplicialFunctor.IsGeometricEquivalence (adjoinMap F J) := by
  apply map_isGeometricEquivalence
  rintro (_ | j)
  · exact hF
  · apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
    constructor
    · intro a b
      change IsIso (simplicialGeometricWeakEquivalences.{u}.Q.map (𝟙 (a ⟶[SSet.{u}] b)))
      infer_instance
    · change (SimplicialComponents.componentFunctor (EnrichedFunctor.id SSet.{u} singleton)).EssSurj
      rw [SimplicialComponents.componentFunctor_id]
      exact Functor.essSurj_of_surj Function.surjective_id

end SimplicialCategoryCoproduct

end HigherToposTheory
