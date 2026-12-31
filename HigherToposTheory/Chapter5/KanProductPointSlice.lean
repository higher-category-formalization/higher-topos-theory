module

public import HigherToposTheory.Chapter5.KanEnrichedProducts
public import HigherToposTheory.Chapter2.OvercategoryCoproducts
public import HigherToposTheory.Chapter2.NervePointSlicePostcomposition
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter6.EtaleProductProjections

import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

/-!
# Point slices of products of Kan complexes

The point slice at the actual strict product is isomorphic to the overcategory of
the discrete family of factor vertices in the ambient nerve of spaces. The
comparison uses the actual enriched postcomposition maps and retains the common
prefix. The product identity cone is limiting, including for the empty family.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd toUnit)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {I : Type u}

/-- The simplicial mapping object of an enriched category. -/
public abbrev mapping {C : Type w} [Category.{u} C] [SimplicialCategory C]
    (X Y : C) : SSet.{u} := X ⟶[SSet.{u}] Y

/-- The enriched identity, regarded as a vertex of a mapping object. -/
public def mappingId {C : Type w} [Category.{u} C] [SimplicialCategory C]
    (X : C) : (𝟙_ SSet.{u}) ⟶ mapping X X :=
  eId SSet.{u} X

/-- Enriched composition, regarded as a map of simplicial sets. -/
public def mappingComp {C : Type w} [Category.{u} C] [SimplicialCategory C]
    (X Y Z : C) : mapping X Y ⊗ mapping Y Z ⟶ mapping X Z :=
  eComp SSet.{u} X Y Z

/-- Enriched postcomposition, regarded as a map of simplicial sets. -/
public def mappingWhiskerRight {C : Type w} [Category.{u} C] [SimplicialCategory C]
    {X X' Y : C} (f : X ⟶ X') : mapping X' Y ⟶ mapping X Y :=
  eHomWhiskerRight SSet.{u} f Y

/-- Enriched precomposition in the target, regarded as a map of simplicial sets. -/
public def mappingWhiskerLeft {C : Type w} [Category.{u} C] [SimplicialCategory C]
    (X : C) {Y Y' : C} (g : Y ⟶ Y') : mapping X Y ⟶ mapping X Y' :=
  eHomWhiskerLeft SSet.{u} X g

/-- The ordinary morphism of strict Kan products induced by coordinatewise maps. -/
def productMap {A B : I → KanCat.{u}} (f : ∀ i, A i ⟶ B i) :
    KanCat.product A ⟶ KanCat.product B :=
  ObjectProperty.homMk (show (∏ᶜ fun i ↦ (A i).obj) ⟶ (∏ᶜ fun i ↦ (B i).obj) from
    Limits.Pi.map (fun i ↦ (f i).hom))

/-- The actual projection of the ordinary product map. -/
@[reassoc]
theorem productMap_projection {A B : I → KanCat.{u}} (f : ∀ i, A i ⟶ B i) (i : I) :
    (productMap f).hom ≫ (KanCat.productProjection B i).hom =
      (KanCat.productProjection A i).hom ≫ (f i).hom :=
  Limits.Pi.map_π (fun j ↦ (f j).hom) i

@[reassoc]
theorem productMap_id (A : I → KanCat.{u}) :
    productMap (fun i ↦ 𝟙 (A i)) = 𝟙 (KanCat.product A) := by
  apply ObjectProperty.hom_ext
  change Limits.Pi.map (fun i ↦ 𝟙 (A i).obj) = 𝟙 _
  exact Limits.Pi.map_id

/-- Coordinatewise maps between two small products of Kan complexes, assembled
through the product cone on mapping objects. -/
def kanProductHomMap (A B : I → KanCat.{u}) :
    (∏ᶜ fun i ↦ mapping (A i).obj (B i).obj) ⟶
      mapping (KanCat.product A).obj (KanCat.product B).obj :=
  (Pi.lift (fun i ↦ Pi.π (fun j ↦ mapping (A j).obj (B j).obj) i ≫
    mappingWhiskerRight (KanCat.productProjection A i).hom) :
      (∏ᶜ fun i ↦ mapping (A i).obj (B i).obj) ⟶
        (∏ᶜ fun i ↦ mapping (KanCat.product A).obj (B i).obj)) ≫
    (KanCat.productHomIsoOfSSetEnriched (KanCat.product A).obj B).inv

set_option backward.isDefEq.respectTransparency false in
/-- The actual projection of the coordinatewise product map is enriched
postcomposition by the actual source projection. -/
@[reassoc]
theorem kanProductHomMap_projection (A B : I → KanCat.{u}) (i : I) :
    kanProductHomMap A B ≫
      mappingWhiskerLeft (KanCat.product A).obj (KanCat.productProjection B i).hom =
      Pi.π (fun j ↦ mapping (A j).obj (B j).obj) i ≫
        mappingWhiskerRight (KanCat.productProjection A i).hom := by
  simp only [mappingWhiskerLeft]
  rw [kanProductHomMap, Category.assoc,
    KanCat.productHomIsoOfSSetEnriched_inv_comp_projection, Pi.lift_comp_π]

private theorem eHomEquiv_comp_mappingWhiskerRight {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (eHomEquiv SSet.{u} g : (𝟙_ SSet.{u}) ⟶ mapping Y Z) ≫
      mappingWhiskerRight f = (eHomEquiv SSet.{u} (f ≫ g) : (𝟙_ SSet.{u}) ⟶ mapping X Z) := by
  rw [mappingWhiskerRight, eHomWhiskerRight, eHomEquiv_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem eHomEquiv_comp_mappingWhiskerLeft {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (eHomEquiv SSet.{u} f : (𝟙_ SSet.{u}) ⟶ mapping X Y) ≫
      mappingWhiskerLeft X g = (eHomEquiv SSet.{u} (f ≫ g) : (𝟙_ SSet.{u}) ⟶ mapping X Z) := by
  rw [mappingWhiskerLeft, eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal,
    rightUnitor_inv_comp_tensorHom_assoc]

/-- On ordinary maps, the coordinatewise product map is the ordinary product
map, as a vertex of the mapping simplicial set. -/
theorem kanProductHomMap_vertex (A B : I → KanCat.{u}) (f : ∀ i, A i ⟶ B i) :
    (Pi.lift (fun i ↦ (eHomEquiv SSet.{u} (f i).hom :
      (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj)) :
      (𝟙_ SSet.{u}) ⟶ (∏ᶜ fun i ↦ mapping (A i).obj (B i).obj)) ≫
        kanProductHomMap A B =
      (eHomEquiv (C := KanCat.{u}) SSet.{u} (productMap f) :
        (𝟙_ SSet.{u}) ⟶ mapping (KanCat.product A).obj (KanCat.product B).obj) := by
  apply (cancel_mono (KanCat.productHomIsoOfSSetEnriched (KanCat.product A).obj B).hom).mp
  apply Pi.hom_ext
  intro i
  have hp := KanCat.productHomIsoOfSSetEnriched_hom_π (KanCat.product A).obj B i
  have hproj : (productMap f).hom ≫ (KanCat.productProjection B i).hom =
      (KanCat.productProjection A i).hom ≫ (f i).hom := by
    exact productMap_projection f i
  calc
    _ = (Pi.lift (fun i ↦ (eHomEquiv SSet.{u} (f i).hom :
          (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj)) ≫ kanProductHomMap A B) ≫
        ((KanCat.productHomIsoOfSSetEnriched (KanCat.product A).obj B).hom ≫
          Pi.π (fun j ↦ mapping (KanCat.product A).obj (B j).obj) i) :=
      by simp only [Category.assoc]
    _ = (Pi.lift (fun i ↦ (eHomEquiv SSet.{u} (f i).hom :
          (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj)) ≫ kanProductHomMap A B) ≫
        mappingWhiskerLeft (KanCat.product A).obj
          (KanCat.productProjection B i).hom :=
      congrArg (fun k ↦ (Pi.lift (fun i ↦ (eHomEquiv SSet.{u} (f i).hom :
        (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj)) ≫ kanProductHomMap A B) ≫ k) hp
    _ = Pi.lift (fun i ↦ (eHomEquiv SSet.{u} (f i).hom :
          (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj)) ≫
        (kanProductHomMap A B ≫ mappingWhiskerLeft (KanCat.product A).obj
          (KanCat.productProjection B i).hom) :=
      by simp only [Category.assoc]
    _ = Pi.lift (fun i ↦ (eHomEquiv SSet.{u} (f i).hom :
          (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj)) ≫
        (Pi.π (fun j ↦ mapping (A j).obj (B j).obj) i ≫
          mappingWhiskerRight (KanCat.productProjection A i).hom) :=
      congrArg (fun k ↦ Pi.lift (fun i ↦ (eHomEquiv SSet.{u} (f i).hom :
        (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj)) ≫ k)
        (kanProductHomMap_projection A B i)
    _ = (Pi.lift (fun i ↦ (eHomEquiv SSet.{u} (f i).hom :
          (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj)) ≫
        Pi.π (fun j ↦ mapping (A j).obj (B j).obj) i) ≫
          mappingWhiskerRight (KanCat.productProjection A i).hom :=
      by simp only [Category.assoc]
    _ = (eHomEquiv SSet.{u} (f i).hom : (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (B i).obj) ≫
        mappingWhiskerRight (KanCat.productProjection A i).hom :=
      by rw [Pi.lift_comp_π]
    _ = (eHomEquiv SSet.{u} ((KanCat.productProjection A i).hom ≫ (f i).hom) :
        (𝟙_ SSet.{u}) ⟶ mapping (KanCat.product A).obj (B i).obj) :=
      (eHomEquiv_comp_mappingWhiskerRight _ _).symm
    _ = (eHomEquiv SSet.{u} ((productMap f).hom ≫ (KanCat.productProjection B i).hom) :
        (𝟙_ SSet.{u}) ⟶ mapping (KanCat.product A).obj (B i).obj) := by
      rw [hproj]
    _ = (eHomEquiv (C := KanCat.{u}) SSet.{u} (productMap f) :
        (𝟙_ SSet.{u}) ⟶ mapping (KanCat.product A).obj (KanCat.product B).obj) ≫
        mappingWhiskerLeft (KanCat.product A).obj
          (KanCat.productProjection B i).hom :=
      eHomEquiv_comp_mappingWhiskerLeft _ _
    _ = (eHomEquiv (C := KanCat.{u}) SSet.{u} (productMap f) :
        (𝟙_ SSet.{u}) ⟶ mapping (KanCat.product A).obj (KanCat.product B).obj) ≫
        ((KanCat.productHomIsoOfSSetEnriched (KanCat.product A).obj B).hom ≫
          Pi.π (fun j ↦ mapping (KanCat.product A).obj (B j).obj) i) :=
      congrArg (fun k ↦ (eHomEquiv (C := KanCat.{u}) SSet.{u} (productMap f) :
        (𝟙_ SSet.{u}) ⟶ mapping (KanCat.product A).obj (KanCat.product B).obj) ≫ k) hp.symm
    _ = _ := by simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The coordinatewise product map sends identities to the identity. -/
theorem kanProductHomMap_id (A : I → KanCat.{u}) :
    (Pi.lift (fun i ↦ mappingId (A i).obj) :
      (𝟙_ SSet.{u}) ⟶ (∏ᶜ fun i ↦ mapping (A i).obj (A i).obj)) ≫
        kanProductHomMap A A =
      mappingId (KanCat.product A).obj := by
  have hi (i : I) : (eHomEquiv SSet.{u} (𝟙 (A i) : A i ⟶ A i).hom :
      (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (A i).obj) = eId SSet.{u} (A i).obj := by
    change (eHomEquiv SSet.{u} (𝟙 (A i).obj) :
      (𝟙_ SSet.{u}) ⟶ mapping (A i).obj (A i).obj) = eId SSet.{u} (A i).obj
    exact eHomEquiv_id SSet.{u} (A i).obj
  have h := kanProductHomMap_vertex A A (fun i ↦ 𝟙 (A i))
  simp only [hi, productMap_id, eHomEquiv_id] at h
  convert h using 1 <;> rfl

/-- Internal mapping-object operation for product comparisons. -/
public def factorMap {J : Type u} [LinearOrder J]
    (F : I → EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u})
    (a b : SimplicialThickening J) (i : I) :
    (a ⟶[SSet.{u}] b) ⟶ mapping ((F i).obj a).obj ((F i).obj b).obj :=
  (F i).map a b

/-- The underlying mapping-object map of a product of enriched functors. -/
def kanEnrichedFunctorProductMap {J : Type u} [LinearOrder J]
    (F : I → EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u})
    (a b : SimplicialThickening J) :
    (a ⟶[SSet.{u}] b) ⟶
      mapping (KanCat.product (fun i ↦ (F i).obj a)).obj
        (KanCat.product (fun i ↦ (F i).obj b)).obj :=
  (Pi.lift (fun i ↦ factorMap F a b i) :
    (a ⟶[SSet.{u}] b) ⟶
      (∏ᶜ fun i ↦ mapping ((F i).obj a).obj ((F i).obj b).obj)) ≫
    kanProductHomMap (fun i ↦ (F i).obj a) (fun i ↦ (F i).obj b)

private theorem kanEnrichedFunctorProductMap_projection_aux {J : Type u} [LinearOrder J]
    (F : I → EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u})
    (a b : SimplicialThickening J) (i : I) :
    kanEnrichedFunctorProductMap F a b ≫
      mappingWhiskerLeft (KanCat.product (fun j ↦ (F j).obj a)).obj
        (KanCat.productProjection (fun j ↦ (F j).obj b) i).hom =
        factorMap F a b i ≫
          mappingWhiskerRight (KanCat.productProjection (fun j ↦ (F j).obj a) i).hom := by
  rw [kanEnrichedFunctorProductMap, Category.assoc, kanProductHomMap_projection]
  change (Pi.lift (fun i ↦ factorMap F a b i) ≫
    Pi.π (fun j ↦ mapping ((F j).obj a).obj ((F j).obj b).obj) i) ≫
      mappingWhiskerRight (KanCat.productProjection (fun j ↦ (F j).obj a) i).hom = _
  rw [Pi.lift_comp_π]

private theorem eComp_assoc_app {X Y Z W : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x : (mapping X Y).obj n) (y : (mapping Y Z).obj n)
    (z : (mapping Z W).obj n) :
    (eComp SSet.{u} X Z W).app n ((eComp SSet.{u} X Y Z).app n (x, y), z) =
      (eComp SSet.{u} X Y W).app n (x, (eComp SSet.{u} Y Z W).app n (y, z)) :=
  congrArg (fun p ↦ p.app n (x, y, z)) (e_assoc SSet.{u} X Y Z W)

set_option backward.isDefEq.respectTransparency false in
private theorem comp_projection_app {X Y Z U V W : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (p : X ⟶ U) (q : Y ⟶ V) (r : Z ⟶ W)
    (f : (mapping U V).obj n) (g : (mapping V W).obj n)
    (x : (mapping X Y).obj n) (y : (mapping Y Z).obj n)
    (hx : (mappingWhiskerLeft X q).app n x = (mappingWhiskerRight p (Y := V)).app n f)
    (hy : (mappingWhiskerLeft Y r).app n y = (mappingWhiskerRight q (Y := W)).app n g) :
    (mappingWhiskerLeft X r).app n ((mappingComp X Y Z).app n (x, y)) =
      (mappingWhiskerRight p (Y := W)).app n ((mappingComp U V W).app n (f, g)) := by
  change (eComp SSet.{u} X Z W).app n ((eComp SSet.{u} X Y Z).app n (x, y), _) = _
  rw [eComp_assoc_app]
  change (eComp SSet.{u} X Y W).app n (x, (mappingWhiskerLeft Y r).app n y) = _
  rw [hy]
  change (eComp SSet.{u} X Y W).app n (x, (eComp SSet.{u} Y V W).app n (_, g)) = _
  rw [← eComp_assoc_app]
  change (eComp SSet.{u} X V W).app n ((mappingWhiskerLeft X q).app n x, g) = _
  rw [hx]
  exact (congrArg (fun k ↦ k.app n (f, g))
    (eComp_eHomWhiskerRight SSet.{u} p V W)).symm
private theorem kanEnrichedFunctorProductMap_comp_projection {J : Type u} [LinearOrder J]
    (F : I → EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u})
    (a b c : SimplicialThickening J) (i : I) :
    ((kanEnrichedFunctorProductMap F a b ⊗ₘ kanEnrichedFunctorProductMap F b c) ≫
      mappingComp (KanCat.product (fun j ↦ (F j).obj a)).obj
        (KanCat.product (fun j ↦ (F j).obj b)).obj
        (KanCat.product (fun j ↦ (F j).obj c)).obj) ≫
      mappingWhiskerLeft (KanCat.product (fun j ↦ (F j).obj a)).obj
        (KanCat.productProjection (fun j ↦ (F j).obj c) i).hom =
    ((factorMap F a b i ⊗ₘ factorMap F b c i) ≫
      mappingComp ((F i).obj a).obj ((F i).obj b).obj ((F i).obj c).obj) ≫
      mappingWhiskerRight (Y := ((F i).obj c).obj)
        (KanCat.productProjection (fun j ↦ (F j).obj a) i).hom := by
  apply SSet.hom_ext
  intro n
  ext z
  rcases z with ⟨x, y⟩
  exact comp_projection_app
    (KanCat.productProjection (fun j ↦ (F j).obj a) i).hom
    (KanCat.productProjection (fun j ↦ (F j).obj b) i).hom
    (KanCat.productProjection (fun j ↦ (F j).obj c) i).hom
    (((F i).map a b).app n x) (((F i).map b c).app n y)
    ((kanEnrichedFunctorProductMap F a b).app n x)
    ((kanEnrichedFunctorProductMap F b c).app n y)
    (congrArg (fun k ↦ k.app n x) (kanEnrichedFunctorProductMap_projection_aux F a b i))
    (congrArg (fun k ↦ k.app n y) (kanEnrichedFunctorProductMap_projection_aux F b c i))

set_option backward.isDefEq.respectTransparency false in
/-- The product of a family of enriched functors with values in Kan complexes. -/
@[expose]
def kanEnrichedFunctorProduct {J : Type u} [LinearOrder J]
    (F : I → EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u}) :
    EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u} where
  obj a := KanCat.product (fun i ↦ (F i).obj a)
  map a b := show (a ⟶[SSet.{u}] b) ⟶
      ((KanCat.product (fun i ↦ (F i).obj a)) ⟶[SSet.{u}]
        (KanCat.product (fun i ↦ (F i).obj b))) from
    kanEnrichedFunctorProductMap F a b
  map_id a := by
    change mappingId a ≫ kanEnrichedFunctorProductMap F a a =
      mappingId (KanCat.product (fun i ↦ (F i).obj a)).obj
    have hlift : mappingId a ≫
        (Pi.lift (fun i ↦ factorMap F a a i) :
          (a ⟶[SSet.{u}] a) ⟶
            (∏ᶜ fun i ↦ mapping ((F i).obj a).obj ((F i).obj a).obj)) =
        Pi.lift (fun i ↦ mappingId a ≫ factorMap F a a i) := by
      apply Pi.hom_ext
      intro i
      simp only [Category.assoc, Pi.lift_comp_π]
    rw [kanEnrichedFunctorProductMap, ← Category.assoc, hlift]
    have hfac : (fun i ↦ mappingId a ≫ factorMap F a a i) =
        (fun i ↦ mappingId ((F i).obj a).obj) := by
      funext i
      exact (F i).map_id a
    rw [hfac]
    exact kanProductHomMap_id (fun i ↦ (F i).obj a)
  map_comp a b c := by
    change mappingComp a b c ≫ kanEnrichedFunctorProductMap F a c =
      (kanEnrichedFunctorProductMap F a b ⊗ₘ kanEnrichedFunctorProductMap F b c) ≫
        mappingComp (KanCat.product (fun i ↦ (F i).obj a)).obj
          (KanCat.product (fun i ↦ (F i).obj b)).obj
          (KanCat.product (fun i ↦ (F i).obj c)).obj
    let e := (KanCat.productHomIsoOfSSetEnriched
      (KanCat.product (fun i ↦ (F i).obj a)).obj
      (fun i ↦ (F i).obj c)).hom
    refine (cancel_mono e
      (g := mappingComp a b c ≫ kanEnrichedFunctorProductMap F a c)
      (h := (kanEnrichedFunctorProductMap F a b ⊗ₘ kanEnrichedFunctorProductMap F b c) ≫
        mappingComp (KanCat.product (fun i ↦ (F i).obj a)).obj
          (KanCat.product (fun i ↦ (F i).obj b)).obj
          (KanCat.product (fun i ↦ (F i).obj c)).obj)).mp ?_
    apply Pi.hom_ext
    intro i
    dsimp only [e]
    simp only [Category.assoc, KanCat.productHomIsoOfSSetEnriched_hom_π]
    change mappingComp a b c ≫ kanEnrichedFunctorProductMap F a c ≫
        mappingWhiskerLeft (KanCat.product (fun j ↦ (F j).obj a)).obj
          (KanCat.productProjection (fun j ↦ (F j).obj c) i).hom =
      (kanEnrichedFunctorProductMap F a b ⊗ₘ kanEnrichedFunctorProductMap F b c) ≫
        mappingComp (KanCat.product (fun j ↦ (F j).obj a)).obj
          (KanCat.product (fun j ↦ (F j).obj b)).obj
          (KanCat.product (fun j ↦ (F j).obj c)).obj ≫
        mappingWhiskerLeft (KanCat.product (fun j ↦ (F j).obj a)).obj
          (KanCat.productProjection (fun j ↦ (F j).obj c) i).hom
    rw [kanEnrichedFunctorProductMap_projection_aux]
    conv_rhs => rw [← Category.assoc]
    rw [kanEnrichedFunctorProductMap_comp_projection]
    dsimp only [factorMap, mappingComp]
    conv_lhs => rw [← Category.assoc]
    rw [(F i).map_comp]
    simp only [Category.assoc]
    rfl

/-- Projection from the product of enriched functors is the original map,
postcomposed with the actual source projection. -/
@[reassoc]
theorem kanEnrichedFunctorProductMap_projection {J : Type u} [LinearOrder J]
    (F : I → EnrichedFunctor SSet.{u} (SimplicialThickening J) KanCat.{u})
    (a b : SimplicialThickening J) (i : I) :
    kanEnrichedFunctorProductMap F a b ≫
      mappingWhiskerLeft (KanCat.product (fun j ↦ (F j).obj a)).obj
        (KanCat.productProjection (fun j ↦ (F j).obj b) i).hom =
        factorMap F a b i ≫
          mappingWhiskerRight (KanCat.productProjection (fun j ↦ (F j).obj a) i).hom := by
  exact kanEnrichedFunctorProductMap_projection_aux F a b i

abbrev InverseDomain (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n + 2)))
abbrev InversePrefixDomain (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n + 1)))
abbrev inverseTip (n : ℕ) : InverseDomain.{u} n := ⟨⟨Fin.last (n + 1)⟩⟩

private theorem inverseThickeningExt {n : ℕ} {a b : InverseDomain.{u} n}
    (h : a.as = b.as) : a = b := by
  cases a
  cases b
  congr

def inversePrefixOrder (n : ℕ) :
    ULift.{u} (Fin (n + 1)) →o ULift.{u} (Fin (n + 2)) where
  toFun a := ⟨a.down.castSucc⟩
  monotone' _ _ h := Fin.castSucc_le_castSucc_iff.mpr h

theorem inversePrefix_ne_tip {n : ℕ} (a : InversePrefixDomain.{u} n) :
    (SimplicialThickening.functor (inversePrefixOrder n)).obj a ≠ inverseTip n := by
  intro h
  have hv := congrArg (fun b : InverseDomain.{u} n ↦ b.as.down.val) h
  exact (ne_of_lt (Fin.castSucc_lt_last a.as.down))
    (by
      apply Fin.ext
      simpa [SimplicialThickening.functor, inversePrefixOrder] using hv)

abbrev inversePrefixFunctor {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u}) :
    EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u} :=
  (SimplicialThickening.functor (inversePrefixOrder n)).comp SSet.{u} F

def inverseDropOrder (n : ℕ) :
    ULift.{u} (Fin (n + 2)) →o ULift.{u} (Fin (n + 1)) where
  toFun a := ⟨min a.down.val n, by omega⟩
  monotone' a b h := by
    change a.down.val ≤ b.down.val at h
    change min a.down.val n ≤ min b.down.val n
    exact min_le_min h (le_refl n)

abbrev inversePrefixDrop {n : ℕ} (a : InverseDomain.{u} n)
    (_ha : a ≠ inverseTip n) : InversePrefixDomain.{u} n :=
  (SimplicialThickening.functor (inverseDropOrder n)).obj a

@[simp]
theorem inversePrefixDrop_prefix {n : ℕ} (a : InversePrefixDomain.{u} n) :
    inversePrefixDrop ((SimplicialThickening.functor (inversePrefixOrder n)).obj a) (by
      intro h
      have hv := congrArg (fun b : InverseDomain.{u} n => b.as.down.val) h
      exact (ne_of_lt (Fin.castSucc_lt_last a.as.down))
        (by
          apply Fin.ext
          simpa [SimplicialThickening.functor, inversePrefixOrder] using hv)) = a := by
  apply congrArg (fun x : ULift.{u} (Fin (n + 1)) => (⟨x⟩ : InversePrefixDomain.{u} n))
  apply ULift.ext
  apply Fin.ext
  change min a.as.down.val n = a.as.down.val
  exact min_eq_left (Nat.le_of_lt_succ a.as.down.isLt)

theorem inversePrefix_preprefix {n : ℕ} (a : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) :
    (SimplicialThickening.functor (inversePrefixOrder n)).obj (inversePrefixDrop a ha) = a := by
  apply inverseThickeningExt
  apply ULift.ext
  apply Fin.ext
  change min a.as.down.val n = a.as.down.val
  apply min_eq_left
  have hle : a.as.down.val ≤ n + 1 := Fin.le_last a.as.down
  have hne : a.as.down.val ≠ n + 1 := by
    intro h
    apply ha
    apply inverseThickeningExt
    apply ULift.ext
    apply Fin.ext
    exact h
  omega


@[simp]
theorem inverseDropOrder_prefix {n : ℕ} (a : InversePrefixDomain.{u} n) :
    inverseDropOrder n ((inversePrefixOrder n) a.as) = a.as := by
  apply ULift.ext
  apply Fin.ext
  change min a.as.down.val n = a.as.down.val
  exact min_eq_left (Nat.le_of_lt_succ a.as.down.isLt)

theorem inverseDropOrder_of_ne {n : ℕ} (a : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) :
    inverseDropOrder n a.as = (inversePrefixDrop a ha).as := by
  rfl

structure ProductSlicePreimage (A : I → KanCat.{u}) (n : ℕ) where
  base : EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u}
  coord : (i : I) → EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u}
  coord_tip : ∀ i, (coord i).obj (inverseTip n) = A i
  coord_prefix : ∀ i, inversePrefixFunctor (coord i) = base
  coord_drop_obj : ∀ i a, a ≠ inverseTip n →
    base.obj ((SimplicialThickening.functor (inverseDropOrder n)).obj a) = (coord i).obj a
  coord_drop_map : ∀ i a b, (ha : a ≠ inverseTip n) → (hb : b ≠ inverseTip n) →
    (SimplicialThickening.functor (inverseDropOrder n)).map a b ≫
        base.map ((SimplicialThickening.functor (inverseDropOrder n)).obj a)
          ((SimplicialThickening.functor (inverseDropOrder n)).obj b) ≫
        eqToHom (by rw [coord_drop_obj i a ha, coord_drop_obj i b hb]) =
      (coord i).map a b


private theorem enrichedFunctor_map_transport {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u})
    (a b A B : InversePrefixDomain.{u} n) (hA : A = a) (hB : B = b) :
    eqToHom (show (a ⟶[SSet.{u}] b) = (A ⟶[SSet.{u}] B) by
      rw [← hA, ← hB]) ≫
      F.map A B ≫
      eqToHom (show (F.obj A ⟶[SSet.{u}] F.obj B) =
        (F.obj a ⟶[SSet.{u}] F.obj b) by rw [hA, hB]) =
    F.map a b := by
  subst A
  subst B
  simp



private theorem enrichedFunctor_map_transport_three {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u})
    (a b A B : InversePrefixDomain.{u} n) (C D : KanCat.{u}) (hA : A = a) (hB : B = b)
    (hC : (F.obj A ⟶[SSet.{u}] F.obj B) = (C ⟶[SSet.{u}] D))
    (hD : (C ⟶[SSet.{u}] D) = (F.obj a ⟶[SSet.{u}] F.obj b)) :
    eqToHom (show (a ⟶[SSet.{u}] b) = (A ⟶[SSet.{u}] B) by
      rw [← hA, ← hB]) ≫ F.map A B ≫ eqToHom hC ≫ eqToHom hD =
    F.map a b := by
  calc
    _ = (eqToHom (show (a ⟶[SSet.{u}] b) = (A ⟶[SSet.{u}] B) by
          rw [← hA, ← hB]) ≫ F.map A B) ≫
          (eqToHom hC ≫ eqToHom hD) := Category.assoc _ _ _
    _ = (eqToHom (show (a ⟶[SSet.{u}] b) = (A ⟶[SSet.{u}] B) by
          rw [← hA, ← hB]) ≫ F.map A B) ≫
          eqToHom (hC.trans hD) := by rw [eqToHom_trans]
    _ = _ := (Category.assoc _ _ _).trans
        (enrichedFunctor_map_transport F a b A B hA hB)

namespace ProductSlicePreimage
variable {A : I → KanCat.{u}} {n : ℕ} (D : ProductSlicePreimage A n)

theorem coord_obj_of_ne (a : InverseDomain.{u} n) (ha : a ≠ inverseTip n) (i : I) :
    (D.coord i).obj a = D.base.obj (inversePrefixDrop a ha) := by
  have h := congrArg (fun F : EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u} =>
    F.obj (inversePrefixDrop a ha)) (D.coord_prefix i)
  change (D.coord i).obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj
    (inversePrefixDrop a ha)) = _ at h
  rwa [inversePrefix_preprefix a ha] at h

def obj (a : InverseDomain.{u} n) : KanCat.{u} := by
  classical
  exact if ha : a = inverseTip n then KanCat.product A else D.base.obj (inversePrefixDrop a ha)

theorem obj_def (a : InverseDomain.{u} n) :
    D.obj a = if h : a = inverseTip n then KanCat.product A
      else D.base.obj (inversePrefixDrop a h) := by
  classical
  rfl

@[simp]
theorem obj_tip : D.obj (inverseTip n) = KanCat.product A := by
  classical
  simp [obj]

@[simp]
theorem obj_of_ne (a : InverseDomain.{u} n) (ha : a ≠ inverseTip n) :
    D.obj a = D.base.obj (inversePrefixDrop a ha) := by
  classical
  simp [obj, ha]

@[simp]
theorem obj_prefix (a : InversePrefixDomain.{u} n) :
    D.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj a) = D.base.obj a := by
  rw [obj_of_ne _ _ (by
      intro h
      have hv := congrArg (fun b : InverseDomain.{u} n => b.as.down.val) h
      exact (ne_of_lt (Fin.castSucc_lt_last a.as.down))
        (by
          apply Fin.ext
          simpa [SimplicialThickening.functor, inversePrefixOrder] using hv)), inversePrefixDrop_prefix]

private def initialHom (a b : InverseDomain.{u} n) (h : b.as < a.as) :
    IsInitial (a ⟶[SSet.{u}] b) :=
  SSet.isInitialOfNotNonempty fun ⟨p⟩ ↦
    h.not_ge (SimplicialThickening.Path.le (p.obj 0))

def mixedLift (a : InverseDomain.{u} n) (ha : a ≠ inverseTip n) :
    (a ⟶[SSet.{u}] inverseTip n) ⟶
      (D.obj a ⟶[SSet.{u}] KanCat.product A) :=
  (Pi.lift (fun i => (D.coord i).map a (inverseTip n) ≫
      eqToHom (show ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
        (D.obj a ⟶[SSet.{u}] A i) by
        rw [D.coord_tip i, D.obj_of_ne a ha, D.coord_obj_of_ne a ha i])) :
      (a ⟶[SSet.{u}] inverseTip n) ⟶
        (∏ᶜ fun i => D.obj a ⟶[SSet.{u}] A i)) ≫
    (KanCat.productHomIsoOfSSetEnriched (D.obj a).obj A).inv

@[reassoc]
theorem mixedLift_projection (a : InverseDomain.{u} n) (ha : a ≠ inverseTip n) (i : I) :
    D.mixedLift a ha ≫
      mappingWhiskerLeft (D.obj a)
        (KanCat.productProjection A i) =
      (D.coord i).map a (inverseTip n) ≫
        eqToHom (show ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
          (D.obj a ⟶[SSet.{u}] A i) by
          rw [D.coord_tip i, D.obj_of_ne a ha, D.coord_obj_of_ne a ha i]) := by
  unfold mixedLift
  rw [Category.assoc]
  exact KanCat.productHomIsoOfSSetEnriched_lift_projection _ _ _ i

theorem mixedLift_projection_set (a : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (i : I) :
    D.mixedLift a ha ≫
      mappingWhiskerLeft (D.obj a).obj
        (KanCat.productProjection A i).hom =
      (D.coord i).map a (inverseTip n) ≫
        eqToHom (show ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
          (D.obj a ⟶[SSet.{u}] A i) by
          rw [D.coord_tip i, D.obj_of_ne a ha, D.coord_obj_of_ne a ha i]) := by
  unfold mixedLift
  rw [Category.assoc]
  exact KanCat.productHomIsoOfSSetEnriched_lift_projection _ _ _ i

def map (a b : InverseDomain.{u} n) :
    (a ⟶[SSet.{u}] b) ⟶ (D.obj a ⟶[SSet.{u}] D.obj b) := by
  classical
  by_cases ha : a = inverseTip n
  · subst a
    by_cases hb : b = inverseTip n
    · subst b
      exact toUnit _ ≫ mappingId (KanCat.product A) ≫ eqToHom (by simp)
    · exact (initialHom (inverseTip n) b ((Fin.le_last b.as.down).lt_of_ne
        (fun h => hb (inverseThickeningExt (ULift.ext h))))).to _
  · by_cases hb : b = inverseTip n
    · subst b
      exact D.mixedLift a ha ≫ eqToHom (by rw [D.obj_of_ne a ha, D.obj_tip])
    · let k := SimplicialThickening.functor (inverseDropOrder n)
      have hka : k.obj a = inversePrefixDrop a ha := by
        change ({ as := inverseDropOrder n a.as } : InversePrefixDomain.{u} n) = _
        congr
      have hkb : k.obj b = inversePrefixDrop b hb := by
        change ({ as := inverseDropOrder n b.as } : InversePrefixDomain.{u} n) = _
        congr
      exact (SimplicialThickening.functor (inverseDropOrder n)).map a b ≫
        D.base.map (k.obj a) (k.obj b) ≫
        eqToHom (by rw [hka, hkb]; simp [ha, hb])


theorem map_of_ne_tip (a : InverseDomain.{u} n) (ha : a ≠ inverseTip n) :
    D.map a (inverseTip n) = D.mixedLift a ha ≫ eqToHom (by rw [D.obj_of_ne a ha, D.obj_tip]) := by
  classical
  rw [map]
  simp [ha]

theorem map_of_ne_ne (a b : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (hb : b ≠ inverseTip n) :
    D.map a b =
      (SimplicialThickening.functor (inverseDropOrder n)).map a b ≫
        D.base.map ((SimplicialThickening.functor (inverseDropOrder n)).obj a)
          ((SimplicialThickening.functor (inverseDropOrder n)).obj b) ≫
        eqToHom (by rw [D.obj_of_ne a ha, D.obj_of_ne b hb]) := by
  classical
  rw [map]
  simp [ha, hb]

@[simp]
theorem map_tip_tip :
    D.map (inverseTip n) (inverseTip n) =
      toUnit _ ≫ mappingId (KanCat.product A) ≫ eqToHom (by simp) := by
  classical
  rw [map]
  simp

@[simp]
theorem map_tip_tip_clean :
    D.map (inverseTip n) (inverseTip n) =
      toUnit _ ≫ mappingId (D.obj (inverseTip n)) := by
  rw [map_tip_tip]
  simp

@[simp]
theorem map_prefix (a b : InversePrefixDomain.{u} n) :
    (SimplicialThickening.functor (inversePrefixOrder n)).map a b ≫
      D.map ((SimplicialThickening.functor (inversePrefixOrder n)).obj a)
        ((SimplicialThickening.functor (inversePrefixOrder n)).obj b) ≫
      eqToHom (by rw [D.obj_prefix, D.obj_prefix]) = D.base.map a b := by
  have hdrop (a : InversePrefixDomain.{u} n) :
      (SimplicialThickening.functor (inverseDropOrder n)).obj
        ((SimplicialThickening.functor (inversePrefixOrder n)).obj a) = a := by
    apply congrArg SimplicialThickening.mk
    exact inverseDropOrder_prefix a
  have hdropMap (a b : InversePrefixDomain.{u} n) :
      (SimplicialThickening.functor (inversePrefixOrder n)).map a b ≫
        (SimplicialThickening.functor (inverseDropOrder n)).map
          ((SimplicialThickening.functor (inversePrefixOrder n)).obj a)
          ((SimplicialThickening.functor (inversePrefixOrder n)).obj b) =
        eqToHom (by rw [hdrop a, hdrop b]) := by
    let q := (inverseDropOrder n).comp (inversePrefixOrder n)
    have hq : SimplicialThickening.functor q =
        (SimplicialThickening.functor (inversePrefixOrder n)).comp SSet.{u}
          (SimplicialThickening.functor (inverseDropOrder n)) :=
      SimplicialThickening.functor_comp _ _
    have hqa : q a.as = a.as := congrArg SimplicialThickening.as (hdrop a)
    have hqb : q b.as = b.as := congrArg SimplicialThickening.as (hdrop b)
    have hfix (s : ULift.{u} (Fin (n + 1))) (hs : s ≤ b.as) : q s = s := by
      have hsval : s.down.val ≤ n := by
        change s.down.val ≤ b.as.down.val at hs
        exact hs.trans (Nat.le_of_lt_succ b.as.down.isLt)
      apply ULift.ext
      apply Fin.ext
      change min s.down.val n = s.down.val
      rw [min_eq_left hsval]
    have hpair : (a.as, b.as) = (q a.as, q b.as) :=
      Prod.ext hqa.symm hqb.symm
    let pathCat := fun p : ULift.{u} (Fin (n + 1)) × ULift.{u} (Fin (n + 1)) =>
      @Cat.of (SimplicialThickening.Path p.1 p.2)
        (SimplicialThickening.instCategoryHom { as := p.1 } { as := p.2 })
    have hCat : Cat.of (a ⟶ b) =
        Cat.of (({ as := q a.as } : InversePrefixDomain.{u} n) ⟶
          ({ as := q b.as } : InversePrefixDomain.{u} n)) :=
      congrArg pathCat hpair
    have hFbase (x y x' y' : ULift.{u} (Fin (n + 1)))
        (F : (({ as := x } : InversePrefixDomain.{u} n) ⟶ ({ as := y } : InversePrefixDomain.{u} n)) ⥤
          (({ as := x' } : InversePrefixDomain.{u} n) ⟶ ({ as := y' } : InversePrefixDomain.{u} n)))
        (hx : x' = x) (hy : y' = y) (hobj : ∀ I, (F.obj I).I = I.I)
        :
        F = (eqToHom (congrArg pathCat
          (show (x, y) = (x', y') from Prod.ext hx.symm hy.symm))).toFunctor := by
      cases hx
      cases hy
      simp only [eqToHom_refl]
      refine CategoryTheory.Functor.ext ?_ ?_
      · intro I
        apply SimplicialThickening.hom_ext
        intro t
        change t ∈ (F.obj I).I ↔ t ∈ I.I
        rw [hobj I]
      · intro I J f
        apply InducedCategory.Hom.ext
        exact Subsingleton.elim _ _
    have hF : SimplicialThickening.functorMap q a b = (eqToHom hCat).toFunctor := by
      apply hFbase a.as b.as (q a.as) (q b.as) _ hqa hqb
      intro I
      apply Set.Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩
        simpa only [hfix s (I.le_right s hs)] using hs
      · intro t ht
        exact ⟨t, ht, hfix t (I.le_right t ht)⟩
    have hm0 : HEq ((SimplicialThickening.functor q).map a b)
        (((SimplicialThickening.functor (inversePrefixOrder n)).comp SSet.{u}
          (SimplicialThickening.functor (inverseDropOrder n))).map a b) := by
      rw [hq]
    have hm : (SimplicialThickening.functor q).map a b =
      (SimplicialThickening.functor (inversePrefixOrder n)).map a b ≫
      (SimplicialThickening.functor (inverseDropOrder n)).map
        ((SimplicialThickening.functor (inversePrefixOrder n)).obj a)
        ((SimplicialThickening.functor (inversePrefixOrder n)).obj b) :=
      eq_of_heq hm0
    rw [← hm]
    change nerveMap (SimplicialThickening.functorMap q a b) = _
    have hF' : SimplicialThickening.functorMap q a b =
      (eqToHom hCat).toFunctor := by
      simpa only [SimplicialThickening.functor] using hF
    rw [hF']
    change nerveFunctor.map (eqToHom hCat) = _
    have hh : congrArg (fun X : Cat.{u} => (nerve X : SSet.{u})) hCat = (show (a ⟶[SSet.{u}] b) =
        ((SimplicialThickening.functor (inverseDropOrder n)).obj
          ((SimplicialThickening.functor (inversePrefixOrder n)).obj a) ⟶[SSet.{u}]
          (SimplicialThickening.functor (inverseDropOrder n)).obj
            ((SimplicialThickening.functor (inversePrefixOrder n)).obj b)) by
        rw [hdrop a, hdrop b]) := Subsingleton.elim _ _
    simpa only [hh] using eqToHom_map nerveFunctor hCat
  rw [map]
  rw [dite_eq_right (inversePrefix_ne_tip a),
    dite_eq_right (inversePrefix_ne_tip b)]
  simp only [← Category.assoc]
  rw [hdropMap]
  simpa only [Category.assoc] using
    (enrichedFunctor_map_transport_three D.base a b
      ((SimplicialThickening.functor (inverseDropOrder n)).obj
        ((SimplicialThickening.functor (inversePrefixOrder n)).obj a))
      ((SimplicialThickening.functor (inverseDropOrder n)).obj
        ((SimplicialThickening.functor (inversePrefixOrder n)).obj b))
      (D.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj a))
      (D.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj b))
      (hdrop a) (hdrop b)
      (by rw [D.obj_prefix, D.obj_prefix, hdrop a, hdrop b])
      (by rw [D.obj_prefix, D.obj_prefix]))


private theorem eHomWhiskerLeft_eqToHom {X Y Y' : KanCat.{u}} (h : Y = Y') :
    eHomWhiskerLeft SSet.{u} X (eqToHom h) =
      eqToHom (congrArg (fun Z => X ⟶[SSet.{u}] Z) h) := by
  subst Y'
  simp [eHomWhiskerLeft_id]

private theorem eHomWhiskerRight_eqToHom {X X' Y : KanCat.{u}} (h : X = X') :
    eHomWhiskerRight SSet.{u} (eqToHom h) Y =
      eqToHom (congrArg (fun Z => Z ⟶[SSet.{u}] Y) h.symm) := by
  subst X'
  simp [eHomWhiskerRight_id]

private theorem eqToHom_mapping_whisker {X X' Y Y' : KanCat.{u}}
    (hX : X = X') (hY : Y = Y') :
    eqToHom (show (X ⟶[SSet.{u}] Y) = (X' ⟶[SSet.{u}] Y') by rw [hX, hY]) ≫
        eHomWhiskerRight SSet.{u} (eqToHom hX) Y' =
      eHomWhiskerLeft SSet.{u} X (eqToHom hY) := by
  subst X'
  subst Y'
  simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]

private theorem mapping_eqToHom_target_source_set {X X' Y Y' : KanCat.{u}}
    (hX : X = X') (hY : Y = Y') :
    eqToHom (congrArg (fun Z : KanCat.{u} => mapping X'.obj Z.obj) hY) ≫
        eHomWhiskerRight SSet.{u} (eqToHom hX).hom Y'.obj =
      eqToHom (show mapping X'.obj Y.obj = mapping X.obj Y'.obj by rw [hX, hY]) := by
  subst X'
  subst Y'
  simp [eHomWhiskerRight_id]

private theorem eqToHom_hom {X Y : KanCat.{u}} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg (fun Z : KanCat.{u} => Z.obj) h) := by
  subst Y
  rfl

private theorem eHomWhiskerLeft_eqToHom_hom {X Y Y' : KanCat.{u}} (h : Y = Y') :
    eHomWhiskerLeft SSet.{u} X.obj (eqToHom h).hom =
      eqToHom (congrArg (fun Z => X ⟶[SSet.{u}] Z) h) := by
  rw [eqToHom_hom]
  subst Y'
  simp [eHomWhiskerLeft_id]
  rfl

private theorem eHomWhiskerRight_eqToHom_hom {X X' Y : KanCat.{u}} (h : X = X') :
    eHomWhiskerRight SSet.{u} (eqToHom h).hom Y.obj =
      eqToHom (congrArg (fun Z => Z ⟶[SSet.{u}] Y) h.symm) := by
  rw [eqToHom_hom]
  subst X'
  simp [eHomWhiskerRight_id]
  rfl

private theorem eqToHom_mapping_whisker_set {X X' Y Y' : KanCat.{u}}
    (hX : X = X') (hY : Y = Y') :
    eqToHom (show mapping X.obj Y.obj = mapping X'.obj Y'.obj by
      rw [hX, hY]) ≫ eHomWhiskerRight SSet.{u} (eqToHom hX).hom Y'.obj =
      eHomWhiskerLeft SSet.{u} X.obj (eqToHom hY).hom := by
  simp only [eqToHom_hom]
  subst X'
  subst Y'
  simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]

private theorem eHomWhiskerRight_comp_eHomWhiskerLeft_eqToHom
    {X X' Y Y' : KanCat.{u}} (hX : X = X') (hY : Y = Y') :
    eHomWhiskerRight SSet.{u} (eqToHom hX).hom Y.obj ≫
        eHomWhiskerLeft SSet.{u} X.obj (eqToHom hY).hom =
      eqToHom (congrArg (fun Z : KanCat.{u} => mapping X'.obj Z.obj) hY) ≫
        eHomWhiskerRight SSet.{u} (eqToHom hX).hom Y'.obj := by
  subst X'
  subst Y'
  simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]

private theorem tensorHom_constRight {C : Type u} [Category.{u} C] [SimplicialCategory C]
    {A B : SSet.{u}} {X Y : C} (f : A ⟶ (X ⟶[SSet.{u}] Y)) :
    (f ⊗ₘ (toUnit B ≫ eId SSet.{u} Y)) ≫ eComp SSet.{u} X Y Y = fst A B ≫ f := by
  let H := X ⟶[SSet.{u}] Y
  have h : H ◁ eId SSet.{u} Y ≫ eComp SSet.{u} X Y Y = (ρ_ H).hom := by
    apply (cancel_epi (ρ_ H).inv).mp
    rw [e_comp_id, Iso.inv_hom_id]
  rw [← tensorHom_comp_whiskerLeft_assoc, h, CartesianMonoidalCategory.rightUnitor_hom,
    CartesianMonoidalCategory.tensorHom_fst]

private theorem tensorHom_constRight_kan {X Y : KanCat.{u}}
    {A B : SSet.{u}} (f : A ⟶ (X ⟶[SSet.{u}] Y)) :
    (f ⊗ₘ (toUnit B ≫ eId SSet.{u} Y)) ≫ eComp SSet.{u} X Y Y = fst A B ≫ f := by
  let H := X ⟶[SSet.{u}] Y
  have h : H ◁ eId SSet.{u} Y ≫ eComp SSet.{u} X Y Y = (ρ_ H).hom := by
    apply (cancel_epi (ρ_ H).inv).mp
    rw [e_comp_id, Iso.inv_hom_id]
  rw [← tensorHom_comp_whiskerLeft_assoc, h, CartesianMonoidalCategory.rightUnitor_hom,
    CartesianMonoidalCategory.tensorHom_fst]

private theorem thickening_eComp_to_self (a t : InverseDomain.{u} n) :
    eComp SSet.{u} a t t = fst _ _ := by
  have hu : toUnit (t ⟶[SSet.{u}] t) ≫ eId SSet.{u} t = 𝟙 _ :=
    SimplicialThickening.hom_ext_of_subsingleton _ _
  simpa [hu] using
    (tensorHom_constRight (C := InverseDomain.{u} n) (B := t ⟶[SSet.{u}] t)
      (𝟙 (a ⟶[SSet.{u}] t)))

private theorem transport_map_comp {A B D A' B' D' : KanCat.{u}}
    (hA : A = A') (hB : B = B') (hD : D = D')
    {U V W : SSet.{u}} {r : U ⊗ V ⟶ W}
    {f : U ⟶ (A ⟶[SSet.{u}] B)} {g : V ⟶ (B ⟶[SSet.{u}] D)}
    {k : W ⟶ (A ⟶[SSet.{u}] D)}
    (h : r ≫ k = (f ⊗ₘ g) ≫ eComp SSet.{u} A B D) :
    r ≫ k ≫ eqToHom (by rw [hA, hD]) =
      ((f ≫ eqToHom (by rw [hA, hB])) ⊗ₘ (g ≫ eqToHom (by rw [hB, hD]))) ≫
        eComp SSet.{u} A' B' D' := by
  subst A' B' D'
  simpa only [eqToHom_refl, Category.comp_id] using h


def tipProjection (i : I) :
    D.obj (inverseTip n) ⟶ (D.coord i).obj (inverseTip n) :=
  eqToHom (D.obj_tip) ≫ KanCat.productProjection A i ≫ eqToHom (D.coord_tip i).symm

def tipProjectionSet (i : I) : (D.obj (inverseTip n)).obj ⟶ (A i).obj :=
  (eqToHom D.obj_tip).hom ≫ (KanCat.productProjection A i).hom

def objectProjection (a : InverseDomain.{u} n) (i : I) :
    D.obj a ⟶ (D.coord i).obj a := by
  classical
  by_cases ha : a = inverseTip n
  · subst a
    exact eqToHom (D.obj_tip) ≫ KanCat.productProjection A i ≫
      eqToHom (D.coord_tip i).symm
  · exact eqToHom (D.obj_of_ne a ha) ≫
      𝟙 (D.base.obj (inversePrefixDrop a ha)) ≫ eqToHom (D.coord_obj_of_ne a ha i).symm

theorem objectProjection_of_ne (a : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (i : I) :
    D.objectProjection a i = eqToHom (D.obj_of_ne a ha) ≫
      𝟙 (D.base.obj (inversePrefixDrop a ha)) ≫ eqToHom (D.coord_obj_of_ne a ha i).symm := by
  classical
  rw [objectProjection]
  simp [ha]

theorem objectProjection_eqToHom (a : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (i : I) :
    D.objectProjection a i = eqToHom (show D.obj a = (D.coord i).obj a from
      (D.obj_of_ne a ha).trans (D.coord_obj_of_ne a ha i).symm) := by
  rw [D.objectProjection_of_ne a ha i]
  simp [eqToHom_trans]

set_option linter.unusedTactic false in
theorem map_projection_of_ne (a b : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (hb : b ≠ inverseTip n) (i : I) :
    D.map a b ≫ mappingWhiskerLeft (C := SSet.{u}) (D.obj a).obj (D.objectProjection b i).hom =
      (D.coord i).map a b ≫ mappingWhiskerRight (C := SSet.{u}) (D.objectProjection a i).hom := by
  classical
  let k : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) (InversePrefixDomain.{u} n) :=
    SimplicialThickening.functor (inverseDropOrder n)
  have hka : k.obj a = inversePrefixDrop a ha := rfl
  have hkb : k.obj b = inversePrefixDrop b hb := rfl
  have hm := D.coord_drop_map i a b ha hb
  simp only [map, dite_eq_right ha, dite_eq_right hb,
    D.objectProjection_eqToHom a ha i, D.objectProjection_eqToHom b hb i,
    mappingWhiskerLeft, mappingWhiskerRight, eqToHom_hom]
  have hX : D.obj a = (D.coord i).obj a :=
    (D.obj_of_ne a ha).trans (D.coord_obj_of_ne a ha i).symm
  have hY : D.obj b = (D.coord i).obj b :=
    (D.obj_of_ne b hb).trans (D.coord_obj_of_ne b hb i).symm
  have hnat := (eqToHom_mapping_whisker_set hX hY).symm
  simp only [eqToHom_hom] at hnat
  rw [hnat]
  simp only [Category.assoc]
  rw [← hm]
  simp only [Category.assoc]
  have h0 : (D.base.obj (k.obj a) ⟶[SSet.{u}] D.base.obj (k.obj b)) =
      (D.obj a ⟶[SSet.{u}] D.obj b) := by
    rw [hka, hkb]
    simp [ha, hb]
  have h1 : (D.obj a ⟶[SSet.{u}] D.obj b) =
      ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj b) := by rw [hX, hY]
  have h01 : (D.base.obj (k.obj a) ⟶[SSet.{u}] D.base.obj (k.obj b)) =
      ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj b) := by
    rw [D.coord_drop_obj i a ha, D.coord_drop_obj i b hb]
  have htrans : eqToHom h0 ≫ eqToHom h1 = eqToHom h01 := eqToHom_trans h0 h1
  have hc := congrArg (fun f =>
    (k.map a b ≫ D.base.map (k.obj a) (k.obj b)) ≫ f ≫
      eHomWhiskerRight SSet.{u} (eqToHom hX).hom ((D.coord i).obj b).obj) htrans
  dsimp only [k] at hc
  convert hc using 1 <;> simp only [Category.assoc] <;> congr 3
  all_goals first
    | exact congrArg eqToHom (Subsingleton.elim _ _)
    | (congr 2; simp only [eqToHom_hom])

private theorem mapping_eqToHom_target_source {X X' Y Y' : KanCat.{u}}
    (hX : X = X') (hY : Y = Y') :
    eqToHom (congrArg (fun Z => X' ⟶[SSet.{u}] Z) hY) ≫
        eHomWhiskerRight SSet.{u} (eqToHom hX) Y' =
      eqToHom (show (X' ⟶[SSet.{u}] Y) = (X ⟶[SSet.{u}] Y') by rw [hX, hY]) := by
  subst X'
  subst Y'
  simp [eHomWhiskerRight_id]

private theorem eqToHom_eHomWhiskerLeft_hom {X X' Y Z : KanCat.{u}}
    (h : X = X') (p : Y.obj ⟶ Z.obj) :
    eqToHom (show mapping X.obj Y.obj = mapping X'.obj Y.obj by rw [h]) ≫
        eHomWhiskerLeft SSet.{u} X'.obj p =
      eHomWhiskerLeft SSet.{u} X.obj p ≫
        eqToHom (show mapping X.obj Z.obj = mapping X'.obj Z.obj by rw [h]) := by
  cases h
  simp

private theorem eqToHom_eHomWhiskerLeft {X X' Y Z : KanCat.{u}}
    (h : X = X') (e : (X ⟶[SSet.{u}] Y) = (X' ⟶[SSet.{u}] Y)) (p : Y ⟶ Z) :
    eqToHom e ≫ eHomWhiskerLeft SSet.{u} X' p =
      eHomWhiskerLeft SSet.{u} X p ≫
        eqToHom (congrArg (fun T => T ⟶[SSet.{u}] Z) h) := by
  subst X'
  cases e
  simp


private theorem eHomWhiskerLeft_hom_comp {X Y Z W : KanCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomWhiskerLeft SSet.{u} W.obj (f ≫ g).hom =
      eHomWhiskerLeft SSet.{u} W.obj f.hom ≫
        eHomWhiskerLeft SSet.{u} W.obj g.hom := by
  rw [← eHomWhiskerLeft_comp]
  rfl

theorem map_projection_of_tip (a : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (i : I) :
    D.map a (inverseTip n) ≫
        mappingWhiskerLeft (C := SSet.{u}) (D.obj a).obj (D.tipProjectionSet i) =
      ((D.coord i).map a (inverseTip n) ≫ eqToHom (show
        ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
          ((D.coord i).obj a ⟶[SSet.{u}] A i) by rw [D.coord_tip i])) ≫
        mappingWhiskerRight (C := SSet.{u}) (D.objectProjection a i).hom := by
  classical
  have hX : D.obj a = (D.coord i).obj a :=
    (D.obj_of_ne a ha).trans (D.coord_obj_of_ne a ha i).symm
  have hE : D.map a (inverseTip n) ≫
      mappingWhiskerLeft (C := SSet.{u}) (D.obj a).obj (D.tipProjection i).hom =
    (D.coord i).map a (inverseTip n) ≫
      mappingWhiskerRight (C := SSet.{u}) (D.objectProjection a i).hom := by
    have e0 : (D.obj a ⟶[SSet.{u}] KanCat.product A) =
        (D.obj a ⟶[SSet.{u}] D.obj (inverseTip n)) := by rw [D.obj_tip]
    have hobj := eHomWhiskerLeft_eqToHom_hom (X := D.obj a) D.obj_tip
    have he0 : e0 = (congrArg (fun Z : KanCat.{u} =>
      (D.obj a ⟶[SSet.{u}] Z)) D.obj_tip).symm := Subsingleton.elim _ _
    have hcancel : eqToHom e0 ≫
        eHomWhiskerLeft SSet.{u} (D.obj a).obj (eqToHom D.obj_tip).hom = 𝟙 _ := by
      calc
        _ = eqToHom (congrArg (fun Z : KanCat.{u} =>
            (D.obj a ⟶[SSet.{u}] Z)) D.obj_tip).symm ≫
            eqToHom (congrArg (fun Z : KanCat.{u} =>
              (D.obj a ⟶[SSet.{u}] Z)) D.obj_tip) := by rw [he0, hobj]
        _ = 𝟙 _ := by rw [eqToHom_trans]; congr 1
    have eP : ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
        (D.obj a ⟶[SSet.{u}] A i) := by
      rw [D.coord_tip i, D.obj_of_ne a ha, D.coord_obj_of_ne a ha i]
    have hmap : D.map a (inverseTip n) = D.mixedLift a ha ≫ eqToHom e0 := by
      rw [D.map_of_ne_tip a ha]
    rw [hmap]
    simp only [tipProjection, mappingWhiskerLeft, eHomWhiskerLeft_hom_comp,
      Category.assoc, eqToHom_hom]
    calc
      _ = D.mixedLift a ha ≫
          ((eqToHom e0 ≫ eHomWhiskerLeft SSet.{u} (D.obj a).obj
            (eqToHom D.obj_tip).hom) ≫
            eHomWhiskerLeft SSet.{u} (D.obj a).obj (KanCat.productProjection A i).hom) ≫
          eHomWhiskerLeft SSet.{u} (D.obj a).obj (eqToHom (D.coord_tip i).symm).hom := by
        simp only [Category.assoc, eqToHom_hom]
      _ = D.mixedLift a ha ≫
          eHomWhiskerLeft SSet.{u} (D.obj a).obj (KanCat.productProjection A i).hom ≫
          eHomWhiskerLeft SSet.{u} (D.obj a).obj (eqToHom (D.coord_tip i).symm).hom := by
        rw [hcancel, Category.id_comp]
      _ = ((D.coord i).map a (inverseTip n) ≫ eqToHom eP) ≫
          eHomWhiskerLeft SSet.{u} (D.obj a).obj (eqToHom (D.coord_tip i).symm).hom := by
        simpa only [mappingWhiskerLeft, Category.assoc] using
          congrArg (fun f => f ≫
            eHomWhiskerLeft SSet.{u} (D.obj a).obj (eqToHom (D.coord_tip i).symm).hom)
            (D.mixedLift_projection_set a ha i)
      _ = (D.coord i).map a (inverseTip n) ≫ eqToHom eP ≫
          eHomWhiskerLeft SSet.{u} (D.obj a).obj (eqToHom (D.coord_tip i).symm).hom := by
        simp only [Category.assoc]
      _ = (D.coord i).map a (inverseTip n) ≫
          (eqToHom (congrArg (fun Z : KanCat.{u} =>
            mapping ((D.coord i).obj a).obj Z.obj) (D.coord_tip i)) ≫
            eHomWhiskerRight SSet.{u} (eqToHom hX).hom (A i).obj) ≫
          eHomWhiskerLeft SSet.{u} (D.obj a).obj (eqToHom (D.coord_tip i).symm).hom := by
        have htip := mapping_eqToHom_target_source_set hX (D.coord_tip i)
        rw [← htip]
      _ = (D.coord i).map a (inverseTip n) ≫
          eqToHom (congrArg (fun Z =>
            (D.coord i).obj a ⟶[SSet.{u}] Z) (D.coord_tip i)) ≫
          eHomWhiskerRight SSet.{u} (eqToHom hX).hom (A i).obj ≫
          eHomWhiskerLeft SSet.{u} (D.obj a).obj (eqToHom (D.coord_tip i).symm).hom := by
        simp only [Category.assoc]
      _ = (D.coord i).map a (inverseTip n) ≫
          eqToHom (congrArg (fun Z =>
            (D.coord i).obj a ⟶[SSet.{u}] Z) (D.coord_tip i)) ≫
          eHomWhiskerRight SSet.{u} (eqToHom hX).hom (A i).obj ≫
          eqToHom (show ((D.obj a) ⟶[SSet.{u}] A i) =
            ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) by
              rw [← hX, D.coord_tip i]) ≫
          eHomWhiskerRight SSet.{u} (eqToHom hX).hom ((D.coord i).obj (inverseTip n)).obj := by
        rw [eqToHom_mapping_whisker_set hX (D.coord_tip i).symm]
      _ = (D.coord i).map a (inverseTip n) ≫
          (eqToHom (congrArg (fun Z =>
            (D.coord i).obj a ⟶[SSet.{u}] Z) (D.coord_tip i)) ≫
            eHomWhiskerRight SSet.{u} (eqToHom hX).hom (A i).obj) ≫
          eqToHom (show ((D.obj a) ⟶[SSet.{u}] A i) =
            ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) by
              rw [← hX, D.coord_tip i]) ≫
          eHomWhiskerRight SSet.{u} (eqToHom hX).hom ((D.coord i).obj (inverseTip n)).obj := by
        simp only [Category.assoc]
      _ = (D.coord i).map a (inverseTip n) ≫
          eHomWhiskerRight SSet.{u} (eqToHom hX).hom ((D.coord i).obj (inverseTip n)).obj := by
        have htip := mapping_eqToHom_target_source_set hX (D.coord_tip i)
        rw [htip]
        have hp : ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
            ((D.obj a) ⟶[SSet.{u}] A i) := by rw [hX, D.coord_tip i]
        have hq : ((D.obj a) ⟶[SSet.{u}] A i) =
            ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) := by
          rw [← hX, D.coord_tip i]
        have hcancel : eqToHom hp ≫ eqToHom hq = 𝟙 _ := by
          rw [eqToHom_trans hp hq]
          congr 1
        simpa only [hp, hq, Category.assoc, Category.id_comp] using congrArg (fun f =>
          (D.coord i).map a (inverseTip n) ≫ f ≫
            eHomWhiskerRight SSet.{u} (eqToHom hX).hom ((D.coord i).obj (inverseTip n)).obj) hcancel
      _ = _ := by
        rw [D.objectProjection_eqToHom a ha i]
        rfl

  have htip :
      (D.map a (inverseTip n) ≫
        mappingWhiskerLeft (C := SSet.{u}) (D.obj a).obj (D.tipProjection i).hom) ≫
        mappingWhiskerLeft (C := SSet.{u}) (D.obj a).obj (eqToHom (D.coord_tip i)).hom =
      D.map a (inverseTip n) ≫
        mappingWhiskerLeft (C := SSet.{u}) (D.obj a).obj (D.tipProjectionSet i) := by
    simp only [mappingWhiskerLeft, tipProjection, tipProjectionSet,
      eHomWhiskerLeft_hom_comp, Category.assoc, eqToHom_hom]
    rw [← eHomWhiskerLeft_comp]
    simp
  rw [← htip]
  apply SSet.hom_ext
  intro m
  have h := congrArg (fun f => (f ≫
      mappingWhiskerLeft (D.obj a).obj (eqToHom (D.coord_tip i)).hom).app m) hE
  simp only [mappingWhiskerLeft, mappingWhiskerRight] at h
  simp only [mappingWhiskerLeft, mappingWhiskerRight]
  erw [h]
  rw [D.objectProjection_eqToHom a ha i]
  simp only [eqToHom_hom]
  have htransport := eHomWhiskerRight_comp_eHomWhiskerLeft_eqToHom
    hX (D.coord_tip i)
  have htarget := congrArg
    (fun f => (D.coord i).map a (inverseTip n) ≫ f) htransport
  have htargetApp := congrArg (fun f => f.app m) htarget
  simpa only [mappingWhiskerLeft, mappingWhiskerRight, Category.assoc,
    eqToHom_hom] using htargetApp

private theorem eComp_assoc_app {X Y Z W : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x : (mapping X Y).obj n) (y : (mapping Y Z).obj n)
    (z : (mapping Z W).obj n) :
    (eComp SSet.{u} X Z W).app n ((eComp SSet.{u} X Y Z).app n (x, y), z) =
      (eComp SSet.{u} X Y W).app n (x, (eComp SSet.{u} Y Z W).app n (y, z)) :=
  congrArg (fun p ↦ p.app n (x, y, z)) (e_assoc SSet.{u} X Y Z W)

private theorem comp_projection_app {X Y Z U V W : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (p : X ⟶ U) (q : Y ⟶ V) (r : Z ⟶ W)
    (f : (mapping U V).obj n) (g : (mapping V W).obj n)
    (x : (mapping X Y).obj n) (y : (mapping Y Z).obj n)
    (hx : (mappingWhiskerLeft X q).app n x = (mappingWhiskerRight p (Y := V)).app n f)
    (hy : (mappingWhiskerLeft Y r).app n y = (mappingWhiskerRight q (Y := W)).app n g) :
    (mappingWhiskerLeft X r).app n ((mappingComp X Y Z).app n (x, y)) =
      (mappingWhiskerRight p (Y := W)).app n ((mappingComp U V W).app n (f, g)) := by
  change (eComp SSet.{u} X Z W).app n ((eComp SSet.{u} X Y Z).app n (x, y), _) = _
  rw [eComp_assoc_app]
  change (eComp SSet.{u} X Y W).app n (x, (mappingWhiskerLeft Y r).app n y) = _
  rw [hy]
  change (eComp SSet.{u} X Y W).app n (x, (eComp SSet.{u} Y V W).app n (_, g)) = _
  rw [← eComp_assoc_app]
  change (eComp SSet.{u} X V W).app n ((mappingWhiskerLeft X q).app n x, g) = _
  rw [hx]
  exact (congrArg (fun k ↦ k.app n (f, g))
    (eComp_eHomWhiskerRight SSet.{u} p V W)).symm

private theorem mixedLift_natural_projection (a b : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (hb : b ≠ inverseTip n) (i : I) :
    eComp SSet.{u} a b (inverseTip n) ≫ D.mixedLift a ha ≫
        mappingWhiskerLeft (D.obj a).obj
          (KanCat.productProjection A i).hom =
      (D.map a b ⊗ₘ
          D.mixedLift b hb) ≫
        eComp SSet.{u}
          (D.obj a)
          (D.obj b)
          (KanCat.product A) ≫
        mappingWhiskerLeft (D.obj a).obj
          (KanCat.productProjection A i).hom := by
  let k : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) (InversePrefixDomain.{u} n) :=
    SimplicialThickening.functor (inverseDropOrder n)
  have hX : D.obj a = (D.coord i).obj a :=
    (D.obj_of_ne a ha).trans (D.coord_obj_of_ne a ha i).symm
  have hYb : D.obj b = (D.coord i).obj b :=
    (D.obj_of_ne b hb).trans (D.coord_obj_of_ne b hb i).symm
  have hY := D.coord_tip i
  have hA : ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
      (D.obj a ⟶[SSet.{u}] A i) := by
    rw [D.coord_tip i, hX]
  have hB : ((D.coord i).obj b ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
      (D.obj b ⟶[SSet.{u}] A i) := by
    rw [D.coord_tip i, hYb]
  have hB' : mapping ((D.coord i).obj b).obj ((D.coord i).obj (inverseTip n)).obj =
      mapping ((D.coord i).obj b).obj (A i).obj := by rw [hY]
  have hE : mapping ((D.coord i).obj a).obj ((D.coord i).obj (inverseTip n)).obj =
      mapping ((D.coord i).obj a).obj (A i).obj := by rw [hY]
  have htrans : eqToHom hA = eqToHom hE ≫
      mappingWhiskerRight (D.objectProjection a i).hom := by
    have ht := eHomWhiskerRight_eqToHom_hom hX (Y := A i)
    rw [D.objectProjection_eqToHom a ha i]
    change eqToHom hA = eqToHom hE ≫
      eHomWhiskerRight SSet.{u} (eqToHom hX).hom (A i).obj
    rw [ht, ← eqToHom_trans]
  have hmc := transport_map_comp
    (A := (D.coord i).obj a) (B := (D.coord i).obj b)
    (D := (D.coord i).obj (inverseTip n)) (A' := (D.coord i).obj a)
    (B' := (D.coord i).obj b) (D' := A i)
    (r := eComp SSet.{u} a b (inverseTip n))
    (f := (D.coord i).map a b) (g := (D.coord i).map b (inverseTip n))
    (k := (D.coord i).map a (inverseTip n)) rfl rfl hY
      ((D.coord i).map_comp a b (inverseTip n))
  calc
    _ = eComp SSet.{u} a b (inverseTip n) ≫
        (D.mixedLift a ha ≫
          mappingWhiskerLeft (D.obj a).obj
            (KanCat.productProjection A i).hom) := rfl
    _ = eComp SSet.{u} a b (inverseTip n) ≫
        ((D.coord i).map a (inverseTip n) ≫ eqToHom hA) := by
      rw [D.mixedLift_projection_set]
    _ = (eComp SSet.{u} a b (inverseTip n) ≫
        (D.coord i).map a (inverseTip n)) ≫ eqToHom hA := by rw [Category.assoc]
    _ = (eComp SSet.{u} a b (inverseTip n) ≫
        (D.coord i).map a (inverseTip n)) ≫ eqToHom hE ≫
        mappingWhiskerRight (D.objectProjection a i).hom := by rw [htrans]
    _ = ((eComp SSet.{u} a b (inverseTip n) ≫
        (D.coord i).map a (inverseTip n)) ≫ eqToHom hE) ≫
        mappingWhiskerRight (D.objectProjection a i).hom := by simp only [Category.assoc]
    _ = (((D.coord i).map a b ⊗ₘ
          ((D.coord i).map b (inverseTip n) ≫ eqToHom (show
            mapping ((D.coord i).obj b).obj ((D.coord i).obj (inverseTip n)).obj =
              mapping ((D.coord i).obj b).obj (A i).obj by rw [hY]))) ≫
        eComp SSet.{u} ((D.coord i).obj a) ((D.coord i).obj b) (A i)) ≫
        mappingWhiskerRight (C := SSet.{u}) (D.objectProjection a i).hom := by
      convert congrArg (fun f => f ≫ mappingWhiskerRight (C := SSet.{u})
        (D.objectProjection a i).hom) hmc using 1 <;>
        simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    _ = _ := by
      apply SSet.hom_ext
      intro m
      ext z
      rcases z with ⟨x, y⟩
      have hx := congrArg (fun f => f.app m x) (D.map_projection_of_ne a b ha hb i)
      have hy0 := congrArg (fun f => f.app m y) (D.mixedLift_projection_set b hb i)
      have hrel : eqToHom hB' ≫
          mappingWhiskerRight (D.objectProjection b i).hom (Y := (A i).obj) =
          eqToHom hB := by
        have t : mapping ((D.coord i).obj b).obj (A i).obj =
            mapping (D.obj b).obj (A i).obj := by rw [hYb]
        have ht := eHomWhiskerRight_eqToHom_hom hYb (Y := A i)
        rw [D.objectProjection_eqToHom b hb i]
        change eqToHom hB' ≫
          eHomWhiskerRight SSet.{u} (eqToHom hYb).hom (A i).obj = eqToHom hB
        change eHomWhiskerRight SSet.{u} (eqToHom hYb).hom (A i).obj = eqToHom t at ht
        rw [ht, ← eqToHom_trans hB' t]
      have hnat :
          (((D.coord i).map b (inverseTip n) ≫
            (eqToHom hB' ≫ mappingWhiskerRight (D.objectProjection b i).hom
              (Y := (A i).obj))).app m y) =
          (((D.coord i).map b (inverseTip n) ≫ eqToHom hB).app m y) := by
        rw [hrel]
        rfl
      have hy : (mappingWhiskerLeft (D.obj b).obj
          (KanCat.productProjection A i).hom).app m
            ((D.mixedLift b hb).app m y) =
          (mappingWhiskerRight (D.objectProjection b i).hom (Y := (A i).obj)).app m
            (((D.coord i).map b (inverseTip n) ≫ eqToHom hB').app m y) := by
        simp only [mappingWhiskerLeft] at hy0
        calc
          _ = (((D.coord i).map b (inverseTip n) ≫ eqToHom hB).app m y) := hy0
          _ = (((D.coord i).map b (inverseTip n) ≫
              (eqToHom hB' ≫ mappingWhiskerRight (D.objectProjection b i).hom
                (Y := (A i).obj))).app m y) := hnat.symm
          _ = _ := rfl
      change
        (mappingWhiskerRight (D.objectProjection a i).hom (Y := (A i).obj)).app m
          ((mappingComp ((D.coord i).obj a).obj ((D.coord i).obj b).obj (A i).obj).app m
            (((D.coord i).map a b).app m x,
              ((D.coord i).map b (inverseTip n) ≫ eqToHom hB').app m y)) =
        (mappingWhiskerLeft (D.obj a).obj (KanCat.productProjection A i).hom).app m
          ((mappingComp (D.obj a).obj (D.obj b).obj (KanCat.product A).obj).app m
            ((D.map a b).app m x, (D.mixedLift b hb).app m y))
      exact (comp_projection_app
        (D.objectProjection a i).hom (D.objectProjection b i).hom
        (KanCat.productProjection A i).hom
        (((D.coord i).map a b).app m x)
        (((D.coord i).map b (inverseTip n) ≫ eqToHom hB').app m y)
        ((D.map a b).app m x)
        ((D.mixedLift b hb).app m y) hx hy).symm



theorem mixedLift_natural (a b : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (hb : b ≠ inverseTip n) :
    eComp SSet.{u} a b (inverseTip n) ≫ D.mixedLift a ha =
      (D.map a b ⊗ₘ
          D.mixedLift b hb) ≫
        eComp SSet.{u}
          (D.obj a)
          (D.obj b)
          (KanCat.product A) := by
  let k : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) (InversePrefixDomain.{u} n) :=
    SimplicialThickening.functor (inverseDropOrder n)
  change eComp SSet.{u} a b (inverseTip n) ≫ D.mixedLift a ha =
    ((D.map a b ⊗ₘ D.mixedLift b hb) ≫
      eComp SSet.{u} (D.obj a) (D.obj b) (KanCat.product A))
  let e := (KanCat.productHomIsoOfSSetEnriched
    (D.obj a).obj A).hom
  suffices h : (eComp SSet.{u} a b (inverseTip n) ≫ D.mixedLift a ha) ≫ e =
      (((D.map a b ⊗ₘ D.mixedLift b hb) ≫
        eComp SSet.{u} (D.obj a) (D.obj b) (KanCat.product A)) ≫ e) by
    exact (cancel_mono e).mp h
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc]
  have hp := KanCat.productHomIsoOfSSetEnriched_hom_π
    (D.obj a).obj A i
  change e ≫ Pi.π (fun j : I => D.obj a ⟶[SSet.{u}] A j) i =
    mappingWhiskerLeft (D.obj a).obj
      (KanCat.productProjection A i).hom at hp
  erw [hp]
  exact D.mixedLift_natural_projection a b ha hb i

theorem map_id (a : InverseDomain.{u} n) :
    eId SSet.{u} a ≫ D.map a a = eId SSet.{u} (D.obj a) := by
  classical
  by_cases ha : a = inverseTip n
  · subst a
    simp [map]
    rfl
  · let k := SimplicialThickening.functor (inverseDropOrder n)
    have hka : k.obj a = inversePrefixDrop a ha := by
      change ({ as := inverseDropOrder n a.as } : InversePrefixDomain.{u} n) = _
      congr
    have hA : D.base.obj (k.obj a) = D.obj a := by rw [hka, D.obj_of_ne a ha]
    simp only [map, dite_eq_right ha]
    change eId SSet.{u} a ≫ (k.map a a ≫ D.base.map (k.obj a) (k.obj a) ≫
      eqToHom (by rw [hka]; simp [ha])) = _
    rw [← Category.assoc, k.map_id, ← Category.assoc, D.base.map_id]
    simp [hA]


theorem map_comp (a b c : InverseDomain.{u} n) :
    eComp SSet.{u} a b c ≫ D.map a c =
      (D.map a b ⊗ₘ D.map b c) ≫
        eComp SSet.{u} (D.obj a) (D.obj b) (D.obj c) := by
  classical
  by_cases ha : a = inverseTip n
  · subst a
    by_cases hb : b = inverseTip n
    · subst b
      by_cases hc : c = inverseTip n
      · subst c
        let hY : KanCat.product A = D.obj (inverseTip n) := D.obj_tip.symm
        let m := toUnit (inverseTip n ⟶[SSet.{u}] inverseTip n) ≫
          eId SSet.{u} (KanCat.product A)
        simp only [map, dite_true]
        refine transport_map_comp (r := eComp SSet.{u} (inverseTip n) (inverseTip n) (inverseTip n))
          (f := m) (g := m) (k := m) hY hY hY ?_
        rw [thickening_eComp_to_self]
        exact (tensorHom_constRight_kan
          (B := (inverseTip n ⟶[SSet.{u}] inverseTip n)) m).symm
      · exact (IsInitial.ofStrict (snd _ _)
          (initialHom (inverseTip n) c ((Fin.le_last c.as.down).lt_of_ne
            (fun h ↦ hc (inverseThickeningExt (ULift.ext h)))))).hom_ext _ _
    · exact (IsInitial.ofStrict (fst _ _)
        (initialHom (inverseTip n) b ((Fin.le_last b.as.down).lt_of_ne
          (fun h ↦ hb (inverseThickeningExt (ULift.ext h)))))).hom_ext _ _
  · by_cases hb : b = inverseTip n
    · subst b
      by_cases hc : c = inverseTip n
      · subst c
        let hY : KanCat.product A = D.obj (inverseTip n) := D.obj_tip.symm
        let hA : D.obj a = D.obj a := rfl
        simp only [map, dite_eq_right ha, dite_true]
        let m := D.mixedLift a ha
        let nn := toUnit (inverseTip n ⟶[SSet.{u}] inverseTip n) ≫
          eId SSet.{u} (KanCat.product A)
        refine transport_map_comp (r := eComp SSet.{u} a (inverseTip n) (inverseTip n))
          (f := m) (g := nn) (k := m) hA hY hY ?_
        rw [thickening_eComp_to_self]
        exact (tensorHom_constRight_kan
          (B := (inverseTip n ⟶[SSet.{u}] inverseTip n)) m).symm
      · exact (IsInitial.ofStrict (snd _ _)
          (initialHom (inverseTip n) c ((Fin.le_last c.as.down).lt_of_ne
            (fun h ↦ hc (inverseThickeningExt (ULift.ext h)))))).hom_ext _ _
    · by_cases hc : c = inverseTip n
      · subst c
        let hY : KanCat.product A = D.obj (inverseTip n) := D.obj_tip.symm
        simp only [map, dite_eq_right ha, dite_eq_right hb, dite_true]
        let nn := D.mixedLift b hb
        let k := SimplicialThickening.functor (inverseDropOrder n)
        have hka : k.obj a = inversePrefixDrop a ha := rfl
        have hkb : k.obj b = inversePrefixDrop b hb := rfl
        refine transport_map_comp (A := D.obj a) (B := D.obj b) (D := KanCat.product A)
          (A' := D.obj a) (B' := D.obj b) (D' := D.obj (inverseTip n))
          (r := eComp SSet.{u} a b (inverseTip n))
          (f := k.map a b ≫ D.base.map (k.obj a) (k.obj b) ≫
            eqToHom (by rw [hka, hkb]; simp [ha, hb]))
          (g := nn) (k := D.mixedLift a ha) rfl rfl hY ?_
        rw [D.mixedLift_natural a b ha hb]
        simp only [map, dite_eq_right ha, dite_eq_right hb]
        rfl
      · simp only [map, dite_eq_right ha, dite_eq_right hb, dite_eq_right hc]
        let k := SimplicialThickening.functor (inverseDropOrder n)
        have hA : D.base.obj (k.obj a) = D.obj a := by
          change D.base.obj (inversePrefixDrop a ha) = D.obj a
          exact (D.obj_of_ne a ha).symm
        have hB : D.base.obj (k.obj b) = D.obj b := by
          change D.base.obj (inversePrefixDrop b hb) = D.obj b
          exact (D.obj_of_ne b hb).symm
        have hC : D.base.obj (k.obj c) = D.obj c := by
          change D.base.obj (inversePrefixDrop c hc) = D.obj c
          exact (D.obj_of_ne c hc).symm
        refine transport_map_comp
          (A := D.base.obj (k.obj a)) (B := D.base.obj (k.obj b))
          (D := D.base.obj (k.obj c)) (A' := D.obj a) (B' := D.obj b) (D' := D.obj c)
          (U := a ⟶[SSet.{u}] b) (V := b ⟶[SSet.{u}] c) (W := a ⟶[SSet.{u}] c)
          (r := eComp SSet.{u} a b c)
          (f := k.map a b ≫ D.base.map (k.obj a) (k.obj b))
          (g := k.map b c ≫ D.base.map (k.obj b) (k.obj c))
          (k := k.map a c ≫ D.base.map (k.obj a) (k.obj c)) hA hB hC ?_
        calc
          eComp SSet.{u} a b c ≫
              (k.map a c ≫ D.base.map (k.obj a) (k.obj c)) =
            (eComp SSet.{u} a b c ≫ k.map a c) ≫
              D.base.map (k.obj a) (k.obj c) := (Category.assoc _ _ _).symm
          _ = ((k.map a b ⊗ₘ k.map b c) ≫
              eComp SSet.{u} (k.obj a) (k.obj b) (k.obj c)) ≫
              D.base.map (k.obj a) (k.obj c) := by rw [k.map_comp]
          _ = (k.map a b ⊗ₘ k.map b c) ≫
              (eComp SSet.{u} (k.obj a) (k.obj b) (k.obj c) ≫
                D.base.map (k.obj a) (k.obj c)) := Category.assoc _ _ _
          _ = (k.map a b ⊗ₘ k.map b c) ≫
              ((D.base.map (k.obj a) (k.obj b) ⊗ₘ
                  D.base.map (k.obj b) (k.obj c)) ≫
                eComp SSet.{u} (D.base.obj (k.obj a)) (D.base.obj (k.obj b))
                  (D.base.obj (k.obj c))) := by rw [D.base.map_comp]
          _ = _ := by
            rw [← tensorHom_comp_tensorHom]
            simp only [Category.assoc]



private theorem inversePrefixDrop_map (n : ℕ) (a b : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (hb : b ≠ inverseTip n) :
    (SimplicialThickening.functor (inverseDropOrder n)).map a b ≫
      (SimplicialThickening.functor (inversePrefixOrder n)).map
        (inversePrefixDrop a ha) (inversePrefixDrop b hb) =
    eqToHom (show (a ⟶[SSet.{u}] b) =
      ((SimplicialThickening.functor (inversePrefixOrder n)).obj (inversePrefixDrop a ha) ⟶[SSet.{u}]
        (SimplicialThickening.functor (inversePrefixOrder n)).obj (inversePrefixDrop b hb)) by
      rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]) := by
  let q := (inversePrefixOrder n).comp (inverseDropOrder n)
  have hq : SimplicialThickening.functor q =
      (SimplicialThickening.functor (inverseDropOrder n)).comp SSet.{u}
        (SimplicialThickening.functor (inversePrefixOrder n)) :=
    SimplicialThickening.functor_comp _ _
  have hqm0 : HEq ((SimplicialThickening.functor q).map a b)
      (((SimplicialThickening.functor (inverseDropOrder n)).comp SSet.{u}
        (SimplicialThickening.functor (inversePrefixOrder n))).map a b) := by
    rw [hq]
  have hqm : (SimplicialThickening.functor q).map a b =
      (SimplicialThickening.functor (inverseDropOrder n)).map a b ≫
        (SimplicialThickening.functor (inversePrefixOrder n)).map
          (inversePrefixDrop a ha) (inversePrefixDrop b hb) := by
    exact eq_of_heq hqm0
  have h : (a ⟶[SSet.{u}] b) =
      ((SimplicialThickening.functor (inversePrefixOrder n)).obj (inversePrefixDrop a ha) ⟶[SSet.{u}]
        (SimplicialThickening.functor (inversePrefixOrder n)).obj (inversePrefixDrop b hb)) := by
    rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]
  rw [← hqm]
  change nerveMap (SimplicialThickening.functorMap q a b) = eqToHom h
  have hqaObj : q a.as = a.as :=
    congrArg SimplicialThickening.as (inversePrefix_preprefix a ha)
  have hqbObj : q b.as = b.as :=
    congrArg SimplicialThickening.as (inversePrefix_preprefix b hb)
  have hqfix (s : ULift.{u} (Fin (n + 2))) (hs : s ≤ b.as) : q s = s := by
    have hbval : b.as.down.val ≤ n := by
      have hlast : b.as.down.val ≤ n + 1 := Fin.le_last b.as.down
      have hne : b.as.down.val ≠ n + 1 := by
        intro h
        apply hb
        apply inverseThickeningExt
        apply ULift.ext
        apply Fin.ext
        exact h
      omega
    have hsval : s.down.val ≤ n := by
      change s.down.val ≤ b.as.down.val at hs
      exact hs.trans hbval
    apply ULift.ext
    apply Fin.ext
    change min s.down.val n = s.down.val
    rw [min_eq_left hsval]
  have hpair : (a.as, b.as) = (q a.as, q b.as) :=
    Prod.ext hqaObj.symm hqbObj.symm
  let pathCat := fun p : ULift.{u} (Fin (n + 2)) × ULift.{u} (Fin (n + 2)) =>
    @Cat.of (SimplicialThickening.Path p.1 p.2)
      (SimplicialThickening.instCategoryHom { as := p.1 } { as := p.2 })
  have hCat : Cat.of (a ⟶ b) =
      Cat.of (({ as := q a.as } : InverseDomain.{u} n) ⟶
        ({ as := q b.as } : InverseDomain.{u} n)) :=
    congrArg pathCat hpair
  have hFbase (x y x' y' : ULift.{u} (Fin (n + 2)))
      (F : (({ as := x } : InverseDomain.{u} n) ⟶ ({ as := y } : InverseDomain.{u} n)) ⥤
        (({ as := x' } : InverseDomain.{u} n) ⟶ ({ as := y' } : InverseDomain.{u} n)))
      (hx : x' = x) (hy : y' = y) (hobj : ∀ I, (F.obj I).I = I.I)
      :
      F = (eqToHom (congrArg pathCat
        (show (x, y) = (x', y') from Prod.ext hx.symm hy.symm))).toFunctor := by
    cases hx
    cases hy
    simp only [eqToHom_refl]
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro I
      apply SimplicialThickening.hom_ext
      intro t
      change t ∈ (F.obj I).I ↔ t ∈ I.I
      rw [hobj I]
    · intro I J f
      apply InducedCategory.Hom.ext
      exact Subsingleton.elim _ _
  have hF : SimplicialThickening.functorMap q a b =
      (eqToHom hCat).toFunctor := by
    apply hFbase a.as b.as (q a.as) (q b.as) _ hqaObj hqbObj
    intro I
    apply Set.Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have hfix := hqfix s (I.le_right s hs)
      simpa only [hfix] using hs
    · intro t ht
      exact ⟨t, ht, hqfix t (I.le_right t ht)⟩
  rw [hF]
  have hh : h = congrArg (fun X : Cat.{u} => (nerve X : SSet.{u})) hCat :=
    Subsingleton.elim _ _
  rw [hh]
  exact eqToHom_map nerveFunctor hCat


/-- The preimage data attached to an actual simplex at the strict product. -/
def ofProductFunctor (F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u})
    (hF : F.obj (inverseTip n) = KanCat.product A) : ProductSlicePreimage A n where
  base := inversePrefixFunctor F
  coord i := postcomposeEnrichedFunctor F (inverseTip n) (fun a ↦ Fin.le_last a.down)
    (eqToHom hF ≫ KanCat.productProjection A i)
  coord_tip i := postcomposeEnrichedFunctor_obj_eq F (inverseTip n)
    (fun a ↦ Fin.le_last a.down) (eqToHom hF ≫ KanCat.productProjection A i)
  coord_prefix i := by
    exact postcomposeEnrichedFunctor_precomp_of_avoids (inversePrefixOrder n) F
      (inverseTip n) (fun a ↦ Fin.le_last a.down)
      (eqToHom hF ≫ KanCat.productProjection A i) (fun a h ↦ (ne_of_lt (Fin.castSucc_lt_last a.down))
        (by
          apply Fin.ext
          simpa [inversePrefixOrder] using congrArg ULift.down h))
  coord_drop_obj i a ha := by
    change F.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj
      (inversePrefixDrop a ha)) = _
    rw [inversePrefix_preprefix a ha]
    exact (postcomposeEnrichedFunctor_obj_of_ne F (inverseTip n)
      (fun a ↦ Fin.le_last a.down) (eqToHom hF ≫ KanCat.productProjection A i) a ha).symm
  coord_drop_map i a b ha hb := by
    let g := eqToHom hF ≫ KanCat.productProjection A i
    have hmap := postcomposeEnrichedFunctor_map_of_ne F (inverseTip n)
      (fun a ↦ Fin.le_last a.down) g a b ha hb
    have ho (c : InverseDomain.{u} n) (hc : c ≠ inverseTip n) :
        (inversePrefixFunctor F).obj
            ((SimplicialThickening.functor (inverseDropOrder n)).obj c) =
          (postcomposeEnrichedFunctor F (inverseTip n)
            (fun a ↦ Fin.le_last a.down) g).obj c := by
      change F.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj
        (inversePrefixDrop c hc)) = _
      rw [inversePrefix_preprefix c hc]
      exact (postcomposeEnrichedFunctor_obj_of_ne F (inverseTip n)
        (fun a ↦ Fin.le_last a.down) g c hc).symm
    have hobjA : (inversePrefixFunctor F).obj
        ((SimplicialThickening.functor (inverseDropOrder n)).obj a) = F.obj a := by
      change F.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj
        (inversePrefixDrop a ha)) = _
      rw [inversePrefix_preprefix a ha]
    have hobjB : (inversePrefixFunctor F).obj
        ((SimplicialThickening.functor (inverseDropOrder n)).obj b) = F.obj b := by
      change F.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj
        (inversePrefixDrop b hb)) = _
      rw [inversePrefix_preprefix b hb]
    have hbase : (SimplicialThickening.functor (inverseDropOrder n)).map a b ≫
        (inversePrefixFunctor F).map
          ((SimplicialThickening.functor (inverseDropOrder n)).obj a)
          ((SimplicialThickening.functor (inverseDropOrder n)).obj b) ≫
        eqToHom (show
          ((inversePrefixFunctor F).obj
              ((SimplicialThickening.functor (inverseDropOrder n)).obj a) ⟶[SSet.{u}]
            (inversePrefixFunctor F).obj
              ((SimplicialThickening.functor (inverseDropOrder n)).obj b)) =
          (F.obj a ⟶[SSet.{u}] F.obj b) by rw [hobjA, hobjB]) = F.map a b := by
      let k := SimplicialThickening.functor (inverseDropOrder n)
      let p := SimplicialThickening.functor (inversePrefixOrder n)
      let h : (a ⟶[SSet.{u}] b) =
          (p.obj (inversePrefixDrop a ha) ⟶[SSet.{u}] p.obj (inversePrefixDrop b hb)) := by
        rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]
      let E : (F.obj (p.obj (inversePrefixDrop a ha)) ⟶[SSet.{u}]
          F.obj (p.obj (inversePrefixDrop b hb))) =
          (F.obj a ⟶[SSet.{u}] F.obj b) := by
        rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]
      have hm : k.map a b ≫ p.map (inversePrefixDrop a ha) (inversePrefixDrop b hb) =
          eqToHom h := inversePrefixDrop_map n a b ha hb
      have hFmap : HEq (F.map (p.obj (inversePrefixDrop a ha))
          (p.obj (inversePrefixDrop b hb))) (F.map a b) := by
        rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]
      change ((k.map a b ≫
        (p.map (inversePrefixDrop a ha) (inversePrefixDrop b hb) ≫
          F.map (p.obj (inversePrefixDrop a ha)) (p.obj (inversePrefixDrop b hb)))) ≫
        eqToHom E) = F.map a b
      calc
        ((k.map a b ≫
            (p.map (inversePrefixDrop a ha) (inversePrefixDrop b hb) ≫
              F.map (p.obj (inversePrefixDrop a ha)) (p.obj (inversePrefixDrop b hb)))) ≫
            eqToHom E) =
          ((k.map a b ≫ p.map (inversePrefixDrop a ha) (inversePrefixDrop b hb)) ≫
            F.map (p.obj (inversePrefixDrop a ha)) (p.obj (inversePrefixDrop b hb))) ≫
              eqToHom E := by simp only [Category.assoc]
        _ = (eqToHom h ≫
            F.map (p.obj (inversePrefixDrop a ha)) (p.obj (inversePrefixDrop b hb))) ≫
              eqToHom E := by rw [hm]
        _ = F.map a b :=
          by simpa only [Category.assoc] using
            ((conj_eqToHom_iff_heq' (F.map a b) (F.map (p.obj (inversePrefixDrop a ha))
              (p.obj (inversePrefixDrop b hb))) h E).2 hFmap.symm).symm
    change (SimplicialThickening.functor (inverseDropOrder n)).map a b ≫
        (inversePrefixFunctor F).map
          ((SimplicialThickening.functor (inverseDropOrder n)).obj a)
          ((SimplicialThickening.functor (inverseDropOrder n)).obj b) ≫
        eqToHom (by rw [ho a ha, ho b hb]) =
      (postcomposeEnrichedFunctor F (inverseTip n) (fun a ↦ Fin.le_last a.down) g).map a b
    rw [show eqToHom (show
        ((inversePrefixFunctor F).obj
            ((SimplicialThickening.functor (inverseDropOrder n)).obj a) ⟶[SSet.{u}]
          (inversePrefixFunctor F).obj
            ((SimplicialThickening.functor (inverseDropOrder n)).obj b)) =
        ((postcomposeEnrichedFunctor F (inverseTip n) (fun a ↦ Fin.le_last a.down) g).obj a ⟶[SSet.{u}]
          (postcomposeEnrichedFunctor F (inverseTip n) (fun a ↦ Fin.le_last a.down) g).obj b) by
        rw [ho a ha, ho b hb]) =
      eqToHom (show
        ((inversePrefixFunctor F).obj
            ((SimplicialThickening.functor (inverseDropOrder n)).obj a) ⟶[SSet.{u}]
          (inversePrefixFunctor F).obj
            ((SimplicialThickening.functor (inverseDropOrder n)).obj b)) =
        (F.obj a ⟶[SSet.{u}] F.obj b) by rw [hobjA, hobjB]) ≫
      eqToHom (show (F.obj a ⟶[SSet.{u}] F.obj b) =
        ((postcomposeEnrichedFunctor F (inverseTip n) (fun a ↦ Fin.le_last a.down) g).obj a ⟶[SSet.{u}]
          (postcomposeEnrichedFunctor F (inverseTip n) (fun a ↦ Fin.le_last a.down) g).obj b) by
        rw [← hobjA, ← hobjB, ho a ha, ho b hb]) from (eqToHom_trans _ _).symm]
    calc
      _ = F.map a b ≫ _ := congrArg (fun z ↦ z ≫ _) hbase
      _ = _ := by
        rw [← hmap]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The inverse enriched functor reconstructed from a common prefix and its coordinate extensions. -/
def inverseFunctor : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u} where
  obj := D.obj
  map := D.map
  map_id := D.map_id
  map_comp := D.map_comp


theorem inversePrefixFunctor_inverseFunctor :
    inversePrefixFunctor (inverseFunctor D) = D.base := by
  refine EnrichedFunctor.ext SSet.{u} ?_ ?_
  · intro a
    simp [inversePrefixFunctor, inverseFunctor]
  · intro a b
    exact D.map_prefix a b


theorem inverseFunctor_ofProductFunctor_obj (n : ℕ)
    (F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u})
    (hF : F.obj (inverseTip n) = KanCat.product A) (a : InverseDomain.{u} n) :
    (inverseFunctor (ofProductFunctor F hF)).obj a = F.obj a := by
  classical
  by_cases ha : a = inverseTip n
  · subst a
    simp [inverseFunctor, ofProductFunctor, hF]
  · simp [inverseFunctor, ofProductFunctor, ProductSlicePreimage.obj, ha]
    rw [inversePrefix_preprefix a ha]


private theorem hom_eq_of_heq {W X Y : SSet.{u}} (f : W ⟶ X) (g : W ⟶ Y)
    (hE : X = Y) (h : HEq f g) : f ≫ eqToHom hE = g := by
  have ht := (conj_eqToHom_iff_heq' f g rfl hE.symm).2 h
  simpa only [eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans,
    Category.comp_id] using congrArg (fun z => z ≫ eqToHom hE) ht

private theorem map_eq_of_heq {n : ℕ}
    {F G : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u}} (a b : InverseDomain.{u} n)
    (hE : (F.obj a ⟶[SSet.{u}] F.obj b) = (G.obj a ⟶[SSet.{u}] G.obj b))
    (h : HEq (F.map a b) (G.map a b)) : F.map a b ≫ eqToHom hE = G.map a b :=
  hom_eq_of_heq _ _ hE h

private theorem enriched_map_projection_transport
    {X Y T P Z : KanCat.{u}} {S : SSet.{u}}
    (hX : X = Y) (hT : T = P)
    (f : S ⟶ (Y ⟶[SSet.{u}] T)) (g : P ⟶ Z) :
    let e : (X ⟶[SSet.{u}] P) = (Y ⟶[SSet.{u}] T) := by rw [hX, ← hT]
    (f ≫ eqToHom e.symm) ≫ eHomWhiskerLeft SSet.{u} X g =
      (f ≫ eHomWhiskerLeft SSet.{u} Y (eqToHom hT ≫ g)) ≫
        eqToHom (congrArg (fun W ↦ W ⟶[SSet.{u}] Z) hX.symm) := by
  subst X
  subst T
  simp

theorem inverseFunctor_ofProductFunctor_map_mixed (n : ℕ)
    (F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u})
    (hF : F.obj (inverseTip n) = KanCat.product A) (a : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) :
    HEq ((inverseFunctor (ofProductFunctor F hF)).map a (inverseTip n))
      (F.map a (inverseTip n)) := by
  classical
  let D := ofProductFunctor F hF
  let g (i : I) := eqToHom hF ≫ KanCat.productProjection A i
  have hobj : D.obj a = F.obj a := inverseFunctor_ofProductFunctor_obj n F hF a
  have hE : (D.obj a ⟶[SSet.{u}] KanCat.product A) =
      (F.obj a ⟶[SSet.{u}] F.obj (inverseTip n)) := by rw [hobj, hF]
  have hm : HEq (D.mixedLift a ha) (F.map a (inverseTip n)) := by
    apply (conj_eqToHom_iff_heq' (D.mixedLift a ha) (F.map a (inverseTip n)) rfl hE.symm).mp
    let e := (KanCat.productHomIsoOfSSetEnriched (D.obj a).obj A).hom
    refine (cancel_mono e).mp ?_
    apply Pi.hom_ext
    intro i
    have hp := KanCat.productHomIsoOfSSetEnriched_hom_π (D.obj a).obj A i
    change e ≫ Pi.π (fun j : I => mapping (D.obj a).obj (A j).obj) i =
      eHomWhiskerLeft SSet.{u} (D.obj a).obj (KanCat.productProjection A i).hom at hp
    simp only [Category.assoc]
    erw [hp]
    have hproj := D.mixedLift_projection_set a ha i
    have hpost := postcomposeEnrichedFunctor_map_mixed F (inverseTip n)
      (fun a ↦ Fin.le_last a.down) (g i) a ha
    change D.mixedLift a ha ≫
      mappingWhiskerLeft (D.obj a).obj (KanCat.productProjection A i).hom = _
    rw [hproj]
    let R := postcomposeEnrichedFunctor F (inverseTip n)
      (fun a ↦ Fin.le_last a.down) (g i)
    have hR : (R.obj a ⟶[SSet.{u}] R.obj (inverseTip n)) =
        (F.obj a ⟶[SSet.{u}] A i) := by
      rw [postcomposeEnrichedFunctor_obj_of_ne F (inverseTip n)
        (fun a ↦ Fin.le_last a.down) (g i) a ha,
        postcomposeEnrichedFunctor_obj_eq]
    have hD : ((D.coord i).obj a ⟶[SSet.{u}] (D.coord i).obj (inverseTip n)) =
        (D.obj a ⟶[SSet.{u}] A i) := by
      rw [D.coord_tip i, D.obj_of_ne a ha, D.coord_obj_of_ne a ha i]
    have hsource : (F.obj a ⟶[SSet.{u}] A i) = (D.obj a ⟶[SSet.{u}] A i) :=
      congrArg (fun Z ↦ Z ⟶[SSet.{u}] A i) hobj.symm
    change R.map a (inverseTip n) ≫ eqToHom hR = _ at hpost
    simp only [eqToHom_refl, Category.id_comp]
    have htransport := enriched_map_projection_transport hobj hF
      (F.map a (inverseTip n)) (KanCat.productProjection A i)
    dsimp only at htransport
    simp only [Category.assoc] at htransport
    change F.map a (inverseTip n) ≫ eqToHom hE.symm ≫
      eHomWhiskerLeft SSet.{u} (D.obj a).obj (KanCat.productProjection A i).hom = _ at htransport
    dsimp only [g] at hpost
    rw [htransport]
    simp only [← Category.assoc]
    rw [← hpost]
    rw [Category.assoc, ← eqToHom_trans]
    congr 1
    · exact hD.trans (congrArg (fun Z ↦ (Z ⟶[SSet.{u}] A i)) hobj)
    · exact hsource
  change HEq ((inverseFunctor D).map a (inverseTip n)) (F.map a (inverseTip n))
  change HEq (D.map a (inverseTip n)) (F.map a (inverseTip n))
  rw [ProductSlicePreimage.map_of_ne_tip D a ha]
  have h1 : HEq (D.mixedLift a ha ≫
      eqToHom (show (D.obj a ⟶[SSet.{u}] KanCat.product A) =
        (D.obj a ⟶[SSet.{u}] D.obj (inverseTip n)) by
          rw [D.obj_of_ne a ha, D.obj_tip])) (D.mixedLift a ha) := by
    simp
  exact h1.trans hm

theorem inverseFunctor_ofProductFunctor_map_of_ne (n : ℕ)
    (F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u})
    (hF : F.obj (inverseTip n) = KanCat.product A) (a b : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (hb : b ≠ inverseTip n) :
    HEq ((inverseFunctor (ofProductFunctor F hF)).map a b) (F.map a b) := by
  classical
  let D := ofProductFunctor F hF
  let k := SimplicialThickening.functor (inverseDropOrder n)
  let p := SimplicialThickening.functor (inversePrefixOrder n)
  have hobjA : D.obj a = F.obj a := inverseFunctor_ofProductFunctor_obj n F hF a
  have hobjB : D.obj b = F.obj b := inverseFunctor_ofProductFunctor_obj n F hF b
  have hE : (D.obj a ⟶[SSet.{u}] D.obj b) = (F.obj a ⟶[SSet.{u}] F.obj b) := by
    rw [hobjA, hobjB]
  apply (conj_eqToHom_iff_heq' (D.map a b) (F.map a b) rfl hE.symm).mp
  let h : (a ⟶[SSet.{u}] b) =
      (p.obj (inversePrefixDrop a ha) ⟶[SSet.{u}] p.obj (inversePrefixDrop b hb)) := by
    rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]
  let E : (F.obj (p.obj (inversePrefixDrop a ha)) ⟶[SSet.{u}]
      F.obj (p.obj (inversePrefixDrop b hb))) = (F.obj a ⟶[SSet.{u}] F.obj b) := by
    rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]
  have hm : k.map a b ≫ p.map (inversePrefixDrop a ha) (inversePrefixDrop b hb) =
      eqToHom h := inversePrefixDrop_map n a b ha hb
  have hFmap : HEq (F.map (p.obj (inversePrefixDrop a ha))
      (p.obj (inversePrefixDrop b hb))) (F.map a b) := by
    rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]
  have hbase : k.map a b ≫
      (p.map (inversePrefixDrop a ha) (inversePrefixDrop b hb) ≫
        F.map (p.obj (inversePrefixDrop a ha)) (p.obj (inversePrefixDrop b hb))) ≫
      eqToHom E = F.map a b := by
    calc
      (k.map a b ≫
          (p.map (inversePrefixDrop a ha) (inversePrefixDrop b hb) ≫
            F.map (p.obj (inversePrefixDrop a ha)) (p.obj (inversePrefixDrop b hb)))) ≫
          eqToHom E =
        ((k.map a b ≫ p.map (inversePrefixDrop a ha) (inversePrefixDrop b hb)) ≫
          F.map (p.obj (inversePrefixDrop a ha)) (p.obj (inversePrefixDrop b hb))) ≫
            eqToHom E := by simp only [Category.assoc]
      _ = (eqToHom h ≫
          F.map (p.obj (inversePrefixDrop a ha)) (p.obj (inversePrefixDrop b hb))) ≫
            eqToHom E := by rw [hm]
      _ = F.map a b :=
        by simpa only [Category.assoc] using
          ((conj_eqToHom_iff_heq' (F.map a b) (F.map (p.obj (inversePrefixDrop a ha))
            (p.obj (inversePrefixDrop b hb))) h E).2 hFmap.symm).symm
  convert congrArg (fun z => z ≫ eqToHom hE.symm) hbase using 1
  · simp [D, ofProductFunctor, ProductSlicePreimage.map, inversePrefixFunctor,
      CategoryTheory.EnrichedFunctor.comp_map, k, p, ha, hb, Category.assoc]
  · simp

private theorem enrichedFunctor_map_tip_tip {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u}) :
    F.map (inverseTip n) (inverseTip n) =
      toUnit _ ≫ mappingId (F.obj (inverseTip n)) := by
  have hu : (CartesianMonoidalCategory.toUnit
      (inverseTip n ⟶[SSet.{u}] inverseTip n) ≫
      eId SSet.{u} (inverseTip n) :
      (inverseTip n ⟶[SSet.{u}] inverseTip n) ⟶
        (inverseTip n ⟶[SSet.{u}] inverseTip n)) = 𝟙 _ := by
    exact SimplicialThickening.hom_ext_of_subsingleton _ _
  rw [← Category.id_comp (F.map (inverseTip n) (inverseTip n)), ← hu,
    Category.assoc, F.map_id]
  rfl

theorem inverseFunctor_ofProductFunctor (n : ℕ)
    (F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u})
    (hF : F.obj (inverseTip n) = KanCat.product A) :
    inverseFunctor (ofProductFunctor F hF) = F := by
  refine EnrichedFunctor.ext SSet.{u} (fun a => inverseFunctor_ofProductFunctor_obj n F hF a) ?_
  intro a b
  have hobjA := inverseFunctor_ofProductFunctor_obj n F hF a
  have hobjB := inverseFunctor_ofProductFunctor_obj n F hF b
  have hE : ((inverseFunctor (ofProductFunctor F hF)).obj a ⟶[SSet.{u}]
      (inverseFunctor (ofProductFunctor F hF)).obj b) = (F.obj a ⟶[SSet.{u}] F.obj b) := by
    rw [hobjA, hobjB]
  refine map_eq_of_heq a b hE ?_
  by_cases ha : a = inverseTip n
  · subst a
    by_cases hb : b = inverseTip n
    · subst b
      have hf : F.map (inverseTip n) (inverseTip n) =
          toUnit _ ≫ mappingId (F.obj (inverseTip n)) := by
        have hu : (CartesianMonoidalCategory.toUnit
            (inverseTip n ⟶[SSet.{u}] inverseTip n) ≫
            eId SSet.{u} (inverseTip n) :
            (inverseTip n ⟶[SSet.{u}] inverseTip n) ⟶
              (inverseTip n ⟶[SSet.{u}] inverseTip n)) =
            𝟙 (inverseTip n ⟶[SSet.{u}] inverseTip n) := by
          exact SimplicialThickening.hom_ext_of_subsingleton _ _
        rw [← Category.id_comp (F.map (inverseTip n) (inverseTip n)), ← hu,
          Category.assoc, F.map_id]
        rfl
      rw [hf]
      change HEq ((ofProductFunctor F hF).map (inverseTip n) (inverseTip n))
        (toUnit _ ≫ mappingId (F.obj (inverseTip n)))
      rw [ProductSlicePreimage.map_tip_tip_clean (ofProductFunctor F hF)]
      have ho : (ofProductFunctor F hF).obj (inverseTip n) = F.obj (inverseTip n) := by
        simp [ofProductFunctor, hF]
      rw [ho, hF]
    · have hlt : b.as < (inverseTip n).as :=
        (Fin.le_last b.as.down).lt_of_ne
          (fun h => hb (inverseThickeningExt (ULift.ext h)))
      let T : SSet.{u} :=
        ((inverseFunctor (ofProductFunctor F hF)).obj (inverseTip n) ⟶[SSet.{u}]
          (inverseFunctor (ofProductFunctor F hF)).obj b)
      have hempty : Subsingleton ((inverseTip n ⟶[SSet.{u}] b) ⟶ T) := by
        constructor
        intro f g
        ext n x
        exact (not_le_of_gt hlt) (SimplicialThickening.Path.le (x.obj 0)) |>.elim
      exact Subsingleton.helim
        (congrArg (fun T : SSet.{u} => (inverseTip n ⟶[SSet.{u}] b) ⟶ T) hE) _ _
  · by_cases hb : b = inverseTip n
    · subst b
      exact inverseFunctor_ofProductFunctor_map_mixed n F hF a ha
    · exact inverseFunctor_ofProductFunctor_map_of_ne n F hF a b ha hb

theorem ofProductFunctor_injective {n : ℕ}
    {F G : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u}}
    {hF : F.obj (inverseTip n) = KanCat.product A}
    {hG : G.obj (inverseTip n) = KanCat.product A}
    (h : ofProductFunctor F hF = ofProductFunctor G hG) : F = G := by
  have h' := congrArg (fun X : ProductSlicePreimage A n => inverseFunctor X) h
  simpa only [inverseFunctor_ofProductFunctor] using h'

theorem ext {n : ℕ} {D E : ProductSlicePreimage A n}
    (hbase : D.base = E.base) (hcoord : ∀ i, D.coord i = E.coord i) : D = E := by
  cases D with
  | mk b c ht hp hdo hdm =>
    cases E with
    | mk b' c' ht' hp' hdo' hdm' =>
      cases hbase
      have hc : c = c' := funext hcoord
      cases hc
      rfl

theorem ofProductFunctor_inverseFunctor (n : ℕ) (D : ProductSlicePreimage A n) :
    ofProductFunctor (inverseFunctor D) (by simp [inverseFunctor]) = D := by
  apply ProductSlicePreimage.ext
  · exact inversePrefixFunctor_inverseFunctor D
  · intro i
    let F := inverseFunctor D
    have hF : F.obj (inverseTip n) = KanCat.product A := by simp [F, inverseFunctor]
    have hFD (a : InverseDomain.{u} n) : F.obj a = D.obj a := by
      by_cases ha : a = inverseTip n
      · subst a
        simp [F, inverseFunctor]
      · simp [F, inverseFunctor, ProductSlicePreimage.obj, ha]
    let g := eqToHom hF ≫ KanCat.productProjection A i
    let R := postcomposeEnrichedFunctor F (inverseTip n)
      (fun a ↦ Fin.le_last a.down) g
    let C := D.coord i
    change R = C
    have hobj (a : InverseDomain.{u} n) : R.obj a = C.obj a := by
      by_cases ha : a = inverseTip n
      · subst a
        simp [R, C, D.coord_tip]
      · rw [postcomposeEnrichedFunctor_obj_of_ne F (inverseTip n)
          (fun a ↦ Fin.le_last a.down) g a ha]
        change F.obj a = C.obj a
        rw [hFD a, D.obj_of_ne a ha]
        exact (D.coord_obj_of_ne a ha i).symm
    refine EnrichedFunctor.ext SSet.{u} hobj ?_
    intro a b
    have hE : (R.obj a ⟶[SSet.{u}] R.obj b) = (C.obj a ⟶[SSet.{u}] C.obj b) := by
      rw [hobj a, hobj b]
    by_cases ha : a = inverseTip n
    · subst a
      by_cases hb : b = inverseTip n
      · subst b
        apply map_eq_of_heq (inverseTip n) (inverseTip n) hE
        rw [enrichedFunctor_map_tip_tip R, enrichedFunctor_map_tip_tip C, hobj]
      · apply map_eq_of_heq (inverseTip n) b hE
        have hlt : b.as < (inverseTip n).as :=
          (Fin.le_last b.as.down).lt_of_ne
            (fun h => hb (inverseThickeningExt (ULift.ext h)))
        let T : SSet.{u} := (R.obj (inverseTip n) ⟶[SSet.{u}] R.obj b)
        have hempty : Subsingleton ((inverseTip n ⟶[SSet.{u}] b) ⟶ T) := by
          constructor
          intro f g'
          ext d x
          exact (not_le_of_gt hlt) (SimplicialThickening.Path.le (x.obj 0)) |>.elim
        exact Subsingleton.helim
          (congrArg (fun T : SSet.{u} => (inverseTip n ⟶[SSet.{u}] b) ⟶ T) hE) _ _
    · by_cases hb : b = inverseTip n
      · subst b
        have hpost := postcomposeEnrichedFunctor_map_mixed F (inverseTip n)
          (fun a ↦ Fin.le_last a.down) g a ha
        change R.map a (inverseTip n) ≫ eqToHom (by
          rw [postcomposeEnrichedFunctor_obj_of_ne F (inverseTip n)
            (fun a ↦ Fin.le_last a.down) g a ha, postcomposeEnrichedFunctor_obj_eq]) = _ at hpost
        have hR : (R.obj a ⟶[SSet.{u}] R.obj (inverseTip n)) =
            (F.obj a ⟶[SSet.{u}] A i) := by
          rw [postcomposeEnrichedFunctor_obj_of_ne F (inverseTip n)
            (fun a ↦ Fin.le_last a.down) g a ha, postcomposeEnrichedFunctor_obj_eq]
        have hpost' : R.map a (inverseTip n) ≫ eqToHom hR =
            F.map a (inverseTip n) ≫ eHomWhiskerLeft SSet.{u} (F.obj a) g := hpost
        have hD : (C.obj a ⟶[SSet.{u}] C.obj (inverseTip n)) =
            (D.obj a ⟶[SSet.{u}] A i) := by
          rw [D.coord_tip i, D.obj_of_ne a ha, D.coord_obj_of_ne a ha i]
        have hk : (D.obj a ⟶[SSet.{u}] A i) = (F.obj a ⟶[SSet.{u}] A i) :=
          congrArg (fun W ↦ W ⟶[SSet.{u}] A i) (hFD a).symm
        have he : (D.obj a ⟶[SSet.{u}] KanCat.product A) =
            (F.obj a ⟶[SSet.{u}] F.obj (inverseTip n)) := by
          rw [hFD a, hF]
        have hDmap : (D.obj a ⟶[SSet.{u}] KanCat.product A) =
            (D.obj a ⟶[SSet.{u}] D.obj (inverseTip n)) := by rw [D.obj_tip]
        have htransport : F.map a (inverseTip n) ≫ eqToHom he.symm =
            D.map a (inverseTip n) ≫ eqToHom hDmap.symm := by
          change D.map a (inverseTip n) ≫ eqToHom he.symm = _
          rw [D.map_of_ne_tip a ha]
        have hleft : (F.map a (inverseTip n) ≫ eqToHom he.symm) ≫
            eHomWhiskerLeft SSet.{u} (D.obj a) (KanCat.productProjection A i) =
          D.mixedLift a ha ≫
            eHomWhiskerLeft SSet.{u} (D.obj a) (KanCat.productProjection A i) := by
          rw [htransport, D.map_of_ne_tip a ha]
          simp
        have hprojTransport := enriched_map_projection_transport (hFD a).symm hF
          (F.map a (inverseTip n)) (KanCat.productProjection A i)
        have hprojTransport' :
            (F.map a (inverseTip n) ≫ eqToHom he.symm) ≫
              eHomWhiskerLeft SSet.{u} (D.obj a) (KanCat.productProjection A i) =
            (F.map a (inverseTip n) ≫
              eHomWhiskerLeft SSet.{u} (F.obj a) g) ≫ eqToHom hk := by
          simpa only [he, hk, g] using hprojTransport
        have hright : (F.map a (inverseTip n) ≫
              eHomWhiskerLeft SSet.{u} (F.obj a) g) ≫ eqToHom hk =
            C.map a (inverseTip n) ≫ eqToHom hD := by
          calc
            (F.map a (inverseTip n) ≫ eHomWhiskerLeft SSet.{u} (F.obj a) g) ≫
                eqToHom hk =
              (F.map a (inverseTip n) ≫ eqToHom he.symm) ≫
                eHomWhiskerLeft SSet.{u} (D.obj a) (KanCat.productProjection A i) :=
              hprojTransport'.symm
            _ = D.mixedLift a ha ≫
                eHomWhiskerLeft SSet.{u} (D.obj a) (KanCat.productProjection A i) := hleft
            _ = C.map a (inverseTip n) ≫ eqToHom hD := D.mixedLift_projection a ha i
        have hE' : (R.obj a ⟶[SSet.{u}] R.obj (inverseTip n)) =
            (C.obj a ⟶[SSet.{u}] C.obj (inverseTip n)) :=
          hR.trans (hk.symm.trans hD.symm)
        change R.map a (inverseTip n) ≫ eqToHom hE' = C.map a (inverseTip n)
        calc
          R.map a (inverseTip n) ≫ eqToHom hE' =
              R.map a (inverseTip n) ≫ eqToHom hR ≫ eqToHom hk.symm ≫
                eqToHom hD.symm := by simp [eqToHom_trans]
          _ = (F.map a (inverseTip n) ≫ eHomWhiskerLeft SSet.{u} (F.obj a) g) ≫
                eqToHom hk.symm ≫ eqToHom hD.symm := by
            simpa only [Category.assoc] using
              congrArg (fun z => z ≫ eqToHom hk.symm ≫ eqToHom hD.symm) hpost'
          _ = ((F.map a (inverseTip n) ≫ eHomWhiskerLeft SSet.{u} (F.obj a) g) ≫
                eqToHom hk) ≫ eqToHom hD.symm := by simp [Category.assoc]
          _ = (C.map a (inverseTip n) ≫ eqToHom hD) ≫ eqToHom hD.symm := by rw [hright]
          _ = C.map a (inverseTip n) := by simp
      · apply map_eq_of_heq a b hE
        have hpost := postcomposeEnrichedFunctor_map_of_ne F (inverseTip n)
          (fun a ↦ Fin.le_last a.down) g a b ha hb
        have hpostE : (R.obj a ⟶[SSet.{u}] R.obj b) =
            (F.obj a ⟶[SSet.{u}] F.obj b) := by
          rw [postcomposeEnrichedFunctor_obj_of_ne F (inverseTip n)
            (fun a ↦ Fin.le_last a.down) g a ha,
            postcomposeEnrichedFunctor_obj_of_ne F (inverseTip n)
              (fun a ↦ Fin.le_last a.down) g b hb]
        have hpost' : R.map a b ≫ eqToHom hpostE = F.map a b := hpost
        have hRF : HEq (R.map a b) (F.map a b) := by
          have hh := (comp_eqToHom_heq (R.map a b) hpostE).symm
          rwa [hpost'] at hh
        have hRa : R.obj a = F.obj a := postcomposeEnrichedFunctor_obj_of_ne F
          (inverseTip n) (fun a ↦ Fin.le_last a.down) g a ha
        have hRb : R.obj b = F.obj b := postcomposeEnrichedFunctor_obj_of_ne F
          (inverseTip n) (fun a ↦ Fin.le_last a.down) g b hb
        have hDCe : (D.obj a ⟶[SSet.{u}] D.obj b) = (C.obj a ⟶[SSet.{u}] C.obj b) := by
          calc
            (D.obj a ⟶[SSet.{u}] D.obj b) = (F.obj a ⟶[SSet.{u}] F.obj b) := by
              rw [← hFD a, ← hFD b]
            _ = (R.obj a ⟶[SSet.{u}] R.obj b) := by rw [← hRa, ← hRb]
            _ = (C.obj a ⟶[SSet.{u}] C.obj b) := hE
        have hDC : HEq (D.map a b) (C.map a b) := by
          apply (conj_eqToHom_iff_heq (D.map a b) (C.map a b) rfl hDCe).mp
          simpa only [eqToHom_refl, Category.id_comp] using
            (comp_eqToHom_iff hDCe (D.map a b) (C.map a b)).1 (by
              rw [D.map_of_ne_ne a b ha hb]
              rw [← D.coord_drop_map i a b ha hb]
              simp)
        exact hRF.trans hDC


theorem inverseFunctor_injective {n : ℕ} {E D : ProductSlicePreimage A n}
    (h : inverseFunctor E = inverseFunctor D) : E = D := by
  let H (F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u}) : ProductSlicePreimage A n :=
    if hF : F.obj (inverseTip n) = KanCat.product A then ofProductFunctor F hF else D
  have hE : (inverseFunctor E).obj (inverseTip n) = KanCat.product A := by simp [inverseFunctor]
  have hD : (inverseFunctor D).obj (inverseTip n) = KanCat.product A := by simp [inverseFunctor]
  have h' := congrArg H h
  simp only [H, dite_eq_left hE, dite_eq_left hD] at h'
  rw [ofProductFunctor_inverseFunctor n E, ofProductFunctor_inverseFunctor n D] at h'
  exact h'

end ProductSlicePreimage



/-- The strict Kan product vertex, regarded as a diagram over the universe-lifted
discrete family of factor vertices in the ambient nerve. -/
@[expose]
def kanProductPointDiagram (A : I → KanCat.{u}) :
    (SimplicialObject.const (Type (u + 1))).obj (ULift.{u + 1} I) ⟶
      (SimplicialNerve KanCat.{u} : SSet.{u + 1}) :=
  (LeanFormalizations.Quasicategories.constHomEquiv (ULift.{u + 1} I) (SimplicialNerve KanCat.{u})).symm
    (fun i ↦ SSet.yonedaEquiv (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A i.down)))

@[reassoc]
theorem discreteSimplicialPoint_comp_kanProductPointDiagram (A : I → KanCat.{u})
    (i : ULift.{u + 1} I) :
    discreteSimplicialPoint i ≫ kanProductPointDiagram A = LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A i.down) := by
  apply SSet.yonedaEquiv.injective
  rw [discreteSimplicialPoint, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  exact congrFun
    (Equiv.apply_symm_apply
      (LeanFormalizations.Quasicategories.constHomEquiv (ULift.{u + 1} I) (SimplicialNerve KanCat.{u}))
      (fun j ↦ SSet.yonedaEquiv (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A j.down)))) i

/-- The actual legs of the comparison, as morphisms over the ambient nerve. -/
def kanProductPointSliceLeg (A : I → KanCat.{u}) (i : ULift.{u + 1} I) :
    Over.mk (simplicialOvercategoryProjection (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (KanCat.product A))) ⟶
      Over.mk (simplicialOvercategoryProjection (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A i.down))) :=
  Over.homMk (U := Over.mk (simplicialOvercategoryProjection (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (KanCat.product A))))
    (V := Over.mk (simplicialOvercategoryProjection (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A i.down))))
    (show nervePointSlice.{u + 1, u} (KanCat.product A) ⟶
      nervePointSlice.{u + 1, u} (A i.down) from
      nervePointSlicePostcomp.{u + 1, u} (KanCat.productProjection.{u} A i.down))
    (by exact nervePointSlicePostcomp_projection (KanCat.productProjection.{u} A i.down))

/-- The comparison from the point slice at the strict product to the overcategory
of the universe-lifted discrete family of factor vertices. -/
@[expose]
def kanProductPointSliceComparison (A : I → KanCat.{u}) :
    nervePointSlice.{u + 1, u} (KanCat.product A) ⟶
      simplicialOvercategory (kanProductPointDiagram A) := by
  let F := simplicialOvercategoryRestrictionFan (discreteSimplicialPoint (I := ULift.{u + 1} I))
    (kanProductPointDiagram A) (fun i ↦ discreteSimplicialPoint i ≫ kanProductPointDiagram A)
    (fun _ ↦ rfl)
  let P := isLimit_simplicialOvercategoryDiscrete (kanProductPointDiagram A)
  exact (P.lift (Fan.mk (Over.mk (simplicialOvercategoryProjection
    (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (KanCat.product A)))) (kanProductPointSliceLeg A))).left

/-- The restriction of the overcategory to one factor vertex. -/
def kanProductPointSliceRestriction (A : I → KanCat.{u}) (i : ULift.{u + 1} I) :
    simplicialOvercategory (kanProductPointDiagram A) ⟶
      nervePointSlice.{u + 1, u} (A i.down) :=
  ((simplicialOvercategoryRestrictionFan (discreteSimplicialPoint (I := ULift.{u + 1} I))
    (kanProductPointDiagram A) (fun j ↦ discreteSimplicialPoint j ≫ kanProductPointDiagram A)
    (fun _ ↦ rfl)).proj i).left

@[reassoc]
theorem kanProductPointSliceComparison_leg (A : I → KanCat.{u})
    (i : ULift.{u + 1} I) :
    kanProductPointSliceComparison A ≫ kanProductPointSliceRestriction A i =
      nervePointSlicePostcomp.{u + 1, u} (KanCat.productProjection.{u} A i.down) := by
  let F := simplicialOvercategoryRestrictionFan (discreteSimplicialPoint (I := ULift.{u + 1} I))
    (kanProductPointDiagram A) (fun i ↦ discreteSimplicialPoint i ≫ kanProductPointDiagram A)
    (fun _ ↦ rfl)
  let P := isLimit_simplicialOvercategoryDiscrete (kanProductPointDiagram A)
  exact congrArg CommaMorphism.left (P.fac (Fan.mk (Over.mk (simplicialOvercategoryProjection
    (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (KanCat.product A)))) (kanProductPointSliceLeg A)) ⟨i⟩)

open ProductSlicePreimage

private def nervePrefixEquiv (n : ℕ) :
    ((Δ[n] : SSet.{u + 1}) ⟶ SimplicialNerve KanCat.{u}) ≃
      EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u} :=
  SSet.yonedaEquiv

private def targetBaseFunctor (A : I → KanCat.{u}) (n : ℕ)
    (y : (simplicialOvercategory (kanProductPointDiagram A)) _⦋n⦌) :
    EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u} :=
  nervePrefixEquiv n (HigherToposTheory.simplicialJoinInl (Δ[n] : SSet.{u + 1})
    ((SimplicialObject.const (Type (u + 1))).obj (ULift.{u + 1} I)) ≫
      (simplicialOvercategorySimplexEquiv (kanProductPointDiagram A) ⦋n⦌ y).val)


private def targetCoord (A : I → KanCat.{u}) (n : ℕ)
    (y : (simplicialOvercategory (kanProductPointDiagram A)) _⦋n⦌)
    (i : ULift.{u + 1} I) :
    EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u} :=
  (nervePointSliceSimplexEquiv (A i.down) n
    ((kanProductPointSliceRestriction A i).app (op ⦋n⦌) y)).val


private theorem projection_app_ordinal {K : SSet.{u + 1}}
    (p : K ⟶ SimplicialNerve KanCat.{u}) (n : ℕ)
    (y : (simplicialOvercategory p) _⦋n⦌) :
    (simplicialOvercategoryProjection p).app (op ⦋n⦌) y =
      nervePrefixEquiv n (HigherToposTheory.simplicialJoinInl (Δ[n] : SSet.{u + 1}) K ≫
        (simplicialOvercategorySimplexEquiv p ⦋n⦌ y).val) := by
  let x := SSet.yonedaEquiv.symm y
  have h := simplicialOvercategoryProjection_homEquiv p x
  rw [simplicialOvercategoryHomEquiv_stdSimplex] at h
  simp only [simplicialOvercategoryStdHomEquiv, Equiv.trans_apply, x,
    Equiv.apply_symm_apply] at h
  have h' := congrArg (fun f => f.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u + 1})))) h
  rw [NatTrans.comp_app] at h'
  change (simplicialOvercategoryProjection p).app (op ⦋n⦌)
    (x.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u + 1})))) = _ at h'
  have hx : x.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u + 1}))) = y := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm y) = y
    exact Equiv.apply_symm_apply _ _
  rw [hx] at h'
  exact h'


private theorem targetCoord_tip (A : I → KanCat.{u}) (n : ℕ)
    (y : (simplicialOvercategory (kanProductPointDiagram A)) _⦋n⦌)
    (i : ULift.{u + 1} I) :
    (targetCoord A n y i).obj (inverseTip n) = A i.down :=
  (nervePointSliceSimplexEquiv (A i.down) n
    ((kanProductPointSliceRestriction A i).app (op ⦋n⦌) y)).property

private theorem targetCoord_prefix (A : I → KanCat.{u}) (n : ℕ)
    (y : (simplicialOvercategory (kanProductPointDiagram A)) _⦋n⦌)
    (i : ULift.{u + 1} I) :
    inversePrefixFunctor (targetCoord A n y i) = targetBaseFunctor A n y := by
  let p := kanProductPointDiagram A
  let q : (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve KanCat.{u} :=
    LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A i.down)
  let z := (kanProductPointSliceRestriction A i).app (op ⦋n⦌) y
  have hr := simplicialOvercategoryRestrict_projection (discreteSimplicialPoint i)
    (discreteSimplicialPoint_comp_kanProductPointDiagram A i)
  have h := congrArg (fun f => f.app (op ⦋n⦌) y) hr
  simp only [NatTrans.comp_app] at h
  have hz : (simplicialOvercategoryRestrict (discreteSimplicialPoint i)
      (discreteSimplicialPoint_comp_kanProductPointDiagram A i)).app (op ⦋n⦌) y = z := by
    simp [z, kanProductPointSliceRestriction]
    rfl
  change (simplicialOvercategoryProjection q).app (op ⦋n⦌)
    ((simplicialOvercategoryRestrict (discreteSimplicialPoint i)
      (discreteSimplicialPoint_comp_kanProductPointDiagram A i)).app (op ⦋n⦌) y) =
    (simplicialOvercategoryProjection p).app (op ⦋n⦌) y at h
  rw [hz] at h
  rw [nervePointSliceProjection_app, projection_app_ordinal] at h
  exact h


private theorem functorMapTransport {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u})
    (a b A B : InversePrefixDomain.{u} n) (hA : A = a) (hB : B = b) :
    eqToHom (show (a ⟶[SSet.{u}] b) = (A ⟶[SSet.{u}] B) by rw [← hA, ← hB]) ≫
      F.map A B ≫ eqToHom (show (F.obj A ⟶[SSet.{u}] F.obj B) =
        (F.obj a ⟶[SSet.{u}] F.obj b) by rw [hA, hB]) = F.map a b := by
  subst A
  subst B
  simp

private theorem prefix_drop_map {n : ℕ}
    {F : EnrichedFunctor SSet.{u} (InverseDomain.{u} n) KanCat.{u}}
    {G : EnrichedFunctor SSet.{u} (InversePrefixDomain.{u} n) KanCat.{u}}
    (h : inversePrefixFunctor F = G) (a b : InverseDomain.{u} n)
    (ha : a ≠ inverseTip n) (hb : b ≠ inverseTip n) :
    (SimplicialThickening.functor (inverseDropOrder n)).map a b ≫
        G.map ((SimplicialThickening.functor (inverseDropOrder n)).obj a)
          ((SimplicialThickening.functor (inverseDropOrder n)).obj b) ≫
        eqToHom (show (G.obj ((SimplicialThickening.functor (inverseDropOrder n)).obj a) ⟶[SSet.{u}]
            G.obj ((SimplicialThickening.functor (inverseDropOrder n)).obj b)) =
          (F.obj a ⟶[SSet.{u}] F.obj b) by
            rw [← h]
            change (F.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj
                ((SimplicialThickening.functor (inverseDropOrder n)).obj a)) ⟶[SSet.{u}]
              F.obj ((SimplicialThickening.functor (inversePrefixOrder n)).obj
                ((SimplicialThickening.functor (inverseDropOrder n)).obj b))) = _
            rw [inversePrefix_preprefix a ha, inversePrefix_preprefix b hb]) =
      F.map a b := by
  subst G
  let p := SimplicialThickening.functor (inversePrefixOrder n)
  let k := SimplicialThickening.functor (inverseDropOrder n)
  have hpa : p.obj (k.obj a) = a := inversePrefix_preprefix a ha
  have hpb : p.obj (k.obj b) = b := inversePrefix_preprefix b hb
  have hobjA : (inversePrefixFunctor F).obj (k.obj a) = F.obj a := by
    change F.obj (p.obj (k.obj a)) = F.obj a
    rw [hpa]
  have hobjB : (inversePrefixFunctor F).obj (k.obj b) = F.obj b := by
    change F.obj (p.obj (k.obj b)) = F.obj b
    rw [hpb]
  have hmap : k.map a b ≫ p.map (k.obj a) (k.obj b) =
      eqToHom (show (a ⟶[SSet.{u}] b) = (p.obj (k.obj a) ⟶[SSet.{u}] p.obj (k.obj b)) by
        rw [hpa, hpb]) := ProductSlicePreimage.inversePrefixDrop_map n a b ha hb
  change k.map a b ≫ (p.map (k.obj a) (k.obj b) ≫
    F.map (p.obj (k.obj a)) (p.obj (k.obj b))) ≫
      eqToHom (show ((inversePrefixFunctor F).obj (k.obj a) ⟶[SSet.{u}]
          (inversePrefixFunctor F).obj (k.obj b)) = (F.obj a ⟶[SSet.{u}] F.obj b) by
        rw [hobjA, hobjB]) = F.map a b
  calc
    _ = (k.map a b ≫ p.map (k.obj a) (k.obj b)) ≫
        F.map (p.obj (k.obj a)) (p.obj (k.obj b)) ≫
        eqToHom (show ((inversePrefixFunctor F).obj (k.obj a) ⟶[SSet.{u}]
            (inversePrefixFunctor F).obj (k.obj b)) = (F.obj a ⟶[SSet.{u}] F.obj b) by
          rw [hobjA, hobjB]) := by simp only [Category.assoc]
    _ = eqToHom (show (a ⟶[SSet.{u}] b) = (p.obj (k.obj a) ⟶[SSet.{u}] p.obj (k.obj b)) by
        rw [hpa, hpb]) ≫ F.map (p.obj (k.obj a)) (p.obj (k.obj b)) ≫
        eqToHom (show ((inversePrefixFunctor F).obj (k.obj a) ⟶[SSet.{u}]
            (inversePrefixFunctor F).obj (k.obj b)) = (F.obj a ⟶[SSet.{u}] F.obj b) by
          rw [hobjA, hobjB]) := by rw [hmap]
    _ = F.map a b := by
      exact functorMapTransport F a b (p.obj (k.obj a)) (p.obj (k.obj b)) hpa hpb

/-- The preimage data of a simplex of the overcategory of the factor vertices. -/
private def targetPreimage (A : I → KanCat.{u}) (n : ℕ)
    (y : (simplicialOvercategory (kanProductPointDiagram A)) _⦋n⦌) :
    ProductSlicePreimage A n where
  base := targetBaseFunctor A n y
  coord i := targetCoord A n y (ULift.up i)
  coord_tip i := targetCoord_tip A n y (ULift.up i)
  coord_prefix i := targetCoord_prefix A n y (ULift.up i)
  coord_drop_obj i a ha := by
    have h := congrArg (fun F => F.obj (inversePrefixDrop a ha))
      (targetCoord_prefix A n y (ULift.up i))
    change (targetCoord A n y (ULift.up i)).obj
      ((SimplicialThickening.functor (inversePrefixOrder n)).obj
        (inversePrefixDrop a ha)) = _ at h
    rw [inversePrefix_preprefix a ha] at h
    exact h.symm
  coord_drop_map i a b ha hb := by
    exact prefix_drop_map (targetCoord_prefix A n y (ULift.up i)) a b ha hb


theorem kanProductPointSliceComparison_projection (A : I → KanCat.{u}) :
    kanProductPointSliceComparison A ≫
      simplicialOvercategoryProjection (kanProductPointDiagram A) =
    simplicialOvercategoryProjection
      (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1}
        (KanCat.product A)) := by
  let F := simplicialOvercategoryRestrictionFan (discreteSimplicialPoint (I := ULift.{u + 1} I))
    (kanProductPointDiagram A) (fun i ↦ discreteSimplicialPoint i ≫ kanProductPointDiagram A)
    (fun _ ↦ rfl)
  let P := isLimit_simplicialOvercategoryDiscrete (kanProductPointDiagram A)
  let L := P.lift (Fan.mk (Over.mk (simplicialOvercategoryProjection
    (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (KanCat.product A))))
    (kanProductPointSliceLeg A))
  have h := Over.w L
  change L.left ≫ simplicialOvercategoryProjection (kanProductPointDiagram A) =
    simplicialOvercategoryProjection
      (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1}
        (KanCat.product A)) at h
  exact h



private theorem targetPreimage_comparison (A : I → KanCat.{u}) (n : ℕ)
    (x : (nervePointSlice.{u + 1, u} (KanCat.product A)) _⦋n⦌) :
    targetPreimage A n ((kanProductPointSliceComparison A).app (op ⦋n⦌) x) =
      ofProductFunctor (nervePointSliceSimplexEquiv (KanCat.product.{u} A) n x).val
        (nervePointSliceSimplexEquiv (KanCat.product A) n x).property := by
  let F := nervePointSliceSimplexEquiv (KanCat.product A) n x
  let z := (kanProductPointSliceComparison A).app (op ⦋n⦌) x
  have hcoord (i : I) :
      (targetPreimage A n z).coord i =
        (ofProductFunctor F.val F.property).coord i := by
    have h := congrArg (fun f ↦ f.app (op ⦋n⦌) x)
      (kanProductPointSliceComparison_leg A (ULift.up i))
    simp only [NatTrans.comp_app] at h
    change (nervePointSliceSimplexEquiv (A i) n
      ((kanProductPointSliceRestriction A (ULift.up i)).app (op ⦋n⦌) z)).val = _
    change (nervePointSliceSimplexEquiv (A i) n
      (((kanProductPointSliceComparison A).app (op ⦋n⦌) ≫
        (kanProductPointSliceRestriction A (ULift.up i)).app (op ⦋n⦌)) x)).val = _
    rw [h, nervePointSlicePostcomp_simplex]
    rfl
  have hbase : (targetPreimage A n z).base = (ofProductFunctor F.val F.property).base := by
    have hp := congrArg (fun f ↦ f.app (op ⦋n⦌) x)
      (kanProductPointSliceComparison_projection A)
    simp only [NatTrans.comp_app, comp_apply] at hp
    have hpz : (simplicialOvercategoryProjection (kanProductPointDiagram A)).app (op ⦋n⦌) z =
        (simplicialOvercategoryProjection
          (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1}
            (KanCat.product A))).app (op ⦋n⦌) x := by simpa only [z] using hp
    change targetBaseFunctor A n z = inversePrefixFunctor F.val
    unfold targetBaseFunctor
    rw [← projection_app_ordinal (kanProductPointDiagram A) n z, hpz]
    exact nervePointSliceProjection_app (KanCat.product A) n x
  simpa only [z, F] using ProductSlicePreimage.ext hbase hcoord

private theorem kanProductPointSlice_simplex_ext (A : I → KanCat.{u}) (n : ℕ)
    {y z : (simplicialOvercategory (kanProductPointDiagram A)) _⦋n⦌}
    (hb : (simplicialOvercategoryProjection (kanProductPointDiagram A)).app (op ⦋n⦌) y =
      (simplicialOvercategoryProjection (kanProductPointDiagram A)).app (op ⦋n⦌) z)
    (hl : ∀ i, (kanProductPointSliceRestriction A i).app (op ⦋n⦌) y =
      (kanProductPointSliceRestriction A i).app (op ⦋n⦌) z) : y = z := by
  let p := kanProductPointDiagram A
  let f := SSet.yonedaEquiv.symm y
  let g := SSet.yonedaEquiv.symm z
  have hp : f ≫ simplicialOvercategoryProjection p =
      g ≫ simplicialOvercategoryProjection p := by
    change SSet.yonedaEquiv.symm y ≫ simplicialOvercategoryProjection p =
      SSet.yonedaEquiv.symm z ≫ simplicialOvercategoryProjection p
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hb]
  have hr (i : ULift.{u + 1} I) :
      f ≫ simplicialOvercategoryRestrict (discreteSimplicialPoint i) rfl =
        g ≫ simplicialOvercategoryRestrict (discreteSimplicialPoint i) rfl := by
    change SSet.yonedaEquiv.symm y ≫
        simplicialOvercategoryRestrict (discreteSimplicialPoint i) rfl =
      SSet.yonedaEquiv.symm z ≫
        simplicialOvercategoryRestrict (discreteSimplicialPoint i) rfl
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (hl i)
  let K := (SimplicialObject.const (Type (u + 1))).obj (ULift.{u + 1} I)
  let a := discreteSimplicialPoint (I := ULift.{u + 1} I)
  let J := HigherToposTheory.simplicialJoinUnderLeft (Δ[n] : SSet.{u + 1})
  let := HigherToposTheory.simplicialJoinUnderLeft_preservesColimitsOfShape
    (Discrete (ULift.{u + 1} I)) (Δ[n] : SSet.{u + 1})
  let H := isColimitCofanMkObjOfIsColimit J
    (fun _ : ULift.{u + 1} I ↦ (Δ[0] : SSet.{u + 1})) a
    (isColimit_discreteSimplicialPoints (I := ULift.{u + 1} I))
  let Y := Over.mk (f ≫ simplicialOvercategoryProjection p)
  let F : J.obj K ⟶ Under.mk Y.hom := Under.homMk
    (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u + 1}) f).val (by
      change HigherToposTheory.simplicialJoinInl (Δ[n] : SSet.{u + 1}) K ≫
        (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u + 1}) f).val = _
      exact (simplicialOvercategoryProjection_homEquiv p f).symm)
  let G : J.obj K ⟶ Under.mk Y.hom := Under.homMk
    (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u + 1}) g).val (by
      change HigherToposTheory.simplicialJoinInl (Δ[n] : SSet.{u + 1}) K ≫
        (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u + 1}) g).val = _
      change HigherToposTheory.simplicialJoinInl (Δ[n] : SSet.{u + 1}) K ≫
          (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u + 1}) g).val =
        (Under.mk Y.hom).hom
      calc
        _ = g ≫ simplicialOvercategoryProjection p :=
          (simplicialOvercategoryProjection_homEquiv p g).symm
        _ = f ≫ simplicialOvercategoryProjection p := hp.symm
        _ = (Under.mk Y.hom).hom := rfl)
  have hFG : F = G := by
    apply Cofan.IsColimit.hom_ext H
    intro i
    apply Under.UnderMorphism.ext
    change HigherToposTheory.simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ a i) ≫
        (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u + 1}) f).val =
      HigherToposTheory.simplicialJoinBifunctor.map (𝟙 (Δ[n] : SSet.{u + 1}) ×ₘ a i) ≫
        (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u + 1}) g).val
    rw [← simplicialOvercategoryHomEquiv_restrict (a i) rfl f,
      ← simplicialOvercategoryHomEquiv_restrict (a i) rfl g, hr i]
  have hraw := congrArg Under.Hom.right hFG
  apply SSet.yonedaEquiv.symm.injective
  change f = g
  apply (simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u + 1})).injective
  apply Subtype.ext
  exact hraw
/-- The degreewise equivalence between the product point slice and the overcategory of factor vertices. -/
noncomputable def kanProductPointSliceEquiv (A : I → KanCat.{u}) (n : ℕ) :
    (nervePointSlice.{u + 1, u} (KanCat.product.{u} A) : SSet.{u + 1}) _⦋n⦌ ≃
      (@simplicialOvercategory.{u + 1} _ _ (kanProductPointDiagram A) : SSet.{u + 1}) _⦋n⦌ where
  toFun := (kanProductPointSliceComparison A).app (op ⦋n⦌)
  invFun y := (@nervePointSliceSimplexEquiv.{u + 1, u} (KanCat.{u}) _ _ (KanCat.product.{u} A) n).symm
    ⟨inverseFunctor (targetPreimage A n y), by
      simp [inverseFunctor]⟩
  left_inv x := by
    apply (@nervePointSliceSimplexEquiv.{u + 1, u} (KanCat.{u}) _ _ (KanCat.product.{u} A) n).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    let y := (kanProductPointSliceComparison A).app (op ⦋n⦌) x
    change inverseFunctor (targetPreimage A n y) =
      (nervePointSliceSimplexEquiv (KanCat.product.{u} A) n x).val
    rw [show y = (kanProductPointSliceComparison A).app (op ⦋n⦌) x from rfl,
      targetPreimage_comparison, inverseFunctor_ofProductFunctor]
  right_inv y := by
    let D := targetPreimage A n y
    let F := inverseFunctor D
    have hF : F.obj (inverseTip n) = KanCat.product.{u} A := by
      simp [F, inverseFunctor]
    let x := (@nervePointSliceSimplexEquiv.{u + 1, u} (KanCat.{u}) _ _ (KanCat.product.{u} A) n).symm ⟨F, hF⟩
    change (kanProductPointSliceComparison A).app (op ⦋n⦌) x = y
    have hD : targetPreimage A n ((kanProductPointSliceComparison A).app (op ⦋n⦌) x) = D := by
      rw [targetPreimage_comparison]
      have hval : (nervePointSliceSimplexEquiv (KanCat.product.{u} A) n x).val = F := by
        simp only [x, Equiv.apply_symm_apply]
      simpa only [hval] using (ofProductFunctor_inverseFunctor n D)
    apply kanProductPointSlice_simplex_ext A n
    · have h := congrArg (fun E : ProductSlicePreimage A n ↦ E.base) hD
      simp only [targetPreimage] at h
      rw [projection_app_ordinal, projection_app_ordinal]
      exact h
    · intro i
      apply (nervePointSliceSimplexEquiv (A i.down) n).injective
      apply Subtype.ext
      exact congrArg (fun E : ProductSlicePreimage A n ↦ E.coord i.down) hD


/-- The point slice of the strict Kan product is the overcategory of its factor vertices. -/
noncomputable def kanProductPointSliceIso (A : I → KanCat.{u}) :
    nervePointSlice.{u + 1, u} (KanCat.product A) ≅
      simplicialOvercategory (kanProductPointDiagram A) :=
  NatIso.ofComponents (fun n : SimplexCategoryᵒᵖ ↦ (kanProductPointSliceEquiv A n.unop.len).toIso) (by
    intro n m f
    change (nervePointSlice.{u + 1, u} (KanCat.product.{u} A)).map f ≫
        (kanProductPointSliceComparison A).app m =
      (kanProductPointSliceComparison A).app n ≫
        (simplicialOvercategory (kanProductPointDiagram A)).map f
    exact (kanProductPointSliceComparison A).naturality f)


/-- The isomorphism is the actual restriction comparison on simplices. -/
theorem kanProductPointSliceIso_hom_app (A : I → KanCat.{u}) (n : ℕ)
    (x : (nervePointSlice.{u + 1, u} (KanCat.product A)) _⦋n⦌) :
    (kanProductPointSliceIso A).hom.app (op ⦋n⦌) x =
      (kanProductPointSliceComparison A).app (op ⦋n⦌) x := by
  simp [kanProductPointSliceIso, kanProductPointSliceEquiv]


/-- The point-slice isomorphism is the restriction comparison as a natural transformation. -/
theorem kanProductPointSliceIso_hom (A : I → KanCat.{u}) :
    (kanProductPointSliceIso A).hom = kanProductPointSliceComparison A := by
  apply NatTrans.ext
  funext n
  cases n with
  | op n =>
    apply ConcreteCategory.hom_ext
    intro x
    exact kanProductPointSliceIso_hom_app A n.len x

/-- The point-slice isomorphism, regarded as an isomorphism of objects over the ambient nerve. -/
def kanProductPointSliceOverIso (A : I → KanCat.{u}) :
    Over.mk (simplicialOvercategoryProjection
      (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1}
        (KanCat.product.{u} A))) ≅
      Over.mk (simplicialOvercategoryProjection (kanProductPointDiagram A)) :=
  Over.isoMk (kanProductPointSliceIso A) (by
    rw [kanProductPointSliceIso_hom]
    exact kanProductPointSliceComparison_projection A)

/-- The identity cone on the point slices of the factors of a strict Kan product. -/
def kanProductPointSliceLimitFan (A : I → KanCat.{u}) :
    Fan (fun i : ULift.{u + 1} I ↦ Over.mk (simplicialOvercategoryProjection
      (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A i.down)))) :=
  Fan.mk (Over.mk (simplicialOvercategoryProjection
    (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1}
      (KanCat.product.{u} A)))) (kanProductPointSliceLeg A)

/-- The product identity cone is limiting, also for the empty family. -/
def isLimit_kanProductPointSliceLimitFan (A : I → KanCat.{u}) :
    IsLimit (kanProductPointSliceLimitFan A) := by
  let S := kanProductPointSliceLimitFan A
  let q (i : ULift.{u + 1} I) :=
    LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A i.down)
  let hq (i : ULift.{u + 1} I) := discreteSimplicialPoint_comp_kanProductPointDiagram A i
  let F : Fan (fun i : ULift.{u + 1} I ↦ Over.mk (simplicialOvercategoryProjection
    (LeanFormalizations.Quasicategories.EnrichedOver.nervePoint.{u, u + 1} (A i.down)))) :=
    Fan.mk (Over.mk (simplicialOvercategoryProjection (kanProductPointDiagram A))) (fun i ↦
      Over.homMk (simplicialOvercategoryRestrict (discreteSimplicialPoint i) (hq i))
        (simplicialOvercategoryRestrict_projection (discreteSimplicialPoint i) (hq i)))
  let P : IsLimit F := by
    dsimp only [F]
    exact isLimit_simplicialOvercategoryRestrictionFan (discreteSimplicialPoint (I := ULift.{u + 1} I))
      isColimit_discreteSimplicialPoints (kanProductPointDiagram A) q hq
  let eO := kanProductPointSliceOverIso A
  have hS (i : ULift.{u + 1} I) : S.proj i = eO.hom ≫ F.proj i := by
    apply Comma.hom_ext
    · change nervePointSlicePostcomp.{u + 1, u} (KanCat.productProjection.{u} A i.down) =
        (eO.hom ≫ F.proj i).left
      change nervePointSlicePostcomp.{u + 1, u} (KanCat.productProjection.{u} A i.down) =
        kanProductPointSliceComparison A ≫ kanProductPointSliceRestriction A i
      exact (kanProductPointSliceComparison_leg A i).symm
    · rfl
  let e : F ≅ S := by
    refine Fan.ext (C := Over (SimplicialNerve KanCat.{u})) (c₁ := F) (c₂ := S) eO.symm ?_
    intro j
    apply (cancel_epi eO.hom).mp
    change eO.hom ≫ F.proj j = eO.hom ≫ (eO.inv ≫ S.proj j)
    rw [← Category.assoc, eO.hom_inv_id, Category.id_comp]
    exact (hS j).symm
  exact P.ofIsoLimit e

end

end HigherToposTheory
