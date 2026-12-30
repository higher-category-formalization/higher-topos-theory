module

public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import LeanFormalizations.Quasicategories.EquivalenceCore
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
import all HigherToposTheory.Chapter1.SpacesComponents
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity

/-!
# The simplicial-enriched equivalence core

[HTT Remark 1.2.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=54), April 2017,
printed p. 36, says that the core of Proposition 1.2.5.3 has analogues for topological and
simplicial categories. This module gives the simplicial analogue. The topological clause of the
remark is recorded as refuted in the ledger
([Hub #3443](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3443))
and is not treated here.

For a simplicial category `C`, the core `Core C` has the same objects. Its mapping simplicial set
from `x` to `y` is the union of the components of `x ⟶[SSet] y` whose class is an isomorphism in
the ordinary component category `hC`. Units and composition are the original ones restricted to
these subcomplexes. No Kan condition is needed for the construction.

## Main statements

* `Core C` and `inclusion C`: the core and its inclusion, which is the subcomplex inclusion on
  every mapping simplicial set and a Kan fibration there (`inclusion_map_fibration`).
* `componentHomIsoEquiv`: the arrows of h(`Core C`) correspond, through the actual component
  functor of the inclusion, to all isomorphisms of hC. Hence h(`Core C`) is a groupoid
  (`isIso_componentArrow`, `componentGroupoid`).
* `factors_iff`, `lift`, `inclusion_comp_injective`: a simplicial functor factors through the
  core if and only if it sends each vertex of each mapping simplicial set to an isomorphism of
  hC, and the factorization is unique. `liftEquiv` is the resulting bijection for sources
  whose component category is a groupoid. `coreMap F` restricts a simplicial functor to the cores.
* `nerveToEquivalenceCore`, `isIso_nerveToEquivalenceCore`, `nerveIsoEquivalenceCore`: if the
  mapping simplicial sets of `C` are Kan complexes, the actual simplicial nerve map of the
  inclusion factors through `SSet.equivalenceCore (SimplicialNerve C)` by an isomorphism of
  simplicial sets. Here the core is regarded as the ordinary category `OrdinaryCore C`.

An `n`-simplex of the nerve of `C` lies in the equivalence core exactly when all of its edges are
equivalences. For vertices `i ≤ j` of the simplex, every vertex of its mapping simplicial set from
`i` to `j` is joined to the endpoint vertex `{i, j}` by an edge, and the endpoint vertex gives the
edge from `i` to `j` of the simplex. So the simplex factors through the core
(`isIso_homMk_of_mem_equivalenceCore`).

The construction reuses the component subcomplexes and the component category of the
lean-formalizations library. The nerve comparison detects equivalences in the nerve through the
Book's equivalence between hN(C) and hC.

This module follows the sketch on
[Hub #4109](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4109).
The construction of the core, the component groupoid, the factorization and the nerve
comparison are adapted from
[Yonoha's general enriched-core draft](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4109#issuecomment-8029225503).
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory

namespace SimplicialEnrichedEquivalenceCore

noncomputable section

/-- The objects of the equivalence core of a simplicial category: the objects of `C`. -/
def Core (C : Type v) : Type v := C

/-- An object of `C` as an object of its core. -/
def Core.of {C : Type v} (x : C) : Core C := x

/-- The object of `C` underlying an object of its core. -/
def Core.to {C : Type v} (x : Core C) : C := x

@[simp] theorem Core.to_of {C : Type v} (x : C) : (Core.of x).to = x := rfl
@[simp] theorem Core.of_to {C : Type v} (x : Core C) : Core.of x.to = x := rfl

/-- The factorization of a simplicial map through a component subcomplex. On every simplex its
value is the original value. -/
def liftComponents {A B : SSet.{u}} (P : π₀ B → Prop) (m : A ⟶ B)
    (hm : ∀ a : A _⦋0⦌, P (π₀.mk (m.app _ a))) :
    A ⟶ (componentSubcomplex P : SSet.{u}) :=
  Subcomplex.lift m (by
    obtain ⟨l, hl⟩ := (factors_componentSubcomplex_iff P m).2 hm
    rintro d _ ⟨a, rfl⟩
    have he := ConcreteCategory.congr_hom (congr_app hl d) a
    change (l.app d a).val = m.app d a at he
    exact he ▸ (l.app d a).property)

@[reassoc (attr := simp)]
theorem liftComponents_ι {A B : SSet.{u}} (P : π₀ B → Prop) (m : A ⟶ B)
    (hm : ∀ a : A _⦋0⦌, P (π₀.mk (m.app _ a))) :
    liftComponents P m hm ≫ (componentSubcomplex P).ι = m :=
  Subcomplex.lift_ι _ _

variable {C : Type v} [EnrichedCategory SSet.{u} C]

open SimplicialComponents in
/-- A component of `x ⟶[SSet] y` is selected if its class is an isomorphism in hC. -/
def IsIsoComponent (x y : C) (c : π₀ (x ⟶[SSet.{u}] y)) : Prop :=
  IsIso ((homEquiv x y).symm c)

/-- The union of the components of `x ⟶[SSet] y` whose classes are isomorphisms in hC. -/
abbrev selected (x y : C) : (x ⟶[SSet.{u}] y).Subcomplex :=
  componentSubcomplex (IsIsoComponent x y)

open SimplicialComponents in
theorem mem_selected_obj_zero_iff {x y : C} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    a ∈ (selected x y).obj (op ⦋0⦌) ↔ IsIso (homMk a) :=
  mem_componentSubcomplex_obj_zero _ a

open SimplicialComponents in
/-- A simplex of a mapping simplicial set is selected if one of its vertices represents an
isomorphism in hC. -/
theorem mem_selected_iff {x y : C} {n : SimplexCategory} (s : (x ⟶[SSet.{u}] y).obj (op n))
    (i : ⦋0⦌ ⟶ n) :
    s ∈ (selected x y).obj (op n) ↔ IsIso (homMk ((x ⟶[SSet.{u}] y).map i.op s)) :=
  mem_componentSubcomplex_iff _ s i

/-- The mapping simplicial sets of the core. -/
abbrev CoreHom (x y : Core C) : SSet.{u} := (selected (C := C) x.to y.to : SSet.{u})

/-- The inclusion of a mapping simplicial set of the core. -/
abbrev homInclusion (x y : Core C) : CoreHom x y ⟶ (x.to ⟶[SSet.{u}] y.to) :=
  (selected x.to y.to).ι

open SimplicialComponents in
/-- The original unit, as a map into the selected components. -/
def coreId (x : Core C) : 𝟙_ SSet.{u} ⟶ CoreHom x x :=
  liftComponents (IsIsoComponent x.to x.to) (eId SSet.{u} x.to) (by
    intro a
    obtain rfl : a = PUnit.unit := rfl
    change IsIso (homMk ((eId SSet.{u} x.to).app _ PUnit.unit))
    rw [homMk_id]
    infer_instance)

open SimplicialComponents in
/-- The original composition, restricted to the selected components. -/
def coreComp (x y z : Core C) : CoreHom x y ⊗ CoreHom y z ⟶ CoreHom x z :=
  liftComponents (IsIsoComponent x.to z.to)
    ((homInclusion x y ⊗ₘ homInclusion y z) ≫ eComp SSet.{u} x.to y.to z.to) (by
      rintro ⟨a, b⟩
      have ha := (mem_selected_obj_zero_iff a.val).1 a.property
      have hb := (mem_selected_obj_zero_iff b.val).1 b.property
      change IsIso (homMk ((eComp SSet.{u} x.to y.to z.to).app _ (a.val, b.val)))
      rw [← homMk_comp]
      infer_instance)

instance : EnrichedCategory SSet.{u} (Core C) where
  Hom := CoreHom
  id := coreId
  comp := coreComp
  id_comp x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (eComp SSet.{u} x.to x.to y.to).app d
      ((eId SSet.{u} x.to).app d PUnit.unit, a.val) = a.val
    exact ConcreteCategory.congr_hom (congr_app (e_id_comp SSet.{u} x.to y.to) d) a.val
  comp_id x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (eComp SSet.{u} x.to y.to y.to).app d
      (a.val, (eId SSet.{u} y.to).app d PUnit.unit) = a.val
    exact ConcreteCategory.congr_hom (congr_app (e_comp_id SSet.{u} x.to y.to) d) a.val
  assoc t x y z := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (eComp SSet.{u} t.to y.to z.to).app d
      ((eComp SSet.{u} t.to x.to y.to).app d (a.1.val, a.2.1.val), a.2.2.val) =
      (eComp SSet.{u} t.to x.to z.to).app d
        (a.1.val, (eComp SSet.{u} x.to y.to z.to).app d (a.2.1.val, a.2.2.val))
    exact ConcreteCategory.congr_hom
      (congr_app (e_assoc SSet.{u} t.to x.to y.to z.to) d)
      (show ((t.to ⟶[SSet.{u}] x.to) ⊗ ((x.to ⟶[SSet.{u}] y.to) ⊗
        (y.to ⟶[SSet.{u}] z.to))).obj d from (a.1.val, a.2.1.val, a.2.2.val))

variable (C) in
/-- The inclusion of the core. It is the identity on objects and the subcomplex inclusion on
mapping simplicial sets. -/
def inclusion : EnrichedFunctor SSet.{u} (Core C) C where
  obj := Core.to
  map := homInclusion
  map_id _ := rfl
  map_comp _ _ _ := rfl

@[simp] theorem inclusion_obj (x : Core C) : (inclusion C).obj x = x.to := rfl

/-- The inclusion is the subcomplex inclusion on every mapping simplicial set. -/
theorem inclusion_map (x y : Core C) : (inclusion C).map x y = (selected x.to y.to).ι := rfl

/-- On every simplex, the core unit is the original unit. -/
@[simp] theorem coreId_app_val (x : Core C) (d : SimplexCategoryᵒᵖ) (a : (𝟙_ SSet.{u}).obj d) :
    ((eId SSet.{u} x).app d a).val = (eId SSet.{u} x.to).app d a := rfl

/-- On every simplex, the core composition is the original composition. -/
@[simp] theorem coreComp_app_val (x y z : Core C) (d : SimplexCategoryᵒᵖ)
    (a : ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)).obj d) :
    ((eComp SSet.{u} x y z).app d a).val =
      (eComp SSet.{u} x.to y.to z.to).app d (a.1.val, a.2.val) := rfl

/-- The mapping simplicial sets of the core are Kan complexes when those of `C` are. -/
instance hom_kanComplex [∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex] (x y : Core C) :
    (x ⟶[SSet.{u}] y).KanComplex :=
  componentSubcomplex_kanComplex _

/-- On every mapping simplicial set, the inclusion of the core is a Kan fibration. -/
instance inclusion_map_fibration (x y : Core C) :
    HomotopicalAlgebra.Fibration ((inclusion C).map x y) :=
  componentSubcomplex_fibration _

section Components

open SimplicialComponents

/-- The arrows of h(`Core C`) are the isomorphisms of hC. -/
def componentHomIsoEquiv (x y : Core C) :
    (of.{u} x ⟶ of.{u} y) ≃ {a : of.{u} x.to ⟶ of.{u} y.to // IsIso a} :=
  (homEquiv x y).trans
    ((componentSubcomplexComponentsEquiv (IsIsoComponent x.to y.to)).trans
      { toFun := fun c => ⟨(homEquiv x.to y.to).symm c.val, c.property⟩
        invFun := fun a => ⟨homEquiv x.to y.to a.val, by
          change IsIso ((homEquiv x.to y.to).symm (homEquiv x.to y.to a.val))
          simpa using a.property⟩
        left_inv := fun c => Subtype.ext (Equiv.apply_symm_apply _ _)
        right_inv := fun a => Subtype.ext (Equiv.symm_apply_apply _ _) })

/-- The bijection `componentHomIsoEquiv` is the arrow map of the component functor of the
inclusion. -/
theorem componentHomIsoEquiv_val (x y : Core C) (a : of.{u} x ⟶ of.{u} y) :
    (componentHomIsoEquiv x y a).val = (componentFunctor (inclusion C)).map a :=
  rfl

/-- The component functor of the inclusion is faithful. -/
theorem componentFunctor_inclusion_map_injective (x y : Core C) :
    Function.Injective (fun a : of.{u} x ⟶ of.{u} y => (componentFunctor (inclusion C)).map a) := by
  intro a b h
  apply (componentHomIsoEquiv x y).injective
  apply Subtype.ext
  rw [componentHomIsoEquiv_val, componentHomIsoEquiv_val]
  exact h

/-- Every arrow of h(`Core C`) is an isomorphism, although its representing vertices need not be
strictly invertible. -/
theorem isIso_componentArrow {x y : Core C} (a : of.{u} x ⟶ of.{u} y) : IsIso a := by
  let e := componentHomIsoEquiv (C := C)
  have := (e x y a).property
  obtain ⟨b, hb⟩ := (e y x).surjective ⟨inv (e x y a).val, inferInstance⟩
  have hb' : (e y x b).val = inv (e x y a).val := congrArg Subtype.val hb
  rw [componentHomIsoEquiv_val] at hb'
  have ha : (e x y a).val = (componentFunctor (inclusion C)).map a := componentHomIsoEquiv_val x y a
  refine ⟨b, ?_, ?_⟩
  · apply componentFunctor_inclusion_map_injective x x
    change (componentFunctor (inclusion C)).map (a ≫ b) =
      (componentFunctor (inclusion C)).map (𝟙 _)
    rw [CategoryTheory.Functor.map_comp, hb', ← ha]
    exact (IsIso.hom_inv_id (e x y a).val).trans
      (CategoryTheory.Functor.map_id (componentFunctor (inclusion C)) _).symm
  · apply componentFunctor_inclusion_map_injective y y
    change (componentFunctor (inclusion C)).map (b ≫ a) =
      (componentFunctor (inclusion C)).map (𝟙 _)
    rw [CategoryTheory.Functor.map_comp, hb', ← ha]
    exact (IsIso.inv_hom_id (e x y a).val).trans
      (CategoryTheory.Functor.map_id (componentFunctor (inclusion C)) _).symm

/-- The component category of the core is a groupoid. -/
instance componentGroupoid : IsGroupoid (ComponentCategory.{u} (Core C)) where
  all_isIso {x y} f :=
    isIso_componentArrow (x := show Core C from x) (y := show Core C from y) f

end Components

section Lift

open SimplicialComponents

variable {D : Type w} [EnrichedCategory SSet.{u} D]

/-- The factorization of a simplicial functor through the core, when it sends every vertex of
every mapping simplicial set to an isomorphism of hC. On every simplex its maps are the original
maps. -/
def lift (F : EnrichedFunctor SSet.{u} D C)
    (h : ∀ (x y : D) (a : (x ⟶[SSet.{u}] y) _⦋0⦌), IsIso (homMk ((F.map x y).app _ a))) :
    EnrichedFunctor SSet.{u} D (Core C) where
  obj x := Core.of (F.obj x)
  map x y := liftComponents (IsIsoComponent (F.obj x) (F.obj y)) (F.map x y) (h x y)
  map_id x := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (F.map x x).app d ((eId SSet.{u} x).app d a) = (eId SSet.{u} (F.obj x)).app d a
    exact ConcreteCategory.congr_hom (congr_app (F.map_id x) d) a
  map_comp x y z := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    apply Subtype.ext
    change (F.map x z).app d ((eComp SSet.{u} x y z).app d a) =
      (eComp SSet.{u} (F.obj x) (F.obj y) (F.obj z)).app d
        ((F.map x y).app d a.1, (F.map y z).app d a.2)
    exact ConcreteCategory.congr_hom (congr_app (F.map_comp x y z) d) a

@[simp] theorem lift_obj (F : EnrichedFunctor SSet.{u} D C) (h) (x : D) :
    (lift F h).obj x = Core.of (F.obj x) := rfl

/-- On every simplex, the lifted functor has the original value. -/
@[simp] theorem lift_map_app_val (F : EnrichedFunctor SSet.{u} D C) (h) (x y : D)
    (d : SimplexCategoryᵒᵖ) (s : (x ⟶[SSet.{u}] y).obj d) :
    (((lift F h).map x y).app d s).val = (F.map x y).app d s := rfl

/-- The lifted functor followed by the inclusion is the original functor. -/
theorem lift_comp_inclusion (F : EnrichedFunctor SSet.{u} D C) (h) :
    (lift F h).comp SSet.{u} (inclusion C) = F := by
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun x y =>
    (Category.comp_id _).trans (liftComponents_ι _ _ (h x y))

private theorem eqToHom_homInclusion {x x' y y' : Core C} (hx : x = x') (hy : y = y') :
    eqToHom (by rw [hx, hy] : (CoreHom x y : SSet.{u}) = CoreHom x' y') ≫ homInclusion x' y' =
      homInclusion x y ≫ eqToHom (by rw [hx, hy] :
        (x.to ⟶[SSet.{u}] y.to) = (x'.to ⟶[SSet.{u}] y'.to)) := by
  subst hx hy
  simp

private theorem map_eqToHom_of_eq {A : Type*} {B : Type*}
    [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    {F G : EnrichedFunctor SSet.{u} A B} (h : F = G) (x y : A) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h
  simp

/-- A simplicial functor to the core is determined by its composite with the inclusion. -/
theorem inclusion_comp_injective :
    Function.Injective (fun F : EnrichedFunctor SSet.{u} D (Core C) =>
      F.comp SSet.{u} (inclusion C)) := by
  intro F G h
  have ho (x : D) : F.obj x = G.obj x :=
    congrArg (fun K : EnrichedFunctor SSet.{u} D C => Core.of (K.obj x)) h
  refine EnrichedFunctor.ext _ ho fun x y => ?_
  apply (cancel_mono (homInclusion (G.obj x) (G.obj y))).1
  rw [Category.assoc, eqToHom_homInclusion (ho x) (ho y)]
  have hm := map_eqToHom_of_eq h x y
  change (F.map x y ≫ homInclusion (F.obj x) (F.obj y)) ≫ eqToHom _ =
    G.map x y ≫ homInclusion (G.obj x) (G.obj y) at hm
  simpa only [Category.assoc] using hm

/-- A simplicial functor factors through the core exactly when it sends every vertex of every
mapping simplicial set to an isomorphism of hC. -/
theorem factors_iff (F : EnrichedFunctor SSet.{u} D C) :
    (∃ G : EnrichedFunctor SSet.{u} D (Core C), G.comp SSet.{u} (inclusion C) = F) ↔
      ∀ (x y : D) (a : (x ⟶[SSet.{u}] y) _⦋0⦌), IsIso (homMk ((F.map x y).app _ a)) := by
  constructor
  · rintro ⟨G, rfl⟩ x y a
    exact (mem_selected_obj_zero_iff _).1 ((G.map x y).app _ a).property
  · intro h
    exact ⟨lift F h, lift_comp_inclusion F h⟩

/-- A simplicial functor whose source has a groupoid as component category sends every vertex
to an isomorphism of hC. -/
theorem isIso_homMk_map_of_isGroupoid [IsGroupoid (ComponentCategory.{u} D)]
    (F : EnrichedFunctor SSet.{u} D C) (x y : D) (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    IsIso (homMk ((F.map x y).app _ a)) := by
  have : IsIso (homMk a) := IsGroupoid.all_isIso _
  rw [← componentFunctor_map_homMk F]
  exact Functor.map_isIso _ _

/-- For a source whose component category is a groupoid, composition with the inclusion is a
bijection onto all simplicial functors to `C`. -/
def liftEquiv [IsGroupoid (ComponentCategory.{u} D)] :
    EnrichedFunctor SSet.{u} D (Core C) ≃ EnrichedFunctor SSet.{u} D C where
  toFun G := G.comp SSet.{u} (inclusion C)
  invFun F := lift F (isIso_homMk_map_of_isGroupoid F)
  left_inv _ := inclusion_comp_injective (lift_comp_inclusion _ _)
  right_inv _ := lift_comp_inclusion _ _

@[simp] theorem liftEquiv_apply [IsGroupoid (ComponentCategory.{u} D)]
    (G : EnrichedFunctor SSet.{u} D (Core C)) :
    liftEquiv G = G.comp SSet.{u} (inclusion C) := rfl

/-- The restriction of a simplicial functor to the cores. -/
def coreMap (F : EnrichedFunctor SSet.{u} C D) : EnrichedFunctor SSet.{u} (Core C) (Core D) :=
  lift ((inclusion C).comp SSet.{u} F) (isIso_homMk_map_of_isGroupoid _)

/-- The restriction commutes with the inclusions. -/
theorem coreMap_comp_inclusion (F : EnrichedFunctor SSet.{u} C D) :
    (coreMap F).comp SSet.{u} (inclusion D) = (inclusion C).comp SSet.{u} F :=
  lift_comp_inclusion _ _

/-- Restriction to the cores preserves identities. -/
theorem coreMap_id :
    coreMap (EnrichedFunctor.id SSet.{u} C) = EnrichedFunctor.id SSet.{u} (Core C) :=
  inclusion_comp_injective (coreMap_comp_inclusion _)

/-- Restriction to the cores preserves composition. -/
theorem coreMap_comp {E : Type*} [EnrichedCategory SSet.{u} E]
    (F : EnrichedFunctor SSet.{u} C D)
    (G : EnrichedFunctor SSet.{u} D E) :
    coreMap (F.comp SSet.{u} G) = (coreMap F).comp SSet.{u} (coreMap G) := by
  apply inclusion_comp_injective
  change (coreMap (F.comp SSet.{u} G)).comp SSet.{u} (inclusion E) =
    ((coreMap F).comp SSet.{u} (coreMap G)).comp SSet.{u} (inclusion E)
  rw [coreMap_comp_inclusion]
  change ((inclusion C).comp SSet.{u} F).comp SSet.{u} G =
    (coreMap F).comp SSet.{u} ((coreMap G).comp SSet.{u} (inclusion E))
  rw [coreMap_comp_inclusion]
  change ((inclusion C).comp SSet.{u} F).comp SSet.{u} G =
    ((coreMap F).comp SSet.{u} (inclusion D)).comp SSet.{u} G
  rw [coreMap_comp_inclusion]

end Lift

section Nerve

open SimplicialComponents

variable (C : Type w) [Category.{u} C] [SimplicialCategory C]

/-- The core of a simplicial category `C`, as an ordinary category with a simplicial enrichment.
Its morphisms are the vertices of the mapping simplicial sets of `Core C`. -/
abbrev OrdinaryCore : Type w := ForgetEnrichment SSet.{u} (Core C)

/-- The inclusion of the core, on the ordinary core. -/
def ordinaryInclusion : EnrichedFunctor SSet.{u} (OrdinaryCore C) C := inclusion C

/-- The actual map of simplicial nerves induced by the inclusion of the core. It postcomposes every
simplex with the inclusion. -/
def nerveInclusion : SimplicialNerve (OrdinaryCore C) ⟶ SimplicialNerve C :=
  SimplicialNerve.map (ordinaryInclusion C)

variable {C}

theorem nerveInclusion_app {n : SimplexCategoryᵒᵖ} (σ : (SimplicialNerve (OrdinaryCore C)).obj n) :
    (nerveInclusion C).app n σ = σ.comp SSet.{u} (ordinaryInclusion C) := rfl

/-- The class in hC of the morphism of a path is the component of the vertex of that path. -/
theorem simplicialHomClassFunctor_map_thickeningFunctorHom {I : Type u} [LinearOrder I]
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening I) C) {i j : SimplicialThickening I}
    (p : i ⟶ j) :
    (simplicialHomClassFunctor C).map (thickeningFunctorHom F p) =
      homMk ((F.map i j).app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm p)) := by
  change homMk ((eHomEquiv SSet.{u} (thickeningFunctorHom F p)).app _ PUnit.unit) = _
  rw [eHomEquiv_thickeningFunctorHom]
  rfl

/-- Two paths joined by an inclusion have the same class. -/
theorem simplicialHomClassFunctor_map_thickeningFunctorHom_eq {I : Type u} [LinearOrder I]
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening I) C) {i j : SimplicialThickening I}
    {p q : i ⟶ j} (r : p ⟶ q) :
    (simplicialHomClassFunctor C).map (thickeningFunctorHom F p) =
      (simplicialHomClassFunctor C).map (thickeningFunctorHom F q) := by
  rw [simplicialHomClassFunctor_map_thickeningFunctorHom,
    simplicialHomClassFunctor_map_thickeningFunctorHom]
  exact π₀.sound ((CategoryTheory.nerve.edgeMk r).map (F.map i j))

/-- The class in hC of the morphism of an edge of the nerve. -/
theorem simplicialHomClassFunctor_map_simplicialNerveEdgeHom (s : (SimplicialNerve C) _⦋1⦌) :
    (simplicialHomClassFunctor C).map (simplicialNerveEdgeHom s) =
      homMk ((EnrichedFunctor.map (C := SimplicialThickening (ULift.{u} (Fin 2))) s ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app
        (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm thickenedIntervalPath)) :=
  simplicialHomClassFunctor_map_thickeningFunctorHom (C := C) s thickenedIntervalPath

variable [∀ x y : C, KanComplex (x ⟶[SSet.{u}] y)]

/-- If the mapping simplicial sets of `C` are Kan complexes, an edge of the simplicial nerve is an
equivalence exactly when its morphism is an isomorphism in hC. -/
theorem edge_mem_equivalenceCore_iff_isIso (s : (SimplicialNerve C) _⦋1⦌) :
    s ∈ (equivalenceCore (SimplicialNerve C)).obj (op ⦋1⦌) ↔
      IsIso ((simplicialHomClassFunctor C).map (simplicialNerveEdgeHom s)) := by
  have h := edge_mem_equivalenceCore_iff_isIso_homMk
    (simplicialNerveEdge (simplicialNerveEdgeHom s))
  have he : (simplicialNerveEdge (simplicialNerveEdgeHom s)).edge = s :=
    ordinaryToSimplicialNerve_simplicialNerveEdgeHom s
  rw [he] at h
  rw [h, ← nerveHomotopyCategoryToComponents_map_edge]
  constructor
  · intro h
    exact ((nerveHomotopyCategoryToComponents C).mapIso (@asIso _ _ _ _ _ h)).isIso_hom
  · intro h
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (nerveHomotopyCategoryToComponents C) h _

/-- If the mapping simplicial sets of `C` are Kan complexes, the edge of a morphism of `C` is an
equivalence exactly when the morphism is an isomorphism in hC. -/
theorem simplicialNerveEdge_mem_equivalenceCore_iff {X Y : C} (f : X ⟶ Y) :
    (simplicialNerveEdge f).edge ∈ (equivalenceCore (SimplicialNerve C)).obj (op ⦋1⦌) ↔
      IsIso ((simplicialHomClassFunctor C).map f) := by
  rw [edge_mem_equivalenceCore_iff_isIso_homMk, ← nerveHomotopyCategoryToComponents_map_edge]
  constructor
  · intro h
    exact ((nerveHomotopyCategoryToComponents C).mapIso (@asIso _ _ _ _ _ h)).isIso_hom
  · intro h
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (nerveHomotopyCategoryToComponents C) h _

/-- The image of a simplex of the nerve of the core lies in the equivalence core. -/
theorem nerveInclusion_app_mem {n : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (OrdinaryCore C)).obj n) :
    (nerveInclusion C).app n σ ∈ (equivalenceCore (SimplicialNerve C)).obj n := by
  intro θ
  rw [← edge_mem_equivalenceCore_iff]
  let s : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) (OrdinaryCore C) :=
    (SimplicialNerve (OrdinaryCore C)).map θ.op σ
  let t : (SimplicialNerve C) _⦋1⦌ := s.comp SSet.{u} (ordinaryInclusion C)
  refine (edge_mem_equivalenceCore_iff_isIso t).2 ?_
  rw [simplicialHomClassFunctor_map_simplicialNerveEdgeHom]
  exact (mem_selected_obj_zero_iff _).1
    ((((SimplicialNerve (OrdinaryCore C)).map θ.op σ).map _ _).app _ _).property

/-- If a simplex of the nerve of `C` lies in the equivalence core, every vertex of every
mapping simplicial set of its simplicial functor goes to an isomorphism of hC. -/
theorem isIso_homMk_of_mem_equivalenceCore {n : SimplexCategoryᵒᵖ}
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))) C)
    (hσ : σ ∈ (equivalenceCore (SimplicialNerve C)).obj n)
    (x y : SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
    (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    IsIso (homMk ((σ.map x y).app (op ⦋0⦌) a)) := by
  obtain ⟨p, rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective a
  rw [← simplicialHomClassFunctor_map_thickeningFunctorHom]
  have hxy : x.as ≤ y.as := SimplicialThickening.Path.le (J := ULift.{u} (Fin _)) p
  let θ : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe x.as.down y.as.down hxy
  let α := θ.toOrderHom.uliftMap
  have hs := (edge_mem_equivalenceCore_iff_isIso _).1
    (edge_mem_equivalenceCore_iff.2 (hσ θ))
  have hE := thickeningFunctorHom_functor_comp α σ thickenedIntervalPath
  let P : x ⟶ y := thickeningEndpointPath x.as y.as hxy
  have hP : (SimplicialThickening.functorMap α ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath = P := by
    apply SimplicialThickening.Path.ext
    change α '' {ULift.up (0 : Fin 2), ULift.up 1} = {x.as, y.as}
    rw [Set.image_insert_eq, Set.image_singleton]
    rfl
  have r : P ⟶ p := ⟨⟨⟨by
    rintro k (rfl | hk)
    · exact p.left
    · rw [Set.mem_singleton_iff.mp hk]
      exact p.right⟩⟩⟩
  have key : (simplicialHomClassFunctor C).map (simplicialNerveEdgeHom
      ((SimplicialNerve C).map θ.op σ)) = (simplicialHomClassFunctor C).map
        (thickeningFunctorHom σ P) := by
    change (simplicialHomClassFunctor C).map (thickeningFunctorHom
      ((SimplicialThickening.functor α).comp SSet.{u} σ) thickenedIntervalPath) = _
    rw [hE, hP]
    rfl
  rw [key, simplicialHomClassFunctor_map_thickeningFunctorHom_eq σ r] at hs
  exact hs

variable (C)

/-- The nerve of the core, as a map to the equivalence core of the nerve. -/
def nerveToEquivalenceCore :
    SimplicialNerve (OrdinaryCore C) ⟶ (equivalenceCore (SimplicialNerve C) : SSet.{max w u}) :=
  Subcomplex.lift (nerveInclusion C) (by
    rintro n _ ⟨σ, rfl⟩
    exact nerveInclusion_app_mem σ)

@[reassoc (attr := simp)]
theorem nerveToEquivalenceCore_ι :
    nerveToEquivalenceCore C ≫ (equivalenceCore (SimplicialNerve C)).ι = nerveInclusion C :=
  Subcomplex.lift_ι _ _

/-- If the mapping simplicial sets of `C` are Kan complexes, the nerve of the core is isomorphic
to the equivalence core of the nerve of `C`, by the actual nerve map of the inclusion. -/
instance isIso_nerveToEquivalenceCore : IsIso (nerveToEquivalenceCore C) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro σ τ h
    exact inclusion_comp_injective (congrArg Subtype.val h)
  · rintro ⟨σ, hσ⟩
    exact ⟨lift σ (isIso_homMk_of_mem_equivalenceCore σ hσ),
      Subtype.ext (lift_comp_inclusion σ _)⟩

/-- The nerve of the core is the equivalence core of the nerve. -/
def nerveIsoEquivalenceCore :
    SimplicialNerve (OrdinaryCore C) ≅ (equivalenceCore (SimplicialNerve C) : SSet.{max w u}) :=
  asIso (nerveToEquivalenceCore C)

@[reassoc (attr := simp)]
theorem nerveIsoEquivalenceCore_hom_ι :
    (nerveIsoEquivalenceCore C).hom ≫ (equivalenceCore (SimplicialNerve C)).ι =
      nerveInclusion C :=
  nerveToEquivalenceCore_ι C

end Nerve

end

end SimplicialEnrichedEquivalenceCore

end HigherToposTheory
