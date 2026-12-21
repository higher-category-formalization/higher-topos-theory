module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Injective fibrations and restriction along discrete opfibrations

[HTT Lemma A.2.8.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=852)
(April 2017, printed p. 834). The left adjoint to restriction sends a
diagram to its coproducts over the original object fibers. The unique
outgoing lift determines the map on every summand.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u v w z

namespace HigherToposTheory

variable {J : Type u} {K : Type v} [SmallCategory J] [SmallCategory K]

/-- An object of the strict object fiber over an object of the original base. -/
abbrev CofiberedObjectFiber (g : J ⥤ K) (d : K) :=
  { x : J // g.obj x = d }

/-- An outgoing arrow lift into the specified strict object fiber. -/
structure CofiberedArrowLift (g : J ⥤ K) (x : J) {d : K} (f : g.obj x ⟶ d) where
  target : CofiberedObjectFiber g d
  hom : x ⟶ target.val
  over : g.map hom ≫ eqToHom target.property = f

/-- Being cofibered in sets is the unique outgoing arrow lifting property,
including uniqueness of the lifted target. -/
@[expose] def IsCofiberedInSets (g : J ⥤ K) : Prop :=
  ∀ (x : J) {d : K} (f : g.obj x ⟶ d), Nonempty (Unique (CofiberedArrowLift g x f))

namespace IsCofiberedInSets

noncomputable section

variable {g : J ⥤ K} (hg : IsCofiberedInSets g)

/-- The outgoing lift of a base arrow, starting in the actual object fiber. -/
def lift {c d : K} (f : c ⟶ d) (x : CofiberedObjectFiber g c) :
    CofiberedArrowLift g x.val (eqToHom x.property ≫ f) :=
  (hg x.val (eqToHom x.property ≫ f)).some.default

theorem lift_eq {c d : K} (f : c ⟶ d) (x : CofiberedObjectFiber g c)
    (a : CofiberedArrowLift g x.val (eqToHom x.property ≫ f)) :
    hg.lift f x = a := by
  let := (hg x.val (eqToHom x.property ≫ f)).some
  exact Subsingleton.elim _ _

private theorem lift_id {c : K} (x : CofiberedObjectFiber g c) :
    hg.lift (𝟙 c) x = ⟨x, 𝟙 x.val, by simp⟩ :=
  hg.lift_eq _ _ _

private theorem lift_comp {b c d : K} (f : b ⟶ c) (k : c ⟶ d)
    (x : CofiberedObjectFiber g b) :
    hg.lift (f ≫ k) x = ⟨(hg.lift k (hg.lift f x).target).target,
      (hg.lift f x).hom ≫ (hg.lift k (hg.lift f x).target).hom, by
        rw [Functor.map_comp, Category.assoc, (hg.lift k (hg.lift f x).target).over,
          ← Category.assoc, (hg.lift f x).over, Category.assoc]⟩ :=
  hg.lift_eq _ _ _

variable {A : Type w} [Category.{z} A] [HasCoproducts.{u} A]

/-- The values of a diagram over the strict object fiber. -/
abbrev fiberValues (g : J ⥤ K) (F : J ⥤ A) (c : K) (x : CofiberedObjectFiber g c) :=
  F.obj x.val

/-- The extension of one diagram, with its transition induced by the unique outgoing lifts. -/
abbrev extensionObject (F : J ⥤ A) : K ⥤ A where
  obj c := ∐ fiberValues g F c
  map {c d} f := Sigma.desc (fun x : CofiberedObjectFiber g c ↦
    F.map (hg.lift f x).hom ≫ Sigma.ι (fiberValues g F d) (hg.lift f x).target)
  map_id c := by
    apply Sigma.hom_ext
    intro x
    rw [Sigma.ι_comp_desc, hg.lift_id x]
    simp
  map_comp f k := by
    apply Sigma.hom_ext
    intro x
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, hg.lift_comp f k x]
    simp only [Functor.map_comp, Category.assoc]

@[reassoc]
private theorem extensionObject_map_ι (F : J ⥤ A) {c d : K} (f : c ⟶ d)
    (x : CofiberedObjectFiber g c) :
    Sigma.ι (fiberValues g F c) x ≫ (hg.extensionObject F).map f =
      F.map (hg.lift f x).hom ≫ Sigma.ι (fiberValues g F d) (hg.lift f x).target :=
  Sigma.ι_comp_desc _ _

/-- The left Kan extension along a functor cofibered in sets, calculated
as the coproducts over its strict object fibers. -/
abbrev extension : (J ⥤ A) ⥤ (K ⥤ A) where
  obj := hg.extensionObject
  map {F G} η :=
    { app := fun c ↦ Limits.Sigma.map (fun x : CofiberedObjectFiber g c ↦ η.app x.val)
      naturality := by
        intro c d f
        apply Sigma.hom_ext
        intro x
        change Sigma.ι (fiberValues g F c) x ≫ (hg.extensionObject F).map f ≫
            Limits.Sigma.map (fun y : CofiberedObjectFiber g d ↦ η.app y.val) =
          Sigma.ι (fiberValues g F c) x ≫
            Limits.Sigma.map (fun y : CofiberedObjectFiber g c ↦ η.app y.val) ≫
              (hg.extensionObject G).map f
        rw [hg.extensionObject_map_ι_assoc, Sigma.ι_map,
          Sigma.ι_map_assoc, hg.extensionObject_map_ι, η.naturality_assoc] }
  map_id F := by
    apply NatTrans.ext
    funext c
    change Limits.Sigma.map (fun x : CofiberedObjectFiber g c ↦ 𝟙 (F.obj x.val)) =
      𝟙 (∐ fiberValues g F c)
    apply Sigma.hom_ext
    intro x
    simp
  map_comp {F G H} η θ := by
    apply NatTrans.ext
    funext c
    change Limits.Sigma.map (fun x : CofiberedObjectFiber g c ↦ η.app x.val ≫ θ.app x.val) =
      Limits.Sigma.map (fun x : CofiberedObjectFiber g c ↦ η.app x.val) ≫
        Limits.Sigma.map (fun x : CofiberedObjectFiber g c ↦ θ.app x.val)
    apply Sigma.hom_ext
    intro x
    simp [Category.assoc]

/-- The restriction functor along the original map of indexing categories. -/
abbrev restriction (g : J ⥤ K) (A : Type w) [Category.{z} A] :
    (K ⥤ A) ⥤ (J ⥤ A) :=
  (Functor.whiskeringLeft J K A).obj g

/-- The actual coproduct leg for the given base arrow and its original
source-fiber object. -/
@[reassoc]
theorem extension_obj_map_ι (F : J ⥤ A) {c d : K} (f : c ⟶ d) (x : CofiberedObjectFiber g c) :
    Sigma.ι (fun y : CofiberedObjectFiber g c ↦ F.obj y.val) x ≫ (hg.extension.obj F).map f =
      F.map (hg.lift f x).hom ≫
        Sigma.ι (fun y : CofiberedObjectFiber g d ↦ F.obj y.val) (hg.lift f x).target :=
  hg.extensionObject_map_ι F f x

/-- The extension of a diagram map is the coproduct of its component maps over the strict fiber. -/
theorem extension_map_app {F G : J ⥤ A} (η : F ⟶ G) (c : K) :
    (hg.extension.map η).app c = Limits.Sigma.map (fun x : CofiberedObjectFiber g c ↦ η.app x.val) :=
  rfl

private theorem lift_over_self {x y : J} (a : x ⟶ y) :
    hg.lift (g.map a) ⟨x, rfl⟩ = ⟨⟨y, rfl⟩, a, by simp⟩ :=
  hg.lift_eq _ _ _

private theorem lift_over_identification {c : K} (x : CofiberedObjectFiber g c) :
    hg.lift (eqToHom x.property) ⟨x.val, rfl⟩ = ⟨x, 𝟙 x.val, by simp⟩ :=
  hg.lift_eq _ _ _

private def extensionUnit : 𝟭 (J ⥤ A) ⟶ hg.extension ⋙ restriction g A where
  app F :=
    { app := fun x ↦ Sigma.ι (fiberValues g F (g.obj x)) ⟨x, rfl⟩
      naturality := by
        intro x y a
        change F.map a ≫ Sigma.ι (fiberValues g F (g.obj y)) ⟨y, rfl⟩ =
          Sigma.ι _ ⟨x, rfl⟩ ≫ (hg.extension.obj F).map (g.map a)
        rw [hg.extension_obj_map_ι, hg.lift_over_self a] }
  naturality := by
    intro F G η
    apply NatTrans.ext
    funext x
    change η.app x ≫ Sigma.ι (fiberValues g G (g.obj x)) ⟨x, rfl⟩ =
      Sigma.ι _ ⟨x, rfl⟩ ≫ (hg.extension.map η).app (g.obj x)
    rw [hg.extension_map_app, Sigma.ι_map]

private def extensionCounit : restriction g A ⋙ hg.extension ⟶ 𝟭 (K ⥤ A) where
  app H :=
    { app := fun c ↦ Sigma.desc (fun x : CofiberedObjectFiber g c ↦ H.map (eqToHom x.property))
      naturality := by
        intro c d f
        apply Sigma.hom_ext
        intro x
        change Sigma.ι _ x ≫ (hg.extension.obj (g ⋙ H)).map f ≫
          Sigma.desc (fun y : CofiberedObjectFiber g d ↦ H.map (eqToHom y.property)) =
          Sigma.ι _ x ≫ Sigma.desc (fun y : CofiberedObjectFiber g c ↦ H.map (eqToHom y.property)) ≫ H.map f
        rw [hg.extension_obj_map_ι_assoc, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
        change H.map (g.map (hg.lift f x).hom) ≫ H.map (eqToHom (hg.lift f x).target.property) =
          H.map (eqToHom x.property) ≫ H.map f
        rw [← H.map_comp, ← H.map_comp, (hg.lift f x).over] }
  naturality := by
    intro H I η
    apply NatTrans.ext
    funext c
    apply Sigma.hom_ext
    intro x
    change Sigma.ι _ x ≫ (hg.extension.map (Functor.whiskerLeft g η)).app c ≫
      Sigma.desc (fun y : CofiberedObjectFiber g c ↦ I.map (eqToHom y.property)) =
      Sigma.ι _ x ≫ Sigma.desc (fun y : CofiberedObjectFiber g c ↦ H.map (eqToHom y.property)) ≫ η.app c
    rw [hg.extension_map_app, Sigma.ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc]
    exact (η.naturality (eqToHom x.property)).symm

/-- The strict-fiber coproduct extension is left adjoint to actual
precomposition along the original indexing functor. -/
def extensionAdjunction : (hg.extension : (J ⥤ A) ⥤ (K ⥤ A)) ⊣ restriction g A where
  unit := hg.extensionUnit
  counit := hg.extensionCounit
  left_triangle_components F := by
    apply NatTrans.ext
    funext c
    apply Sigma.hom_ext
    intro x
    change Sigma.ι _ x ≫ (hg.extension.map (hg.extensionUnit.app F)).app c ≫
      Sigma.desc (fun y : CofiberedObjectFiber g c ↦ (hg.extension.obj F).map (eqToHom y.property)) =
        Sigma.ι _ x ≫ 𝟙 _
    rw [hg.extension_map_app, Sigma.ι_map_assoc, Sigma.ι_comp_desc, Category.comp_id]
    change Sigma.ι _ ⟨x.val, rfl⟩ ≫ (hg.extension.obj F).map (eqToHom x.property) = _
    rw [hg.extension_obj_map_ι, hg.lift_over_identification x]
    simp
  right_triangle_components H := by
    apply NatTrans.ext
    funext x
    change Sigma.ι _ (⟨x, rfl⟩ : CofiberedObjectFiber g (g.obj x)) ≫
      Sigma.desc (fun y : CofiberedObjectFiber g (g.obj x) ↦ H.map (eqToHom y.property)) =
        𝟙 (H.obj (g.obj x))
    rw [Sigma.ι_comp_desc]
    simp

/-- If the original diagram map is a trivial cofibration at each object,
its coproduct extension has the same property. -/
theorem extension_map_injectiveTrivialCofibration [ModelCategory A]
    {F G : J ⥤ A} (f : F ⟶ G)
    (hf : (injectiveCofibrations J A ⊓ diagramWeakEquivalences J A) f) :
    (injectiveCofibrations K A ⊓ diagramWeakEquivalences K A) (hg.extension.map f) := by
  have h (c : K) : trivialCofibrations A ((hg.extension.map f).app c) := by
    rw [hg.extension_map_app, ← fibrations_llp]
    intro X Y p hp
    let : ∀ x : CofiberedObjectFiber g c, HasLiftingProperty (f.app x.val) p := by
      intro x
      have hx : trivialCofibrations A (f.app x.val) := ⟨hf.1 x.val, hf.2 x.val⟩
      rw [← fibrations_llp] at hx
      exact hx _ hp
    exact inferInstance
  exact ⟨fun c ↦ (h c).1, fun c ↦ (h c).2⟩

include hg in
/-- **HTT Lemma A.2.8.10.** Restriction along the original functor
cofibered in sets preserves injective fibrations. Only coproducts of the
size of its object fibers are needed, which exist in particular in the
source's combinatorial model category. -/
theorem injectiveFibrations_restriction [ModelCategory A] {F G : K ⥤ A} (p : F ⟶ G)
    (hp : injectiveFibrations K A p) :
    injectiveFibrations J A ((restriction g A).map p) := by
  apply (injectiveFibrations_iff _).2
  intro X Y i hi hw
  apply (Adjunction.hasLiftingProperty_iff hg.extensionAdjunction i p).1
  exact hp _ (hg.extension_map_injectiveTrivialCofibration i ⟨hi, hw⟩)

omit [HasCoproducts.{u} A] in
include hg in
/-- The locally presentable target of the source statement supplies the
strict-fiber coproducts without a separate coproduct hypothesis. -/
theorem injectiveFibrations_restriction_of_isLocallyPresentable [ModelCategory A]
    [IsLocallyPresentable.{u} A] {F G : K ⥤ A} (p : F ⟶ G)
    (hp : injectiveFibrations K A p) :
    injectiveFibrations J A ((restriction g A).map p) :=
  hg.injectiveFibrations_restriction p hp

end

end IsCofiberedInSets

end HigherToposTheory
