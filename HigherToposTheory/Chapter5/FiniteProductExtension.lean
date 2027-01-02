module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Finite-product extension of simplicial diagrams

HTT Remark 5.5.9.5, April 2017, printed p. 518. Restriction along the singleton embedding
of the finite-product envelope is left adjoint to the fully faithful product extension.
The proof works with products of the index universe in the target category. For simplicial
sets we also identify the extension degreewise, including the empty product.
-/

@[expose] public section

universe w u v u' v'

open CategoryTheory CategoryTheory.Limits Functor Opposite

namespace HigherToposTheory

variable (C : Type u) [Category.{v} C]

/-- The object property of having a finite indexing type. -/
def finiteFamily : ObjectProperty (FormalCoproduct.{w} Cᵒᵖ)ᵒᵖ :=
  fun X ↦ Finite X.unop.I

/-- The category `Env⁺(C)` of actual finite families of objects of `C`. -/
abbrev FiniteProductEnvelope := (finiteFamily.{w} C).FullSubcategory

namespace FiniteProductEnvelope

variable {C}

/-- The inclusion of the finite families into all families. -/
abbrev inclusion : FiniteProductEnvelope.{w} C ⥤ (FormalCoproduct.{w} Cᵒᵖ)ᵒᵖ :=
  (finiteFamily C).ι

/-- The indexing type of a finite family. -/
abbrev Index (X : FiniteProductEnvelope.{w} C) : Type w := (inclusion.obj X).unop.I

instance (X : FiniteProductEnvelope.{w} C) : Finite X.Index :=
  ObjectProperty.FullSubcategory.property (P := finiteFamily C) X

/-- The object of `C` at a given index. -/
abbrev component (X : FiniteProductEnvelope.{w} C) (i : X.Index) : C :=
  ((inclusion.obj X).unop.obj i).unop

/-- Construct an object from a finite indexed family. -/
abbrev ofFamily (I : Type w) [Finite I] (X : I → C) : FiniteProductEnvelope.{w} C :=
  ⟨op ⟨I, fun i ↦ op (X i)⟩, inferInstanceAs (Finite I)⟩

/-- The function on indices of a morphism runs from target to source. -/
abbrev reindex {X Y : FiniteProductEnvelope.{w} C} (f : X ⟶ Y) : Y.Index → X.Index :=
  (inclusion.map f).unop.f

/-- The component arrows of a morphism run from source to target. -/
abbrev componentMap {X Y : FiniteProductEnvelope.{w} C} (f : X ⟶ Y) (i : Y.Index) :
    X.component (reindex f i) ⟶ Y.component i :=
  ((inclusion.map f).unop.φ i).unop

/-- Construct a morphism from its function on indices and its component arrows. -/
def homMk {X Y : FiniteProductEnvelope.{w} C} (f : Y.Index → X.Index)
    (g : ∀ i, X.component (f i) ⟶ Y.component i) : X ⟶ Y :=
  ObjectProperty.homMk (Quiver.Hom.op ⟨f, fun i ↦ (g i).op⟩)

variable (C) in
/-- The singleton embedding `θ` into `Env⁺(C)`. -/
abbrev theta : C ⥤ FiniteProductEnvelope.{w} C :=
  (finiteFamily C).lift ((opOpEquivalence C).inverse ⋙ (FormalCoproduct.incl Cᵒᵖ).op)
    (fun _ ↦ inferInstanceAs (Finite PUnit.{w + 1}))

/-- The singleton embedding is fully faithful. -/
def fullyFaithfulTheta : (theta.{w} C).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := inclusion)
    ((opOpEquivalence C).fullyFaithfulInverse.comp (FormalCoproduct.fullyFaithfulIncl (C := Cᵒᵖ)).op)

instance : (theta.{w} C).Full := fullyFaithfulTheta.full
instance : (theta.{w} C).Faithful := fullyFaithfulTheta.faithful

/-- Projection from a family to the singleton at a specified index. -/
def projection (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
    X ⟶ (theta.{w} C).obj (X.component i) :=
  ObjectProperty.homMk ((FormalCoproduct.Hom.fromIncl i (𝟙 _)).op)

@[simp]
theorem projection_singleton (c : C) :
    projection ((theta.{w} C).obj c) PUnit.unit = 𝟙 ((theta.{w} C).obj c) := rfl

@[reassoc]
theorem comp_projection {X Y : FiniteProductEnvelope.{w} C} (f : X ⟶ Y) (i : Y.Index) :
    f ≫ Y.projection i =
      X.projection (reindex f i) ≫ (theta.{w} C).map (componentMap f i) := by
  apply ObjectProperty.hom_ext
  apply Quiver.Hom.unop_inj
  change ((inclusion.map (f ≫ Y.projection i)).unop : _ ⟶ _) =
    (inclusion.map (X.projection (reindex f i) ≫ (theta.{w} C).map (componentMap f i))).unop
  refine FormalCoproduct.hom_ext (f := (inclusion.map (f ≫ Y.projection i)).unop) rfl ?_
  intro j
  change (𝟙 _ ≫ (inclusion.map f).unop.φ i) ≫ eqToHom _ =
    (inclusion.map f).unop.φ i ≫ 𝟙 _
  simp

noncomputable section

variable (C) (A : Type u') [Category.{v'} A]

/-- Restriction `θ*` along the singleton embedding. -/
abbrev restrict : (FiniteProductEnvelope.{w} C ⥤ A) ⥤ (C ⥤ A) :=
  (whiskeringLeft _ _ A).obj (theta.{w} C)

variable [HasProducts.{w} A]

/-- The extension `E⁺` takes the product over the indices of each family. -/
abbrev extend : (C ⥤ A) ⥤ (FiniteProductEnvelope.{w} C ⥤ A) :=
  (whiskeringLeft _ _ A).obj (opOpEquivalence C).functor ⋙
    FormalCoproduct.evalOp Cᵒᵖ A ⋙ (whiskeringLeft _ _ A).obj inclusion

variable {C A}

/-- The projection of the extended diagram at a family. -/
abbrev productProjection (F : C ⥤ A) (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
    ((extend C A).obj F).obj X ⟶ F.obj (X.component i) :=
  Pi.π (fun j : X.Index ↦ F.obj (X.component j)) i

@[reassoc (attr := simp)]
theorem extend_map_projection (F : C ⥤ A) {X Y : FiniteProductEnvelope.{w} C}
    (f : X ⟶ Y) (i : Y.Index) :
    ((extend C A).obj F).map f ≫ productProjection F Y i =
      productProjection F X (reindex f i) ≫ F.map (componentMap f i) :=
  Pi.lift_comp_π _ _

@[reassoc (attr := simp)]
theorem extend_app_projection {F G : C ⥤ A} (α : F ⟶ G)
    (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
    ((extend C A).map α).app X ≫ productProjection G X i =
      productProjection F X i ≫ α.app (X.component i) :=
  Pi.map_π (fun j : X.Index ↦ α.app (X.component j)) i

variable (C A)

set_option backward.isDefEq.respectTransparency false

/-- The singleton product isomorphism. Its forward map is the adjunction counit. -/
def counitIso : extend.{w} C A ⋙ restrict.{w} C A ≅ 𝟭 (C ⥤ A) :=
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun c ↦ by
    letI : Unique ((theta.{w} C).obj c).Index :=
      inferInstanceAs (Unique PUnit.{w + 1})
    exact productUniqueIso (fun i : ((theta.{w} C).obj c).Index ↦
      F.obj (((theta.{w} C).obj c).component i))) (fun f ↦ by
    change ((extend C A).obj _).map ((theta.{w} C).map f) ≫
      productProjection _ ((theta.{w} C).obj _) PUnit.unit = _
    rw [extend_map_projection]
    rfl)) (fun {F G} α ↦ by
    apply NatTrans.ext
    funext c
    change ((extend C A).map α).app ((theta.{w} C).obj c) ≫
      productProjection G ((theta.{w} C).obj c) PUnit.unit =
        productProjection F ((theta.{w} C).obj c) PUnit.unit ≫ α.app c
    exact extend_app_projection α ((theta.{w} C).obj c) PUnit.unit)

/-- The unit takes a diagram to its tuple of maps along the singleton projections. -/
def unit : 𝟭 (FiniteProductEnvelope.{w} C ⥤ A) ⟶ restrict.{w} C A ⋙ extend.{w} C A where
  app G :=
    { app X := Pi.lift (f := fun i : X.Index ↦ ((restrict C A).obj G).obj (X.component i))
        (fun i ↦ G.map (X.projection i))
      naturality {X Y} f := Pi.hom_ext _ _ fun i ↦ by
        change (G.map f ≫ Pi.lift _) ≫ productProjection ((restrict C A).obj G) Y i =
          (Pi.lift _ ≫ ((extend C A).obj ((restrict C A).obj G)).map f) ≫
            productProjection ((restrict C A).obj G) Y i
        rw [Category.assoc, Category.assoc, extend_map_projection]
        rw [Pi.lift_comp_π (f := fun j : Y.Index ↦ ((restrict C A).obj G).obj (Y.component j)),
          Pi.lift_comp_π_assoc (f := fun j : X.Index ↦ ((restrict C A).obj G).obj (X.component j))]
        exact (G.map_comp f (Y.projection i)).symm.trans
          ((congrArg G.map (comp_projection f i)).trans (G.map_comp _ _)) }
  naturality {G H} α := by
    apply NatTrans.ext
    funext X
    refine Pi.hom_ext _ _ fun i ↦ ?_
    change (α.app X ≫ Pi.lift _) ≫ productProjection ((restrict C A).obj H) X i =
      (Pi.lift _ ≫ ((extend C A).map ((restrict C A).map α)).app X) ≫
        productProjection ((restrict C A).obj H) X i
    rw [Category.assoc, Category.assoc, extend_app_projection]
    rw [Pi.lift_comp_π (f := fun j : X.Index ↦ ((restrict C A).obj H).obj (X.component j)),
      Pi.lift_comp_π_assoc (f := fun j : X.Index ↦ ((restrict C A).obj G).obj (X.component j))]
    exact (α.naturality (X.projection i)).symm

variable {C A}

@[reassoc (attr := simp)]
theorem unit_app_projection (G : FiniteProductEnvelope.{w} C ⥤ A)
    (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
    ((unit C A).app G).app X ≫ productProjection ((restrict C A).obj G) X i =
      G.map (X.projection i) :=
  Pi.lift_comp_π (f := fun j : X.Index ↦ ((restrict C A).obj G).obj (X.component j))
    (fun j ↦ G.map (X.projection j)) i

variable (C A)

/-- HTT Remark 5.5.9.5. Restriction to singletons is left adjoint to `E⁺`. -/
def adjunction : restrict.{w} C A ⊣ extend.{w} C A where
  unit := unit C A
  counit := (counitIso C A).hom
  left_triangle_components G := by
    ext c
    change ((unit C A).app G).app ((theta.{w} C).obj c) ≫
      productProjection ((restrict C A).obj G) ((theta.{w} C).obj c) PUnit.unit = 𝟙 _
    rw [unit_app_projection, projection_singleton, G.map_id]
    rfl
  right_triangle_components F := by
    apply NatTrans.ext
    funext X
    refine Pi.hom_ext _ _ fun i ↦ ?_
    let ε : (restrict C A).obj ((extend C A).obj F) ⟶ F := (counitIso C A).hom.app F
    change (((unit C A).app ((extend C A).obj F)).app X ≫
      ((extend C A).map ε).app X) ≫ productProjection F X i =
      𝟙 _ ≫ productProjection F X i
    rw [Category.assoc, extend_app_projection ε X i,
      unit_app_projection_assoc ((extend C A).obj F) X i, Category.id_comp]
    change ((extend C A).obj F).map (X.projection i) ≫
      productProjection F ((theta.{w} C).obj (X.component i)) PUnit.unit = _
    rw [extend_map_projection F (X.projection i) PUnit.unit]
    change productProjection F X i ≫ F.map (𝟙 _) = productProjection F X i
    rw [F.map_id, Category.comp_id]

/-- The finite-product extension `E⁺` is fully faithful. -/
def fullyFaithfulExtend : (extend.{w} C A).FullyFaithful :=
  letI : IsIso (adjunction.{w} C A).counit := by
    change IsIso (counitIso.{w} C A).hom
    infer_instance
  (adjunction C A).fullyFaithfulROfIsIsoCounit

variable {C A}

/-- The actual counit evaluates at the sole coordinate of the singleton. -/
@[simp]
theorem counit_app_app (F : C ⥤ A) (c : C) :
    ((adjunction.{w} C A).counit.app F).app c =
      productProjection F ((theta.{w} C).obj c) PUnit.unit := rfl

/-- The adjoint transpose is determined by the images of the family projections. -/
@[reassoc (attr := simp)]
theorem homEquiv_app_projection {G : FiniteProductEnvelope.{w} C ⥤ A} {F : C ⥤ A}
    (α : (restrict C A).obj G ⟶ F) (X : FiniteProductEnvelope.{w} C) (i : X.Index) :
    (((adjunction C A).homEquiv G F) α).app X ≫ productProjection F X i =
      G.map (X.projection i) ≫ α.app (X.component i) := by
  change (((unit C A).app G).app X ≫ ((extend C A).map α).app X) ≫
    productProjection F X i = _
  rw [Category.assoc, extend_app_projection α X i, unit_app_projection_assoc G X i]

/-- The inverse transpose restricts to singletons and then takes the sole coordinate. -/
theorem homEquiv_symm_app {G : FiniteProductEnvelope.{w} C ⥤ A} {F : C ⥤ A}
    (β : G ⟶ (extend C A).obj F) (c : C) :
    (((adjunction C A).homEquiv G F).symm β).app c =
      β.app ((theta.{w} C).obj c) ≫ productProjection F ((theta.{w} C).obj c) PUnit.unit := rfl

/-- The simplicial extension in degree `n` is the dependent product of the factors in degree `n`. -/
def degreewiseEquiv (F : C ⥤ SSet.{w}) (X : FiniteProductEnvelope.{w} C)
    (n : SimplexCategoryᵒᵖ) :
    (((extend C SSet.{w}).obj F).obj X).obj n ≃
      ((i : X.Index) → (F.obj (X.component i)).obj n) :=
  (PreservesProduct.iso (SSet.evaluation.obj n) (fun i : X.Index ↦ F.obj (X.component i)) ≪≫
    Types.productIso (fun i : X.Index ↦ (F.obj (X.component i)).obj n)).toEquiv

@[simp]
theorem degreewiseEquiv_apply (F : C ⥤ SSet.{w}) (X : FiniteProductEnvelope.{w} C)
    (n : SimplexCategoryᵒᵖ) (x : (((extend C SSet.{w}).obj F).obj X).obj n) (i : X.Index) :
    degreewiseEquiv F X n x i = (productProjection F X i).app n x := by
  let D := SSet.evaluation.obj n
  let factors : X.Index → SSet.{w} := fun j ↦ F.obj (X.component j)
  let e := PreservesProduct.iso D factors
  change (Types.productIso (fun j ↦ D.obj (factors j))).hom (e.hom x) i = _
  calc
    _ = Pi.π (fun j ↦ D.obj (factors j)) i (e.hom x) :=
      congrArg (fun g : (∏ᶜ fun j ↦ D.obj (factors j)) ⟶ D.obj (factors i) ↦ g (e.hom x))
        (Types.productIso_hom_comp_eval _ i)
    _ = (productProjection F X i).app n x := by
      change (e.hom ≫ Pi.π (fun j ↦ D.obj (factors j)) i) x = _
      dsimp only [e]
      rw [PreservesProduct.iso_hom, piComparison_comp_π]
      rfl

/-- A family morphism reindexes the tuple and applies the actual component maps in every degree. -/
theorem degreewiseEquiv_map (F : C ⥤ SSet.{w}) {X Y : FiniteProductEnvelope.{w} C}
    (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (x : (((extend C SSet.{w}).obj F).obj X).obj n)
    (i : Y.Index) :
    degreewiseEquiv F Y n ((((extend C SSet.{w}).obj F).map f).app n x) i =
      (F.map (componentMap f i)).app n (degreewiseEquiv F X n x (reindex f i)) := by
  simp only [degreewiseEquiv_apply]
  exact congrArg (fun g : ((extend C SSet.{w}).obj F).obj X ⟶ F.obj (Y.component i) ↦
    g.app n x) (extend_map_projection F f i)

/-- The simplicial operators of the product act coordinatewise. -/
theorem degreewiseEquiv_simplicialMap (F : C ⥤ SSet.{w}) (X : FiniteProductEnvelope.{w} C)
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n)
    (x : (((extend C SSet.{w}).obj F).obj X).obj m) (i : X.Index) :
    degreewiseEquiv F X n ((((extend C SSet.{w}).obj F).obj X).map a x) i =
      (F.obj (X.component i)).map a (degreewiseEquiv F X m x i) := by
  simp only [degreewiseEquiv_apply]
  exact congrArg (fun g : (((extend C SSet.{w}).obj F).obj X).obj m ⟶
    (F.obj (X.component i)).obj n ↦ g x) ((productProjection F X i).naturality a)

end

end FiniteProductEnvelope

end HigherToposTheory
