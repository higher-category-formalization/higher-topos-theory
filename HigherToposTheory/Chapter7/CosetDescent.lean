module

public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.GroupTheory.QuotientGroup.Defs
/-! # Normal-subgroup descent in classifying groupoids

For [HTT Remark 7.1.6.14, IAS April 2017, p.716](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734),
model the discrete classifying-groupoid case of the residual homotopy action. For
a surjection φ : G → Q the category of elements of the left action on Q presents
B(ker φ). The right action on this original groupoid, rather than a naive action on
its set of connected components, is the input to the Grothendieck construction.
The canonical projection of that total category to BG is an equivalence. Its nerve
is even a simplicial deformation retraction, relative to BG and its section.
No splitting of φ is needed; the coefficient-category tests below apply in particular to
groupoids with trivial G-action. This does not identify arbitrary continuous profinite
actions, arbitrary higher coefficient systems, or the full ∞-topos of local systems.
-/

@[expose] public section
open CategoryTheory
universe u v
namespace HigherToposTheory.CosetDescent
variable {G Q : Type u} [Group G] [Group Q] (φ : G →* Q)

@[reducible] def left : SingleObj G ⥤ Type u where
  obj _ := Q
  map g := ↾(fun x ↦ φ g * x)
  map_id _ := by ext; simp [SingleObj.id_as_one]
  map_comp g h := by ext; simp [SingleObj.comp_as_mul, mul_assoc]

abbrev Fiber := (left φ).Elements

/-- Residual translation commutes with the original G-action on objects and preserves its arrow labels. -/
def right (q : Q) : Fiber φ ⥤ Fiber φ where
  obj x := (left φ).elementsMk x.obj (x.val * q⁻¹)
  map {x y} f := ⟨f.hom, by
    change φ f.hom * (x.val * q⁻¹) = y.val * q⁻¹
    have h : φ f.hom * x.val = y.val := f.map_val
    rw [← mul_assoc, h]⟩

theorem fiber_eqToHom {x y : Fiber φ} (h : x = y) : (eqToHom h).hom = (1 : G) := by subst h; rfl

/-- A strict action on the unskeletalized fiber; no choice of coset representatives. -/
def action : SingleObj Q ⥤ Cat.{u,u} where
  obj _ := Cat.of (Fiber φ)
  map q := (right φ q).toCatHom
  map_id _ := by
    apply Cat.Hom.ext
    change right φ 1 = 𝟭 _
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro x; cases x; simp [right]
    · intro x y f
      apply Functor.Elements.Hom.ext
      simp [right, SingleObj.comp_as_mul]
      erw [fiber_eqToHom φ, fiber_eqToHom φ]; simp
  map_comp q t := by
    apply Cat.Hom.ext
    change right φ (t * q) = right φ q ⋙ right φ t
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro x; cases x; simp [right, mul_assoc]
    · intro x y f
      apply Functor.Elements.Hom.ext
      simp [right, SingleObj.comp_as_mul]
      erw [fiber_eqToHom φ, fiber_eqToHom φ]; simp

abbrev Total := Grothendieck (action φ)

theorem lab_comp {x y z : Fiber φ} (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).hom = g.hom * f.hom := rfl

def forget : Total φ ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map f := f.fiber.hom
  map_id x := by
    rw [Grothendieck.id_fiber]; apply fiber_eqToHom
  map_comp f h := by
    rw [Grothendieck.comp_fiber]
    erw [lab_comp φ, lab_comp φ, fiber_eqToHom φ]
    simp [SingleObj.comp_as_mul]; rfl

/-- There is a unique residual translation for each G-label and ordered pair of endpoints. -/
def lift {x y : Total φ} (g : G) : x ⟶ y where
  base := y.fiber.val⁻¹ * φ g * x.fiber.val
  fiber := ⟨g, by
    change φ g * (x.fiber.val * (y.fiber.val⁻¹ * φ g * x.fiber.val)⁻¹) = y.fiber.val
    simp [mul_assoc]⟩

theorem control {x y : Total φ} (f : x ⟶ y) :
    f.base = y.fiber.val⁻¹ * φ (f.fiber.hom : G) * x.fiber.val := by
  have h := f.fiber.map_val
  change φ f.fiber.hom * (x.fiber.val * (f.base : Q)⁻¹) = y.fiber.val at h
  calc
    (f.base : Q) = y.fiber.val⁻¹ * (y.fiber.val * (f.base : Q)) := by simp
    _ = _ := by rw [← h]; simp [mul_assoc]

def totalHom (x y : Total φ) : (x ⟶ y) ≃ G where
  toFun f := (forget φ).map f
  invFun g := lift φ g
  left_inv f := by
    apply Grothendieck.ext _ _ (control φ f).symm
    apply Functor.Elements.Hom.ext
    erw [lab_comp φ, fiber_eqToHom φ]; simp; rfl
  right_inv _ := rfl

instance : (forget φ).Full where
  map_surjective {_ _} g := ⟨lift φ g,rfl⟩

instance : (forget φ).Faithful where
  map_injective {x y} := (totalHom φ x y).injective

instance : (forget φ).EssSurj where
  mem_essImage _ := ⟨⟨(),(left φ).elementsMk () 1⟩, ⟨eqToIso (Subsingleton.elim _ _)⟩⟩

instance : (forget φ).IsEquivalence where

noncomputable def totalEquivalence : Total φ ≌ SingleObj G := (forget φ).asEquivalence

def origin : Fiber φ := (left φ).elementsMk () 1

def kernel : SingleObj φ.ker ⥤ Fiber φ where
  obj _ := origin φ
  map g := ⟨g.val, by change φ g.val * 1 = 1; rw [mul_one]; exact g.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def kernelHom (x y : SingleObj φ.ker) : (x ⟶ y) ≃ ((kernel φ).obj x ⟶ (kernel φ).obj y) where
  toFun := (kernel φ).map
  invFun f := ⟨f.hom, by have h := f.map_val; change φ f.hom * 1 = 1 at h; simpa using h⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : (kernel φ).Full where
  map_surjective {x y} := (kernelHom φ x y).surjective
instance : (kernel φ).Faithful where
  map_injective {x y} := (kernelHom φ x y).injective

/-- The original coset action is a groupoid by the standard category-of-elements construction. -/
@[instance_reducible] def fiberGroupoid : Groupoid (Fiber φ) := Functor.Elements.groupoid _

theorem kernelEss (hφ : Function.Surjective φ) : (kernel φ).EssSurj where
  mem_essImage y := by
    obtain ⟨g,hg⟩ := hφ y.val
    let f : origin φ ⟶ y := ⟨g,by change φ g * 1 = y.val; simp [hg]⟩
    let k : y ⟶ origin φ := ⟨g⁻¹, by change φ g⁻¹ * y.val = 1; rw [← hg, map_inv, inv_mul_cancel]⟩
    exact ⟨(),⟨⟨f,k,Functor.Elements.Hom.ext (inv_mul_cancel g),Functor.Elements.Hom.ext (mul_inv_cancel g)⟩⟩⟩

noncomputable def fiberEquivalence (hφ : Function.Surjective φ) : SingleObj φ.ker ≌ Fiber φ := by
  letI := kernelEss φ hφ
  letI : (kernel φ).IsEquivalence := {}
  exact (kernel φ).asEquivalence

/-- Restricting the actual comparison to the original Grothendieck fiber forgets the coset label. -/
theorem fiber_square :
    Grothendieck.ι (action φ) () ⋙ forget φ = Functor.Elements.π (left φ) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro x y f
  change (((Grothendieck.ι (action φ) ()).map f).fiber.hom : G) = _
  dsimp only [Grothendieck.ι]
  erw [lab_comp φ, fiber_eqToHom φ]
  simp; rfl

theorem kernel_square :
    kernel φ ⋙ (Grothendieck.ι (action φ) () ⋙ forget φ) = (SingleObj.mapHom _ _ φ.ker.subtype) := by
  erw [fiber_square φ]; rfl

/-- On all natural transformations, not just on conjugacy classes of objects. -/
noncomputable def mappingComparison (C : Type v) [Category.{v} C] :
    (SingleObj G ⥤ C) ≌ (Total φ ⥤ C) := (totalEquivalence φ).symm.congrLeft

theorem comparison_precomp (C : Type v) [Category.{v} C] (F : SingleObj G ⥤ C) :
    (mappingComparison φ C).functor.obj F = forget φ ⋙ F := rfl

open Opposite
open scoped Simplicial

/-- Postcomposition on the actual nerves, allowing different object universes. -/
def simplicialForget : nerve (Total φ) ⟶ nerve (SingleObj G) where
  app _ := ↾fun d ↦ d ⋙ forget φ
  naturality _ _ _ := rfl

/-- A lift in every degree with any prescribed labels on the original vertices. -/
def dress {n : ℕ} (labels : Fin (n+1) → Q)
    (d : (nerve (SingleObj G)) _⦋n⦌) : (nerve (Total φ)) _⦋n⦌ where
  obj i := ⟨(),(left φ).elementsMk () (labels i)⟩
  map f := lift φ (d.map f)
  map_id i := by
    apply (forget φ).map_injective
    rw [(forget φ).map_id]
    change d.map (𝟙 i) = 1
    rw [d.map_id]; rfl
  map_comp f g := by
    apply (forget φ).map_injective
    rw [(forget φ).map_comp]
    exact d.map_comp f g

def undress {n : ℕ} (d : (nerve (Total φ)) _⦋n⦌) : Fin (n+1) → Q :=
  fun i ↦ (d.obj i).fiber.val

theorem dress_forget {n : ℕ} (l : Fin (n+1) → Q) (d : (nerve (SingleObj G)) _⦋n⦌) :
    (simplicialForget φ).app _ (dress φ l d) = d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro x y f
  change d.map f = eqToHom _ ≫ d.map f ≫ eqToHom _
  simp

theorem dress_recover {n : ℕ} (d : (nerve (Total φ)) _⦋n⦌) :
    dress φ (undress φ d) ((simplicialForget φ).app _ d) = d := by
  have ho (i : Fin (n+1)) : (dress φ (undress φ d) ((simplicialForget φ).app _ d)).obj i = d.obj i := by
    rfl
  refine CategoryTheory.Functor.ext ho ?_
  intro x y f
  apply (forget φ).map_injective
  simp only [CategoryTheory.Functor.map_comp,eqToHom_map]
  change (forget φ).map (d.map f) = eqToHom _ ≫ (forget φ).map (d.map f) ≫ eqToHom _
  simp

def degreeEquiv (n : ℕ) :
    (nerve (Total φ)) _⦋n⦌ ≃ (Fin (n+1) → Q) × (nerve (SingleObj G)) _⦋n⦌ where
  toFun d := (undress φ d,(simplicialForget φ).app _ d)
  invFun t := dress φ t.1 t.2
  left_inv := dress_recover φ
  right_inv _ := Prod.ext rfl (dress_forget φ _ _)


open scoped MonoidalCategory
/-- The complete nerve, not just its homotopy category: the projection is a product with
the nerve of the codiscrete groupoid of cosets. All face/degeneracy operators are respected. -/
def nerveChart : nerve (Total φ) ≅ nerve (Codiscrete Q) ⊗ nerve (SingleObj G) where
  hom := {
    app _ := ↾fun d ↦ (Codiscrete.functor (undress φ d),(simplicialForget φ).app _ d)
    naturality _ _ _ := rfl }
  inv := {
    app _ := ↾fun t ↦ dress φ (Codiscrete.invFunctor t.1) t.2
    naturality _ _ _ := rfl }
  hom_inv_id := by
    ext n x
    exact dress_recover φ x
  inv_hom_id := by
    apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; intro t
    apply Prod.ext
    · rfl
    · exact dress_forget φ _ _

/-- In these coordinates the original projection is literally the second projection. -/
theorem projection_chart : (nerveChart φ).hom ≫
    SemiCartesianMonoidalCategory.snd (nerve (Codiscrete Q)) (nerve (SingleObj G)) =
    simplicialForget φ := rfl
/-- A section of the total-groupoid projection, not a splitting of the group quotient φ. -/
def center : nerve (SingleObj G) ⟶ nerve (Total φ) where
  app _ := ↾fun d ↦ dress φ (fun _ ↦ 1) d
  naturality _ _ _ := rfl

theorem section_center : center φ ≫ simplicialForget φ = 𝟙 _ := by
  apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext; intro t
  exact dress_forget φ _ _

/-- This cylinder contracts only the coset labels. It keeps the entire simplex of BG fixed. -/
def deformation : nerve (Total φ) ⊗ Δ[1] ⟶ nerve (Total φ) where
  app n := ↾fun t ↦ dress φ
    (fun i ↦ if (SSet.stdSimplex.objEquiv (n:=⦋1⦌) (m:=n) t.2).toOrderHom i = 0
             then undress φ t.1 i else 1)
    ((simplicialForget φ).app n t.1)
  naturality _ _ _ := rfl

theorem deformation_zero : SSet.ι₀ ≫ deformation φ = 𝟙 _ := by
  apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext; intro t
  exact dress_recover φ t

theorem deformation_one : SSet.ι₁ ≫ deformation φ = simplicialForget φ ≫ center φ := rfl

theorem deformation_over_base : deformation φ ≫ simplicialForget φ =
    SemiCartesianMonoidalCategory.fst (nerve (Total φ)) Δ[1] ≫ simplicialForget φ := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro t
  exact dress_forget φ _ _

theorem deformation_fixes_center : (center φ ▷ Δ[1]) ≫ deformation φ =
    SemiCartesianMonoidalCategory.fst (nerve (SingleObj G)) Δ[1] ≫ center φ := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro t
  change dress φ _ ((simplicialForget φ).app n (dress φ (fun _ ↦ 1) t.1)) = dress φ (fun _ ↦ 1) t.1
  rw [dress_forget]
  congr 1
  funext i
  split <;> rfl
end HigherToposTheory.CosetDescent
