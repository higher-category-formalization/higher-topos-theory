module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Products.Basic

/-!
# The square-zero tensor of sets and a category with coproducts

This is the copower specialization of
[Harpaz's square-zero construction](https://mathoverflow.net/a/243418)
used in the counterexample to HTT A.3.2.17.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HigherToposTheory.SquareZero

universe w v u

abbrev Graded (C : Type u) := (Type w) × C

noncomputable section
section Monoidal

variable {C : Type u} [Category.{v} C]
  [HasCoproducts.{w} C] [HasBinaryCoproducts C]


attribute [local simp] Category.assoc


/-- Only terms of total degree zero or one contribute. -/
abbrev tensor (X Y : Graded.{w} C) : Graded.{w} C :=
  (X.1 × Y.1, (∐ fun _ : X.1 ↦ Y.2) ⨿ (∐ fun _ : Y.1 ↦ X.2))

private def leftLeg (X Y : Graded.{w} C) (x : X.1) : Y.2 ⟶ (tensor X Y).2 :=
  Sigma.ι (fun _ : X.1 ↦ Y.2) x ≫ coprod.inl

private def rightLeg (X Y : Graded.{w} C) (y : Y.1) : X.2 ⟶ (tensor X Y).2 :=
  Sigma.ι (fun _ : Y.1 ↦ X.2) y ≫ coprod.inr

private def desc {X Y : Graded.{w} C} {Z : C} (l : X.1 → (Y.2 ⟶ Z))
    (r : Y.1 → (X.2 ⟶ Z)) : (tensor X Y).2 ⟶ Z :=
  coprod.desc (Sigma.desc l) (Sigma.desc r)

@[reassoc (attr := simp)]
private theorem leftLeg_desc {X Y : Graded.{w} C} {Z : C} (l : X.1 → (Y.2 ⟶ Z))
    (r : Y.1 → (X.2 ⟶ Z)) (x : X.1) :
    leftLeg X Y x ≫ desc l r = l x := by
  rw [leftLeg, desc, Category.assoc, coprod.inl_desc, Sigma.ι_comp_desc]

@[reassoc (attr := simp)]
private theorem rightLeg_desc {X Y : Graded.{w} C} {Z : C} (l : X.1 → (Y.2 ⟶ Z))
    (r : Y.1 → (X.2 ⟶ Z)) (y : Y.1) :
    rightLeg X Y y ≫ desc l r = r y := by
  rw [rightLeg, desc, Category.assoc, coprod.inr_desc, Sigma.ι_comp_desc]

private theorem hom_ext {X Y : Graded.{w} C} {Z : C} {f g : (tensor X Y).2 ⟶ Z}
    (hl : ∀ x, leftLeg X Y x ≫ f = leftLeg X Y x ≫ g)
    (hr : ∀ y, rightLeg X Y y ≫ f = rightLeg X Y y ≫ g) : f = g := by
  apply coprod.hom_ext <;> apply Sigma.hom_ext
  · exact fun x ↦ by simpa only [leftLeg, Category.assoc] using hl x
  · exact fun y ↦ by simpa only [rightLeg, Category.assoc] using hr y

private def map {X X' Y Y' : Graded.{w} C} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor X Y ⟶ tensor X' Y' :=
  (↾fun p ↦ (f.1 p.1, g.1 p.2),
    desc (fun x ↦ g.2 ≫ leftLeg X' Y' (f.1 x))
      (fun y ↦ f.2 ≫ rightLeg X' Y' (g.1 y)))

@[simp] private theorem map_fst_apply {X X' Y Y' : Graded.{w} C}
    (f : X ⟶ X') (g : Y ⟶ Y') (p : X.1 × Y.1) :
    (map f g).1 p = (f.1 p.1, g.1 p.2) := rfl

@[reassoc (attr := simp)]
private theorem leftLeg_map {X X' Y Y' : Graded.{w} C} (f : X ⟶ X') (g : Y ⟶ Y') (x : X.1) :
    leftLeg X Y x ≫ (map f g).2 = g.2 ≫ leftLeg X' Y' (f.1 x) :=
  leftLeg_desc _ _ _

@[reassoc (attr := simp)]
private theorem rightLeg_map {X X' Y Y' : Graded.{w} C} (f : X ⟶ X') (g : Y ⟶ Y') (y : Y.1) :
    rightLeg X Y y ≫ (map f g).2 = f.2 ≫ rightLeg X' Y' (g.1 y) :=
  rightLeg_desc _ _ _

private theorem map_id (X Y : Graded.{w} C) : map (𝟙 X) (𝟙 Y) = 𝟙 (tensor X Y) := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  exact hom_ext (by intro; simp) (by intro; simp)

private theorem map_comp {X X' X'' Y Y' Y'' : Graded.{w} C}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    map f g ≫ map f' g' = map (f ≫ f') (g ≫ g') := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (map f g).2 ≫ (map f' g').2 = _
  exact hom_ext (by intro; simp) (by intro; simp)

private def assocHom (X Y Z : Graded.{w} C) : tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z) :=
  (↾fun p ↦ (p.1.1, p.1.2, p.2),
    desc (fun p ↦ leftLeg Y Z p.2 ≫ leftLeg X (tensor Y Z) p.1)
      (fun z ↦ desc (fun x ↦ rightLeg Y Z z ≫ leftLeg X (tensor Y Z) x)
        (fun y ↦ rightLeg X (tensor Y Z) (y,z))))

private def assocInv (X Y Z : Graded.{w} C) : tensor X (tensor Y Z) ⟶ tensor (tensor X Y) Z :=
  (↾fun p ↦ ((p.1, p.2.1), p.2.2),
    desc (fun x ↦ desc (fun y ↦ leftLeg (tensor X Y) Z (x,y))
      (fun z ↦ leftLeg X Y x ≫ rightLeg (tensor X Y) Z z))
      (fun p ↦ rightLeg X Y p.1 ≫ rightLeg (tensor X Y) Z p.2))

@[simp] private theorem assocHom_fst_apply (X Y Z : Graded.{w} C)
    (p : (X.1 × Y.1) × Z.1) :
    (assocHom X Y Z).1 p = (p.1.1, p.1.2, p.2) := rfl

@[simp] private theorem assocInv_fst_apply (X Y Z : Graded.{w} C)
    (p : X.1 × (Y.1 × Z.1)) :
    (assocInv X Y Z).1 p = ((p.1, p.2.1), p.2.2) := rfl

@[reassoc (attr := simp)]
private theorem leftLeg_assocHom (X Y Z : Graded.{w} C) (p : X.1 × Y.1) :
    leftLeg (tensor X Y) Z p ≫ (assocHom X Y Z).2 =
      leftLeg Y Z p.2 ≫ leftLeg X (tensor Y Z) p.1 :=
  leftLeg_desc _ _ _

@[reassoc (attr := simp)]
private theorem middleLeg_assocHom (X Y Z : Graded.{w} C) (x : X.1) (z : Z.1) :
    leftLeg X Y x ≫ rightLeg (tensor X Y) Z z ≫ (assocHom X Y Z).2 =
      rightLeg Y Z z ≫ leftLeg X (tensor Y Z) x := by simp [assocHom]

@[reassoc (attr := simp)]
private theorem rightLeg_assocHom (X Y Z : Graded.{w} C) (y : Y.1) (z : Z.1) :
    rightLeg X Y y ≫ rightLeg (tensor X Y) Z z ≫ (assocHom X Y Z).2 =
      rightLeg X (tensor Y Z) (y,z) := by simp [assocHom]

@[reassoc (attr := simp)]
private theorem leftLeg_assocInv (X Y Z : Graded.{w} C) (x : X.1) (y : Y.1) :
    leftLeg Y Z y ≫ leftLeg X (tensor Y Z) x ≫ (assocInv X Y Z).2 =
      leftLeg (tensor X Y) Z (x,y) := by simp [assocInv]

@[reassoc (attr := simp)]
private theorem middleLeg_assocInv (X Y Z : Graded.{w} C) (x : X.1) (z : Z.1) :
    rightLeg Y Z z ≫ leftLeg X (tensor Y Z) x ≫ (assocInv X Y Z).2 =
      leftLeg X Y x ≫ rightLeg (tensor X Y) Z z := by simp [assocInv]

@[reassoc (attr := simp)]
private theorem rightLeg_assocInv (X Y Z : Graded.{w} C) (p : Y.1 × Z.1) :
    rightLeg X (tensor Y Z) p ≫ (assocInv X Y Z).2 =
      rightLeg X Y p.1 ≫ rightLeg (tensor X Y) Z p.2 :=
  rightLeg_desc _ _ _

private def assoc (X Y Z : Graded.{w} C) : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) where
  hom := assocHom X Y Z
  inv := assocInv X Y Z
  hom_inv_id := by
    refine CategoryTheory.Prod.hom_ext rfl ?_
    change (assocHom X Y Z).2 ≫ (assocInv X Y Z).2 = 𝟙 _
    apply hom_ext
    · rintro ⟨x,y⟩
      simp
    · intro z
      apply hom_ext <;> intro <;> simp
  inv_hom_id := by
    refine CategoryTheory.Prod.hom_ext rfl ?_
    change (assocInv X Y Z).2 ≫ (assocHom X Y Z).2 = 𝟙 _
    apply hom_ext
    · intro x
      apply hom_ext <;> intro <;> simp
    · rintro ⟨y,z⟩
      simp

variable [HasInitial C]

/-- The monoidal unit is placed entirely in degree zero. -/
abbrev unit : Graded.{w} C := (PUnit, ⊥_ C)

private def leftUnitHom (X : Graded.{w} C) : tensor unit X ⟶ X :=
  (↾Prod.snd, desc (fun _ ↦ 𝟙 _) (fun _ ↦ initial.to _))

private def rightUnitHom (X : Graded.{w} C) : tensor X unit ⟶ X :=
  (↾Prod.fst, desc (fun _ ↦ initial.to _) (fun _ ↦ 𝟙 _))

@[simp] private theorem leftUnitHom_fst_apply (X : Graded.{w} C)
    (p : PUnit.{w+1} × X.1) : (leftUnitHom X).1 p = p.2 := rfl

@[simp] private theorem rightUnitHom_fst_apply (X : Graded.{w} C)
    (p : X.1 × PUnit.{w+1}) : (rightUnitHom X).1 p = p.1 := rfl

@[reassoc (attr := simp)]
private theorem leftLeg_leftUnitHom (X : Graded.{w} C) (p : PUnit.{w+1}) :
    leftLeg unit X p ≫ (leftUnitHom X).2 = 𝟙 _ := leftLeg_desc _ _ _

@[reassoc (attr := simp)]
private theorem rightLeg_leftUnitHom (X : Graded.{w} C) (x : X.1) :
    rightLeg unit X x ≫ (leftUnitHom X).2 = initial.to _ := rightLeg_desc _ _ _

@[reassoc (attr := simp)]
private theorem leftLeg_rightUnitHom (X : Graded.{w} C) (x : X.1) :
    leftLeg X unit x ≫ (rightUnitHom X).2 = initial.to _ := leftLeg_desc _ _ _

@[reassoc (attr := simp)]
private theorem rightLeg_rightUnitHom (X : Graded.{w} C) (p : PUnit.{w+1}) :
    rightLeg X unit p ≫ (rightUnitHom X).2 = 𝟙 _ := rightLeg_desc _ _ _

private def leftUnit (X : Graded.{w} C) : tensor unit X ≅ X where
  hom := leftUnitHom X
  inv := (↾fun x ↦ (PUnit.unit, x), leftLeg unit X PUnit.unit)
  hom_inv_id := by
    refine CategoryTheory.Prod.hom_ext rfl ?_
    change (leftUnitHom X).2 ≫ leftLeg unit X PUnit.unit = 𝟙 _
    apply hom_ext
    · intro p
      cases p
      simp
    · intro x
      exact initialIsInitial.hom_ext _ _
  inv_hom_id := by
    refine CategoryTheory.Prod.hom_ext rfl ?_
    exact leftLeg_leftUnitHom X PUnit.unit

private def rightUnit (X : Graded.{w} C) : tensor X unit ≅ X where
  hom := rightUnitHom X
  inv := (↾fun x ↦ (x, PUnit.unit), rightLeg X unit PUnit.unit)
  hom_inv_id := by
    refine CategoryTheory.Prod.hom_ext rfl ?_
    change (rightUnitHom X).2 ≫ rightLeg X unit PUnit.unit = 𝟙 _
    apply hom_ext
    · intro x
      exact initialIsInitial.hom_ext _ _
    · intro p
      cases p
      simp
  inv_hom_id := by
    refine CategoryTheory.Prod.hom_ext rfl ?_
    exact rightLeg_rightUnitHom X PUnit.unit

set_option backward.isDefEq.respectTransparency false in
omit [HasInitial C] in
private theorem assoc_naturality {X Y Z X' Y' Z' : Graded.{w} C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    map (map f g) h ≫ assocHom X' Y' Z' = assocHom X Y Z ≫ map f (map g h) := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (map (map f g) h).2 ≫ (assocHom X' Y' Z').2 =
    (assocHom X Y Z).2 ≫ (map f (map g h)).2
  apply hom_ext
  · rintro ⟨x,y⟩
    simp; rfl
  · intro z
    apply hom_ext <;> intro <;> simp; rfl

private theorem leftUnit_naturality {X Y : Graded.{w} C} (f : X ⟶ Y) :
    map (𝟙 unit) f ≫ leftUnitHom Y = leftUnitHom X ≫ f := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (map (𝟙 unit) f).2 ≫ (leftUnitHom Y).2 = (leftUnitHom X).2 ≫ f.2
  apply hom_ext
  · intro p
    simp
  · intro x
    exact initialIsInitial.hom_ext _ _

private theorem rightUnit_naturality {X Y : Graded.{w} C} (f : X ⟶ Y) :
    map f (𝟙 unit) ≫ rightUnitHom Y = rightUnitHom X ≫ f := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (map f (𝟙 unit)).2 ≫ (rightUnitHom Y).2 = (rightUnitHom X).2 ≫ f.2
  apply hom_ext
  · intro x
    exact initialIsInitial.hom_ext _ _
  · intro p
    simp

set_option backward.isDefEq.respectTransparency false in
omit [HasInitial C] in
private theorem tensor_pentagon (W X Y Z : Graded.{w} C) :
    map (assocHom W X Y) (𝟙 Z) ≫ assocHom W (tensor X Y) Z ≫
        map (𝟙 W) (assocHom X Y Z) =
      assocHom (tensor W X) Y Z ≫ assocHom W X (tensor Y Z) := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (map (assocHom W X Y) (𝟙 Z)).2 ≫ (assocHom W (tensor X Y) Z).2 ≫
        (map (𝟙 W) (assocHom X Y Z)).2 =
      (assocHom (tensor W X) Y Z).2 ≫ (assocHom W X (tensor Y Z)).2
  apply hom_ext
  · rintro ⟨⟨w,x⟩,y⟩
    simp; rfl
  · intro z
    apply hom_ext
    · rintro ⟨w,x⟩
      simp
    · intro y
      apply hom_ext <;> intro <;> simp; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem tensor_triangle (X Y : Graded.{w} C) :
    assocHom X unit Y ≫ map (𝟙 X) (leftUnitHom Y) =
      map (rightUnitHom X) (𝟙 Y) := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (assocHom X unit Y).2 ≫ (map (𝟙 X) (leftUnitHom Y)).2 =
    (map (rightUnitHom X) (𝟙 Y)).2
  apply hom_ext
  · rintro ⟨x,p⟩
    simp; rfl
  · intro y
    apply hom_ext
    · intro x
      exact initialIsInitial.hom_ext _ _
    · intro p
      simp; rfl

@[instance_reducible] private def tensorStruct : MonoidalCategoryStruct (Graded.{w} C) where
  tensorObj := tensor
  tensorHom := map
  whiskerLeft X _ _ f := map (𝟙 X) f
  whiskerRight f Y := map f (𝟙 Y)
  tensorUnit := unit
  associator := assoc
  leftUnitor := leftUnit
  rightUnitor := rightUnit

/-- The coproduct-leg associator and unitors satisfy the monoidal axioms. -/
@[instance_reducible] def monoidal : MonoidalCategory (Graded.{w} C) :=
  @MonoidalCategory.ofTensorHom (Graded.{w} C) _ tensorStruct map_id
    (fun _ {_ _} _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f g f' g' ↦ map_comp f f' g g') assoc_naturality leftUnit_naturality
    rightUnit_naturality tensor_pentagon tensor_triangle

/-- The chosen tensor unit has the indicated degree-one initial component. -/
theorem tensorUnit_eq_unit :
    letI := monoidal (C := C)
    𝟙_ (Graded.{w} C) = unit := by exact Eq.refl unit

set_option backward.isDefEq.respectTransparency false in
/-- The first projection is strong monoidal. In degree zero the tensor product is Cartesian,
and the unit, associator and both unitors have their usual Cartesian components. -/
@[instance_reducible] def fstMonoidal :
    letI := monoidal (C := C); (CategoryTheory.Prod.fst (Type w) C).Monoidal :=
  letI := monoidal (C := C)
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ rfl
      μIso_hom_natural_right := fun _ _ ↦ rfl
      associativity := fun _ _ _ ↦ rfl
      left_unitality := fun _ ↦ rfl
      right_unitality := fun _ ↦ rfl }

/-- The functor placing a set in degree zero. It is the copower of the unit. -/
abbrev degreeZero : Type w ⥤ Graded.{w} C := CategoryTheory.Prod.sectL (Type w) (⊥_ C)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero functor is oplax monoidal with identities in degree zero. In degree one
every structure map starts at the initial object. -/
@[instance_reducible] private def degreeZeroOplax :
    letI := monoidal (C := C); (degreeZero (C := C)).OplaxMonoidal :=
  letI := monoidal (C := C)
  { η := (𝟙 _, 𝟙 _)
    δ := fun _ _ ↦ (𝟙 _, initial.to _)
    δ_natural_left := fun _ _ ↦ CategoryTheory.Prod.hom_ext rfl (initialIsInitial.hom_ext _ _)
    δ_natural_right := fun _ _ ↦ CategoryTheory.Prod.hom_ext rfl (initialIsInitial.hom_ext _ _)
    oplax_associativity := fun _ _ _ ↦
      CategoryTheory.Prod.hom_ext rfl (initialIsInitial.hom_ext _ _)
    oplax_left_unitality := fun _ ↦
      CategoryTheory.Prod.hom_ext rfl (initialIsInitial.hom_ext _ _)
    oplax_right_unitality := fun _ ↦
      CategoryTheory.Prod.hom_ext rfl (initialIsInitial.hom_ext _ _) }

/-- A coproduct of two coproducts of copies of the initial object is initial. -/
private theorem isIso_initial_to_tensor_snd (X Y : Type w) :
    IsIso (initial.to (tensor ((X, ⊥_ C) : Graded.{w} C) (Y, ⊥_ C)).2) :=
  ⟨desc (fun _ ↦ 𝟙 _) (fun _ ↦ 𝟙 _), initialIsInitial.hom_ext _ _,
    hom_ext (fun _ ↦ initialIsInitial.hom_ext _ _) (fun _ ↦ initialIsInitial.hom_ext _ _)⟩

/-- The degree-zero functor is strong monoidal for the square-zero tensor. -/
@[instance_reducible]
def degreeZeroMonoidal : letI := monoidal (C := C); (degreeZero (C := C)).Monoidal :=
  letI := monoidal (C := C)
  letI := degreeZeroOplax (C := C)
  haveI : IsIso (Functor.OplaxMonoidal.η (degreeZero (C := C))) :=
    (isIso_prod_iff (Type w) C).2 ⟨inferInstanceAs (IsIso (𝟙 _)), inferInstanceAs (IsIso (𝟙 _))⟩
  haveI (X Y : Type w) : IsIso (Functor.OplaxMonoidal.δ (degreeZero (C := C)) X Y) :=
    (isIso_prod_iff (Type w) C).2
      ⟨inferInstanceAs (IsIso (𝟙 _)), isIso_initial_to_tensor_snd X Y⟩
  Functor.Monoidal.ofOplaxMonoidal _

omit [HasInitial C]

private def swap (X Y : Graded.{w} C) : tensor X Y ⟶ tensor Y X :=
  (↾Prod.swap, desc (rightLeg Y X) (leftLeg Y X))

@[simp] private theorem swap_fst_apply (X Y : Graded.{w} C) (p : X.1 × Y.1) :
    (swap X Y).1 p = (p.2, p.1) := rfl

@[reassoc (attr := simp)]
private theorem leftLeg_swap (X Y : Graded.{w} C) (x : X.1) :
    leftLeg X Y x ≫ (swap X Y).2 = rightLeg Y X x := leftLeg_desc _ _ _

@[reassoc (attr := simp)]
private theorem rightLeg_swap (X Y : Graded.{w} C) (y : Y.1) :
    rightLeg X Y y ≫ (swap X Y).2 = leftLeg Y X y := rightLeg_desc _ _ _

private theorem swap_twice (X Y : Graded.{w} C) :
    swap X Y ≫ swap Y X = 𝟙 (tensor X Y) := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (swap X Y).2 ≫ (swap Y X).2 = 𝟙 _
  apply hom_ext <;> intro <;> simp

private def braid (X Y : Graded.{w} C) : tensor X Y ≅ tensor Y X where
  hom := swap X Y
  inv := swap Y X
  hom_inv_id := swap_twice X Y
  inv_hom_id := swap_twice Y X

private theorem swap_naturality {X X' Y Y' : Graded.{w} C} (f : X ⟶ X') (g : Y ⟶ Y') :
    map f g ≫ swap X' Y' = swap X Y ≫ map g f := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (map f g).2 ≫ (swap X' Y').2 = (swap X Y).2 ≫ (map g f).2
  apply hom_ext <;> intro <;> simp

private theorem swap_hexagon_forward (X Y Z : Graded.{w} C) :
    assocHom X Y Z ≫ swap X (tensor Y Z) ≫ assocHom Y Z X =
      map (swap X Y) (𝟙 Z) ≫ assocHom Y X Z ≫ map (𝟙 Y) (swap X Z) := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (assocHom X Y Z).2 ≫ (swap X (tensor Y Z)).2 ≫ (assocHom Y Z X).2 =
    (map (swap X Y) (𝟙 Z)).2 ≫ (assocHom Y X Z).2 ≫ (map (𝟙 Y) (swap X Z)).2
  apply hom_ext
  · rintro ⟨x,y⟩
    simp; rfl
  · intro z
    apply hom_ext <;> intro <;> simp; rfl

private theorem swap_hexagon_reverse (X Y Z : Graded.{w} C) :
    assocInv X Y Z ≫ swap (tensor X Y) Z ≫ assocInv Z X Y =
      map (𝟙 X) (swap Y Z) ≫ assocInv X Z Y ≫ map (swap X Z) (𝟙 Y) := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (assocInv X Y Z).2 ≫ (swap (tensor X Y) Z).2 ≫ (assocInv Z X Y).2 =
    (map (𝟙 X) (swap Y Z)).2 ≫ (assocInv X Z Y).2 ≫ (map (swap X Z) (𝟙 Y)).2
  apply hom_ext
  · intro x
    apply hom_ext <;> intro <;> simp; rfl
  · rintro ⟨y,z⟩
    simp; rfl

/-- Swapping the two kinds of coproduct legs gives the symmetry. -/
@[instance_reducible]
def symmetric : letI := monoidal (C := C); SymmetricCategory (Graded.{w} C) := by
  letI := monoidal (C := C)
  exact {
    braiding := braid
    braiding_naturality_right := fun X {_ _} f ↦ swap_naturality (𝟙 X) f
    braiding_naturality_left := fun f Z ↦ swap_naturality f (𝟙 Z)
    hexagon_forward := swap_hexagon_forward
    hexagon_reverse := swap_hexagon_reverse
    symmetry := fun X Y ↦ swap_twice X Y }

end Monoidal

section Closed

variable {D : Type u} [Category.{w} D]
  [HasCoproducts.{w} D] [HasBinaryCoproducts D] [HasProducts.{w} D]

private abbrev ihom (X Z : Graded.{w} D) : Graded.{w} D :=
  ((X.1 → Z.1) × (X.2 ⟶ Z.2), ∏ᶜ fun _ : X.1 ↦ Z.2)

private abbrev rightAdjoint (X : Graded.{w} D) : Graded.{w} D ⥤ Graded.{w} D where
  obj := ihom X
  map h := (↾fun p ↦ (fun x ↦ h.1 (p.1 x), p.2 ≫ h.2), Limits.Pi.map fun _ ↦ h.2)
  map_id Z := by
    apply CategoryTheory.Prod.hom_ext
    · apply ConcreteCategory.hom_ext
      rintro ⟨a,b⟩
      change (a, b ≫ 𝟙 Z.2) = (a,b)
      simp
    · exact Limits.Pi.map_id
  map_comp h k := by
    apply CategoryTheory.Prod.hom_ext
    · apply ConcreteCategory.hom_ext
      rintro ⟨a,b⟩
      change ((fun x ↦ k.1 (h.1 (a x))), b ≫ (h.2 ≫ k.2)) =
        ((fun x ↦ k.1 (h.1 (a x))), (b ≫ h.2) ≫ k.2)
      rw [Category.assoc]
    · exact (Limits.Pi.map_comp_map (fun _ ↦ h.2) (fun _ ↦ k.2)).symm

private def curry (X Y Z : Graded.{w} D) (f : tensor X Y ⟶ Z) : Y ⟶ ihom X Z :=
  (↾fun y ↦ (fun x ↦ f.1 (x,y), rightLeg X Y y ≫ f.2),
    Pi.lift fun x ↦ leftLeg X Y x ≫ f.2)

private def uncurry (X Y Z : Graded.{w} D) (g : Y ⟶ ihom X Z) : tensor X Y ⟶ Z :=
  (↾fun p ↦ (g.1 p.2).1 p.1,
    desc (fun x ↦ g.2 ≫ Pi.π (fun _ : X.1 ↦ Z.2) x) (fun y ↦ (g.1 y).2))

private def internalHomEquiv (X Y Z : Graded.{w} D) :
    (tensor X Y ⟶ Z) ≃ (Y ⟶ ihom X Z) where
  toFun := curry X Y Z
  invFun := uncurry X Y Z
  left_inv f := by
    refine CategoryTheory.Prod.hom_ext rfl ?_
    change (desc (fun x ↦ (Pi.lift fun x ↦ leftLeg X Y x ≫ f.2) ≫
      Pi.π (fun _ : X.1 ↦ Z.2) x) (fun y ↦ rightLeg X Y y ≫ f.2)) = _
    apply hom_ext <;> intro <;> simp
  right_inv g := by
    apply CategoryTheory.Prod.hom_ext
    · apply ConcreteCategory.hom_ext
      intro y
      change ((g.1 y).1, rightLeg X Y y ≫ (uncurry X Y Z g).2) = g.1 y
      exact Prod.ext rfl (rightLeg_desc _ _ _)
    · apply Pi.hom_ext
      intro x
      change (Pi.lift fun x ↦ leftLeg X Y x ≫ (uncurry X Y Z g).2) ≫ Pi.π _ x = _
      rw [Pi.lift_comp_π]
      exact leftLeg_desc _ _ _

private theorem uncurry_naturality_left (X : Graded.{w} D) {Y' Y Z : Graded.{w} D}
    (f : Y' ⟶ Y) (g : Y ⟶ ihom X Z) :
    uncurry X Y' Z (f ≫ g) = map (𝟙 X) f ≫ uncurry X Y Z g := by
  refine CategoryTheory.Prod.hom_ext rfl ?_
  change (uncurry X Y' Z (f ≫ g)).2 = (map (𝟙 X) f).2 ≫ (uncurry X Y Z g).2
  apply hom_ext
  · intro x
    rw [leftLeg_map_assoc]
    change leftLeg X Y' x ≫ (uncurry X Y' Z (f ≫ g)).2 =
      f.2 ≫ leftLeg X Y x ≫ (uncurry X Y Z g).2
    unfold uncurry
    simp
  · intro y
    unfold uncurry
    simp

private theorem curry_naturality_right (X : Graded.{w} D) {Y Z Z' : Graded.{w} D}
    (f : tensor X Y ⟶ Z) (g : Z ⟶ Z') :
    curry X Y Z' (f ≫ g) = curry X Y Z f ≫ (rightAdjoint X).map g := by
  apply CategoryTheory.Prod.hom_ext
  · apply ConcreteCategory.hom_ext
    intro y
    change ((fun x ↦ g.1 (f.1 (x,y))), rightLeg X Y y ≫ (f.2 ≫ g.2)) =
      ((fun x ↦ g.1 (f.1 (x,y))), (rightLeg X Y y ≫ f.2) ≫ g.2)
    exact Prod.ext rfl (Category.assoc ..).symm
  · apply Pi.hom_ext
    intro x
    change (Pi.lift fun x ↦ leftLeg X Y x ≫ (f.2 ≫ g.2)) ≫ Pi.π _ x =
      ((Pi.lift fun x ↦ leftLeg X Y x ≫ f.2) ≫ (Limits.Pi.map fun _ ↦ g.2)) ≫ Pi.π _ x
    simp

variable [HasInitial D]

/-- The right adjoint records a function on degree zero, one degree-one morphism, and a family
in degree one indexed by the degree-zero set of the fixed tensor factor. -/
@[instance_reducible]
def closed : letI := monoidal (C := D); MonoidalClosed (Graded.{w} D) := by
  letI := monoidal (C := D)
  refine ⟨fun X ↦ ⟨rightAdjoint X, Adjunction.mkOfHomEquiv ?_⟩⟩
  refine {
    homEquiv := fun Y Z ↦ ?_
    homEquiv_naturality_left_symm := ?_
    homEquiv_naturality_right := ?_ }
  · change (tensor X Y ⟶ Z) ≃ (Y ⟶ ihom X Z)
    exact internalHomEquiv X Y Z
  · exact uncurry_naturality_left X
  · exact curry_naturality_right X

end Closed

section PushoutProduct

variable {C : Type u} [Category.{v} C]

/-- Use the prescribed lift at the indices in the image of `i`. At an index outside the image,
solve the remaining lifting problem with left map `g`. -/
private theorem extendLifts {I J : Type w} {A B U V : C}
    (i : I → J) (hi : Function.Injective i)
    (g : A ⟶ B) (p : U ⟶ V) [HasLiftingProperty g p]
    (a : J → (A ⟶ U)) (b : I → (B ⟶ U)) (c : J → (B ⟶ V))
    (ha : ∀ j, a j ≫ p = g ≫ c j) (hb : ∀ x, b x ≫ p = c (i x))
    (hab : ∀ x, g ≫ b x = a (i x)) :
    ∃ d : J → (B ⟶ U),
      (∀ j, g ≫ d j = a j) ∧ (∀ x, d (i x) = b x) ∧ (∀ j, d j ≫ p = c j) := by
  classical
  have available (j : J) : ∃ d : B ⟶ U,
      (g ≫ d = a j) ∧ (d ≫ p = c j) ∧ (∀ x, i x = j → d = b x) := by
    by_cases hj : j ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hj
      exact ⟨b x, hab x, hb x, fun y h ↦ congrArg b (hi h).symm⟩
    · let sq : CommSq (a j) g p (c j) := ⟨ha j⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right, fun x h ↦ (hj ⟨x,h⟩).elim⟩
  choose d hda hdc hdb using available
  exact ⟨d, hda, fun x ↦ hdb _ x rfl, hdc⟩

variable [HasCoproducts.{w} C] [HasBinaryCoproducts C]

/-- A lifting problem for the pushout-product is solved by extending the prescribed data on
the two original inclusions. Degree zero uses one family of set maps. Degree one uses the two
coproduct families. -/
private theorem tensor_pushout_lift
    {X X' Y Y' U V P : Graded.{w} C}
    (f : X ⟶ X') (g : Y ⟶ Y') (p : U ⟶ V)
    {l : tensor X' Y ⟶ P} {r : tensor X Y' ⟶ P} {k : P ⟶ tensor X' Y'}
    (hP : IsPushout (map f (𝟙 Y)) (map (𝟙 X) g) l r)
    (hl : l ≫ k = map (𝟙 X') g) (hr : r ≫ k = map f (𝟙 Y'))
    (hf : Function.Injective f.1) (hg : Function.Injective g.1)
    [HasLiftingProperty g.1 p.1] [HasLiftingProperty g.2 p.2]
    [HasLiftingProperty f.2 p.2] : HasLiftingProperty k p := by
  constructor
  intro u v s
  let a := l ≫ u
  let b := r ≫ u
  have ha : a ≫ p = map (𝟙 X') g ≫ v := by
    simp only [a, Category.assoc, s.w, ← Category.assoc l, hl]
  have hb : b ≫ p = map f (𝟙 Y') ≫ v := by
    simp only [b, Category.assoc, s.w, ← Category.assoc r, hr]
  have hab : map f (𝟙 Y) ≫ a = map (𝟙 X) g ≫ b := by
    simp only [a, b, ← Category.assoc, hP.w]

  obtain ⟨d₀, d₀a, d₀b, d₀c⟩ := extendLifts f.1 hf g.1 p.1
    (fun x ↦ (↾fun y ↦ a.1 (x,y)))
    (fun x ↦ (↾fun y ↦ b.1 (x,y)))
    (fun x ↦ (↾fun y ↦ v.1 (x,y)))
    (fun x ↦ ConcreteCategory.hom_ext _ _ fun y ↦ congrArg (fun k ↦ k.1 (x,y)) ha)
    (fun x ↦ ConcreteCategory.hom_ext _ _ fun y ↦ congrArg (fun k ↦ k.1 (x,y)) hb)
    (fun x ↦ ConcreteCategory.hom_ext _ _ fun y ↦ (congrArg (fun k ↦ k.1 (x,y)) hab).symm)

  obtain ⟨dₗ, dₗa, dₗb, dₗc⟩ := extendLifts f.1 hf g.2 p.2
    (fun x ↦ leftLeg X' Y x ≫ a.2)
    (fun x ↦ leftLeg X Y' x ≫ b.2)
    (fun x ↦ leftLeg X' Y' x ≫ v.2)
    (fun x ↦ by
      have e := congrArg (fun k ↦ leftLeg X' Y x ≫ k.2) ha
      simpa [prod_comp_snd] using e)
    (fun x ↦ by
      have e := congrArg (fun k ↦ leftLeg X Y' x ≫ k.2) hb
      simpa [prod_comp_snd] using e)
    (fun x ↦ by
      have e := congrArg (fun k ↦ leftLeg X Y x ≫ k.2) hab
      simpa [prod_comp_snd] using e.symm)

  obtain ⟨dᵣ, dᵣb, dᵣa, dᵣc⟩ := extendLifts g.1 hg f.2 p.2
    (fun y ↦ rightLeg X Y' y ≫ b.2)
    (fun y ↦ rightLeg X' Y y ≫ a.2)
    (fun y ↦ rightLeg X' Y' y ≫ v.2)
    (fun y ↦ by
      have e := congrArg (fun k ↦ rightLeg X Y' y ≫ k.2) hb
      simpa [prod_comp_snd] using e)
    (fun y ↦ by
      have e := congrArg (fun k ↦ rightLeg X' Y y ≫ k.2) ha
      simpa [prod_comp_snd] using e)
    (fun y ↦ by
      have e := congrArg (fun k ↦ rightLeg X Y y ≫ k.2) hab
      simpa [prod_comp_snd] using e)

  let d : tensor X' Y' ⟶ U := (↾fun xy ↦ d₀ xy.1 xy.2, desc dₗ dᵣ)
  have da : map (𝟙 X') g ≫ d = a := by
    apply CategoryTheory.Prod.hom_ext
    · apply ConcreteCategory.hom_ext
      rintro ⟨x,y⟩
      exact congrArg (fun k : Y.1 ⟶ U.1 ↦ k y) (d₀a x)
    · change (map (𝟙 X') g).2 ≫ desc dₗ dᵣ = a.2
      apply hom_ext
      · intro x
        simpa using dₗa x
      · intro y
        simpa using dᵣa y
  have db : map f (𝟙 Y') ≫ d = b := by
    apply CategoryTheory.Prod.hom_ext
    · apply ConcreteCategory.hom_ext
      rintro ⟨x,y⟩
      exact congrArg (fun k : Y'.1 ⟶ U.1 ↦ k y) (d₀b x)
    · change (map f (𝟙 Y')).2 ≫ desc dₗ dᵣ = b.2
      apply hom_ext
      · intro x
        simpa using dₗb x
      · intro y
        simpa using dᵣb y
  refine CommSq.HasLift.mk' { l := d, fac_left := ?_, fac_right := ?_ }
  · apply hP.hom_ext
    · rw [← Category.assoc, hl, da]
    · rw [← Category.assoc, hr, db]
  · apply CategoryTheory.Prod.hom_ext
    · apply ConcreteCategory.hom_ext
      rintro ⟨x,y⟩
      exact congrArg (fun k : Y'.1 ⟶ V.1 ↦ k y) (d₀c x)
    · change desc dₗ dᵣ ≫ p.2 = v.2
      apply hom_ext
      · intro x
        simpa using dₗc x
      · intro y
        simpa using dᵣc y

variable [HasInitial C]

/-- The actual comparison out of an arbitrary pushout-product has the lifting property. -/
theorem pushoutProduct_hasLiftingProperty {X X' Y Y' U V : Graded.{w} C}
    (f : X ⟶ X') (g : Y ⟶ Y') (p : U ⟶ V)
    (P : letI := monoidal (C := C); (curriedTensor (Graded.{w} C)).PushoutObjObj f g)
    (hf : Function.Injective f.1) (hg : Function.Injective g.1)
    [HasLiftingProperty g.1 p.1] [HasLiftingProperty g.2 p.2]
    [HasLiftingProperty f.2 p.2] :
    HasLiftingProperty P.ι p :=
  tensor_pushout_lift f g p P.isPushout P.inl_ι P.inr_ι hf hg

end PushoutProduct

end

end HigherToposTheory.SquareZero
