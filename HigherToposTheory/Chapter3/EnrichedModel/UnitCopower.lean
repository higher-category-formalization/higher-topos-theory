module

public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Types.Coyoneda
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The monoidal copower of the tensor unit

[HTT Remark A.3.3.11, printed p. 876](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=894).
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory Opposite
open Functor.OplaxMonoidal Functor.LaxMonoidal

namespace HigherToposTheory
namespace UnitCopower

noncomputable section

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [HasCoproducts.{v} V]

/-- The copower of the tensor unit, left adjoint to its functor of points. -/
abbrev functor : Type v ⥤ V := sigmaConst.obj (𝟙_ V)

/-- The summand indexed by an element of the original set. -/
abbrev ι (X : Type v) (x : X) : 𝟙_ V ⟶ (functor V).obj X :=
  Sigma.ι (fun _ : X ↦ 𝟙_ V) x

/-- Evaluation on the coproduct summands gives the tensor-unit points adjunction. -/
abbrev adjunction : functor V ⊣ coyoneda.obj (op (𝟙_ V)) :=
  sigmaConstAdj (𝟙_ V)

@[reassoc (attr := simp)]
theorem ι_map {X Y : Type v} (f : X ⟶ Y) (x : X) :
    ι V X x ≫ (functor V).map f = ι V Y (f x) := by
  simp only [sigmaConst_obj_map, Sigma.ι_comp_map', Category.id_comp]

section Oplax

local instance : (functor V).OplaxMonoidal := (adjunction V).leftAdjointOplaxMonoidal

@[reassoc]
private theorem ι_η (x : 𝟙_ (Type v)) :
    ι V _ x ≫ η (functor V) = 𝟙 (𝟙_ V) := by
  change ι V _ x ≫ ((adjunction V).homEquiv _ _).symm (ε _) = _
  rw [Adjunction.homEquiv_counit, ι_map_assoc]
  exact Sigma.ι_comp_desc _ _

@[reassoc]
private theorem ι_δ (X Y : Type v) (x : X) (y : Y) :
    ι V (X ⊗ Y) (x, y) ≫ δ (functor V) X Y =
      (λ_ (𝟙_ V)).inv ≫ (ι V X x ⊗ₘ ι V Y y) := by
  change ι V (X × Y) (x, y) ≫ ((adjunction V).homEquiv _ _).symm
    (((adjunction V).unit.app X ⊗ₘ (adjunction V).unit.app Y) ≫
      μ (coyoneda.obj (op (𝟙_ V))) ((functor V).obj X) ((functor V).obj Y)) = _
  rw [Adjunction.homEquiv_counit, ι_map_assoc]
  exact Sigma.ι_comp_desc _ _

private instance : IsIso (η (functor V)) := by
  refine ⟨ι V _ PUnit.unit, ?_, ι_η V _⟩
  apply Sigma.hom_ext
  intro x
  change ι V _ x ≫ _ = ι V _ x ≫ _
  have hx : x = PUnit.unit := @Subsingleton.elim PUnit.{v + 1} inferInstance x PUnit.unit
  rw [hx, ι_η_assoc, Category.comp_id]

variable [BraidedCategory V] [MonoidalClosed V]

private abbrev rightTensorCoproduct (X : Type v) (Z : V) :=
  isColimitCofanMkObjOfIsColimit (tensorRight Z) (fun _ : X ↦ 𝟙_ V) (ι V X)
    (coproductIsCoproduct (fun _ : X ↦ 𝟙_ V))

private abbrev leftTensorCoproduct (X : Type v) (Z : V) :=
  isColimitCofanMkObjOfIsColimit (tensorLeft Z) (fun _ : X ↦ 𝟙_ V) (ι V X)
    (coproductIsCoproduct (fun _ : X ↦ 𝟙_ V))

/-- Two morphisms out of a tensor of unit copowers agree when they agree on
each pair of original summands. -/
theorem copowerTensor_hom_ext (X Y : Type v) {Z : V}
    {a b : (functor V).obj X ⊗ (functor V).obj Y ⟶ Z}
    (h : ∀ x y, (ι V X x ⊗ₘ ι V Y y) ≫ a = (ι V X x ⊗ₘ ι V Y y) ≫ b) : a = b := by
  refine (rightTensorCoproduct V X ((functor V).obj Y)).hom_ext fun ⟨x⟩ ↦ ?_
  refine (leftTensorCoproduct V Y (𝟙_ V)).hom_ext fun ⟨y⟩ ↦ ?_
  change (𝟙_ V ◁ ι V Y y) ≫ (ι V X x ▷ (functor V).obj Y) ≫ a =
    (𝟙_ V ◁ ι V Y y) ≫ (ι V X x ▷ (functor V).obj Y) ≫ b
  simpa only [tensorHom_def', Category.assoc] using h x y

private def tensorComparisonInv (X Y : Type v) :
    (functor V).obj X ⊗ (functor V).obj Y ⟶ (functor V).obj (X ⊗ Y) :=
  (rightTensorCoproduct V X ((functor V).obj Y)).desc <|
    Cofan.mk _ fun x ↦ (leftTensorCoproduct V Y (𝟙_ V)).desc <|
      Cofan.mk _ fun y ↦ (λ_ (𝟙_ V)).hom ≫ ι V (X ⊗ Y) (x, y)

private theorem tensorHom_tensorComparisonInv (X Y : Type v) (x : X) (y : Y) :
    (ι V X x ⊗ₘ ι V Y y) ≫ tensorComparisonInv V X Y =
      (λ_ (𝟙_ V)).hom ≫ ι V (X ⊗ Y) (x, y) := by
  rw [tensorHom_def', Category.assoc]
  have hx := (rightTensorCoproduct V X ((functor V).obj Y)).fac
    (Cofan.mk _ fun x ↦ (leftTensorCoproduct V Y (𝟙_ V)).desc
      (Cofan.mk _ fun y ↦ (λ_ (𝟙_ V)).hom ≫ ι V (X ⊗ Y) (x, y))) ⟨x⟩
  change (ι V X x ▷ (functor V).obj Y) ≫ tensorComparisonInv V X Y =
    (leftTensorCoproduct V Y (𝟙_ V)).desc
      (Cofan.mk _ fun y ↦ (λ_ (𝟙_ V)).hom ≫ ι V (X ⊗ Y) (x, y)) at hx
  rw [hx]
  exact (leftTensorCoproduct V Y (𝟙_ V)).fac _ ⟨y⟩

private instance (X Y : Type v) : IsIso (δ (functor V) X Y) := by
  refine ⟨tensorComparisonInv V X Y, ?_, ?_⟩
  · apply Sigma.hom_ext
    rintro ⟨x, y⟩
    change ι V (X ⊗ Y) (x, y) ≫ (δ (functor V) X Y ≫ tensorComparisonInv V X Y) =
      ι V (X ⊗ Y) (x, y) ≫ 𝟙 _
    rw [ι_δ_assoc V X Y x y, tensorHom_tensorComparisonInv, Iso.inv_hom_id_assoc, Category.comp_id]
  · apply copowerTensor_hom_ext V X Y
    intro x y
    rw [← Category.assoc, tensorHom_tensorComparisonInv, Category.assoc,
      ι_δ, Iso.hom_inv_id_assoc, Category.comp_id]

/-- The unit and tensor comparison isomorphisms of the copower functor. -/
def coreMonoidal : (functor V).CoreMonoidal :=
  Functor.CoreMonoidal.ofOplaxMonoidal (functor V)

private theorem coreMonoidal_ε : (coreMonoidal V).εIso.hom = ι V _ PUnit.unit := by
  apply (cancel_mono (η (functor V))).1
  exact (Iso.inv_hom_id (asIso (η (functor V)))).trans (ι_η V _).symm

private theorem coreMonoidal_μ (X Y : Type v) (x : X) (y : Y) :
    (ι V X x ⊗ₘ ι V Y y) ≫ ((coreMonoidal V).μIso X Y).hom =
      (λ_ (𝟙_ V)).hom ≫ ι V (X ⊗ Y) (x, y) := by
  apply (cancel_mono (δ (functor V) X Y)).1
  change ((ι V X x ⊗ₘ ι V Y y) ≫ (asIso (δ (functor V) X Y)).inv) ≫
      (asIso (δ (functor V) X Y)).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, ι_δ V X Y x y, Iso.hom_inv_id_assoc]

end Oplax

variable [BraidedCategory V] [MonoidalClosed V]

/-- Copowers of the tensor unit give the colimit-preserving strong monoidal
functor from sets. -/
instance : (functor V).Monoidal := (coreMonoidal V).toMonoidal

theorem ε_eq : ε (functor V) = ι V _ PUnit.unit := coreMonoidal_ε V

@[reassoc (attr := simp)]
theorem tensorHom_μ (X Y : Type v) (x : X) (y : Y) :
    (ι V X x ⊗ₘ ι V Y y) ≫ μ (functor V) X Y =
      (λ_ (𝟙_ V)).hom ≫ ι V (X ⊗ Y) (x, y) :=
  coreMonoidal_μ V X Y x y

/-- A point of a type as a morphism from the cartesian tensor unit. -/
abbrev typePoint (X : Type v) (x : X) : 𝟙_ (Type v) ⟶ X :=
  ↾fun _ ↦ x

private def typePointCoproduct (X : Type v) :
    IsColimit (Cofan.mk X (typePoint X)) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ ↾fun x ↦ s.inj x PUnit.unit) ?_ ?_
  · intro s x
    ext p
    cases p
    rfl
  · intro s f hf
    ext x
    exact ConcreteCategory.congr_hom (hf x) PUnit.unit

section Uniqueness

variable (F : Type v ⥤ V) [F.Monoidal] [PreservesColimits F]

private def comparisonCofanIsColimit (X : Type v) :
    IsColimit (Cofan.mk (F.obj X) (fun x ↦ ε F ≫ F.map (typePoint X x))) := by
  let h := isColimitCofanMkObjOfIsColimit F (fun _ : X ↦ 𝟙_ (Type v)) (typePoint X)
    (typePointCoproduct X)
  let e : Discrete.functor (fun _ : X ↦ 𝟙_ V) ≅
      Discrete.functor (fun _ : X ↦ F.obj (𝟙_ (Type v))) :=
    Discrete.natIso (fun _ ↦ Functor.Monoidal.εIso F)
  change IsColimit ((Cocone.precompose e.hom).obj
    (Cofan.mk (F.obj X) (fun x ↦ F.map (typePoint X x))))
  exact (IsColimit.precomposeHomEquiv e _).symm h

/-- The canonical isomorphism from unit copowers to any
colimit-preserving strong monoidal functor on sets. Its summand maps are
the images of the original points, composed with the functor's unit. -/
def comparisonIso : functor V ≅ F :=
  NatIso.ofComponents (fun X ↦ by
    let m : (functor V).obj X ⟶ F.obj X := Sigma.desc (fun x ↦ ε F ≫ F.map (typePoint X x))
    let : IsIso m :=
      (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc _).1 ⟨comparisonCofanIsColimit V F X⟩
    exact asIso m)
    (fun {X Y} f ↦ by
      apply Sigma.hom_ext
      intro x
      erw [ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc, ← F.map_comp]
      rfl)

omit [BraidedCategory V] [MonoidalClosed V] in
@[reassoc (attr := simp)]
theorem ι_comparisonIso_hom_app (X : Type v) (x : X) :
    ι V X x ≫ (comparisonIso V F).hom.app X = ε F ≫ F.map (typePoint X x) :=
  Sigma.ι_comp_desc _ _

instance : NatTrans.IsMonoidal (comparisonIso V F).hom where
  unit := by
    rw [ε_eq]
    erw [ι_comparisonIso_hom_app V F (𝟙_ (Type v)) PUnit.unit]
    change ε F ≫ F.map (𝟙 (𝟙_ (Type v))) = ε F
    rw [F.map_id, Category.comp_id]
  tensor X Y := by
    apply copowerTensor_hom_ext V X Y
    intro x y
    rw [tensorHom_μ_assoc, ι_comparisonIso_hom_app, ← Category.assoc (ι V X x ⊗ₘ ι V Y y),
      tensorHom_comp_tensorHom, ι_comparisonIso_hom_app, ι_comparisonIso_hom_app,
      ← tensorHom_comp_tensorHom, Category.assoc, μ_natural F, ε_tensorHom_comp_μ_assoc,
      leftUnitor_naturality_assoc, ← F.map_comp]
    rfl

/-- Naturality on points and compatibility with the tensor unit determine
every monoidal transformation from the unit-copower functor. -/
theorem comparisonIso_hom_unique (α : functor V ⟶ F) [NatTrans.IsMonoidal α] :
    α = (comparisonIso V F).hom := by
  apply NatTrans.ext
  funext X
  apply Sigma.hom_ext
  intro x
  have h : ε (functor V) ≫ (functor V).map (typePoint X x) = ι V X x := by
    rw [ε_eq]
    exact ι_map V (typePoint X x) PUnit.unit
  change ι V X x ≫ α.app X = ι V X x ≫ (comparisonIso V F).hom.app X
  have hα : ε (functor V) ≫ α.app (𝟙_ (Type v)) = ε F := NatTrans.IsMonoidal.unit
  rw [ι_comparisonIso_hom_app, ← h, Category.assoc, α.naturality, ← Category.assoc, hα]

end Uniqueness

end

end UnitCopower
end HigherToposTheory
