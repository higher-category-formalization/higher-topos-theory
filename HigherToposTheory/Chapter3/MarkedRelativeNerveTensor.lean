module

import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import HigherToposTheory.Chapter3.MarkedMappingSpaces

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeNerve

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {C : Type u} [SmallCategory C]

local notation "L" => markedLeftAdjointFunctor (C := C)

def tensorOver {S : SSet.{u}} (K : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    MarkedSSetOver S :=
  Over.mk (snd K X.left ≫ X.hom)

def tensorOverMap {S : SSet.{u}} {K K' : MarkedSSet.{u}} {X X' : MarkedSSetOver S}
    (a : K ⟶ K') (f : X ⟶ X') : tensorOver K X ⟶ tensorOver K' X' :=
  Over.homMk (a ⊗ₘ f.left) (by
    change (a ⊗ₘ f.left) ≫ snd K' X'.left ≫ X'.hom = snd K X.left ≫ X.hom
    rw [tensorHom_snd_assoc, Over.w])

private def valueToInput (X : MarkedSSetOver (nerve C)) (c : C) :
    ((L).obj X).obj c ⟶ X.left :=
  comapHom _ _

private def valueToIndex (X : MarkedSSetOver (nerve C)) (c : C) :
    ((L).obj X).obj c ⟶ sharp.obj (nerve (Over c)) :=
  (sharpHomEquiv _ _).symm (leftAdjointValueToOverNerve ((forgetOver _).obj X) c)

private theorem valuePullback (X : MarkedSSetOver (nerve C)) (c : C) :
    IsPullback (valueToInput X c) (valueToIndex X c) X.hom
      (sharp.map (nerveMap (Over.forget c))) := by
  apply MarkedSSet.isPullback_of_marked_iff (isPullback_leftAdjointValue ((forgetOver _).obj X) c)
  intro e
  exact ⟨fun h ↦ ⟨h, mem_sharp_marked _ _⟩, And.left⟩

private theorem isPullback_tensorLeft
    {D : Type*} [Category D] [CartesianMonoidalCategory D]
    {P X Y Z : D} {i : P ⟶ X} {j : P ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}
    (h : IsPullback i j p q) (K : D) :
    IsPullback ((𝟙 K) ⊗ₘ i) (snd K P ≫ j) (snd K X ≫ p) q := by
  let t : IsTerminal (𝟙_ D) := isTerminalTensorUnit
  have hP : IsPullback (fst K P) (snd K P) (t.from K) (t.from P) :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct K P) t
  have hX : IsPullback (fst K X) (snd K X) (t.from K) (t.from X) :=
    IsPullback.of_is_product' (tensorProductIsBinaryProduct K X) t
  have ht : i ≫ t.from X = t.from P := t.hom_ext _ _
  have hOuter : IsPullback ((𝟙 K ⊗ₘ i) ≫ fst K X) (snd K P)
      (t.from K) (i ≫ t.from X) := by
    rw [tensorHom_fst, Category.comp_id, ht]
    exact hP
  exact (hOuter.of_right (tensorHom_snd (𝟙 K) i) hX).paste_vert h

/-- The original marked left adjoint commutes pointwise with the tensor
by any fixed marked simplicial set. -/
def markedLeftAdjointTensorIso (K : MarkedSSet.{u}) (X : MarkedSSetOver (nerve C)) (c : C) :
    ((L).obj (tensorOver K X)).obj c ≅ K ⊗ ((L).obj X).obj c :=
  (valuePullback (tensorOver K X) c).isoIsPullback _ _ (isPullback_tensorLeft (valuePullback X c) K)

@[reassoc]
private theorem markedLeftAdjointTensorIso_hom_fst
    (K : MarkedSSet.{u}) (X : MarkedSSetOver (nerve C)) (c : C) :
    (markedLeftAdjointTensorIso K X c).hom ≫ (𝟙 K ⊗ₘ valueToInput X c) =
      valueToInput (tensorOver K X) c :=
  (valuePullback (tensorOver K X) c).isoIsPullback_hom_fst _ _ (isPullback_tensorLeft (valuePullback X c) K)

@[reassoc]
private theorem markedLeftAdjointTensorIso_hom_snd
    (K : MarkedSSet.{u}) (X : MarkedSSetOver (nerve C)) (c : C) :
    (markedLeftAdjointTensorIso K X c).hom ≫ snd K (((L).obj X).obj c) ≫ valueToIndex X c =
      valueToIndex (tensorOver K X) c :=
  (valuePullback (tensorOver K X) c).isoIsPullback_hom_snd _ _ (isPullback_tensorLeft (valuePullback X c) K)

@[reassoc]
private theorem valueToInput_naturality {X X' : MarkedSSetOver (nerve C)}
    (f : X ⟶ X') (c : C) :
    ((L).map f).app c ≫ valueToInput X' c = valueToInput X c ≫ f.left :=
  MarkedSSet.hom_ext rfl

@[reassoc]
private theorem valueToIndex_naturality {X X' : MarkedSSetOver (nerve C)}
    (f : X ⟶ X') (c : C) :
    ((L).map f).app c ≫ valueToIndex X' c = valueToIndex X c :=
  MarkedSSet.hom_ext rfl

theorem markedLeftAdjointTensorIso_naturality
    {K K' : MarkedSSet.{u}} {X X' : MarkedSSetOver (nerve C)}
    (a : K ⟶ K') (f : X ⟶ X') (c : C) :
    ((L).map (tensorOverMap a f)).app c ≫ (markedLeftAdjointTensorIso K' X' c).hom =
      (markedLeftAdjointTensorIso K X c).hom ≫ (a ⊗ₘ ((L).map f).app c) := by
  apply (isPullback_tensorLeft (valuePullback X' c) K').hom_ext
  · rw [Category.assoc, markedLeftAdjointTensorIso_hom_fst, valueToInput_naturality]
    rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, valueToInput_naturality]
    change valueToInput (tensorOver K X) c ≫ (a ⊗ₘ f.left) =
      (markedLeftAdjointTensorIso K X c).hom ≫ (a ⊗ₘ (valueToInput X c ≫ f.left))
    rw [← Category.id_comp a, ← tensorHom_comp_tensorHom, markedLeftAdjointTensorIso_hom_fst_assoc]
    rw [Category.id_comp]
  · rw [Category.assoc, markedLeftAdjointTensorIso_hom_snd, valueToIndex_naturality,
      Category.assoc, tensorHom_snd_assoc, valueToIndex_naturality, markedLeftAdjointTensorIso_hom_snd]

end

end HigherToposTheory.RelativeNerve
