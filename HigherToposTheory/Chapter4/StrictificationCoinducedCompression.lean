module

public import HigherToposTheory.Chapter4.StrictificationCoinducedCover
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Strict factorizations and compression for one-object indices

Compressing the coinduced action through an ambient factor gives a strict
factorization exactly when the compressed maps compose. A factorization
already made in the strict diagram category supplies a canonical section
whose compression recovers its action.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.StrictificationCoinducedCover

noncomputable section

universe v w

variable {M : Type} [Monoid M] {A : Type v} [Category.{w} A]
  [HasProducts.{0} A] [HasPullbacks A]

set_option hygiene false in
local notation "j" => SingleObj.star M

/-- The endomorphism obtained by applying the coinduced action between a
section and the identity coordinate. -/
def compressedMap {Y : SingleObj M ⥤ A} {B : A} {b : B ⟶ Y.obj j}
    (s : B ⟶ (relative Y j b).obj j) (g : j ⟶ j) : B ⟶ B :=
  s ≫ (relative Y j b).map g ≫ coordinate Y j b (𝟙 j)

/-- The compatibility needed to put a strict action on a chosen ambient
factor. The section lifts the original left leg, and compression preserves
composition. -/
structure Compression {X Y : SingleObj M ⥤ A} (η : X ⟶ Y) {B : A}
    {a : X.obj j ⟶ B} {b : B ⟶ Y.obj j} (fac : a ≫ b = η.app j) where
  sectionMap : B ⟶ (relative Y j b).obj j
  section_coordinate : sectionMap ≫ coordinate Y j b (𝟙 j) = 𝟙 B
  extends_left : a ≫ sectionMap = (lift η j a fac).app j
  map_comp : ∀ g h : j ⟶ j,
    compressedMap sectionMap (g ≫ h) = compressedMap sectionMap g ≫ compressedMap sectionMap h

namespace Compression

variable {X Y : SingleObj M ⥤ A} {η : X ⟶ Y} {B : A}
  {a : X.obj j ⟶ B} {b : B ⟶ Y.obj j} {fac : a ≫ b = η.app j}

private theorem coordinate_over_identity :
    coordinate Y j b (𝟙 j) ≫ b = (toTarget Y j b).app j := by
  simpa only [Y.map_id, Category.comp_id] using coordinate_over Y j b (𝟙 j)

@[reassoc]
theorem section_over (S : Compression η fac) :
    S.sectionMap ≫ (toTarget Y j b).app j = b := by
  rw [← coordinate_over_identity, ← Category.assoc, S.section_coordinate, Category.id_comp]

/-- The ambient middle object with its compressed strict action. -/
def middle (S : Compression η fac) : SingleObj M ⥤ A where
  obj _ := B
  map g := compressedMap S.sectionMap g
  map_id _ := by
    change compressedMap S.sectionMap (𝟙 j) = 𝟙 B
    rw [compressedMap, (relative Y j b).map_id j, Category.id_comp, S.section_coordinate]
  map_comp g h := S.map_comp g h

/-- The original left leg descends to the compressed diagram. -/
def left (S : Compression η fac) : X ⟶ S.middle :=
  SingleObj.natTrans a fun g ↦ by
    change X.map g ≫ a = a ≫ compressedMap S.sectionMap g
    calc
      _ = (lift η j a fac).app j ≫ coordinate Y j b g := (lift_coordinate η j a fac g).symm
      _ = _ := by
        simp only [compressedMap, ← S.extends_left, Category.assoc, map_coordinate, Category.comp_id]

/-- The original right leg is equivariant for the compressed action. -/
def right (S : Compression η fac) : S.middle ⟶ Y :=
  SingleObj.natTrans b fun g ↦ by
    change compressedMap S.sectionMap g ≫ b = b ≫ Y.map g
    rw [compressedMap, Category.assoc, Category.assoc, coordinate_over_identity,
      (toTarget Y j b).naturality, ← Category.assoc, S.section_over]

@[reassoc (attr := simp)]
theorem factorization (S : Compression η fac) : S.left ≫ S.right = η := by
  ext k
  have hk : k = j := Subsingleton.elim _ _
  subst k
  exact fac

variable [ModelCategory A]

/-- A compatible compression of a trivial-cofibration and trivial-fibration
factor of the comparison gives a strict bifibrant cover of the chosen target. -/
theorem bifibrantCover (S : Compression η fac) (hX : IsCofibrant (X.obj j))
    (hY : IsFibrant (Y.obj j)) (ha : trivialCofibrations A a) (hb : trivialFibrations A b) :
    ∀ k, (IsCofibrant (S.middle.obj k) ∧ IsFibrant (S.middle.obj k)) ∧
      trivialCofibrations A (S.left.app k) ∧ trivialFibrations A (S.right.app k) := by
  intro k
  have hk : k = j := Subsingleton.elim _ _
  subst k
  have hC : cofibrations A (initial.to B) := by
    rw [initial.hom_ext (initial.to B) (initial.to (X.obj j) ≫ a)]
    exact (cofibrations A).comp_mem _ _ ((cofibration_iff _).1 hX) ha.1
  have hF : fibrations A (terminal.from B) := by
    rw [terminal.hom_ext (terminal.from B) (b ≫ terminal.from (Y.obj j))]
    exact (fibrations A).comp_mem _ _ hb.1 ((fibration_iff _).1 hY)
  exact ⟨⟨(cofibration_iff _).2 hC, (fibration_iff _).2 hF⟩, ha, hb⟩

end Compression

section FromFactorization

variable {X K Y : SingleObj M ⥤ A} (i : X ⟶ K) (p : K ⟶ Y)

/-- The map from the middle diagram to the relative coinduction of its
component sends a value to its orbit tuple. -/
def factorToCoinduction : K ⟶ relative Y j (p.app j) :=
  lift p j (𝟙 (K.obj j)) (Category.id_comp _)

@[reassoc]
theorem factorToCoinduction_coordinate {k : SingleObj M} (g : k ⟶ j) :
    (factorToCoinduction p).app k ≫ coordinate Y j (p.app j) g = K.map g := by
  simp only [factorToCoinduction, lift_coordinate, Category.comp_id]

theorem factorToCoinduction_compressedMap (g : j ⟶ j) :
    compressedMap ((factorToCoinduction p).app j) g = K.map g := by
  rw [compressedMap, map_coordinate, Category.comp_id, factorToCoinduction_coordinate]

/-- A strict factorization supplies the compatible compression of its
actual component factorization. -/
def compressionOfFactorization :
    Compression (i ≫ p) (a := i.app j) (b := p.app j) rfl where
  sectionMap := (factorToCoinduction p).app j
  section_coordinate := (factorToCoinduction_coordinate p (𝟙 j)).trans (K.map_id j)
  extends_left := by
    apply StrictificationCoinducedCover.hom_ext Y j (p.app j)
    · rw [Category.assoc, ← NatTrans.comp_app, factorToCoinduction, lift_toTarget]
      exact (NatTrans.congr_app (lift_toTarget (i ≫ p) j (i.app j) rfl) j).symm
    · intro g
      rw [Category.assoc, factorToCoinduction_coordinate, lift_coordinate, i.naturality]
  map_comp g h := by
    simp only [factorToCoinduction_compressedMap, K.map_comp]

/-- Recovering the strict action from the canonical section gives the
original action on the middle component. -/
theorem compressionOfFactorization_map (g : j ⟶ j) :
    (compressionOfFactorization i p).middle.map g = K.map g :=
  factorToCoinduction_compressedMap p g

end FromFactorization

end

end HigherToposTheory.StrictificationCoinducedCover
