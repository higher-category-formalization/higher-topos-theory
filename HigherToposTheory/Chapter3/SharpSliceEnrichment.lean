module

public import HigherToposTheory.Chapter3.MarkedMappingComposition
public import HigherToposTheory.Chapter3.MarkedMappingFunctoriality
public import HigherToposTheory.Chapter3.MarkedMappingCoreCriterion
public import HigherToposTheory.Chapter3.SharpRightAnodyne
public import Mathlib.CategoryTheory.Enriched.Basic
import HigherToposTheory.Chapter3.AmbientMarkedEvaluation

/-!
# Sharp enrichment of marked simplicial sets over a base

The marked family composition over `S` transports through the monoidal marked core,
as for the ambient marked enrichment. The induced zero-simplex category has
the original slice homs and composition.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

variable {S : SSet.{u}}

set_option backward.isDefEq.respectTransparency false

private abbrev markedFamily (X Y : MarkedSSetOver S) {P : MarkedSSet.{u}}
    (a : P ⟶ markedMapOver X Y) : X.left ⊗ P ⟶ Y.left :=
  (markedMapOverEquiv X Y P a).1

private theorem markedFamily_parameter (X Y : MarkedSSetOver S) {P Q : MarkedSSet.{u}}
    (p : P ⟶ Q) (a : Q ⟶ markedMapOver X Y) :
    markedFamily X Y (p ≫ a) = X.left ◁ p ≫ markedFamily X Y a :=
  markedMapOverEquiv_comp X Y p a

private theorem markedFamily_comp (X Y Z : MarkedSSetOver S) {P : MarkedSSet.{u}}
    (a : P ⟶ markedMapOver X Y) (b : P ⟶ markedMapOver Y Z) :
    markedFamily X Z (lift a b ≫ markedMapOverComp X Y Z) =
      lift (markedFamily X Y a) (snd X.left P) ≫ markedFamily Y Z b :=
  markedMapOverEquiv_comp_families X Y Z a b

private theorem markedFamily_injective (X Y : MarkedSSetOver S) (P : MarkedSSet.{u}) :
    Function.Injective (markedFamily X Y (P := P)) :=
  fun _ _ h ↦ (markedMapOverEquiv X Y P).injective (Subtype.ext h)

private def markedConstant {X Y : MarkedSSetOver S} (f : X ⟶ Y) (P : MarkedSSet.{u}) :
    P ⟶ markedMapOver X Y :=
  (markedMapOverEquiv X Y P).symm ⟨fst _ _ ≫ f.left, by simp [Over.w f]⟩

private theorem markedFamily_constant {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (P : MarkedSSet.{u}) :
    markedFamily X Y (markedConstant f P) = fst _ _ ≫ f.left :=
  congrArg Subtype.val (Equiv.apply_symm_apply (markedMapOverEquiv X Y P) _)

private theorem markedConstant_parameter {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    {P Q : MarkedSSet.{u}} (p : P ⟶ Q) :
    p ≫ markedConstant f Q = markedConstant f P := by
  apply markedFamily_injective
  rw [markedFamily_parameter, markedFamily_constant, markedFamily_constant,
    whiskerLeft_fst_assoc]

private theorem leftUnit_pair {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B : C} (f : 𝟙_ C ⟶ A) :
    (λ_ B).inv ≫ f ▷ B = lift ((isTerminalTensorUnit.from B) ≫ f) (𝟙 B) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, whiskerRight_fst]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (isTerminalTensorUnit.hom_ext _ _))
  · simp

private theorem rightUnit_pair {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B : C} (g : 𝟙_ C ⟶ B) :
    (ρ_ A).inv ≫ A ◁ g = lift (𝟙 A) ((isTerminalTensorUnit.from A) ≫ g) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [lift_snd, Category.assoc, whiskerLeft_snd]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (isTerminalTensorUnit.hom_ext _ _))

private local instance markedSliceEnrichment (S : SSet.{u}) : EnrichedCategory MarkedSSet.{u} (MarkedSSetOver S) where
  Hom := markedMapOver
  id X := markedConstant (𝟙 X) _
  comp := markedMapOverComp
  id_comp X Y := by
    rw [← Category.assoc, leftUnit_pair, markedConstant_parameter]
    apply markedFamily_injective
    rw [markedFamily_comp, markedFamily_constant, Over.id_left, Category.comp_id,
      lift_fst_snd, Category.id_comp]
  comp_id X Y := by
    rw [← Category.assoc, rightUnit_pair, markedConstant_parameter]
    apply markedFamily_injective
    rw [markedFamily_comp, markedFamily_constant, Over.id_left, Category.comp_id,
      lift_fst]
  assoc W X Y Z := by
    let A := markedMapOver W X
    let B := markedMapOver X Y
    let C := markedMapOver Y Z
    let P := A ⊗ (B ⊗ C)
    let a : P ⟶ A := fst _ _
    let b : P ⟶ B := snd _ _ ≫ fst _ _
    let c : P ⟶ C := snd _ _ ≫ snd _ _
    have hl : (α_ A B C).inv ≫ markedMapOverComp W X Y ▷ C =
        lift (lift a b ≫ markedMapOverComp W X Y) c := by
      have h : (α_ A B C).inv = lift (lift a b) c := by
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext <;> simp [a, b, Category.assoc]
        · simp [c]
      rw [h, lift_whiskerRight]
    have hr : A ◁ markedMapOverComp X Y Z =
        lift a (lift b c ≫ markedMapOverComp X Y Z) := by
      rw [show A ◁ markedMapOverComp X Y Z =
          lift (fst A (B ⊗ C)) (snd A (B ⊗ C)) ≫ A ◁ markedMapOverComp X Y Z by
          rw [lift_fst_snd, Category.id_comp], lift_whiskerLeft, show lift b c = snd A (B ⊗ C) by
        apply CartesianMonoidalCategory.hom_ext <;> simp [b, c]]
    rw [← Category.assoc, hl, hr]
    apply markedFamily_injective
    simp only [markedFamily_comp, ← Category.assoc]
    rw [comp_lift, lift_snd]

private abbrev coreSlice (S : SSet.{u}) :=
  TransportEnrichment markedCoreFunctor.{u} (MarkedSSetOver S)

/-- Composition on the actual sharp mapping spaces, obtained by taking marked cores
of the marked composition over the original base. -/
def sharpMapOverComp (X Y Z : MarkedSSetOver S) :
    (sharpMapOver X Y : SSet.{u}) ⊗ (sharpMapOver Y Z : SSet.{u}) ⟶ sharpMapOver X Z :=
  eComp SSet.{u} (show coreSlice S from X) (show coreSlice S from Y) (show coreSlice S from Z)

/-- The sharp identity is the marked core of the constant identity family. -/
def sharpMapOverId (X : MarkedSSetOver S) :
    𝟙_ SSet.{u} ⟶ (sharpMapOver X X : SSet.{u}) :=
  eId SSet.{u} (show coreSlice S from X)

private abbrev coreTranspose {P : SSet.{u}} {M : MarkedSSet.{u}}
    (a : P ⟶ (markedCore M : SSet.{u})) : sharp.obj P ⟶ M :=
  (sharpHomEquivMarkedCore P M).symm a

private theorem coreTranspose_comp {P Q : SSet.{u}} {M : MarkedSSet.{u}}
    (p : P ⟶ Q) (a : Q ⟶ (markedCore M : SSet.{u})) :
    coreTranspose (p ≫ a) = sharp.map p ≫ coreTranspose a := by
  apply MarkedSSet.hom_ext
  exact Category.assoc _ _ _

private theorem coreTranspose_map {P : SSet.{u}} {M N : MarkedSSet.{u}}
    (a : P ⟶ (markedCore M : SSet.{u})) (f : M ⟶ N) :
    coreTranspose (a ≫ markedCoreMap f) = coreTranspose a ≫ f := by
  apply MarkedSSet.hom_ext
  change (a ≫ markedCoreMap f) ≫ (markedCore N).ι = (a ≫ (markedCore M).ι) ≫ f.hom
  rw [Category.assoc, markedCoreMap_ι, Category.assoc]

private theorem coreTranspose_pair {P : SSet.{u}} {M N : MarkedSSet.{u}}
    (a : P ⟶ (markedCore M : SSet.{u})) (b : P ⟶ (markedCore N : SSet.{u})) :
    coreTranspose (lift a b ≫ Functor.LaxMonoidal.μ markedCoreFunctor M N) =
      lift (coreTranspose a) (coreTranspose b) := by
  apply CartesianMonoidalCategory.hom_ext
  · have h := coreTranspose_map (lift a b ≫ Functor.LaxMonoidal.μ markedCoreFunctor M N) (fst M N)
    rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst] at h
    exact h.symm.trans (lift_fst _ _).symm
  · have h := coreTranspose_map (lift a b ≫ Functor.LaxMonoidal.μ markedCoreFunctor M N) (snd M N)
    rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd] at h
    exact h.symm.trans (lift_snd _ _).symm

private theorem coreTranspose_sharpComp {P : SSet.{u}} (X Y Z : MarkedSSetOver S)
    (a : P ⟶ (sharpMapOver X Y : SSet.{u})) (b : P ⟶ (sharpMapOver Y Z : SSet.{u})) :
    coreTranspose (lift a b ≫ sharpMapOverComp X Y Z) =
      lift (coreTranspose a) (coreTranspose b) ≫ markedMapOverComp X Y Z := by
  change coreTranspose (lift a b ≫ Functor.LaxMonoidal.μ markedCoreFunctor _ _ ≫
    markedCoreMap (markedMapOverComp X Y Z)) = _
  rw [← Category.assoc, coreTranspose_map, coreTranspose_pair]

/-- With a common simplicial parameter, sharp composition evaluates the first
family and applies the second family with that same parameter. -/
theorem sharpMapOverEquiv_comp_families {P : SSet.{u}} (X Y Z : MarkedSSetOver S)
    (a : P ⟶ (sharpMapOver X Y : SSet.{u})) (b : P ⟶ (sharpMapOver Y Z : SSet.{u})) :
    (sharpMapOverEquiv P X Z (lift a b ≫ sharpMapOverComp X Y Z)).1 =
      lift (fst (sharp.obj P) X.left) (sharpMapOverEquiv P X Y a).1 ≫
        (sharpMapOverEquiv P Y Z b).1 := by
  change (β_ (sharp.obj P) X.left).hom ≫ markedFamily X Z (coreTranspose
      (lift a b ≫ sharpMapOverComp X Y Z)) = _
  rw [coreTranspose_sharpComp, markedFamily_comp, ← Category.assoc, comp_lift]
  change lift ((β_ _ _).hom ≫ markedFamily X Y (coreTranspose a))
    ((β_ _ _).hom ≫ snd _ _) ≫ markedFamily Y Z (coreTranspose b) =
    lift (fst _ _) ((β_ _ _).hom ≫ markedFamily X Y (coreTranspose a)) ≫
      (β_ _ _).hom ≫ markedFamily Y Z (coreTranspose b)
  rw [braiding_hom_snd, ← Category.assoc]
  congr 1

private def markedConstantEquiv (X Y : MarkedSSetOver S) (P : MarkedSSet.{u}) (t : Limits.IsTerminal P) :
    (X ⟶ Y) ≃ (P ⟶ markedMapOver X Y) where
  toFun f := markedConstant f P
  invFun a := Over.homMk (lift (𝟙 X.left) (t.from X.left) ≫ markedFamily X Y a) (by
    rw [Category.assoc, (markedMapOverEquiv X Y P a).2, lift_fst_assoc, Category.id_comp])
  left_inv f := Over.OverMorphism.ext (by
    change lift (𝟙 X.left) (t.from X.left) ≫ markedFamily X Y (markedConstant f P) = f.left
    rw [markedFamily_constant, lift_fst_assoc, Category.id_comp])
  right_inv a := by
    apply markedFamily_injective
    rw [markedFamily_constant]
    change fst X.left P ≫ lift (𝟙 X.left) (t.from X.left) ≫ markedFamily X Y a = _
    rw [comp_lift_assoc, Category.comp_id, t.hom_ext (fst X.left P ≫ t.from X.left) (snd _ _),
      lift_fst_snd, Category.id_comp]

private def sharpMarkedUnitTerminal : Limits.IsTerminal (sharp.obj (𝟙_ SSet.{u})) :=
  (isTerminalTensorUnit (C := SSet.{u})).isTerminalObj sharp

/-- The ordinary maps in the original slice are the zero simplices of the sharp homs. -/
def sharpMapOverUnitEquiv (X Y : MarkedSSetOver S) :
    (X ⟶ Y) ≃ (𝟙_ SSet.{u} ⟶ (sharpMapOver X Y : SSet.{u})) :=
  (markedConstantEquiv X Y _ sharpMarkedUnitTerminal).trans (sharpHomEquivMarkedCore _ _)

private theorem coreTranspose_unitEquiv {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    coreTranspose (sharpMapOverUnitEquiv X Y f) = markedConstant f _ :=
  Equiv.symm_apply_apply (sharpHomEquivMarkedCore _ _) _

private theorem coreTranspose_sharpId (X : MarkedSSetOver S) :
    coreTranspose (sharpMapOverId X) =
      markedConstant (𝟙 X) (sharp.obj (𝟙_ SSet.{u})) := by
  change coreTranspose (Functor.LaxMonoidal.ε markedCoreFunctor ≫
    markedCoreMap (markedConstant (𝟙 X) (𝟙_ MarkedSSet.{u}))) = _
  rw [coreTranspose_map, markedConstant_parameter]

private theorem unit_tensor_pair {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {A B : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) :
    (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) = lift a b := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst,
      isTerminalTensorUnit.hom_ext ((λ_ (𝟙_ C)).inv ≫ fst _ _) (𝟙 _), Category.id_comp]
  · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd,
      leftUnitor_inv_snd, Category.id_comp]

private theorem sharp_id_comp (X Y : MarkedSSetOver S) :
    (λ_ (sharpMapOver X Y : SSet.{u})).inv ≫ sharpMapOverId X ▷ _ ≫
      sharpMapOverComp X X Y = 𝟙 _ :=
  e_id_comp SSet.{u} (show coreSlice S from X) (show coreSlice S from Y)

private theorem sharp_comp_id (X Y : MarkedSSetOver S) :
    (ρ_ (sharpMapOver X Y : SSet.{u})).inv ≫ _ ◁ sharpMapOverId Y ≫
      sharpMapOverComp X Y Y = 𝟙 _ :=
  e_comp_id SSet.{u} (show coreSlice S from X) (show coreSlice S from Y)

private theorem sharp_assoc (W X Y Z : MarkedSSetOver S) :
    (α_ (sharpMapOver W X : SSet.{u}) (sharpMapOver X Y : SSet.{u})
      (sharpMapOver Y Z : SSet.{u})).inv ≫
        sharpMapOverComp W X Y ▷ (sharpMapOver Y Z : SSet.{u}) ≫ sharpMapOverComp W Y Z =
      (sharpMapOver W X : SSet.{u}) ◁ sharpMapOverComp X Y Z ≫ sharpMapOverComp W X Z :=
  e_assoc SSet.{u} (show coreSlice S from W) (show coreSlice S from X)
    (show coreSlice S from Y) (show coreSlice S from Z)

/-- The zero-simplex comparison sends the original slice identity to the sharp unit. -/
theorem sharpMapOverUnitEquiv_id (X : MarkedSSetOver S) :
    sharpMapOverUnitEquiv X X (𝟙 X) = sharpMapOverId X := by
  apply (sharpHomEquivMarkedCore (𝟙_ SSet.{u}) (markedMapOver X X)).symm.injective
  exact (coreTranspose_unitEquiv (𝟙 X)).trans (coreTranspose_sharpId X).symm

private theorem markedConstant_comp {X Y Z : MarkedSSetOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P : MarkedSSet.{u}) :
    lift (markedConstant f P) (markedConstant g P) ≫ markedMapOverComp X Y Z =
      markedConstant (f ≫ g) P := by
  apply markedFamily_injective X Z P
  rw [markedFamily_comp, markedFamily_constant f, markedFamily_constant g,
    markedFamily_constant (f ≫ g), lift_fst_assoc, Over.comp_left, Category.assoc]

/-- The zero-simplex comparison preserves the original ordinary slice composition. -/
theorem sharpMapOverUnitEquiv_comp {X Y Z : MarkedSSetOver S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sharpMapOverUnitEquiv X Z (f ≫ g) =
      (λ_ (𝟙_ SSet.{u})).inv ≫ (sharpMapOverUnitEquiv X Y f ⊗ₘ sharpMapOverUnitEquiv Y Z g) ≫
        sharpMapOverComp X Y Z := by
  let P := sharp.obj (𝟙_ SSet.{u})
  let a := sharpMapOverUnitEquiv X Y f
  let b := sharpMapOverUnitEquiv Y Z g
  have h : coreTranspose (lift a b ≫ sharpMapOverComp X Y Z) =
      markedConstant (f ≫ g) P :=
    (coreTranspose_sharpComp X Y Z a b).trans
      ((congrArg₂ (fun l r ↦ lift l r ≫ markedMapOverComp X Y Z)
        (coreTranspose_unitEquiv f) (coreTranspose_unitEquiv g)).trans
          (markedConstant_comp f g P))
  have h' : sharpMapOverUnitEquiv X Z (f ≫ g) = lift a b ≫ sharpMapOverComp X Y Z :=
    (sharpHomEquivMarkedCore (𝟙_ SSet.{u}) (markedMapOver X Z)).symm.injective
      ((coreTranspose_unitEquiv (f ≫ g)).trans h.symm)
  exact h'.trans ((congrArg (· ≫ sharpMapOverComp X Y Z) (unit_tensor_pair a b).symm).trans
    (Category.assoc _ _ _))

/-- The sharp enrichment obtained from marked family composition over the base. -/
instance sharpSliceEnrichment (S : SSet.{u}) :
    EnrichedCategory SSet.{u} (MarkedSSetOver S) where
  Hom X Y := sharpMapOver X Y
  id := sharpMapOverId
  comp := sharpMapOverComp
  id_comp X Y := by exact sharp_id_comp X Y
  comp_id X Y := by exact sharp_comp_id X Y
  assoc W X Y Z := by exact sharp_assoc W X Y Z

/-- Associativity of sharp composition evaluated with a common parameter. -/
theorem sharpMapOverComp_assoc_families {P : SSet.{u}} (W X Y Z : MarkedSSetOver S)
    (a : P ⟶ (sharpMapOver W X : SSet.{u})) (b : P ⟶ (sharpMapOver X Y : SSet.{u}))
    (c : P ⟶ (sharpMapOver Y Z : SSet.{u})) :
    lift (lift a b ≫ sharpMapOverComp W X Y) c ≫ sharpMapOverComp W Y Z =
      lift a (lift b c ≫ sharpMapOverComp X Y Z) ≫ sharpMapOverComp W X Z := by
  apply (sharpHomEquivMarkedCore P (markedMapOver W Z)).symm.injective
  change coreTranspose _ = coreTranspose _
  rw [coreTranspose_sharpComp, coreTranspose_sharpComp, coreTranspose_sharpComp,
    coreTranspose_sharpComp]
  apply markedFamily_injective
  simp only [markedFamily_comp, ← Category.assoc]
  rw [comp_lift, lift_snd]

/-- Postcomposition on sharp mapping spaces is the marked core of slice postcomposition. -/
abbrev sharpMapOverPostcomp (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S} (g : Y ⟶ Z) :
    (sharpMapOver X Y : SSet.{u}) ⟶ sharpMapOver X Z :=
  markedCoreMap (markedMapOverPostcomp X g)

/-- Postcomposition of a sharp family is postcomposition of its marked evaluation. -/
theorem sharpMapOverEquiv_comp_postcomp {P : SSet.{u}} (X : MarkedSSetOver S)
    {Y Z : MarkedSSetOver S} (g : Y ⟶ Z) (a : P ⟶ (sharpMapOver X Y : SSet.{u})) :
    (sharpMapOverEquiv P X Z (a ≫ sharpMapOverPostcomp X g)).1 =
      (sharpMapOverEquiv P X Y a).1 ≫ g.left := by
  change (β_ _ _).hom ≫ markedFamily X Z (coreTranspose
    (a ≫ markedCoreMap (markedMapOverPostcomp X g))) = _
  rw [coreTranspose_map]
  exact (congrArg ((β_ _ _).hom ≫ ·) (markedMapOverEquiv_comp_postcomp X g
    (coreTranspose a))).trans (Category.assoc _ _ _).symm

/-- The action of ordinary postcomposition in the enrichment agrees with
the actual postcomposition of marked families over the base. -/
theorem sharpSliceEnrichment_whiskerLeft (X : MarkedSSetOver S) {Y Z : MarkedSSetOver S}
    (g : Y ⟶ Z) :
    (ρ_ (sharpMapOver X Y : SSet.{u})).inv ≫
        (sharpMapOver X Y : SSet.{u}) ◁ sharpMapOverUnitEquiv Y Z g ≫ sharpMapOverComp X Y Z =
      sharpMapOverPostcomp X g := by
  rw [← Category.assoc, rightUnit_pair]
  apply (sharpHomEquivMarkedCore _ (markedMapOver X Z)).symm.injective
  have h : sharpMapOverPostcomp X g = 𝟙 _ ≫ markedCoreMap (markedMapOverPostcomp X g) :=
    (Category.id_comp _).symm
  rw [h]
  change coreTranspose _ = coreTranspose (𝟙 _ ≫ markedCoreMap (markedMapOverPostcomp X g))
  rw [coreTranspose_sharpComp, coreTranspose_comp, coreTranspose_unitEquiv, markedConstant_parameter,
    coreTranspose_map]
  apply markedFamily_injective
  rw [markedFamily_comp, markedFamily_constant, lift_fst_assoc]
  exact (markedMapOverEquiv_comp_postcomp X g (coreTranspose (𝟙 _))).symm

/-- The action of ordinary precomposition in the enrichment agrees with
the existing restriction map of marked families over the base. -/
theorem sharpSliceEnrichment_whiskerRight {X Y : MarkedSSetOver S} (f : X ⟶ Y)
    (Z : MarkedSSetOver S) :
    (λ_ (sharpMapOver Y Z : SSet.{u})).inv ≫
        sharpMapOverUnitEquiv X Y f ▷ (sharpMapOver Y Z : SSet.{u}) ≫ sharpMapOverComp X Y Z =
      sharpMapOverPrecomp f Z := by
  rw [← Category.assoc, leftUnit_pair]
  apply (sharpHomEquivMarkedCore _ (markedMapOver X Z)).symm.injective
  rw [sharpMapOverPrecomp_eq_markedCoreMap]
  conv_rhs => rw [← Category.id_comp (markedCoreMap (markedMapOverPrecomp f Z))]
  change coreTranspose _ = coreTranspose (𝟙 _ ≫ markedCoreMap (markedMapOverPrecomp f Z))
  rw [coreTranspose_sharpComp, coreTranspose_comp, coreTranspose_unitEquiv, markedConstant_parameter,
    coreTranspose_map]
  apply markedFamily_injective
  rw [markedFamily_comp, markedFamily_constant,
    show lift (fst X.left _ ≫ f.left) (snd X.left _) = f.left ▷ _ by
      apply CartesianMonoidalCategory.hom_ext <;> simp]
  exact (markedMapOverEquiv_comp_precomp f Z (coreTranspose (𝟙 _))).symm

end

end HigherToposTheory.MarkedSSet
