module

public import HigherToposTheory.Chapter1.EnrichedRightKanHomTest
public import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Opposite enriched diagrams and the legs of a represented cocone

For the dual conical clause of [HTT Remark A.3.3.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=895)
(April 2017, printed pp. 877–878), the contravariant
representable must act on each original leg by **precomposition**. The
morphism of opposite enriched diagrams is constructed from the given
transformation, not from separately chosen underlying arrows.
-/

@[expose] public section

open CategoryTheory Category MonoidalCategory BraidedCategory Opposite

universe u v c a h

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  {C : Type c} [EnrichedCategory V C] {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

/-- The opposite of an enriched functor, retaining each original hom map. -/
def oppositeEnrichedDiagram (F : EnrichedFunctorCategory V C A) : EnrichedFunctorCategory V Cᵒᵖ Aᵒᵖ :=
  of { obj := fun x ↦ op (F.toEnrichedFunctor.obj x.unop)
       map := fun x y ↦ F.toEnrichedFunctor.map y.unop x.unop
       map_id := fun x ↦ F.toEnrichedFunctor.map_id x.unop
       map_comp := fun x y z ↦ by
         rw [eComp_op_eq, Category.assoc, F.toEnrichedFunctor.map_comp, tensorHom_eComp_op_eq]
         rfl }

/-- Whiskering on the left in the opposite category is whiskering on the right
by the original underlying arrow. -/
theorem whiskerLeft_opposite {X Y : A} (g : X ⟶ Y) (a : A) :
    eHomWhiskerLeft V (op a) g.op = eHomWhiskerRight V g a := by
  change (ρ_ _).inv ≫ _ ◁ eHomEquiv V g ≫ eComp V (op a) (op Y) (op X) = _
  rw [eComp_op_eq]
  change (ρ_ (Y ⟶[V] a)).inv ≫ (Y ⟶[V] a) ◁ eHomEquiv V g ≫ (β_ _ _).hom ≫ eComp V X Y a = _
  rw [braiding_naturality_right_assoc]
  simp [eHomWhiskerRight]

theorem whiskerRight_opposite {X Y : A} (g : X ⟶ Y) (a : A) :
    eHomWhiskerRight V g.op (op a) = eHomWhiskerLeft V a g := by
  change (λ_ _).inv ≫ eHomEquiv V g ▷ _ ≫ eComp V (op Y) (op X) (op a) = _
  rw [eComp_op_eq]
  change (λ_ (a ⟶[V] X)).inv ≫ eHomEquiv V g ▷ (a ⟶[V] X) ≫ (β_ _ _).hom ≫ eComp V a X Y = _
  rw [braiding_naturality_left_assoc]
  simp [eHomWhiskerLeft]

/-- Turn the actual enriched transformation around; the direction changes together
with both enriched indexing and coefficient categories. -/
def oppositeEnrichedDiagramMap {P Q : EnrichedFunctorCategory V C A} (f : P ⟶ Q) :
    oppositeEnrichedDiagram Q ⟶ oppositeEnrichedDiagram P :=
  homOfOrdinaryComponents (V := V) (C := Cᵒᵖ) (A := Aᵒᵖ) (F := oppositeEnrichedDiagram Q) (G := oppositeEnrichedDiagram P) (fun x ↦ (component f x.unop).op) (by
    intro x y
    change Q.toEnrichedFunctor.map y.unop x.unop ≫ eHomWhiskerLeft V (op (Q.toEnrichedFunctor.obj x.unop)) (component f y.unop).op =
      P.toEnrichedFunctor.map y.unop x.unop ≫ eHomWhiskerRight V (component f x.unop).op (op (P.toEnrichedFunctor.obj y.unop))
    rw [whiskerLeft_opposite, whiskerRight_opposite]
    exact (component_naturality f y.unop x.unop).symm)

@[simp]
theorem component_oppositeEnrichedDiagramMap {P Q : EnrichedFunctorCategory V C A}
    (f : P ⟶ Q) (x : Cᵒᵖ) :
    component (oppositeEnrichedDiagramMap f) x = (component f x.unop).op := by
  unfold oppositeEnrichedDiagramMap
  apply component_homOfOrdinaryComponents (V := V) (C := Cᵒᵖ) (A := Aᵒᵖ)
    (F := oppositeEnrichedDiagram Q) (G := oppositeEnrichedDiagram P)


section Represented

open CategoryTheory.MonoidalClosed
open scoped MonoidalClosed

variable [MonoidalClosed V] {D : Type*} [EnrichedCategory V D]
  {f : EnrichedFunctor V C D} {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}

omit [BraidedCategory V] in
/-- In the given direction the restriction comparison is an identity on objects,
so the represented Kan comparison acts on the original cone leg by postcomposition. -/
theorem representedKan_originalLeg (a : A) (θ : (homTestRestriction A f).obj G ⟶ F) (x : C) :
    component (representedHomKanTransformation a θ) x = eHomWhiskerLeft V a (component θ x) := by
  rw [representedHomKanTransformation, component_comp, component_representedHomRestrictionIso]
  exact (Category.id_comp _).trans (component_representedHom_map a θ x)

/-- In the dual direction, evaluating the genuine represented map both reverses
the indexing category and acts by precomposition with the *given* cocone leg. -/
theorem representedCocone_originalLeg (a : A) {P Q : EnrichedFunctorCategory V C A}
    (θ : P ⟶ Q) (x : C) :
    component ((representedHom (op a)).map (oppositeEnrichedDiagramMap θ)) (op x) =
      eHomWhiskerRight V (component θ x) a := by
  rw [component_representedHom_map, component_oppositeEnrichedDiagramMap]
  exact whiskerLeft_opposite (component θ x) a

end Represented
section Transpose

open scoped MonoidalClosed

variable [MonoidalClosed V] {D : Type*} [EnrichedCategory V D]
  {f : EnrichedFunctor V C D} {F : EnrichedFunctorCategory V C A}
  {G : EnrichedFunctorCategory V D A}
  [(homTestRestriction V f).IsLeftAdjoint]

/-- The actual map into the canonical right extension of the represented diagram,
obtained from the given restriction-side map by the original adjunction. Only
restriction with values in V needs a right adjoint. -/
noncomputable def canonicalRepresentedKanMap (a : A) (θ : (homTestRestriction A f).obj G ⟶ F) :
    (representedHom a).obj G ⟶ (homTestRestriction V f).rightAdjoint.obj ((representedHom a).obj F) :=
  (Adjunction.ofIsLeftAdjoint (homTestRestriction V f)).homEquiv _ _
    (representedHomKanTransformation a θ)

omit [BraidedCategory V] in
/-- Going back across the adjunction recovers the original legs, not just some
isomorphic cone over the same objects. -/
theorem canonicalRepresentedKanMap_recoversLeg (a : A)
    (θ : (homTestRestriction A f).obj G ⟶ F) (x : C) :
    component (((Adjunction.ofIsLeftAdjoint (homTestRestriction V f)).homEquiv _ _).symm
      (canonicalRepresentedKanMap a θ)) x = eHomWhiskerLeft V a (component θ x) := by
  unfold canonicalRepresentedKanMap
  rw [Equiv.symm_apply_apply]
  exact representedKan_originalLeg a θ x

omit [BraidedCategory V] in
/-- A replacement does not erase the sectionwise leg: after transposing back,
it is exactly the original postcomposition followed by the component of i. -/
theorem representedKan_replacementLeg (a : A) (θ : (homTestRestriction A f).obj G ⟶ F)
    {P : EnrichedFunctorCategory V C V} (i : (representedHom a).obj F ⟶ P) (x : C) :
    component (((Adjunction.ofIsLeftAdjoint (homTestRestriction V f)).homEquiv _ _).symm
      (canonicalRepresentedKanMap a θ ≫ (homTestRestriction V f).rightAdjoint.map i)) x =
        eHomWhiskerLeft V a (component θ x) ≫ component i x := by
  unfold canonicalRepresentedKanMap
  rw [← Adjunction.homEquiv_naturality_right, Equiv.symm_apply_apply, component_comp,
    representedKan_originalLeg]
  rfl

end Transpose

section LocalFibrancy

open HomotopicalAlgebra Limits
open scoped MonoidalClosed

variable [MonoidalClosed V] [CategoryWithFibrations V] [HasTerminal V]

omit [BraidedCategory V] in
/-- For locally fibrant A, every represented diagram is objectwise fibrant already.
The hypothesis is the defining formula of Book's IsLocallyFibrant; it does not
assert that A itself has a model structure. It does not make the diagram
injectively fibrant, so the injective replacement in the Kan test still matters. -/
theorem representedDiagram_objectwiseFibrant
    (hA : ∀ a b : A, Fibration (terminal.from (a ⟶[V] b)))
    (a : A) (P : EnrichedFunctorCategory V C A) (x : C) :
    Fibration (terminal.from (((representedHom a).obj P).toEnrichedFunctor.obj x)) :=
  hA a (P.toEnrichedFunctor.obj x)

/-- For the contravariant represented diagram, use the same original local
fibrancy hypothesis with its two arguments in their original order. -/
theorem representedOppositeDiagram_objectwiseFibrant
    (hA : ∀ a b : A, Fibration (terminal.from (a ⟶[V] b)))
    (a : A) (P : EnrichedFunctorCategory V C A) (x : C) :
    Fibration (terminal.from (((representedHom (op a)).obj (oppositeEnrichedDiagram P)).toEnrichedFunctor.obj (op x))) :=
  hA (P.toEnrichedFunctor.obj x) a

end LocalFibrancy

section InjectiveTest

open HomotopicalAlgebra Limits
open scoped MonoidalClosed

variable [MonoidalClosed V] [CategoryWithCofibrations V] [CategoryWithWeakEquivalences V]

/-- The actual injective fibrancy test: a lift in the diagram category against
every original map which is both a cofibration and a weak equivalence at each index. -/
def representedInjectivelyFibrant [HasTerminal (EnrichedFunctorCategory V C V)]
    (P : EnrichedFunctorCategory V C V) : Prop :=
  ∀ ⦃X Y : EnrichedFunctorCategory V C V⦄ (i : X ⟶ Y),
    componentwise (cofibrations V) i → componentwise (weakEquivalences V) i →
      HasLiftingProperty i (terminal.from P)

variable {D : Type*} [EnrichedCategory V D] {f : EnrichedFunctor V C D}
  {F : EnrichedFunctorCategory V C A} {G : EnrichedFunctorCategory V D A}
  [(homTestRestriction V f).IsLeftAdjoint] [HasTerminal (EnrichedFunctorCategory V C V)]

/-- HTT A.3.3.13, the all-probes test with the weak equivalences and cofibrations
of the base. In the excellent case, the componentwise cofibration/weak-equivalence
classes are those of the injective model structure, and the right adjoint here
is to the actual V-valued restriction. No model structure on A is required.

The formula makes sense even before asserting local fibrancy of A; the printed
terminology is used for locally fibrant A. -/
def IsRepresentedHomotopyRightKan (θ : (homTestRestriction A f).obj G ⟶ F) : Prop :=
  ∀ a : A, ∃ (P : EnrichedFunctorCategory V C V) (_ : representedInjectivelyFibrant P)
    (i : (representedHom a).obj F ⟶ P), componentwise (weakEquivalences V) i ∧
      componentwise (weakEquivalences V)
        ((Adjunction.ofIsLeftAdjoint (homTestRestriction V f)).homEquiv _ _
          (representedHomKanTransformation a θ ≫ i))

omit [BraidedCategory V] in
/-- Explicitly identifies the tested map **after replacement** with the original
right-Kan transpose followed by the image of the same replacement map. -/
theorem representedHomotopyRightKan_iff_postcompose (θ : (homTestRestriction A f).obj G ⟶ F) :
    IsRepresentedHomotopyRightKan θ ↔ ∀ a : A,
      ∃ (P : EnrichedFunctorCategory V C V) (_ : representedInjectivelyFibrant P)
        (i : (representedHom a).obj F ⟶ P), componentwise (weakEquivalences V) i ∧
          componentwise (weakEquivalences V) (canonicalRepresentedKanMap a θ ≫
            (homTestRestriction V f).rightAdjoint.map i) := by
  unfold IsRepresentedHomotopyRightKan canonicalRepresentedKanMap
  simp only [Adjunction.homEquiv_naturality_right]

omit [BraidedCategory V] in
/-- In any V-diagram category whose fibrations satisfy the model lifting
identity and whose cofibrations/weak equivalences are the injective classes,
fibrancy is precisely the intrinsic replacement condition above. -/
theorem representedInjectivelyFibrant_iff_of_model_lifting
    [CategoryWithFibrations (EnrichedFunctorCategory V C V)]
    [CategoryWithCofibrations (EnrichedFunctorCategory V C V)]
    [CategoryWithWeakEquivalences (EnrichedFunctorCategory V C V)]
    (cofC : cofibrations (EnrichedFunctorCategory V C V) = componentwise (cofibrations V))
    (wC : weakEquivalences (EnrichedFunctorCategory V C V) = componentwise (weakEquivalences V))
    (liftC : ∀ ⦃X Y : EnrichedFunctorCategory V C V⦄ (p : X ⟶ Y),
      Fibration p ↔ ∀ ⦃I J : EnrichedFunctorCategory V C V⦄ (i : I ⟶ J),
        Cofibration i → WeakEquivalence i → HasLiftingProperty i p)
    (P : EnrichedFunctorCategory V C V) :
    Fibration (terminal.from P) ↔ representedInjectivelyFibrant P := by
  rw [liftC]
  unfold representedInjectivelyFibrant
  simp only [cofibration_iff, weakEquivalence_iff, cofC, wC]

omit [BraidedCategory V] in
/-- Change from the intrinsic componentwise formulation to any realization of the
injective V-diagram classes. The two weak-equivalence equations and the lifting
description of fibrations are requirements on the *V-valued diagram structures*,
not on A. The right-hand side is precisely the fibrant-replacement formula of
Book's IsHomotopyRightKan applied at every probe. -/
theorem representedHomotopyRightKan_iff_injectiveRealization
    [CategoryWithFibrations (EnrichedFunctorCategory V C V)]
    [CategoryWithWeakEquivalences (EnrichedFunctorCategory V C V)]
    [CategoryWithWeakEquivalences (EnrichedFunctorCategory V D V)]
    (wC : weakEquivalences (EnrichedFunctorCategory V C V) = componentwise (weakEquivalences V))
    (wD : weakEquivalences (EnrichedFunctorCategory V D V) = componentwise (weakEquivalences V))
    (fibC : ∀ (P : EnrichedFunctorCategory V C V), Fibration (terminal.from P) ↔
      representedInjectivelyFibrant P)
    (θ : (homTestRestriction A f).obj G ⟶ F) :
    IsRepresentedHomotopyRightKan θ ↔ ∀ a : A,
      ∃ (P : EnrichedFunctorCategory V C V) (_ : Fibration (terminal.from P))
        (i : (representedHom a).obj F ⟶ P), WeakEquivalence i ∧
          WeakEquivalence ((Adjunction.ofIsLeftAdjoint (homTestRestriction V f)).homEquiv _ _
            (representedHomKanTransformation a θ ≫ i)) := by
  unfold IsRepresentedHomotopyRightKan
  simp only [weakEquivalence_iff, wC, wD, fibC]

end InjectiveTest

section Conical

open HomotopicalAlgebra CategoryTheory.Limits

/-- The one-object indexing category enriched in a base with terminal tensor unit. -/
@[reducible] def conicalPointEnrichment (t : IsTerminal (𝟙_ V)) :
    EnrichedCategory V PUnit.{c+1} where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 _
  comp _ _ _ := (λ_ (𝟙_ V)).hom
  id_comp _ _ := t.hom_ext _ _
  comp_id _ _ := t.hom_ext _ _
  assoc _ _ _ _ := t.hom_ext _ _

variable {W : Type u} [Category.{v} W] [CartesianMonoidalCategory W]
  {J : Type c} [EnrichedCategory W J] {B : Type a} [Category.{h} B] [EnrichedOrdinaryCategory W B]

local instance : EnrichedCategory W PUnit.{c+1} := conicalPointEnrichment CartesianMonoidalCategory.isTerminalTensorUnit

/-- The unique index map, used to form the original conical restriction. -/
def conicalIndexToPoint : EnrichedFunctor W J PUnit.{c+1} where
  obj _ := PUnit.unit
  map _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.from _
  map_id _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  map_comp _ _ _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

/-- The point diagram determined by the vertex, without limits or tensors on its target. -/
def conicalPointDiagram (a : B) : EnrichedFunctorCategory W PUnit.{c+1} B :=
  of {obj := fun _ ↦ a
      map := fun _ _ ↦ eId W a
      map_id := fun _ ↦ Category.id_comp _
      map_comp := fun _ _ _ ↦ by
        change (λ_ (𝟙_ W)).hom ≫ eId W a = (eId W a ⊗ₘ eId W a) ≫ eComp W a a a
        rw [tensorHom_def_assoc, (Iso.inv_comp_eq _).mp (e_comp_id W a a), Category.comp_id, rightUnitor_naturality]
        rw [CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext (λ_ (𝟙_ W)).hom (ρ_ (𝟙_ W)).hom] }

open scoped MonoidalClosed

/-- The constant diagram obtained by precomposing the point diagram with the
unique enriched functor to the terminal enriched category. -/
abbrev conicalConstantDiagram (a : B) : EnrichedFunctorCategory W J B :=
  (homTestRestriction B (conicalIndexToPoint (W := W) (J := J))).obj (conicalPointDiagram a)

local instance : BraidedCategory W := BraidedCategory.ofCartesianMonoidalCategory

theorem opposite_conicalConstant (a : B) :
    oppositeEnrichedDiagram (conicalConstantDiagram (W := W) (J := J) a) =
      conicalConstantDiagram (W := W) (J := Jᵒᵖ) (op a) := by
  rfl

/-- The opposite of the original cocone, as an actual cone into the opposite
coefficient category; no choice of a replacement cocone is involved. -/
def oppositeConicalCocone {P : EnrichedFunctorCategory W J B} {a : B}
    (θ : P ⟶ conicalConstantDiagram a) :
    conicalConstantDiagram (op a) ⟶ oppositeEnrichedDiagram P :=
  oppositeEnrichedDiagramMap θ

variable [MonoidalClosed W]

/-- Conical limit: the test at each probe acts by postcomposing with the
input cone's actual component. -/
theorem representedConicalCone_leg {P : EnrichedFunctorCategory W J B} {a : B}
    (θ : conicalConstantDiagram a ⟶ P) (b : B) (x : J) :
    component (representedHomKanTransformation (f := conicalIndexToPoint)
      (G := conicalPointDiagram a) b θ) x = eHomWhiskerLeft W b (component θ x) :=
  representedKan_originalLeg b θ x

/-- Conical colimit: the opposite Kan test evaluated on the *very same* input
cocone has leg given by precomposition with its input component. -/
theorem representedConicalCocone_leg {P : EnrichedFunctorCategory W J B} {a : B}
    (θ : P ⟶ conicalConstantDiagram a) (b : B) (x : J) :
    component (representedHomKanTransformation (f := conicalIndexToPoint)
      (G := conicalPointDiagram (op a)) (op b) (oppositeConicalCocone θ)) (op x) =
        eHomWhiskerRight W (component θ x) b := by
  rw [representedKan_originalLeg]
  change eHomWhiskerLeft W (op b) (component (oppositeEnrichedDiagramMap θ) (op x)) = _
  rw [component_oppositeEnrichedDiagramMap]
  exact whiskerLeft_opposite (component θ x) b

variable [CategoryWithCofibrations W] [CategoryWithWeakEquivalences W]

/-- The conical homotopy-limit test on the given cone, not a predicate on its vertex alone. -/
def IsRepresentedConicalHomotopyLimit
    [HasTerminal (EnrichedFunctorCategory W J W)]
    [(homTestRestriction W (conicalIndexToPoint (W := W) (J := J))).IsLeftAdjoint]
    {P : EnrichedFunctorCategory W J B} {a : B} (θ : conicalConstantDiagram a ⟶ P) : Prop :=
  IsRepresentedHomotopyRightKan (f := conicalIndexToPoint) (G := conicalPointDiagram a) θ

/-- For the homotopy colimit, test the opposite of the very same cocone over Jᵒᵖ.
There is still no model structure, terminal object or cotensor hypothesis on B. -/
def IsRepresentedConicalHomotopyColimit
    [HasTerminal (EnrichedFunctorCategory W Jᵒᵖ W)]
    [(homTestRestriction W (conicalIndexToPoint (W := W) (J := Jᵒᵖ))).IsLeftAdjoint]
    {P : EnrichedFunctorCategory W J B} {a : B} (θ : P ⟶ conicalConstantDiagram a) : Prop :=
  IsRepresentedHomotopyRightKan (f := conicalIndexToPoint) (G := conicalPointDiagram (op a))
    (oppositeConicalCocone θ)

end Conical
end HigherToposTheory.EnrichedFunctorCategory
