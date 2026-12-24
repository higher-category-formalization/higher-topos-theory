module

import HigherToposTheory.Chapter1.EnrichedDiagramClassesComplete
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter2.SimplicialWalkingArrow
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Separating witnesses for projective and injective enriched diagram classes

Instantiates HTT Definition A.3.3.1 over the Kan–Quillen simplicial model category
`SSet.{0}` (self-enriched via its cartesian closed structure) indexed by the walking
arrow `SimplicialWalkingArrow (𝟙_ SSet.{0})` (`false ⟶ true`):

1. `injectiveCofibration_not_projectiveCofibration`: exhibits a morphism
   `∅_D ⟶ (constBool → Δ[0])` that is an injective cofibration (componentwise
   monomorphism) yet fails the projective left lifting property against a
   projective trivial fibration `(constBool → E) ⟶ (constBool → Δ[0])`, where
   `E` is the contractible Kan complex `cosk₀(Bool)`.
2. `projectiveFibration_not_injectiveFibration`: exhibits a morphism
   `(Δ[0] → E) ⟶ (Δ[0] → Δ[0])` that is a projective fibration (componentwise
   Kan fibration) yet fails the injective right lifting property against an
   injective trivial cofibration `(Δ[0] → E) ⟶ (E → E)`.

Consequently `injectiveCofibrations ≠ projectiveCofibrations` and
`projectiveFibrations ≠ injectiveFibrations` in `SSet^{[1]}`.
-/

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
open CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.EnrichedDiagramClassesComplete

open EnrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

private abbrev U : SSet.{0} := 𝟙_ SSet.{0}
private abbrev J := SimplicialWalkingArrow U
private abbrev D := EnrichedFunctorCategory SSet.{0} J SSet.{0}
private abbrev EmptySet : SSet.{0} := (⊥ : U.Subcomplex)

/-! ### Target simplicial sets: two discrete points and the indiscrete contractible Kan complex -/

/-- The discrete two-point simplicial set `Δ[0] ⊔ Δ[0]`. -/
private def constBool : SSet.{0} where
  obj _ := Bool
  map _ := ↾id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The 0-coskeletal indiscrete groupoid on `Bool`: `n`-simplices are tuples
`Fin (n + 1) → Bool`. It has two distinct vertices and lifts against every
monomorphism, so `E ⟶ 𝟙_ SSet.{0}` is a trivial Kan fibration. -/
private def indiscreteBool : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → Bool
  map f := ↾fun x k ↦ x (f.unop.toOrderHom k)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Constant map from `constBool` into `indiscreteBool`, sending `b` to the constant simplex `b`. -/
private def boolToIndiscrete : constBool ⟶ indiscreteBool where
  app _ := ↾fun b _ ↦ b
  naturality _ _ _ := rfl

/-- The `false` vertex `𝟙_ SSet.{0} ⟶ indiscreteBool`. -/
private def vertexFalse : U ⟶ indiscreteBool where
  app _ := ↾fun _ _ ↦ false
  naturality _ _ _ := rfl

/-- Extension of a map `A ⟶ indiscreteBool` along any monomorphism `i : A ⟶ B`. -/
private theorem mono_extends_indiscreteBool {A B : SSet.{0}} (i : A ⟶ B) [Mono i]
    (f : A ⟶ indiscreteBool) : ∃ g : B ⟶ indiscreteBool, i ≫ g = f := by
  classical
  have hinj : Function.Injective (i.app (op ⦋0⦌)) := (mono_iff_injective _).mp inferInstance
  let v0 (b : B _⦋0⦌) : Bool :=
    if h : ∃ a : A _⦋0⦌, i.app (op ⦋0⦌) a = b then (f.app (op ⦋0⦌) h.choose) 0 else false
  have hv0 (a : A _⦋0⦌) : v0 (i.app (op ⦋0⦌) a) = (f.app (op ⦋0⦌) a) 0 := by
    have q : ∃ a' : A _⦋0⦌, i.app (op ⦋0⦌) a' = i.app (op ⦋0⦌) a := ⟨a, rfl⟩
    change (if h : ∃ a', i.app (op ⦋0⦌) a' = i.app (op ⦋0⦌) a then
      (f.app (op ⦋0⦌) h.choose) 0 else false) = _
    rw [dite_eq_left q, hinj q.choose_spec]
  let g : B ⟶ indiscreteBool :=
    { app n := ↾fun x k ↦ v0 (B.map (SimplexCategory.const ⦋0⦌ n.unop k).op x)
      naturality n m φ := by
        apply ConcreteCategory.hom_ext
        intro x
        funext k
        change v0 (B.map (SimplexCategory.const ⦋0⦌ m.unop k).op (B.map φ x)) =
          v0 (B.map (SimplexCategory.const ⦋0⦌ n.unop (φ.unop.toOrderHom k)).op x)
        rw [← comp_apply, ← B.map_comp]
        have hconst : SimplexCategory.const ⦋0⦌ m.unop k ≫ φ.unop =
            SimplexCategory.const ⦋0⦌ n.unop (φ.unop.toOrderHom k) := by
          apply SimplexCategory.Hom.ext
          apply DFunLike.ext
          intro j
          rfl
        change v0 (B.map (SimplexCategory.const ⦋0⦌ m.unop k ≫ φ.unop).op x) = _
        rw [hconst] }
  refine ⟨g, ?_⟩
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  funext k
  change v0 (B.map (SimplexCategory.const ⦋0⦌ n.unop k).op (i.app n a)) = f.app n a k
  have hnat := ConcreteCategory.congr_hom
    (i.naturality (SimplexCategory.const ⦋0⦌ n.unop k).op) a
  change i.app (op ⦋0⦌) (A.map (SimplexCategory.const ⦋0⦌ n.unop k).op a) =
    B.map (SimplexCategory.const ⦋0⦌ n.unop k).op (i.app n a) at hnat
  rw [← hnat, hv0]
  have hf := congrFun (ConcreteCategory.congr_hom
    (f.naturality (SimplexCategory.const ⦋0⦌ n.unop k).op) a) 0
  exact hf

/-- `toUnit indiscreteBool` has the right lifting property against all monomorphisms,
hence is a Kan–Quillen trivial fibration. -/
private theorem trivialFibration_toUnit_indiscreteBool :
    Fibration (toUnit indiscreteBool) ∧ WeakEquivalence (toUnit indiscreteBool) := by
  have hrlp : (cofibrations SSet.{0}).rlp (toUnit indiscreteBool) := by
    intro X Y i hi
    have : Mono i := (SSet.modelCategoryQuillen.cofibration_iff i).mp ((cofibration_iff i).mpr hi)
    constructor
    intro f b _
    obtain ⟨g, hg⟩ := mono_extends_indiscreteBool i f
    exact ⟨⟨g, hg, isTerminalTensorUnit.hom_ext _ _⟩⟩
  rw [cofibrations_rlp] at hrlp
  exact (mem_trivialFibrations_iff _).mp hrlp

/-- `vertexFalse : U ⟶ indiscreteBool` is a Kan–Quillen trivial cofibration. -/
private theorem trivialCofibration_vertexFalse :
    Cofibration vertexFalse ∧ WeakEquivalence vertexFalse := by
  have hmono : Mono vertexFalse := (NatTrans.mono_iff_mono_app _).mpr fun n ↦
    (mono_iff_injective _).mpr fun ⟨⟩ ⟨⟩ _ ↦ rfl
  have hcof : Cofibration vertexFalse :=
    (SSet.modelCategoryQuillen.cofibration_iff vertexFalse).mpr hmono
  have hfac : vertexFalse ≫ toUnit indiscreteBool = 𝟙 U := isTerminalTensorUnit.hom_ext _ _
  have : WeakEquivalence (toUnit indiscreteBool) := trivialFibration_toUnit_indiscreteBool.2
  have hwe : WeakEquivalence vertexFalse :=
    weakEquivalence_of_postcomp_of_fac hfac
  exact ⟨hcof, hwe⟩

/-! ### Enriched diagrams on the walking arrow `false ⟶ true` -/

private theorem eHomEquiv_comp_left {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{0} (f ≫ g) = eHomEquiv SSet.{0} f ≫ eHomWhiskerLeft SSet.{0} X g := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, tensorHom_def_assoc, unitors_inv_equal,
    rightUnitor_inv_naturality_assoc]

private theorem eHomEquiv_comp_right {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{0} (f ≫ g) = eHomEquiv SSet.{0} g ≫ eHomWhiskerRight SSet.{0} f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight, tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Build an enriched diagram on the walking arrow `SimplicialWalkingArrow (𝟙_ SSet.{0})`
from an ordinary morphism `f : X ⟶ Y` in `SSet.{0}`. -/
private def arrowDiagram {X Y : SSet.{0}} (f : X ⟶ Y) : D :=
  of {
    obj
      | ⟨false⟩ => X
      | ⟨true⟩ => Y
    map
      | ⟨false⟩, ⟨false⟩ => eId SSet.{0} X
      | ⟨false⟩, ⟨true⟩ => eHomEquiv SSet.{0} f
      | ⟨true⟩, ⟨false⟩ => SSet.Subcomplex.isInitialBot.to _
      | ⟨true⟩, ⟨true⟩ => eId SSet.{0} Y
    map_id := by
      rintro ⟨_ | _⟩ <;> exact Category.id_comp _
    map_comp := by
      rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
      cases a <;> cases b <;> cases c <;>
        apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;> rintro ⟨u, v⟩
      all_goals try first
        | exact u.property.elim
        | exact v.property.elim
      · cases u; cases v
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{0} X X) n) _).symm
      · cases u
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{0} X Y) n) _).symm
      · cases v
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{0} X Y) n) _).symm
      · cases u; cases v
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{0} Y Y) n) _).symm }

/-- Construct an enriched natural transformation between two walking-arrow diagrams
from a commuting square in `SSet.{0}`. -/
private def arrowHom {X₀ X₁ Y₀ Y₁ : SSet.{0}} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}
    (α₀ : X₀ ⟶ Y₀) (α₁ : X₁ ⟶ Y₁) (h : f ≫ α₁ = α₀ ≫ g) :
    arrowDiagram f ⟶ arrowDiagram g :=
  homOfOrdinaryComponents (fun x ↦ by rcases x with ⟨_ | _⟩; exact α₀; exact α₁) (by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b
    · change eId SSet.{0} X₀ ≫ eHomWhiskerLeft SSet.{0} X₀ α₀ =
        eId SSet.{0} Y₀ ≫ eHomWhiskerRight SSet.{0} α₀ Y₀
      rw [← eHomEquiv_id, ← eHomEquiv_id, ← eHomEquiv_comp_left, ← eHomEquiv_comp_right,
        id_comp, comp_id]
    · change eHomEquiv SSet.{0} f ≫ eHomWhiskerLeft SSet.{0} X₀ α₁ =
        eHomEquiv SSet.{0} g ≫ eHomWhiskerRight SSet.{0} α₀ Y₁
      rw [← eHomEquiv_comp_left, ← eHomEquiv_comp_right, h]
    · exact SSet.Subcomplex.isInitialBot.hom_ext _ _
    · change eId SSet.{0} X₁ ≫ eHomWhiskerLeft SSet.{0} X₁ α₁ =
        eId SSet.{0} Y₁ ≫ eHomWhiskerRight SSet.{0} α₁ Y₁
      rw [← eHomEquiv_id, ← eHomEquiv_id, ← eHomEquiv_comp_left, ← eHomEquiv_comp_right,
        id_comp, comp_id])

@[simp] private theorem component_arrowHom_source {X₀ X₁ Y₀ Y₁ : SSet.{0}} {f : X₀ ⟶ X₁}
    {g : Y₀ ⟶ Y₁} (α₀ : X₀ ⟶ Y₀) (α₁ : X₁ ⟶ Y₁) (h : f ≫ α₁ = α₀ ≫ g) :
    component (arrowHom α₀ α₁ h) (SimplicialWalkingArrow.source U) = α₀ :=
  component_homOfOrdinaryComponents _ _ _

@[simp] private theorem component_arrowHom_target {X₀ X₁ Y₀ Y₁ : SSet.{0}} {f : X₀ ⟶ X₁}
    {g : Y₀ ⟶ Y₁} (α₀ : X₀ ⟶ Y₀) (α₁ : X₁ ⟶ Y₁) (h : f ≫ α₁ = α₀ ≫ g) :
    component (arrowHom α₀ α₁ h) (SimplicialWalkingArrow.target U) = α₁ :=
  component_homOfOrdinaryComponents _ _ _

/-- Enriched naturality on the walking arrow recovers the commuting square in `SSet.{0}`. -/
private theorem arrowHom_square {X₀ X₁ Y₀ Y₁ : SSet.{0}} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}
    (s : arrowDiagram f ⟶ arrowDiagram g) :
    f ≫ component s (SimplicialWalkingArrow.target U) =
      component s (SimplicialWalkingArrow.source U) ≫ g := by
  let α₀ : X₀ ⟶ Y₀ := component s (SimplicialWalkingArrow.source U)
  let α₁ : X₁ ⟶ Y₁ := component s (SimplicialWalkingArrow.target U)
  change f ≫ α₁ = α₀ ≫ g
  apply (eHomEquiv SSet.{0}).injective
  rw [eHomEquiv_comp_left, eHomEquiv_comp_right]
  exact component_naturality s (SimplicialWalkingArrow.source U) (SimplicialWalkingArrow.target U)

/-! ### Witness 1: an injective cofibration that is not a projective cofibration -/

private abbrev emptyDiagram : D := arrowDiagram (𝟙 EmptySet)
private abbrev collapseDiagram : D := arrowDiagram (toUnit constBool)
private abbrev indiscreteDiagram : D := arrowDiagram boolToIndiscrete

private abbrev emptyToCollapse : emptyDiagram ⟶ collapseDiagram :=
  arrowHom (SSet.Subcomplex.isInitialBot.to _) (SSet.Subcomplex.isInitialBot.to _)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)

private abbrev indiscreteToCollapse : indiscreteDiagram ⟶ collapseDiagram :=
  arrowHom (𝟙 constBool) (toUnit indiscreteBool) (isTerminalTensorUnit.hom_ext _ _)

/-- **Witness 1**: Over the Kan–Quillen model category `SSet.{0}` on the walking arrow
`false ⟶ true`, the map `emptyToCollapse : (∅ → ∅) ⟶ (constBool → Δ[0])` is an
injective cofibration (componentwise monomorphism) that fails to lift on the left
against the projective trivial fibration `indiscreteToCollapse`, hence is not a
projective cofibration. -/
theorem injectiveCofibration_not_projectiveCofibration :
    EnrichedFunctorCategory.injectiveCofibrations (V := SSet.{0}) (C := J) (A := SSet.{0})
      emptyToCollapse ∧
    ¬ EnrichedFunctorCategory.projectiveCofibrations (V := SSet.{0}) (C := J) (A := SSet.{0})
      emptyToCollapse := by
  constructor
  · rw [EnrichedFunctorCategory.injectiveCofibrations_iff]
    rintro ⟨_ | _⟩ <;>
      exact (SSet.modelCategoryQuillen.cofibration_iff _).mpr
        ((NatTrans.mono_iff_mono_app _).mpr fun n ↦
          (mono_iff_injective _).mpr fun x _ _ ↦ x.property.elim)
  · intro hproj
    have hp : EnrichedFunctorCategory.projectiveFibrations indiscreteToCollapse := by
      rw [EnrichedFunctorCategory.projectiveFibrations_iff]
      rintro ⟨_ | _⟩
      · rw [component_arrowHom_source]
        exact (fibration_iff _).mpr ((fibrations _).id_mem _)
      · rw [component_arrowHom_target]
        exact trivialFibration_toUnit_indiscreteBool.1
    have hw : EnrichedFunctorCategory.diagramWeakEquivalences indiscreteToCollapse := by
      rw [EnrichedFunctorCategory.diagramWeakEquivalences_iff]
      rintro ⟨_ | _⟩
      · rw [component_arrowHom_source]
        exact (weakEquivalence_iff _).mpr ((weakEquivalences _).id_mem _)
      · rw [component_arrowHom_target]
        exact trivialFibration_toUnit_indiscreteBool.2
    have hlift : HasLiftingProperty emptyToCollapse indiscreteToCollapse :=
      (EnrichedFunctorCategory.projectiveCofibrations_iff emptyToCollapse).mp hproj
        indiscreteToCollapse hp hw
    let top : emptyDiagram ⟶ indiscreteDiagram :=
      arrowHom (SSet.Subcomplex.isInitialBot.to _) (SSet.Subcomplex.isInitialBot.to _)
        (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    let sq : CommSq top emptyToCollapse indiscreteToCollapse (𝟙 collapseDiagram) :=
      ⟨ordinaryComponent_ext fun x ↦ by
        rcases x with ⟨_ | _⟩ <;> exact SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    let s : collapseDiagram ⟶ indiscreteDiagram := sq.lift
    have hs_src : component s (SimplicialWalkingArrow.source U) = 𝟙 constBool := by
      have hfac := congrArg (fun g ↦ component g (SimplicialWalkingArrow.source U)) sq.fac_right
      rw [component_comp, component_id, component_arrowHom_source] at hfac
      exact (comp_id _).symm.trans hfac
    have hnat : toUnit constBool ≫ component s (SimplicialWalkingArrow.target U) =
        component s (SimplicialWalkingArrow.source U) ≫ boolToIndiscrete := arrowHom_square s
    rw [hs_src] at hnat
    have hnat' : toUnit constBool ≫ component s (SimplicialWalkingArrow.target U) =
        boolToIndiscrete := by
      change toUnit constBool ≫ component s (SimplicialWalkingArrow.target U) =
        𝟙 constBool ≫ boolToIndiscrete at hnat
      rwa [id_comp] at hnat
    have hf := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app hnat' (op ⦋0⦌)) false) 0
    have ht := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app hnat' (op ⦋0⦌)) true) 0
    exact Bool.false_ne_true (hf.symm.trans ht)

/-- In `SSet^{[1]}`, the injective and projective cofibration classes are distinct. -/
theorem injectiveCofibrations_ne_projectiveCofibrations :
    EnrichedFunctorCategory.injectiveCofibrations (V := SSet.{0}) (C := J) (A := SSet.{0}) ≠
      EnrichedFunctorCategory.projectiveCofibrations := fun h ↦
  injectiveCofibration_not_projectiveCofibration.2
    (h ▸ injectiveCofibration_not_projectiveCofibration.1)

/-! ### Witness 2: a projective fibration that is not an injective fibration -/

private abbrev vertexDiagram : D := arrowDiagram vertexFalse
private abbrev terminalDiagram : D := arrowDiagram (𝟙 U)
private abbrev idIndiscreteDiagram : D := arrowDiagram (𝟙 indiscreteBool)

private abbrev vertexToTerminal : vertexDiagram ⟶ terminalDiagram :=
  arrowHom (𝟙 U) (toUnit indiscreteBool) (isTerminalTensorUnit.hom_ext _ _)

private abbrev vertexToIdIndiscrete : vertexDiagram ⟶ idIndiscreteDiagram :=
  arrowHom vertexFalse (𝟙 indiscreteBool) rfl

/-- **Witness 2**: Over the Kan–Quillen model category `SSet.{0}` on the walking arrow
`false ⟶ true`, the map `vertexToTerminal : (Δ[0] → E) ⟶ (Δ[0] → Δ[0])` is a
projective fibration (componentwise Kan fibration) that fails to lift on the right
against the injective trivial cofibration `vertexToIdIndiscrete`, hence is not an
injective fibration. -/
theorem projectiveFibration_not_injectiveFibration :
    EnrichedFunctorCategory.projectiveFibrations (V := SSet.{0}) (C := J) (A := SSet.{0})
      vertexToTerminal ∧
    ¬ EnrichedFunctorCategory.injectiveFibrations (V := SSet.{0}) (C := J) (A := SSet.{0})
      vertexToTerminal := by
  constructor
  · rw [EnrichedFunctorCategory.projectiveFibrations_iff]
    rintro ⟨_ | _⟩
    · rw [component_arrowHom_source]
      exact (fibration_iff _).mpr ((fibrations _).id_mem _)
    · rw [component_arrowHom_target]
      exact trivialFibration_toUnit_indiscreteBool.1
  · intro hinj
    have hcof : EnrichedFunctorCategory.injectiveCofibrations vertexToIdIndiscrete := by
      rw [EnrichedFunctorCategory.injectiveCofibrations_iff]
      rintro ⟨_ | _⟩
      · rw [component_arrowHom_source]
        exact trivialCofibration_vertexFalse.1
      · rw [component_arrowHom_target]
        exact (cofibration_iff _).mpr ((cofibrations _).id_mem _)
    have hwe : EnrichedFunctorCategory.diagramWeakEquivalences vertexToIdIndiscrete := by
      rw [EnrichedFunctorCategory.diagramWeakEquivalences_iff]
      rintro ⟨_ | _⟩
      · rw [component_arrowHom_source]
        exact trivialCofibration_vertexFalse.2
      · rw [component_arrowHom_target]
        exact (weakEquivalence_iff _).mpr ((weakEquivalences _).id_mem _)
    have hlift : HasLiftingProperty vertexToIdIndiscrete vertexToTerminal :=
      (EnrichedFunctorCategory.injectiveFibrations_iff vertexToTerminal).mp hinj
        vertexToIdIndiscrete hcof hwe
    let bot : idIndiscreteDiagram ⟶ terminalDiagram :=
      arrowHom (toUnit indiscreteBool) (toUnit indiscreteBool)
        (isTerminalTensorUnit.hom_ext _ _)
    let sq : CommSq (𝟙 vertexDiagram) vertexToIdIndiscrete vertexToTerminal bot :=
      ⟨ordinaryComponent_ext fun x ↦ by
        rcases x with ⟨_ | _⟩ <;> exact isTerminalTensorUnit.hom_ext _ _⟩
    let r : idIndiscreteDiagram ⟶ vertexDiagram := sq.lift
    have hr_tgt : component r (SimplicialWalkingArrow.target U) = 𝟙 indiscreteBool := by
      have hfac := congrArg (fun g ↦ component g (SimplicialWalkingArrow.target U)) sq.fac_left
      rw [component_comp, component_id, component_arrowHom_target] at hfac
      change 𝟙 indiscreteBool ≫ component r (SimplicialWalkingArrow.target U) =
        𝟙 indiscreteBool at hfac
      rwa [id_comp] at hfac
    have hnat : 𝟙 indiscreteBool ≫ component r (SimplicialWalkingArrow.target U) =
        component r (SimplicialWalkingArrow.source U) ≫ vertexFalse := arrowHom_square r
    rw [hr_tgt] at hnat
    have hnat' : 𝟙 indiscreteBool =
        component r (SimplicialWalkingArrow.source U) ≫ vertexFalse := by
      change 𝟙 indiscreteBool ≫ 𝟙 indiscreteBool =
        component r (SimplicialWalkingArrow.source U) ≫ vertexFalse at hnat
      rwa [id_comp] at hnat
    have ht := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app hnat' (op ⦋0⦌))
      (fun _ ↦ true)) 0
    exact Bool.false_ne_true ht.symm

/-- In `SSet^{[1]}`, the projective and injective fibration classes are distinct. -/
theorem projectiveFibrations_ne_injectiveFibrations :
    EnrichedFunctorCategory.projectiveFibrations (V := SSet.{0}) (C := J) (A := SSet.{0}) ≠
      EnrichedFunctorCategory.injectiveFibrations := fun h ↦
  projectiveFibration_not_injectiveFibration.2
    (h ▸ projectiveFibration_not_injectiveFibration.1)

end

end HigherToposTheory.Examples.EnrichedDiagramClassesComplete
