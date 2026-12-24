module

public import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
public import HigherToposTheory.Chapter6.TopologicalLocalizations.RepresentableSubobjects

import HigherToposTheory.Chapter1.NerveJoin
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FilteredPosets
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Transfinite diagrams in quasicategories with small colimits

Reusable infrastructure for building ordinal-indexed diagrams `nerve (Set.Iic α) ⟶ X`
in a quasicategory `X : SSet.{u + 1}` admitting `u`-small colimits, and for proving
transfinite closure of strongly saturated arrow classes:

- `small_nerve_Iio`, `small_nerve_Iic`: degreewise `u`-smallness of ordinal interval nerves.
- `isKappaFiltered_nerve_Iio`: for any regular cardinal `κ : Cardinal.{u}`, `nerve (Set.Iio κ.ord)`
  is `κ`-filtered.
- `nerveIicRightConeIso`: `simplicialRightCone (nerve (Set.Iio γ)) ≅ nerve (Set.Iic γ)`.
- `exists_extend_nerveIic_succ`: extending a diagram `nerve (Set.Iic β) ⟶ X` along a chosen
  successor edge `e : D(β) ⟶ y` via the inner-anodyne pushout-join
  `(∅ ↪ nerve (Set.Iio β)) ⋆ (δ₁ : Δ[0] ↪ Δ[1])`.
- `exists_transfiniteDiagram`: Zorn's-lemma transfinite construction of `D : nerve (Set.Iic α) ⟶ X`
  with prescribed initial vertex, prescribed successor edges, and colimit cones at every nonzero
  limit ordinal `γ ≤ α`.
- `transfiniteDiagram_edge_mem_of_isStronglySaturated`: transfinite composition along a diagram
  whose successor edges lie in a strongly saturated class `S` and whose limit stages are colimits
  yields an arrow `D(0) ⟶ D(α)` in `S` (via HTT Lemma 5.5.4.12).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Ordinal interval nerves, inclusions, and vertices/edges -/

/-- The monotone inclusion `Set.Iic α ↪ Set.Iic β` for `α ≤ β`, lifted to nerves. -/
@[expose] def nerveIicInclusion {α β : Ordinal.{u}} (h : α ≤ β) :
    nerve (Set.Iic α) ⟶ nerve (Set.Iic β) :=
  nerveMap (Monotone.functor (f := fun x : Set.Iic α ↦ (⟨x.1, x.2.trans h⟩ : Set.Iic β))
    (fun _ _ hxy ↦ hxy))

/-- The monotone inclusion `Set.Iio α ↪ Set.Iic β` for `α ≤ β`, lifted to nerves. -/
@[expose] def nerveIioInclusion {α β : Ordinal.{u}} (h : α ≤ β) :
    nerve (Set.Iio α) ⟶ nerve (Set.Iic β) :=
  nerveMap (Monotone.functor (f := fun x : Set.Iio α ↦ (⟨x.1, x.2.le.trans h⟩ : Set.Iic β))
    (fun _ _ hxy ↦ hxy))

/-- The monotone inclusion `Set.Iic α ↪ Set.Iio β` for `α < β`, lifted to nerves. -/
@[expose] def nerveIicToIio {α β : Ordinal.{u}} (h : α < β) :
    nerve (Set.Iic α) ⟶ nerve (Set.Iio β) :=
  nerveMap (Monotone.functor (f := fun x : Set.Iic α ↦ (⟨x.1, lt_of_le_of_lt x.2 h⟩ : Set.Iio β))
    (fun _ _ hxy ↦ hxy))

theorem nerveIicInclusion_refl (α : Ordinal.{u}) :
    nerveIicInclusion (le_refl α) = 𝟙 (nerve (Set.Iic α)) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

@[reassoc (attr := simp)]
theorem nerveIicInclusion_comp {α β γ : Ordinal.{u}} (h₁ : α ≤ β) (h₂ : β ≤ γ) :
    nerveIicInclusion h₁ ≫ nerveIicInclusion h₂ = nerveIicInclusion (h₁.trans h₂) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

@[reassoc (attr := simp)]
theorem nerveIioInclusion_comp {α β γ : Ordinal.{u}} (h₁ : α ≤ β) (h₂ : β ≤ γ) :
    nerveIioInclusion h₁ ≫ nerveIicInclusion h₂ = nerveIioInclusion (h₁.trans h₂) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

@[reassoc (attr := simp)]
theorem nerveIicToIio_comp_IioInclusion {α β γ : Ordinal.{u}} (h₁ : α < β) (h₂ : β ≤ γ) :
    nerveIicToIio h₁ ≫ nerveIioInclusion h₂ = nerveIicInclusion (h₁.le.trans h₂) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The vertex of `nerve (Set.Iic α)` corresponding to `β ∈ Set.Iic α`. -/
@[expose] def nerveIicVertex (α : Ordinal.{u}) (β : Set.Iic α) : (nerve (Set.Iic α)) _⦋0⦌ :=
  ComposableArrows.mk₀ β

/-- The vertex of `nerve (Set.Iio α)` corresponding to `β ∈ Set.Iio α`. -/
@[expose] def nerveIioVertex (α : Ordinal.{u}) (β : Set.Iio α) : (nerve (Set.Iio α)) _⦋0⦌ :=
  ComposableArrows.mk₀ β

/-- The canonical edge `Δ[1] ⟶ nerve (Set.Iic α)` witnessing `β ≤ γ`. -/
@[expose] def nerveIicEdge {α : Ordinal.{u}} {β γ : Set.Iic α} (h : β ≤ γ) :
    (Δ[1] : SSet.{u + 1}) ⟶ nerve (Set.Iic α) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE h))

/-- The canonical 2-simplex `Δ[2] ⟶ nerve (Set.Iic α)` witnessing `β ≤ γ ≤ δ`. -/
@[expose] def nerveIicTriangle {α : Ordinal.{u}} {β γ δ : Set.Iic α} (h₁ : β ≤ γ) (h₂ : γ ≤ δ) :
    (Δ[2] : SSet.{u + 1}) ⟶ nerve (Set.Iic α) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₂ (homOfLE h₁) (homOfLE h₂))

@[simp]
theorem nerveIicInclusion_vertex {α β : Ordinal.{u}} (h : α ≤ β) (x : Set.Iic α) :
    (nerveIicInclusion h).app (op ⦋0⦌) (nerveIicVertex α x) =
      nerveIicVertex β ⟨x.1, x.2.trans h⟩ :=
  ComposableArrows.ext₀ rfl

@[reassoc (attr := simp)]
theorem nerveIicEdge_comp_inclusion {α α' : Ordinal.{u}} (hα : α ≤ α')
    {β γ : Set.Iic α} (h : β ≤ γ) :
    nerveIicEdge h ≫ nerveIicInclusion hα =
      nerveIicEdge (α := α') (β := ⟨β.1, β.2.trans hα⟩) (γ := ⟨γ.1, γ.2.trans hα⟩) h := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, nerveIicEdge, Equiv.apply_symm_apply, nerveIicEdge,
    Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

theorem nerveIicEdge_δ_one {α : Ordinal.{u}} {β γ : Set.Iic α} (h : β ≤ γ) :
    stdSimplex.δ (1 : Fin 2) ≫ nerveIicEdge h = SSet.const (nerveIicVertex α β) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, nerveIicEdge, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

theorem nerveIicEdge_δ_zero {α : Ordinal.{u}} {β γ : Set.Iic α} (h : β ≤ γ) :
    stdSimplex.δ (0 : Fin 2) ≫ nerveIicEdge h = SSet.const (nerveIicVertex α γ) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, nerveIicEdge, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

theorem edgeSource_nerveIicEdge_comp {X : SSet.{u + 1}} {α : Ordinal.{u}}
    {β γ : Set.Iic α} (h : β ≤ γ) (D : nerve (Set.Iic α) ⟶ X) :
    edgeSource (nerveIicEdge h ≫ D) = D.app (op ⦋0⦌) (nerveIicVertex α β) := by
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (nerveIicEdge h ≫ D) =
      SSet.const (D.app (op ⦋0⦌) (nerveIicVertex α β)) := by
    rw [← Category.assoc, nerveIicEdge_δ_one, SSet.const_comp]
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_const, stdSimplex.δ_one_eq_const, SSet.const_comp,
    SSet.yonedaEquiv_const] at h2
  exact h2

theorem edgeTarget_nerveIicEdge_comp {X : SSet.{u + 1}} {α : Ordinal.{u}}
    {β γ : Set.Iic α} (h : β ≤ γ) (D : nerve (Set.Iic α) ⟶ X) :
    edgeTarget (nerveIicEdge h ≫ D) = D.app (op ⦋0⦌) (nerveIicVertex α γ) := by
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (nerveIicEdge h ≫ D) =
      SSet.const (D.app (op ⦋0⦌) (nerveIicVertex α γ)) := by
    rw [← Category.assoc, nerveIicEdge_δ_zero, SSet.const_comp]
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [SSet.yonedaEquiv_const, stdSimplex.δ_zero_eq_const, SSet.const_comp,
    SSet.yonedaEquiv_const] at h2
  exact h2

theorem nerveIicTriangle_δ_two {α : Ordinal.{u}} {β γ δ : Set.Iic α}
    (h₁ : β ≤ γ) (h₂ : γ ≤ δ) :
    stdSimplex.δ (2 : Fin 3) ≫ nerveIicTriangle h₁ h₂ = nerveIicEdge h₁ := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, nerveIicTriangle, Equiv.apply_symm_apply,
    nerveIicEdge, Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

theorem nerveIicTriangle_δ_zero {α : Ordinal.{u}} {β γ δ : Set.Iic α}
    (h₁ : β ≤ γ) (h₂ : γ ≤ δ) :
    stdSimplex.δ (0 : Fin 3) ≫ nerveIicTriangle h₁ h₂ = nerveIicEdge h₂ := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, nerveIicTriangle, Equiv.apply_symm_apply,
    nerveIicEdge, Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

theorem nerveIicTriangle_δ_one {α : Ordinal.{u}} {β γ δ : Set.Iic α}
    (h₁ : β ≤ γ) (h₂ : γ ≤ δ) :
    stdSimplex.δ (1 : Fin 3) ≫ nerveIicTriangle h₁ h₂ = nerveIicEdge (h₁.trans h₂) := by
  apply SSet.yonedaEquiv.injective
  rw [stdSimplex.yonedaEquiv_δ_comp, nerveIicTriangle, Equiv.apply_symm_apply,
    nerveIicEdge, Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

/-! ### Section 2: Smallness and `κ`-filteredness of ordinal nerves -/

theorem small_Iio (α : Ordinal.{u}) : Small.{u} (Set.Iio α) :=
  Small.mk ⟨α.ToType, ⟨Ordinal.ToType.mk.toEquiv⟩⟩

theorem small_Iic (α : Ordinal.{u}) : Small.{u} (Set.Iic α) := by
  let : Small.{u} (Set.Iio α) := small_Iio α
  apply small_of_surjective (f := fun x : Option (Shrink.{u} (Set.Iio α)) ↦
    match x with
    | none => (⟨α, Set.mem_Iic.2 le_rfl⟩ : Set.Iic α)
    | some y => ⟨((equivShrink (Set.Iio α)).symm y).1,
        Set.mem_Iic.2 ((equivShrink (Set.Iio α)).symm y).2.le⟩)
  intro ⟨β, hβ⟩
  rcases (Set.mem_Iic.1 hβ).lt_or_eq with hlt | rfl
  · refine ⟨some (equivShrink (Set.Iio α) ⟨β, hlt⟩), ?_⟩
    simp
  · exact ⟨none, rfl⟩

/-- `nerve (Set.Iio α)` is degreewise `u`-small for every `α : Ordinal.{u}`. -/
theorem small_nerve_Iio (α : Ordinal.{u}) : FunctorToTypes.Small.{u} (nerve (Set.Iio α)) := by
  let : Small.{u} (Set.Iio α) := small_Iio α
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (Set.Iio α) n)
    apply small_of_injective (f := fun (x : ComposableArrows (Set.Iio α) n) (i : Fin (n + 1)) ↦ x.obj i)
    intro x y h
    exact ComposableArrows.ext (congrFun h) (fun _ _ ↦ Subsingleton.elim _ _)

/-- `nerve (Set.Iic α)` is degreewise `u`-small for every `α : Ordinal.{u}`. -/
theorem small_nerve_Iic (α : Ordinal.{u}) : FunctorToTypes.Small.{u} (nerve (Set.Iic α)) := by
  let : Small.{u} (Set.Iic α) := small_Iic α
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (Set.Iic α) n)
    apply small_of_injective (f := fun (x : ComposableArrows (Set.Iic α) n) (i : Fin (n + 1)) ↦ x.obj i)
    intro x y h
    exact ComposableArrows.ext (congrFun h) (fun _ _ ↦ Subsingleton.elim _ _)

/-- For any regular cardinal `κ : Cardinal.{u}`, the nerve of `Set.Iio κ.ord` is `κ`-filtered. -/
theorem isKappaFiltered_nerve_Iio {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HigherToposTheory.IsKappaFiltered (nerve (Set.Iio κ.ord)) κ := by
  rw [isKappaFiltered_iff_shared]
  refine LeanFormalizations.Quasicategories.isKappaFiltered_nerve_of_upperBounds hκ ?_
  intro S hS
  have hS_small : Small.{u} S := by
    let : Small.{u} (Set.Iio κ.ord) := small_Iio κ.ord
    exact small_of_injective Subtype.val_injective
  let e : S ≃ Shrink.{u} S := equivShrink S
  have hcard : Cardinal.mk (Shrink.{u} S) < κ := by
    have h2 := (hasCardinalLT_iff_of_equiv e κ).1 hS
    simpa [HasCardinalLT] using h2
  let f : Shrink.{u} S → Ordinal.{u} := fun i ↦ (e.symm i).1.1
  have hf : ∀ i, f i < κ.ord := fun i ↦ (e.symm i).1.2
  have hsup_lt : ⨆ i, f i < κ.ord := by
    apply Ordinal.lift_iSup_lt_of_lt_cof
    · rw [Cardinal.lift_id, Ordinal.lift_id, hκ.cof_ord]
      exact hcard
    · exact hf
  refine ⟨⟨⨆ i, f i, hsup_lt⟩, fun a ha ↦ ?_⟩
  change a.1 ≤ ⨆ i, f i
  have ha' : a.1 = f (e ⟨a, ha⟩) := by simp [f]
  rw [ha']
  exact le_ciSup ⟨κ.ord, by rintro _ ⟨i, rfl⟩; exact (hf i).le⟩ (e ⟨a, ha⟩)

/-! ### Section 3: Right cone isomorphism `simplicialRightCone (nerve (Set.Iio γ)) ≅ nerve (Set.Iic γ)` -/

private theorem join_hom_subsingleton_of_preorder {C D : Type (u + 1)} [Preorder C] [Preorder D]
    (a b : Join C D) : Subsingleton (a ⟶ b) := by
  cases a <;> cases b
  · change Subsingleton (ULift _); infer_instance
  · change Subsingleton PUnit; infer_instance
  · change Subsingleton PEmpty; infer_instance
  · change Subsingleton (ULift _); infer_instance

private theorem nerve_poset_hom_ext {K : SSet.{u + 1}} {P : Type (u + 1)} [PartialOrder P]
    {f g : K ⟶ nerve P} (h0 : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  apply SSet.hom_ext; rintro ⟨n⟩; apply ConcreteCategory.hom_ext; intro s
  induction n using SimplexCategory.rec with | _ k =>
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  let v : ⦋0⦌ ⟶ ⦋k⦌ := SimplexCategory.const ⦋0⦌ ⦋k⦌ i
  have hf := ConcreteCategory.congr_hom (f.naturality v.op) s
  have hg := ConcreteCategory.congr_hom (g.naturality v.op) s
  have hfg : f.app (op ⦋0⦌) (K.map v.op s) = g.app (op ⦋0⦌) (K.map v.op s) := h0 (K.map v.op s)
  have hobj (t : (nerve P) _⦋k⦌) : ((nerve P).map v.op t).obj 0 = t.obj i := rfl
  rw [← hobj, ← hobj]
  exact congrArg (fun a : (nerve P) _⦋0⦌ ↦ a.obj 0) (hf.symm.trans (hfg.trans hg))

private def joinToIicFunctor (γ : Ordinal.{u}) :
    Join (Set.Iio γ) (ULift.{u + 1} (Fin 1)) ⥤ Set.Iic γ :=
  Join.mkFunctor
    (Monotone.functor (f := fun x : Set.Iio γ ↦ (⟨x.1, Set.mem_Iic.2 x.2.le⟩ : Set.Iic γ))
      (fun _ _ h ↦ h))
    ((Functor.const _).obj (⟨γ, Set.mem_Iic.2 le_rfl⟩ : Set.Iic γ))
    { app := fun ⟨x, _⟩ ↦ homOfLE x.2.le
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def iicToJoinObj (γ : Ordinal.{u}) (x : Set.Iic γ) :
    Join (Set.Iio γ) (ULift.{u + 1} (Fin 1)) :=
  if h : x.1 < γ then Join.left ⟨x.1, h⟩ else Join.right ⟨0⟩

private def iicToJoinFunctor (γ : Ordinal.{u}) :
    Set.Iic γ ⥤ Join (Set.Iio γ) (ULift.{u + 1} (Fin 1)) :=
  letI : ∀ a b : Join (Set.Iio γ) (ULift.{u + 1} (Fin 1)), Subsingleton (a ⟶ b) :=
    join_hom_subsingleton_of_preorder
  { obj := iicToJoinObj γ
    map := fun {x y} f ↦ by
      have hxy : x.1 ≤ y.1 := leOfHom f
      dsimp only [iicToJoinObj]
      by_cases hx : x.1 < γ
      · rw [dite_eq_left hx]
        by_cases hy : y.1 < γ
        · rw [dite_eq_left hy]
          exact (Join.inclLeft _ _).map (homOfLE (x := (⟨x.1, hx⟩ : Set.Iio γ)) (y := ⟨y.1, hy⟩) hxy)
        · rw [dite_eq_right hy]
          exact Join.edge _ _
      · rw [dite_eq_right hx]
        have hy : ¬ y.1 < γ := fun h ↦ hx (lt_of_le_of_lt hxy h)
        rw [dite_eq_right hy]
        exact 𝟙 _
    map_id := fun _ ↦ Subsingleton.elim _ _
    map_comp := fun _ _ ↦ Subsingleton.elim _ _ }

/-- Canonical isomorphism `simplicialRightCone (nerve (Set.Iio γ)) ≅ nerve (Set.Iic γ)`. -/
def nerveIicRightConeIso (γ : Ordinal.{u}) :
    simplicialRightCone (nerve (Set.Iio γ)) ≅ nerve (Set.Iic γ) :=
  letI : ∀ a b : Join (Set.Iio γ) (ULift.{u + 1} (Fin 1)), Subsingleton (a ⟶ b) :=
    join_hom_subsingleton_of_preorder
  let eCat : nerve (Join (Set.Iio γ) (ULift.{u + 1} (Fin 1))) ≅ nerve (Set.Iic γ) :=
    { hom := nerveMap (joinToIicFunctor γ)
      inv := nerveMap (iicToJoinFunctor γ)
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        show iicToJoinObj γ ((joinToIicFunctor γ).obj (s.obj i)) = s.obj i
        cases h : s.obj i with
        | left x =>
          have h1 : (joinToIicFunctor γ).obj (Join.left x) = ⟨x.1, Set.mem_Iic.2 x.2.le⟩ := rfl
          have hlt : x.1 < γ := Set.mem_Iio.1 x.2
          rw [h1]; simp [iicToJoinObj, hlt]
        | right u =>
          rcases u with ⟨u⟩
          fin_cases u
          have h1 : (joinToIicFunctor γ).obj (Join.right ⟨(0 : Fin 1)⟩) =
              ⟨γ, Set.mem_Iic.2 le_rfl⟩ := rfl
          change iicToJoinObj γ ((joinToIicFunctor γ).obj (Join.right ⟨(0 : Fin 1)⟩)) =
            Join.right ⟨(0 : Fin 1)⟩
          rw [h1]; simp [iicToJoinObj]
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        show (joinToIicFunctor γ).obj (iicToJoinObj γ (s.obj i)) = s.obj i
        dsimp only [iicToJoinObj]
        split_ifs with h
        · rfl
        · exact Subtype.ext (le_antisymm (not_lt.1 h) (s.obj i).2) }
  simplicialJoinBifunctor.mapIso ((Iso.refl (nerve (Set.Iio γ))).prod (stdSimplex.isoNerve 0)) ≪≫
    (nerveJoinIso (Set.Iio γ) (ULift.{u + 1} (Fin 1))).symm ≪≫ eCat

@[reassoc (attr := simp)]
theorem nerveIicRightConeIso_inl (γ : Ordinal.{u}) :
    simplicialRightConeDiagram.app (nerve (Set.Iio γ)) ≫ (nerveIicRightConeIso γ).hom =
      nerveIioInclusion (le_refl γ) := by
  dsimp only [nerveIicRightConeIso, Iso.trans_hom]
  change simplicialJoinInl _ _ ≫
    simplicialJoinBifunctor.map (𝟙 (nerve (Set.Iio γ)) ×ₘ (stdSimplex.isoNerve 0).hom) ≫
    (nerveJoinIso (Set.Iio γ) (ULift.{u + 1} (Fin 1))).inv ≫
    nerveMap (joinToIicFunctor γ) = _
  rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc]
  have hInl : simplicialJoinInl (nerve (Set.Iio γ)) (nerve (ULift.{u + 1} (Fin 1))) ≫
      (nerveJoinIso (Set.Iio γ) (ULift.{u + 1} (Fin 1))).inv =
      nerveMap (Join.inclLeft (Set.Iio γ) (ULift.{u + 1} (Fin 1))) :=
    nerveJoinIso_inl (Set.Iio γ) (ULift.{u + 1} (Fin 1))
  rw [hInl]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

@[reassoc (attr := simp)]
theorem nerveIicRightConeIso_inr (γ : Ordinal.{u}) :
    simplicialRightConePoint.app (nerve (Set.Iio γ)) ≫ (nerveIicRightConeIso γ).hom =
      SSet.const (nerveIicVertex γ ⟨γ, Set.mem_Iic.2 le_rfl⟩) := by
  dsimp only [nerveIicRightConeIso, Iso.trans_hom]
  change simplicialJoinInr _ _ ≫
    simplicialJoinBifunctor.map (𝟙 (nerve (Set.Iio γ)) ×ₘ (stdSimplex.isoNerve 0).hom) ≫
    (nerveJoinIso (Set.Iio γ) (ULift.{u + 1} (Fin 1))).inv ≫
    nerveMap (joinToIicFunctor γ) = _
  rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _)]
  have hInr : simplicialJoinInr (nerve (Set.Iio γ)) (nerve (ULift.{u + 1} (Fin 1))) ≫
      (nerveJoinIso (Set.Iio γ) (ULift.{u + 1} (Fin 1))).inv =
      nerveMap (Join.inclRight (Set.Iio γ) (ULift.{u + 1} (Fin 1))) :=
    nerveJoinIso_inr (Set.Iio γ) (ULift.{u + 1} (Fin 1))
  rw [hInr]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

/-! ### Section 4: Successor extension via inner-anodyne pushout-join -/

private def joinToIicSuccLeft (β : Ordinal.{u}) : Set.Iio β ⥤ Set.Iic (Order.succ β) :=
  Monotone.functor (f := fun x : Set.Iio β ↦
    (⟨x.1, Set.mem_Iic.2 (x.2.le.trans (Order.le_succ β))⟩ : Set.Iic (Order.succ β)))
    (fun _ _ h ↦ h)

private def joinToIicSuccRight (β : Ordinal.{u}) :
    ULift.{u + 1} (Fin 2) ⥤ Set.Iic (Order.succ β) :=
  Monotone.functor
    (f := fun j : ULift.{u + 1} (Fin 2) ↦
      if j.down = 0 then (⟨β, Set.mem_Iic.2 (Order.le_succ β)⟩ : Set.Iic (Order.succ β))
      else ⟨Order.succ β, Set.mem_Iic.2 le_rfl⟩)
    (fun ⟨i⟩ ⟨j⟩ h ↦ by
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact Order.le_succ β
      · exact absurd h (by decide)
      · exact le_rfl)

private def joinToIicSuccFunctor (β : Ordinal.{u}) :
    Join (Set.Iio β) (ULift.{u + 1} (Fin 2)) ⥤ Set.Iic (Order.succ β) :=
  Join.mkFunctor (joinToIicSuccLeft β) (joinToIicSuccRight β)
    { app := fun ⟨x, ⟨j⟩⟩ ↦ homOfLE (by
        fin_cases j
        · exact (Set.mem_Iio.1 x.2).le
        · exact (Set.mem_Iio.1 x.2).le.trans (Order.le_succ β))
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def iicSuccToJoinObj (β : Ordinal.{u}) (x : Set.Iic (Order.succ β)) :
    Join (Set.Iio β) (ULift.{u + 1} (Fin 2)) :=
  if h : x.1 < β then Join.left ⟨x.1, h⟩
  else if x.1 = β then Join.right ⟨0⟩
  else Join.right ⟨1⟩

private def iicSuccToJoinFunctor (β : Ordinal.{u}) :
    Set.Iic (Order.succ β) ⥤ Join (Set.Iio β) (ULift.{u + 1} (Fin 2)) :=
  letI : ∀ a b : Join (Set.Iio β) (ULift.{u + 1} (Fin 2)), Subsingleton (a ⟶ b) :=
    join_hom_subsingleton_of_preorder
  { obj := iicSuccToJoinObj β
    map := fun {x y} f ↦ by
      have hxy : x.1 ≤ y.1 := leOfHom f
      dsimp only [iicSuccToJoinObj]
      by_cases hx : x.1 < β
      · rw [dite_eq_left hx]
        by_cases hy : y.1 < β
        · rw [dite_eq_left hy]
          exact (Join.inclLeft _ _).map (homOfLE (x := (⟨x.1, hx⟩ : Set.Iio β)) (y := ⟨y.1, hy⟩) hxy)
        · rw [dite_eq_right hy]
          by_cases hye : y.1 = β
          · rw [ite_eq_left hye]; exact Join.edge _ _
          · rw [ite_eq_right hye]; exact Join.edge _ _
      · rw [dite_eq_right hx]
        have hy : ¬ y.1 < β := fun h ↦ hx (lt_of_le_of_lt hxy h)
        rw [dite_eq_right hy]
        by_cases hxe : x.1 = β
        · rw [ite_eq_left hxe]
          by_cases hye : y.1 = β
          · rw [ite_eq_left hye]; exact 𝟙 _
          · rw [ite_eq_right hye]
            exact (Join.inclRight _ _).map (homOfLE (x := ULift.up (0 : Fin 2))
              (y := ULift.up (1 : Fin 2)) (by decide))
        · rw [ite_eq_right hxe]
          have hxgt : β < x.1 := lt_of_le_of_ne (not_lt.1 hx) (Ne.symm hxe)
          have hye : y.1 ≠ β := ne_of_gt (lt_of_lt_of_le hxgt hxy)
          rw [ite_eq_right hye]
          exact 𝟙 _
    map_id := fun _ ↦ Subsingleton.elim _ _
    map_comp := fun _ _ ↦ Subsingleton.elim _ _ }

private def nerveIicSuccJoinIso (β : Ordinal.{u}) :
    simplicialJoin (nerve (Set.Iio β)) (Δ[1] : SSet.{u + 1}) ≅ nerve (Set.Iic (Order.succ β)) :=
  letI : ∀ a b : Join (Set.Iio β) (ULift.{u + 1} (Fin 2)), Subsingleton (a ⟶ b) :=
    join_hom_subsingleton_of_preorder
  let eCat : nerve (Join (Set.Iio β) (ULift.{u + 1} (Fin 2))) ≅ nerve (Set.Iic (Order.succ β)) :=
    { hom := nerveMap (joinToIicSuccFunctor β)
      inv := nerveMap (iicSuccToJoinFunctor β)
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        show iicSuccToJoinObj β ((joinToIicSuccFunctor β).obj (s.obj i)) = s.obj i
        cases h : s.obj i with
        | left x =>
          have h1 : (joinToIicSuccFunctor β).obj (Join.left x) =
              ⟨x.1, Set.mem_Iic.2 (x.2.le.trans (Order.le_succ β))⟩ := rfl
          have hlt : x.1 < β := Set.mem_Iio.1 x.2
          rw [h1]; simp [iicSuccToJoinObj, hlt]
        | right j =>
          rcases j with ⟨j⟩
          fin_cases j
          · have h1 : (joinToIicSuccFunctor β).obj (Join.right ⟨(0 : Fin 2)⟩) =
                ⟨β, Set.mem_Iic.2 (Order.le_succ β)⟩ := rfl
            change iicSuccToJoinObj β ((joinToIicSuccFunctor β).obj (Join.right ⟨(0 : Fin 2)⟩)) =
              Join.right ⟨(0 : Fin 2)⟩
            rw [h1]; simp [iicSuccToJoinObj]
          · have h1 : (joinToIicSuccFunctor β).obj (Join.right ⟨(1 : Fin 2)⟩) =
                ⟨Order.succ β, Set.mem_Iic.2 le_rfl⟩ := rfl
            change iicSuccToJoinObj β ((joinToIicSuccFunctor β).obj (Join.right ⟨(1 : Fin 2)⟩)) =
              Join.right ⟨(1 : Fin 2)⟩
            rw [h1]; simp [iicSuccToJoinObj]
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        show (joinToIicSuccFunctor β).obj (iicSuccToJoinObj β (s.obj i)) = s.obj i
        dsimp only [iicSuccToJoinObj]
        split_ifs with h1 h2
        · rfl
        · have h0 : (joinToIicSuccFunctor β).obj (Join.right ⟨0⟩) =
              ⟨β, Set.mem_Iic.2 (Order.le_succ β)⟩ := rfl
          rw [h0]; exact Subtype.ext h2.symm
        · have h0 : (joinToIicSuccFunctor β).obj (Join.right ⟨1⟩) =
              ⟨Order.succ β, Set.mem_Iic.2 le_rfl⟩ := rfl
          rw [h0]
          have hgt : β < (s.obj i).1 := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
          have hge : Order.succ β ≤ (s.obj i).1 := Order.succ_le_of_lt hgt
          exact Subtype.ext (le_antisymm hge (s.obj i).2) }
  simplicialJoinBifunctor.mapIso ((Iso.refl (nerve (Set.Iio β))).prod (stdSimplex.isoNerve 1)) ≪≫
    (nerveJoinIso (Set.Iio β) (ULift.{u + 1} (Fin 2))).symm ≪≫ eCat

private theorem nerveIicSuccJoinIso_delta1 (β : Ordinal.{u}) :
    simplicialJoinBifunctor.map (𝟙 (nerve (Set.Iio β)) ×ₘ (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) ≫
      (nerveIicSuccJoinIso β).hom =
    (nerveIicRightConeIso β).hom ≫ nerveIicInclusion (Order.le_succ β) := by
  let A := nerve (Set.Iio β)
  have hInl : simplicialJoinInl A (nerve (ULift.{u + 1} (Fin 2))) ≫
      (nerveJoinIso (Set.Iio β) (ULift.{u + 1} (Fin 2))).inv =
      nerveMap (Join.inclLeft (Set.Iio β) (ULift.{u + 1} (Fin 2))) :=
    nerveJoinIso_inl (Set.Iio β) (ULift.{u + 1} (Fin 2))
  have hInr : simplicialJoinInr A (nerve (ULift.{u + 1} (Fin 2))) ≫
      (nerveJoinIso (Set.Iio β) (ULift.{u + 1} (Fin 2))).inv =
      nerveMap (Join.inclRight (Set.Iio β) (ULift.{u + 1} (Fin 2))) :=
    nerveJoinIso_inr (Set.Iio β) (ULift.{u + 1} (Fin 2))
  apply nerve_poset_hom_ext; intro x
  rcases simplicialJoin_vertex_mem_range A (Δ[0] : SSet.{u + 1}) x with ⟨a, rfl⟩ | ⟨p, rfl⟩
  · have hL : (simplicialJoinInl A Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (nerveIicSuccJoinIso β).hom) = nerveIioInclusion (Order.le_succ β) := by
      dsimp only [nerveIicSuccJoinIso, Iso.trans_hom]
      change simplicialJoinInl A Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        simplicialJoinBifunctor.map (𝟙 A ×ₘ (stdSimplex.isoNerve 1).hom) ≫
        (nerveJoinIso (Set.Iio β) (ULift.{u + 1} (Fin 2))).inv ≫
        nerveMap (joinToIicSuccFunctor β) = _
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp,
        ← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp,
        ← Category.assoc, hInl]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    have hR : simplicialJoinInl A Δ[0] ≫ (nerveIicRightConeIso β).hom ≫
        nerveIicInclusion (Order.le_succ β) = nerveIioInclusion (Order.le_succ β) := by
      rw [← Category.assoc]
      change simplicialRightConeDiagram.app A ≫ (nerveIicRightConeIso β).hom ≫
        nerveIicInclusion (Order.le_succ β) = _
      rw [← Category.assoc, nerveIicRightConeIso_inl, nerveIioInclusion_comp]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hL.trans hR.symm) (op ⦋0⦌)) a
  · have hp : p = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    subst hp
    have hL : (simplicialJoinInr A Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (nerveIicSuccJoinIso β).hom) =
        SSet.const (nerveIicVertex (Order.succ β) ⟨β, Set.mem_Iic.2 (Order.le_succ β)⟩) := by
      dsimp only [nerveIicSuccJoinIso, Iso.trans_hom]
      change simplicialJoinInr A Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 A ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        simplicialJoinBifunctor.map (𝟙 A ×ₘ (stdSimplex.isoNerve 1).hom) ≫
        (nerveJoinIso (Set.Iio β) (ULift.{u + 1} (Fin 2))).inv ≫
        nerveMap (joinToIicSuccFunctor β) = _
      rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr A Δ[1]),
        HigherToposTheory.simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc (simplicialJoinInr A _), hInr]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      exact ComposableArrows.ext₀ rfl
    have hR : simplicialJoinInr A Δ[0] ≫ (nerveIicRightConeIso β).hom ≫
        nerveIicInclusion (Order.le_succ β) =
        SSet.const (nerveIicVertex (Order.succ β) ⟨β, Set.mem_Iic.2 (Order.le_succ β)⟩) := by
      rw [← Category.assoc]
      change simplicialRightConePoint.app A ≫ (nerveIicRightConeIso β).hom ≫
        nerveIicInclusion (Order.le_succ β) = _
      rw [← Category.assoc, nerveIicRightConeIso_inr, SSet.const_comp, nerveIicInclusion_vertex]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hL.trans hR.symm) (op ⦋0⦌)) _

private theorem nerveIicSuccJoinIso_inr (β : Ordinal.{u}) :
    simplicialJoinInr (nerve (Set.Iio β)) (Δ[1] : SSet.{u + 1}) ≫ (nerveIicSuccJoinIso β).hom =
      nerveIicEdge (α := Order.succ β) (β := ⟨β, Set.mem_Iic.2 (Order.le_succ β)⟩)
        (γ := ⟨Order.succ β, Set.mem_Iic.2 le_rfl⟩) (Order.le_succ β) := by
  have hInr : simplicialJoinInr (nerve (Set.Iio β)) (nerve (ULift.{u + 1} (Fin 2))) ≫
      (nerveJoinIso (Set.Iio β) (ULift.{u + 1} (Fin 2))).inv =
      nerveMap (Join.inclRight (Set.Iio β) (ULift.{u + 1} (Fin 2))) :=
    nerveJoinIso_inr (Set.Iio β) (ULift.{u + 1} (Fin 2))
  dsimp only [nerveIicSuccJoinIso, Iso.trans_hom]
  change simplicialJoinInr (nerve (Set.Iio β)) Δ[1] ≫
    simplicialJoinBifunctor.map (𝟙 (nerve (Set.Iio β)) ×ₘ (stdSimplex.isoNerve 1).hom) ≫
    (nerveJoinIso (Set.Iio β) (ULift.{u + 1} (Fin 2))).inv ≫
    nerveMap (joinToIicSuccFunctor β) = _
  rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), hInr]
  apply SSet.yonedaEquiv.injective
  rw [nerveIicEdge, Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i <;> rfl

/-- Extending a diagram `nerve (Set.Iic β) ⟶ X` in a quasicategory `X` along a chosen successor
edge `e : D(β) ⟶ y`. -/
theorem exists_extend_nerveIic_succ {X : SSet.{u + 1}} [X.Quasicategory] {β : Ordinal.{u}}
    (D : nerve (Set.Iic β) ⟶ X) (e : (Δ[1] : SSet.{u + 1}) ⟶ X)
    (he : edgeSource e = D.app (op ⦋0⦌) (nerveIicVertex β ⟨β, Set.mem_Iic.2 le_rfl⟩)) :
    ∃ D' : nerve (Set.Iic (Order.succ β)) ⟶ X,
      nerveIicInclusion (Order.le_succ β) ≫ D' = D ∧
      nerveIicEdge (α := Order.succ β) (β := ⟨β, Set.mem_Iic.2 (Order.le_succ β)⟩)
        (γ := ⟨Order.succ β, Set.mem_Iic.2 le_rfl⟩) (Order.le_succ β) ≫ D' = e := by
  let A := nerve (Set.Iio β)
  let j : (⊥_ SSet.{u + 1}) ⟶ A := initial.to A
  let k : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  have hk : IsLeftAnodyne k :=
    (isLeftAnodyne_iff_leftAnodyneExtensions k).2 leftAnodyneExtensions_initialEndpoint
  let f₁ : simplicialJoin (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin A Δ[0] :=
    simplicialJoinBifunctor.map (j ×ₘ 𝟙 Δ[0])
  let f₂ : simplicialJoin (⊥_ SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin (⊥_ SSet.{u + 1}) Δ[1] :=
    simplicialJoinBifunctor.map (𝟙 (⊥_ SSet.{u + 1}) ×ₘ k)
  let Q := pushout f₁ f₂
  let v : Q ⟶ simplicialJoin A Δ[1] :=
    pushout.desc
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 Δ[1])) (by
        simp only [f₁, f₂, ← simplicialJoinBifunctor.map_comp, prod_comp,
          Category.comp_id, Category.id_comp])
  have hv : SSet.innerAnodyneExtensions v :=
    innerAnodyneExtensions_of_isPushout_join_leftAnodyne j k hk
      (IsPushout.of_hasPushout f₁ f₂) (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
  let e₀ : (Δ[0] : SSet.{u + 1}) ≅ simplicialJoin (⊥_ SSet.{u + 1}) Δ[0] :=
    simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u + 1}) initialIsInitial Δ[0]
  let e₁ : (Δ[1] : SSet.{u + 1}) ≅ simplicialJoin (⊥_ SSet.{u + 1}) Δ[1] :=
    simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u + 1}) initialIsInitial Δ[1]
  have hf₁ : e₀.hom ≫ f₁ = simplicialJoinInr A Δ[0] := by
    rw [simplicialJoinLeftUnitIso_hom]
    exact (HigherToposTheory.simplicialJoinInr_naturality j (𝟙 Δ[0])).trans (Category.id_comp _)
  have hf₂ : e₀.hom ≫ f₂ = k ≫ e₁.hom := by
    rw [simplicialJoinLeftUnitIso_hom, simplicialJoinLeftUnitIso_hom]
    exact HigherToposTheory.simplicialJoinInr_naturality (𝟙 (⊥_ SSet.{u + 1})) k
  let gL : simplicialJoin A Δ[0] ⟶ X := (nerveIicRightConeIso β).hom ≫ D
  let gR : simplicialJoin (⊥_ SSet.{u + 1}) Δ[1] ⟶ X := e₁.inv ≫ e
  have hcompat : f₁ ≫ gL = f₂ ≫ gR := by
    apply (cancel_epi e₀.hom).1
    calc
      e₀.hom ≫ f₁ ≫ gL = (e₀.hom ≫ f₁) ≫ gL := (Category.assoc _ _ _).symm
      _ = simplicialJoinInr A Δ[0] ≫ gL := by rw [hf₁]
      _ = (simplicialRightConePoint.app A ≫ (nerveIicRightConeIso β).hom) ≫ D :=
        (Category.assoc _ _ _).symm
      _ = SSet.const (nerveIicVertex β ⟨β, Set.mem_Iic.2 le_rfl⟩) ≫ D := by
        rw [nerveIicRightConeIso_inr]
      _ = k ≫ e := by
        rw [SSet.const_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, ← he]
        dsimp only [k]
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
      _ = (k ≫ e₁.hom) ≫ gR := by dsimp only [gR]; rw [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (e₀.hom ≫ f₂) ≫ gR := by rw [hf₂]
      _ = e₀.hom ≫ f₂ ≫ gR := Category.assoc _ _ _
  let g : Q ⟶ X := pushout.desc gL gR hcompat
  have hrlp : HasLiftingProperty v (terminal.from X) :=
    hv _ (mem_innerFibrations (terminal.from X))
  have sq : CommSq g v (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let l : simplicialJoin A Δ[1] ⟶ X := sq.lift
  have hl : v ≫ l = g := sq.fac_left
  refine ⟨(nerveIicSuccJoinIso β).inv ≫ l, ?_, ?_⟩
  · apply (cancel_epi (nerveIicRightConeIso β).hom).1
    rw [← Category.assoc, ← nerveIicSuccJoinIso_delta1, Category.assoc, Iso.hom_inv_id_assoc]
    have h1 := congrArg (pushout.inl f₁ f₂ ≫ ·) hl
    rw [← Category.assoc, pushout.inl_desc, pushout.inl_desc] at h1
    exact h1
  · rw [← nerveIicSuccJoinIso_inr, Category.assoc, Iso.hom_inv_id_assoc]
    have h2 := congrArg (pushout.inr f₁ f₂ ≫ ·) hl
    rw [← Category.assoc, pushout.inr_desc, pushout.inr_desc] at h2
    have h3 : e₁.hom ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 Δ[1]) = simplicialJoinInr A Δ[1] := by
      rw [simplicialJoinLeftUnitIso_hom]
      exact (HigherToposTheory.simplicialJoinInr_naturality j (𝟙 Δ[1])).trans (Category.id_comp _)
    have h4 := congrArg (e₁.hom ≫ ·) h2
    rw [← Category.assoc, h3] at h4
    dsimp only [gR] at h4
    rwa [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h4

/-! ### Section 5: Transfinite diagram builder via Zorn's lemma -/

private structure PartialTransfinite {X : SSet.{u + 1}}
    (α : Ordinal.{u}) (x₀ : X _⦋0⦌)
    (step : ∀ (β : Ordinal.{u}), β < α → ∀ x : X _⦋0⦌,
      { e : (Δ[1] : SSet.{u + 1}) ⟶ X // edgeSource e = x }) where
  ord : Ordinal.{u}
  le_α : ord ≤ α
  diag : nerve (Set.Iic ord) ⟶ X
  at_zero : diag.app (op ⦋0⦌) (nerveIicVertex ord ⟨0, Set.mem_Iic.2 (zero_le : (0 : Ordinal.{u}) ≤ ord)⟩) = x₀
  at_succ : ∀ (β : Ordinal.{u}) (hβ : β < ord),
    nerveIicEdge (α := ord) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
      (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫ diag =
      (step β (lt_of_lt_of_le hβ le_α) (diag.app (op ⦋0⦌) (nerveIicVertex ord ⟨β, Set.mem_Iic.2 hβ.le⟩))).val
  at_limit : ∀ (γ : Ordinal.{u}) (hγ : γ ≤ ord), Order.IsSuccLimit γ →
    IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ diag)

private instance {X : SSet.{u + 1}} (α : Ordinal.{u}) (x₀ : X _⦋0⦌)
    (step : ∀ (β : Ordinal.{u}), β < α → ∀ x : X _⦋0⦌,
      { e : (Δ[1] : SSet.{u + 1}) ⟶ X // edgeSource e = x }) :
    PartialOrder (PartialTransfinite α x₀ step) where
  le p q := ∃ h : p.ord ≤ q.ord, nerveIicInclusion h ≫ q.diag = p.diag
  le_refl p := ⟨le_rfl, by rw [nerveIicInclusion_refl, Category.id_comp]⟩
  le_trans p q r := by
    rintro ⟨h₁, hd₁⟩ ⟨h₂, hd₂⟩
    exact ⟨h₁.trans h₂, by rw [← nerveIicInclusion_comp h₁ h₂, Category.assoc, hd₂, hd₁]⟩
  le_antisymm p q := by
    rcases p with ⟨op, hle_p, dp, hz_p, hs_p, hl_p⟩
    rcases q with ⟨oq, hle_q, dq, hz_q, hs_q, hl_q⟩
    rintro ⟨h₁, hd₁⟩ ⟨h₂, _⟩
    have hord : op = oq := le_antisymm h₁ h₂
    subst hord
    rw [nerveIicInclusion_refl, Category.id_comp] at hd₁
    subst hd₁
    rfl

/-- **Transfinite diagram builder.** Given a quasicategory `X : SSet.{u + 1}` admitting `u`-small
colimits, an ordinal `α : Ordinal.{u}`, a starting vertex `x₀`, and a successor edge choice `step`,
there exists a diagram `D : nerve (Set.Iic α) ⟶ X` starting at `x₀`, realizing `step` at every
successor `β < α`, and restricting to a colimit cone at every nonzero limit ordinal `γ ≤ α`. -/
theorem exists_transfiniteDiagram {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X)
    (α : Ordinal.{u}) (x₀ : X _⦋0⦌)
    (step : ∀ (β : Ordinal.{u}), β < α → ∀ x : X _⦋0⦌,
      { e : (Δ[1] : SSet.{u + 1}) ⟶ X // edgeSource e = x }) :
    ∃ D : nerve (Set.Iic α) ⟶ X,
      D.app (op ⦋0⦌) (nerveIicVertex α ⟨0, Set.mem_Iic.2 (zero_le : (0 : Ordinal.{u}) ≤ α)⟩) = x₀ ∧
      (∀ (β : Ordinal.{u}) (hβ : β < α),
        nerveIicEdge (α := α) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
          (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫ D =
          (step β hβ (D.app (op ⦋0⦌) (nerveIicVertex α ⟨β, Set.mem_Iic.2 hβ.le⟩))).val) ∧
      (∀ (γ : Ordinal.{u}) (hγ : γ ≤ α), Order.IsSuccLimit γ →
        IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ D)) := by
  let P := PartialTransfinite α x₀ step
  let p₀ : P :=
    { ord := 0
      le_α := zero_le
      diag := SSet.const x₀
      at_zero := by simp
      at_succ := fun β hβ ↦ absurd hβ (not_lt_zero (a := β))
      at_limit := fun γ hγ hlim ↦ absurd (le_antisymm hγ zero_le) hlim.ne_bot }
  have hZorn : ∀ c : Set P, IsChain (· ≤ ·) c → c.Nonempty → ∃ ub : P, ∀ p ∈ c, p ≤ ub := by
    intro c hc hne
    let S : Set Ordinal.{u} := PartialTransfinite.ord '' c
    have hS_bdd : BddAbove S := ⟨α, by rintro _ ⟨p, _, rfl⟩; exact p.le_α⟩
    have hS_ne : S.Nonempty := hne.image _
    let γ : Ordinal.{u} := sSup S
    have hγ_le : γ ≤ α := csSup_le hS_ne (by rintro _ ⟨p, _, rfl⟩; exact p.le_α)
    have hle_γ : ∀ p ∈ c, p.ord ≤ γ := fun p hp ↦ le_csSup hS_bdd ⟨p, hp, rfl⟩
    -- Case 1: `γ` is attained by some `q ∈ c`.
    by_cases hatt : ∃ q ∈ c, q.ord = γ
    · rcases hatt with ⟨q, hq, hq_eq⟩
      refine ⟨q, fun p hp ↦ ?_⟩
      rcases hc.total hp hq with h | h
      · exact h
      · rcases h with ⟨hqp, hdiag⟩
        have heq : p.ord = q.ord := le_antisymm (hq_eq ▸ hle_γ p hp) hqp
        refine ⟨le_of_eq heq, ?_⟩
        have hcomp : nerveIicInclusion (le_of_eq heq) ≫ nerveIicInclusion hqp = 𝟙 _ := by
          rw [nerveIicInclusion_comp, nerveIicInclusion_refl]
        rw [← hdiag, ← Category.assoc, hcomp, Category.id_comp]
    · -- Case 2: `γ` is not attained in `c`. Then `γ` is a nonzero limit ordinal, and for every
      -- `δ < γ` there exists `p ∈ c` with `δ < p.ord < γ`.
      have hexists : ∀ δ < γ, ∃ p ∈ c, δ < p.ord := by
        intro δ hδ
        by_contra hno
        push Not at hno
        have hle : γ ≤ δ := csSup_le hS_ne (by rintro _ ⟨p, hp, rfl⟩; exact hno p hp)
        exact not_lt_of_ge hle hδ
      have hγ_pos : 0 < γ := by
        rcases hne with ⟨p, hp⟩
        rcases (hle_γ p hp).lt_or_eq with hlt | heq
        · exact lt_of_le_of_lt zero_le hlt
        · exact absurd ⟨p, hp, heq⟩ hatt
      have hγ_lim : Order.IsSuccLimit γ := by
        refine ⟨fun hmin ↦ not_lt_of_ge (hmin zero_le) hγ_pos, fun δ hδ ↦ ?_⟩
        obtain ⟨p, hp, hδp⟩ := hexists δ hδ.lt
        have hp_lt : p.ord < γ := lt_of_le_of_ne (hle_γ p hp) (fun h ↦ hatt ⟨p, hp, h⟩)
        exact absurd hδp (not_lt_of_ge (hδ.le_of_lt hp_lt))
      -- Any two elements of `c` with ordinals `≥ δ` agree on `nerve (Set.Iic δ)`.
      have hagree : ∀ (p q : P), p ∈ c → q ∈ c → ∀ {δ : Ordinal.{u}} (hpδ : δ ≤ p.ord)
          (hqδ : δ ≤ q.ord), nerveIicInclusion hpδ ≫ p.diag = nerveIicInclusion hqδ ≫ q.diag := by
        intro p q hp hq δ hpδ hqδ
        rcases hc.total hp hq with ⟨h, hd⟩ | ⟨h, hd⟩
        · rw [← hd, ← Category.assoc, nerveIicInclusion_comp]
        · rw [← hd, ← Category.assoc, nerveIicInclusion_comp]
      -- Glue the diagrams of `c` into a single map `base : nerve (Set.Iio γ) ⟶ X`.
      let pick (δ : Ordinal.{u}) (hδ : δ < γ) : P := (hexists δ hδ).choose
      have hpick_mem (δ : Ordinal.{u}) (hδ : δ < γ) : pick δ hδ ∈ c :=
        (hexists δ hδ).choose_spec.1
      have hpick_le (δ : Ordinal.{u}) (hδ : δ < γ) : δ ≤ (pick δ hδ).ord :=
        (hexists δ hδ).choose_spec.2.le
      let maxOrd {n : ℕ} (s : (nerve (Set.Iio γ)) _⦋n⦌) : Ordinal.{u} := (s.obj (Fin.last n)).1
      have hmaxOrd_lt {n : ℕ} (s : (nerve (Set.Iio γ)) _⦋n⦌) : maxOrd s < γ :=
        (s.obj (Fin.last n)).2
      let liftSimplex {n : ℕ} (s : (nerve (Set.Iio γ)) _⦋n⦌) (δ : Ordinal.{u})
          (hδ : maxOrd s ≤ δ) : (nerve (Set.Iic δ)) _⦋n⦌ :=
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ (⟨(s.obj i).1, Set.mem_Iic.2
            ((show (s.obj i).1 ≤ maxOrd s from
              leOfHom (s.map' i.val n (Nat.le_of_lt_succ i.isLt))).trans hδ)⟩ : Set.Iic δ))
          (fun i ↦ homOfLE (leOfHom (s.map' i.val (i.val + 1) (Nat.le_succ i.val))))
      have hlift_incl {n : ℕ} (s : (nerve (Set.Iio γ)) _⦋n⦌) {δ₁ δ₂ : Ordinal.{u}}
          (h₁ : maxOrd s ≤ δ₁) (h₁₂ : δ₁ ≤ δ₂) :
          (nerveIicInclusion h₁₂).app (op ⦋n⦌) (liftSimplex s δ₁ h₁) =
            liftSimplex s δ₂ (h₁.trans h₁₂) :=
        ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      have hval_indep {n : ℕ} (s : (nerve (Set.Iio γ)) _⦋n⦌) (p : P) (hp : p ∈ c)
          (hsp : maxOrd s ≤ p.ord) :
          (pick (maxOrd s) (hmaxOrd_lt s)).diag.app (op ⦋n⦌)
              (liftSimplex s (pick (maxOrd s) (hmaxOrd_lt s)).ord (hpick_le _ (hmaxOrd_lt s))) =
            p.diag.app (op ⦋n⦌) (liftSimplex s p.ord hsp) := by
        have ha := hagree (pick (maxOrd s) (hmaxOrd_lt s)) p (hpick_mem _ (hmaxOrd_lt s)) hp
          (hpick_le _ (hmaxOrd_lt s)) hsp
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋n⦌))
          (liftSimplex s (maxOrd s) le_rfl)
        simpa only [NatTrans.comp_app, types_comp_apply, hlift_incl] using h1
      let base : nerve (Set.Iio γ) ⟶ X :=
        { app := fun d ↦ d.rec fun n ↦ n.rec fun k ↦ TypeCat.ofHom fun s ↦
            (pick (maxOrd s) (hmaxOrd_lt s)).diag.app (op ⦋k⦌)
              (liftSimplex s (pick (maxOrd s) (hmaxOrd_lt s)).ord (hpick_le _ (hmaxOrd_lt s)))
          naturality := fun d₁ d₂ f ↦ by
            rcases d₁ with ⟨n₁⟩; rcases d₂ with ⟨n₂⟩
            induction n₁ using SimplexCategory.rec with | _ k₁ =>
            induction n₂ using SimplexCategory.rec with | _ k₂ =>
            apply ConcreteCategory.hom_ext; intro s
            let s' : (nerve (Set.Iio γ)) _⦋k₂⦌ := (nerve (Set.Iio γ)).map f s
            let p := pick (maxOrd s) (hmaxOrd_lt s)
            have hp_mem : p ∈ c := hpick_mem _ (hmaxOrd_lt s)
            have hle_s' : maxOrd s' ≤ maxOrd s :=
              leOfHom (s.map' (f.unop.toOrderHom (Fin.last k₂)).val k₁
                (Nat.le_of_lt_succ (f.unop.toOrderHom (Fin.last k₂)).isLt))
            have hsp' : maxOrd s' ≤ p.ord := hle_s'.trans (hpick_le _ (hmaxOrd_lt s))
            change (pick (maxOrd s') (hmaxOrd_lt s')).diag.app (op ⦋k₂⦌)
                (liftSimplex s' (pick (maxOrd s') (hmaxOrd_lt s')).ord (hpick_le _ (hmaxOrd_lt s'))) =
              X.map f (p.diag.app (op ⦋k₁⦌) (liftSimplex s p.ord (hpick_le _ (hmaxOrd_lt s))))
            rw [hval_indep s' p hp_mem hsp']
            have hnat := ConcreteCategory.congr_hom (p.diag.naturality f)
              (liftSimplex s p.ord (hpick_le _ (hmaxOrd_lt s)))
            refine (congrArg (p.diag.app (op ⦋k₂⦌)) ?_).trans hnat
            exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
      -- Verify `base` restricts to `p.diag` on every `p ∈ c`.
      have hbase_restr : ∀ (p : P) (hp : p ∈ c), nerveIicToIio (lt_of_le_of_ne (hle_γ p hp)
          (fun h ↦ hatt ⟨p, hp, h⟩)) ≫ base = p.diag := by
        intro p hp
        have hp_lt : p.ord < γ := lt_of_le_of_ne (hle_γ p hp) (fun h ↦ hatt ⟨p, hp, h⟩)
        apply SSet.hom_ext; rintro ⟨n⟩
        induction n using SimplexCategory.rec with | _ k =>
        apply ConcreteCategory.hom_ext; intro s
        let s' := (nerveIicToIio hp_lt).app (op ⦋k⦌) s
        have hsp : maxOrd s' ≤ p.ord := (s.obj (Fin.last k)).2
        change (pick (maxOrd s') (hmaxOrd_lt s')).diag.app (op ⦋k⦌)
          (liftSimplex s' (pick (maxOrd s') (hmaxOrd_lt s')).ord (hpick_le _ (hmaxOrd_lt s'))) =
          p.diag.app (op ⦋k⦌) s
        rw [hval_indep s' p hp hsp]
        exact congrArg (p.diag.app (op ⦋k⦌))
          (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
      -- Extend `base` to a colimit cone on `simplicialRightCone (nerve (Set.Iio γ)) ≅ nerve (Set.Iic γ)`.
      let : FunctorToTypes.Small.{u} (nerve (Set.Iio γ)) := small_nerve_Iio γ
      obtain ⟨cone, hcone_base, hcone_colim⟩ := hX base
      let D_γ : nerve (Set.Iic γ) ⟶ X := (nerveIicRightConeIso γ).inv ≫ cone
      have hD_γ_Iio : nerveIioInclusion (le_refl γ) ≫ D_γ = base := by
        rw [← nerveIicRightConeIso_inl γ, Category.assoc, Iso.hom_inv_id_assoc, hcone_base]
      have hD_γ_restr : ∀ (p : P) (hp : p ∈ c), nerveIicInclusion (hle_γ p hp) ≫ D_γ = p.diag := by
        intro p hp
        have hp_lt : p.ord < γ := lt_of_le_of_ne (hle_γ p hp) (fun h ↦ hatt ⟨p, hp, h⟩)
        rw [← nerveIicToIio_comp_IioInclusion hp_lt (le_refl γ), Category.assoc, hD_γ_Iio]
        exact hbase_restr p hp
      let ub : P :=
        { ord := γ
          le_α := hγ_le
          diag := D_γ
          at_zero := by
            rcases hne with ⟨p, hp⟩
            have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hD_γ_restr p hp) (op ⦋0⦌))
              (nerveIicVertex p.ord ⟨0, Set.mem_Iic.2 zero_le⟩)
            simpa only [NatTrans.comp_app, types_comp_apply, nerveIicInclusion_vertex] using
              h.trans p.at_zero
          at_succ := fun β hβ ↦ by
            obtain ⟨p, hp, hβp⟩ := hexists β hβ
            have hrestr := hD_γ_restr p hp
            have h1 := congrArg (nerveIicEdge (α := p.ord) (β := ⟨β, hβp.le⟩)
              (γ := ⟨Order.succ β, Order.succ_le_of_lt hβp⟩) (Order.le_succ β) ≫ ·) hrestr
            rw [← Category.assoc, nerveIicEdge_comp_inclusion] at h1
            have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hrestr (op ⦋0⦌))
              (nerveIicVertex p.ord ⟨β, hβp.le⟩)
            simp only [NatTrans.comp_app, types_comp_apply, nerveIicInclusion_vertex] at hv
            rw [h1, p.at_succ β hβp, hv]
          at_limit := fun δ hδ hδlim ↦ by
            rcases hδ.lt_or_eq with hlt | rfl
            · obtain ⟨p, hp, hδp⟩ := hexists δ hlt
              have hrestr := hD_γ_restr p hp
              have hinc : nerveIicInclusion hδ ≫ D_γ = nerveIicInclusion hδp.le ≫ p.diag := by
                rw [← hrestr, ← Category.assoc (nerveIicInclusion hδp.le), nerveIicInclusion_comp]
              rw [hinc]
              exact p.at_limit δ hδp.le hδlim
            · rw [nerveIicInclusion_refl, Category.id_comp]
              dsimp only [D_γ]
              rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
              exact hcone_colim }
      exact ⟨ub, fun p hp ↦ ⟨hle_γ p hp, hD_γ_restr p hp⟩⟩
  obtain ⟨m, hm_ge, hm_max⟩ := zorn_le_nonempty₀ (Set.univ : Set P)
    (fun c _ hc x hx ↦ by obtain ⟨ub, hub⟩ := hZorn c hc ⟨x, hx⟩; exact ⟨ub, Set.mem_univ _, hub⟩)
    p₀ (Set.mem_univ _)
  -- Maximality forces `m.ord = α`.
  have hord_eq : m.ord = α := by
    by_contra hne
    have hlt : m.ord < α := lt_of_le_of_ne m.le_α hne
    let e := step m.ord hlt (m.diag.app (op ⦋0⦌) (nerveIicVertex m.ord ⟨m.ord, Set.mem_Iic.2 le_rfl⟩))
    obtain ⟨D', hD'_incl, hD'_edge⟩ := exists_extend_nerveIic_succ m.diag e.val e.property
    let m' : P :=
      { ord := Order.succ m.ord
        le_α := Order.succ_le_of_lt hlt
        diag := D'
        at_zero := by
          have h := ConcreteCategory.congr_hom (NatTrans.congr_app hD'_incl (op ⦋0⦌))
            (nerveIicVertex m.ord ⟨0, Set.mem_Iic.2 zero_le⟩)
          simpa only [NatTrans.comp_app, types_comp_apply, nerveIicInclusion_vertex] using
            h.trans m.at_zero
        at_succ := fun β hβ ↦ by
          rcases (Order.le_of_lt_succ hβ).lt_or_eq with hβ_lt | rfl
          · have h1 := congrArg (nerveIicEdge (α := m.ord) (β := ⟨β, hβ_lt.le⟩)
              (γ := ⟨Order.succ β, Order.succ_le_of_lt hβ_lt⟩) (Order.le_succ β) ≫ ·) hD'_incl
            rw [← Category.assoc, nerveIicEdge_comp_inclusion] at h1
            have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hD'_incl (op ⦋0⦌))
              (nerveIicVertex m.ord ⟨β, hβ_lt.le⟩)
            simp only [NatTrans.comp_app, types_comp_apply, nerveIicInclusion_vertex] at hv
            rw [h1, m.at_succ β hβ_lt, hv]
          · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hD'_incl (op ⦋0⦌))
              (nerveIicVertex m.ord ⟨m.ord, Set.mem_Iic.2 le_rfl⟩)
            simp only [NatTrans.comp_app, types_comp_apply, nerveIicInclusion_vertex] at hv
            rw [hv]
            exact hD'_edge
        at_limit := fun γ hγ hγlim ↦ by
          have hγ_le : γ ≤ m.ord := by
            rcases hγ.lt_or_eq with hlt' | rfl
            · exact Order.le_of_lt_succ hlt'
            · exact absurd (Order.covBy_succ m.ord) (hγlim.2 m.ord)
          have hinc : nerveIicInclusion hγ ≫ D' = nerveIicInclusion hγ_le ≫ m.diag := by
            rw [← hD'_incl, ← Category.assoc, nerveIicInclusion_comp]
          rw [hinc]
          exact m.at_limit γ hγ_le hγlim }
    have hle : m ≤ m' := ⟨Order.le_succ m.ord, hD'_incl⟩
    have hge : m' ≤ m := hm_max.le_of_ge (Set.mem_univ _) hle
    exact not_lt_of_ge hge.1 (Order.lt_succ m.ord)
  cases m with | mk ord le_α diag at_zero at_succ at_limit =>
  dsimp only at hord_eq
  subst hord_eq
  exact ⟨diag, at_zero, at_succ, at_limit⟩

/-! ### Section 6: Transfinite composition in a strongly saturated class -/

private abbrev IioPos (γ : Ordinal.{u}) : Set (Set.Iio γ) := Set.ofPred (fun x : Set.Iio γ ↦ 0 < x.1)

/-- The nerve of `Set.Iio γ` for `0 < γ` has a least element `0`, hence is weakly contractible. -/
theorem isWeaklyContractible_nerve_Iio {γ : Ordinal.{u}} (hγ : 0 < γ) :
    IsWeaklyContractible (nerve (Set.Iio γ)) := by
  let bot : Set.Iio γ := ⟨0, hγ⟩
  let R := IioPos γ
  let : ∀ a b : Join (ULift.{u + 1} (Fin 1)) R, Subsingleton (a ⟶ b) :=
    join_hom_subsingleton_of_preorder
  let toJoinObj (x : Set.Iio γ) : Join (ULift.{u + 1} (Fin 1)) R :=
    if h : 0 < x.1 then Join.right ⟨x, h⟩ else Join.left ⟨0⟩
  let toJoin : Set.Iio γ ⥤ Join (ULift.{u + 1} (Fin 1)) R :=
    { obj := toJoinObj
      map := fun {x y} f ↦ by
        have hxy : x.1 ≤ y.1 := leOfHom f
        dsimp only [toJoinObj]
        by_cases hx : 0 < x.1
        · rw [dite_eq_left hx]
          have hy : 0 < y.1 := lt_of_lt_of_le hx hxy
          rw [dite_eq_left hy]
          exact (Join.inclRight _ _).map (homOfLE (x := (⟨x, hx⟩ : R)) (y := ⟨y, hy⟩) hxy)
        · rw [dite_eq_right hx]
          by_cases hy : 0 < y.1
          · rw [dite_eq_left hy]; exact Join.edge _ _
          · rw [dite_eq_right hy]; exact 𝟙 _
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  let fromJoin : Join (ULift.{u + 1} (Fin 1)) R ⥤ Set.Iio γ :=
    Join.mkFunctor
      ((Functor.const _).obj bot)
      (Monotone.functor (f := fun y : R ↦ y.1) (fun _ _ h ↦ h))
      { app := fun ⟨_, y⟩ ↦ homOfLE (zero_le : (0 : Ordinal.{u}) ≤ y.1.1)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  let e : nerve (Set.Iio γ) ≅ simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve R) :=
    { hom := nerveMap toJoin
      inv := nerveMap fromJoin
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        show fromJoin.obj (toJoinObj (s.obj i)) = s.obj i
        dsimp only [toJoinObj]
        split_ifs with h
        · rfl
        · have h0 : fromJoin.obj (Join.left ⟨0⟩) = bot := rfl
          rw [h0]
          exact Subtype.ext (le_antisymm zero_le (not_lt.1 h))
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        show toJoinObj (fromJoin.obj (s.obj i)) = s.obj i
        cases h : s.obj i with
        | left u =>
          rcases u with ⟨u⟩
          fin_cases u
          have h0 : fromJoin.obj (Join.left ⟨(0 : Fin 1)⟩) = bot := rfl
          change toJoinObj (fromJoin.obj (Join.left ⟨(0 : Fin 1)⟩)) = Join.left ⟨(0 : Fin 1)⟩
          rw [h0]; simp [toJoinObj, bot]
        | right y =>
          have h0 : fromJoin.obj (Join.right y) = y.1 := rfl
          have hy : 0 < y.1.1 := y.2
          rw [h0]; simp [toJoinObj, hy] } ≪≫
    nerveJoinIso (ULift.{u + 1} (Fin 1)) R ≪≫
    simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve 0).symm.prod (Iso.refl (nerve R)))
  exact (isWeaklyContractible_iff_of_iso e).2
    (isWeaklyContractible_of_anodyne_vertex (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve R))
      (leftAnodyneExtensions_le_anodyneExtensions _
        (leftAnodyneExtensions_simplicialJoinInl_point (nerve R))))

/-- The canonical cone `simplicialJoin Δ[0] (nerve (Set.Iic γ)) ⟶ nerve (Set.Iic γ)` whose left
factor sends `0` to `0 : Set.Iic γ` and whose right factor is the identity. -/
private def zeroConeToNerveIic (γ : Ordinal.{u}) :
    simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Set.Iic γ)) ⟶ nerve (Set.Iic γ) :=
  let F : Join (ULift.{u + 1} (Fin 1)) (Set.Iic γ) ⥤ Set.Iic γ :=
    Join.mkFunctor
      ((Functor.const _).obj (⟨0, Set.mem_Iic.2 zero_le⟩ : Set.Iic γ))
      (𝟭 (Set.Iic γ))
      { app := fun ⟨_, y⟩ ↦ homOfLE (zero_le : (0 : Ordinal.{u}) ≤ y.1)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve (Set.Iic γ))) ≫
    (nerveJoinIso (ULift.{u + 1} (Fin 1)) (Set.Iic γ)).inv ≫ nerveMap F

private theorem zeroConeToNerveIic_inl (γ : Ordinal.{u}) :
    simplicialJoinInl (Δ[0] : SSet.{u + 1}) (nerve (Set.Iic γ)) ≫ zeroConeToNerveIic γ =
      SSet.const (nerveIicVertex γ ⟨0, Set.mem_Iic.2 zero_le⟩) := by
  have hInl : simplicialJoinInl (nerve (ULift.{u + 1} (Fin 1))) (nerve (Set.Iic γ)) ≫
      (nerveJoinIso (ULift.{u + 1} (Fin 1)) (Set.Iic γ)).inv =
      nerveMap (Join.inclLeft (ULift.{u + 1} (Fin 1)) (Set.Iic γ)) :=
    nerveJoinIso_inl (ULift.{u + 1} (Fin 1)) (Set.Iic γ)
  dsimp only [zeroConeToNerveIic]
  rw [← Category.assoc, HigherToposTheory.simplicialJoinInl_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInl _ _), hInl]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact ComposableArrows.ext₀ rfl

private theorem zeroConeToNerveIic_inr (γ : Ordinal.{u}) :
    simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Set.Iic γ)) ≫ zeroConeToNerveIic γ =
      𝟙 (nerve (Set.Iic γ)) := by
  have hInr : simplicialJoinInr (nerve (ULift.{u + 1} (Fin 1))) (nerve (Set.Iic γ)) ≫
      (nerveJoinIso (ULift.{u + 1} (Fin 1)) (Set.Iic γ)).inv =
      nerveMap (Join.inclRight (ULift.{u + 1} (Fin 1)) (Set.Iic γ)) :=
    nerveJoinIso_inr (ULift.{u + 1} (Fin 1)) (Set.Iic γ)
  dsimp only [zeroConeToNerveIic]
  rw [← Category.assoc, HigherToposTheory.simplicialJoinInr_naturality, Category.id_comp,
    ← Category.assoc, hInr]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem zeroConeToNerveIic_vertex_edge (γ : Ordinal.{u}) (x : Set.Iic γ) :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (nerveIicVertex γ x)) ≫
      zeroConeToNerveIic γ =
    nerveIicEdge (α := γ) (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := x) (Subtype.mk_le_mk.2 zero_le) := by
  apply SSet.yonedaEquiv.injective
  rw [nerveIicEdge, Equiv.apply_symm_apply]
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  fin_cases i
  · have h1 : stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl.symm
    have hstep : stdSimplex.δ (1 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (nerveIicVertex γ x)) ≫
        zeroConeToNerveIic γ = SSet.const (nerveIicVertex γ ⟨0, Set.mem_Iic.2 zero_le⟩) := by
      rw [← Category.assoc, ← Category.assoc, h1,
        HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp,
        zeroConeToNerveIic_inl]
    have hv := congrArg SSet.yonedaEquiv hstep
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hv
    exact congrArg (fun a : (nerve (Set.Iic γ)) _⦋0⦌ ↦ a.obj 0) hv
  · have h0 : stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq]
      exact LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr.symm
    have hstep : stdSimplex.δ (0 : Fin 2) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (nerveIicVertex γ x)) ≫
        zeroConeToNerveIic γ = SSet.const (nerveIicVertex γ x) := by
      rw [← Category.assoc, ← Category.assoc, h0,
        HigherToposTheory.simplicialJoinInr_naturality, Category.assoc,
        zeroConeToNerveIic_inr, Category.comp_id]
    have hv := congrArg SSet.yonedaEquiv hstep
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at hv
    exact congrArg (fun a : (nerve (Set.Iic γ)) _⦋0⦌ ↦ a.obj 0) hv

/-- **Transfinite composition in a strongly saturated class.** If `D : nerve (Set.Iic α) ⟶ X`
has all successor edges in a strongly saturated class `S` and is a colimit cone at every nonzero
limit ordinal `γ ≤ α`, then the composite edge `D(0) ⟶ D(α)` belongs to `S`. -/
theorem transfiniteDiagram_edge_mem_of_isStronglySaturated
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : LocalEquivalences.IsStronglySaturated.{u + 1, u} S)
    {α : Ordinal.{u}} (D : nerve (Set.Iic α) ⟶ X)
    (hSucc : ∀ (β : Ordinal.{u}) (hβ : β < α),
      nerveIicEdge (α := α) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
        (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫ D ∈ S)
    (hLim : ∀ (γ : Ordinal.{u}) (hγ : γ ≤ α), Order.IsSuccLimit γ →
      IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ D)) :
    nerveIicEdge (α := α) (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := ⟨α, Set.mem_Iic.2 le_rfl⟩)
      (Subtype.mk_le_mk.2 zero_le) ≫ D ∈ S := by
  have hInit : HasInitialObject X := hasInitialObject_of_admitsSmallColimits hX
  suffices h : ∀ (β : Ordinal.{u}) (hβ : β ≤ α),
      nerveIicEdge (α := α) (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := ⟨β, Set.mem_Iic.2 hβ⟩)
        (Subtype.mk_le_mk.2 zero_le) ≫ D ∈ S from h α le_rfl
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro h0
    apply hS.mem_of_isEquivalenceEdge hInit
    have hdeg : nerveIicEdge (α := α) (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := ⟨0, Set.mem_Iic.2 h0⟩)
        (Subtype.mk_le_mk.2 zero_le) =
        stdSimplex.σ (0 : Fin 1) ≫ SSet.const (nerveIicVertex α ⟨0, Set.mem_Iic.2 zero_le⟩) := by
      apply SSet.yonedaEquiv.injective
      rw [nerveIicEdge, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp,
        SSet.yonedaEquiv_const]
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      fin_cases i <;> rfl
    rw [hdeg, Category.assoc, SSet.const_comp]
    let x₀ := D.app (op ⦋0⦌) (nerveIicVertex α ⟨0, Set.mem_Iic.2 zero_le⟩)
    change IsIso (SSet.HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const x₀))))
    have hσ : SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ SSet.const x₀) = X.σ 0 x₀ := by
      rw [stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have hEq : ∀ {a b : X _⦋0⦌} (ha : a = x₀) (hb : b = x₀) (e : X.Edge a b),
        e.edge = (Edge.id x₀).edge → IsIso (SSet.HomotopyCategory.homMk e) := by
      rintro _ _ rfl rfl e he
      rw [Edge.ext he, SSet.HomotopyCategory.homMk_id]; infer_instance
    refine hEq ?_ ?_ _ hσ
    · rw [hσ]; exact ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := 0)) x₀
    · rw [hσ]; exact ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := 0)) x₀
  | add_one δ ih =>
    intro hδs
    have hδs' : Order.succ δ ≤ α := by simpa only [Order.succ_eq_add_one] using hδs
    have hδ : δ < α := lt_of_lt_of_le (Order.lt_succ δ) hδs'
    let σ : (Δ[2] : SSet.{u + 1}) ⟶ X :=
      nerveIicTriangle (α := α) (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := ⟨δ, Set.mem_Iic.2 hδ.le⟩)
        (δ := ⟨Order.succ δ, Set.mem_Iic.2 hδs'⟩) (Subtype.mk_le_mk.2 zero_le) (Order.le_succ δ) ≫ D
    have h23 := (hS.twoOfThree σ).1
    have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ =
        nerveIicEdge (α := α) (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := ⟨δ, Set.mem_Iic.2 hδ.le⟩)
          (Subtype.mk_le_mk.2 zero_le) ≫ D := by
      dsimp only [σ]; rw [← Category.assoc, nerveIicTriangle_δ_two]
    have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
        nerveIicEdge (α := α) (β := ⟨δ, Set.mem_Iic.2 hδ.le⟩) (γ := ⟨Order.succ δ, Set.mem_Iic.2 hδs'⟩)
          (Order.le_succ δ) ≫ D := by
      dsimp only [σ]; rw [← Category.assoc, nerveIicTriangle_δ_zero]
    have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
        nerveIicEdge (α := α) (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := ⟨Order.succ δ, Set.mem_Iic.2 hδs'⟩)
          (Subtype.mk_le_mk.2 zero_le) ≫ D := by
      dsimp only [σ]; rw [← Category.assoc, nerveIicTriangle_δ_one]
    have hres := h23 (hδ₂ ▸ ih hδ.le) (hδ₀ ▸ hSucc δ hδ)
    rw [hδ₁] at hres
    simpa only [Order.succ_eq_add_one] using hres
  | limit γ hγlim ih =>
    intro hγ
    have hγ_pos : 0 < γ := pos_iff_ne_zero.2 hγlim.ne_bot
    let x₀ : X _⦋0⦌ := D.app (op ⦋0⦌) (nerveIicVertex α ⟨0, Set.mem_Iic.2 zero_le⟩)
    let D_γ : nerve (Set.Iic γ) ⟶ X := nerveIicInclusion hγ ≫ D
    have hD_γ_0 : D_γ.app (op ⦋0⦌) (nerveIicVertex γ ⟨0, Set.mem_Iic.2 zero_le⟩) = x₀ := by
      dsimp only [D_γ, x₀]
      simp only [NatTrans.comp_app, types_comp_apply, nerveIicInclusion_vertex]
    let K := nerve (Set.Iio γ)
    let liftMap : simplicialJoin (Δ[0] : SSet.{u + 1}) (simplicialRightCone K) ⟶ X :=
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (nerveIicRightConeIso γ).hom) ≫
        zeroConeToNerveIic γ ≫ D_γ
    have hlift_inl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (simplicialRightCone K) ≫ liftMap =
        SSet.const x₀ := by
      dsimp only [liftMap]
      rw [← Category.assoc, ← Category.assoc,
        HigherToposTheory.simplicialJoinInl_naturality, Category.id_comp,
        zeroConeToNerveIic_inl, SSet.const_comp, hD_γ_0]
    let q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x₀) :=
      (simplicialUndercategoryHomEquiv (SSet.const (X := Δ[0]) x₀) (simplicialRightCone K)).symm
        ⟨liftMap, hlift_inl⟩
    have hq_proj : q ≫ simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x₀) =
        (nerveIicRightConeIso γ).hom ≫ D_γ := by
      rw [simplicialUndercategoryProjection_homEquiv]
      dsimp only [q]
      rw [Equiv.apply_symm_apply]
      dsimp only [liftMap]
      rw [← Category.assoc, ← Category.assoc,
        HigherToposTheory.simplicialJoinInr_naturality,
        Category.assoc (nerveIicRightConeIso γ).hom, zeroConeToNerveIic_inr, Category.comp_id]
    have hq_colim : IsColimitDiagram q := by
      refine (isColimitDiagram_iff_comp_of_isLeftFibration _
        (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x₀))
        (isWeaklyContractible_nerve_Iio hγ_pos) q).2 ?_
      rw [hq_proj]
      exact hLim γ hγ hγlim
    have hunder_edge (v : (simplicialRightCone K) _⦋0⦌) (y : Set.Iic γ)
        (hy : (nerveIicRightConeIso γ).hom.app (op ⦋0⦌) v = nerveIicVertex γ y) :
        LocalEquivalences.undercategoryEdge (q.app (op ⦋0⦌) v) =
          nerveIicEdge (α := α) (β := ⟨0, Set.mem_Iic.2 zero_le⟩)
            (γ := ⟨y.1, Set.mem_Iic.2 (y.2.trans hγ)⟩) (Subtype.mk_le_mk.2 zero_le) ≫ D := by
      rw [LocalEquivalences.undercategoryEdge, simplicialUndercategoryVertexEquiv_apply_val]
      have hv : SSet.yonedaEquiv.symm (q.app (op ⦋0⦌) v) = SSet.const v ≫ q := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      rw [hv, simplicialUndercategoryHomEquiv_naturality]
      dsimp only [q]
      rw [Equiv.apply_symm_apply]
      dsimp only [liftMap]
      have hmap : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const (X := Δ[0]) v) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (nerveIicRightConeIso γ).hom) =
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ SSet.const (X := Δ[0]) (nerveIicVertex γ y)) := by
        rw [← simplicialJoinBifunctor.map_comp]
        exact congrArg simplicialJoinBifunctor.map
          (Prod.ext (Category.id_comp _) ((SSet.const_comp _ _).trans (congrArg SSet.const hy)))
      rw [← Category.assoc (simplicialJoinBifunctor.map _), hmap,
        ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv,
        zeroConeToNerveIic_vertex_edge]
      dsimp only [D_γ]
      rw [← Category.assoc, nerveIicEdge_comp_inclusion]
    have hVert : ∀ k : K _⦋0⦌,
        LocalEquivalences.undercategoryEdge
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k) ∈ S := by
      intro k
      let y : Set.Iio γ := k.obj 0
      have hk : k = nerveIioVertex γ y := ComposableArrows.ext₀ rfl
      have hy : (nerveIicRightConeIso γ).hom.app (op ⦋0⦌)
          ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) =
          nerveIicVertex γ ⟨y.1, Set.mem_Iic.2 y.2.le⟩ := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (nerveIicRightConeIso_inl γ)
          (op ⦋0⦌)) k
        exact h1.trans (ComposableArrows.ext₀ rfl)
      rw [NatTrans.comp_app, types_comp_apply, hunder_edge _ ⟨y.1, Set.mem_Iic.2 y.2.le⟩ hy]
      exact ih y.1 y.2 (y.2.le.trans hγ)
    have hApex := hS.undercategory_colimit hInit (small_nerve_Iio γ) q hq_colim hVert
    have hApex_y : (nerveIicRightConeIso γ).hom.app (op ⦋0⦌) (simplicialRightConeVertex K) =
        nerveIicVertex γ ⟨γ, Set.mem_Iic.2 le_rfl⟩ := by
      have h1 := congrArg SSet.yonedaEquiv (nerveIicRightConeIso_inr γ)
      rw [SSet.yonedaEquiv_const] at h1
      exact h1
    rw [hunder_edge (simplicialRightConeVertex K) ⟨γ, Set.mem_Iic.2 le_rfl⟩ hApex_y] at hApex
    exact hApex

end

end HigherToposTheory
