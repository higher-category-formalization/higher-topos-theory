module

public import HigherToposTheory.Chapter7.FormulaLoci
public import Mathlib.ModelTheory.Order
public import Mathlib.Topology.Order.Basic

/-!
# Ordered-model uniform interior formulas (HTT Example 7.2.4.21, prerequisite)

Constructs a uniform first-order formula `orderedInteriorFormula φ` defining the interior of the
realization locus of `φ` in every endpoint-free ordered structure of an ordered language `L` over
finitely many coordinates `α`. Derives `IsHeytingSpace` for `T.CompleteType α` with the coarse
ordered-tuple topology whenever every model of `T` satisfies `L.dlo`.

Source: Lurie, *Higher Topos Theory* (IAS April 2017), Example 7.2.4.21, printed p. 748 /
PDF p. 766. Source handoff: Hub #3678. Does not assert o-minimal dimension/frontier bounds or
semialgebraic-variety results.
-/

@[expose] public section

open Set Topology Filter FirstOrder Language Language.Theory
open scoped FirstOrder

namespace HigherToposTheory.FormulaLoci

universe u v w
variable {L : Language.{u, v}} [L.IsOrdered]
variable {α : Type w} [Finite α]

def atomLt {β : Type*} (i j : β) : L.Formula β :=
  (Term.var (.inl i)).lt (Term.var (.inl j))

@[simp]
theorem realize_atomLt {M : Type*} [L.Structure M] [Preorder M] [L.OrderedStructure M]
    {β : Type*} (i j : β) (v : β → M) :
    (atomLt (L := L) i j).Realize v ↔ v i < v j := by
  simp [atomLt, Formula.Realize]

noncomputable def box {β : Type*} (a x b : α → β) : L.Formula β :=
  Formula.iInf fun i => atomLt (a i) (x i) ⊓ atomLt (x i) (b i)

@[simp]
theorem realize_box {M : Type*} [L.Structure M] [Preorder M] [L.OrderedStructure M]
    {β : Type*} (a x b : α → β) (v : β → M) :
    (box (L := L) a x b).Realize v ↔ ∀ i, v (a i) < v (x i) ∧ v (x i) < v (b i) := by
  simp [box]

noncomputable def orderedInteriorFormula (φ : L.Formula α) : L.Formula α :=
  let a : α → α ⊕ (α ⊕ α) := fun i => .inr (.inl i)
  let b : α → α ⊕ (α ⊕ α) := fun i => .inr (.inr i)
  (box a Sum.inl b ⊓ ((box (Sum.inl ∘ a) Sum.inr (Sum.inl ∘ b)).imp
      (φ.relabel Sum.inr)).iAlls α).iExs (α ⊕ α)

theorem realize_orderedInteriorFormula {M : Type*} [L.Structure M] [Preorder M]
    [L.OrderedStructure M] (φ : L.Formula α) (x : α → M) :
    (orderedInteriorFormula φ).Realize x ↔ ∃ a b : α → M,
      (∀ i, a i < x i ∧ x i < b i) ∧ (∀ y, (∀ i, a i < y i ∧ y i < b i) → φ.Realize y) := by
  simp only [orderedInteriorFormula, Formula.realize_iExs, Formula.realize_inf, realize_box,
    Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel, Function.comp_apply,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨ab, hx, hall⟩
    exact ⟨ab ∘ Sum.inl, ab ∘ Sum.inr, hx, hall⟩
  · rintro ⟨a, b, hx, hall⟩
    exact ⟨Sum.elim a b, hx, hall⟩

theorem mem_interior_iff_ordered_box {M : Type*} [LinearOrder M] [NoMinOrder M] [NoMaxOrder M]
    [TopologicalSpace M] [OrderTopology M] (s : Set (α → M)) (x : α → M) :
    x ∈ interior s ↔ ∃ a b : α → M, (∀ i, a i < x i ∧ x i < b i) ∧
      ∀ y, (∀ i, a i < y i ∧ y i < b i) → y ∈ s := by
  rw [mem_interior_iff_mem_nhds, nhds_pi]
  constructor
  · intro h
    obtain ⟨I, _, t, ht, hsub⟩ := Filter.mem_pi.mp h
    choose a b hx hab using fun i => mem_nhds_iff_exists_Ioo_subset.mp (ht i)
    exact ⟨a, b, hx, fun y hy => hsub (fun i _ => hab i (hy i))⟩
  · rintro ⟨a, b, hx, hsub⟩
    apply Filter.mem_of_superset (Filter.pi_mem_pi Set.finite_univ
      (fun i _ => Ioo_mem_nhds (hx i).1 (hx i).2))
    intro y hy
    exact hsub y (fun i => hy i (Set.mem_univ i))

theorem orderedInteriorFormula_locus {M : Type*} [L.Structure M] [LinearOrder M]
    [L.OrderedStructure M] [NoMinOrder M] [NoMaxOrder M] [TopologicalSpace M] [OrderTopology M]
    (φ : L.Formula α) :
    {x : α → M | (orderedInteriorFormula φ).Realize x} = interior {x : α → M | φ.Realize x} := by
  ext x
  exact (realize_orderedInteriorFormula φ x).trans
    (mem_interior_iff_ordered_box {y : α → M | φ.Realize y} x).symm

theorem orderedModelTypes_areHeyting (T : L.Theory)
    [∀ M : Models.{u, v, w} T, LinearOrder M]
    [∀ M : Models.{u, v, w} T, L.OrderedStructure M]
    [∀ M : Models.{u, v, w} T, NoMinOrder M]
    [∀ M : Models.{u, v, w} T, NoMaxOrder M]
    [∀ M : Models.{u, v, w} T, TopologicalSpace M]
    [∀ M : Models.{u, v, w} T, OrderTopology M] :
    @HigherToposTheory.IsHeytingSpace (T.CompleteType α)
      (typeTopology T (fun M => inferInstanceAs (TopologicalSpace (α → M)))) := by
  apply isHeytingSpace_of_definable_interiors
  intro φ
  exact ⟨orderedInteriorFormula φ, fun _ => orderedInteriorFormula_locus φ⟩

noncomputable abbrev modelOrderFromDLO (T : L.Theory)
    (h : ∀ M : Models.{u, v, w} T, (M : Type _) ⊨ L.dlo) (M : Models.{u, v, w} T) :
    LinearOrder M := by
  classical
  letI : (M : Type _) ⊨ L.dlo := h M
  exact L.linearOrderOfModels M

noncomputable abbrev orderedTupleTop (T : L.Theory)
    (h : ∀ M : Models.{u, v, w} T, (M : Type _) ⊨ L.dlo) : ModelTop T (α := α) := fun M => by
  letI := modelOrderFromDLO T h M
  letI : TopologicalSpace M := Preorder.topology M
  exact inferInstanceAs (TopologicalSpace (α → M))

theorem modelwise_interior_locus (T : L.Theory)
    (h : ∀ M : Models.{u, v, w} T, (M : Type _) ⊨ L.dlo) (φ : L.Formula α)
    (M : Models.{u, v, w} T) :
    locus T (orderedInteriorFormula φ) M = @interior _ (orderedTupleTop T h M) (locus T φ M) := by
  let : (M : Type _) ⊨ L.dlo := h M
  let := modelOrderFromDLO T h M
  let : L.OrderedStructure M := by
    change @L.OrderedStructure M _ (L.leOfStructure M) _
    infer_instance
  let : NoBotOrder M := Language.noBotOrder_of_dlo (L := L) (M := (M : Type _))
  let : NoTopOrder M := Language.noTopOrder_of_dlo (L := L) (M := (M : Type _))
  let : NoMinOrder M := ⟨fun x => by simpa only [not_le] using exists_not_ge x⟩
  let : NoMaxOrder M := ⟨fun x => by simpa only [not_le] using exists_not_le x⟩
  let : TopologicalSpace M := Preorder.topology M
  let : OrderTopology M := ⟨rfl⟩
  exact orderedInteriorFormula_locus φ

theorem uniformlyOpen_iff_entails_interior (T : L.Theory)
    (h : ∀ M : Models.{u, v, w} T, (M : Type _) ⊨ L.dlo) (φ : L.Formula α) :
    (∀ M : Models.{u, v, w} T, (orderedTupleTop T h M).IsOpen (locus T φ M)) ↔
      T ⊨ᵇ (φ.imp (orderedInteriorFormula φ)) := by
  rw [Theory.models_formula_iff]
  constructor
  · intro ho M x
    apply Formula.realize_imp.mpr
    intro hx
    change x ∈ locus T (orderedInteriorFormula φ) M
    rw [modelwise_interior_locus T h]
    let : TopologicalSpace (α → M) := orderedTupleTop T h M
    exact (subset_interior_iff_isOpen.mpr (ho M)) hx
  · intro hall M
    let : TopologicalSpace (α → M) := orderedTupleTop T h M
    apply subset_interior_iff_isOpen.mp
    rw [← modelwise_interior_locus T h]
    intro x hx
    exact Formula.realize_imp.mp (hall M x) hx

theorem typesOfModelsOfDLO_areHeyting (T : L.Theory)
    (h : ∀ M : Models.{u, v, w} T, (M : Type _) ⊨ L.dlo) :
    @HigherToposTheory.IsHeytingSpace (T.CompleteType α)
      (typeTopology T (orderedTupleTop T h)) := by
  apply isHeytingSpace_of_definable_interiors
  intro φ
  exact ⟨orderedInteriorFormula φ, modelwise_interior_locus T h φ⟩

end HigherToposTheory.FormulaLoci
