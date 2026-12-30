module

import HigherToposTheory.Chapter7.UnaryOMinimalTypeSpace
import HigherToposTheory.Chapter7.PureOrderTypeSpaceBound

open Set Topology TopologicalSpace FirstOrder Language Language.Theory HigherToposTheory
open scoped FirstOrder
open HigherToposTheory.FormulaLoci

namespace Examples.UnaryOMinimalTypeSpace

private abbrev L := Language.order[[Unit]]
private local instance : L.IsOrdered := ⟨Sum.inl Language.orderRel.le⟩
private abbrev T : L.Theory := L.dlo
private abbrev h (M : Models.{0, 0, 0} T) : (M : Type _) ⊨ L.dlo := inferInstance

private local instance : Language.order.Structure ℚ := Language.orderStructure ℚ
private local instance : (constantsOn Unit).Structure ℚ := constantsOn.structure (fun _ => 0)
private local instance : L.Structure ℚ :=
  inferInstanceAs ((Language.order.sum (constantsOn Unit)).Structure ℚ)
private local instance : L.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩

private def M0 : Models.{0, 0, 0} T := ModelType.of T ℚ

private def c : L.Constants := Language.order.con ()
private def ray : L.Formula (Fin 1) := (Term.var (.inl 0)).lt c.term

private theorem ray_realize (M : Models.{0, 0, 0} T) :
    letI := modelOrderFromDLO T h M
    ∀ a : Fin 1 → M, ray.Realize a ↔ a 0 < (c : M) := by
  let := modelOrderFromDLO T h M
  let : L.OrderedStructure M := by
    change @L.OrderedStructure M _ (L.leOfStructure M) _
    infer_instance
  intro a
  simp [ray, Formula.Realize]

private theorem ray_open (M : Models.{0, 0, 0} T) :
    (orderedTupleTop T h M).IsOpen (locus T ray M) := by
  let := modelOrderFromDLO T h M
  let : TopologicalSpace M := Preorder.topology M
  let : OrderTopology M := ⟨rfl⟩
  let : TopologicalSpace (Fin 1 → M) := orderedTupleTop T h M
  change IsOpen (locus T ray M)
  have e : locus T ray M = (fun a : Fin 1 → M => a 0) ⁻¹' Iio (c : M) := by
    ext a
    exact ray_realize M a
  rw [e]
  exact isOpen_Iio.preimage (continuous_apply 0)

private theorem ray_image (M : Models.{0, 0, 0} T) :
    let := modelOrderFromDLO T h M
    let : TopologicalSpace M := Preorder.topology M
    (Homeomorph.funUnique (Fin 1) M) '' locus T ray M = Iio (c : M) := by
  let := modelOrderFromDLO T h M
  let : TopologicalSpace M := Preorder.topology M
  let e := Homeomorph.funUnique (Fin 1) M
  have trace : locus T ray M = e ⁻¹' Iio (c : M) := by
    ext a
    exact ray_realize M a
  change e '' locus T ray M = Iio (c : M)
  rw [trace, image_preimage_eq _ e.surjective]

/-- The distinguished constant is interpreted as zero in the actual rational model. -/
example : (c : M0) = (0 : ℚ) := rfl

/-- Naming one constant in the language of dense linear orders prevents Heyting dimension zero
on its actual coarse space of unary complete types. The strict ray defined by the variable and
the named constant is open in every model and fails to be closed in the rational model. -/
private theorem dim_not_zero :
    ¬ @HasHeytingDimLE (T.CompleteType (Fin 1)) (coarseTypes T h)
      ((0 : Ordinal.{0}) : WithBot Ordinal) :=
  not_dimZero_of_modelwise_ray T h ray ray_open M0 (c : M0) (Or.inl (ray_image M0))

open HigherToposTheory.OrderedFrontierRank
open HigherToposTheory.OrderComparisonFrontiers
open HigherToposTheory.OrderFormulaBinders
open HigherToposTheory.PureOrderFormulaLoci
open HigherToposTheory.OrderComparisonProjection

private theorem unary_cut {M : Type*} [LinearOrder M] {S : Set (Fin 1 → M)}
    (hS : OrderCut (Fin 1) M S) : UnaryCells ((fun x : M => fun _ : Fin 1 => x) ⁻¹' S) := by
  induction hS with
  | empty => exact UnaryCells.empty
  | atom l r =>
    cases l with
    | inl i =>
      cases r with
      | inl j =>
        convert (UnaryCells.empty : UnaryCells (∅ : Set M)) using 1
        ext x
        simp [cut, valAt]
      | inr b => exact UnaryCells.Iio b
    | inr a =>
      cases r with
      | inl j => exact UnaryCells.Ioi a
      | inr b =>
        by_cases hab : a < b
        · convert (UnaryCells.univ : UnaryCells (Set.univ : Set M)) using 1
          ext x
          simp [cut, valAt, hab]
        · convert (UnaryCells.empty : UnaryCells (∅ : Set M)) using 1
          ext x
          simp [cut, valAt, hab]
  | compl _ ih => exact ih.compl
  | union _ _ ih jh => exact ih.union jh

private theorem unary_model_locus (M : Models.{0, 0, 0} T) (φ : L.Formula (Fin 1)) :
    let := modelOrderFromDLO T h M
    let : TopologicalSpace M := Preorder.topology M
    UnaryCells ((Homeomorph.funUnique (Fin 1) M) '' locus T φ M) := by
  let : (M : Type _) ⊨ L.dlo := h M
  let := modelOrderFromDLO T h M
  let : L.OrderedStructure M := by
    change @L.OrderedStructure M _ (L.leOfStructure M) _
    infer_instance
  let : Language.order.Structure M := (Language.lhomWithConstants Language.order Unit).reduct M
  let : (Language.lhomWithConstants Language.order Unit).IsExpansionOn M := inferInstance
  let : Language.order.OrderedStructure M := ⟨fun a => by
    change Language.Structure.RelMap (Language.leSymb : L.Relations 2) a ↔ _
    exact Language.relMap_leSymb a⟩
  let : NoBotOrder M := Language.noBotOrder_of_dlo (L := L) (M := (M : Type _))
  let : NoTopOrder M := Language.noTopOrder_of_dlo (L := L) (M := (M : Type _))
  let : NoMinOrder M := ⟨fun x => by simpa only [not_le] using exists_not_ge x⟩
  let : NoMaxOrder M := ⟨fun x => by simpa only [not_le] using exists_not_le x⟩
  let : DenselyOrdered M := Language.denselyOrdered_of_dlo (L := L) (M := (M : Type _))
  let : TopologicalSpace M := Preorder.topology M
  let φ' : Language.order.Formula (Unit ⊕ Fin 1) := BoundedFormula.constantsVarsEquiv φ
  let σ : Env (Fin 1) M (Unit ⊕ Fin 1) 0 :=
    Sum.elim (Sum.elim (fun a => Sum.inr (↑(Language.order.con a) : M)) Sum.inl) Fin.elim0
  have hcut := bounded_locus dlo_gap φ' σ
  have hloc : locus T φ M = {x | BoundedFormula.Realize φ' (freeVals σ x) (boundVals σ x)} := by
    ext x
    have hv : freeVals σ x = Sum.elim (fun a : Unit => (↑(Language.order.con a) : M)) x := by
      funext a
      cases a <;> rfl
    have hb : boundVals σ x = default := Subsingleton.elim _ _
    change φ.Realize x ↔ BoundedFormula.Realize φ' (freeVals σ x) (boundVals σ x)
    rw [hv, hb]
    exact BoundedFormula.realize_constantsVarsEquiv.symm
  let e := Homeomorph.funUnique (Fin 1) M
  change UnaryCells (e '' locus T φ M)
  rw [hloc]
  have eqimg : e '' {x | BoundedFormula.Realize φ' (freeVals σ x) (boundVals σ x)} =
      (fun z : M => fun _ : Fin 1 => z) ⁻¹'
        {x | BoundedFormula.Realize φ' (freeVals σ x) (boundVals σ x)} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      change (fun _ : Fin 1 => e v) ∈
        {x | BoundedFormula.Realize φ' (freeVals σ x) (boundVals σ x)}
      have hv' : (fun _ : Fin 1 => e v) = v := by
        funext i
        change v 0 = v i
        rw [Subsingleton.elim i 0]
      rw [hv']
      exact hv
    · intro hx
      exact ⟨fun _ => x, hx, rfl⟩
  rw [eqimg]
  exact unary_cut hcut

/-- The actual coarse space of unary complete types for dense linear orders with a named
constant has Heyting dimension at most one and does not have dimension at most zero. The upper
bound follows from the unary cells of actual formula realizations in every model, and the
lower bound follows from the named strict ray. -/
example :
    @HasHeytingDimLE (T.CompleteType (Fin 1)) (coarseTypes T h)
      ((1 : Ordinal.{0}) : WithBot Ordinal) ∧
    ¬ @HasHeytingDimLE (T.CompleteType (Fin 1)) (coarseTypes T h)
      ((0 : Ordinal.{0}) : WithBot Ordinal) :=
  ⟨unary_typeSpace_dimension_le_one_of_cells T h (fun M φ ↦ unary_model_locus M φ),
    dim_not_zero⟩

end Examples.UnaryOMinimalTypeSpace
