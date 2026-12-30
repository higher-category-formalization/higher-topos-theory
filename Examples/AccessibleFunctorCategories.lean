module

import HigherToposTheory.Chapter5.AccessibleFunctorCategories
import HigherToposTheory.Chapter5.AbelianGroupIndCompletion
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter5.IndOrdinaryCategories
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Ext
import Mathlib.Order.Cofinal

/-!
# Examples and discriminating witnesses for HTT Notation 5.4.2.12

1. **Positive witnesses on non-trivial accessible poset nerves (`boolNerve` and
   `boolLatticeNerve`)**:
   - `boolNerve = nerve (ULift.{1, 0} Bool)` (2 objects `false < true`, non-discrete) and
     `boolLatticeNerve = nerve (ULift.{1, 0} (Set (Fin 2)))` (4-element Boolean lattice) are
     both genuinely accessible quasicategories (`IsAccessibleQuasicategory.{0, 1}`).
   - We exhibit two distinct non-identity, non-constant accessible functors
     `inclZero : boolNerve ⟶ boolLatticeNerve` (`false ↦ ∅`, `true ↦ {0}`) and
     `unionOne : boolLatticeNerve ⟶ boolLatticeNerve` (`S ↦ S ∪ {1}`).
   - We verify that `inclZero` and `inclZero ≫ unionOne` are distinct vertices in
     `accessibleFunctors.{0, 1} boolNerve boolLatticeNerve`, that `accessibleFunctorsComp`
     composes `(inclZero, unionOne)` to `inclZero ≫ unionOne`, and that there is a non-trivial
     natural transformation (edge in `Fun^A`) from `inclZero` to `inclZero ≫ unionOne`.
2. **Negative control between genuinely accessible ∞-categories (`abNerve ⟶ abNerve`)**:
   - We prove that for every small quasicategory `A : SSet.{0}` and regular cardinal `κ`,
     `indObjects A κ` is accessible (`IsAccessibleQuasicategory.{0, 1}`), and deduce via
     a small skeleton `SmallFGAb` of finitely generated `ℤ`-modules,
     `indFinitelyGeneratedToAbelianGroups`, and `exists_isCategoricalEquivalence_indObjects_nerve_ind`
     that `abNerve = nerve (ULiftHom.{1} AddCommGrpCat.{0})` is accessible
     (`IsAccessibleQuasicategory.{0, 1} abNerve`).
   - While `𝟙 abNerve` belongs to `accessibleFunctors.{0, 1} abNerve abNerve`, the free-abelian-
     group-on-powerset functor `freePowersetAb : A ↦ (Set A →₀ ℤ)` fails to preserve
     `κ`-filtered colimits for **every** `0`-small regular cardinal `κ` (witnessed on the
     `κ`-filtered chain `{β : κ.ord.ToType // β < α} →₀ ℤ`), and is therefore excluded from
     `accessibleFunctors.{0, 1} abNerve abNerve`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AccessibleFunctors
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Cardinal CategoryTheory.Join CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.AccessibleFunctorCategories

noncomputable section

/-! ### Part 1: Positive witnesses on non-trivial accessible poset nerves -/

/-- The lifted 2-element chain `{false < true}` in `Type 1`. -/
abbrev LiftedBool : Type 1 := ULift.{1, 0} Bool

/-- The lifted 4-element Boolean lattice `Set (Fin 2)` in `Type 1`. -/
abbrev LiftedBoolLattice : Type 1 := ULift.{1, 0} (Set (Fin 2))

private instance : PartialOrder LiftedBool := Equiv.ulift.partialOrder
private instance : PartialOrder LiftedBoolLattice := Equiv.ulift.partialOrder

/-- The nerve of `{false < true}` in `SSet.{1}`. -/
abbrev boolNerve : SSet.{1} := nerve LiftedBool

/-- The nerve of `Set (Fin 2)` in `SSet.{1}`. -/
abbrev boolLatticeNerve : SSet.{1} := nerve LiftedBoolLattice

private theorem isAccessible_smallFinitePoset (P : Type 0) [PartialOrder P] [Finite P] :
    IsAccessibleQuasicategory.{0, 1} (nerve (ULift.{1, 0} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1, 0} P)) :=
    ⟨nerve (ULift.{1, 0} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1, 0} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    rw [HasCardinalLT]
    exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite P)
  exact ⟨hLoc, Cardinal.aleph0.{0},
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)⟩

theorem isAccessible_boolNerve : IsAccessibleQuasicategory.{0, 1} boolNerve :=
  isAccessible_smallFinitePoset Bool

theorem isAccessible_boolLatticeNerve : IsAccessibleQuasicategory.{0, 1} boolLatticeNerve :=
  isAccessible_smallFinitePoset (Set (Fin 2))

/-- Monotone map `false ↦ ∅`, `true ↦ {0}`. -/
def inclZeroOrderHom : LiftedBool →o LiftedBoolLattice where
  toFun b := ULift.up (if b.down then ({0} : Set (Fin 2)) else ∅)
  monotone' a b hab := by
    change (if a.down then ({0} : Set (Fin 2)) else ∅) ⊆
      (if b.down then ({0} : Set (Fin 2)) else ∅)
    cases ha : a.down <;> cases hb : b.down
    · exact subset_rfl
    · exact Set.empty_subset _
    · exfalso
      have h : a.down ≤ b.down := hab
      rw [ha, hb] at h
      exact Bool.false_ne_true (le_antisymm (Bool.false_le true) h)
    · exact subset_rfl

/-- Monotone map `S ↦ S ∪ {1}`. -/
def unionOneOrderHom : LiftedBoolLattice →o LiftedBoolLattice where
  toFun S := ULift.up (S.down ∪ {1})
  monotone' _ _ h := Set.union_subset_union_left {1} h

/-- Non-identity, non-constant functor `boolNerve ⟶ boolLatticeNerve`. -/
def inclZero : boolNerve ⟶ boolLatticeNerve :=
  nerveMap inclZeroOrderHom.monotone.functor

/-- Non-identity, non-constant endofunctor `boolLatticeNerve ⟶ boolLatticeNerve`. -/
def unionOne : boolLatticeNerve ⟶ boolLatticeNerve :=
  nerveMap unionOneOrderHom.monotone.functor

private theorem isAccessibleFunctor_of_finitePosetMap {P Q : Type 0} [PartialOrder P]
    [PartialOrder Q] [Finite P] (f : ULift.{1, 0} P →o ULift.{1, 0} Q) :
    IsAccessibleFunctor.{0, 1} (nerveMap f.monotone.functor) := by
  have hP : HasCardinalLT (ULift.{1, 0} P) Cardinal.aleph0.{0} := by
    rw [HasCardinalLT]
    have h1 : Cardinal.lift.{0, 1} (#(ULift.{1, 0} P)) = Cardinal.lift.{1, 0} (#P) := by simp
    rw [h1]
    exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite P)
  exact ⟨Cardinal.aleph0.{0},
    (isKappaContinuous_nerveMap Cardinal.isRegular_aleph0 hP f).of_indexSize⟩

theorem isAccessibleFunctor_inclZero : IsAccessibleFunctor.{0, 1} inclZero :=
  isAccessibleFunctor_of_finitePosetMap inclZeroOrderHom

theorem isAccessibleFunctor_unionOne : IsAccessibleFunctor.{0, 1} unionOne :=
  isAccessibleFunctor_of_finitePosetMap unionOneOrderHom

/-- Positive witness: `inclZero` and `inclZero ≫ unionOne` are distinct vertices of
`Fun^A(boolNerve, boolLatticeNerve)`, internal composition matches functor composition, and
there is a natural transformation (edge in `Fun^A`) from `inclZero` to `inclZero ≫ unionOne`. -/
theorem positive_witness_poset_accessibleFunctors :
    let vF := (accessibleFunctorsVertexEquiv.{0, 1} boolNerve boolLatticeNerve).symm
      ⟨inclZero, isAccessibleFunctor_inclZero⟩
    let vG := (accessibleFunctorsVertexEquiv.{0, 1} boolLatticeNerve boolLatticeNerve).symm
      ⟨unionOne, isAccessibleFunctor_unionOne⟩
    let vFG := (accessibleFunctorsVertexEquiv.{0, 1} boolNerve boolLatticeNerve).symm
      ⟨inclZero ≫ unionOne, isAccessibleFunctor_inclZero.comp isAccessibleFunctor_unionOne⟩
    IsAccessibleQuasicategory.{0, 1} boolNerve ∧
      IsAccessibleQuasicategory.{0, 1} boolLatticeNerve ∧
      (accessibleFunctors.{0, 1} boolNerve boolLatticeNerve : SSet.{1}).Quasicategory ∧
      vF ≠ vFG ∧
      (accessibleFunctorsComp.{0, 1} boolNerve boolLatticeNerve boolLatticeNerve).app (op ⦋0⦌)
        ((vF, vG) : ((accessibleFunctors.{0, 1} boolNerve boolLatticeNerve : SSet.{1}) ⊗
          (accessibleFunctors.{0, 1} boolLatticeNerve boolLatticeNerve : SSet.{1})) _⦋0⦌) = vFG ∧
      Nonempty (SSet.Edge vF vFG) := by
  let vF := (accessibleFunctorsVertexEquiv.{0, 1} boolNerve boolLatticeNerve).symm
    ⟨inclZero, isAccessibleFunctor_inclZero⟩
  let vG := (accessibleFunctorsVertexEquiv.{0, 1} boolLatticeNerve boolLatticeNerve).symm
    ⟨unionOne, isAccessibleFunctor_unionOne⟩
  let vFG := (accessibleFunctorsVertexEquiv.{0, 1} boolNerve boolLatticeNerve).symm
    ⟨inclZero ≫ unionOne, isAccessibleFunctor_inclZero.comp isAccessibleFunctor_unionOne⟩
  refine ⟨isAccessible_boolNerve, isAccessible_boolLatticeNerve, inferInstance, ?_, ?_, ?_⟩
  · intro hEq
    have hMap : inclZero = inclZero ≫ unionOne := by
      have h := congrArg (fun v ↦ (accessibleFunctorsVertexEquiv.{0, 1} boolNerve boolLatticeNerve v).val) hEq
      simpa [vF, vFG] using h
    have h0 := congrArg (fun m : boolNerve ⟶ boolLatticeNerve ↦
      (nerveEquiv (m.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up false)))).down) hMap
    change (∅ : Set (Fin 2)) = (∅ : Set (Fin 2)) ∪ {1} at h0
    have hmem : (1 : Fin 2) ∈ (∅ : Set (Fin 2)) := h0 ▸ Set.mem_union_right _ (Set.mem_singleton 1)
    exact Set.notMem_empty (1 : Fin 2) hmem
  · apply (accessibleFunctorsVertexEquiv.{0, 1} boolNerve boolLatticeNerve).injective
    apply Subtype.ext
    have hComp := accessibleFunctorsComp_vertex.{0, 1} boolNerve boolLatticeNerve boolLatticeNerve
      ((vF, vG) : ((accessibleFunctors.{0, 1} boolNerve boolLatticeNerve : SSet.{1}) ⊗
        (accessibleFunctors.{0, 1} boolLatticeNerve boolLatticeNerve : SSet.{1})) _⦋0⦌)
    simpa [vF, vG, vFG] using hComp
  · let Hfun : LiftedBool × Fin 2 ⥤ LiftedBoolLattice :=
      { obj := fun p ↦ if p.2 = 0 then inclZeroOrderHom p.1 else unionOneOrderHom (inclZeroOrderHom p.1)
        map := fun {p q} f ↦ homOfLE (by
          rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
          have hab : a ≤ b := leOfHom f.1
          have hij : i ≤ j := leOfHom f.2
          fin_cases i <;> fin_cases j
          · exact inclZeroOrderHom.monotone hab
          · exact (inclZeroOrderHom.monotone hab).trans Set.subset_union_left
          · exfalso; exact Nat.not_succ_le_zero 0 hij
          · exact unionOneOrderHom.monotone (inclZeroOrderHom.monotone hab))
        map_id := fun _ ↦ Subsingleton.elim _ _
        map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
    let isoProd : boolNerve ⊗ (Δ[1] : SSet.{1}) ⟶ nerve (LiftedBool × Fin 2) :=
      { app := fun d ↦ TypeCat.ofHom fun p ↦
          { obj := fun k ↦ (p.1.obj k, (stdSimplex.objEquiv p.2).toOrderHom k)
            map := fun {i j} f ↦
              (p.1.map f, homOfLE ((stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom f)))
            map_id := fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
            map_comp := fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro p
          exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦
            Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
    let H : SSet.Homotopy inclZero (inclZero ≫ unionOne) :=
      { h := isoProd ≫ nerveMap Hfun
        h₀ := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          change (if ((stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app d x)).toOrderHom k) = 0
            then inclZeroOrderHom (x.obj k) else unionOneOrderHom (inclZeroOrderHom (x.obj k))) =
            inclZeroOrderHom (x.obj k)
          have h0 : (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app d x)).toOrderHom k = 0 := rfl
          rw [h0]
          rfl
        h₁ := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
          refine ComposableArrows.ext (fun k ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
          change (if ((stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app d x)).toOrderHom k) = 0
            then inclZeroOrderHom (x.obj k) else unionOneOrderHom (inclZeroOrderHom (x.obj k))) =
            unionOneOrderHom (inclZeroOrderHom (x.obj k))
          have h1 : (stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app d x)).toOrderHom k = 1 := rfl
          rw [h1]
          rfl
        rel := ((SSet.Subcomplex.isInitialBot (X := boolNerve)).isInitialObj
          (tensorRight (Δ[1] : SSet.{1}))).hom_ext _ _ }
    exact ⟨(accessibleFunctorsEdgeEquiv isAccessibleFunctor_inclZero
      (isAccessibleFunctor_inclZero.comp isAccessibleFunctor_unionOne)).symm H⟩

/-! ### Part 2: Accessibility of `Ind_κ(A)` and `nerve (ULiftHom AddCommGrpCat)` -/

/-- Every `Ind_κ(A)` for a small quasicategory `A : SSet.{0}` and regular cardinal `κ : Cardinal.{0}`
is an accessible ∞-category (`IsAccessibleQuasicategory.{0, 1}`). -/
theorem isAccessible_indObjects (A : SSet.{0}) [A.Quasicategory]
    {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    IsAccessibleQuasicategory.{0, 1} (indObjects A κ : SSet.{1}) := by
  let I := (indObjects A κ : SSet.{1})
  let i : I ⟶ printedPresheaves A := (indObjects A κ).ι
  have hLoc : IsLocallySmallQuasicategory.{0, 1} I := by
    intro x y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι _ x y
    have hEq : rightMappingSpaceMap i x y =
        (rightMappingSpaceIso x y).hom ≫
          LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y ≫
          (rightMappingSpaceIso (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)).inv := by
      have hnat := rightMappingSpaceIso_naturality i x y
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let : IsIso (rightMappingSpaceMap i x y) := by
      rw [hEq]; infer_instance
    let e : rightMappingSpace x y ≅ rightMappingSpace (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y) :=
      asIso (rightMappingSpaceMap i x y)
    obtain ⟨K, hKs, hKk, g, hg⟩ := locallySmall_printedPresheaves A x.val y.val
    exact ⟨K, hKs, hKk, g ≫ e.inv,
      simplicialGeometricWeakEquivalences.comp_mem _ _ hg
        (simplicialGeometricWeakEquivalences.of_isIso e.inv)⟩
  refine ⟨hLoc, κ, hasSmallKappaFilteredColimits_indObjects A hκ,
    (SSet.uliftFunctor.{1, 0}).obj A, (quasicategory_ulift_iff A).2 inferInstance,
    fun _ ↦ Small.mk' Equiv.ulift, printedIndYoneda A hκ,
    printedIndYoneda_isFullyFaithful A hκ,
    fun b ↦ ?_, fun x ↦ ?_⟩
  · rcases b with ⟨a⟩
    exact isKappaCompactObject_printedIndYonedaVertex hκ a
  · let K := printedYonedaDensityIndex A x.val
    let d : K ⟶ (SSet.uliftFunctor.{1, 0}).obj A :=
      PointwiseKanExtension.linkProjection (printedYonedaEmbedding A)
        (SSet.const (X := (Δ[0] : SSet.{1})) x.val)
    let c₀ : simplicialRightCone K ⟶ printedPresheaves A := printedYonedaDensityCone A x.val
    have hSmallK : FunctorToTypes.Small.{0} K := printedYonedaDensityIndex_degreewiseSmall A x.val
    have hFiltK : IsKappaFiltered K κ :=
      (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension x.val).2
        ((mem_indObjects_obj_zero A κ x.val).1 x.property)
    have hRange : Subcomplex.range c₀ ≤ indObjects A κ := by
      unfold indObjects
      apply simplicialJoin_range_le_fullSubcategory
        (fun F ↦ IsIndObject A κ (SSet.HomotopyCategory.objEquiv F))
        (c₀ : simplicialJoin K (Δ[0] : SSet.{1}) ⟶ _)
      · change Subcomplex.range (simplicialRightConeDiagram.app K ≫ c₀) ≤ indObjects A κ
        have hdiag : simplicialRightConeDiagram.app K ≫ c₀ = (d ≫ printedIndYoneda A hκ) ≫ i := by
          rw [printedYonedaDensityCone_diagram, Category.assoc, printedIndYoneda_ι A hκ]
        rw [hdiag]
        exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
      · change Subcomplex.range (simplicialRightConePoint.app K ≫ c₀) ≤ indObjects A κ
        rw [printedYonedaDensityCone_apex]
        apply range_le_fullSubcategory_of_vertices
        intro _
        exact (mem_fullSubcategory_obj_zero _ _).1 x.property
    let c : simplicialRightCone K ⟶ I := Subcomplex.lift c₀ hRange
    have hcι : c ≫ i = c₀ := Subcomplex.lift_ι c₀ hRange
    have hBase : simplicialRightConeDiagram.app K ≫ c = d ≫ printedIndYoneda A hκ := by
      apply (cancel_mono i).1
      rw [Category.assoc, hcι, Category.assoc, printedIndYoneda_ι A hκ]
      exact printedYonedaDensityCone_diagram A x.val
    have hCol : IsColimitDiagram c := by
      have hCol₀ : IsColimitDiagram (c ≫ i) := hcι.symm ▸ isColimitDiagram_printedYonedaDensityCone A x.val
      exact isColimitDiagram_of_fullSubcategory _ c hCol₀
    have hApex : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = x := by
      apply Subtype.ext
      have h1 : c₀.app (op ⦋0⦌) (simplicialRightConeVertex K) = x.val := by
        rw [simplicialRightConeVertex, ← SSet.yonedaEquiv_comp, printedYonedaDensityCone_apex,
          SSet.yonedaEquiv_const]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hcι (op ⦋0⦌))
        (simplicialRightConeVertex K)
      exact h2.trans h1
    exact ⟨K, hSmallK, hFiltK, d, c, hBase, hCol, ⟨eqToIso (congrArg HomotopyCategory.mk hApex)⟩⟩

/-- Small model of finitely generated `ℤ`-modules: pairs `(n, H)` of a rank `n : ℕ` and a
submodule `H ≤ (Fin n → ℤ)`, representing the quotient `(Fin n → ℤ) ⧸ H`. -/
structure SmallFGAb : Type 0 where
  rank : ℕ
  rel : Submodule ℤ (Fin rank → ℤ)

private abbrev SmallFGAb.module (X : SmallFGAb) : FGModuleCat.{0} ℤ :=
  ⟨ModuleCat.of ℤ ((Fin X.rank → ℤ) ⧸ X.rel),
    Module.Finite.of_surjective X.rel.mkQ (Submodule.mkQ_surjective _)⟩

private instance : SmallCategory SmallFGAb where
  Hom X Y := X.module ⟶ Y.module
  id X := 𝟙 X.module
  comp f g := f ≫ g

private def smallFGAbToFGModule : SmallFGAb ⥤ FGModuleCat.{0} ℤ where
  obj X := X.module
  map f := f

private instance : smallFGAbToFGModule.Full where
  map_surjective f := ⟨f, rfl⟩

private instance : smallFGAbToFGModule.Faithful where
  map_injective h := h

private instance : smallFGAbToFGModule.EssSurj where
  mem_essImage M := by
    have hfin : Module.Finite ℤ M.obj := M.property
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ M.obj
    let X : SmallFGAb := ⟨n, LinearMap.ker f⟩
    let e : ((Fin n → ℤ) ⧸ LinearMap.ker f) ≃ₗ[ℤ] M.obj :=
      LinearMap.quotKerEquivOfSurjective f hf
    refine ⟨X, ⟨ObjectProperty.isoMk _ (LinearEquiv.toModuleIso e)⟩⟩

private instance : smallFGAbToFGModule.IsEquivalence where

private def smallFGAbEquivFGModule : SmallFGAb ≌ FGModuleCat.{0} ℤ :=
  smallFGAbToFGModule.asEquivalence

/-- Transfer `Limits.IsIndObject` along an equivalence of categories. -/
private theorem isIndObject_whiskerLeft_of_equiv {C : Type*} {D : Type*}
    [Category.{0} C] [Category.{0} D] (e : C ≌ D)
    (G : Cᵒᵖ ⥤ Type 0) (hG : Limits.IsIndObject G) :
    Limits.IsIndObject (e.op.inverse ⋙ G) := by
  let P := hG.presentation
  let E_psh : (Cᵒᵖ ⥤ Type 0) ≌ (Dᵒᵖ ⥤ Type 0) := Equivalence.congrLeft e.op
  let W : (Cᵒᵖ ⥤ Type 0) ⥤ (Dᵒᵖ ⥤ Type 0) := E_psh.functor
  let : W.IsEquivalence := E_psh.isEquivalence_functor
  let c : Cocone ((P.F ⋙ yoneda) ⋙ W) := W.mapCocone P.cocone
  have hc : IsColimit c := isColimitOfPreserves W P.coconeIsColimit
  let α : (P.F ⋙ e.functor) ⋙ yoneda ≅ (P.F ⋙ yoneda) ⋙ W :=
    NatIso.ofComponents
      (fun i ↦ NatIso.ofComponents
        (fun Y ↦ Equiv.toIso (e.symm.toAdjunction.homEquiv Y.unop (P.F.obj i)).symm)
        (fun {Y₁ Y₂} f ↦ by
          ext g
          exact e.symm.toAdjunction.homEquiv_naturality_left_symm f.unop g))
      (fun {i₁ i₂} f ↦ by
        ext Y g
        exact e.symm.toAdjunction.homEquiv_naturality_right_symm g (P.F.map f))
  let c' : Cocone ((P.F ⋙ e.functor) ⋙ yoneda) := (Cocone.precompose α.hom).obj c
  have hc' : IsColimit c' := (IsColimit.precomposeHomEquiv α c).2 hc
  exact Limits.IsIndObject.mk (IndObjectPresentation.ofCocone c' hc')

/-- Transfer `Ind` across an equivalence of categories via `Ind.equivalence`. -/
private def indEquivOfEquiv {C : Type 0} {D : Type 1} [SmallCategory C] [Category.{0} D]
    (e : C ≌ D) : Ind C ≌ Ind D := by
  let P_C : ObjectProperty (Cᵒᵖ ⥤ Type 0) := Limits.IsIndObject
  let P_D : ObjectProperty (Dᵒᵖ ⥤ Type 0) := Limits.IsIndObject
  let E_psh : (Cᵒᵖ ⥤ Type 0) ≌ (Dᵒᵖ ⥤ Type 0) := Equivalence.congrLeft e.op
  let F₁ : P_C.FullSubcategory ⥤ P_D.FullSubcategory :=
    { obj := fun G ↦ ⟨E_psh.functor.obj G.obj, isIndObject_whiskerLeft_of_equiv e G.obj G.property⟩
      map := fun α ↦ ⟨E_psh.functor.map α.hom⟩ }
  have : F₁.Faithful :=
    { map_injective := fun {X Y} {f g} h ↦ by
        apply InducedCategory.hom_ext
        have h' : E_psh.functor.map f.hom = E_psh.functor.map g.hom :=
          congrArg (fun k : F₁.obj X ⟶ F₁.obj Y ↦ k.hom) h
        exact E_psh.functor.map_injective h' }
  have : F₁.Full :=
    { map_surjective := fun {X Y} f ↦ by
        obtain ⟨α, hα⟩ := E_psh.functor.map_surjective f.hom
        exact ⟨⟨α⟩, InducedCategory.hom_ext hα⟩ }
  have : F₁.EssSurj :=
    { mem_essImage := fun Y ↦ by
        let X : P_C.FullSubcategory :=
          ⟨E_psh.inverse.obj Y.obj, isIndObject_whiskerLeft_of_equiv e.symm Y.obj Y.property⟩
        exact ⟨X, ⟨ObjectProperty.isoMk _ (E_psh.counitIso.app Y.obj)⟩⟩ }
  have : F₁.IsEquivalence := {}
  exact (Ind.equivalence C).trans (F₁.asEquivalence.trans (Ind.equivalence D).symm)

private def nerveHomotopyIsoOfIso {B : Type 1} [SmallCategory B] {x y : B} (i : x ≅ y) :
    SSet.HomotopyCategory.mk (X := nerve B) (nerveEquiv.symm x) ≅
      SSet.HomotopyCategory.mk (X := nerve B) (nerveEquiv.symm y) where
  hom := SSet.HomotopyCategory.homMk (X := nerve B) (nerve.edgeMk i.hom)
  inv := SSet.HomotopyCategory.homMk (X := nerve B) (nerve.edgeMk i.inv)
  hom_inv_id := by
    have h := Classical.choice ((nerve.nonempty_compStruct_iff i.hom i.inv (𝟙 x)).2 i.hom_inv_id)
    rw [SSet.HomotopyCategory.homMk_comp_homMk h, nerve.edgeMk_id]
    exact SSet.HomotopyCategory.homMk_id (X := nerve B) (nerveEquiv.symm x)
  inv_hom_id := by
    have h := Classical.choice ((nerve.nonempty_compStruct_iff i.inv i.hom (𝟙 y)).2 i.inv_hom_id)
    rw [SSet.HomotopyCategory.homMk_comp_homMk h, nerve.edgeMk_id]
    exact SSet.HomotopyCategory.homMk_id (X := nerve B) (nerveEquiv.symm y)

set_option backward.isDefEq.respectTransparency false in
private theorem isCategoricalEquivalence_nerveMap_local {A B : Type 1} [SmallCategory A]
    [SmallCategory B] (E : A ≌ B) :
    SimplicialMap.IsCategoricalEquivalence (nerveMap E.functor) := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_nerveMap (.ofFullyFaithful E.functor), ?_⟩
  refine ⟨fun Y ↦ ?_⟩
  let b : B := nerveEquiv (SSet.HomotopyCategory.objEquiv Y)
  let a : A := E.inverse.obj b
  have hY : SSet.HomotopyCategory.mk (X := nerve B) (nerveEquiv.symm b) = Y := by
    dsimp only [b]
    rw [nerveEquiv.symm_apply_apply]
    exact SSet.HomotopyCategory.objEquiv.symm_apply_apply Y
  have hApp : (SSet.mapHomotopyCategory (nerveMap E.functor)).obj
      (SSet.HomotopyCategory.mk (X := nerve A) (nerveEquiv.symm a)) =
      SSet.HomotopyCategory.mk (X := nerve B) (nerveEquiv.symm (E.functor.obj a)) :=
    congrArg SSet.HomotopyCategory.mk (nerveMap_app_mk₀ E.functor a)
  exact ⟨SSet.HomotopyCategory.mk (X := nerve A) (nerveEquiv.symm a),
    ⟨eqToIso hApp ≪≫ nerveHomotopyIsoOfIso (E.counitIso.app b) ≪≫ eqToIso hY⟩⟩

/-- The small-hom wrapper on `AddCommGrpCat.{0}` so its nerve lives in `SSet.{1}`. -/
abbrev AbCat : Type 1 := ULiftHom.{1} AddCommGrpCat.{0}

/-- The nerve of `AddCommGrpCat.{0}` in `SSet.{1}`. -/
abbrev abNerve : SSet.{1} := nerve AbCat

private def indObjectsAleph0Iso (A : SSet.{0}) :
    (indObjects A Cardinal.aleph0.{0} : SSet.{1}) ≅
      (indObjects A Cardinal.aleph0.{1} : SSet.{1}) := by
  have hEq : indObjects A Cardinal.aleph0.{0} = indObjects A Cardinal.aleph0.{1} := by
    ext d x
    simp only [indObjects, mem_fullSubcategory_obj, IsIndObject]
    refine forall_congr' fun v ↦ ?_
    rw [← Cardinal.lift_aleph0.{1, 0}]
    exact (isKappaFiltered_lift_iff _ _).symm
  exact eqToIso (congrArg Subcomplex.toSSet hEq)

/-- `abNerve = nerve (ULiftHom AddCommGrpCat.{0})` is an accessible ∞-category
(`IsAccessibleQuasicategory.{0, 1} abNerve`). -/
theorem isAccessible_abNerve : IsAccessibleQuasicategory.{0, 1} abNerve := by
  have hInd0 : IsAccessibleQuasicategory.{0, 1}
      (indObjects (nerve SmallFGAb) Cardinal.aleph0.{0} : SSet.{1}) :=
    isAccessible_indObjects (nerve SmallFGAb) Cardinal.isRegular_aleph0
  have hInd1 : IsAccessibleQuasicategory.{0, 1}
      (indObjects (nerve SmallFGAb) Cardinal.aleph0.{1} : SSet.{1}) :=
    hInd0.of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (indObjectsAleph0Iso (nerve SmallFGAb)).hom)
  obtain ⟨e₁, he₁⟩ := exists_isCategoricalEquivalence_indObjects_nerve_ind SmallFGAb
  have hNInd : IsAccessibleQuasicategory.{0, 1} (nerve (AsSmall.{1} (Ind SmallFGAb))) :=
    hInd1.of_categoricalEquivalences he₁.categoricalEquivalences
  let E : AsSmall.{1} (Ind SmallFGAb) ≌ AbCat :=
    AsSmall.equiv.symm.trans
      ((indEquivOfEquiv smallFGAbEquivFGModule).trans
        (AbelianGroupIndCompletion.indFinitelyGeneratedToAbelianGroups.{0}.trans ULiftHom.equiv))
  exact hNInd.of_categoricalEquivalences
    (isCategoricalEquivalence_nerveMap_local E).categoricalEquivalences

/-! ### Part 3: Non-accessible functor `A ↦ (Set A →₀ ℤ)` on `abNerve` -/

/-- The functor sending an abelian group `A` to the free abelian group `Set A →₀ ℤ` on its
powerset, with functoriality `f ↦ Finsupp.mapDomain (Set.image f)`. -/
def freePowersetAb : AbCat ⥤ AbCat where
  obj A := ULiftHom.objUp (AddCommGrpCat.of (Set (ULiftHom.objDown (C := AddCommGrpCat.{0}) A) →₀ ℤ))
  map {A B} f := ⟨AddCommGrpCat.ofHom
    (Finsupp.mapDomain.addMonoidHom (Set.image (f.down : _ ⟶ _).hom))⟩
  map_id A := by
    apply ULift.ext; apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext'
    intro S; apply AddMonoidHom.ext_int
    change Finsupp.mapDomain (Set.image id) (Finsupp.single S (1 : ℤ)) = Finsupp.single S 1
    simp [Set.image_id']
  map_comp {A B C} f g := by
    apply ULift.ext; apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext'
    intro S; apply AddMonoidHom.ext_int
    change Finsupp.mapDomain (Set.image ((g.down : _ ⟶ _).hom ∘ (f.down : _ ⟶ _).hom))
        (Finsupp.single S (1 : ℤ)) =
      Finsupp.mapDomain (Set.image (g.down : _ ⟶ _).hom)
        (Finsupp.mapDomain (Set.image (f.down : _ ⟶ _).hom) (Finsupp.single S 1))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Set.image_comp]

private theorem nerve_hom_ext_01 {X : SSet.{1}} {C : Type 1} [SmallCategory C]
    {f g : X ⟶ nerve C}
    (h0 : f.app (op ⦋0⦌) = g.app (op ⦋0⦌))
    (h1 : f.app (op ⦋1⦌) = g.app (op ⦋1⦌)) : f = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    apply ConcreteCategory.hom_ext; intro x
    have hobj (i : Fin (n + 1)) : (f.app (op ⦋n⦌) x).obj i = (g.app (op ⦋n⦌) x).obj i := by
      let v : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
      have hv := ConcreteCategory.congr_hom h0 (X.map v.op x)
      have hf := ConcreteCategory.congr_hom (f.naturality v.op) x
      have hg := ConcreteCategory.congr_hom (g.naturality v.op) x
      have h0eq : (f.app (op ⦋0⦌) (X.map v.op x)).obj 0 = (g.app (op ⦋0⦌) (X.map v.op x)).obj 0 :=
        congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0) hv
      have hfeq : ((nerve C).map v.op (f.app (op ⦋n⦌) x)).obj 0 = (f.app (op ⦋n⦌) x).obj i := rfl
      have hgeq : ((nerve C).map v.op (g.app (op ⦋n⦌) x)).obj 0 = (g.app (op ⦋n⦌) x).obj i := rfl
      rw [← hfeq, ← hgeq]
      have hf' := congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0) hf
      have hg' := congrArg (fun c : ComposableArrows C 0 ↦ c.obj 0) hg
      exact hf'.symm.trans (h0eq.trans hg')
    refine ComposableArrows.ext hobj (fun i hi ↦ ?_)
    let i₀ : Fin (n + 1) := ⟨i, Nat.lt_succ_of_lt hi⟩
    let i₁ : Fin (n + 1) := ⟨i + 1, Nat.succ_lt_succ hi⟩
    let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i₀ i₁ (Nat.le_succ i)
    have he := ConcreteCategory.congr_hom h1 (X.map e.op x)
    have hf := ConcreteCategory.congr_hom (f.naturality e.op) x
    have hg := ConcreteCategory.congr_hom (g.naturality e.op) x
    have hf1 : (f.app (op ⦋1⦌) (X.map e.op x)) = (nerve C).map e.op (f.app (op ⦋n⦌) x) := hf
    have hg1 : (g.app (op ⦋1⦌) (X.map e.op x)) = (nerve C).map e.op (g.app (op ⦋n⦌) x) := hg
    have hmap : (nerve C).map e.op (f.app (op ⦋n⦌) x) = (nerve C).map e.op (g.app (op ⦋n⦌) x) :=
      hf1.symm.trans (he.trans hg1)
    have hcongr := CategoryTheory.Functor.congr_hom hmap (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    exact hcongr

set_option backward.isDefEq.respectTransparency false in
private theorem nerveCoconeDiagram_postcomp {I C D : Type 1} [SmallCategory I] [SmallCategory C]
    [SmallCategory D] {F : I ⥤ C} (c : Cocone F) (G : C ⥤ D) :
    nerveCoconeDiagram c ≫ nerveMap G = nerveCoconeDiagram (G.mapCocone c) := by
  let eJ : simplicialJoin (nerve I) (Δ[0] : SSet.{1}) ≅
      nerve (CategoryTheory.Join I (ULift.{1} (Fin 1))) :=
    (simplicialJoinBifunctor.mapIso
      ((Iso.refl (nerve I)).prod (SSet.stdSimplex.isoNerve.{1} 0))) ≪≫
      (nerveJoinIso I (ULift.{1} (Fin 1))).symm
  have heJ_left : nerveMap (Join.inclLeft I (ULift.{1} (Fin 1))) ≫ eJ.inv =
      simplicialJoinInl (nerve I) Δ[0] := by
    apply (cancel_mono eJ.hom).1
    rw [Category.assoc, eJ.inv_hom_id, Category.comp_id]
    dsimp only [eJ]
    rw [Iso.trans_hom, ← Category.assoc]
    have h1 : simplicialJoinInl (nerve I) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (SSet.stdSimplex.isoNerve.{1} 0).hom) =
        simplicialJoinInl (nerve I) (nerve (ULift.{1} (Fin 1))) := by
      have h := simplicialJoinInl_naturality (𝟙 (nerve I)) (SSet.stdSimplex.isoNerve.{1} 0).hom
      simpa using h
    change _ = (simplicialJoinInl (nerve I) Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (SSet.stdSimplex.isoNerve.{1} 0).hom)) ≫
      (nerveJoinIso I (ULift.{1} (Fin 1))).inv
    rw [h1, ← nerveJoinIso_inl]
    rfl
  have heJ_right : nerveMap (Join.inclRight I (ULift.{1} (Fin 1))) ≫ eJ.inv =
      (SSet.stdSimplex.isoNerve.{1} 0).inv ≫ simplicialJoinInr (nerve I) Δ[0] := by
    apply (cancel_mono eJ.hom).1
    rw [Category.assoc, eJ.inv_hom_id, Category.comp_id]
    dsimp only [eJ]
    rw [Iso.trans_hom, Category.assoc, ← Category.assoc (simplicialJoinInr (nerve I) Δ[0])]
    have h1 : simplicialJoinInr (nerve I) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (SSet.stdSimplex.isoNerve.{1} 0).hom) =
        (SSet.stdSimplex.isoNerve.{1} 0).hom ≫
          simplicialJoinInr (nerve I) (nerve (ULift.{1} (Fin 1))) :=
      simplicialJoinInr_naturality (𝟙 (nerve I)) (SSet.stdSimplex.isoNerve.{1} 0).hom
    change _ = (SSet.stdSimplex.isoNerve.{1} 0).inv ≫
      ((simplicialJoinInr (nerve I) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (nerve I) ×ₘ (SSet.stdSimplex.isoNerve.{1} 0).hom)) ≫
        (nerveJoinIso I (ULift.{1} (Fin 1))).inv)
    rw [h1, Category.assoc, Iso.inv_hom_id_assoc, ← nerveJoinIso_inr]
    rfl
  have hL₀ (i : I) : eJ.inv.app (op ⦋0⦌) (nerveEquiv.symm (Join.left i)) =
      (simplicialJoinInl (nerve I) Δ[0]).app (op ⦋0⦌) (nerveEquiv.symm i) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app heJ_left (op ⦋0⦌)) (nerveEquiv.symm i)
    have h0 : (nerveMap (Join.inclLeft I (ULift.{1} (Fin 1)))).app (op ⦋0⦌) (nerveEquiv.symm i) =
        nerveEquiv.symm (Join.left i) := nerveMap_app_mk₀ _ i
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h0] at h
    exact h
  have hR₀ : eJ.inv.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1)))) =
      (simplicialJoinInr (nerve I) Δ[0]).app (op ⦋0⦌)
        ((SSet.stdSimplex.isoNerve.{1} 0).inv.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up (0 : Fin 1)))) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app heJ_right (op ⦋0⦌))
      (nerveEquiv.symm (ULift.up (0 : Fin 1)))
    have h0 : (nerveMap (Join.inclRight I (ULift.{1} (Fin 1)))).app (op ⦋0⦌)
        (nerveEquiv.symm (ULift.up (0 : Fin 1))) =
        nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1))) := nerveMap_app_mk₀ _ _
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h0,
      NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have hL₁ {x y : I} (g : x ⟶ y) :
      eJ.inv.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Join.inclLeft I (ULift.{1} (Fin 1))).map g)) =
      (simplicialJoinInl (nerve I) Δ[0]).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app heJ_left (op ⦋1⦌)) (ComposableArrows.mk₁ g)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₁] at h
    exact h
  have hR₁ {x y : ULift.{1} (Fin 1)} (g : x ⟶ y) :
      eJ.inv.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Join.inclRight I (ULift.{1} (Fin 1))).map g)) =
      (simplicialJoinInr (nerve I) Δ[0]).app (op ⦋1⦌)
        ((SSet.stdSimplex.isoNerve.{1} 0).inv.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app heJ_right (op ⦋1⦌)) (ComposableArrows.mk₁ g)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app_mk₁,
      NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  -- Identify `eJ.hom` with `nerveCoconeDiagram c₀` for the tautological cocone `c₀` on `Join.inclLeft`,
  -- so `nerveCoconeDiagram_leg c₀ i` identifies `ordinaryNerveCoconeLeg i` via public lemmas alone.
  let c₀ : Cocone (Join.inclLeft I (ULift.{1} (Fin 1))) :=
    { pt := Join.right (ULift.up (0 : Fin 1))
      ι :=
        { app := fun i ↦ Join.edge i (ULift.up (0 : Fin 1))
          naturality := fun {i j} f ↦
            Subsingleton.elim (α := Join.left i ⟶ Join.right (ULift.up (0 : Fin 1))) _ _ } }
  have hc₀_id : eJ.inv ≫ nerveCoconeDiagram c₀ = 𝟙 _ := by
    have h0 : (eJ.inv ≫ nerveCoconeDiagram c₀).app (op ⦋0⦌) =
        NatTrans.app (𝟙 (nerve (CategoryTheory.Join I (ULift.{1} (Fin 1))))) (op ⦋0⦌) := by
      apply ConcreteCategory.hom_ext; intro x
      obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective x
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      cases v with
      | left i =>
        rw [hL₀ i]
        change (simplicialJoinInl (nerve I) Δ[0] ≫ nerveCoconeDiagram c₀).app (op ⦋0⦌)
          (nerveEquiv.symm i) = nerveEquiv.symm (Join.left i)
        rw [nerveCoconeDiagram_inl]
        exact nerveMap_app_mk₀ (Join.inclLeft I (ULift.{1} (Fin 1))) i
      | right p =>
        have hp : p = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
        subst hp
        rw [hR₀]
        change (simplicialJoinInr (nerve I) Δ[0] ≫ nerveCoconeDiagram c₀).app (op ⦋0⦌) _ =
          nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1)))
        rw [nerveCoconeDiagram_inr]
        have hconst : (SSet.yonedaEquiv.symm (nerveEquiv.symm c₀.pt) :
            (Δ[0] : SSet.{1}) ⟶ nerve (CategoryTheory.Join I (ULift.{1} (Fin 1)))) =
            SSet.const (nerveEquiv.symm c₀.pt) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
        rw [hconst]
        rfl
    apply nerve_hom_ext_01 h0
    apply ConcreteCategory.hom_ext; intro x
    have hx : x = ComposableArrows.mk₁ (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) := by
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
      have hi0 : i = 0 := Nat.lt_one_iff.1 hi
      subst hi0
      simp [ComposableArrows.map', ComposableArrows.mk₁]
    obtain ⟨a, b, f, rfl⟩ :
        ∃ (a b : CategoryTheory.Join I (ULift.{1} (Fin 1))) (f : a ⟶ b), x = ComposableArrows.mk₁ f :=
      ⟨x.obj 0, x.obj 1, x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)), hx⟩
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    cases f with
    | left x y g =>
      rw [hL₁ g]
      change (simplicialJoinInl (nerve I) Δ[0] ≫ nerveCoconeDiagram c₀).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g) = ComposableArrows.mk₁ ((Join.inclLeft I (ULift.{1} (Fin 1))).map g)
      rw [nerveCoconeDiagram_inl]
      exact nerveMap_app_mk₁ (Join.inclLeft I (ULift.{1} (Fin 1))) g
    | right x y g =>
      have hx' : x = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      have hy' : y = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      subst hx'; subst hy'
      have hg : g = 𝟙 (ULift.up (0 : Fin 1)) := Subsingleton.elim _ _
      subst hg
      rw [hR₁ (𝟙 (ULift.up (0 : Fin 1)))]
      change (simplicialJoinInr (nerve I) Δ[0] ≫ nerveCoconeDiagram c₀).app (op ⦋1⦌) _ =
        ComposableArrows.mk₁ ((Join.inclRight I (ULift.{1} (Fin 1))).map (𝟙 (ULift.up (0 : Fin 1))))
      rw [nerveCoconeDiagram_inr]
      have hconst : (SSet.yonedaEquiv.symm (nerveEquiv.symm c₀.pt) :
          (Δ[0] : SSet.{1}) ⟶ nerve (CategoryTheory.Join I (ULift.{1} (Fin 1)))) =
          SSet.const (nerveEquiv.symm c₀.pt) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      rw [hconst]
      refine ComposableArrows.ext (fun k ↦ by fin_cases k <;> rfl) (fun k hk ↦ ?_)
      have hk0 : k = 0 := Nat.lt_one_iff.1 hk
      subst hk0
      have hsub : Subsingleton (Join.right (C := I) (ULift.up (0 : Fin 1)) ⟶
          Join.right (C := I) (ULift.up (0 : Fin 1))) :=
        ⟨fun a b ↦ ULift.ext (Subsingleton.elim a.down b.down)⟩
      exact @Subsingleton.elim (Join.right (C := I) (ULift.up (0 : Fin 1)) ⟶
        Join.right (C := I) (ULift.up (0 : Fin 1))) hsub _ _
    | edge i p =>
      have hp : p = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      subst hp
      let y := (eJ.inv ≫ nerveCoconeDiagram c₀).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge i (ULift.up (0 : Fin 1))))
      have hy0 : y.obj 0 = Join.left i := by
        have hnat := ConcreteCategory.congr_hom
          ((eJ.inv ≫ nerveCoconeDiagram c₀).naturality (SimplexCategory.δ (1 : Fin 2)).op)
          (ComposableArrows.mk₁ (Join.edge i (ULift.up (0 : Fin 1))))
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        have h0' := ConcreteCategory.congr_hom h0 (nerveEquiv.symm (Join.left i))
        have hsrc : (nerve (CategoryTheory.Join I (ULift.{1} (Fin 1)))).map
            (SimplexCategory.δ (1 : Fin 2)).op
            (ComposableArrows.mk₁ (Join.edge i (ULift.up (0 : Fin 1)))) =
            nerveEquiv.symm (Join.left i) := by
          apply ComposableArrows.ext₀; rfl
        rw [hsrc, h0'] at hnat
        exact (congrArg (fun z : ComposableArrows _ 0 ↦ z.obj 0) hnat).symm
      have hy1 : y.obj 1 = Join.right (ULift.up (0 : Fin 1)) := by
        have hnat := ConcreteCategory.congr_hom
          ((eJ.inv ≫ nerveCoconeDiagram c₀).naturality (SimplexCategory.δ (0 : Fin 2)).op)
          (ComposableArrows.mk₁ (Join.edge i (ULift.up (0 : Fin 1))))
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        have h0' := ConcreteCategory.congr_hom h0 (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1))))
        have htgt : (nerve (CategoryTheory.Join I (ULift.{1} (Fin 1)))).map
            (SimplexCategory.δ (0 : Fin 2)).op
            (ComposableArrows.mk₁ (Join.edge i (ULift.up (0 : Fin 1)))) =
            nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1))) := by
          apply ComposableArrows.ext₀; rfl
        rw [htgt, h0'] at hnat
        exact (congrArg (fun z : ComposableArrows _ 0 ↦ z.obj 0) hnat).symm
      refine ComposableArrows.ext (fun k ↦ by fin_cases k; exact hy0; exact hy1) (fun k hk ↦ ?_)
      have hk0 : k = 0 := Nat.lt_one_iff.1 hk
      subst hk0
      have hsub : Subsingleton (y.obj ⟨0, by decide⟩ ⟶ y.obj ⟨1, by decide⟩) := by
        change Subsingleton (y.obj 0 ⟶ y.obj 1)
        rw [hy0, hy1]
        infer_instance
      exact @Subsingleton.elim (y.obj ⟨0, by decide⟩ ⟶ y.obj ⟨1, by decide⟩) hsub _ _
  have hc₀_hom : nerveCoconeDiagram c₀ = eJ.hom := by
    apply (cancel_epi eJ.inv).1
    rw [hc₀_id, eJ.inv_hom_id]
  have hLeg (i : I) : SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (Join.edge i (ULift.up (0 : Fin 1)))) ≫ eJ.inv =
      ordinaryNerveCoconeLeg i := by
    apply (cancel_mono eJ.hom).1
    rw [Category.assoc, eJ.inv_hom_id, Category.comp_id, ← hc₀_hom]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, nerveCoconeDiagram_leg c₀ i]
  have hpt : SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) ≫ nerveMap G =
      SSet.yonedaEquiv.symm (nerveEquiv.symm (G.mapCocone c).pt) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact nerveMap_app_mk₀ G c.pt
  apply (cancel_epi eJ.inv).1
  apply nerve_hom_ext_01
  · apply ConcreteCategory.hom_ext; intro x
    obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective x
    cases v with
    | left i =>
      change (nerveMap G).app (op ⦋0⦌) ((nerveCoconeDiagram c).app (op ⦋0⦌)
          (eJ.inv.app (op ⦋0⦌) (nerveEquiv.symm (Join.left i)))) =
        (nerveCoconeDiagram (G.mapCocone c)).app (op ⦋0⦌)
          (eJ.inv.app (op ⦋0⦌) (nerveEquiv.symm (Join.left i)))
      rw [hL₀ i]
      change (nerveMap G).app (op ⦋0⦌) ((simplicialJoinInl (nerve I) Δ[0] ≫ nerveCoconeDiagram c).app
          (op ⦋0⦌) (nerveEquiv.symm i)) =
        (simplicialJoinInl (nerve I) Δ[0] ≫ nerveCoconeDiagram (G.mapCocone c)).app
          (op ⦋0⦌) (nerveEquiv.symm i)
      rw [nerveCoconeDiagram_inl, nerveCoconeDiagram_inl]
      rfl
    | right p =>
      have hp : p = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      subst hp
      change (nerveMap G).app (op ⦋0⦌) ((nerveCoconeDiagram c).app (op ⦋0⦌)
          (eJ.inv.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1)))))) =
        (nerveCoconeDiagram (G.mapCocone c)).app (op ⦋0⦌)
          (eJ.inv.app (op ⦋0⦌) (nerveEquiv.symm (Join.right (ULift.up (0 : Fin 1)))))
      rw [hR₀]
      change (nerveMap G).app (op ⦋0⦌) ((simplicialJoinInr (nerve I) Δ[0] ≫ nerveCoconeDiagram c).app
          (op ⦋0⦌) _) =
        (simplicialJoinInr (nerve I) Δ[0] ≫ nerveCoconeDiagram (G.mapCocone c)).app
          (op ⦋0⦌) _
      rw [nerveCoconeDiagram_inr, nerveCoconeDiagram_inr]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hpt (op ⦋0⦌)) _
  · apply ConcreteCategory.hom_ext; intro x
    have hx : x = ComposableArrows.mk₁ (x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) := by
      refine ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun i hi ↦ ?_)
      have hi0 : i = 0 := Nat.lt_one_iff.1 hi
      subst hi0
      simp [ComposableArrows.map', ComposableArrows.mk₁]
    obtain ⟨a, b, f, rfl⟩ :
        ∃ (a b : CategoryTheory.Join I (ULift.{1} (Fin 1))) (f : a ⟶ b), x = ComposableArrows.mk₁ f :=
      ⟨x.obj 0, x.obj 1, x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)), hx⟩
    cases f with
    | left x y g =>
      change (nerveMap G).app (op ⦋1⦌) ((nerveCoconeDiagram c).app (op ⦋1⦌)
          (eJ.inv.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Join.inclLeft I (ULift.{1} (Fin 1))).map g)))) =
        (nerveCoconeDiagram (G.mapCocone c)).app (op ⦋1⦌)
          (eJ.inv.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Join.inclLeft I (ULift.{1} (Fin 1))).map g)))
      rw [hL₁ g]
      change (nerveMap G).app (op ⦋1⦌) ((simplicialJoinInl (nerve I) Δ[0] ≫ nerveCoconeDiagram c).app
          (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
        (simplicialJoinInl (nerve I) Δ[0] ≫ nerveCoconeDiagram (G.mapCocone c)).app
          (op ⦋1⦌) (ComposableArrows.mk₁ g)
      rw [nerveCoconeDiagram_inl, nerveCoconeDiagram_inl]
      rfl
    | right x y g =>
      change (nerveMap G).app (op ⦋1⦌) ((nerveCoconeDiagram c).app (op ⦋1⦌)
          (eJ.inv.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Join.inclRight I (ULift.{1} (Fin 1))).map g)))) =
        (nerveCoconeDiagram (G.mapCocone c)).app (op ⦋1⦌)
          (eJ.inv.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Join.inclRight I (ULift.{1} (Fin 1))).map g)))
      rw [hR₁ g]
      change (nerveMap G).app (op ⦋1⦌) ((simplicialJoinInr (nerve I) Δ[0] ≫ nerveCoconeDiagram c).app
          (op ⦋1⦌) _) =
        (simplicialJoinInr (nerve I) Δ[0] ≫ nerveCoconeDiagram (G.mapCocone c)).app
          (op ⦋1⦌) _
      rw [nerveCoconeDiagram_inr, nerveCoconeDiagram_inr]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hpt (op ⦋1⦌)) _
    | edge i p =>
      have hp : p = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      subst hp
      have h1 : SSet.yonedaEquiv (ordinaryNerveCoconeLeg i ≫ nerveCoconeDiagram c ≫ nerveMap G) =
          (nerveMap G).app (op ⦋1⦌) (ComposableArrows.mk₁ (c.ι.app i)) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp, nerveCoconeDiagram_leg]
      have h2 : SSet.yonedaEquiv (ordinaryNerveCoconeLeg i ≫ nerveCoconeDiagram (G.mapCocone c)) =
          ComposableArrows.mk₁ (G.map (c.ι.app i)) :=
        nerveCoconeDiagram_leg (G.mapCocone c) i
      have hEq1 : (eJ.inv ≫ nerveCoconeDiagram c ≫ nerveMap G).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (Join.edge i (ULift.up (0 : Fin 1)))) =
          SSet.yonedaEquiv (ordinaryNerveCoconeLeg i ≫ nerveCoconeDiagram c ≫ nerveMap G) := by
        rw [← hLeg i, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hEq2 : (eJ.inv ≫ nerveCoconeDiagram (G.mapCocone c)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (Join.edge i (ULift.up (0 : Fin 1)))) =
          SSet.yonedaEquiv (ordinaryNerveCoconeLeg i ≫ nerveCoconeDiagram (G.mapCocone c)) := by
        rw [← hLeg i, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hEq1, hEq2, h1, h2]
      exact nerveMap_app_mk₁ G (c.ι.app i)

/-- The free-abelian-group-on-powerset functor `A ↦ (Set A →₀ ℤ)` is not `κ`-continuous for any
`0`-small regular cardinal `κ`, hence not accessible. -/
theorem not_isAccessibleFunctor_freePowersetAb :
    ¬ IsAccessibleFunctor.{0, 1} (nerveMap freePowersetAb) := by
  rintro ⟨κ, hCont⟩
  have hκ : κ.IsRegular := hCont.domain.isRegular
  let I : Type 0 := κ.ord.ToType
  have : NoMaxOrder I := Cardinal.noMaxOrder hκ.aleph0_le
  let I₁ : Type 1 := ULift.{1, 0} I
  let : PartialOrder I₁ := Equiv.ulift.partialOrder
  have hSmall : FunctorToTypes.Small.{0} (nerve I₁) := small_nerve_liftedPoset I
  -- `nerve I₁` is `κ`-filtered because `κ` is regular so every `< κ`-sized subset of `κ.ord.ToType`
  -- has an upper bound in `κ.ord.ToType`.
  have hFilt : IsKappaFiltered (nerve I₁) κ := by
    apply (isKappaFiltered_nerve_iff hκ).2
    intro S hS
    let S₀ : Set I := ULift.down '' S
    have hS₀ : #S₀ < κ := by
      have h1 : #S < Cardinal.lift.{1, 0} κ := by
        rw [HasCardinalLT, Cardinal.lift_id'.{0, 1}] at hS
        exact hS
      have h2 : Cardinal.lift.{1, 0} (#S₀) ≤ #S := by
        rw [← Cardinal.mk_uLift S₀]
        refine Cardinal.mk_le_of_injective (f := fun x : ULift.{1, 0} S₀ ↦
          (⟨ULift.up x.down.val, by
            rcases x.down.property with ⟨y, hy, hyEq⟩
            have hy' : ULift.up x.down.val = y := ULift.ext hyEq.symm
            exact hy' ▸ hy⟩ : S)) (fun a b hab ↦ ?_)
        apply ULift.ext; apply Subtype.ext
        exact congrArg (fun z : S ↦ z.val.down) hab
      exact Cardinal.lift_lt.1 (lt_of_le_of_lt h2 h1)
    have hBdd : ∃ b : I, ∀ a ∈ S₀, a ≤ b := by
      by_contra hno
      push Not at hno
      have hge : κ ≤ #S₀ := by
        rw [← hκ.cof_ord, ← Ordinal.cof_toType]
        refine (Order.cof_le (α := I) (s := S₀) fun j ↦ ?_).trans le_rfl
        obtain ⟨k, hk, hjk⟩ := hno j
        exact ⟨k, hk, hjk.le⟩
      exact not_lt_of_ge hge hS₀
    obtain ⟨b, hb⟩ := hBdd
    exact ⟨ULift.up b, fun a ha ↦ hb a.down ⟨a, ha, rfl⟩⟩
  -- Define the `I₁`-indexed diagram sending `α` to `{β : I // β < α} →₀ ℤ`.
  let D : I₁ ⥤ AbCat :=
    { obj := fun α ↦ ULiftHom.objUp (AddCommGrpCat.of ({ β : I // β < α.down } →₀ ℤ))
      map := fun {α₁ α₂} h ↦ ⟨AddCommGrpCat.ofHom
        (Finsupp.mapDomain.addMonoidHom (fun x : { β : I // β < α₁.down } ↦
          ⟨x.val, lt_of_lt_of_le x.property (leOfHom (X := I₁) h)⟩))⟩
      map_id := fun α ↦ by
        apply ULift.ext; apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext'
        intro x; apply AddMonoidHom.ext_int
        change Finsupp.mapDomain (fun y : { β : I // β < α.down } ↦ y) (Finsupp.single x (1 : ℤ)) =
          Finsupp.single x 1
        simp [Finsupp.mapDomain_single]
      map_comp := fun {α₁ α₂ α₃} f g ↦ by
        apply ULift.ext; apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext'
        intro x; apply AddMonoidHom.ext_int
        change Finsupp.mapDomain _ (Finsupp.single x (1 : ℤ)) =
          Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single x 1))
        simp [Finsupp.mapDomain_single] }
  -- The colimit cocone with apex `I →₀ ℤ`.
  let apex : AbCat := ULiftHom.objUp (AddCommGrpCat.of (I →₀ ℤ))
  let incl (α : I₁) : D.obj α ⟶ apex :=
    ⟨AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom Subtype.val)⟩
  let c : Cocone D :=
    { pt := apex
      ι :=
        { app := incl
          naturality := fun {α₁ α₂} f ↦ by
            apply ULift.ext; apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext'
            intro x; apply AddMonoidHom.ext_int
            change Finsupp.mapDomain Subtype.val (Finsupp.mapDomain _ (Finsupp.single x (1 : ℤ))) =
              Finsupp.mapDomain Subtype.val (Finsupp.single x 1)
            simp [Finsupp.mapDomain_single] } }
  let mkDesc (S : AddCommGrpCat.{0}) (g : I → S) : AddCommGrpCat.of (I →₀ ℤ) ⟶ S :=
    AddCommGrpCat.ofHom (Finsupp.liftAddHom fun β : I ↦ zmultiplesHom S (g β))
  have hcCol : Nonempty (IsColimit c) := by
    refine ⟨{
      desc := fun s ↦
        ⟨mkDesc (ULiftHom.objDown (C := AddCommGrpCat.{0}) s.pt) fun β ↦
          let α := Classical.choose (exists_gt β)
          let hα : β < α := Classical.choose_spec (exists_gt β)
          (s.ι.app (ULift.up α)).down.hom (Finsupp.single ⟨β, hα⟩ (1 : ℤ))⟩
      fac := fun s α ↦ by
        apply ULift.ext; apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext'
        intro x
        rcases x with ⟨β, hβα⟩
        apply AddMonoidHom.ext_int
        change (Finsupp.liftAddHom _ (Finsupp.mapDomain Subtype.val
            (Finsupp.single (⟨β, hβα⟩ : { β : I // β < α.down }) (1 : ℤ)))) =
          (s.ι.app α).down.hom (Finsupp.single (⟨β, hβα⟩ : { β : I // β < α.down }) (1 : ℤ))
        rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
        let α' := Classical.choose (exists_gt β)
        have hα' : β < α' := Classical.choose_spec (exists_gt β)
        let γ : I := max α' α.down
        have h1 : ULift.up α' ≤ ULift.up γ := le_max_left α' α.down
        have h2 : α ≤ ULift.up γ := le_max_right α' α.down
        have hw1 : (s.ι.app (ULift.up γ)).down.hom
            (Finsupp.single (⟨β, lt_of_lt_of_le hα' h1⟩ : { β : I // β < γ }) (1 : ℤ)) =
            (s.ι.app (ULift.up α')).down.hom (Finsupp.single ⟨β, hα'⟩ (1 : ℤ)) := by
          have h := congrArg (fun m ↦ m.down.hom (Finsupp.single ⟨β, hα'⟩ (1 : ℤ)))
            (s.w (homOfLE h1))
          change (s.ι.app (ULift.up γ)).down.hom
              (Finsupp.mapDomain _ (Finsupp.single (⟨β, hα'⟩ : { β : I // β < α' }) (1 : ℤ))) = _ at h
          rwa [Finsupp.mapDomain_single] at h
        have hw2 : (s.ι.app (ULift.up γ)).down.hom
            (Finsupp.single (⟨β, lt_of_lt_of_le hβα h2⟩ : { β : I // β < γ }) (1 : ℤ)) =
            (s.ι.app α).down.hom (Finsupp.single ⟨β, hβα⟩ (1 : ℤ)) := by
          have h := congrArg (fun m ↦ m.down.hom (Finsupp.single ⟨β, hβα⟩ (1 : ℤ)))
            (s.w (homOfLE h2))
          change (s.ι.app (ULift.up γ)).down.hom
              (Finsupp.mapDomain _ (Finsupp.single (⟨β, hβα⟩ : { β : I // β < α.down }) (1 : ℤ))) = _ at h
          rwa [Finsupp.mapDomain_single] at h
        exact hw1.symm.trans hw2
      uniq := fun s m hm ↦ by
        apply ULift.ext; apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext'
        intro β; apply AddMonoidHom.ext_int
        let α := Classical.choose (exists_gt β)
        have hα : β < α := Classical.choose_spec (exists_gt β)
        have h1 := congrArg (fun k ↦ k.down.hom (Finsupp.single ⟨β, hα⟩ (1 : ℤ)))
          (hm (ULift.up α))
        change m.down.hom (Finsupp.mapDomain Subtype.val (Finsupp.single ⟨β, hα⟩ (1 : ℤ))) =
          (s.ι.app (ULift.up α)).down.hom (Finsupp.single ⟨β, hα⟩ (1 : ℤ)) at h1
        rw [Finsupp.mapDomain_single] at h1
        change m.down.hom (Finsupp.single β (1 : ℤ)) =
          Finsupp.liftAddHom _ (Finsupp.single β (1 : ℤ))
        rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
        exact h1 }⟩
  -- `c` gives a colimit diagram in `abNerve`, so by `κ`-continuity `freePowersetAb.mapCocone c`
  -- must also be a colimit cocone in `AbCat`.
  have hColDiag : IsColimitDiagram (nerveCoconeDiagram c) :=
    (isColimitDiagram_nerveCoconeDiagram_iff c).2 hcCol
  have hPres : IsColimitDiagram (nerveCoconeDiagram c ≫ nerveMap freePowersetAb) :=
    hCont.preserves_colimit hFilt (nerveCoconeDiagram c) hColDiag
  rw [nerveCoconeDiagram_postcomp] at hPres
  obtain ⟨hColF⟩ := (isColimitDiagram_nerveCoconeDiagram_iff (freePowersetAb.mapCocone c)).1 hPres
  -- Exhibit a non-zero homomorphism `φ : (Set (I →₀ ℤ) →₀ ℤ) →+ ℤ` that vanishes on every stage `α`.
  let Zobj : AbCat := ULiftHom.objUp (AddCommGrpCat.of ℤ)
  let isBounded (S : Set (I →₀ ℤ)) : Prop :=
    ∃ α : I₁, S ⊆ Set.range (incl α).down.hom
  classical
  let φ : freePowersetAb.obj apex ⟶ Zobj :=
    ⟨AddCommGrpCat.ofHom (Finsupp.liftAddHom fun S : Set (I →₀ ℤ) ↦
      zmultiplesHom ℤ (if isBounded S then (0 : ℤ) else 1))⟩
  let zeroHom : freePowersetAb.obj apex ⟶ Zobj :=
    ⟨AddCommGrpCat.ofHom (0 : (Set (I →₀ ℤ) →₀ ℤ) →+ ℤ)⟩
  have hEqZero : φ = zeroHom := by
    apply hColF.hom_ext
    intro α
    apply ULift.ext; apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext'
    intro S; apply AddMonoidHom.ext_int
    change Finsupp.liftAddHom (fun T : Set (I →₀ ℤ) ↦
        zmultiplesHom ℤ (if isBounded T then (0 : ℤ) else 1))
        (Finsupp.mapDomain (Set.image (incl α).down.hom) (Finsupp.single S (1 : ℤ))) = 0
    rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
    have hbd : isBounded ((incl α).down.hom '' S) := ⟨α, Set.image_subset_range _ _⟩
    simp [hbd]
  have hEval := congrArg (fun m : freePowersetAb.obj apex ⟶ Zobj ↦
      m.down.hom (Finsupp.single (Set.univ : Set (I →₀ ℤ)) (1 : ℤ))) hEqZero
  change Finsupp.liftAddHom (fun T : Set (I →₀ ℤ) ↦
      zmultiplesHom ℤ (if isBounded T then (0 : ℤ) else 1))
      (Finsupp.single (Set.univ : Set (I →₀ ℤ)) (1 : ℤ)) = 0 at hEval
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul] at hEval
  have hUnbdd : ¬ isBounded (Set.univ : Set (I →₀ ℤ)) := by
    rintro ⟨α, hα⟩
    have hmem : Finsupp.single α.down (1 : ℤ) ∈ Set.range (incl α).down.hom :=
      hα (Set.mem_univ _)
    obtain ⟨v, hv⟩ := hmem
    let v' : { β : I // β < α.down } →₀ ℤ := v
    have hAt := congrArg (fun f : I →₀ ℤ ↦ f α.down) hv
    rw [Finsupp.single_eq_same] at hAt
    have hZero : (Finsupp.mapDomain Subtype.val v') α.down = 0 := by
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨⟨β, hβα⟩, hEq⟩
      exact lt_irrefl α.down (hEq ▸ hβα)
    rw [show (incl α).down.hom v = Finsupp.mapDomain Subtype.val v' from rfl, hZero] at hAt
    exact zero_ne_one hAt
  simp [hUnbdd] at hEval

/-- Negative control: `abNerve` is accessible, `𝟙 abNerve` lies in `Fun^A(abNerve, abNerve)`,
while `nerveMap freePowersetAb` is excluded from `Fun^A(abNerve, abNerve)`. -/
theorem negative_control_freePowersetAb :
    IsAccessibleQuasicategory.{0, 1} abNerve ∧
      (functorSimplicialSetVertexEquiv abNerve abNerve).symm (𝟙 abNerve) ∈
        (accessibleFunctors.{0, 1} abNerve abNerve).obj (op ⦋0⦌) ∧
      (functorSimplicialSetVertexEquiv abNerve abNerve).symm (nerveMap freePowersetAb) ∉
        (accessibleFunctors.{0, 1} abNerve abNerve).obj (op ⦋0⦌) := by
  refine ⟨isAccessible_abNerve, ?_, ?_⟩
  · rw [mem_accessibleFunctors_obj_zero, Equiv.apply_symm_apply]
    exact IsAccessibleFunctor.id_of_accessible isAccessible_abNerve
  · rw [mem_accessibleFunctors_obj_zero, Equiv.apply_symm_apply]
    exact not_isAccessibleFunctor_freePowersetAb

end

end HigherToposTheory.Examples.AccessibleFunctorCategories
