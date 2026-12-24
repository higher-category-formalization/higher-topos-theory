module

import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import Mathlib.Order.CompleteLattice.Basic

/-!
# Positive witnesses and negative controls for HTT Definition 5.5.3.1 (`Pr^L` and `Pr^R`)

We instantiate `prL.{0}` and `prR.{0}` inside `largeCatInfinity.{0}` with concrete, non-discrete
presentable ∞-categories and explicit functors between them:

1. **Positive objects** (in both `prL.{0}` and `prR.{0}`):
   - `nerve (ULift.{1} PUnit)`, `nerve (ULift.{1} Bool)` (non-discrete: `false ≠ true`), and
     `nerve (ULift.{1} (Bool × Bool))` (a 4-element complete Boolean lattice).
2. **Negative object control** (excluded from both `prL.{0}` and `prR.{0}`):
   - The empty simplicial set `⊥ : SSet.{1}` is a quasicategory that admits no initial object
     (empty colimit), so it is not presentable.
3. **Positive morphisms**:
   - `botInclusion : nerve (ULift.{1} PUnit) ⟶ nerve (ULift.{1} Bool)` (`() ↦ false`) is left
     adjoint to the unique projection and belongs to `prL.{0}`.
   - `topInclusion : nerve (ULift.{1} PUnit) ⟶ nerve (ULift.{1} Bool)` (`() ↦ true`) is an
     accessible right adjoint to the unique projection and belongs to `prR.{0}`.
   - `diagBool : nerve (ULift.{1} Bool) ⟶ nerve (ULift.{1} (Bool × Bool))` (`b ↦ (b, b)`) is both
     a left adjoint (to binary meet) and an accessible right adjoint (to binary join), so it
     belongs to both `prL.{0}` and `prR.{0}`.
4. **Negative morphism controls & separation**:
   - `topInclusion` lies in `prR.{0}` with both endpoints in `prL.{0}`, yet fails to preserve the
     empty colimit (`true ≠ false`), so it is excluded from `prL.{0}`.
   - `botInclusion` lies in `prL.{0}` with both endpoints in `prR.{0}`, yet fails to preserve the
     empty limit (`false ≠ true`), so it is excluded from `prR.{0}`.
   - Consequently `prL.{0} ≠ prR.{0}` as subcomplexes of `largeCatInfinity.{0}`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### Finite complete lattice nerves as presentable ∞-categories in `SSet.{1}` -/

private theorem admitsSmallColimits_nerve_completeLattice (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private theorem isPresentable_nerve_finiteCompleteLattice (P : Type 0) [CompleteLattice P]
    [Finite P] :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    ⟨nerve (ULift.{1} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} P)⟩

private theorem isAccessibleFunctor_nerve_finitePoset {P Q : Type 0}
    [PartialOrder P] [Finite P] [PartialOrder Q] (f : ULift.{1} P →o ULift.{1} Q) :
    IsAccessibleFunctor.{0, 1} (nerveMap f.monotone.functor) := by
  have hCard : HasCardinalLT (ULift.{1} P) Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    rw [Cardinal.mk_uLift]
    simp
  exact ⟨Cardinal.aleph0.{0},
    (isKappaContinuous_nerveMap Cardinal.isRegular_aleph0 hCard f).of_indexSize⟩

/-! ### Objects of `largeCatInfinity.{0}` -/

private abbrev unitCat : SmallQuasicategory.{1} :=
  ⟨nerve (ULift.{1} PUnit.{1}), inferInstance⟩

private abbrev boolCat : SmallQuasicategory.{1} :=
  ⟨nerve (ULift.{1} Bool), inferInstance⟩

private abbrev boolProdCat : SmallQuasicategory.{1} :=
  ⟨nerve (ULift.{1} (Bool × Bool)), inferInstance⟩

private abbrev emptySSet : SSet.{1} := ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1})

private instance : emptySSet.Quasicategory where
  hornFilling' n i σ₀ h0 _ :=
    False.elim (σ₀.app (op ⦋0⦌)
      ((horn.ι (n := n + 1) (i := i) (j := 0) (ne_of_lt h0)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))).2

private abbrev emptyCat : SmallQuasicategory.{1} := ⟨emptySSet, inferInstance⟩

/-! ### Explicit monotone maps and adjunctions -/

private def toUnitHom : ULift.{1} Bool →o ULift.{1} PUnit.{1} :=
  ⟨fun _ ↦ ULift.up PUnit.unit, fun _ _ _ ↦ le_rfl⟩

private def botHom : ULift.{1} PUnit.{1} →o ULift.{1} Bool :=
  ⟨fun _ ↦ ULift.up false, fun _ _ _ ↦ le_rfl⟩

private def topHom : ULift.{1} PUnit.{1} →o ULift.{1} Bool :=
  ⟨fun _ ↦ ULift.up true, fun _ _ _ ↦ le_rfl⟩

private def diagHom : ULift.{1} Bool →o ULift.{1} (Bool × Bool) :=
  ⟨fun b ↦ ULift.up (b.down, b.down), fun _ _ h ↦ ⟨h, h⟩⟩

private def meetHom : ULift.{1} (Bool × Bool) →o ULift.{1} Bool :=
  ⟨fun p ↦ ULift.up (p.down.1 ⊓ p.down.2), fun _ _ h ↦ inf_le_inf h.1 h.2⟩

private def joinHom : ULift.{1} (Bool × Bool) →o ULift.{1} Bool :=
  ⟨fun p ↦ ULift.up (p.down.1 ⊔ p.down.2), fun _ _ h ↦ sup_le_sup h.1 h.2⟩

private abbrev toUnitFunctor : boolCat.1 ⟶ unitCat.1 := nerveMap toUnitHom.monotone.functor
private abbrev botInclusion : unitCat.1 ⟶ boolCat.1 := nerveMap botHom.monotone.functor
private abbrev topInclusion : unitCat.1 ⟶ boolCat.1 := nerveMap topHom.monotone.functor
private abbrev diagFunctor : boolCat.1 ⟶ boolProdCat.1 := nerveMap diagHom.monotone.functor
private abbrev meetFunctor : boolProdCat.1 ⟶ boolCat.1 := nerveMap meetHom.monotone.functor
private abbrev joinFunctor : boolProdCat.1 ⟶ boolCat.1 := nerveMap joinHom.monotone.functor

private theorem botInclusion_adj_toUnit :
    IsQuasicategoryLeftAdjoint botInclusion toUnitFunctor :=
  isQuasicategoryLeftAdjoint_nerveMap
    (GaloisConnection.adjunction (l := botHom) (u := toUnitHom) fun _ b ↦ by
      change false ≤ b.down ↔ PUnit.unit.{1} ≤ PUnit.unit.{1}
      simp)

private theorem toUnit_adj_topInclusion :
    IsQuasicategoryLeftAdjoint toUnitFunctor topInclusion :=
  isQuasicategoryLeftAdjoint_nerveMap
    (GaloisConnection.adjunction (l := toUnitHom) (u := topHom) fun b _ ↦ by
      change PUnit.unit.{1} ≤ PUnit.unit.{1} ↔ b.down ≤ true
      simp)

private theorem diag_adj_meet :
    IsQuasicategoryLeftAdjoint diagFunctor meetFunctor :=
  isQuasicategoryLeftAdjoint_nerveMap
    (GaloisConnection.adjunction (l := diagHom) (u := meetHom) fun a p ↦ by
      change (a.down ≤ p.down.1 ∧ a.down ≤ p.down.2) ↔ a.down ≤ p.down.1 ⊓ p.down.2
      exact le_inf_iff.symm)

private theorem join_adj_diag :
    IsQuasicategoryLeftAdjoint joinFunctor diagFunctor :=
  isQuasicategoryLeftAdjoint_nerveMap
    (GaloisConnection.adjunction (l := joinHom) (u := diagHom) fun p b ↦ by
      change p.down.1 ⊔ p.down.2 ≤ b.down ↔ (p.down.1 ≤ b.down ∧ p.down.2 ≤ b.down)
      exact sup_le_iff)

/-! ### Positive witnesses -/

/-- Non-trivial presentable objects (`Bool` and `Bool × Bool`, both non-discrete) lie in both
`prL.{0}` and `prR.{0}`. -/
example :
    catInfinity.vertexEquiv.symm boolCat ∈ prL.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm boolCat ∈ prR.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm boolProdCat ∈ prL.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm boolProdCat ∈ prR.{0}.obj (op ⦋0⦌) := by
  have hBool := isPresentable_nerve_finiteCompleteLattice Bool
  have hProd := isPresentable_nerve_finiteCompleteLattice (Bool × Bool)
  rw [mem_prL_obj_zero_iff, mem_prR_obj_zero_iff, mem_prL_obj_zero_iff, mem_prR_obj_zero_iff]
  simp only [Equiv.apply_symm_apply]
  exact ⟨hBool, hBool, hProd, hProd⟩

/-- Positive morphisms: `botInclusion` belongs to `prL.{0}`, `topInclusion` belongs to `prR.{0}`,
and `diagFunctor : nerve (ULift Bool) ⟶ nerve (ULift (Bool × Bool))` belongs to both `prL.{0}`
and `prR.{0}`. -/
example :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv unitCat boolCat).symm botInclusion).val ∈
      prL.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv unitCat boolCat).symm topInclusion).val ∈
      prR.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv boolCat boolProdCat).symm diagFunctor).val ∈
      prL.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv boolCat boolProdCat).symm diagFunctor).val ∈
      prR.{0}.obj (op ⦋1⦌) := by
  have hUnit := isPresentable_nerve_finiteCompleteLattice PUnit.{1}
  have hBool := isPresentable_nerve_finiteCompleteLattice Bool
  have hProd := isPresentable_nerve_finiteCompleteLattice (Bool × Bool)
  refine ⟨mem_prL_of_isQuasicategoryLeftAdjoint hUnit hBool botInclusion_adj_toUnit,
    mem_prR_of_isQuasicategoryLeftAdjoint hBool hUnit toUnit_adj_topInclusion
      (isAccessibleFunctor_nerve_finitePoset topHom),
    mem_prL_of_isQuasicategoryLeftAdjoint hBool hProd diag_adj_meet,
    mem_prR_of_isQuasicategoryLeftAdjoint hProd hBool join_adj_diag
      (isAccessibleFunctor_nerve_finitePoset diagHom)⟩

/-! ### Negative controls and separation `prL ≠ prR` -/

/-- Negative object control: the empty quasicategory `⊥` is excluded from both `prL.{0}` and
`prR.{0}` because it admits no empty colimit (initial object). -/
example :
    catInfinity.vertexEquiv.symm emptyCat ∉ prL.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm emptyCat ∉ prR.{0}.obj (op ⦋0⦌) := by
  have hNotPres : ¬ IsPresentableQuasicategory.{0, 1} emptyCat.1 := by
    intro hPres
    have : FunctorToTypes.Small.{0} emptySSet := fun d ↦
      small_of_injective (β := PEmpty.{1}) (f := fun x : emptySSet.obj d ↦ False.elim x.2)
        (fun x ↦ False.elim x.2)
    obtain ⟨q, -, -⟩ := hPres.2 (K := emptySSet) (𝟙 emptySSet)
    exact (q.app (op ⦋0⦌) (simplicialRightConeVertex emptySSet)).2
  rw [mem_prL_obj_zero_iff, mem_prR_obj_zero_iff]
  simp only [Equiv.apply_symm_apply]
  exact ⟨hNotPres, hNotPres⟩

/-- Negative morphism control for `prL.{0}`: `topInclusion` (`() ↦ true`) fails to preserve the
empty colimit and is excluded from `prL.{0}`, even though both endpoints are presentable and
`topInclusion` belongs to `prR.{0}`. -/
theorem not_mem_prL_topInclusion :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv unitCat boolCat).symm topInclusion).val ∉
      prL.{0}.obj (op ⦋1⦌) := by
  rw [mem_prL_edgeEquiv_symm_iff]
  rintro ⟨-, -, hCol⟩
  have : FunctorToTypes.Small.{0} emptySSet := fun d ↦
    small_of_injective (β := PEmpty.{1}) (f := fun x : emptySSet.obj d ↦ False.elim x.2)
      (fun x ↦ False.elim x.2)
  let p : emptySSet ⟶ unitCat.1 :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.2
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact False.elim x.2 }
  let pt : (Δ[0] : SSet.{1}) ⟶ unitCat.1 := SSet.const (nerveEquiv.symm (ULift.up PUnit.unit))
  let c : simplicialRightCone emptySSet ⟶ unitCat.1 :=
    (nervePosetJoinHomEquiv emptySSet (Δ[0] : SSet.{1}) (ULift.{1} PUnit.{1})).symm
      ⟨(p, pt), fun y _ ↦ False.elim y.2⟩
  have hc : IsColimitDiagram c := by
    apply (isColimitDiagram_nerve_iff c).2
    refine ⟨fun _ ⟨y, _⟩ ↦ False.elim y.2, fun b _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  have hImg := (isColimitDiagram_nerve_iff (c ≫ topInclusion)).1 (hCol c hc)
  have hLe : posetNerveEval (simplicialRightConePoint.app emptySSet ≫ c ≫ topInclusion)
      (stdSimplex.obj₀Equiv.symm 0) ≤ ULift.up false := by
    apply hImg.2
    rintro _ ⟨y, _⟩
    exact False.elim y.2
  have hEval : posetNerveEval (simplicialRightConePoint.app emptySSet ≫ c ≫ topInclusion)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true := by
    rw [← Category.assoc]
    change posetNerveEval ((simplicialJoinInr emptySSet (Δ[0] : SSet.{1}) ≫ c) ≫ topInclusion)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true
    rw [nervePosetJoinHomEquiv_symm_inr]
    rfl
  rw [hEval] at hLe
  exact absurd hLe (by decide)

/-- Negative morphism control for `prR.{0}`: `botInclusion` (`() ↦ false`) fails to preserve the
empty limit and is excluded from `prR.{0}`, even though both endpoints are presentable and
`botInclusion` belongs to `prL.{0}`. -/
theorem not_mem_prR_botInclusion :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv unitCat boolCat).symm botInclusion).val ∉
      prR.{0}.obj (op ⦋1⦌) := by
  rw [mem_prR_edgeEquiv_symm_iff]
  rintro ⟨-, -, -, hLim⟩
  have : FunctorToTypes.Small.{0} emptySSet := fun d ↦
    small_of_injective (β := PEmpty.{1}) (f := fun x : emptySSet.obj d ↦ False.elim x.2)
      (fun x ↦ False.elim x.2)
  let p : emptySSet ⟶ unitCat.1 :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ False.elim x.2
      naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact False.elim x.2 }
  let pt : (Δ[0] : SSet.{1}) ⟶ unitCat.1 := SSet.const (nerveEquiv.symm (ULift.up PUnit.unit))
  let q : simplicialLeftCone emptySSet ⟶ unitCat.1 :=
    (nervePosetJoinHomEquiv (Δ[0] : SSet.{1}) emptySSet (ULift.{1} PUnit.{1})).symm
      ⟨(pt, p), fun _ y ↦ False.elim y.2⟩
  have hq : IsLimitDiagram q := by
    apply (isLimitDiagram_nerve_iff q).2
    refine ⟨fun _ ⟨y, _⟩ ↦ False.elim y.2, fun b _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  have hImg := (isLimitDiagram_nerve_iff (q ≫ botInclusion)).1 (hLim q hq)
  have hLe : ULift.up true ≤
      posetNerveEval (simplicialLeftConePoint.app emptySSet ≫ q ≫ botInclusion)
        (stdSimplex.obj₀Equiv.symm 0) := by
    apply hImg.2
    rintro _ ⟨y, _⟩
    exact False.elim y.2
  have hEval : posetNerveEval (simplicialLeftConePoint.app emptySSet ≫ q ≫ botInclusion)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up false := by
    rw [← Category.assoc]
    change posetNerveEval ((simplicialJoinInl (Δ[0] : SSet.{1}) emptySSet ≫ q) ≫ botInclusion)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up false
    rw [nervePosetJoinHomEquiv_symm_inl]
    rfl
  rw [hEval] at hLe
  exact absurd hLe (by decide)

/-- `prL.{0}` and `prR.{0}` are distinct subcategories of `largeCatInfinity.{0}`. -/
example : prL.{0} ≠ prR.{0} := by
  intro hEq
  have hIn : SSet.yonedaEquiv ((catInfinity.edgeEquiv unitCat boolCat).symm botInclusion).val ∈
      prL.{0}.obj (op ⦋1⦌) :=
    mem_prL_of_isQuasicategoryLeftAdjoint
      (isPresentable_nerve_finiteCompleteLattice PUnit.{1})
      (isPresentable_nerve_finiteCompleteLattice Bool)
      botInclusion_adj_toUnit
  rw [hEq] at hIn
  exact not_mem_prR_botInclusion hIn

/-- `prLOpIso.{0}` transports the `botInclusion` edge of `prL.{0}.op` strictly to an edge of
`largePrLOp.{0}` compatibly with `catInfinity.oppositeIso.{1}`. -/
example :
    ∃ y : (largePrLOp.{0} : SSet.{2}) _⦋1⦌,
      y.1 = catInfinity.oppositeIso.{1}.hom.app (op ⦋1⦌)
        (opObjEquiv.symm
          (SSet.yonedaEquiv ((catInfinity.edgeEquiv unitCat boolCat).symm botInclusion).val)) := by
  have hIn : SSet.yonedaEquiv ((catInfinity.edgeEquiv unitCat boolCat).symm botInclusion).val ∈
      prL.{0}.obj (op ⦋1⦌) :=
    mem_prL_of_isQuasicategoryLeftAdjoint
      (isPresentable_nerve_finiteCompleteLattice PUnit.{1})
      (isPresentable_nerve_finiteCompleteLattice Bool)
      botInclusion_adj_toUnit
  let x : (prL.{0} : SSet.{2}).op _⦋1⦌ := opObjEquiv.symm ⟨_, hIn⟩
  refine ⟨prLOpIso.{0}.hom.app (op ⦋1⦌) x, ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app prLOpIso_hom_ι.{0} (op ⦋1⦌)) x
  exact h

end

end HigherToposTheory.Examples
