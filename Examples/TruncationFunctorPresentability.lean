module

import HigherToposTheory.Chapter5.TruncationFunctorPresentability
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.InfinityToposPoints
import Mathlib.Order.CompleteLattice.Basic

/-!
# Examples for HTT Remarks 5.5.6.20 and 5.5.6.21

1. Positive (Remark 5.5.6.20): the standard 2-simplex `Δ[2]` has a `(-2)`-truncation functor.
   Its space of truncation functors is a nonempty, weakly contractible Kan complex, and every
   truncation functor sends the initial vertex to the final vertex.
2. Positive (Remarks 5.5.6.20 and 5.5.6.21): in the ∞-topos `spaces`, for every `k ≥ -2`,
   any two `k`-truncation functors are equivalent, the space of them is contractible,
   `τ≤k spaces` admits small colimits, and `Disc(spaces)` admits all small ordinary colimits.
3. Positive (Remark 5.5.6.21, ordinary presentability bridge): the walking arrow
   `nerve (ULift.{1} Bool)` is a presentable quasicategory whose objects are all `0`-truncated;
   hence `τ≤0 (nerve (ULift.{1} Bool))` is presentable and both `ULift.{1} Bool` and
   `Disc(nerve (ULift.{1} Bool))` are presentable (locally presentable) ordinary categories in
   the sense of HTT Definition A.1.1.2.
4. Negative (Remarks 5.5.6.20 and 5.5.6.21): the nerve of the discrete category on `Bool` has
   no final object, hence no `(-2)`-truncation functor; moreover its discrete-object category
   `Disc(nerve (Discrete Bool))` fails `HasColimitsOfSize.{0, 0}` and `IsOrdinaryPresentable.{0}`,
   so `τ≤0 (nerve (Discrete Bool))` is not a presentable quasicategory.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.TruncationFunctorPresentability
open scoped Simplicial

namespace HigherToposTheoryExamples.TruncationFunctorPresentability

noncomputable section

/-! ### 1. The standard 2-simplex (Remark 5.5.6.20) -/

private abbrev triangle : SSet.{0} := Δ[2]
private abbrev vertex (i : Fin 3) : triangle _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private instance : triangle.Quasicategory := quasicategory_stdSimplex 2

private theorem truncated_eq_hFinal : truncatedObjectProperty (-2) triangle = hFinal triangle := by
  funext c
  exact propext ((isTruncatedObject_neg_two_iff_isFinal _).trans
    (SimplicialMap.isHFinal_iff_isFinal _).symm)

private theorem isFinal_eq_last {v : triangle _⦋0⦌}
    (hv : LeanFormalizations.Quasicategories.IsFinal triangle v) : v = vertex 2 := by
  obtain ⟨e, he₁, he₀⟩ := hv.exists_hom (vertex 2)
  have hs : e 0 = 2 := congrArg (fun x : triangle _⦋0⦌ ↦ x 0) he₁
  have ht : e 1 = v 0 := congrArg (fun x : triangle _⦋0⦌ ↦ x 0) he₀
  have hh : 2 ≤ v 0 := by
    rw [← hs, ← ht]
    exact (stdSimplex.objEquiv e).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  exact le_antisymm (Fin.le_last _) hh

/-- `Δ[2]` has a `(-2)`-truncation functor. -/
theorem hasTruncationFunctor_triangle : HasTruncationFunctor (-2) triangle := by
  have h2 : SimplicialMap.IsHFinal (vertex 2) :=
    (SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_stdSimplex_two_two
  exact (hasTruncationFunctor_iff_isReflectiveSubcategory).2
    (truncated_eq_hFinal ▸ isReflectiveSubcategory_hFinal_of_exists_isHFinal ⟨vertex 2, h2⟩)

/-- The space of `(-2)`-truncation functors of `Δ[2]` is a nonempty, weakly contractible Kan
complex. -/
example :
    Nonempty ((TruncationFunctorSpace (-2) triangle hasTruncationFunctor_triangle) _⦋0⦌) ∧
      (TruncationFunctorSpace (-2) triangle hasTruncationFunctor_triangle).KanComplex ∧
        HigherToposTheory.IsWeaklyContractible
          (TruncationFunctorSpace (-2) triangle hasTruncationFunctor_triangle) :=
  ⟨TruncationFunctorSpace.nonempty _, kanComplex_truncationFunctorSpace _,
    isWeaklyContractible_truncationFunctorSpace _⟩

/-- Any two `(-2)`-truncation functors of `Δ[2]` are equivalent, both as functors to `τ≤-2 Δ[2]`
and as endofunctors of `Δ[2]`, and each sends the initial vertex to the final vertex. -/
example {R R' : triangle ⟶ (truncatedObjects (-2) triangle : SSet.{0})}
    (hR : IsTruncationFunctor (-2) triangle R) (hR' : IsTruncationFunctor (-2) triangle R') :
    AreHomotopic R R' ∧
      AreHomotopic (R ≫ (truncatedObjects (-2) triangle).ι)
        (R' ≫ (truncatedObjects (-2) triangle).ι) ∧
      (R ≫ (truncatedObjects (-2) triangle).ι).app (op ⦋0⦌) (vertex 0) = vertex 2 := by
  refine ⟨hR.areHomotopic hR', hR.areHomotopic_comp_ι hR', ?_⟩
  let y := R.app (op ⦋0⦌) (vertex 0)
  have hy : IsTruncatedObject (-2) y.val :=
    (mem_fullSubcategory_obj_zero (truncatedObjectProperty (-2) triangle) y.val).1 y.property
  exact isFinal_eq_last ((isTruncatedObject_neg_two_iff_isFinal _).1 hy)

/-! ### 2. The ∞-topos of spaces (Remarks 5.5.6.20 and 5.5.6.21) -/

private theorem spacesTopos : IsInfinityTopos.{0, 1} spaces.{0} :=
  isInfinityTopos_spaces.{0}

private instance : spaces.{0}.Quasicategory := spacesTopos.quasicategory_ambient

/-- In `spaces`, for `k ≥ -2`, `k`-truncation functors exist, any two are equivalent, the space
of them is contractible, `τ≤k spaces` admits small colimits, and `Disc(spaces)` admits small
ordinary colimits. -/
example {k : ℤ} (hk : -2 ≤ k) :
    HasTruncationFunctor k spaces.{0} ∧
      (∀ R R' : spaces.{0} ⟶ (truncatedObjects k spaces.{0} : SSet.{1}),
        IsTruncationFunctor k spaces.{0} R → IsTruncationFunctor k spaces.{0} R' →
          AreHomotopic R R') ∧
      HigherToposTheory.IsWeaklyContractible
        (TruncationFunctorSpace k spaces.{0} (spacesTopos.hasTruncationFunctor hk)) ∧
      PresheafAmbient.AdmitsSmallColimits.{0, 1} (truncatedObjects k spaces.{0} : SSet.{1}) ∧
      HasColimitsOfSize.{0, 0} (discreteObjectsCategory spaces.{0}) :=
  ⟨spacesTopos.hasTruncationFunctor hk, fun _ _ hR hR' ↦ hR.areHomotopic hR',
    (spacesTopos.truncationFunctorSpace_contractible hk).2.2,
    spacesTopos.admitsSmallColimits_truncatedObjects hk,
    spacesTopos.hasColimitsOfSize_discreteObjectsCategory⟩

/-! ### 3. Positive witness for Remark 5.5.6.21: ordinary presentability of `Disc(C)` -/

/-- Every object of the nerve of a thin category (every hom-set is a subsingleton) is
`0`-truncated. -/
private theorem isTruncatedObject_zero_nerve_of_subsingleton_hom
    {D : Type u} [SmallCategory D] [∀ a b : D, Subsingleton (a ⟶ b)]
    (y : (nerve D) _⦋0⦌) : IsTruncatedObject 0 y := by
  intro x
  have hSub : ∀ n : ℕ, Subsingleton ((HigherToposTheory.rightMappingSpace (C := nerve D) x y) _⦋n⦌) := by
    intro n
    refine ⟨fun σ₁ σ₂ ↦ ?_⟩
    apply SSet.yonedaEquiv.symm.injective
    apply (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y).injective
    apply Subtype.ext
    apply (cancel_epi (simplicialJoinStdIso n 0).inv).1
    apply SSet.yonedaEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    let f₁ := HigherToposTheory.rightMappingSpaceHomEquiv
      (Δ[n] : SSet.{u}) x y (SSet.yonedaEquiv.symm σ₁)
    let f₂ := HigherToposTheory.rightMappingSpaceHomEquiv
      (Δ[n] : SSet.{u}) x y (SSet.yonedaEquiv.symm σ₂)
    have heval (f : { g : simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ nerve D //
        simplicialJoinInl Δ[n] Δ[0] ≫ g = SSet.const x ∧
        simplicialJoinInr Δ[n] Δ[0] ≫ g = SSet.const y }) :
        (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ f.val)).obj i =
          if i.val < n + 1 then x.obj 0 else y.obj 0 := by
      have hobj : (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ f.val)).obj i =
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 0 + 1⦌ i) ≫
            (simplicialJoinStdIso n 0).inv ≫ f.val)).obj 0 := by
        have hnat := ConcreteCategory.congr_hom
          (((simplicialJoinStdIso n 0).inv ≫ f.val).naturality
            (SimplexCategory.const ⦋0⦌ ⦋n + 0 + 1⦌ i).op)
          (SSet.yonedaEquiv (𝟙 (Δ[n + 0 + 1] : SSet.{u})))
        exact (congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0) hnat).symm
      rw [hobj]
      by_cases hi : i.val < n + 1
      · simp only [hi, ↓reduceIte]
        let j : Fin (n + 1) := ⟨i.val, hi⟩
        have hconst : SimplexCategory.const ⦋0⦌ ⦋n + 0 + 1⦌ i =
            SimplexCategory.const ⦋0⦌ ⦋n⦌ j ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ := by
          ext k; fin_cases k; rfl
        have hmap : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 0 + 1⦌ i) ≫
            (simplicialJoinStdIso n 0).inv =
            stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) ≫ simplicialJoinInl Δ[n] Δ[0] := by
          rw [hconst, stdSimplex.map_comp, Category.assoc,
            ← simplicialJoinStdIso_inl n 0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [← Category.assoc, hmap, Category.assoc, f.property.1]
        have hcomp : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) ≫ SSet.const x =
            SSet.const x := rfl
        rw [hcomp]
        exact congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0) (SSet.yonedaEquiv_const x)
      · simp only [hi, ↓reduceIte]
        have hilast : i.val = n + 1 := by
          have hlt : i.val < n + 0 + 1 + 1 := i.isLt
          omega
        have hconst : SimplexCategory.const ⦋0⦌ ⦋n + 0 + 1⦌ i =
            AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌ := by
          ext k; fin_cases k
          change i.val = _
          rw [hilast]
          rfl
        have hmap : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 0 + 1⦌ i) ≫
            (simplicialJoinStdIso n 0).inv = simplicialJoinInr Δ[n] Δ[0] := by
          rw [hconst, ← simplicialJoinStdIso_inr n 0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [← Category.assoc, hmap, f.property.2]
        exact congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0) (SSet.yonedaEquiv_const y)
    exact (heval f₁).trans (heval f₂).symm
  by_cases hne : Nonempty ((HigherToposTheory.rightMappingSpace (C := nerve D) x y) _⦋0⦌)
  · obtain ⟨v⟩ := hne
    have hTerm : IsTerminal (HigherToposTheory.rightMappingSpace (C := nerve D) x y) :=
      IsTerminal.ofUniqueHom (fun Z ↦ Z.const v) fun Z g ↦
        NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ (hSub d.unop.len).elim _ _)
    exact isHomotopyTruncated_of_isTerminal hTerm 0
  · have : (HigherToposTheory.rightMappingSpace (C := nerve D) x y).KanComplex :=
      rightMappingSpace_kanComplex x y
    have : IsEmpty ((HigherToposTheory.rightMappingSpace (C := nerve D) x y) _⦋0⦌) :=
      not_nonempty_iff.1 hne
    exact isHomotopyTruncated_of_isEmpty (by decide : -1 ≤ (0 : ℤ))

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

/-- The nerve of the walking arrow `ULift.{1} Bool` is a presentable quasicategory. -/
theorem isPresentable_nerve_uliftBool :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} Bool)) := by
  have hSmallF : FunctorToTypes.Small.{0} (nerve (ULift.{1} Bool)) := fun d ↦ by
    let e : ComposableArrows Bool d.unop.len ≃ ComposableArrows (ULift.{1} Bool) d.unop.len :=
      { toFun := fun f ↦
          { obj := fun i ↦ ULift.up (f.obj i)
            map := fun h ↦ homOfLE (show f.obj _ ≤ f.obj _ from leOfHom (f.map h))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun g ↦
          { obj := fun i ↦ (g.obj i).down
            map := fun h ↦ homOfLE (show (g.obj _).down ≤ (g.obj _).down from
              leOfHom (X := ULift.{1} Bool) (g.map h))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        left_inv := fun f ↦ ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun g ↦ ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
    exact small_of_injective e.symm.injective
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} Bool)) :=
    ⟨nerve (ULift.{1} Bool), hSmallF, inferInstance, 𝟙 _, SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} Bool)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT Bool Cardinal.aleph0.{0} := by
    unfold HasCardinalLT; simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} Bool))
      Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} Bool)⟩

/-- Since every object of `nerve (ULift.{1} Bool)` is `0`-truncated, `τ≤0 (nerve (ULift.{1} Bool))`
is isomorphic to `nerve (ULift.{1} Bool)` and hence presentable. -/
theorem isPresentable_truncatedObjects_zero_uliftBool :
    IsPresentableQuasicategory.{0, 1} (truncatedObjects 0 (nerve (ULift.{1} Bool)) : SSet.{1}) := by
  have hAll : ∀ y : (nerve (ULift.{1} Bool)) _⦋0⦌, IsTruncatedObject 0 y :=
    isTruncatedObject_zero_nerve_of_subsingleton_hom
  let inv : nerve (ULift.{1} Bool) ⟶ (truncatedObjects 0 (nerve (ULift.{1} Bool)) : SSet.{1}) :=
    { app := fun d ↦ TypeCat.ofHom fun σ ↦ ⟨σ, fun i ↦ hAll _⟩
      naturality := fun _ _ _ ↦ rfl }
  have hIso : IsIso inv := by
    refine ⟨⟨(truncatedObjects 0 (nerve (ULift.{1} Bool))).ι, rfl, ?_⟩⟩
    exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  exact isPresentable_nerve_uliftBool.of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso inv)

/-- Remark 5.5.6.21 ordinary-presentability bridge exercised non-vacuously on
`nerve (ULift.{1} Bool)`: both `ULift.{1} Bool` and `Disc(nerve (ULift.{1} Bool))` are ordinary
presentable (locally presentable) categories in the sense of HTT Definition A.1.1.2. -/
example :
    IsOrdinaryPresentable.{0} (ULift.{1} Bool) ∧
      IsOrdinaryPresentable.{0} (discreteObjectsCategory (nerve (ULift.{1} Bool))) ∧
      IsLocallyPresentable.{0} (discreteObjectsCategory (nerve (ULift.{1} Bool))) :=
  ⟨isOrdinaryPresentable_of_isPresentableQuasicategory_nerve (ULift.{1} Bool)
      isPresentable_nerve_uliftBool,
    isOrdinaryPresentable_discreteObjectsCategory_of_isPresentableQuasicategory
      isPresentable_truncatedObjects_zero_uliftBool,
    isLocallyPresentable_discreteObjectsCategory_of_isPresentableQuasicategory
      isPresentable_truncatedObjects_zero_uliftBool⟩

/-! ### 4. Negative controls: `nerve (Discrete Bool)` -/

/-- The nerve of the discrete category on `Bool` has no final object. -/
theorem not_isFinal_discreteBool (v : (nerve (Discrete Bool)) _⦋0⦌) :
    ¬ LeanFormalizations.Quasicategories.IsFinal (nerve (Discrete Bool)) v := by
  intro hv
  let b := (v.obj 0).as
  obtain ⟨edge, h1, h0⟩ := hv.exists_hom (nerveEquiv.symm (Discrete.mk (!b)))
  have hsrc : edge.obj 0 = Discrete.mk (!b) :=
    congrArg (fun c : ComposableArrows (Discrete Bool) 0 ↦ c.obj 0) h1
  have htgt : edge.obj 1 = v.obj 0 :=
    congrArg (fun c : ComposableArrows (Discrete Bool) 0 ↦ c.obj 0) h0
  have hHom : Discrete.mk (!b) ⟶ Discrete.mk (v.obj 0).as :=
    eqToHom hsrc.symm ≫ edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫ eqToHom htgt
  have hEq := Discrete.eq_of_hom hHom
  cases hb : b <;> simp_all [b]

/-- Negative control for Remark 5.5.6.20: `nerve (Discrete Bool)` has no `(-2)`-truncation
functor, because its full subcategory of `(-2)`-truncated objects is empty. -/
theorem not_hasTruncationFunctor_discreteBool : ¬ HasTruncationFunctor (-2) (nerve (Discrete Bool)) := by
  rintro ⟨R, -⟩
  let y := R.app (op ⦋0⦌) (nerveEquiv.symm (Discrete.mk true))
  have hy : IsTruncatedObject (-2) y.val :=
    (mem_fullSubcategory_obj_zero (truncatedObjectProperty (-2) _) y.val).1 y.property
  exact not_isFinal_discreteBool _ ((isTruncatedObject_neg_two_iff_isFinal _).1 hy)

/-- Negative control for Remark 5.5.6.21: `Disc(nerve (Discrete Bool))` has no initial object,
hence fails `HasColimitsOfSize.{0, 0}` and `IsOrdinaryPresentable.{0}`, and therefore
`τ≤0 (nerve (Discrete Bool))` is not a presentable quasicategory. -/
theorem not_isOrdinaryPresentable_discreteObjectsCategory_discreteBool :
    ¬ IsOrdinaryPresentable.{0} (discreteObjectsCategory (nerve (Discrete Bool))) := by
  intro hPres
  have : IsLocallyPresentable.{0} (discreteObjectsCategory (nerve (Discrete Bool))) :=
    (isOrdinaryPresentable_iff_isLocallyPresentable _).1 hPres
  let emptyDiag : Discrete PEmpty.{1} ⥤ discreteObjectsCategory (nerve (Discrete Bool)) :=
    Functor.empty _
  let bot : discreteObjectsCategory (nerve (Discrete Bool)) := colimit emptyDiag
  let toObj (X : discreteObjectsCategory (nerve (Discrete Bool))) : bot ⟶ X :=
    colimit.desc emptyDiag
      { pt := X
        ι := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } }
  let t : discreteObjectsCategory (nerve (Discrete Bool)) :=
    SSet.HomotopyCategory.mk ⟨nerveEquiv.symm (Discrete.mk true),
      (mem_fullSubcategory_obj_zero _ _).2
        (isTruncatedObject_zero_nerve_of_subsingleton_hom _)⟩
  let f : discreteObjectsCategory (nerve (Discrete Bool)) :=
    SSet.HomotopyCategory.mk ⟨nerveEquiv.symm (Discrete.mk false),
      (mem_fullSubcategory_obj_zero _ _).2
        (isTruncatedObject_zero_nerve_of_subsingleton_hom _)⟩
  let F : discreteObjectsCategory (nerve (Discrete Bool)) ⥤ Discrete Bool :=
    (hoFunctor.map (truncatedObjects 0 (nerve (Discrete Bool))).ι ≫
      nerveAdjunction.counit.app (Cat.of (Discrete Bool))).toFunctor
  have hObj (b : Bool) :
      (nerveAdjunction.counit.app (Cat.of (Discrete Bool))).toFunctor.obj
        (SSet.HomotopyCategory.mk (X := nerve (Discrete Bool)) (nerveEquiv.symm (Discrete.mk b))) =
        Discrete.mk b := by
    have h := congrArg (fun φ : nerve (Discrete Bool) ⟶ nerve (Discrete Bool) ↦
      nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm (Discrete.mk b))))
      (nerveAdjunction.right_triangle_components (Cat.of (Discrete Bool)))
    have hu := nerveAdjunction_unit_vertex (C := nerve (Discrete Bool))
      (nerveEquiv.symm (Discrete.mk b))
    change (nerveAdjunction.counit.app (Cat.of (Discrete Bool))).toFunctor.obj
      (nerveEquiv ((nerveAdjunction.unit.app (nerve (Discrete Bool))).app (op ⦋0⦌)
        (nerveEquiv.symm (Discrete.mk b)))) = Discrete.mk b at h
    erw [hu] at h
    exact h
  have h1 : (F.obj bot).as = true :=
    (Discrete.eq_of_hom (F.map (toObj t) : Discrete.mk (F.obj bot).as ⟶ Discrete.mk (F.obj t).as)).trans
      (congrArg Discrete.as (hObj true))
  have h2 : (F.obj bot).as = false :=
    (Discrete.eq_of_hom (F.map (toObj f) : Discrete.mk (F.obj bot).as ⟶ Discrete.mk (F.obj f).as)).trans
      (congrArg Discrete.as (hObj false))
  exact Bool.noConfusion (h1.symm.trans h2)

/-- By the contrapositive of Remark 5.5.6.21, `τ≤0 (nerve (Discrete Bool))` is not a presentable
quasicategory. -/
theorem not_isPresentable_truncatedObjects_zero_discreteBool :
    ¬ IsPresentableQuasicategory.{0, 0} (truncatedObjects 0 (nerve (Discrete Bool)) : SSet.{0}) :=
  fun h ↦ not_isOrdinaryPresentable_discreteObjectsCategory_discreteBool
    (isOrdinaryPresentable_discreteObjectsCategory_of_isPresentableQuasicategory h)

end

end HigherToposTheoryExamples.TruncationFunctorPresentability
