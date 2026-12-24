import HigherToposTheory.Chapter1.NerveOuterHorns
import HigherToposTheory.Chapter2.PosetNerveFibers
import HigherToposTheory.Chapter5.FilteredInitialFiber
import HigherToposTheory.Chapter5.RightExact

/-!
# Examples and negative controls for HTT Lemma 5.3.2.6

1. Universe-polymorphic refutation of the printed Kan condition (`SSet.{1}`, `κ = ℵ₀ : Cardinal.{0}`).
2. Moving surjective Cartesian fibration `nerve (Fin 3) ⟶ nerve (Fin 2)` (`0, 1 ↦ 0; 2 ↦ 1`):
   filtered total space, non-isomorphic fibers over `0` (2 vertices, filtered, weakly contractible,
   not Kan) and `1` (1 vertex, Kan), with left-cofinal / weak-homotopy-equivalent initial fiber
   inclusion.
3. Moving surjective Cartesian fibration `nerve (Fin 3) ⟶ nerve (Fin 2)` (`0 ↦ 0; 1, 2 ↦ 1`):
   not a right fibration (fiber over `1` is not Kan), yet its initial fiber over `0` is a
   contractible Kan complex (`trivialKanFibrations`).
4. Moving right fibration `(nerve (Fin 2))_{/0} ⟶ nerve (Fin 2)`: filtered total space,
   nonempty contractible Kan fiber over initial vertex `0`, empty (non-weakly-contractible)
   fiber over non-initial vertex `1`.
5. Non-filtered, non-weakly-contractible moving Cartesian fibration
   `nerve ((Unit ⊕ Unit) × Fin 3) ⟶ nerve (Fin 2)`: the initial-fiber inclusion is still left
   cofinal and a weak homotopy equivalence, so neither total space nor initial fiber is weakly
   contractible.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite HigherToposTheory SSet
open LeanFormalizations.Quasicategories (IsLeftCofinal)
open scoped Simplicial SSet.modelCategoryQuillen

/-! ### 1. Original universe-polymorphic counterexample to the printed Kan condition -/

example : ∃ (E B : SSet.{1}) (p : E ⟶ B) (b : B _⦋0⦌),
    B.Quasicategory ∧ IsCartesianFibration p ∧ IsKappaFiltered E Cardinal.aleph0.{0} ∧
      SimplicialMap.IsHInitial b ∧
      (IsWeaklyContractible (pullback p (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B)) ∧
        ¬ (pullback p (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B)).KanComplex) := by
  obtain ⟨(E : SSet.{1}), B, p, b, hB, hp, hE, hb, hNotKan⟩ :=
    exists_isKappaFiltered_isCartesianFibration_initialFiber_not_kanComplex Cardinal.isRegular_aleph0.{0}
  let : B.Quasicategory := hB
  exact ⟨E, B, p, b, hB, hp, hE, hb,
    isWeaklyContractible_initialFiber_of_isCartesianFibration p hp hE b hb, hNotKan⟩

namespace FilteredInitialFiberExamples

private lemma kanComplex_of_iso {X Y : SSet.{0}} (e : X ≅ Y) [X.KanComplex] : Y.KanComplex := by
  have : Fibration e.inv := (HomotopicalAlgebra.fibration_iff e.inv).2 (MorphismProperty.of_isIso _ _)
  exact isFibrant_of_fibration e.inv

private lemma kanComplex_nerve_of_unique {A : Type} [PartialOrder A] [Unique A] :
    (nerve A).KanComplex := by
  let pt : (⊤_ SSet.{0}) ⟶ nerve A :=
    (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).inv ≫
      SSet.const (ComposableArrows.mk₀ default : (nerve A) _⦋0⦌)
  have hIso : IsIso (terminal.from (nerve A)) := by
    refine ⟨pt, ?_, terminalIsTerminal.hom_ext _ _⟩
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
  change Fibration (terminal.from (nerve A))
  exact (HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.of_isIso _ _)

private lemma not_kanComplex_nerve_of_lt {A : Type} [PartialOrder A] {x y : A} (hxy : x < y) :
    ¬ (nerve A).KanComplex := by
  intro hKan
  have hfill : ∀ f : (Λ[2, 2] : SSet.{0}) ⟶ nerve A,
      ∃ g : (Δ[2] : SSet.{0}) ⟶ nerve A, Λ[2, 2].ι ≫ g = f := fun f ↦ by
    obtain ⟨g, hg⟩ := hKan.hornFilling f
    exact ⟨g, hg.symm⟩
  have hGrp : IsGroupoid A := (nerve_outerTwoHornFilling_iff_isGroupoid A).1 hfill
  have hIso : IsIso (homOfLE hxy.le) := hGrp.all_isIso (homOfLE hxy.le)
  exact not_le_of_gt hxy (leOfHom (inv (homOfLE hxy.le)))

private abbrev v0 : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ (0 : Fin 2)
private abbrev v1 : (nerve (Fin 2)) _⦋0⦌ := ComposableArrows.mk₀ (1 : Fin 2)

private lemma isHInitial_fin2_zero : SimplicialMap.IsHInitial v0 :=
  SimplicialMap.isHInitial_nerve_of_forall_le fun _ ↦ Fin.zero_le _

private lemma not_isHInitial_fin2_one : ¬ SimplicialMap.IsHInitial v1 := by
  intro h
  obtain ⟨hInit⟩ := SimplicialMap.IsHInitial.nonempty_isInitial_nerve h
  have hle : (1 : Fin 2) ≤ 0 := leOfHom (hInit.to (0 : Fin 2))
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

private lemma isKappaFiltered_nerve_fin3 {κ : Cardinal.{0}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve (Fin 3)) κ :=
  (isKappaFiltered_nerve_iff hκ).2 fun _ _ ↦ ⟨2, fun x _ ↦ Fin.le_last x⟩

/-! ### 2. Moving surjective Cartesian fibration with non-Kan initial fiber and Kan other fiber -/

/-- `0, 1 ↦ 0` and `2 ↦ 1` on `Fin 3 →o Fin 2`. -/
private def collapseLeft : Fin 3 →o Fin 2 where
  toFun
    | 0 => 0
    | 1 => 0
    | 2 => 1
  monotone' := by decide

private lemma collapseLeft_greatest (b : Fin 3) (k : Fin 2) (hk : k ≤ collapseLeft b) :
    ∃ a : Fin 3, ∃ _ : a ≤ b, collapseLeft a = k ∧
      ∀ x : Fin 3, x ≤ b → collapseLeft x ≤ collapseLeft a → x ≤ a := by
  fin_cases b <;> fin_cases k
  · exact ⟨0, le_rfl, rfl, fun _ hx _ ↦ hx⟩
  · exfalso; exact (by decide : ¬ (1 : Fin 2) ≤ 0) hk
  · exact ⟨1, le_rfl, rfl, fun _ hx _ ↦ hx⟩
  · exfalso; exact (by decide : ¬ (1 : Fin 2) ≤ 0) hk
  · exact ⟨1, by decide, rfl, fun x _ hx ↦ by fin_cases x <;> simp_all [collapseLeft]⟩
  · exact ⟨2, le_rfl, rfl, fun x _ _ ↦ Fin.le_last x⟩

private lemma collapseLeft_isFibered : collapseLeft.monotone.functor.IsFibered :=
  isFibered_orderHom_of_exists_greatest collapseLeft collapseLeft_greatest

private abbrev pLeft : nerve (Fin 3) ⟶ nerve (Fin 2) :=
  nerveMap collapseLeft.monotone.functor

private lemma isCartesianFibration_pLeft : IsCartesianFibration pLeft :=
  (isCartesianFibration_nerveMap_iff_isFibered _).2 collapseLeft_isFibered

example :
    IsCartesianFibration pLeft ∧
    IsFiltered (nerve (Fin 3)) ∧
    SimplicialMap.IsHInitial v0 ∧
    IsLeftCofinal (pullback.fst pLeft (posetNerveVertex (0 : Fin 2))) ∧
    IsCofinal (SSet.opFunctor.map (pullback.fst pLeft (posetNerveVertex (0 : Fin 2)))) ∧
    simplicialGeometricWeakEquivalences (pullback.fst pLeft (posetNerveVertex (0 : Fin 2))) ∧
    IsFiltered (pullback pLeft (posetNerveVertex (0 : Fin 2))) ∧
    IsWeaklyContractible (pullback pLeft (posetNerveVertex (0 : Fin 2))) ∧
    ¬ (pullback pLeft (posetNerveVertex (0 : Fin 2))).KanComplex ∧
    (pullback pLeft (posetNerveVertex (1 : Fin 2))).KanComplex ∧
    ¬ IsRightFibration pLeft := by
  have hp := isCartesianFibration_pLeft
  have hE : IsFiltered (nerve (Fin 3)) := isKappaFiltered_nerve_fin3 Cardinal.isRegular_aleph0
  have hb := isHInitial_fin2_zero
  have hNotKan0 : ¬ (pullback pLeft (posetNerveVertex (0 : Fin 2))).KanComplex := by
    intro hKan
    let e := (posetNerveFiber_isPullback collapseLeft (0 : Fin 2)).isoPullback
    have : (nerve (OrderHomFiber collapseLeft (0 : Fin 2))).KanComplex :=
      kanComplex_of_iso e.symm
    exact not_kanComplex_nerve_of_lt
      (x := (⟨0, rfl⟩ : OrderHomFiber collapseLeft (0 : Fin 2)))
      (y := (⟨1, rfl⟩ : OrderHomFiber collapseLeft (0 : Fin 2)))
      (by decide) this
  have hKan1 : (pullback pLeft (posetNerveVertex (1 : Fin 2))).KanComplex := by
    let : Unique (OrderHomFiber collapseLeft (1 : Fin 2)) :=
      { default := ⟨2, rfl⟩
        uniq := fun ⟨a, ha⟩ ↦ by
          fin_cases a <;> simp [collapseLeft] at ha ⊢ }
    have : (nerve (OrderHomFiber collapseLeft (1 : Fin 2))).KanComplex :=
      kanComplex_nerve_of_unique
    exact kanComplex_of_iso (posetNerveFiber_isPullback collapseLeft (1 : Fin 2)).isoPullback
  refine ⟨hp, hE, hb,
    isLeftCofinal_initialFiberInclusion_of_isCartesianFibration pLeft hp v0 hb,
    isCofinal_op_initialFiberInclusion_of_isCartesianFibration pLeft hp v0 hb,
    simplicialGeometricWeakEquivalences_initialFiberInclusion_of_isCartesianFibration pLeft hp v0 hb,
    isKappaFiltered_initialFiber_of_isCartesianFibration pLeft hp hE v0 hb,
    isWeaklyContractible_initialFiber_of_isCartesianFibration_of_isFiltered pLeft hp hE v0 hb,
    hNotKan0, hKan1, ?_⟩
  intro hR
  exact hNotKan0 (((isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber pLeft).1 hR).2 v0)

/-! ### 3. Moving non-right Cartesian fibration whose initial fiber IS a contractible Kan complex -/

/-- `0 ↦ 0` and `1, 2 ↦ 1` on `Fin 3 →o Fin 2`. -/
private def collapseRight : Fin 3 →o Fin 2 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 1
  monotone' := by decide

private lemma collapseRight_isFibered : collapseRight.monotone.functor.IsFibered := by
  apply isFibered_orderHom_of_exists_greatest
  intro b k hk
  fin_cases b <;> fin_cases k
  · exact ⟨0, le_rfl, rfl, fun _ hx _ ↦ hx⟩
  · exfalso; exact (by decide : ¬ (1 : Fin 2) ≤ 0) hk
  · exact ⟨0, by decide, rfl, fun x _ hx ↦ by fin_cases x <;> simp_all [collapseRight]⟩
  · exact ⟨1, le_rfl, rfl, fun _ hx _ ↦ hx⟩
  · exact ⟨0, by decide, rfl, fun x _ hx ↦ by fin_cases x <;> simp_all [collapseRight]⟩
  · exact ⟨2, le_rfl, rfl, fun x _ _ ↦ Fin.le_last x⟩

private abbrev pRight : nerve (Fin 3) ⟶ nerve (Fin 2) :=
  nerveMap collapseRight.monotone.functor

example :
    IsCartesianFibration pRight ∧
    ¬ IsRightFibration pRight ∧
    (pullback pRight (posetNerveVertex (0 : Fin 2))).KanComplex ∧
    trivialKanFibrations (terminal.from (pullback pRight (posetNerveVertex (0 : Fin 2)))) ∧
    ¬ (pullback pRight (posetNerveVertex (1 : Fin 2))).KanComplex := by
  have hp : IsCartesianFibration pRight :=
    (isCartesianFibration_nerveMap_iff_isFibered _).2 collapseRight_isFibered
  have hE : IsFiltered (nerve (Fin 3)) := isKappaFiltered_nerve_fin3 Cardinal.isRegular_aleph0
  have hb := isHInitial_fin2_zero
  have hKan0 : (pullback pRight (posetNerveVertex (0 : Fin 2))).KanComplex := by
    let : Unique (OrderHomFiber collapseRight (0 : Fin 2)) :=
      { default := ⟨0, rfl⟩
        uniq := fun ⟨a, ha⟩ ↦ by
          fin_cases a <;> simp [collapseRight] at ha ⊢ }
    have : (nerve (OrderHomFiber collapseRight (0 : Fin 2))).KanComplex :=
      kanComplex_nerve_of_unique
    exact kanComplex_of_iso (posetNerveFiber_isPullback collapseRight (0 : Fin 2)).isoPullback
  have hNotKan1 : ¬ (pullback pRight (posetNerveVertex (1 : Fin 2))).KanComplex := by
    intro hKan
    let e := (posetNerveFiber_isPullback collapseRight (1 : Fin 2)).isoPullback
    have : (nerve (OrderHomFiber collapseRight (1 : Fin 2))).KanComplex :=
      kanComplex_of_iso e.symm
    exact not_kanComplex_nerve_of_lt
      (x := (⟨1, rfl⟩ : OrderHomFiber collapseRight (1 : Fin 2)))
      (y := (⟨2, rfl⟩ : OrderHomFiber collapseRight (1 : Fin 2)))
      (by decide) this
  refine ⟨hp, fun hR ↦ hNotKan1
      (((isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber pRight).1 hR).2 v1),
    hKan0,
    trivialKanFibrations_initialFiber_of_isCartesianFibration_of_kanComplex
      pRight hp hE.isWeaklyContractible v0 hb,
    hNotKan1⟩

/-! ### 4. Moving right fibration: contractible Kan fiber over initial `0`, empty over `1` -/

example :
    let p := simplicialOvercategoryProjection (posetNerveVertex (0 : Fin 2))
    IsRightFibration p ∧
    IsFiltered (simplicialOvercategory (posetNerveVertex (0 : Fin 2))) ∧
    ((pullback p (posetNerveVertex (0 : Fin 2))).KanComplex ∧
      IsWeaklyContractible (pullback p (posetNerveVertex (0 : Fin 2)))) ∧
    ¬ SimplicialMap.IsHInitial v1 ∧
    ¬ IsWeaklyContractible (pullback p (posetNerveVertex (1 : Fin 2))) := by
  intro p
  have hp : IsRightFibration p := isRightFibration_simplicialOvercategoryProjection _
  have hE : IsFiltered (simplicialOvercategory (posetNerveVertex (0 : Fin 2))) :=
    isKappaFiltered_simplicialOvercategory_point Cardinal.isRegular_aleph0 _
  refine ⟨hp, hE,
    kanComplex_and_isWeaklyContractible_initialFiber_of_isRightFibration
      p hp hE v0 isHInitial_fin2_zero,
    not_isHInitial_fin2_one, ?_⟩
  intro hwc
  obtain ⟨v⟩ := hwc.nonempty
  let vMap : (Δ[0] : SSet.{0}) ⟶ pullback p (posetNerveVertex (1 : Fin 2)) := SSet.const v
  let σ := simplicialOvercategoryHomEquiv (posetNerveVertex (0 : Fin 2)) Δ[0]
    (vMap ≫ pullback.fst p (posetNerveVertex (1 : Fin 2)))
  let edge : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2) :=
    (simplicialJoinStdIso 0 0).inv ≫ σ.val
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ edge = posetNerveVertex (1 : Fin 2) := by
    dsimp only [edge]
    have hjoin : stdSimplex.δ.{0} (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
      apply (Iso.comp_inv_eq _).2
      symm
      rw [simplicialJoinStdIso_inl]
      apply congrArg SSet.stdSimplex.map
      ext j; fin_cases j; rfl
    rw [← Category.assoc, hjoin, ← simplicialOvercategoryProjection_homEquiv]
    change (vMap ≫ pullback.fst p (posetNerveVertex (1 : Fin 2))) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact SSet.comp_const _ _
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ edge = posetNerveVertex (0 : Fin 2) := by
    dsimp only [edge]
    have hjoin : stdSimplex.δ.{0} (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
      apply (Iso.comp_inv_eq _).2
      symm
      rw [simplicialJoinStdIso_inr]
      apply congrArg SSet.stdSimplex.map
      ext j; fin_cases j; rfl
    rw [← Category.assoc, hjoin]
    exact σ.property
  let chain : ComposableArrows (Fin 2) 1 := SSet.yonedaEquiv edge
  have h0 : chain.left = (1 : Fin 2) := by
    have h : (nerve (Fin 2)).δ (1 : Fin 2) (SSet.yonedaEquiv edge) = v1 :=
      (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv hsrc).trans (SSet.yonedaEquiv_const (X := nerve (Fin 2)) v1))
    exact congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) h
  have h1 : chain.right = (0 : Fin 2) := by
    have h : (nerve (Fin 2)).δ (0 : Fin 2) (SSet.yonedaEquiv edge) = v0 :=
      (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv htgt).trans (SSet.yonedaEquiv_const (X := nerve (Fin 2)) v0))
    exact congrArg (fun c : ComposableArrows (Fin 2) 0 ↦ c.obj 0) h
  have hle : chain.left ≤ chain.right := leOfHom chain.hom
  rw [h0, h1] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

/-! ### 5. Non-filtered moving Cartesian fibration: weak equivalence without contractibility -/

private abbrev TwoBranchPoset := (Unit ⊕ Unit) × Fin 3

local instance : SmallCategory TwoBranchPoset := Preorder.smallCategory TwoBranchPoset

private def twoBranches : TwoBranchPoset →o Fin 2 where
  toFun x := collapseLeft x.2
  monotone' _ _ h := collapseLeft.monotone h.2

private lemma twoBranches_isFibered : twoBranches.monotone.functor.IsFibered := by
  apply isFibered_orderHom_of_exists_greatest
  rintro ⟨c, b⟩ k hk
  obtain ⟨a, hab, ha, hmax⟩ := collapseLeft_greatest b k hk
  exact ⟨(c, a), ⟨le_rfl, hab⟩, ha, fun x hxb hxa ↦ ⟨hxb.1, hmax x.2 hxb.2 hxa⟩⟩

private abbrev pTwoBranches : nerve TwoBranchPoset ⟶ nerve (Fin 2) :=
  nerveMap twoBranches.monotone.functor

private def branchSide (x : (nerve TwoBranchPoset) _⦋0⦌) : Bool :=
  (nerveEquiv x).1.isLeft

private lemma branchSide_eq_of_edge {x y : (nerve TwoBranchPoset) _⦋0⦌}
    (e : (nerve TwoBranchPoset).Edge x y) : branchSide x = branchSide y := by
  have hle : (nerveEquiv x).1 ≤ (nerveEquiv y).1 := (leOfHom (nerve.homEquiv e)).1
  unfold branchSide
  generalize (nerveEquiv x).1 = p at hle ⊢
  generalize (nerveEquiv y).1 = q at hle ⊢
  obtain _ | _ := p <;> obtain _ | _ := q <;> simp_all

example :
    IsCartesianFibration pTwoBranches ∧
    IsLeftCofinal (pullback.fst pTwoBranches (posetNerveVertex (0 : Fin 2))) ∧
    simplicialGeometricWeakEquivalences
      (pullback.fst pTwoBranches (posetNerveVertex (0 : Fin 2))) ∧
    ¬ IsWeaklyContractible (nerve TwoBranchPoset) ∧
    ¬ IsWeaklyContractible (pullback pTwoBranches (posetNerveVertex (0 : Fin 2))) := by
  have hp : IsCartesianFibration pTwoBranches :=
    (isCartesianFibration_nerveMap_iff_isFibered _).2 twoBranches_isFibered
  have hb := isHInitial_fin2_zero
  have hNotWC : ¬ IsWeaklyContractible (nerve TwoBranchPoset) := by
    intro h
    have hb₀ := (isIso_iff_bijective _).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _ h)
    let a : (nerve TwoBranchPoset) _⦋0⦌ := nerveEquiv.symm (Sum.inl (), 0)
    let b : (nerve TwoBranchPoset) _⦋0⦌ := nerveEquiv.symm (Sum.inr (), 0)
    have hab : π₀.mk a = π₀.mk b := hb₀.1 (by
      change mapπ₀ _ (π₀.mk a) = mapπ₀ _ (π₀.mk b)
      rw [mapπ₀_mk, mapπ₀_mk]
      exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
    have := congrArg (π₀.lift branchSide fun _ _ e ↦ branchSide_eq_of_edge e) hab
    rw [π₀.lift_mk, π₀.lift_mk] at this
    simp [a, b, branchSide] at this
  refine ⟨hp,
    isLeftCofinal_initialFiberInclusion_of_isCartesianFibration pTwoBranches hp v0 hb,
    simplicialGeometricWeakEquivalences_initialFiberInclusion_of_isCartesianFibration
      pTwoBranches hp v0 hb,
    hNotWC, ?_⟩
  rwa [isWeaklyContractible_initialFiber_iff_of_isCartesianFibration pTwoBranches hp v0 hb]

end FilteredInitialFiberExamples
