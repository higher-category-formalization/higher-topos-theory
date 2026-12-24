import HigherToposTheory.Chapter5.AccessibleCoproducts
import HigherToposTheory.Chapter6.ZeroToposClassification

/-!
# Examples and discriminating witnesses for HTT Lemma 5.4.7.1

We instantiate `isAccessibleQuasicategory_sigmaObj_iff` and `isKappaAccessibleQuasicategory_sigmaObj_iff`
on four complementary witnesses:

1. **Varying-cardinal binary coproduct (`Fin 2` + `ℕ`)**:
   `pairFamily 0 = nerve (ULift.{1, 0} (Fin 2))` (`ℵ₀`-accessible, non-discrete) and
   `pairFamily 1 = nerve (ULift.{1, 0} ℕ)` (`ℵ₁`-accessible, **not** `ℵ₀`-accessible since `ℕ`
   lacks a colimit for the `ℵ₀`-filtered identity diagram). Their coproduct `∐ pairFamily` is
   accessible by HTT Lemma 5.4.7.1 (with varying cardinals `κ_0 = ℵ₀`, `κ_1 = ℵ₁`), while
   failing `ℵ₀`-accessibility.
2. **Countably infinite coproduct (`ℕ`-indexed)**:
   `natFamily n = nerve (ULift.{1, 0} (Fin (n + 2)))` is an infinite family of distinct
   non-discrete accessible quasicategories whose coproduct is accessible.
3. **Empty coproduct (`PEmpty`)**:
   the empty coproduct is `ℵ₀`-accessible and accessible.
4. **Negative witness (`Fin 2` + `Discrete (Type 0)`)**:
   `badFamily 0 = nerve (ULift.{1, 0} (Fin 2))` is accessible, while
   `badFamily 1 = nerve (Discrete (Type 0))` fails accessibility (no `Type 0`-small generating
   subcategory exists). Consequently `∐ badFamily` is not accessible.
-/

open CategoryTheory Limits Opposite SSet
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.AccessibleCoproducts

noncomputable section

/-! ### Helpers for nerve cones and poset nerves -/

private theorem isLocallySmallQuasicategory_nerve_uliftPoset (P : Type 0) [PartialOrder P] :
    IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1, 0} P)) := by
  have hCard : HasCardinalLT P (Order.succ (max Cardinal.aleph0 (Cardinal.mk P))) := by
    rw [HasCardinalLT]
    exact Cardinal.lift_lt.2 (lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _))
  have hReg : (Order.succ (max Cardinal.aleph0 (Cardinal.mk P))).IsRegular :=
    Cardinal.isRegular_succ (le_max_left _ _)
  exact locallySmall_of_isKappaAccessible
    (isKappaAccessibleQuasicategory_of_smallPoset hReg hCard
      (categoricalEquivalences.of_isIso (𝟙 (nerve (ULift.{1, 0} P)))))

set_option backward.isDefEq.respectTransparency false in
/-- Every map `c : simplicialRightCone K ⟶ nerve A` produces a morphism in `A` from the image of
any diagram vertex `k₀ : K _⦋0⦌` to the cone apex. -/
private theorem coneLeg_hom {A : Type 1} [SmallCategory.{1} A] {K : SSet.{1}}
    (c : simplicialRightCone K ⟶ nerve A) (k₀ : K _⦋0⦌) :
    Nonempty (nerveEquiv ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k₀) ⟶
      nerveEquiv (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
  let leg : (Δ[1] : SSet.{1}) ⟶ nerve A :=
    (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k₀) ≫ c
  have hLeg0 : leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k₀ := by
    have hInl : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso 0 0).inv = simplicialRightConeDiagram.app (Δ[0] : SSet.{1}) := by
      apply (Iso.comp_inv_eq _).2
      change _ = simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom
      rw [simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      ext j; fin_cases j; rfl
    have hComp : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫ leg =
        SSet.const k₀ ≫ simplicialRightConeDiagram.app K ≫ c := by
      dsimp only [leg]
      rw [← Category.assoc, hInl, ← Category.assoc, ← simplicialRightConeDiagram.naturality (SSet.const k₀)]
      rfl
    have := congrArg SSet.yonedaEquiv hComp
    simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using this
  have hLeg1 : leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    have hInr : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫
        (simplicialJoinStdIso 0 0).inv = simplicialRightConePoint.app (Δ[0] : SSet.{1}) := by
      apply (Iso.comp_inv_eq _).2
      change _ = simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom
      rw [simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      ext j; fin_cases j; rfl
    have hComp : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫ leg =
        simplicialRightConePoint.app K ≫ c := by
      dsimp only [leg]
      rw [← Category.assoc, hInr, ← Category.assoc, ← simplicialRightConePoint.naturality (SSet.const k₀)]
      change (𝟙 (Δ[0] : SSet.{1}) ≫ simplicialRightConePoint.app K) ≫ c = _
      rw [Category.id_comp]
    have := congrArg SSet.yonedaEquiv hComp
    simpa [simplicialRightConeVertex, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using this
  let arr : ComposableArrows A 1 := SSet.yonedaEquiv leg
  have hObj0 : arr.obj ⟨0, by omega⟩ = nerveEquiv (leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    have hNat := ConcreteCategory.congr_hom
      (leg.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    exact congrArg (fun x : (nerve A).obj (op ⦋0⦌) ↦ x.obj ⟨0, Nat.zero_lt_one⟩) hNat.symm
  have hObj1 : arr.obj ⟨1, by omega⟩ = nerveEquiv (leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    have hNat := ConcreteCategory.congr_hom
      (leg.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    exact congrArg (fun x : (nerve A).obj (op ⦋0⦌) ↦ x.obj ⟨0, Nat.zero_lt_one⟩) hNat.symm
  rw [hLeg0] at hObj0
  rw [hLeg1] at hObj1
  exact ⟨eqToHom hObj0.symm ≫ arr.map' 0 1 (Nat.le_succ 0) (by omega) ≫ eqToHom hObj1⟩

private theorem counit_obj_mk {A : Type 1} [SmallCategory.{1} A] (x : (nerve A) _⦋0⦌) :
    (nerveAdjunction.counit.app (Cat.of A)).toFunctor.obj (HomotopyCategory.mk x) = nerveEquiv x := by
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app (nerveAdjunction.right_triangle_components (Cat.of A)) (op ⦋0⦌)) x)
  change (nerveAdjunction.counit.app (Cat.of A)).toFunctor.obj
    (nerveEquiv ((nerveAdjunction.unit.app (nerve A)).app (op ⦋0⦌) x)) = nerveEquiv x at h
  exact (congrArg (nerveAdjunction.counit.app (Cat.of A)).toFunctor.obj
    (nerveAdjunction_unit_vertex (C := nerve A) x)).symm.trans h

/-! ### 1. Varying-cardinal binary coproduct: `N(Fin 2) ⨿ N(ℕ)` -/

/-- Family of two non-discrete poset nerves with strictly different minimal accessibility ranks
(`ℵ₀` vs `ℵ₁`). -/
def pairFamily (i : Fin 2) : SSet.{1} :=
  if i = 0 then nerve (ULift.{1, 0} (Fin 2)) else nerve (ULift.{1, 0} ℕ)

instance pairFamily_quasicategory (i : Fin 2) : (pairFamily i).Quasicategory := by
  fin_cases i
  · exact inferInstanceAs (nerve (ULift.{1, 0} (Fin 2))).Quasicategory
  · exact inferInstanceAs (nerve (ULift.{1, 0} ℕ)).Quasicategory

theorem isKappaAccessible_pairFamily_zero :
    IsKappaAccessibleQuasicategory.{1, 0, 0} (pairFamily 0) Cardinal.aleph0.{0} := by
  have hFin : HasCardinalLT (Fin 2) Cardinal.aleph0.{0} := by
    rw [HasCardinalLT]
    exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite (Fin 2))
  exact isKappaAccessibleQuasicategory_of_smallPoset
    Cardinal.isRegular_aleph0 hFin (categoricalEquivalences.of_isIso (𝟙 (nerve (ULift.{1, 0} (Fin 2)))))

theorem isKappaAccessible_pairFamily_one :
    IsKappaAccessibleQuasicategory.{1, 0, 0} (pairFamily 1) (Order.succ Cardinal.aleph0.{0}) := by
  have hNat : HasCardinalLT ℕ (Order.succ Cardinal.aleph0.{0}) := by
    rw [HasCardinalLT]
    exact Cardinal.lift_lt.2 (by rw [Cardinal.mk_nat]; exact Order.lt_succ _)
  exact isKappaAccessibleQuasicategory_of_smallPoset
    (Cardinal.isRegular_succ le_rfl) hNat (categoricalEquivalences.of_isIso (𝟙 (nerve (ULift.{1, 0} ℕ))))

/-- `nerve (ULift ℕ)` is not `ℵ₀`-accessible: its identity diagram is `0`-small and `ℵ₀`-filtered,
yet has no colimit (no upper bound in `ℕ`). -/
theorem not_isKappaAccessible_pairFamily_one_aleph0 :
    ¬ IsKappaAccessibleQuasicategory.{1, 0, 0} (pairFamily 1) Cardinal.aleph0.{0} := by
  intro hAcc
  have hCol := hAcc.1
  let K : SSet.{1} := nerve (ULift.{1, 0} ℕ)
  let : FunctorToTypes.Small.{0} K := small_nerve_liftedPoset ℕ
  have hFilt : IsKappaFiltered K Cardinal.aleph0.{0} := by
    rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
    intro S hS
    have hFin : S.Finite := by
      have hlt : Cardinal.mk S < Cardinal.aleph0 := by
        simpa [HasCardinalLT] using hS
      exact Cardinal.lt_aleph0_iff_set_finite.1 hlt
    obtain ⟨m, hm⟩ := (hFin.image ULift.down).bddAbove
    exact ⟨ULift.up m, fun a ha ↦ hm ⟨a, ha, rfl⟩⟩
  obtain ⟨c, hcBase, _⟩ := hCol.exists_colimit hFilt (𝟙 K)
  let c' : simplicialRightCone K ⟶ nerve (ULift.{1, 0} ℕ) := c
  have hcBase' : simplicialRightConeDiagram.app K ≫ c' = 𝟙 (nerve (ULift.{1, 0} ℕ)) := hcBase
  let m : ℕ := (nerveEquiv (C := ULift.{1, 0} ℕ) (c'.app (op ⦋0⦌) (simplicialRightConeVertex K))).down
  obtain ⟨hHom⟩ := coneLeg_hom (A := ULift.{1, 0} ℕ) c'
    (nerveEquiv.symm (ULift.up (m + 1)))
  rw [hcBase'] at hHom
  have hOrd := leOfHom hHom
  simp only [NatTrans.id_app] at hOrd
  have hLe : m + 1 ≤ m := hOrd
  omega

/-- The binary coproduct `N(Fin 2) ⨿ N(ℕ)` is accessible (combining distinct accessibility ranks
`ℵ₀` and `ℵ₁`). -/
theorem isAccessible_pairFamily_coproduct :
    IsAccessibleQuasicategory.{0, 1} (∐ pairFamily) := by
  rw [isAccessibleQuasicategory_sigmaObj_iff]
  intro i
  fin_cases i
  · exact ⟨isLocallySmallQuasicategory_nerve_uliftPoset (Fin 2),
      Cardinal.aleph0, isKappaAccessible_pairFamily_zero⟩
  · exact ⟨isLocallySmallQuasicategory_nerve_uliftPoset ℕ,
      Order.succ Cardinal.aleph0, isKappaAccessible_pairFamily_one⟩

/-- Yet `N(Fin 2) ⨿ N(ℕ)` is not `ℵ₀`-accessible, demonstrating why Lemma 5.4.7.1 requires
raising varying cardinals `κ_α` rather than fixing `κ = ℵ₀`. -/
theorem not_isKappaAccessible_pairFamily_coproduct_aleph0 :
    ¬ IsKappaAccessibleQuasicategory.{1, 0, 0} (∐ pairFamily) Cardinal.aleph0.{0} := by
  intro h
  exact not_isKappaAccessible_pairFamily_one_aleph0
    ((isKappaAccessibleQuasicategory_sigmaObj_iff pairFamily Cardinal.isRegular_aleph0).1 h 1)

/-! ### 2. Countably infinite coproduct of distinct non-discrete accessible quasicategories -/

/-- Infinite family of non-discrete finite linear-order nerves `N(Fin (n + 2))`. -/
def natFamily (n : ℕ) : SSet.{1} := nerve (ULift.{1, 0} (Fin (n + 2)))

instance natFamily_quasicategory (n : ℕ) : (natFamily n).Quasicategory :=
  inferInstanceAs (nerve (ULift.{1, 0} (Fin (n + 2)))).Quasicategory

theorem isAccessible_natFamily_coproduct :
    IsAccessibleQuasicategory.{0, 1} (∐ natFamily) := by
  rw [isAccessibleQuasicategory_sigmaObj_iff]
  intro n
  refine ⟨isLocallySmallQuasicategory_nerve_uliftPoset (Fin (n + 2)), Cardinal.aleph0, ?_⟩
  have hFin : HasCardinalLT (Fin (n + 2)) Cardinal.aleph0.{0} := by
    rw [HasCardinalLT]
    exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite (Fin (n + 2)))
  exact isKappaAccessibleQuasicategory_of_smallPoset
    Cardinal.isRegular_aleph0 hFin
    (categoricalEquivalences.of_isIso (𝟙 (nerve (ULift.{1, 0} (Fin (n + 2))))))

/-! ### 3. Empty coproduct -/

/-- The empty coproduct is `ℵ₀`-accessible and accessible. -/
theorem isAccessible_empty_coproduct :
    IsAccessibleQuasicategory.{0, 1} (∐ (PEmpty.elim : PEmpty.{1} → SSet.{1})) :=
  isAccessibleQuasicategory_empty _

theorem isKappaAccessible_empty_coproduct_aleph0 :
    IsKappaAccessibleQuasicategory.{1, 0, 0} (∐ (PEmpty.elim : PEmpty.{1} → SSet.{1}))
      Cardinal.aleph0.{0} :=
  isKappaAccessibleQuasicategory_empty _ Cardinal.isRegular_aleph0

/-! ### 4. Negative witness: one non-accessible summand breaks accessibility of `∐` -/

/-- The discrete nerve on the large type `Type 0` is not `0`-accessible. -/
theorem not_isAccessible_discreteType :
    ¬ IsAccessibleQuasicategory.{0, 1} (nerve (Discrete (Type 0))) := by
  rintro ⟨_, κ, _, B, _, hBs, f, _, _, hGen⟩
  have hSurj : Function.Surjective (fun b : B _⦋0⦌ ↦ (nerveEquiv (f.app (op ⦋0⦌) b)).as) := by
    intro T
    obtain ⟨K, _, hKf, d, c, hcd, _, ⟨eIso⟩⟩ := hGen (nerveEquiv.symm (Discrete.mk T))
    obtain ⟨k₀⟩ := hKf.nonempty_vertices
    obtain ⟨hHom⟩ := coneLeg_hom (A := Discrete (Type 0)) c k₀
    rw [hcd] at hHom
    have hEqLeg : (nerveEquiv (f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k₀))).as =
        (nerveEquiv (c.app (op ⦋0⦌) (simplicialRightConeVertex K))).as :=
      Discrete.eq_of_hom hHom
    have hEqIso : (nerveEquiv (c.app (op ⦋0⦌) (simplicialRightConeVertex K))).as = T := by
      let F := (nerveAdjunction.counit.app (Cat.of (Discrete (Type 0)))).toFunctor
      have hMap := Discrete.eq_of_hom (F.map eIso.hom)
      have hL : (F.obj (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))).as =
          (nerveEquiv (c.app (op ⦋0⦌) (simplicialRightConeVertex K))).as :=
        congrArg Discrete.as (counit_obj_mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))
      have hR : (F.obj (HomotopyCategory.mk (nerveEquiv.symm (Discrete.mk T)))).as = T := by
        have h := congrArg Discrete.as (counit_obj_mk (nerveEquiv.symm (Discrete.mk T)))
        simpa using h
      exact hL.symm.trans (hMap.trans hR)
    exact ⟨d.app (op ⦋0⦌) k₀, hEqLeg.trans hEqIso⟩
  let : Small.{0} (B _⦋0⦌) := hBs (op ⦋0⦌)
  have hSmallType : Small.{0} (Type 0) := small_of_surjective hSurj
  exact not_small_type hSmallType

/-- A binary family combining an accessible summand `N(Fin 2)` with the non-accessible summand
`N(Discrete (Type 0))`. -/
def badFamily (i : Fin 2) : SSet.{1} :=
  if i = 0 then nerve (ULift.{1, 0} (Fin 2)) else nerve (Discrete (Type 0))

instance badFamily_quasicategory (i : Fin 2) : (badFamily i).Quasicategory := by
  fin_cases i
  · exact inferInstanceAs (nerve (ULift.{1, 0} (Fin 2))).Quasicategory
  · exact inferInstanceAs (nerve (Discrete (Type 0))).Quasicategory

theorem not_isAccessible_badFamily_coproduct :
    ¬ IsAccessibleQuasicategory.{0, 1} (∐ badFamily) := by
  intro h
  exact not_isAccessible_discreteType ((isAccessibleQuasicategory_sigmaObj_iff badFamily).1 h 1)

/-! ### 5. Witness for HTT Definition 5.4.2.1 (`Ind_κ`-presentation) and Prop. 5.4.2.2 (1)⇒(3) -/

/-- `indObjects (nerve (Fin 2)) ℵ₀` is `ℵ₀`-accessible in the literal `Ind_κ`-presentation sense of
HTT Definition 5.4.2.1, and therefore accessible in the Book's canonical sense. -/
theorem isIndKappaAccessible_indObjects_fin2 :
    IsIndKappaAccessible.{0} (indObjects (nerve (Fin 2)) Cardinal.aleph0.{0} : SSet.{1})
      Cardinal.aleph0.{0} :=
  ⟨Cardinal.isRegular_aleph0, nerve (Fin 2), inferInstance, 𝟙 _,
    categoricalEquivalences.of_isIso (𝟙 _)⟩

theorem isAccessible_indObjects_fin2 :
    IsAccessibleQuasicategory.{0, 1} (indObjects (nerve (Fin 2)) Cardinal.aleph0.{0} : SSet.{1}) :=
  IsIndAccessible.isAccessibleQuasicategory ⟨Cardinal.aleph0.{0}, isIndKappaAccessible_indObjects_fin2⟩

end

end HigherToposTheory.Examples.AccessibleCoproducts
