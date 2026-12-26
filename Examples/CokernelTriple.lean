module

import HigherToposTheory.Chapter5.CokernelTriple
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# A nested sequence of group-ring modules

For `0 ⟶ ℤ[G] ⟶ ℤ[G] × ℤ[G]`, the two canonical quotient maps are nonzero.
For a split sequence of complexes supported in degrees zero and one, a single class
spans the middle homology in degree one and the preceding inner homology vanishes.
-/

open CategoryTheory Category Limits ZeroObject HomologicalComplex HigherToposTheory

noncomputable section

private abbrev R := MonoidAlgebra ℤ (Multiplicative ℤ)
private abbrev i : (0 : ModuleCat R) ⟶ ModuleCat.of R R := 0
private abbrev j : ModuleCat.of R R ⟶ ModuleCat.of R (R × R) :=
  ModuleCat.ofHom (LinearMap.inl R R R)

example : (cokernelTriple i j).ShortExact ∧
    (cokernelTriple i j).f ≠ 0 ∧ (cokernelTriple i j).g ≠ 0 := by
  have hj : Mono j := (ModuleCat.mono_iff_injective j).2 fun _ _ h ↦ congrArg Prod.fst h
  have hD : IsIso (cokernel.π (i ≫ j)) := by
    change IsIso (cokernel.π ((0 : (0 : ModuleCat R) ⟶ ModuleCat.of R R) ≫ j))
    rw [zero_comp]
    infer_instance
  refine ⟨cokernelTriple_shortExact i j, ?_, ?_⟩
  · intro h
    have hπ : cokernel.π i ≫ (cokernelTriple i j).f = j ≫ cokernel.π (i ≫ j) :=
      cokernel.π_desc _ _ _
    rw [h] at hπ
    have hj0 : j = 0 := (cancel_mono (cokernel.π (i ≫ j))).1
      ((hπ.symm.trans comp_zero).trans zero_comp.symm)
    exact one_ne_zero (congrArg Prod.fst (ConcreteCategory.congr_hom hj0 (1 : R)))
  · intro h
    let snd : ModuleCat.of R (R × R) ⟶ ModuleCat.of R R := ModuleCat.ofHom (LinearMap.snd R R R)
    have hπ : cokernel.π (i ≫ j) ≫ (cokernelTriple i j).g = cokernel.π j := by
      change _ ≫ cokernel.map (i ≫ j) j i (𝟙 _) (comp_id _) = _
      simp
    rw [h] at hπ
    have hq : cokernel.π j = 0 := hπ.symm.trans comp_zero
    have hs : snd = 0 := by
      rw [← cokernel.π_desc j snd (by ext x; rfl), hq, zero_comp]
    exact one_ne_zero (ConcreteCategory.congr_hom hs (0, 1))

private abbrev coeff := ModuleCat.of R R
private abbrev oneTerm (k : ℕ) := (single (ModuleCat R) (ComplexShape.down ℕ) k).obj coeff

example : IsZero ((oneTerm 0).homology 1) := by
  let S := ShortComplex.mk (biprod.inl : oneTerm 1 ⟶ oneTerm 1 ⊞ oneTerm 0)
    (biprod.snd : _ ⟶ oneTerm 0) (by simp)
  have hS : S.ShortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
  let f := homologyMap S.f 1
  let r := homologyMap (biprod.fst : oneTerm 1 ⊞ oneTerm 0 ⟶ oneTerm 1) 1
  have hr : f ≫ r = 𝟙 _ := by
    change homologyMap biprod.inl 1 ≫ homologyMap biprod.fst 1 = 𝟙 _
    rw [← homologyMap_comp, biprod.inl_fst, homologyMap_id]
  have : Mono f := mono_of_mono_fac hr
  have : Epi f := (hS.homology_exact₂ 1).epi_f
    ((isZero_single_obj_homology _ 0 coeff 1 (by decide)).eq_of_tgt _ _)
  have : IsIso f := Balanced.isIso_of_mono_of_epi f
  let e := singleObjHomologySelfIso (ComplexShape.down ℕ) 1 coeff
  let p := inv f ≫ e.hom
  refine isZero_homology_of_shortExact_of_span hS 1 p (fun _ : Unit ↦ e.inv 1) ?_ ?_
  · have ht : p (f (e.inv 1)) = (1 : R) := by
      change (e.inv ≫ f ≫ inv f ≫ e.hom) (1 : R) = 1
      simp
    change Submodule.span R (Set.range (fun _ : Unit ↦ p (f (e.inv 1)))) = ⊤
    rw [ht, Set.range_const]
    exact (Submodule.span_singleton_eq_top_iff R (1 : R)).2 fun x ↦ ⟨x, mul_one x⟩
  · intro k hk
    exact isZero_single_obj_homology _ _ coeff k (by omega)
