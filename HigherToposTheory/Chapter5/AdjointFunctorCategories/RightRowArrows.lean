module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightRowPrism

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory CartesianIntervalCorrespondence
open LeanFormalizations.Quasicategories (leftCylinderEndpoint fixedSourceArrows
  fixedSourceArrowsHomEquiv fixedSourceArrowsHomEquiv_target fixedSourceArrowsTarget
  fixedSourceArrowsHomEquiv_naturality)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

def rowArrowSwap (C P : SSet.{u}) : I ⊗ (C ⊗ P) ⟶ C ⊗ (I ⊗ P) :=
  lift (snd I _ ≫ fst C P) (lift (fst I _) (snd I _ ≫ snd C P))

def rowArrowUnswap (C P : SSet.{u}) : C ⊗ (I ⊗ P) ⟶ I ⊗ (C ⊗ P) :=
  lift (snd C _ ≫ fst I P) (lift (fst C _) (snd C _ ≫ snd I P))

@[reassoc (attr := simp)] theorem rowArrowSwap_unswap (C P : SSet.{u}) :
    rowArrowSwap C P ≫ rowArrowUnswap C P = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowArrowSwap, rowArrowUnswap]
  · rw [rowArrowUnswap, Category.assoc, lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp [rowArrowSwap]

@[reassoc (attr := simp)] theorem rowArrowUnswap_swap (C P : SSet.{u}) :
    rowArrowUnswap C P ≫ rowArrowSwap C P = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowArrowSwap, rowArrowUnswap]
  · rw [rowArrowSwap, Category.assoc, lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp [rowArrowUnswap]

@[reassoc] theorem rowArrowSwap_natural (C : SSet.{u}) {P Q : SSet.{u}} (f : P ⟶ Q) :
    rowArrowSwap C P ≫ C ◁ (I ◁ f) = I ◁ (C ◁ f) ≫ rowArrowSwap C Q := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowArrowSwap]
  · rw [rowArrowSwap, lift_whiskerLeft, lift_snd, lift_whiskerLeft, rowArrowSwap]
    simp only [Category.assoc, lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext <;> simp

@[reassoc] theorem rowArrowSwap_face (C P : SSet.{u}) (i : Fin 2) :
    leftCylinderEndpoint i (C ⊗ P) ≫ rowArrowSwap C P =
      C ◁ leftCylinderEndpoint i P := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [rowArrowSwap, leftCylinderEndpoint]
  · rw [rowArrowSwap, Category.assoc, lift_snd, comp_lift, whiskerLeft_snd, leftCylinderEndpoint]
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]

def rowArrowUnit {C P : SSet.{u}} (a : P ⟶ fixedSourceArrows (identityFunctorVertex C)) :
    I ⊗ (C ⊗ P) ⟶ C :=
  rowArrowSwap C P ≫ uncurry (fixedSourceArrowsHomEquiv (identityFunctorVertex C) a).val

theorem rowArrowUnit_injective {C P : SSet.{u}} :
    Function.Injective (rowArrowUnit (C := C) (P := P)) := by
  intro a b h
  apply (fixedSourceArrowsHomEquiv (identityFunctorVertex C)).injective
  apply Subtype.ext
  apply uncurry_injective
  simpa only [rowArrowUnit, rowArrowUnswap_swap_assoc] using congrArg (rowArrowUnswap C P ≫ ·) h

@[reassoc] theorem rowArrowUnit_natural {C P Q : SSet.{u}} (f : P ⟶ Q)
    (a : Q ⟶ fixedSourceArrows (identityFunctorVertex C)) :
    rowArrowUnit (f ≫ a) = I ◁ (C ◁ f) ≫ rowArrowUnit a := by
  rw [rowArrowUnit, fixedSourceArrowsHomEquiv_naturality, uncurry_natural_left,
    rowArrowSwap_natural_assoc, rowArrowUnit]

private theorem rowCurryFst (C P : SSet.{u}) :
    curry (fst C P) = SSet.const (identityFunctorVertex C) := by
  have h : curry (fst C (Δ[0] : SSet.{u})) = SSet.const (identityFunctorVertex C) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  have hc := curry_natural_left (stdSimplex.isTerminalObj₀.from P) (fst C (Δ[0] : SSet.{u}))
  simpa only [whiskerLeft_fst, h, SSet.comp_const] using hc

theorem rowArrowUnit_zero {C P : SSet.{u}} (a : P ⟶ fixedSourceArrows (identityFunctorVertex C)) :
    leftCylinderEndpoint 0 (C ⊗ P) ≫ rowArrowUnit a = fst C P := by
  rw [rowArrowUnit, rowArrowSwap_face_assoc, ← uncurry_natural_left,
    (fixedSourceArrowsHomEquiv (identityFunctorVertex C) a).property,
    ← rowCurryFst, uncurry_curry]

theorem rowArrowUnit_one {C P : SSet.{u}} (a : P ⟶ fixedSourceArrows (identityFunctorVertex C)) :
    leftCylinderEndpoint 1 (C ⊗ P) ≫ rowArrowUnit a =
      uncurry (a ≫ fixedSourceArrowsTarget (identityFunctorVertex C)) := by
  rw [rowArrowUnit, rowArrowSwap_face_assoc, ← uncurry_natural_left, fixedSourceArrowsHomEquiv_target]

theorem exists_rowArrowUnit {C P : SSet.{u}} (U : I ⊗ (C ⊗ P) ⟶ C)
    (h : leftCylinderEndpoint 0 (C ⊗ P) ≫ U = fst C P) :
    ∃ a : P ⟶ fixedSourceArrows (identityFunctorVertex C), rowArrowUnit a = U := by
  let v := curry (rowArrowUnswap C P ≫ U)
  have hv : leftCylinderEndpoint 0 P ≫ v = SSet.const (identityFunctorVertex C) := by
    apply uncurry_injective
    rw [← rowCurryFst, uncurry_curry, uncurry_natural_left, uncurry_curry,
      ← rowArrowSwap_face, Category.assoc, rowArrowSwap_unswap_assoc, h]
  refine ⟨(fixedSourceArrowsHomEquiv _).symm ⟨v, hv⟩, ?_⟩
  simp only [rowArrowUnit, Equiv.apply_symm_apply, v, uncurry_curry, rowArrowSwap_unswap_assoc]

/-- Restricting a row to a vertex gives the original unit cylinder at
the corresponding twisted vertex. -/
theorem rowArrowUnit_of_family {C D K P : SSet.{u}} (q : Families C D K) (e : P ⟶ T K) :
    ∀ z : (Δ[0] : SSet.{u}) ⟶ P,
      rowVertex C z ≫ rowPrismSwap C P ≫ rowArrowUnit (e ≫ unitArrowOfFamily q) =
        (atPoint C (z ≫ e) ▷ I) ≫ q.unitFamily.h := by
  intro z
  unfold rowArrowUnit unitArrowOfFamily
  rw [fixedSourceArrowsHomEquiv_naturality]
  simp only [Equiv.apply_symm_apply, uncurry_natural_left, uncurry_curry]
  let F : C ⊗ (I ⊗ T K) ⟶ (C ⊗ T K) ⊗ I :=
    lift (lift (fst C _) (snd C _ ≫ snd I (T K))) (snd C _ ≫ fst I (T K))
  change rowVertex C z ≫ rowPrismSwap C P ≫ rowArrowSwap C P ≫
    (C ◁ (I ◁ e)) ≫ F ≫ q.unitFamily.h = _
  simp only [← Category.assoc]
  congr 1

end

end HigherToposTheory.AdjointFunctorCategories
