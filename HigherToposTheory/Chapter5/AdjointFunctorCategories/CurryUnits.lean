module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.UnitExtensions

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint fixedSourceArrows
  fixedSourceArrowsHomEquiv fixedSourceArrowsHomEquiv_target fixedSourceArrowsTarget
  fixedSourceArrowsHomEquiv_naturality)
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})
private abbrev Pt := (Δ[0] : SSet.{u})

private def cylinderSwap (C A : SSet.{u}) : C ⊗ (I ⊗ A) ⟶ (C ⊗ A) ⊗ I :=
  lift (lift (fst _ _) (snd C _ ≫ snd I A)) (snd C _ ≫ fst I A)

private theorem cylinderSwap_endpoint (C A : SSet.{u}) (i : Fin 2) :
    C ◁ leftCylinderEndpoint i A ≫ cylinderSwap C A =
      IntervalCorrespondence.intervalFace (C ⊗ A) i := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, cylinderSwap, lift_fst, comp_lift, IntervalCorrespondence.intervalFace,
      lift_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, whiskerLeft_fst, Category.id_comp]
    · simp only [lift_snd, whiskerLeft_snd_assoc, leftCylinderEndpoint, Category.comp_id, Category.id_comp]
  · simp only [cylinderSwap, lift_snd, Category.assoc, whiskerLeft_snd_assoc,
      IntervalCorrespondence.intervalFace, leftCylinderEndpoint, lift_fst, SSet.comp_const]

/-- The literal identity of the functor quasicategory. -/
def identityFunctorVertex (C : SSet.{u}) : ((ihom C).obj C) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst C Pt))

private theorem curry_fst_const (C A : SSet.{u}) :
    curry (fst C A) = SSet.const (identityFunctorVertex C) := by
  have h : curry (fst C Pt) = SSet.const (identityFunctorVertex C) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  have hc := curry_natural_left (stdSimplex.isTerminalObj₀.from A) (fst C Pt)
  simpa only [whiskerLeft_fst, h, SSet.comp_const] using hc

private theorem curriedUnitEndpoints {C A : SSet.{u}} (U : (C ⊗ A) ⊗ I ⟶ C) (i : Fin 2) :
    leftCylinderEndpoint i A ≫ curry (cylinderSwap C A ≫ U) =
      curry (IntervalCorrespondence.intervalFace (C ⊗ A) i ≫ U) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← Category.assoc,
    cylinderSwap_endpoint]

/-- Regard the original unit cylinder as a map into the strict source fiber
of the actual arrows of Fun(C,C). -/
noncomputable def unitArrowOfFamily {C D K : SSet.{u}} (q : Families C D K) :
    T K ⟶ fixedSourceArrows (identityFunctorVertex C) :=
  (fixedSourceArrowsHomEquiv (identityFunctorVertex C)).symm
    ⟨curry (cylinderSwap C (T K) ≫ q.unitFamily.h),
      (curriedUnitEndpoints q.unitFamily.h 0).trans
        (congrArg curry q.unitFamily.h₀ |>.trans (curry_fst_const C (T K)))⟩

/-- Its projection is literal composite evaluation. -/
theorem unitArrowOfFamily_target {C D K : SSet.{u}} (q : Families C D K) :
    unitArrowOfFamily q ≫ fixedSourceArrowsTarget (identityFunctorVertex C) =
      curry (composite q.left q.right) := by
  rw [← fixedSourceArrowsHomEquiv_target, unitArrowOfFamily, Equiv.apply_symm_apply,
    curriedUnitEndpoints]
  exact congrArg curry q.unitFamily.h₁


private def cylinderUnswap (C A : SSet.{u}) : (C ⊗ A) ⊗ I ⟶ C ⊗ (I ⊗ A) :=
  lift (fst _ _ ≫ fst C A) (lift (snd _ _) (fst _ _ ≫ snd C A))

private theorem unswap_swap (C A : SSet.{u}) :
    cylinderUnswap C A ≫ cylinderSwap C A = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, cylinderSwap, lift_fst, comp_lift]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, cylinderUnswap, Category.id_comp]
    · simp only [lift_snd, cylinderUnswap, lift_snd_assoc, Category.id_comp]
  · simp only [Category.assoc, cylinderSwap, cylinderUnswap, lift_snd_assoc, lift_snd, lift_fst,
      Category.id_comp]

private theorem cylinderUnswap_endpoint (C A : SSet.{u}) (i : Fin 2) :
    IntervalCorrespondence.intervalFace (C ⊗ A) i ≫ cylinderUnswap C A =
      C ◁ leftCylinderEndpoint i A := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, cylinderUnswap, lift_fst, IntervalCorrespondence.intervalFace,
      lift_fst_assoc, Category.id_comp, whiskerLeft_fst]
  · rw [cylinderUnswap, Category.assoc, lift_snd, comp_lift, whiskerLeft_snd]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const,
        IntervalCorrespondence.intervalFace, lift_snd]
    · simp only [lift_snd, Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id,
        IntervalCorrespondence.intervalFace, lift_fst_assoc, Category.id_comp]

/-- Recover a unit from a fixed-source arrow with the exact composite as
target. This is an actual cylinder over the twisted parameter. -/
noncomputable def decodeUnitArrow {C D K : SSet.{u}} (l : K ⟶ (FunLeft C D : SSet))
    (r : K ⟶ (FunRight D C : SSet).op)
    (a : T K ⟶ fixedSourceArrows (identityFunctorVertex C))
    (ha : a ≫ fixedSourceArrowsTarget (identityFunctorVertex C) = curry (composite l r)) :
    SSet.Homotopy (fst C (T K)) (composite l r) :=
  let V := fixedSourceArrowsHomEquiv (identityFunctorVertex C) a
  { h := cylinderUnswap C (T K) ≫ uncurry V.val
    h₀ := by
      change IntervalCorrespondence.intervalFace (C ⊗ T K) 0 ≫ cylinderUnswap C (T K) ≫
        uncurry V.val = fst C (T K)
      rw [← Category.assoc, cylinderUnswap_endpoint, ← uncurry_natural_left, V.property,
        ← curry_fst_const, uncurry_curry]
    h₁ := by
      change IntervalCorrespondence.intervalFace (C ⊗ T K) 1 ≫ cylinderUnswap C (T K) ≫
        uncurry V.val = composite l r
      rw [← Category.assoc, cylinderUnswap_endpoint, ← uncurry_natural_left]
      have h := fixedSourceArrowsHomEquiv_target (identityFunctorVertex C) a
      change leftCylinderEndpoint 1 (T K) ≫ V.val = _ at h
      rw [h, ha, uncurry_curry]
    rel := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨_, h⟩, _⟩
      exact False.elim h }

/-- Decoding the curried unit reproduces the prescribed homotopy literally. -/
theorem decodeUnitArrow_of_family {C D K : SSet.{u}} (q : Families C D K) :
    (decodeUnitArrow q.left q.right (unitArrowOfFamily q) (unitArrowOfFamily_target q)).h =
      q.unitFamily.h := by
  change cylinderUnswap C (T K) ≫ uncurry
    (fixedSourceArrowsHomEquiv _ ((fixedSourceArrowsHomEquiv _).symm _)).val = _
  rw [Equiv.apply_symm_apply, uncurry_curry, ← Category.assoc, unswap_swap, Category.id_comp]


private theorem cylinderSwap_naturality {C A B : SSet.{u}} (i : A ⟶ B) :
    cylinderSwap C A ≫ ((C ◁ i) ▷ I) = C ◁ (I ◁ i) ≫ cylinderSwap C B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, cylinderSwap, lift_fst, lift_fst_assoc]
    rw [lift_whiskerLeft, comp_lift]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, whiskerLeft_fst]
    · simp only [lift_snd, Category.assoc, whiskerLeft_snd_assoc, whiskerLeft_snd]
  · simp only [Category.assoc, whiskerRight_snd, cylinderSwap, lift_snd,
      whiskerLeft_snd_assoc, whiskerLeft_fst]

/-- The curried unit arrow retains the restriction to each original
twisted face, without a change of its terminal map. -/
theorem unitArrowOfFamily_restrict {C D K L : SSet.{u}} (q : Families C D K) (i : L ⟶ K) :
    unitArrowOfFamily (q.restrict i) = Tmap i ≫ unitArrowOfFamily q := by
  apply (fixedSourceArrowsHomEquiv (identityFunctorVertex C)).injective
  apply Subtype.ext
  rw [fixedSourceArrowsHomEquiv_naturality]
  simp only [unitArrowOfFamily, Equiv.apply_symm_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
  change cylinderSwap C (T L) ≫ ((C ◁ Tmap i) ▷ I) ≫ q.unitFamily.h =
    (C ◁ (I ◁ Tmap i)) ≫ cylinderSwap C (T K) ≫ q.unitFamily.h
  rw [← Category.assoc, cylinderSwap_naturality, Category.assoc]


private theorem swap_unswap (C A : SSet.{u}) :
    cylinderSwap C A ≫ cylinderUnswap C A = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, cylinderSwap, cylinderUnswap, lift_fst_assoc, lift_fst,
      Category.id_comp]
  · rw [Category.assoc, cylinderUnswap, lift_snd, comp_lift]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, cylinderSwap, lift_snd, Category.id_comp]
    · simp only [lift_snd, cylinderSwap, lift_fst_assoc, Category.id_comp]

theorem unitArrow_decode {C D K : SSet.{u}} (l : K ⟶ (FunLeft C D : SSet))
    (r : K ⟶ (FunRight D C : SSet).op)
    (a : T K ⟶ fixedSourceArrows (identityFunctorVertex C))
    (ha : a ≫ fixedSourceArrowsTarget (identityFunctorVertex C) = curry (composite l r)) :
    unitArrowOfFamily ⟨l, r, decodeUnitArrow l r a ha⟩ = a := by
  apply (fixedSourceArrowsHomEquiv (identityFunctorVertex C)).injective
  apply Subtype.ext
  simp only [unitArrowOfFamily, Equiv.apply_symm_apply]
  dsimp only [decodeUnitArrow]
  rw [← Category.assoc, swap_unswap, Category.id_comp, curry_uncurry]

/-- When the two endpoint maps agree, equality of the curried unit arrows
retains the complete original unit family. -/
theorem Families.ext_of_unitArrows {C D K : SSet.{u}} {p q : Families C D K}
    (hl : p.left = q.left) (hr : p.right = q.right)
    (h : unitArrowOfFamily p = unitArrowOfFamily q) : p = q := by
  apply Families.ext_of_maps hl hr
  have h' := congrArg (fun a ↦ cylinderUnswap C (T K) ≫ uncurry
    (fixedSourceArrowsHomEquiv (identityFunctorVertex C) a).val) h
  exact (decodeUnitArrow_of_family p).symm.trans (h'.trans (decodeUnitArrow_of_family q))

end HigherToposTheory.AdjointFunctorCategories
