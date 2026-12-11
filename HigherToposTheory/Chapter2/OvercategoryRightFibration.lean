module

public import HigherToposTheory.Chapter2.RightHornJoinMonomorphism
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# The overcategory of a simplicial diagram

For any diagram in a quasicategory the overcategory projects to the ambient
simplicial set by a right fibration. This is the dual of HTT Corollary 2.1.2.2
and proves the first assertion of Proposition 1.2.9.3 (April 9, 2017,
printed p. 43, PDF p. 61).

The [companion proof](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/OvercategoryRightFibration.lean)
uses opposition. The Book proof fills the joined horn directly using the
universal property of its overcategory and the comparison with the join.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The overcategory projection retains the free left factor of a join extension. -/
def simplicialOvercategoryProjection {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialOvercategory p ⟶ C :=
  simplicialJoinInl (simplicialOvercategory p) K ≫
    (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val

/-- Projecting any probe of the overcategory restricts its extension to the free factor. -/
theorem simplicialOvercategoryProjection_homEquiv {K C Y : SSet.{u}} (p : K ⟶ C)
    (x : Y ⟶ simplicialOvercategory p) :
    x ≫ simplicialOvercategoryProjection p =
      simplicialJoinInl Y K ≫ (simplicialOvercategoryHomEquiv p Y x).val := by
  have h := simplicialOvercategoryHomEquiv_naturality p x (𝟙 (simplicialOvercategory p))
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  rfl

/-- The overcategory of any diagram in a quasicategory projects by a right fibration. -/
theorem isRightFibration_simplicialOvercategoryProjection {K C : SSet.{u}}
    [SSet.Quasicategory C] (p : K ⟶ C) :
    IsRightFibration (simplicialOvercategoryProjection p) := by
  intro n i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let H : SSet.{u} := Λ[n + 1, i]
  let D : SSet.{u} := Δ[n + 1]
  let E : SSet.{u} := ((⊥ : K.Subcomplex) : SSet.{u})
  let k : E ⟶ K := (⊥ : K.Subcomplex).ι
  let j : H ⟶ D := (SSet.horn (n + 1) i).ι
  let P := CategoryTheory.Functor.PushoutObjObj.ofHasPushout
    (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor.{u}) j k
  let eH := simplicialJoinRightUnitIso (SSet.Subcomplex.isInitialBot (X := K)) H
  let eD := simplicialJoinRightUnitIso (SSet.Subcomplex.isInitialBot (X := K)) D
  let x := simplicialOvercategoryHomEquiv p H a
  let y := eD.inv ≫ b
  have hn : eH.hom ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 E) = j ≫ eD.hom := by
    simp only [eH, eD, simplicialJoinRightUnitIso_hom]
    exact simplicialJoinInl_naturality j (𝟙 E)
  have hk (Z : SSet.{u}) :
      (simplicialJoinRightUnitIso (SSet.Subcomplex.isInitialBot (X := K)) Z).hom ≫
        simplicialJoinBifunctor.map (𝟙 Z ×ₘ k) = simplicialJoinInl Z K := by
    rw [simplicialJoinRightUnitIso_hom, simplicialJoinInl_naturality, Category.id_comp]
  have agree : simplicialJoinBifunctor.map (j ×ₘ 𝟙 E) ≫ y =
      simplicialJoinBifunctor.map (𝟙 H ×ₘ k) ≫ x.val := by
    apply (cancel_epi eH.hom).1
    calc
      _ = j ≫ b := by
        rw [← Category.assoc, hn, Category.assoc]
        exact congrArg (j ≫ ·) (eD.hom_inv_id_assoc b)
      _ = a ≫ simplicialOvercategoryProjection p := sq.w.symm
      _ = simplicialJoinInl H K ≫ x.val := simplicialOvercategoryProjection_homEquiv p a
      _ = _ := by rw [← Category.assoc, hk H]
  let z := P.isPushout.desc y x.val agree
  have hAn : SSet.innerAnodyneExtensions P.ι :=
    innerAnodyneExtensions_of_isPushout_rightHorn_join k i hi P.isPushout P.inl_ι P.inr_ι
  let q : C ⟶ ⊤_ SSet.{u} := terminal.from C
  let ambient : CommSq z P.ι q (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  let : ambient.HasLift := (hAn q (SSet.mem_innerFibrations q)).sq_hasLift ambient
  let l := ambient.lift
  have hHorn : simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ l = x.val := by
    have hLeg : P.inr ≫ P.ι = simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) := P.inr_ι
    rw [← hLeg, Category.assoc, ambient.fac_left]
    exact P.isPushout.inr_desc _ _ _
  have hBase : simplicialJoinBifunctor.map (𝟙 D ×ₘ k) ≫ l = y := by
    have hLeg : P.inl ≫ P.ι = simplicialJoinBifunctor.map (𝟙 D ×ₘ k) := P.inl_ι
    rw [← hLeg, Category.assoc, ambient.fac_left]
    exact P.isPushout.inl_desc _ _ _
  have hp : simplicialJoinInr D K ≫ l = p := by
    have h := simplicialJoinInr_naturality j (𝟙 K)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, hHorn]
    exact x.property
  let f := (simplicialOvercategoryHomEquiv p D).symm ⟨l, hp⟩
  have hf : (simplicialOvercategoryHomEquiv p D f).val = l := by
    simp only [f, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨f, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv p H).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hf]
    exact hHorn
  · rw [simplicialOvercategoryProjection_homEquiv, hf, ← hk D, Category.assoc, hBase]
    exact eD.hom_inv_id_assoc b

/-- The overcategory of any simplicial diagram in a quasicategory is a
quasicategory, as asserted in the first part of HTT Proposition 1.2.9.3. -/
theorem quasicategory_simplicialOvercategory {K C : SSet.{u}} [SSet.Quasicategory C]
    (p : K ⟶ C) : SSet.Quasicategory (simplicialOvercategory p) := by
  let r := simplicialOvercategoryProjection p
  have hr := isRightFibration_simplicialOvercategoryProjection p
  let : SSet.InnerFibration r := ⟨by
    rintro _ _ _ @⟨n, i, hi, _⟩
    exact hr (n + 1) i hi⟩
  exact SSet.quasicategory_of_innerFibration r

end

end HigherToposTheory
