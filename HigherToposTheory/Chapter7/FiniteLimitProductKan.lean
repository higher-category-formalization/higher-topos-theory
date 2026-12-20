module

public import HigherToposTheory.Chapter2.FinalVertexSubcategory
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import HigherToposTheory.Chapter2.RelativeOvercategories
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE
import LeanFormalizations.Quasicategories.FinalObjects
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.CofinalComposition
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import all HigherToposTheory.Chapter5.SiftedColimitPreservation
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter2.LeftMappingSpaces
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import HigherToposTheory.Chapter4.CofinalPushouts
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import LeanFormalizations.Quasicategories.StrongFinalUndercategories
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

/-!
# Finite limits and the terminal axes of a product

[HTT Lemma 7.3.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=782)
(April 2017, printed pp. 764–765).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory

open LeanFormalizations.Quasicategories
  (IsFinal IsInitial IsLeftCofinal isInitial_iff_boundary boundaryLastVertex
    isLeftCofinal_of_leftAnodyne isLeftCofinal_comp_iff isLeftCofinal_initialEndpoint
    isFinal_joinExtensions_of_isFinal_apex isInitial_pointUndercategoryIdentity)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory.FiniteLimitProductKan

noncomputable section

abbrev admitsFiniteLimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
    ∃ c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr Δ[0] K ≫ c = p ∧ IsLimitDiagram c

abbrev preservesFiniteLimits {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) [K.Finite] (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C),
    IsLimitDiagram c → IsLimitDiagram (c ≫ f)

private theorem vertexMap_eq_const {X : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ X) :
    p = SSet.const (SSet.yonedaEquiv p) :=
  SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm

private theorem isIso_overProjection_of_empty {K X : SSet.{u}} (hK : Limits.IsInitial K)
    (p : K ⟶ X) : IsIso (simplicialOvercategoryProjection p) := by
  let (T : SSet.{u}) : IsIso (simplicialJoinInl T K) :=
    (simplicialJoinRightUnitIso hK T).isIso_hom
  let q : X ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p X).symm
      ⟨inv (simplicialJoinInl X K), hK.hom_ext _ _⟩
  have hq : q ≫ simplicialOvercategoryProjection p = 𝟙 X := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [q]
    rw [Equiv.apply_symm_apply, IsIso.hom_inv_id]
  refine ⟨⟨q, ?_, hq⟩⟩
  apply (simplicialOvercategoryHomEquiv p (simplicialOvercategory p)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality]
  dsimp only [q]
  rw [Equiv.apply_symm_apply]
  apply (cancel_epi (simplicialJoinInl (simplicialOvercategory p) K)).1
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]
  exact (Category.id_comp _).symm.trans (simplicialOvercategoryProjection_homEquiv p (𝟙 _))

private theorem isLimitDiagram_empty_iff {K X : SSet.{u}} (hK : Limits.IsInitial K)
    (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X) :
    IsLimitDiagram c ↔ IsFinal X (SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ c)) := by
  let p := simplicialJoinInr Δ[0] K ≫ c
  let a := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let := isIso_overProjection_of_empty hK p
  have h := Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations (simplicialOvercategoryProjection p)
    (trivialKanFibrations.of_isIso _) a
  have ha : (simplicialOvercategoryProjection p).app (op ⦋0⦌) a =
      SSet.yonedaEquiv (simplicialJoinInl Δ[0] K ≫ c) := by
    have hπ := congrArg SSet.yonedaEquiv
      (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm a))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      ← simplicialOvercategoryVertexEquiv_apply_val] at hπ
    simpa only [a, Equiv.apply_symm_apply] using hπ
  exact h.trans (Iff.of_eq (congrArg (IsFinal X) ha))

private abbrev emptyShape : SSet.{u} :=
  (⊥ : (Δ[0] : SSet.{u}).Subcomplex)

private theorem exists_final_of_admits {X : SSet.{u}} (h : admitsFiniteLimits X) :
    ∃ x, IsFinal X x := by
  let hK : Limits.IsInitial (emptyShape : SSet.{u}) := SSet.Subcomplex.isInitialBot
  obtain ⟨c, _, hc⟩ := h emptyShape (hK.to X)
  exact ⟨_, (isLimitDiagram_empty_iff hK c).1 hc⟩

private theorem isFinal_map_of_preserves {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : preservesFiniteLimits f) {x : X _⦋0⦌} (hx : IsFinal X x) :
    IsFinal Y (f.app (op ⦋0⦌) x) := by
  let hK : Limits.IsInitial (emptyShape : SSet.{u}) := SSet.Subcomplex.isInitialBot
  let c : simplicialJoin (Δ[0] : SSet.{u}) emptyShape ⟶ X := SSet.const x
  have hc : IsLimitDiagram c := (isLimitDiagram_empty_iff hK c).2 (by
    simpa only [c, SSet.comp_const, SSet.yonedaEquiv_const] using hx)
  have h' := (isLimitDiagram_empty_iff hK (c ≫ f)).1 (h emptyShape c hc)
  simpa only [c, SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const] using h'

private theorem isFinal_tensor_iff {C D : SSet.{u}} (x : (C ⊗ D) _⦋0⦌) :
    IsFinal (C ⊗ D) x ↔
      IsFinal C ((fst C D).app (op ⦋0⦌) x) ∧ IsFinal D ((snd C D).app (op ⦋0⦌) x) := by
  constructor
  · intro h
    constructor
    · intro n f hf
      let z : (∂Δ[n + 1] : SSet.{u}) ⟶ D := SSet.const ((snd C D).app (op ⦋0⦌) x)
      let a := lift f z
      have ha : a.app (op ⦋0⦌) (boundaryLastVertex n) = x := by
        apply Prod.ext
        · change (a ≫ fst C D).app (op ⦋0⦌) (boundaryLastVertex n) = (fst C D).app (op ⦋0⦌) x
          rw [show a ≫ fst C D = f from lift_fst _ _, hf]
        · change (a ≫ snd C D).app (op ⦋0⦌) (boundaryLastVertex n) = (snd C D).app (op ⦋0⦌) x
          rw [show a ≫ snd C D = z from lift_snd _ _]
          simp [z, SSet.const, SimplexCategory.const_eq_id]
      obtain ⟨g, hg⟩ := h n a ha
      exact ⟨g ≫ fst C D, by rw [← Category.assoc, hg]; exact lift_fst _ _⟩
    · intro n f hf
      let z : (∂Δ[n + 1] : SSet.{u}) ⟶ C := SSet.const ((fst C D).app (op ⦋0⦌) x)
      let a := lift z f
      have ha : a.app (op ⦋0⦌) (boundaryLastVertex n) = x := by
        apply Prod.ext
        · change (a ≫ fst C D).app (op ⦋0⦌) (boundaryLastVertex n) = (fst C D).app (op ⦋0⦌) x
          rw [show a ≫ fst C D = z from lift_fst _ _]
          simp [z, SSet.const, SimplexCategory.const_eq_id]
        · change (a ≫ snd C D).app (op ⦋0⦌) (boundaryLastVertex n) = (snd C D).app (op ⦋0⦌) x
          rw [show a ≫ snd C D = f from lift_snd _ _, hf]
      obtain ⟨g, hg⟩ := h n a ha
      exact ⟨g ≫ snd C D, by rw [← Category.assoc, hg]; exact lift_snd _ _⟩
  · rintro ⟨hC, hD⟩ n f hf
    obtain ⟨g, hg⟩ := hC n (f ≫ fst C D) (congrArg ((fst C D).app (op ⦋0⦌)) hf)
    obtain ⟨j, hj⟩ := hD n (f ≫ snd C D) (congrArg ((snd C D).app (op ⦋0⦌)) hf)
    exact ⟨lift g j, CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst, hg])
      (by rw [Category.assoc, lift_snd, hj])⟩

private abbrev overFst {K C D : SSet.{u}} (p : K ⟶ C ⊗ D) :=
  simplicialOvercategoryPostcomp p (fst C D)

private abbrev overSnd {K C D : SSet.{u}} (p : K ⟶ C ⊗ D) :=
  simplicialOvercategoryPostcomp p (snd C D)

private def liftOverTensor {Z K C D : SSet.{u}} (p : K ⟶ C ⊗ D)
    (f : Z ⟶ simplicialOvercategory (p ≫ fst C D))
    (g : Z ⟶ simplicialOvercategory (p ≫ snd C D)) : Z ⟶ simplicialOvercategory p :=
  (simplicialOvercategoryHomEquiv p Z).symm
    ⟨lift (simplicialOvercategoryHomEquiv _ Z f).val (simplicialOvercategoryHomEquiv _ Z g).val,
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst]; exact (simplicialOvercategoryHomEquiv _ Z f).property)
        (by rw [Category.assoc, lift_snd]; exact (simplicialOvercategoryHomEquiv _ Z g).property)⟩

private theorem liftOverTensor_overFst {Z K C D : SSet.{u}} (p : K ⟶ C ⊗ D)
    (f : Z ⟶ simplicialOvercategory (p ≫ fst C D))
    (g : Z ⟶ simplicialOvercategory (p ≫ snd C D)) :
    liftOverTensor p f g ≫ overFst p = f := by
  apply (simplicialOvercategoryHomEquiv (p ≫ fst C D) Z).injective
  apply Subtype.ext
  rw [overFst, simplicialOvercategoryHomEquiv_postcomp, liftOverTensor, Equiv.apply_symm_apply,
    lift_fst]

private theorem liftOverTensor_overSnd {Z K C D : SSet.{u}} (p : K ⟶ C ⊗ D)
    (f : Z ⟶ simplicialOvercategory (p ≫ fst C D))
    (g : Z ⟶ simplicialOvercategory (p ≫ snd C D)) :
    liftOverTensor p f g ≫ overSnd p = g := by
  apply (simplicialOvercategoryHomEquiv (p ≫ snd C D) Z).injective
  apply Subtype.ext
  rw [overSnd, simplicialOvercategoryHomEquiv_postcomp, liftOverTensor, Equiv.apply_symm_apply,
    lift_snd]

private theorem overTensor_hom_ext {Z K C D : SSet.{u}} (p : K ⟶ C ⊗ D)
    {f g : Z ⟶ simplicialOvercategory p} (h₁ : f ≫ overFst p = g ≫ overFst p)
    (h₂ : f ≫ overSnd p = g ≫ overSnd p) : f = g := by
  apply (simplicialOvercategoryHomEquiv p Z).injective
  apply Subtype.ext
  apply CartesianMonoidalCategory.hom_ext
  · rw [← simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryHomEquiv_postcomp]
    exact congrArg (fun z ↦ (simplicialOvercategoryHomEquiv _ Z z).val) h₁
  · rw [← simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryHomEquiv_postcomp]
    exact congrArg (fun z ↦ (simplicialOvercategoryHomEquiv _ Z z).val) h₂

private def overTensorIso {K C D : SSet.{u}} (p : K ⟶ C ⊗ D) :
    simplicialOvercategory p ≅
      simplicialOvercategory (p ≫ fst C D) ⊗ simplicialOvercategory (p ≫ snd C D) where
  hom := lift (overFst p) (overSnd p)
  inv := liftOverTensor p (fst _ _) (snd _ _)
  hom_inv_id := by
    apply overTensor_hom_ext p
    · rw [Category.assoc, liftOverTensor_overFst, lift_fst, Category.id_comp]
    · rw [Category.assoc, liftOverTensor_overSnd, lift_snd, Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, liftOverTensor_overFst, Category.id_comp]
    · rw [Category.assoc, lift_snd, liftOverTensor_overSnd, Category.id_comp]

/-- A supplied limit diagram into a product is limiting precisely when both
of its actual projected diagrams are limiting. -/
theorem isLimitDiagram_tensor_iff {K C D : SSet.{u}}
    (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C ⊗ D) :
    IsLimitDiagram c ↔ IsLimitDiagram (c ≫ fst C D) ∧ IsLimitDiagram (c ≫ snd C D) := by
  let p := simplicialJoinInr Δ[0] K ≫ c
  let x := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let e := overTensorIso p
  have h₁ : IsFinal _ x ↔ IsFinal _ (e.hom.app (op ⦋0⦌) x) := by
    refine ⟨fun h ↦ h.map_iso e, fun h ↦ ?_⟩
    have h' := h.map_iso e.symm
    change IsFinal _ ((e.hom ≫ e.inv).app (op ⦋0⦌) x) at h'
    simpa only [e.hom_inv_id, NatTrans.id_app, id_apply] using h'
  change IsFinal _ x ↔ _
  rw [h₁, isFinal_tensor_iff]
  change IsInfinityLimit (p ≫ fst C D) ((overFst p).app _ x) ∧
    IsInfinityLimit (p ≫ snd C D) ((overSnd p).app _ x) ↔ _
  rw [isInfinityLimit_iff_isLimitDiagram, isInfinityLimit_iff_isLimitDiagram]
  have eval {T : SSet.{u}} (q : C ⊗ D ⟶ T) :
      (simplicialOvercategoryVertexEquiv (p ≫ q)
        ((simplicialOvercategoryPostcomp p q).app (op ⦋0⦌) x)).val = c ≫ q := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val]
    simp only [x, Equiv.apply_symm_apply]
  change IsLimitDiagram ((simplicialOvercategoryVertexEquiv (p ≫ fst C D)
      ((simplicialOvercategoryPostcomp p (fst C D)).app _ x)).val) ∧
    IsLimitDiagram ((simplicialOvercategoryVertexEquiv (p ≫ snd C D)
      ((simplicialOvercategoryPostcomp p (snd C D)).app _ x)).val) ↔ _
  rw [eval (fst C D), eval (snd C D)]

private abbrev underFst {K C D : SSet.{u}} (p : K ⟶ C ⊗ D) :=
  simplicialUndercategoryPostcomp p (fst C D)

private abbrev underSnd {K C D : SSet.{u}} (p : K ⟶ C ⊗ D) :=
  simplicialUndercategoryPostcomp p (snd C D)

private def liftUnderTensor {Z K C D : SSet.{u}} (p : K ⟶ C ⊗ D)
    (f : Z ⟶ simplicialUndercategory (p ≫ fst C D))
    (g : Z ⟶ simplicialUndercategory (p ≫ snd C D)) : Z ⟶ simplicialUndercategory p :=
  (simplicialUndercategoryHomEquiv p Z).symm
    ⟨lift (simplicialUndercategoryHomEquiv _ Z f).val (simplicialUndercategoryHomEquiv _ Z g).val,
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst]; exact (simplicialUndercategoryHomEquiv _ Z f).property)
        (by rw [Category.assoc, lift_snd]; exact (simplicialUndercategoryHomEquiv _ Z g).property)⟩

private theorem liftUnderTensor_underFst {Z K C D : SSet.{u}} (p : K ⟶ C ⊗ D)
    (f : Z ⟶ simplicialUndercategory (p ≫ fst C D))
    (g : Z ⟶ simplicialUndercategory (p ≫ snd C D)) :
    liftUnderTensor p f g ≫ underFst p = f := by
  apply (simplicialUndercategoryHomEquiv (p ≫ fst C D) Z).injective
  apply Subtype.ext
  rw [underFst, simplicialUndercategoryHomEquiv_postcomp, liftUnderTensor, Equiv.apply_symm_apply,
    lift_fst]

private theorem liftUnderTensor_underSnd {Z K C D : SSet.{u}} (p : K ⟶ C ⊗ D)
    (f : Z ⟶ simplicialUndercategory (p ≫ fst C D))
    (g : Z ⟶ simplicialUndercategory (p ≫ snd C D)) :
    liftUnderTensor p f g ≫ underSnd p = g := by
  apply (simplicialUndercategoryHomEquiv (p ≫ snd C D) Z).injective
  apply Subtype.ext
  rw [underSnd, simplicialUndercategoryHomEquiv_postcomp, liftUnderTensor, Equiv.apply_symm_apply,
    lift_snd]

private theorem underTensor_hom_ext {Z K C D : SSet.{u}} (p : K ⟶ C ⊗ D)
    {f g : Z ⟶ simplicialUndercategory p} (h₁ : f ≫ underFst p = g ≫ underFst p)
    (h₂ : f ≫ underSnd p = g ≫ underSnd p) : f = g := by
  apply (simplicialUndercategoryHomEquiv p Z).injective
  apply Subtype.ext
  apply CartesianMonoidalCategory.hom_ext
  · rw [← simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryHomEquiv_postcomp]
    exact congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ Z z).val) h₁
  · rw [← simplicialUndercategoryHomEquiv_postcomp, ← simplicialUndercategoryHomEquiv_postcomp]
    exact congrArg (fun z ↦ (simplicialUndercategoryHomEquiv _ Z z).val) h₂

private def underTensorIso {K C D : SSet.{u}} (p : K ⟶ C ⊗ D) :
    simplicialUndercategory p ≅
      simplicialUndercategory (p ≫ fst C D) ⊗ simplicialUndercategory (p ≫ snd C D) where
  hom := lift (underFst p) (underSnd p)
  inv := liftUnderTensor p (fst _ _) (snd _ _)
  hom_inv_id := by
    apply underTensor_hom_ext p
    · rw [Category.assoc, liftUnderTensor_underFst, lift_fst, Category.id_comp]
    · rw [Category.assoc, liftUnderTensor_underSnd, lift_snd, Category.id_comp]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, liftUnderTensor_underFst, Category.id_comp]
    · rw [Category.assoc, lift_snd, liftUnderTensor_underSnd, Category.id_comp]

private theorem underProjection_postcomp {K C D : SSet.{u}} (p : K ⟶ C) (f : C ⟶ D) :
    simplicialUndercategoryPostcomp p f ≫ simplicialUndercategoryProjection (p ≫ f) =
      simplicialUndercategoryProjection p ≫ f := by
  rw [simplicialUndercategoryProjection_homEquiv, ← Category.id_comp
      (simplicialUndercategoryPostcomp p f), simplicialUndercategoryHomEquiv_postcomp,
    ← Category.assoc, ← simplicialUndercategoryProjection_homEquiv, Category.id_comp]

private theorem fullSubcategory_boundary_extension_of_final {X : SSet.{u}}
    (P : ObjectProperty X.HomotopyCategory)
    (hP : ∀ x : X _⦋0⦌, P (SSet.HomotopyCategory.mk x) → IsFinal X x)
    (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})) :
    ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u}), ∂Δ[n + 1].ι ≫ g = f := by
  let A := fullSubcategory X P
  let x := f.app (op ⦋0⦌) (boundaryLastVertex n)
  have hx := hP x.val ((mem_fullSubcategory_obj_zero P x.val).1 x.property)
  obtain ⟨g, hg⟩ := hx n (f ≫ A.ι) rfl
  have hA : SSet.Subcomplex.range g ≤ A := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    let t : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial⟩
    have ht := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) t
    change g.app (op ⦋0⦌) v = (f.app (op ⦋0⦌) t).val at ht
    rw [ht]
    exact (mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) t).property
  refine ⟨SSet.Subcomplex.lift g hA, (cancel_mono A.ι).1 ?_⟩
  rw [Category.assoc, SSet.Subcomplex.lift_ι, hg]

private theorem initial_fullSubcategory_of_final {X : SSet.{u}}
    (P : ObjectProperty X.HomotopyCategory)
    (hP : ∀ x : X _⦋0⦌, P (SSet.HomotopyCategory.mk x) → IsFinal X x)
    (a : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
    IsInitial (fullSubcategory X P : SSet.{u}) a :=
  isInitial_iff_boundary.2 fun n f _ ↦ fullSubcategory_boundary_extension_of_final P hP n f

private theorem final_fullSubcategory_of_final {X : SSet.{u}}
    (P : ObjectProperty X.HomotopyCategory)
    (hP : ∀ x : X _⦋0⦌, P (SSet.HomotopyCategory.mk x) → IsFinal X x)
    (a : (fullSubcategory X P : SSet.{u}) _⦋0⦌) :
    IsFinal (fullSubcategory X P : SSet.{u}) a :=
  fun n f _ ↦ fullSubcategory_boundary_extension_of_final P hP n f

private theorem isFinal_undercategory_of_final_target {X K : SSet.{u}} (p : K ⟶ X)
    (a : (simplicialUndercategory p) _⦋0⦌)
    (ha : IsFinal X ((simplicialUndercategoryProjection p).app (op ⦋0⦌) a)) :
    IsFinal (simplicialUndercategory p) a := by
  let e := simplicialUndercategoryIsoShared p
  have hProj := ConcreteCategory.congr_hom
    (NatTrans.congr_app (simplicialUndercategoryIsoShared_projection p) (op ⦋0⦌)) a
  have h := isFinal_joinExtensions_of_isFinal_apex p (e.hom.app (op ⦋0⦌) a) (hProj.symm ▸ ha)
  have h' := h.map_iso e.symm
  change IsFinal _ ((e.hom ≫ e.inv).app (op ⦋0⦌) a) at h'
  simpa only [e.hom_inv_id, NatTrans.id_app, id_apply] using h'

private abbrev terminalTargetProperty {X K : SSet.{u}} (p : K ⟶ X) :
    ObjectProperty (simplicialUndercategory p).HomotopyCategory :=
  fun a ↦ stronglyFinal X (SSet.HomotopyCategory.mk
    ((simplicialUndercategoryProjection p).app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv a)))

private theorem initial_undercategoryTerminalTarget {X K : SSet.{u}} (p : K ⟶ X)
    (a : (fullSubcategory (simplicialUndercategory p) (terminalTargetProperty p) : SSet.{u}) _⦋0⦌) :
    IsInitial _ a :=
  initial_fullSubcategory_of_final (terminalTargetProperty p)
    (fun v hv ↦ isFinal_undercategory_of_final_target p v
      ((stronglyFinal_iff_isFinal (SSet.HomotopyCategory.mk
        ((simplicialUndercategoryProjection p).app (op ⦋0⦌) v))).1 hv)) a

/-- The actual simplicial subset `C₀ × D`, where `C₀` consists of all final vertices. -/
abbrev firstAxis (C D : SSet.{u}) : (C ⊗ D).Subcomplex :=
  (fullSubcategory C (stronglyFinal C)).preimage (fst C D)

/-- The actual simplicial subset `C × D₀`, where `D₀` consists of all final vertices. -/
abbrev secondAxis (C D : SSet.{u}) : (C ⊗ D).Subcomplex :=
  (fullSubcategory D (stronglyFinal D)).preimage (snd C D)

/-- The union of the two axes as simplicial subsets, with their common intersection. -/
abbrev axes (C D : SSet.{u}) : (C ⊗ D).Subcomplex :=
  firstAxis C D ⊔ secondAxis C D

variable {C D E : SSet.{u}}

abbrev arrowSource (f : (Δ[1] : SSet.{u}) ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f)

abbrev arrowTarget (f : (Δ[1] : SSet.{u}) ⟶ C) : C _⦋0⦌ :=
  SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)

/-- The literal outgoing comma of the axis inclusion under `x`. -/
abbrev axisComma (x : (C ⊗ D) _⦋0⦌) : SSet.{u} :=
  PointwiseKanExtension.relativeCoLink (axes C D).ι (SSet.yonedaEquiv.symm x)

/-- The actual comma cone obtained by evaluating the outgoing arrows under `x`. -/
abbrev axisCommaCone (F : C ⊗ D ⟶ E) (x : (C ⊗ D) _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u}) (axisComma x) ⟶ E :=
  PointwiseKanExtension.coLinkEvaluation (axes C D).ι (SSet.yonedaEquiv.symm x) ≫ F

/-- Pointwise right Kan extension of the restriction to the literal union of the axes. -/
abbrev isRightKanExtension (F : C ⊗ D ⟶ E) : Prop :=
  ∀ x, IsLimitDiagram (axisCommaCone F x)

/-- The product square induced by the two supplied arrows, with its source as cone apex. -/
abbrev arrowSquare (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ C ⊗ D :=
  cospanConeProductIso.hom ≫ (f ⊗ₘ g)

abbrev squareSource (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    (C ⊗ D) _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInl Δ[0] Λ[2, 2] ≫ arrowSquare f g)

/-- The two non-apex vertices of the corner diagram which enter the product. -/
def productBase : ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ (Λ[2, 2] : SSet.{u}) :=
  coprod.desc (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂)

/-- The cone on the two original product legs in the square `f × g`. -/
def productCone (F : C ⊗ D ⟶ E) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) :
    simplicialJoin (Δ[0] : SSet.{u}) ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⟶ E :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ productBase) ≫
    arrowSquare f g ≫ F

private theorem range_const_le_final {X : SSet.{u}} {c : C _⦋0⦌} (hc : IsFinal C c) :
    SSet.Subcomplex.range (SSet.const c : X ⟶ C) ≤ fullSubcategory C (stronglyFinal C) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  change stronglyFinal C (SSet.HomotopyCategory.mk (C.map
    (SimplexCategory.const _ _ 0).op c))
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  simpa only [h, op_id, CategoryTheory.Functor.map_id, id_apply] using
    (stronglyFinal_iff_isFinal (SSet.HomotopyCategory.mk c)).2 hc

private theorem range_le_firstAxis {X : SSet.{u}} {p : X ⟶ C ⊗ D}
    {c : C _⦋0⦌} (hc : IsFinal C c) (hp : p ≫ fst C D = SSet.const c) :
    SSet.Subcomplex.range p ≤ firstAxis C D := by
  rintro d y ⟨x, rfl⟩
  change ((p ≫ fst C D).app d x) ∈ (fullSubcategory C (stronglyFinal C)).obj d
  rw [hp]
  exact range_const_le_final hc d ⟨x, rfl⟩

private theorem range_le_secondAxis {X : SSet.{u}} {p : X ⟶ C ⊗ D}
    {d : D _⦋0⦌} (hd : IsFinal D d) (hp : p ≫ snd C D = SSet.const d) :
    SSet.Subcomplex.range p ≤ secondAxis C D := by
  rintro k y ⟨x, rfl⟩
  change ((p ≫ snd C D).app k x) ∈ (fullSubcategory D (stronglyFinal D)).obj k
  rw [hp]
  exact range_const_le_final hd k ⟨x, rfl⟩

private abbrev cornerDiagram (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) : (Λ[2, 2] : SSet.{u}) ⟶ C ⊗ D :=
  productSquareCospan ≫ (f ⊗ₘ g)

private theorem corner_left_toSecondAxis (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hg : IsFinal D (arrowTarget g)) :
    SSet.Subcomplex.range (SSet.horn₂₂.ι₀₂ ≫ cornerDiagram f g) ≤ secondAxis C D := by
  apply range_le_secondAxis hg
  simp only [cornerDiagram, Category.assoc, tensorHom_snd]
  rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first, SSet.ι₁_snd_assoc,
    SSet.const_comp]
  rw [arrowTarget, SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const]
  rfl

private theorem corner_right_toFirstAxis (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hf : IsFinal C (arrowTarget f)) :
    SSet.Subcomplex.range (SSet.horn₂₂.ι₁₂ ≫ cornerDiagram f g) ≤ firstAxis C D := by
  apply range_le_firstAxis hf
  simp only [cornerDiagram, Category.assoc, tensorHom_fst]
  rw [← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second, lift_fst_assoc,
    SSet.const_comp]
  rw [arrowTarget, SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const]
  rfl

private def cornerIntoAxes (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hf : IsFinal C (arrowTarget f))
    (hg : IsFinal D (arrowTarget g)) : (Λ[2, 2] : SSet.{u}) ⟶ (axes C D : SSet.{u}) := by
  let left : (Δ[1] : SSet.{u}) ⟶ (axes C D : SSet.{u}) :=
    SSet.Subcomplex.lift _ ((corner_left_toSecondAxis f g hg).trans le_sup_right)
  let right : (Δ[1] : SSet.{u}) ⟶ (axes C D : SSet.{u}) :=
    SSet.Subcomplex.lift _ ((corner_right_toFirstAxis f g hf).trans le_sup_left)
  apply SSet.horn₂₂.isPushout.desc left right
  apply (cancel_mono (axes C D).ι).1
  simp only [Category.assoc, left, right, SSet.Subcomplex.lift_ι]
  simpa only [Category.assoc] using SSet.horn₂₂.isPushout.w_assoc (cornerDiagram f g)

@[reassoc]
private theorem cornerIntoAxes_comp_ι (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hf : IsFinal C (arrowTarget f))
    (hg : IsFinal D (arrowTarget g)) :
    cornerIntoAxes f g hf hg ≫ (axes C D).ι = cornerDiagram f g := by
  apply SSet.horn₂₂.isPushout.hom_ext
  · rw [← Category.assoc, cornerIntoAxes, SSet.horn₂₂.isPushout.inl_desc, SSet.Subcomplex.lift_ι]
  · rw [← Category.assoc, cornerIntoAxes, SSet.horn₂₂.isPushout.inr_desc, SSet.Subcomplex.lift_ι]

/-- The map from the probe cospan into the actual outgoing comma,
induced by the original product square. -/
def cornerToComma (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hf : IsFinal C (arrowTarget f))
    (hg : IsFinal D (arrowTarget g)) : (Λ[2, 2] : SSet.{u}) ⟶ axisComma (squareSource f g) :=
  let point := SSet.yonedaEquiv.symm (squareSource f g)
  let h := (simplicialUndercategoryHomEquiv point _).symm
    ⟨arrowSquare f g, SSet.yonedaEquiv.symm_apply_apply _ |>.symm⟩
  pullback.lift h (cornerIntoAxes f g hf hg) (by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, cornerIntoAxes_comp_ι]
    exact productSquareCospan_eq_assoc _)

private theorem isLeftCofinal_of_gluing
    {A A₀ A₁ PA B B₀ B₁ PB : SSet.{u}}
    {a₀ : A ⟶ A₀} {a₁ : A ⟶ A₁} {lA : A₀ ⟶ PA} {rA : A₁ ⟶ PA}
    (hA : IsPushout a₀ a₁ lA rA) [Mono a₀]
    {b₀ : B ⟶ B₀} {b₁ : B ⟶ B₁} {lB : B₀ ⟶ PB} {rB : B₁ ⟶ PB}
    (hB : IsPushout b₀ b₁ lB rB) [Mono b₀]
    {j : A ⟶ B} {j₀ : A₀ ⟶ B₀} {j₁ : A₁ ⟶ B₁} (k : PA ⟶ PB)
    (h₀ : a₀ ≫ j₀ = j ≫ b₀) (h₁ : a₁ ≫ j₁ = j ≫ b₁)
    (hl : lA ≫ k = j₀ ≫ lB) (hr : rA ≫ k = j₁ ≫ rB)
    (hj : IsLeftCofinal j) (hj₀ : IsLeftCofinal j₀) (hj₁ : IsLeftCofinal j₁) :
    IsLeftCofinal k := by
  apply (isLeftCofinal_iff_isCofinal_opFunctor k).2
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  apply isCofinal_of_isPushout_of_isCofinal (hA.map opFunctor) (hB.map opFunctor)
    (opFunctor.map k)
  · simpa only [CategoryTheory.Functor.map_comp] using congrArg (opFunctor.map) h₀
  · simpa only [CategoryTheory.Functor.map_comp] using congrArg (opFunctor.map) h₁
  · simpa only [CategoryTheory.Functor.map_comp] using congrArg (opFunctor.map) hl
  · simpa only [CategoryTheory.Functor.map_comp] using congrArg (opFunctor.map) hr
  · exact (isLeftCofinal_iff_isCofinal_opFunctor j).1 hj
  · exact (isLeftCofinal_iff_isCofinal_opFunctor j₀).1 hj₀
  · exact (isLeftCofinal_iff_isCofinal_opFunctor j₁).1 hj₁

private theorem isInitial_tensor {A B : SSet.{u}} (a : (A ⊗ B) _⦋0⦌)
    (hA : IsInitial A ((fst A B).app (op ⦋0⦌) a))
    (hB : IsInitial B ((snd A B).app (op ⦋0⦌) a)) :
    IsInitial (A ⊗ B) a := by
  apply isInitial_iff_boundary.2
  intro n f hf
  obtain ⟨g, hg⟩ := (isInitial_iff_boundary.1 hA) n (f ≫ fst A B)
    (congrArg ((fst A B).app (op ⦋0⦌)) hf)
  obtain ⟨j, hj⟩ := (isInitial_iff_boundary.1 hB) n (f ≫ snd A B)
    (congrArg ((snd A B).app (op ⦋0⦌)) hf)
  exact ⟨lift g j, CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst, hg])
    (by rw [Category.assoc, lift_snd, hj])⟩

private abbrev subcomplexTensor {A B : SSet.{u}} (S : A.Subcomplex) (T : B.Subcomplex) :
    (A ⊗ B).Subcomplex :=
  S.preimage (fst A B) ⊓ T.preimage (snd A B)

private def subcomplexTensorIso {A B : SSet.{u}} (S : A.Subcomplex) (T : B.Subcomplex) :
    (subcomplexTensor S T : SSet.{u}) ≅ (S : SSet.{u}) ⊗ (T : SSet.{u}) where
  hom := lift (SSet.Subcomplex.homOfLE inf_le_left ≫ S.fromPreimage (fst A B))
    (SSet.Subcomplex.homOfLE inf_le_right ≫ T.fromPreimage (snd A B))
  inv := SSet.Subcomplex.lift (S.ι ⊗ₘ T.ι) (by
    rintro n _ ⟨x, rfl⟩
    constructor
    · exact ((fst (S : SSet.{u}) (T : SSet.{u})).app n x).property
    · exact ((snd (S : SSet.{u}) (T : SSet.{u})).app n x).property)
  hom_inv_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact Prod.ext rfl rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private def preimageIso {A B : SSet.{u}} (P : B.Subcomplex) (e : A ≅ B) :
    (P.preimage e.hom : SSet.{u}) ≅ (P : SSet.{u}) where
  hom := P.fromPreimage e.hom
  inv := SSet.Subcomplex.lift (P.ι ≫ e.inv) (by
    intro n _ hx
    obtain ⟨x, rfl⟩ := hx
    change ((P.ι ≫ e.inv ≫ e.hom).app n x) ∈ P.obj n
    simp only [Iso.inv_hom_id, Category.comp_id]
    exact x.property)
  hom_inv_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id n) x.val
  inv_hom_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id n) x.val

private theorem top_preimage {A B : SSet.{u}} (f : A ⟶ B) :
    (⊤ : B.Subcomplex).preimage f = ⊤ := by
  ext n x
  rfl

private abbrev commaFirst {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    (simplicialUndercategory p).Subcomplex :=
  (firstAxis C D).preimage (simplicialUndercategoryProjection p)

private abbrev commaSecond {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    (simplicialUndercategory p).Subcomplex :=
  (secondAxis C D).preimage (simplicialUndercategoryProjection p)

private abbrev finalTarget {K X : SSet.{u}} (p : K ⟶ X) :
    (simplicialUndercategory p).Subcomplex :=
  fullSubcategory (simplicialUndercategory p) (terminalTargetProperty p)

private theorem finalTarget_eq_preimage {K X : SSet.{u}} (p : K ⟶ X) :
    finalTarget p = (fullSubcategory X (stronglyFinal X)).preimage
      (simplicialUndercategoryProjection p) := by
  ext n z
  change (∀ v : ⦋0⦌ ⟶ n.unop,
    stronglyFinal X (SSet.HomotopyCategory.mk
      ((simplicialUndercategoryProjection p).app (op ⦋0⦌) ((simplicialUndercategory p).map v.op z)))) ↔
    ∀ v : ⦋0⦌ ⟶ n.unop, stronglyFinal X (SSet.HomotopyCategory.mk
      (X.map v.op ((simplicialUndercategoryProjection p).app n z)))
  simp only [NatTrans.naturality_apply]

private theorem underTensorIso_fst_projection {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    (underTensorIso p).hom ≫ fst _ _ ≫ simplicialUndercategoryProjection (p ≫ fst C D) =
      simplicialUndercategoryProjection p ≫ fst C D := by
  rw [← Category.assoc, underTensorIso, lift_fst]
  exact underProjection_postcomp p (fst C D)

private theorem underTensorIso_snd_projection {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    (underTensorIso p).hom ≫ snd _ _ ≫ simplicialUndercategoryProjection (p ≫ snd C D) =
      simplicialUndercategoryProjection p ≫ snd C D := by
  rw [← Category.assoc, underTensorIso, lift_snd]
  exact underProjection_postcomp p (snd C D)

private theorem commaFirst_chart {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    commaFirst p = (subcomplexTensor (finalTarget (p ≫ fst C D)) ⊤).preimage
      (underTensorIso p).hom := by
  simp only [subcomplexTensor, top_preimage, inf_top_eq, finalTarget_eq_preimage,
    ← SSet.Subcomplex.preimage_comp, underTensorIso_fst_projection]

private theorem commaSecond_chart {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    commaSecond p = (subcomplexTensor ⊤ (finalTarget (p ≫ snd C D))).preimage
      (underTensorIso p).hom := by
  simp only [subcomplexTensor, top_preimage, top_inf_eq, finalTarget_eq_preimage,
    ← SSet.Subcomplex.preimage_comp, underTensorIso_snd_projection]

private theorem commaIntersection_chart {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    commaFirst p ⊓ commaSecond p =
      (subcomplexTensor (finalTarget (p ≫ fst C D)) (finalTarget (p ≫ snd C D))).preimage
        (underTensorIso p).hom := by
  rw [commaFirst_chart, commaSecond_chart, ← SSet.Subcomplex.preimage_min]
  simp only [subcomplexTensor, top_preimage, inf_top_eq, top_inf_eq]

private def commaFirstIso {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    (commaFirst p : SSet.{u}) ≅
      (finalTarget (p ≫ fst C D) : SSet.{u}) ⊗ simplicialUndercategory (p ≫ snd C D) :=
  SSet.Subcomplex.eqToIso (commaFirst_chart p) ≪≫ preimageIso _ (underTensorIso p) ≪≫
    subcomplexTensorIso _ _ ≪≫ MonoidalCategory.tensorIso (Iso.refl _) (SSet.Subcomplex.topIso _)

private def commaSecondIso {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    (commaSecond p : SSet.{u}) ≅
      simplicialUndercategory (p ≫ fst C D) ⊗ (finalTarget (p ≫ snd C D) : SSet.{u}) :=
  SSet.Subcomplex.eqToIso (commaSecond_chart p) ≪≫ preimageIso _ (underTensorIso p) ≪≫
    subcomplexTensorIso _ _ ≪≫ MonoidalCategory.tensorIso (SSet.Subcomplex.topIso _) (Iso.refl _)

private def commaIntersectionIso {K : SSet.{u}} (p : K ⟶ C ⊗ D) :
    ((commaFirst p ⊓ commaSecond p : (simplicialUndercategory p).Subcomplex) : SSet.{u}) ≅
      (finalTarget (p ≫ fst C D) : SSet.{u}) ⊗ (finalTarget (p ≫ snd C D) : SSet.{u}) :=
  SSet.Subcomplex.eqToIso (commaIntersection_chart p) ≪≫
    preimageIso _ (underTensorIso p) ≪≫ subcomplexTensorIso _ _

private theorem isLeftCofinal_point_of_isInitial {X : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ X)
    (h : IsInitial X (SSet.yonedaEquiv a)) : IsLeftCofinal a := by
  have ha : a = SSet.const (SSet.yonedaEquiv a) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  rw [ha]
  exact isLeftCofinal_of_leftAnodyne h.leftAnodyneExtensions_point

private theorem isLeftCofinal_arrow_of_source {X : SSet.{u}} (a : (Δ[1] : SSet.{u}) ⟶ X)
    (h : IsInitial X (arrowSource a)) : IsLeftCofinal a :=
  (isLeftCofinal_comp_iff isLeftCofinal_initialEndpoint a).1
    (isLeftCofinal_point_of_isInitial _ h)

private theorem isInitial_of_iso_image {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌)
    (h : IsInitial Y (e.hom.app (op ⦋0⦌) x)) : IsInitial X x := by
  have h' := IsFinal.map_iso h (opFunctor.mapIso e.symm)
  change IsInitial X ((e.hom ≫ e.inv).app (op ⦋0⦌) x) at h'
  simpa only [e.hom_inv_id, NatTrans.id_app, id_apply] using h'

private theorem commaIntersection_isInitial {K : SSet.{u}} (p : K ⟶ C ⊗ D)
    (x : ((commaFirst p ⊓ commaSecond p : (simplicialUndercategory p).Subcomplex) : SSet.{u}) _⦋0⦌) :
    IsInitial _ x := by
  apply isInitial_of_iso_image (commaIntersectionIso p) x
  exact isInitial_tensor _ (initial_undercategoryTerminalTarget _ _)
    (initial_undercategoryTerminalTarget _ _)

private theorem commaFirst_isInitial {K : SSet.{u}} (p : K ⟶ C ⊗ D)
    (x : (commaFirst p : SSet.{u}) _⦋0⦌)
    (hx : IsInitial (simplicialUndercategory (p ≫ snd C D))
      ((underSnd p).app (op ⦋0⦌) x.val)) : IsInitial _ x := by
  apply isInitial_of_iso_image (commaFirstIso p) x
  refine isInitial_tensor _ (initial_undercategoryTerminalTarget _ _) ?_
  exact hx

private theorem commaSecond_isInitial {K : SSet.{u}} (p : K ⟶ C ⊗ D)
    (x : (commaSecond p : SSet.{u}) _⦋0⦌)
    (hx : IsInitial (simplicialUndercategory (p ≫ fst C D))
      ((underFst p).app (op ⦋0⦌) x.val)) : IsInitial _ x := by
  apply isInitial_of_iso_image (commaSecondIso p) x
  refine isInitial_tensor _ ?_ (initial_undercategoryTerminalTarget _ _)
  exact hx

private abbrev cornerBaseMap (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) : (Δ[0] : SSet.{u}) ⟶ C ⊗ D :=
  SSet.yonedaEquiv.symm (squareSource f g)

private abbrev cornerUnder (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) :
    (Λ[2, 2] : SSet.{u}) ⟶ simplicialUndercategory (cornerBaseMap f g) :=
  (simplicialUndercategoryHomEquiv (cornerBaseMap f g) _).symm
    ⟨arrowSquare f g, (SSet.yonedaEquiv.symm_apply_apply _).symm⟩

@[reassoc]
private theorem cornerUnder_projection (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) :
    cornerUnder f g ≫ simplicialUndercategoryProjection (cornerBaseMap f g) = cornerDiagram f g := by
  rw [simplicialUndercategoryProjection_homEquiv, cornerUnder, Equiv.apply_symm_apply]
  exact productSquareCospan_eq_assoc _

private def cornerUnderLeft (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hg : IsFinal D (arrowTarget g)) :
    (Δ[1] : SSet.{u}) ⟶ (commaSecond (cornerBaseMap f g) : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.horn₂₂.ι₀₂ ≫ cornerUnder f g) (by
    rintro n _ ⟨x, rfl⟩
    have h := corner_left_toSecondAxis f g hg n ⟨x, rfl⟩
    change ((SSet.horn₂₂.ι₀₂ ≫ cornerUnder f g) ≫
      simplicialUndercategoryProjection (cornerBaseMap f g)).app n x ∈ (secondAxis C D).obj n
    rwa [Category.assoc, cornerUnder_projection])

private def cornerUnderRight (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hf : IsFinal C (arrowTarget f)) :
    (Δ[1] : SSet.{u}) ⟶ (commaFirst (cornerBaseMap f g) : SSet.{u}) :=
  SSet.Subcomplex.lift (SSet.horn₂₂.ι₁₂ ≫ cornerUnder f g) (by
    rintro n _ ⟨x, rfl⟩
    have h := corner_right_toFirstAxis f g hf n ⟨x, rfl⟩
    change ((SSet.horn₂₂.ι₁₂ ≫ cornerUnder f g) ≫
      simplicialUndercategoryProjection (cornerBaseMap f g)).app n x ∈ (firstAxis C D).obj n
    rwa [Category.assoc, cornerUnder_projection])

private abbrev hornTop : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] :=
  stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂

private def cornerUnderTop (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hf : IsFinal C (arrowTarget f))
    (hg : IsFinal D (arrowTarget g)) :
    (Δ[0] : SSet.{u}) ⟶
      ((commaFirst (cornerBaseMap f g) ⊓ commaSecond (cornerBaseMap f g)).toSSet) :=
  SSet.Subcomplex.lift (hornTop ≫ cornerUnder f g) (by
    rintro n _ ⟨x, rfl⟩
    have h₁ : hornTop ≫ cornerUnder f g =
        (stdSimplex.δ (0 : Fin 2) ≫ cornerUnderLeft f g hg) ≫ (commaSecond (cornerBaseMap f g)).ι := by
      exact (Category.assoc (stdSimplex.δ (0 : Fin 2)) SSet.horn₂₂.ι₀₂
        (cornerUnder f g)).symm.trans (Category.assoc _ _ _) |>.trans
        (Category.assoc (stdSimplex.δ (0 : Fin 2)) (cornerUnderLeft f g hg)
          (commaSecond (cornerBaseMap f g)).ι).symm
    have h₂ : hornTop ≫ cornerUnder f g =
        (stdSimplex.δ (0 : Fin 2) ≫ cornerUnderRight f g hf) ≫ (commaFirst (cornerBaseMap f g)).ι := by
      calc
        _ = (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫ cornerUnder f g :=
          congrArg (· ≫ cornerUnder f g) SSet.horn₂₂.isPushout.w
        _ = _ := by rfl
    constructor
    · rw [h₂]
      exact ((stdSimplex.δ (0 : Fin 2) ≫ cornerUnderRight f g hf).app n x).property
    · rw [h₁]
      exact ((stdSimplex.δ (0 : Fin 2) ≫ cornerUnderLeft f g hg).app n x).property)

private abbrev joinPointMap {A B : SSet.{u}} (k : A ⟶ B) :
    simplicialJoin (Δ[0] : SSet.{u}) A ⟶ simplicialJoin (Δ[0] : SSet.{u}) B :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k)

private abbrev hornLeft : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] :=
  stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂

private abbrev hornRight : (Δ[0] : SSet.{u}) ⟶ Λ[2, 2] :=
  stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂

set_option backward.isDefEq.respectTransparency false in
private theorem joinPointMap_δ₁_chart :
    joinPointMap (stdSimplex.{u}.δ (1 : Fin 2)) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
        stdSimplex.δ (2 : Fin 3) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv := by
  apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom).1
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
    (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans ?_
  congr 1
  apply congrArg stdSimplex.map
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem joinPointMap_hornLeft_chart :
    joinPointMap hornLeft ≫ cospanConeProductIso.{u}.hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
        stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 := by
  have h : joinPointMap (SSet.horn₂₂.ι₀₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₀₂ := by
    rw [LeanFormalizations.Quasicategories.cospanConeTriangle, Iso.hom_inv_id_assoc]
    rfl
  rw [show joinPointMap hornLeft = joinPointMap (stdSimplex.δ (1 : Fin 2)) ≫
      joinPointMap SSet.horn₂₂.ι₀₂ from by
        simp only [joinPointMap, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp], Category.assoc,
    h, Category.assoc, cospanConeProductIso_triangleZero, joinPointMap_δ₁_chart,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem joinPointMap_hornRight_chart :
    joinPointMap hornRight ≫ cospanConeProductIso.{u}.hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫
        stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 1 := by
  have h : joinPointMap (SSet.horn₂₂.ι₁₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).hom ≫
        LeanFormalizations.Quasicategories.cospanConeTriangle SSet.horn₂₂.ι₁₂ := by
    rw [LeanFormalizations.Quasicategories.cospanConeTriangle, Iso.hom_inv_id_assoc]
    rfl
  rw [show joinPointMap hornRight = joinPointMap (stdSimplex.δ (1 : Fin 2)) ≫
      joinPointMap SSet.horn₂₂.ι₁₂ from by
        simp only [joinPointMap, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp], Category.assoc,
    h, Category.assoc, cospanConeProductIso_triangleOne, joinPointMap_δ₁_chart,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem leftLeg_fst :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 ≫ fst _ _ =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

@[reassoc]
private theorem rightLeg_snd :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 1 ≫ snd _ _ =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

private theorem isInitial_undercategory_of_const_extension {X : SSet.{u}} [X.Quasicategory]
    (p : (Δ[0] : SSet.{u}) ⟶ X) (a : (simplicialUndercategory p) _⦋0⦌) {v : X _⦋0⦌}
    (ha : (simplicialUndercategoryVertexEquiv p a).val = SSet.const v) :
    IsInitial (simplicialUndercategory p) a := by
  have hp := (simplicialUndercategoryVertexEquiv p a).property
  rw [ha, SSet.comp_const] at hp
  subst p
  apply (isInfinityColimit_iff_isColimitCocone _ a).2
  have h : (simplicialUndercategoryIsoShared (SSet.const v)).hom.app (op ⦋0⦌) a =
      LeanFormalizations.Quasicategories.pointUndercategoryIdentity v := by
    apply Under.UnderMorphism.ext
    rw [pointUndercategoryIdentity_right, simplicialUndercategoryIsoShared_hom_app_right]
    rwa [simplicialUndercategoryVertexEquiv_apply_val,
      simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply] at ha
  rw [h]
  exact isInitial_pointUndercategoryIdentity v

set_option backward.isDefEq.respectTransparency false in
private theorem cornerUnderLeft_firstProjection_initial [C.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    IsInitial (simplicialUndercategory (cornerBaseMap f g ≫ fst C D))
      (SSet.yonedaEquiv (hornLeft ≫ cornerUnder f g ≫ underFst (cornerBaseMap f g))) := by
  apply isInitial_undercategory_of_const_extension _ _
    (v := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
  have hk := simplicialUndercategoryHomEquiv_naturality (cornerBaseMap f g) hornLeft (cornerUnder f g)
  rw [cornerUnder, Equiv.apply_symm_apply] at hk
  rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
    ← Category.assoc, underFst, simplicialUndercategoryHomEquiv_postcomp, hk]
  change (joinPointMap hornLeft ≫ arrowSquare f g) ≫ fst C D = _
  simp only [arrowSquare, Category.assoc, tensorHom_fst]
  rw [← Category.assoc (joinPointMap hornLeft), joinPointMap_hornLeft_chart]
  simp only [Category.assoc, leftLeg_fst_assoc, SSet.const_comp, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
private theorem cornerUnderRight_secondProjection_initial [D.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    IsInitial (simplicialUndercategory (cornerBaseMap f g ≫ snd C D))
      (SSet.yonedaEquiv (hornRight ≫ cornerUnder f g ≫ underSnd (cornerBaseMap f g))) := by
  apply isInitial_undercategory_of_const_extension _ _
    (v := g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
  have hk := simplicialUndercategoryHomEquiv_naturality (cornerBaseMap f g) hornRight (cornerUnder f g)
  rw [cornerUnder, Equiv.apply_symm_apply] at hk
  rw [simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
    ← Category.assoc, underSnd, simplicialUndercategoryHomEquiv_postcomp, hk]
  change (joinPointMap hornRight ≫ arrowSquare f g) ≫ snd C D = _
  simp only [arrowSquare, Category.assoc, tensorHom_snd]
  rw [← Category.assoc (joinPointMap hornRight), joinPointMap_hornRight_chart]
  simp only [Category.assoc, rightLeg_snd_assoc, SSet.const_comp, SSet.comp_const]

private theorem isLeftCofinal_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsLeftCofinal f :=
  (isLeftCofinal_iff_isCofinal_opFunctor f).2 (isCofinal_of_isIso (opFunctor.map f))

set_option backward.isDefEq.respectTransparency false in
/-- The upper cospan is coinitial in the original outgoing comma. Its
two edges and common endpoint are coinitial in the corresponding parts
of the comma, so coinitiality glues over their actual union. -/
theorem cornerToComma_isLeftCofinal [C.Quasicategory] [D.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D)
    (hf : IsFinal C (arrowTarget f)) (hg : IsFinal D (arrowTarget g)) :
    IsLeftCofinal (cornerToComma f g hf hg) := by
  let p := cornerBaseMap f g
  let A := commaSecond p
  let B := commaFirst p
  let l := cornerUnderLeft f g hg
  let r := cornerUnderRight f g hf
  let t := cornerUnderTop f g hf hg
  let j : ((A ⊓ B : (simplicialUndercategory p).Subcomplex) : SSet.{u}) ≅
      ((B ⊓ A : (simplicialUndercategory p).Subcomplex) : SSet.{u}) :=
    SSet.Subcomplex.eqToIso (inf_comm A B)
  let lAB : (A : SSet.{u}) ⟶ ((A ⊔ B : (simplicialUndercategory p).Subcomplex) : SSet.{u}) :=
    SSet.Subcomplex.homOfLE le_sup_left
  let rAB : (B : SSet.{u}) ⟶ ((A ⊔ B : (simplicialUndercategory p).Subcomplex) : SSet.{u}) :=
    SSet.Subcomplex.homOfLE le_sup_right
  let b₀ : ((A ⊓ B : (simplicialUndercategory p).Subcomplex) : SSet.{u}) ⟶ (A : SSet.{u}) :=
    SSet.Subcomplex.homOfLE inf_le_left
  let b₁ : ((A ⊓ B : (simplicialUndercategory p).Subcomplex) : SSet.{u}) ⟶ (B : SSet.{u}) :=
    SSet.Subcomplex.homOfLE inf_le_right
  have hP : IsPushout b₀ b₁ lAB rAB :=
    (show SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) from ⟨rfl, rfl⟩).isPushout
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ l = (t ≫ j.inv) ≫ b₀ := by
    apply (cancel_mono A.ι).1
    change (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫ cornerUnder f g =
      hornTop ≫ cornerUnder f g
    rfl
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ r = (t ≫ j.inv) ≫ b₁ := by
    apply (cancel_mono B.ι).1
    change (stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫ cornerUnder f g =
      hornTop ≫ cornerUnder f g
    exact congrArg (· ≫ cornerUnder f g) SSet.horn₂₂.isPushout.w.symm
  have hcompat : stdSimplex.δ (0 : Fin 2) ≫ l ≫ lAB =
      stdSimplex.δ (0 : Fin 2) ≫ r ≫ rAB := by
    simpa only [← Category.assoc, h₀, h₁] using
      congrArg (fun k ↦ (t ≫ j.inv) ≫ k) hP.w
  let w := SSet.horn₂₂.isPushout.desc (l ≫ lAB) (r ≫ rAB) hcompat
  have hl : IsLeftCofinal l := by
    apply isLeftCofinal_arrow_of_source
    apply commaSecond_isInitial p
    exact cornerUnderLeft_firstProjection_initial f g
  have hr : IsLeftCofinal r := by
    apply isLeftCofinal_arrow_of_source
    apply commaFirst_isInitial p
    exact cornerUnderRight_secondProjection_initial f g
  have ht : IsLeftCofinal (t ≫ j.inv) := by
    have h : IsLeftCofinal t :=
      isLeftCofinal_point_of_isInitial _ (commaIntersection_isInitial p _)
    exact h.comp (isLeftCofinal_of_isIso _)
  have hw : IsLeftCofinal w :=
    isLeftCofinal_of_gluing SSet.horn₂₂.isPushout hP w h₀ h₁
      (SSet.horn₂₂.isPushout.inl_desc _ _ _) (SSet.horn₂₂.isPushout.inr_desc _ _ _) ht hl hr
  have hsub : A ⊔ B = (axes C D).preimage (simplicialUndercategoryProjection p) := by
    exact sup_comm _ _
  let e : ((A ⊔ B : (simplicialUndercategory p).Subcomplex) : SSet.{u}) ≅
      axisComma (squareSource f g) :=
    SSet.Subcomplex.eqToIso hsub ≪≫
      (axes C D).preimageIsoPullback (simplicialUndercategoryProjection p)
  have he : e.hom ≫ pullback.fst (simplicialUndercategoryProjection p) (axes C D).ι =
      (A ⊔ B).ι := by
    simp [e]
  have hwe : w ≫ e.hom = cornerToComma f g hf hg := by
    apply (cancel_mono (pullback.fst (simplicialUndercategoryProjection p) (axes C D).ι)).1
    rw [Category.assoc, he, cornerToComma, pullback.lift_fst]
    change w ≫ (A ⊔ B).ι = cornerUnder f g
    apply SSet.horn₂₂.isPushout.hom_ext
    · have hlw : SSet.horn₂₂.ι₀₂ ≫ w = l ≫ lAB := SSet.horn₂₂.isPushout.inl_desc _ _ _
      rw [← Category.assoc, hlw, Category.assoc]
      rfl
    · have hrw : SSet.horn₂₂.ι₁₂ ≫ w = r ≫ rAB := SSet.horn₂₂.isPushout.inr_desc _ _ _
      rw [← Category.assoc, hrw, Category.assoc]
      rfl
  rw [← hwe]
  exact hw.comp (isLeftCofinal_of_isIso e.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on the corner recovers the original supplied square,
including its cone apex and both product legs. -/
theorem cornerToComma_evaluation (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hf : IsFinal C (arrowTarget f))
    (hg : IsFinal D (arrowTarget g)) :
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ cornerToComma f g hf hg) ≫
      PointwiseKanExtension.coLinkEvaluation (axes C D).ι
        (SSet.yonedaEquiv.symm (squareSource f g)) = arrowSquare f g := by
  let p := SSet.yonedaEquiv.symm (squareSource f g)
  let w := cornerToComma f g hf hg
  let projection : axisComma (squareSource f g) ⟶ simplicialUndercategory p :=
    pullback.fst (simplicialUndercategoryProjection p) (axes C D).ι
  have h := simplicialUndercategoryHomEquiv_naturality p w projection
  refine h.symm.trans ?_
  rw [show w ≫ projection = _ from pullback.lift_fst _ _ _, Equiv.apply_symm_apply]

private theorem isLimitDiagram_restrict_iff {A B X : SSet.{u}} [X.Quasicategory]
    (k : A ⟶ B) (hk : IsLeftCofinal k)
    (c : simplicialJoin (Δ[0] : SSet.{u}) B ⟶ X) :
    IsLimitDiagram c ↔ IsLimitDiagram
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ c) := by
  let p := simplicialJoinInr Δ[0] B ≫ c
  let x := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let r := simplicialOvercategoryRestrict (p := p) (r := k ≫ p) k rfl
  have h := hk.isLimitCone_iff p ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x)
  have hr :
      (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrict k p).app (op ⦋0⦌)
          ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) x) =
        (simplicialOvercategoryIsoShared (k ≫ p)).hom.app (op ⦋0⦌) (r.app (op ⦋0⦌) x) :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialOvercategoryRestrict_isoShared k p) (op ⦋0⦌)) x).symm
  rw [hr, ← isInfinityLimit_iff_isLimitCone, ← isInfinityLimit_iff_isLimitCone,
    isInfinityLimit_iff_isLimitDiagram (k ≫ p)] at h
  have he :
      (simplicialOvercategoryVertexEquiv (k ≫ p) (r.app (op ⦋0⦌) x)).val =
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ c := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      show r = simplicialOvercategoryRestrict k rfl from rfl,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
    simp only [x, Equiv.apply_symm_apply]
    rfl
  exact h.trans (Iff.of_eq (congrArg IsLimitDiagram he))

/-- A coinitiality proof for the actual corner map reduces the right Kan
test at its source to the supplied pullback square. -/
theorem isLimitDiagram_axisCommaCone_iff_of_cornerCoinitial [E.Quasicategory]
    (F : C ⊗ D ⟶ E) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (hf : IsFinal C (arrowTarget f))
    (hg : IsFinal D (arrowTarget g)) (h : IsLeftCofinal (cornerToComma f g hf hg)) :
    IsLimitDiagram (axisCommaCone F (squareSource f g)) ↔ IsLimitDiagram (arrowSquare f g ≫ F) := by
  have hc := isLimitDiagram_restrict_iff (cornerToComma f g hf hg) h (axisCommaCone F _)
  have he : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ cornerToComma f g hf hg) ≫ axisCommaCone F (squareSource f g) =
      arrowSquare f g ≫ F := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ F) (cornerToComma_evaluation f g hf hg))
  exact hc.trans (Iff.of_eq (congrArg IsLimitDiagram he))

set_option backward.isDefEq.respectTransparency false in
/-- The apex of a supplied terminal-arrow square has the two original sources. -/
theorem squareSource_projections (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    (fst C D).app (op ⦋0⦌) (squareSource f g) = arrowSource f ∧
      (snd C D).app (op ⦋0⦌) (squareSource f g) = arrowSource g := by
  constructor
  · rw [squareSource, ← SSet.yonedaEquiv_comp, arrowSquare, Category.assoc,
      Category.assoc, tensorHom_fst]
    change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Λ[2, 2] ≫
      cospanConeProductIso.hom ≫ fst _ _ ≫ f) = _
    rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Λ[2, 2]),
      cospanConeProductIso_apex, lift_fst_assoc]
  · rw [squareSource, ← SSet.yonedaEquiv_comp, arrowSquare, Category.assoc,
      Category.assoc, tensorHom_snd]
    change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Λ[2, 2] ≫
      cospanConeProductIso.hom ≫ snd _ _ ≫ g) = _
    rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Λ[2, 2]),
      cospanConeProductIso_apex, lift_snd_assoc]

private theorem exists_terminalArrow_from {X : SSet.{u}} (hX : admitsFiniteLimits X) (x : X _⦋0⦌) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ X, arrowSource f = x ∧ IsFinal X (arrowTarget f) := by
  obtain ⟨t, ht⟩ := exists_final_of_admits hX
  obtain ⟨e, he₀, he₁⟩ := ht.exists_hom x
  let f := SSet.yonedaEquiv.symm e
  refine ⟨f, ?_, ?_⟩
  · simpa only [arrowSource, f, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      using he₀
  · simpa only [arrowTarget, f, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, he₁]
      using ht

/-- The literal right Kan condition is equivalent to the given square
being a pullback for every pair of terminal arrows. -/
theorem isRightKanExtension_iff_terminalArrowPullbacks
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hC : admitsFiniteLimits C) (hD : admitsFiniteLimits D) (F : C ⊗ D ⟶ E) :
    isRightKanExtension F ↔
      ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D),
        IsFinal C (arrowTarget f) → IsFinal D (arrowTarget g) → IsLimitDiagram (arrowSquare f g ≫ F) := by
  constructor
  · intro h f g hf hg
    exact (isLimitDiagram_axisCommaCone_iff_of_cornerCoinitial F f g hf hg
      (cornerToComma_isLeftCofinal f g hf hg)).1 (h (squareSource f g))
  · intro h x
    obtain ⟨f, hf₀, hf₁⟩ := exists_terminalArrow_from hC ((fst C D).app (op ⦋0⦌) x)
    obtain ⟨g, hg₀, hg₁⟩ := exists_terminalArrow_from hD ((snd C D).app (op ⦋0⦌) x)
    have he : squareSource f g = x :=
      Prod.ext ((squareSource_projections f g).1.trans hf₀)
        ((squareSource_projections f g).2.trans hg₀)
    rw [← he]
    exact (isLimitDiagram_axisCommaCone_iff_of_cornerCoinitial F f g hf₁ hg₁
      (cornerToComma_isLeftCofinal f g hf₁ hg₁)).2 (h f g hf₁ hg₁)

private abbrev rightConeBase (K : SSet.{u}) :=
  simplicialJoinInl K (Δ[0] : SSet.{u})

private abbrev rightConeApex (K : SSet.{u}) :=
  simplicialJoinInr K (Δ[0] : SSet.{u})

private abbrev joinMap {A B X Y : SSet.{u}} (f : A ⟶ X) (g : B ⟶ Y) :
    simplicialJoin A B ⟶ simplicialJoin X Y :=
  LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ g)

set_option backward.isDefEq.respectTransparency false in
private theorem terminalCone_restrict_trivial {K X : SSet.{u}}
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X)
    (h : IsFinal X (SSet.yonedaEquiv (rightConeApex K ≫ q))) :
    trivialKanFibrations (simplicialOvercategoryRestrict (p := q) (rightConeBase K) rfl) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B m hm
  let : Mono m := hm
  refine ⟨fun {a b} sq ↦ ?_⟩
  let p := rightConeBase K ≫ q
  let a' := (simplicialOvercategoryHomEquiv q A a).val
  let b' := (simplicialOvercategoryHomEquiv p B b).val
  let s := LeanFormalizations.Quasicategories.simplicialJoinAssociator A K (Δ[0] : SSet.{u})
  let t := LeanFormalizations.Quasicategories.simplicialJoinAssociator B K (Δ[0] : SSet.{u})
  let j := joinMap m (𝟙 K)
  have hmono : Mono j :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono m (𝟙 K)
  have hcompat : joinMap (𝟙 A) (rightConeBase K) ≫ a' = j ≫ b' := by
    have he := congrArg (fun f ↦ (simplicialOvercategoryHomEquiv p A f).val) sq.w
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality] at he
    exact he
  have hbase : rightConeBase (simplicialJoin A K) ≫ s.hom ≫ a' = j ≫ b' := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a') (LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator
        A K (Δ[0] : SSet.{u}))).trans hcompat)
  have ha' : simplicialJoinInr A (simplicialJoin K Δ[0]) ≫ a' = q :=
    (simplicialOvercategoryHomEquiv q A a).property
  have hpoint : rightConeApex (simplicialJoin A K) ≫ s.hom ≫ a' =
      SSet.const (SSet.yonedaEquiv (rightConeApex K ≫ q)) := by
    rw [← Category.assoc]
    have hs : rightConeApex (simplicialJoin A K) ≫ s.hom =
        rightConeApex K ≫ simplicialJoinInr A (simplicialJoin K Δ[0]) := by
      have hn := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
        (LeanFormalizations.Quasicategories.simplicialJoinInr A K) (𝟙 (Δ[0] : SSet.{u}))
      rw [Category.id_comp] at hn
      exact (congrArg (· ≫ s.hom) hn.symm).trans
        ((Category.assoc _ _ _).trans
          (congrArg (rightConeApex K ≫ ·)
            (LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator A K Δ[0])))
    rw [hs, Category.assoc, ha', ← vertexMap_eq_const]
  obtain ⟨L, hLbase, _, hLleft⟩ :=
    LeanFormalizations.Quasicategories.exists_extend_rightCone_at_isFinal j b' h
      (s.hom ≫ a') hbase hpoint
  let L' := t.inv ≫ L
  have hleft : joinMap m (𝟙 (simplicialJoin K (Δ[0] : SSet.{u}))) ≫ L' = a' := by
    apply (cancel_epi s.hom).1
    have hn := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality
      m (𝟙 K) (𝟙 (Δ[0] : SSet.{u}))
    rw [← prod_id, CategoryTheory.Functor.map_id] at hn
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ L') hn.symm).trans
        (by simpa only [L', t, j, Category.assoc, Iso.hom_inv_id_assoc] using hLleft))
  have hfixed : simplicialJoinInr B (simplicialJoin K Δ[0]) ≫ L' = q := by
    have hn := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality m
      (𝟙 (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u})))
    rw [Category.id_comp] at hn
    exact (congrArg (· ≫ L') hn.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (simplicialJoinInr A (simplicialJoin K Δ[0]) ≫ ·)
        hleft).trans ha'))
  have hright : joinMap (𝟙 B) (rightConeBase K) ≫ L' = b' := by
    exact (congrArg (· ≫ L')
      (LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator B K (Δ[0] : SSet.{u})).symm).trans
        (by
          change _ ≫ t.hom ≫ t.inv ≫ L = b'
          rw [Iso.hom_inv_id_assoc]
          exact hLbase)
  let L'' := (simplicialOvercategoryHomEquiv q B).symm ⟨L', hfixed⟩
  refine ⟨⟨L'', ?_, ?_⟩⟩
  · apply (simplicialOvercategoryHomEquiv q A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [L'']
    rw [Equiv.apply_symm_apply]
    exact hleft
  · apply (simplicialOvercategoryHomEquiv p B).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict]
    dsimp only [L'']
    rw [Equiv.apply_symm_apply]
    exact hright

private abbrev pairShape : SSet.{u} := (Δ[0] : SSet.{u}) ⨿ Δ[0]

private abbrev pairJoinLeg (a : (Δ[0] : SSet.{u}) ⟶ pairShape) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin pairShape Δ[0] :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    joinMap a (𝟙 (Δ[0] : SSet.{u}))

private theorem inr_stdPoint_chart :
    stdSimplex.{u}.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      stdSimplex.δ (0 : Fin 2) := by
  apply congrArg stdSimplex.map
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  fin_cases i
  rfl

private theorem inl_stdPoint_chart :
    stdSimplex.{u}.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
      stdSimplex.δ (1 : Fin 2) := by
  apply congrArg stdSimplex.map
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  fin_cases i
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isPushout_pairJoin :
    IsPushout (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (0 : Fin 2))
      (pairJoinLeg (coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape))
      (pairJoinLeg coprod.inr) := by
  let P := (Δ[0] : SSet.{u})
  let ε : Limits.IsInitial (emptyShape : SSet.{u}) := SSet.Subcomplex.isInitialBot
  let G := simplicialJoinFixedRight P
  let := simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan P
  let h := (IsPushout.of_is_coproduct' (coprodIsCoprod P P) ε).map G
  let e₀ := (simplicialJoinLeftUnitIso ε P).symm
  let e₁ := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have he : G.map (ε.to P) ≫ e₁.hom = e₀.hom ≫ stdSimplex.δ (0 : Fin 2) := by
    apply (cancel_epi (simplicialJoinLeftUnitIso ε P).hom).1
    dsimp only [e₀]
    rw [Iso.symm_hom, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, simplicialJoinLeftUnitIso_hom]
    change (simplicialJoinInr emptyShape P ≫ joinMap (ε.to P) (𝟙 P)) ≫ e₁.hom =
      stdSimplex.δ (0 : Fin 2)
    have hn := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
      (ε.to P) (𝟙 P)
    rw [Category.id_comp] at hn
    exact (congrArg (· ≫ e₁.hom) hn).trans (by
      rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      exact inr_stdPoint_chart)
  exact h.of_iso e₀ e₁ e₁ (Iso.refl _) he he
    (by change G.map _ ≫ 𝟙 _ = e₁.hom ≫ e₁.inv ≫ _; simp only [Iso.hom_inv_id_assoc, Category.comp_id]; rfl)
    (by change G.map _ ≫ 𝟙 _ = e₁.hom ≫ e₁.inv ≫ _; simp only [Iso.hom_inv_id_assoc, Category.comp_id]; rfl)

private def pairRightConeIso :
    simplicialJoin pairShape (Δ[0] : SSet.{u}) ≅ (Λ[2, 2] : SSet.{u}) :=
  isPushout_pairJoin.isoIsPushout _ _ SSet.horn₂₂.isPushout

set_option backward.isDefEq.respectTransparency false in
private theorem pairJoinLeg_source (a : (Δ[0] : SSet.{u}) ⟶ pairShape.{u}) :
    stdSimplex.δ (1 : Fin 2) ≫ pairJoinLeg a = a ≫ rightConeBase pairShape := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have he : stdSimplex.δ (1 : Fin 2) ≫ e.inv = simplicialJoinInl Δ[0] Δ[0] := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc
      _ = stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := inl_stdPoint_chart.symm
      _ = _ := (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).symm
  change stdSimplex.δ (1 : Fin 2) ≫ e.inv ≫ joinMap a (𝟙 (Δ[0] : SSet.{u})) = _
  rw [← Category.assoc, he]
  exact LeanFormalizations.Quasicategories.simplicialJoinInl_naturality a (𝟙 (Δ[0] : SSet.{u}))

set_option backward.isDefEq.respectTransparency false in
private theorem pairJoinLeg_target (a : (Δ[0] : SSet.{u}) ⟶ pairShape.{u}) :
    stdSimplex.δ (0 : Fin 2) ≫ pairJoinLeg a = rightConeApex pairShape := by
  let e := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have he : stdSimplex.δ (0 : Fin 2) ≫ e.inv = simplicialJoinInr Δ[0] Δ[0] := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc
      _ = stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := inr_stdPoint_chart.symm
      _ = _ := (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).symm
  change stdSimplex.δ (0 : Fin 2) ≫ e.inv ≫ joinMap a (𝟙 (Δ[0] : SSet.{u})) = _
  rw [← Category.assoc, he]
  exact (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality a
    (𝟙 (Δ[0] : SSet.{u}))).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
private theorem pairRightConeIso_base :
    rightConeBase pairShape.{u} ≫ pairRightConeIso.{u}.hom = productBase := by
  apply coprod.hom_ext
  · rw [← Category.assoc, ← pairJoinLeg_source, Category.assoc, pairRightConeIso,
      isPushout_pairJoin.inl_isoIsPushout_hom, productBase, coprod.inl_desc]
  · rw [← Category.assoc, ← pairJoinLeg_source, Category.assoc, pairRightConeIso,
      isPushout_pairJoin.inr_isoIsPushout_hom, productBase, coprod.inr_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem pairRightConeIso_apex :
    rightConeApex pairShape.{u} ≫ pairRightConeIso.{u}.hom = hornTop := by
  rw [← pairJoinLeg_target (coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape), Category.assoc,
    pairRightConeIso, isPushout_pairJoin.inl_isoIsPushout_hom]

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_terminalRightCone_restrict {K X : SSet.{u}}
    (c : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K Δ[0]) ⟶ X)
    (h : IsFinal X (SSet.yonedaEquiv (rightConeApex K ≫ simplicialJoinInr Δ[0] _ ≫ c))) :
    IsLimitDiagram c ↔ IsLimitDiagram (joinPointMap (rightConeBase K) ≫ c) := by
  let q := simplicialJoinInr Δ[0] _ ≫ c
  let a := (simplicialOvercategoryVertexEquiv q).symm ⟨c, rfl⟩
  let r := simplicialOvercategoryRestrict (p := q) (rightConeBase K) rfl
  have hr : trivialKanFibrations r := terminalCone_restrict_trivial q h
  have hF := Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations r hr a
  change IsLimitDiagram c ↔
    IsInfinityLimit (rightConeBase K ≫ q) (r.app (op ⦋0⦌) a) at hF
  rw [isInfinityLimit_iff_isLimitDiagram] at hF
  have he :
      (simplicialOvercategoryVertexEquiv (rightConeBase K ≫ q) (r.app (op ⦋0⦌) a)).val =
        joinPointMap (rightConeBase K) ≫ c := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      show r = simplicialOvercategoryRestrict (rightConeBase K) rfl from rfl,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
    simp only [a, Equiv.apply_symm_apply]
    rfl
  exact hF.trans (Iff.of_eq (congrArg IsLimitDiagram he))

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_corner_iff_product {X : SSet.{u}} [X.Quasicategory]
    (c : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X)
    (h : IsFinal X (SSet.yonedaEquiv (hornTop ≫ simplicialJoinInr Δ[0] _ ≫ c))) :
    IsLimitDiagram c ↔ IsLimitDiagram (joinPointMap productBase ≫ c) := by
  let e := pairRightConeIso.{u}
  have htarget : IsFinal X (SSet.yonedaEquiv (rightConeApex pairShape ≫
      simplicialJoinInr Δ[0] _ ≫ joinPointMap e.hom ≫ c)) := by
    have hn : simplicialJoinInr Δ[0] _ ≫ joinPointMap e.hom =
        e.hom ≫ simplicialJoinInr Δ[0] _ :=
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) e.hom
    rw [← Category.assoc (simplicialJoinInr Δ[0] _), hn, Category.assoc,
      ← Category.assoc (rightConeApex pairShape)]
    rwa [show rightConeApex pairShape ≫ e.hom = hornTop from pairRightConeIso_apex]
  have h₁ := isLimitDiagram_restrict_iff e.hom (isLeftCofinal_of_isIso e.hom) c
  have h₂ := isLimitDiagram_terminalRightCone_restrict (joinPointMap e.hom ≫ c) htarget
  have he : joinPointMap (rightConeBase pairShape) ≫ joinPointMap e.hom ≫ c =
      joinPointMap productBase ≫ c := by
    rw [← Category.assoc, joinPointMap, joinPointMap, joinPointMap,
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
    exact congrArg (fun g ↦ joinPointMap g ≫ c) pairRightConeIso_base
  exact h₁.trans (h₂.trans (Iff.of_eq (congrArg IsLimitDiagram he)))

private theorem isLimitDiagram_constPoint {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    IsLimitDiagram (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X) := by
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let c : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ X := SSet.const x
  let a := (simplicialOvercategoryVertexEquiv p).symm ⟨c, SSet.comp_const _ _⟩
  have ha : (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) a =
      LeanFormalizations.Quasicategories.pointOvercategoryIdentity x := by
    apply Under.UnderMorphism.ext
    rw [LeanFormalizations.Quasicategories.pointOvercategoryIdentity_right]
    let v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm a
    let m := v ≫ (simplicialOvercategoryIsoShared p).hom
    let e := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
      (Δ[0] : SSet.{u})).homEquiv (Δ[0] : SSet.{u}) (Under.mk p)
    let t := e.symm m
    have hmt : e t = m := e.apply_symm_apply m
    have hm : (e t).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
        (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) a :=
      (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ _ ↦
        z.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) hmt).trans
        (congrArg ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌))
          (SSet.yonedaEquiv_symm_app_id a))
    rw [← hm, LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_app_right,
      Equiv.symm_apply_apply, ← prod_id, CategoryTheory.Functor.map_id]
    change (𝟙 _ ≫ t.right) = _
    rw [Category.id_comp]
    rw [show t.right = (simplicialOvercategoryHomEquiv p Δ[0] v).val from
      simplicialOvercategoryIsoShared_homEquiv p v,
      show v = SSet.yonedaEquiv.symm a from rfl, ← simplicialOvercategoryVertexEquiv_apply_val]
    simp only [a, c, Equiv.apply_symm_apply]
    rfl
  have h : IsInfinityLimit p a := (isInfinityLimit_iff_isLimitCone p a).2
    (ha.symm ▸ LeanFormalizations.Quasicategories.isFinal_pointOvercategoryIdentity x)
  simpa only [isInfinityLimit_iff_isLimitDiagram, a, c, Equiv.apply_symm_apply] using h

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_pair_of_const_and_final {X : SSet.{u}} [X.Quasicategory]
    (c : simplicialJoin (Δ[0] : SSet.{u}) pairShape ⟶ X)
    {i j : (Δ[0] : SSet.{u}) ⟶ pairShape}
    (hij : IsPushout ((SSet.Subcomplex.isInitialBot : Limits.IsInitial (emptyShape : SSet.{u})).to Δ[0])
      ((SSet.Subcomplex.isInitialBot : Limits.IsInitial (emptyShape : SSet.{u})).to Δ[0]) i j)
    (x : X _⦋0⦌) (hi : joinPointMap i ≫ c = SSet.const x)
    (hj : IsFinal X (SSet.yonedaEquiv (j ≫ simplicialJoinInr Δ[0] pairShape ≫ c))) :
    IsLimitDiagram c := by
  let p := simplicialJoinInr Δ[0] pairShape ≫ c
  let ε : Limits.IsInitial (emptyShape : SSet.{u}) := SSet.Subcomplex.isInitialBot
  let u := ε.to (Δ[0] : SSet.{u})
  let e := ε.to X
  have he (k : (Δ[0] : SSet.{u}) ⟶ pairShape) : u ≫ k ≫ p = e := ε.hom_ext _ _
  let r := simplicialOvercategoryRestrict (p := p) i rfl
  let s := simplicialOvercategoryRestrict (p := j ≫ p) u (he j)
  have hProjection :
      trivialKanFibrations (simplicialOvercategoryProjection (j ≫ p)) := by
    rw [vertexMap_eq_const (j ≫ p)]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hj
  let := isIso_overProjection_of_empty ε e
  have hS : trivialKanFibrations s := by
    have hs : s ≫ simplicialOvercategoryProjection e = simplicialOvercategoryProjection (j ≫ p) :=
      simplicialOvercategoryRestrict_projection u (he j)
    exact (trivialKanFibrations.cancel_right_of_respectsIso _ _).1 (hs.symm ▸ hProjection)
  have hPb := isPullback_simplicialOvercategoryRestrict_of_isPushout hij
    (p := p) (pB := i ≫ p) (pD := j ≫ p) (pA := e) rfl rfl (he i) (he j)
  have hr : trivialKanFibrations r := trivialKanFibrations.of_isPullback hPb.flip hS
  let a := (simplicialOvercategoryVertexEquiv p).symm ⟨c, rfl⟩
  apply (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations r hr a).2
  change IsInfinityLimit (i ≫ p) (r.app (op ⦋0⦌) a)
  rw [isInfinityLimit_iff_isLimitDiagram, simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, show r = simplicialOvercategoryRestrict i rfl from rfl,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val]
  simp only [a, Equiv.apply_symm_apply]
  change IsLimitDiagram (joinPointMap i ≫ c)
  rw [hi]
  exact isLimitDiagram_constPoint x

set_option backward.isDefEq.respectTransparency false in
private theorem productCone_project (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) (k : (Δ[0] : SSet.{u}) ⟶ pairShape)
    (q : C ⊗ D ⟶ E) :
    joinPointMap k ≫ productCone q f g = joinPointMap (k ≫ productBase) ≫ arrowSquare f g ≫ q := by
  have he : joinPointMap k ≫ joinPointMap productBase = joinPointMap (k ≫ productBase) := by
    simp only [joinPointMap, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ arrowSquare f g ≫ q) he)

/-- The leg from the cone apex to the first vertex of the two-point base. -/
def firstProductLeg :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] ⨿ Δ[0]) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ joinPointMap coprod.inl

/-- The leg from the cone apex to the second vertex of the two-point base. -/
def secondProductLeg :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] ⨿ Δ[0]) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ joinPointMap coprod.inr

@[reassoc]
private theorem leftLeg_snd :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 0 ≫ snd _ _ = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

@[reassoc]
private theorem rightLeg_fst :
    stdSimplex.δ (2 : Fin 3) ≫ squareTriangle.{u} 1 ≫ fst _ _ = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply DFunLike.ext
  intro i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The two actual legs of the product cone hold one original source fixed
while traversing the supplied arrow in the other factor. -/
theorem productCone_legs (F : C ⊗ D ⟶ E) (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) :
    firstProductLeg ≫ productCone F f g = lift (SSet.const (arrowSource f)) g ≫ F ∧
      secondProductLeg ≫ productCone F f g = lift f (SSet.const (arrowSource g)) ≫ F := by
  constructor
  · rw [firstProductLeg, Category.assoc, productCone_project, productBase, coprod.inl_desc]
    have h : (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        joinPointMap hornLeft ≫ cospanConeProductIso.hom =
      stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 0 := by
      rw [joinPointMap_hornLeft_chart, Iso.inv_hom_id_assoc]
    change ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      joinPointMap hornLeft ≫ cospanConeProductIso.hom) ≫ (f ⊗ₘ g) ≫ F = _
    rw [h, ← Category.assoc]
    apply congrArg (· ≫ F)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, tensorHom_fst, leftLeg_fst_assoc,
        SSet.const_comp, lift_fst, arrowSource, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const]
    · rw [Category.assoc, Category.assoc, tensorHom_snd, leftLeg_snd_assoc, lift_snd]
  · rw [secondProductLeg, Category.assoc, productCone_project, productBase, coprod.inr_desc]
    have h : (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
        joinPointMap hornRight ≫ cospanConeProductIso.hom =
      stdSimplex.δ (2 : Fin 3) ≫ squareTriangle 1 := by
      rw [joinPointMap_hornRight_chart, Iso.inv_hom_id_assoc]
    change ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
      joinPointMap hornRight ≫ cospanConeProductIso.hom) ≫ (f ⊗ₘ g) ≫ F = _
    rw [h, ← Category.assoc]
    apply congrArg (· ≫ F)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, tensorHom_fst, rightLeg_fst_assoc, lift_fst]
    · rw [Category.assoc, Category.assoc, tensorHom_snd, rightLeg_snd_assoc,
        SSet.const_comp, lift_snd, arrowSource, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private theorem productCone_first_identity (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) :
    joinPointMap (coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫ productCone (fst C D) f g =
      SSet.const (arrowSource f) := by
  rw [productCone_project, productBase, coprod.inl_desc]
  change joinPointMap hornLeft ≫ arrowSquare f g ≫ fst C D = _
  simp only [arrowSquare, Category.assoc, tensorHom_fst]
  rw [← Category.assoc (joinPointMap hornLeft), joinPointMap_hornLeft_chart]
  simp only [Category.assoc, leftLeg_fst_assoc, SSet.const_comp, SSet.comp_const]
  rw [arrowSource, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem productCone_second_identity (f : (Δ[1] : SSet.{u}) ⟶ C)
    (g : (Δ[1] : SSet.{u}) ⟶ D) :
    joinPointMap (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫ productCone (snd C D) f g =
      SSet.const (arrowSource g) := by
  rw [productCone_project, productBase, coprod.inr_desc]
  change joinPointMap hornRight ≫ arrowSquare f g ≫ snd C D = _
  simp only [arrowSquare, Category.assoc, tensorHom_snd]
  rw [← Category.assoc (joinPointMap hornRight), joinPointMap_hornRight_chart]
  simp only [Category.assoc, rightLeg_snd_assoc, SSet.const_comp, SSet.comp_const]
  rw [arrowSource, SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem productCone_base_fst (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    SSet.yonedaEquiv ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫ simplicialJoinInr Δ[0] pairShape ≫ productCone (fst C D) f g) =
      arrowTarget f := by
  simp only [productCone, ← Category.assoc coprod.inr]
  have h : simplicialJoinInr Δ[0] pairShape ≫ joinPointMap productBase =
      productBase ≫ simplicialJoinInr Δ[0] Λ[2, 2] :=
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) productBase
  rw [Category.assoc coprod.inr, ← Category.assoc (simplicialJoinInr Δ[0] pairShape), h,
    ← Category.assoc coprod.inr, ← Category.assoc coprod.inr, productBase, coprod.inr_desc]
  change SSet.yonedaEquiv (hornRight ≫ simplicialJoinInr Δ[0] Λ[2, 2] ≫ arrowSquare f g ≫ fst C D) = _
  simp only [← Category.assoc hornRight, arrowSquare, Category.assoc]
  change SSet.yonedaEquiv (hornRight ≫
    LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫
      cospanConeProductIso.hom ≫ (f ⊗ₘ g) ≫ fst C D) = _
  rw [productSquareCospan_eq_assoc, tensorHom_fst]
  simp only [hornRight, Category.assoc]
  rw [← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second, lift_fst_assoc,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.comp_const, arrowTarget, stdSimplex.δ_zero_eq_const]

set_option backward.isDefEq.respectTransparency false in
private theorem productCone_base_snd (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    SSet.yonedaEquiv ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫ simplicialJoinInr Δ[0] pairShape ≫ productCone (snd C D) f g) =
      arrowTarget g := by
  simp only [productCone, ← Category.assoc coprod.inl]
  have h : simplicialJoinInr Δ[0] pairShape ≫ joinPointMap productBase =
      productBase ≫ simplicialJoinInr Δ[0] Λ[2, 2] :=
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) productBase
  rw [Category.assoc coprod.inl, ← Category.assoc (simplicialJoinInr Δ[0] pairShape), h,
    ← Category.assoc coprod.inl, ← Category.assoc coprod.inl, productBase, coprod.inl_desc]
  change SSet.yonedaEquiv (hornLeft ≫ simplicialJoinInr Δ[0] Λ[2, 2] ≫ arrowSquare f g ≫ snd C D) = _
  simp only [← Category.assoc hornLeft, arrowSquare, Category.assoc]
  change SSet.yonedaEquiv (hornLeft ≫
    LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Λ[2, 2] ≫
      cospanConeProductIso.hom ≫ (f ⊗ₘ g) ≫ snd C D) = _
  rw [productSquareCospan_eq_assoc, tensorHom_snd]
  simp only [hornLeft, Category.assoc]
  rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first, SSet.ι₁_snd_assoc,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)), SSet.comp_const, arrowTarget, stdSimplex.δ_zero_eq_const]

/-- A pair of terminal arrows yields the actual product cone in the product quasicategory. -/
theorem terminalArrowProduct_in_source [C.Quasicategory] [D.Quasicategory]
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D)
    (hf : IsFinal C (arrowTarget f)) (hg : IsFinal D (arrowTarget g)) :
    IsLimitDiagram (productCone (𝟙 (C ⊗ D)) f g) := by
  let ε : Limits.IsInitial (emptyShape : SSet.{u}) := SSet.Subcomplex.isInitialBot
  have hP := IsPushout.of_is_coproduct' (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0]) ε
  apply (isLimitDiagram_tensor_iff _).2
  constructor
  · change IsLimitDiagram (productCone (fst C D) f g)
    apply isLimitDiagram_pair_of_const_and_final _ hP (arrowSource f) (productCone_first_identity f g)
    rwa [productCone_base_fst]
  · change IsLimitDiagram (productCone (snd C D) f g)
    apply isLimitDiagram_pair_of_const_and_final _ hP.flip (arrowSource g) (productCone_second_identity f g)
    rwa [productCone_base_snd]

/-- Left exactness on both of the full final-object axes. -/
abbrev axesPreserveFiniteLimits (F : C ⊗ D ⟶ E) : Prop :=
  preservesFiniteLimits ((firstAxis C D).ι ≫ F) ∧
    preservesFiniteLimits ((secondAxis C D).ι ≫ F)

private theorem isFinal_topSubcomplex_of_isFinal {X : SSet.{u}}
    (x : ((⊤ : X.Subcomplex) : SSet.{u}) _⦋0⦌) (h : IsFinal X x.val) :
    IsFinal ((⊤ : X.Subcomplex) : SSet.{u}) x := by
  let e := SSet.Subcomplex.topIso X
  have h' := h.map_iso e.symm
  change IsFinal _ (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) at h'
  rwa [Iso.hom_inv_id_app_apply] at h'

private theorem isFinal_firstAxis_of_final_snd
    (x : (firstAxis C D : SSet.{u}) _⦋0⦌)
    (h : IsFinal D ((snd C D).app (op ⦋0⦌) x.val)) : IsFinal (firstAxis C D : SSet.{u}) x := by
  have hA : firstAxis C D = subcomplexTensor (fullSubcategory C (stronglyFinal C)) ⊤ := by
    simp only [subcomplexTensor, top_preimage, inf_top_eq]
  let e := SSet.Subcomplex.eqToIso hA ≪≫
    subcomplexTensorIso (fullSubcategory C (stronglyFinal C)) (⊤ : D.Subcomplex)
  let y := e.hom.app (op ⦋0⦌) x
  have hy : IsFinal _ y := (isFinal_tensor_iff y).2
    ⟨final_fullSubcategory_of_final _ (fun v hv ↦ (stronglyFinal_iff_isFinal
      (SSet.HomotopyCategory.mk v)).1 hv) _, isFinal_topSubcomplex_of_isFinal _ h⟩
  have hy' := hy.map_iso e.symm
  change IsFinal _ ((e.hom ≫ e.inv).app (op ⦋0⦌) x) at hy'
  simpa only [e.hom_inv_id, NatTrans.id_app, id_apply] using hy'

private abbrev squareTerminal (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    (C ⊗ D) _⦋0⦌ := SSet.yonedaEquiv (hornTop ≫ cornerDiagram f g)

private theorem squareTerminal_projections (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D) :
    (fst C D).app (op ⦋0⦌) (squareTerminal f g) = arrowTarget f ∧
      (snd C D).app (op ⦋0⦌) (squareTerminal f g) = arrowTarget g := by
  constructor
  · simp only [squareTerminal, ← SSet.yonedaEquiv_comp, arrowTarget, cornerDiagram, hornTop,
      Category.assoc, tensorHom_fst]
    rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first, SSet.ι₁_fst_assoc]
  · simp only [squareTerminal, ← SSet.yonedaEquiv_comp, arrowTarget, cornerDiagram, hornTop,
      Category.assoc, tensorHom_snd]
    rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first,
      SSet.ι₁_snd_assoc, stdSimplex.δ_zero_eq_const, ← Category.assoc, SSet.comp_const]

private theorem terminalVertex_of_axesPreserveFiniteLimits
    {F : C ⊗ D ⟶ E} (h : axesPreserveFiniteLimits F)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D)
    (hf : IsFinal C (arrowTarget f)) (hg : IsFinal D (arrowTarget g)) :
    IsFinal E (F.app (op ⦋0⦌) (squareTerminal f g)) := by
  let x := squareTerminal f g
  have h₁ : x ∈ (firstAxis C D).obj (op ⦋0⦌) := by
    change (fst C D).app (op ⦋0⦌) x ∈ (fullSubcategory C (stronglyFinal C)).obj (op ⦋0⦌)
    rw [(squareTerminal_projections f g).1, mem_fullSubcategory_obj_zero]
    exact (stronglyFinal_iff_isFinal (SSet.HomotopyCategory.mk (arrowTarget f))).2 hf
  let x' : (firstAxis C D : SSet.{u}) _⦋0⦌ := ⟨x, h₁⟩
  have hF : IsFinal (firstAxis C D : SSet.{u}) x' :=
    isFinal_firstAxis_of_final_snd x' ((squareTerminal_projections f g).2.symm ▸ hg)
  exact isFinal_map_of_preserves h.1 hF

/-- The supplied terminal arrows exhibit the given source value as a product. -/
abbrev terminalArrowProducts (F : C ⊗ D ⟶ E) : Prop :=
  ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D),
    IsFinal C (arrowTarget f) → IsFinal D (arrowTarget g) → IsLimitDiagram (productCone F f g)

set_option backward.isDefEq.respectTransparency false in
/-- With left exactness on the full axes, the product test is equivalent to
the right Kan extension test on their literal union. -/
theorem terminalArrowProducts_iff_isRightKanExtension
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hC : admitsFiniteLimits C) (hD : admitsFiniteLimits D)
    {F : C ⊗ D ⟶ E} (h : axesPreserveFiniteLimits F) :
    terminalArrowProducts F ↔ isRightKanExtension F := by
  rw [isRightKanExtension_iff_terminalArrowPullbacks hC hD F]
  apply forall_congr' fun f ↦ forall_congr' fun g ↦ ?_
  have h' (hf : IsFinal C (arrowTarget f)) (hg : IsFinal D (arrowTarget g)) :
      IsLimitDiagram (arrowSquare f g ≫ F) ↔ IsLimitDiagram (productCone F f g) := by
    apply isLimitDiagram_corner_iff_product
    have he : hornTop ≫ simplicialJoinInr Δ[0] Λ[2, 2] ≫ (arrowSquare f g ≫ F) =
        (hornTop ≫ cornerDiagram f g) ≫ F := by
      simp only [arrowSquare, cornerDiagram, Category.assoc]
      rfl
    rw [he, SSet.yonedaEquiv_comp]
    exact terminalVertex_of_axesPreserveFiniteLimits h f g hf hg
  exact ⟨fun hp hf hg ↦ (h' hf hg).2 (hp hf hg), fun hp hf hg ↦ (h' hf hg).1 (hp hf hg)⟩

section LimitPreservation

open LeanFormalizations.Quasicategories

private theorem terminal_rlp_of_iso {A B : SSet.{u}} (e : A ≅ B)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from B)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from A) := by
  have he : e.hom ≫ terminal.from B = terminal.from A := terminalIsTerminal.hom_ext _ _
  exact he ▸ (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
    (MorphismProperty.rlp_of_isIso _ _) h

private theorem sectionSpace_terminal_rlp_of_rlp {A X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (a : A ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from (sectionSpace p a)) := by
  have hp' : (MorphismProperty.monomorphisms SSet.{u}).rlp ((ihom A).map p) := by
    intro U V i hi
    let : Mono i := hi
    exact ((ihom.adjunction A).hasLiftingProperty_iff i p).1
      (hp (A ◁ i) ((tensorLeft A).map_mono i))
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  have h := (MorphismProperty.monomorphisms SSet.{u}).rlp.pullback_snd _
    (functionSpaceDiagramPoint a) hp'
  have h' := (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ e.hom h
    (MorphismProperty.rlp_of_isIso _ _)
  exact (terminalIsTerminal.hom_ext _ _ : _ ≫ e.hom = terminal.from (sectionSpace p a)) ▸ h'

private theorem allFinal_pullback_rlp {B X : SSet.{u}} [X.Quasicategory] (b : B ⟶ X) (y : X _⦋0⦌)
    (hb : ∀ v : B _⦋0⦌, IsFinal X (b.app (op ⦋0⦌) v)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ X)) b) := by
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ X)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations p).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers _
    (leftFibrations.pullback_snd p b hp)
  intro w
  let x := SSet.yonedaEquiv (w ≫ b)
  have hw : w ≫ b = SSet.const x :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  have hx : IsFinal X x := by simpa only [x, SSet.yonedaEquiv_comp] using hb (SSet.yonedaEquiv w)
  have h₁ := (IsPullback.of_hasPullback (pullback.snd p b) w).paste_horiz
    (IsPullback.of_hasPullback p b)
  let e : pullback (pullback.snd p b) w ≅ pullback p (SSet.const x : Δ[0] ⟶ X) :=
    h₁.isoPullback ≪≫ eqToIso (congrArg (fun (f : (Δ[0] : SSet.{u}) ⟶ X) ↦ pullback p f) hw)
  exact terminal_rlp_of_iso (e ≪≫ simplicialUndercategoryPointFiberIsoLeftMappingSpace y x)
    (leftMappingSpace_terminal_rlp_of_isFinal y x hx)

private theorem sectionSpace_terminal_rlp_of_allFinal {B X : SSet.{u}} [X.Quasicategory] (b : B ⟶ X) (y : X _⦋0⦌)
    (hb : ∀ v : B _⦋0⦌, IsFinal X (b.app (op ⦋0⦌) v)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (terminal.from (sectionSpace (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ X)) b)) := by
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ X)
  exact terminal_rlp_of_iso (asIso (sectionSpaceBaseChange p b (𝟙 _) b (Category.id_comp _)))
    (sectionSpace_terminal_rlp_of_rlp (allFinal_pullback_rlp b y hb) (𝟙 _))

private theorem isLimitDiagram_of_allFinal {K X : SSet.{u}} [X.Quasicategory]
    (c : HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)
    (hc : ∀ x, IsFinal X (c.app (op ⦋0⦌) x)) : IsLimitDiagram c := by
  apply (isLimitDiagram_iff_representableSectionRestriction c).2
  intro y
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ X)
  let j := simplicialLeftConeDiagram.app K
  let a := sectionSpaceRestriction j p c
  have hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hKanC : (sectionSpace p c).KanComplex := kanComplex_sectionSpace_left hp c
  have hKanK : (sectionSpace p (j ≫ c)).KanComplex := kanComplex_sectionSpace_left hp _
  have hC : trivialKanFibrations (terminal.from (sectionSpace p c)) :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ sectionSpace_terminal_rlp_of_allFinal c y hc
  have hK : trivialKanFibrations (terminal.from (sectionSpace p (j ≫ c))) :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸
      sectionSpace_terminal_rlp_of_allFinal (j ≫ c) y (fun x ↦ hc (j.app (op ⦋0⦌) x))
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hGeom : simplicialGeometricWeakEquivalences a := by
    apply simplicialGeometricWeakEquivalences.of_postcomp _ _
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations hK)
    have ha : a ≫ terminal.from (sectionSpace p (j ≫ c)) =
        terminal.from (sectionSpace p c) := terminalIsTerminal.hom_ext _ _
    rw [ha]
    exact simplicialGeometricWeakEquivalences_of_trivialKanFibrations hC
  change HasSimplicialHomotopyInverse a
  exact (@isIso_toKanHomotopyCategory_map_iff_of_kan _ _ hKanC hKanK a).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map a).1 hGeom)

private abbrev atLast {T : SSet.{u}} (v : T _⦋0⦌) (B : SSet.{u}) : B ⟶ B ⊗ T :=
  lift (𝟙 B) (SSet.const v)

private theorem geometric_iff_hasSimplicialHomotopyInverse {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    simplicialGeometricWeakEquivalences f ↔ HasSimplicialHomotopyInverse f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan f)

set_option backward.isDefEq.respectTransparency false in
private theorem op_map_atLast (B T : SSet.{u}) (v : T.op _⦋0⦌) :
    opFunctor.map (atLast (opObjEquiv v) B) = atLast v B.op := by
  apply CartesianMonoidalCategory.hom_ext (X := B.op) (Y := T.op)
  · rfl
  · change opFunctor.map (SSet.const (X := B) (opObjEquiv v)) = SSet.const v
    let t : B ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from B
    rw [← SSet.comp_const t (opObjEquiv v), CategoryTheory.Functor.map_comp,
      opFunctor_map_const_vertex, Equiv.symm_apply_apply, SSet.comp_const]
    exact SSet.comp_const _ _

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_restriction_whiskerRight {A B T X Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (hp : leftFibrations p) (b : B ⊗ T ⟶ Y)
    (h : ∀ v : T _⦋0⦌,
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p (atLast v B ≫ b))) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction (i ▷ T) p b) := by
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let i' := opFunctor.map i
  let p' := opFunctor.map p
  let b' : B.op ⊗ T.op ⟶ Y.op := opFunctor.map b
  have hp' : rightFibrations p' :=
    (isRightFibration_iff_rightFibrations _).1
      ((isLeftFibration_iff_op_isRightFibration p).1 ((isLeftFibration_iff_leftFibrations p).2 hp))
  refine (geometric_sectionSpaceRestriction_iff_op p b (i ▷ T)).2 ?_
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction (i' ▷ T.op) p' b')
  let : Mono i' := inferInstanceAs (Mono (opFunctor.map i))
  let : (sectionSpace p' b').KanComplex := kanComplex_sectionSpace_right hp' b'
  let : (sectionSpace p' ((i' ▷ T.op) ≫ b')).KanComplex := kanComplex_sectionSpace_right hp' _
  apply (geometric_iff_hasSimplicialHomotopyInverse _).2
  apply hasSimplicialHomotopyInverse_sectionSpaceRestriction_whiskerRight i' p' hp' b'
  intro v
  let w := SSet.yonedaEquiv v
  have hv : stdSimplex.isTerminalObj₀.from B.op ≫ v = SSet.const w := by
    rw [show v = SSet.const w from SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm,
      SSet.comp_const]
  rw [hv]
  let a := atLast w B.op ≫ b'
  let : (sectionSpace p' a).KanComplex := kanComplex_sectionSpace_right hp' a
  let : (sectionSpace p' (i' ≫ a)).KanComplex := kanComplex_sectionSpace_right hp' _
  apply (geometric_iff_hasSimplicialHomotopyInverse _).1
  have hw := (geometric_sectionSpaceRestriction_iff_op p _ i).1 (h (opObjEquiv w))
  rw [CategoryTheory.Functor.map_comp, op_map_atLast] at hw
  exact hw

private abbrev atFirst {T : SSet.{u}} (v : T _⦋0⦌) (B : SSet.{u}) : B ⟶ T ⊗ B :=
  lift (SSet.const v) (𝟙 B)

private abbrev geometricRestriction {A B X Y : SSet.{u}}
    (p : X ⟶ Y) (b : B ⟶ Y) (i : A ⟶ B) : Prop :=
  simplicialGeometricWeakEquivalences (sectionSpaceRestriction i p b)

private theorem geometricRestriction_isoSquare {A A' B B' X Y : SSet.{u}}
    (p : X ⟶ Y) (b : B ⟶ Y) (i : A ⟶ B) (i' : A' ⟶ B')
    (u : A' ≅ A) (v : B' ≅ B) (h : i' ≫ v.hom = u.hom ≫ i) :
    geometricRestriction p b i ↔ geometricRestriction p (v.hom ≫ b) i' := by
  let I := sectionSpaceDiagramIso p b v
  let J := sectionSpaceDiagramIso p (i ≫ b) u
  have he : i' ≫ v.hom ≫ b = u.hom ≫ i ≫ b := by rw [← Category.assoc, h, Category.assoc]
  let i₁ := sectionSpaceRestrictTo p i (rfl : i ≫ b = i ≫ b)
  let i₂ := sectionSpaceRestrictTo p i' he
  have hs : I.hom ≫ i₂ = i₁ ≫ J.hom :=
    sectionSpaceRestrictTo_comm p h rfl he rfl rfl
  change simplicialGeometricWeakEquivalences i₁ ↔
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction i' p (v.hom ≫ b))
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ J.hom, ← hs,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  dsimp only [i₂]
  rw [sectionSpaceRestrictTo_eq, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]

private theorem geometric_restriction_whiskerLeft {A B T X Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : X ⟶ Y) (hp : leftFibrations p) (b : T ⊗ B ⟶ Y)
    (h : ∀ v : T _⦋0⦌, geometricRestriction p (atFirst v B ≫ b) i) :
    geometricRestriction p b (T ◁ i) := by
  have hs : (i ▷ T) ≫ (β_ B T).hom = (β_ A T).hom ≫ (T ◁ i) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply (geometricRestriction_isoSquare p b (T ◁ i) (i ▷ T) (β_ A T) (β_ B T) hs).2
  apply geometric_restriction_whiskerRight i p hp
  intro v
  have he : atLast v B ≫ (β_ B T).hom = atFirst v B := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [atLast, atFirst]
  rw [← Category.assoc, he]
  exact h v

private abbrev lc (K : SSet.{u}) := HigherToposTheory.simplicialJoin (Δ[0] : SSet.{u}) K
private abbrev lcBase (K : SSet.{u}) := HigherToposTheory.simplicialJoinInr (Δ[0] : SSet.{u}) K
private abbrev lcApex (K : SSet.{u}) := HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u}) K

private theorem geometricRestriction_of_leftCofinal {B A X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) (b : B ⟶ Y) (i : A ⟶ B) (hi : IsLeftCofinal i) :
    geometricRestriction p b i := by
  let : (sectionSpace p b).KanComplex := kanComplex_sectionSpace_left hp b
  let : (sectionSpace p (i ≫ b)).KanComplex := kanComplex_sectionSpace_left hp _
  exact (geometric_iff_hasSimplicialHomotopyInverse _).2 (hi.hasSimplicialHomotopyInverse_restriction hp b)

private theorem geometricRestriction_of_limitDiagram {K E : SSet.{u}} [E.Quasicategory]
    (q : lc K ⟶ E) (h : IsLimitDiagram q) (z : E _⦋0⦌) :
    geometricRestriction (simplicialUndercategoryProjection (SSet.const z : Δ[0] ⟶ E)) q (lcBase K) := by
  let p := simplicialUndercategoryProjection (SSet.const z : Δ[0] ⟶ E)
  have hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let : (sectionSpace p q).KanComplex := kanComplex_sectionSpace_left hp q
  let : (sectionSpace p (lcBase K ≫ q)).KanComplex := kanComplex_sectionSpace_left hp _
  exact (geometric_iff_hasSimplicialHomotopyInverse _).2
    ((isLimitDiagram_iff_representableSectionRestriction q).1 h z)

private theorem isCofinal_atLast_apex (K T : SSet.{u}) :
    IsLeftCofinal (atLast (SSet.yonedaEquiv (lcApex K)) T) := by
  let a : (Δ[0] : SSet.{u}) ⟶ lc K := lcApex K
  let ea : T ≅ T ⊗ (Δ[0] : SSet.{u}) :=
    { hom := lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T)
      inv := fst _ _
      hom_inv_id := lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have he : ea.hom ≫ (T ◁ a) = atLast (SSet.yonedaEquiv a) T := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ea, atLast]
    · simp only [ea, atLast, Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
      rw [show a = SSet.const (SSet.yonedaEquiv a) from
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm, SSet.comp_const, SSet.yonedaEquiv_const]
  rw [← he]
  let : IsIso ea.hom := ea.isIso_hom
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  rw [CategoryTheory.Functor.map_comp]
  refine (isCofinal_of_isIso _).comp ?_
  change IsCofinal (T.op ◁ opFunctor.map a)
  apply IsCofinal.whiskerLeft
  exact (isLeftCofinal_iff_isCofinal_opFunctor _).1
    (isLeftCofinal_of_leftAnodyne (leftAnodyneExtensions_simplicialJoinInl_point K))

private theorem geometricRestrictionTo_iff {A B X Y : SSet.{u}} (p : X ⟶ Y)
    {b : B ⟶ Y} {a : A ⟶ Y} (i : A ⟶ B) (h : i ≫ b = a) :
    simplicialGeometricWeakEquivalences (sectionSpaceRestrictTo p i h) ↔
      geometricRestriction p b i := by
  subst a
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Given a coherent rectangle of cones, if its columns are limiting
everywhere and its rows at the two diagram axes are limiting, the row at
the column apex is also limiting. -/
private theorem isLimitDiagram_productRows {K L E : SSet.{u}} [E.Quasicategory]
    (H : lc K ⊗ lc L ⟶ E)
    (hcol : ∀ x : (lc K) _⦋0⦌, IsLimitDiagram (atFirst x (lc L) ≫ H))
    (hrow : ∀ y : L _⦋0⦌, IsLimitDiagram
      (atLast ((lcBase L).app (op ⦋0⦌) y) (lc K) ≫ H)) :
    IsLimitDiagram (atLast (SSet.yonedaEquiv (lcApex L)) (lc K) ≫ H) := by
  apply (isLimitDiagram_iff_representableSectionRestriction _).2
  intro z
  let p := simplicialUndercategoryProjection (SSet.const z : Δ[0] ⟶ E)
  have hp := (isLeftFibration_iff_leftFibrations p).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  let j := lcBase K
  let k := lcBase L
  let : Mono j := LeanFormalizations.Quasicategories.mono_inr _ _
  let : Mono k := LeanFormalizations.Quasicategories.mono_inr _ _
  let u := j ▷ lc L
  let u' := j ▷ L
  let v := lc K ◁ k
  let v' := K ◁ k
  let a := atLast (SSet.yonedaEquiv (lcApex L)) (lc K)
  let a' := atLast (SSet.yonedaEquiv (lcApex L)) K
  have hcomm : v' ≫ u = u' ≫ v := by
    exact (whisker_exchange j k).symm
  have hcomm' : j ≫ a = a' ≫ u := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [a, a', atLast, u, SSet.comp_const]
  have hv : geometricRestriction p H v := by
    apply geometric_restriction_whiskerLeft k p hp
    intro x
    exact geometricRestriction_of_limitDiagram _ (hcol x) z
  have hv' : geometricRestriction p (u ≫ H) v' := by
    apply geometric_restriction_whiskerLeft k p hp
    intro x
    have he : atFirst x (lc L) ≫ u = atFirst (j.app (op ⦋0⦌) x) (lc L) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [atFirst, u, SSet.const_comp]
    rw [← Category.assoc, he]
    exact geometricRestriction_of_limitDiagram _ (hcol _) z
  have hu' : geometricRestriction p (v ≫ H) u' := by
    apply geometric_restriction_whiskerRight j p hp
    intro y
    have he : atLast y (lc K) ≫ v = atLast (k.app (op ⦋0⦌) y) (lc K) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [atLast, v, SSet.const_comp]
    rw [← Category.assoc, he]
    exact geometricRestriction_of_limitDiagram _ (hrow y) z
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hu : geometricRestriction p H u := by
    let w := v' ≫ u ≫ H
    have h0 : u' ≫ v ≫ H = w := by rw [← Category.assoc, ← hcomm, Category.assoc]
    have hR := sectionSpaceRestrictTo_comm p hcomm
      (rfl : u ≫ H = u ≫ H) (rfl : v' ≫ u ≫ H = w)
      (rfl : v ≫ H = v ≫ H) h0
    apply (geometricRestrictionTo_iff p u (rfl : u ≫ H = u ≫ H)).1
    apply simplicialGeometricWeakEquivalences.of_postcomp _ _
      ((geometricRestrictionTo_iff p v' rfl).2 hv')
    rw [hR]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((geometricRestrictionTo_iff p v rfl).2 hv) ((geometricRestrictionTo_iff p u' h0).2 hu')
  have ha : geometricRestriction p H a :=
    geometricRestriction_of_leftCofinal p hp H a (isCofinal_atLast_apex L (lc K))
  have ha' : geometricRestriction p (u ≫ H) a' :=
    geometricRestriction_of_leftCofinal p hp (u ≫ H) a' (isCofinal_atLast_apex L K)
  let w := j ≫ a ≫ H
  have h0 : a' ≫ u ≫ H = w := by rw [← Category.assoc, ← hcomm', Category.assoc]
  have hR := sectionSpaceRestrictTo_comm p hcomm'
    (rfl : a ≫ H = a ≫ H) (rfl : j ≫ a ≫ H = w) (rfl : u ≫ H = u ≫ H) h0
  let : (sectionSpace p (a ≫ H)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p w).KanComplex := kanComplex_sectionSpace_left hp _
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction j p (a ≫ H))
  apply (geometric_iff_hasSimplicialHomotopyInverse _).1
  apply (geometricRestrictionTo_iff p j (rfl : j ≫ a ≫ H = w)).1
  apply simplicialGeometricWeakEquivalences.of_precomp _ _
    ((geometricRestrictionTo_iff p a rfl).2 ha)
  rw [hR]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((geometricRestrictionTo_iff p u rfl).2 hu) ((geometricRestrictionTo_iff p a' h0).2 ha')


private def firstAxisIso (C D : SSet.{u}) :
    (firstAxis C D : SSet.{u}) ≅ (fullSubcategory C (stronglyFinal C) : SSet.{u}) ⊗ D :=
  SSet.Subcomplex.eqToIso (show firstAxis C D = subcomplexTensor (fullSubcategory C (stronglyFinal C)) ⊤ by
    simp only [subcomplexTensor, top_preimage, inf_top_eq]) ≪≫
  subcomplexTensorIso _ _ ≪≫ MonoidalCategory.tensorIso (Iso.refl _) (SSet.Subcomplex.topIso D)

private def secondAxisIso (C D : SSet.{u}) :
    (secondAxis C D : SSet.{u}) ≅ C ⊗ (fullSubcategory D (stronglyFinal D) : SSet.{u}) :=
  SSet.Subcomplex.eqToIso (show secondAxis C D = subcomplexTensor ⊤ (fullSubcategory D (stronglyFinal D)) by
    simp only [subcomplexTensor, top_preimage, top_inf_eq]) ≪≫
  subcomplexTensorIso _ _ ≪≫ MonoidalCategory.tensorIso (SSet.Subcomplex.topIso C) (Iso.refl _)

private theorem quasicategory_firstAxis [C.Quasicategory] [D.Quasicategory] :
    (firstAxis C D : SSet.{u}).Quasicategory := by
  let : (fullSubcategory C (stronglyFinal C) : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  exact SplitUniverseQuillen.quasicategory_of_iso (firstAxisIso C D)
    (quasicategory_tensor _ _)

private theorem quasicategory_secondAxis [C.Quasicategory] [D.Quasicategory] :
    (secondAxis C D : SSet.{u}).Quasicategory := by
  let : (fullSubcategory D (stronglyFinal D) : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  exact SplitUniverseQuillen.quasicategory_of_iso (secondAxisIso C D)
    (quasicategory_tensor _ _)

private theorem firstAxisIso_snd : (firstAxisIso C D).hom ≫ snd _ D =
    (firstAxis C D).ι ≫ snd C D := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private theorem secondAxisIso_fst : (secondAxisIso C D).hom ≫ fst C _ =
    (secondAxis C D).ι ≫ fst C D := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  rfl

private theorem firstAxis_ι_preserves [C.Quasicategory] [D.Quasicategory] :
    preservesFiniteLimits (firstAxis C D).ι := by
  let C₀ := (fullSubcategory C (stronglyFinal C) : SSet.{u})
  let : C₀.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  let : (C₀ ⊗ D).Quasicategory := quasicategory_tensor _ _
  let : (firstAxis C D : SSet.{u}).Quasicategory := quasicategory_firstAxis
  intro K _ c hc
  apply (isLimitDiagram_tensor_iff _).2
  constructor
  · apply isLimitDiagram_of_allFinal
    intro x
    let v := c.app (op ⦋0⦌) x
    have hm : (fst C D).app (op ⦋0⦌) v.val ∈ (fullSubcategory C (stronglyFinal C)).obj (op ⦋0⦌) :=
      v.property
    exact (stronglyFinal_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero _ _).1 hm)
  · have h := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (firstAxisIso C D).hom) c).2 hc
    have h' := (isLimitDiagram_tensor_iff _).1 h |>.2
    rwa [Category.assoc, firstAxisIso_snd, ← Category.assoc] at h'

private theorem secondAxis_ι_preserves [C.Quasicategory] [D.Quasicategory] :
    preservesFiniteLimits (secondAxis C D).ι := by
  let D₀ := (fullSubcategory D (stronglyFinal D) : SSet.{u})
  let : D₀.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  let : (C ⊗ D₀).Quasicategory := quasicategory_tensor _ _
  let : (secondAxis C D : SSet.{u}).Quasicategory := quasicategory_secondAxis
  intro K _ c hc
  apply (isLimitDiagram_tensor_iff _).2
  constructor
  · have h := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (secondAxisIso C D).hom) c).2 hc
    have h' := (isLimitDiagram_tensor_iff _).1 h |>.1
    rwa [Category.assoc, secondAxisIso_fst, ← Category.assoc] at h'
  · apply isLimitDiagram_of_allFinal
    intro x
    let v := c.app (op ⦋0⦌) x
    have hm : (snd C D).app (op ⦋0⦌) v.val ∈ (fullSubcategory D (stronglyFinal D)).obj (op ⦋0⦌) :=
      v.property
    exact (stronglyFinal_iff_isFinal _).1 ((mem_fullSubcategory_obj_zero _ _).1 hm)

private theorem preservesFiniteLimits_comp {A B X : SSet.{u}} {f : A ⟶ B} {g : B ⟶ X}
    (hf : preservesFiniteLimits f) (hg : preservesFiniteLimits g) :
    preservesFiniteLimits (f ≫ g) := by
  intro K _ c hc
  rw [← Category.assoc]
  exact hg K _ (hf K _ hc)

private theorem axesPreserveFiniteLimits_of_preserves [C.Quasicategory] [D.Quasicategory]
    {F : C ⊗ D ⟶ E} (h : preservesFiniteLimits F) : axesPreserveFiniteLimits F :=
  ⟨preservesFiniteLimits_comp firstAxis_ι_preserves h,
    preservesFiniteLimits_comp secondAxis_ι_preserves h⟩

private theorem terminalArrowProducts_of_preserves [C.Quasicategory] [D.Quasicategory]
    {F : C ⊗ D ⟶ E} (h : preservesFiniteLimits F) : terminalArrowProducts F := by
  intro f g hf hg
  have hP := h pairShape _ (terminalArrowProduct_in_source f g hf hg)
  have he : productCone (𝟙 (C ⊗ D)) f g ≫ F = productCone F f g := by
    change (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ productBase) ≫
      cospanConeProductIso.hom ≫ (f ⊗ₘ g) ≫ 𝟙 _) ≫ F =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ productBase) ≫
        cospanConeProductIso.hom ≫ (f ⊗ₘ g) ≫ F
    simp only [Category.assoc, Category.id_comp]
  exact he ▸ hP

set_option backward.isDefEq.respectTransparency false in
private theorem fixedFirstCone_postcomp [C.Quasicategory] [D.Quasicategory]
    {F : C ⊗ D ⟶ E} (hF : preservesFiniteLimits ((firstAxis C D).ι ≫ F))
    {K : SSet.{u}} [K.Finite] (q : lc K ⟶ D) (hq : IsLimitDiagram q)
    {x : C _⦋0⦌} (hx : IsFinal C x) :
    IsLimitDiagram (lift (SSet.const x) q ≫ F) := by
  let C₀ := (fullSubcategory C (stronglyFinal C) : SSet.{u})
  let : C₀.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  let : (C₀ ⊗ D).Quasicategory := quasicategory_tensor _ _
  let : (firstAxis C D : SSet.{u}).Quasicategory := quasicategory_firstAxis
  have hr : SSet.Subcomplex.range (lift (SSet.const x) q) ≤ firstAxis C D :=
    range_le_firstAxis hx (lift_fst _ _)
  let c := SSet.Subcomplex.lift (lift (SSet.const x) q) hr
  have hc' : IsLimitDiagram (c ≫ (firstAxisIso C D).hom) := by
    apply (isLimitDiagram_tensor_iff _).2
    exact ⟨isLimitDiagram_of_allFinal _ (fun v ↦
      final_fullSubcategory_of_final _ (fun y hy ↦ (stronglyFinal_iff_isFinal
        (SSet.HomotopyCategory.mk y)).1 hy) _),
      by rwa [Category.assoc, firstAxisIso_snd, ← Category.assoc, SSet.Subcomplex.lift_ι, lift_snd]⟩
  have hc := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (firstAxisIso C D).hom) c).1 hc'
  have h' := hF K c hc
  rw [← Category.assoc, SSet.Subcomplex.lift_ι] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
private theorem fixedSecondCone_postcomp [C.Quasicategory] [D.Quasicategory]
    {F : C ⊗ D ⟶ E} (hF : preservesFiniteLimits ((secondAxis C D).ι ≫ F))
    {K : SSet.{u}} [K.Finite] (q : lc K ⟶ C) (hq : IsLimitDiagram q)
    {y : D _⦋0⦌} (hy : IsFinal D y) :
    IsLimitDiagram (lift q (SSet.const y) ≫ F) := by
  let D₀ := (fullSubcategory D (stronglyFinal D) : SSet.{u})
  let : D₀.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  let : (C ⊗ D₀).Quasicategory := quasicategory_tensor _ _
  let : (secondAxis C D : SSet.{u}).Quasicategory := quasicategory_secondAxis
  have hr : SSet.Subcomplex.range (lift q (SSet.const y)) ≤ secondAxis C D :=
    range_le_secondAxis hy (lift_snd _ _)
  let c := SSet.Subcomplex.lift (lift q (SSet.const y)) hr
  have hc' : IsLimitDiagram (c ≫ (secondAxisIso C D).hom) := by
    apply (isLimitDiagram_tensor_iff _).2
    exact ⟨by rwa [Category.assoc, secondAxisIso_fst, ← Category.assoc, SSet.Subcomplex.lift_ι, lift_fst],
      isLimitDiagram_of_allFinal _ (fun v ↦ final_fullSubcategory_of_final _ (fun x hx ↦
      (stronglyFinal_iff_isFinal (SSet.HomotopyCategory.mk x)).1 hx) _)⟩
  have hc := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (secondAxisIso C D).hom) c).1 hc'
  have h' := hF K c hc
  rw [← Category.assoc, SSet.Subcomplex.lift_ι] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
private theorem functionSpacePoint_vertex {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.yonedaEquiv (functionSpaceDiagramPoint f) = homEquivIhomObj₀ X Y f := by
  rw [functionSpaceDiagramPoint, Equiv.apply_symm_apply]
  unfold functionSpaceVertexEquiv homEquivIhomObj₀
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    SSet.yonedaEquiv_comp, SSet.unitHomEquiv]
  rfl

private theorem exists_terminalHomotopy {X : SSet.{u}} {t : X _⦋0⦌} (ht : IsFinal X t) :
    ∃ h : X ⊗ (Δ[1] : SSet.{u}) ⟶ X,
      SSet.ι₀ ≫ h = 𝟙 X ∧ SSet.ι₁ ≫ h = SSet.const t := by
  let T := (ihom X).obj X
  let i : T _⦋0⦌ := SSet.yonedaEquiv (functionSpaceDiagramPoint (𝟙 X))
  let z : T _⦋0⦌ := SSet.yonedaEquiv (functionSpaceDiagramPoint (SSet.const t : X ⟶ X))
  have hz : IsFinal T z := by
    dsimp only [z]
    rw [functionSpacePoint_vertex]
    exact isFinal_constFunctor X ht
  obtain ⟨e, he₀, he₁⟩ := hz.exists_hom i
  let f := SSet.yonedaEquiv.symm e
  have hf₀ : stdSimplex.δ (1 : Fin 2) ≫ f = functionSpaceDiagramPoint (𝟙 X) := by
    apply SSet.yonedaEquiv.injective
    simpa only [stdSimplex.yonedaEquiv_δ_comp, f, i, Equiv.apply_symm_apply] using he₀
  have hf₁ : stdSimplex.δ (0 : Fin 2) ≫ f = functionSpaceDiagramPoint (SSet.const t : X ⟶ X) := by
    apply SSet.yonedaEquiv.injective
    simpa only [stdSimplex.yonedaEquiv_δ_comp, f, z, Equiv.apply_symm_apply] using he₁
  let j := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
  have hj : j ≫ fst X (Δ[0] : SSet.{u}) = 𝟙 X := lift_fst _ _
  refine ⟨uncurry f, ?_, ?_⟩
  · have h := congrArg uncurry hf₀
    rw [uncurry_natural_left, whiskerLeft_δ_source, Category.assoc, uncurry_point] at h
    have h' := congrArg (j ≫ ·) h
    simpa only [← Category.assoc, hj, Category.id_comp] using h'
  · have h := congrArg uncurry hf₁
    rw [uncurry_natural_left, whiskerLeft_δ_target, Category.assoc, uncurry_point] at h
    have h' := congrArg (j ≫ ·) h
    simpa only [← Category.assoc, hj, Category.id_comp] using h'


private abbrev intervalStart : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev intervalEnd : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private abbrev productCoordinates : lc pairShape.{u} ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  joinPointMap productBase ≫ cospanConeProductIso.hom

private theorem productCoordinates_apex : lcApex pairShape ≫ productCoordinates.{u} =
    lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) := by
  change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] pairShape ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ productBase) ≫
      cospanConeProductIso.hom = _
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
    Category.id_comp]
  exact cospanConeProductIso_apex

private theorem productCoordinates_base :
    lcBase pairShape ≫ productCoordinates.{u} = productBase ≫ productSquareCospan := by
  change LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] pairShape ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ productBase) ≫
      cospanConeProductIso.hom = _
  rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
    Category.assoc, productSquareCospan_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem productCoordinates_left :
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫ lcBase pairShape ≫ productCoordinates =
      lift (SSet.const intervalStart) (SSet.const intervalEnd) := by
  rw [productCoordinates_base, ← Category.assoc, productBase, coprod.inl_desc, Category.assoc,
    productSquareCospan_first]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, SSet.ι₁_fst, Category.comp_id, lift_fst, stdSimplex.δ_one_eq_const]
  · simp only [Category.assoc, SSet.ι₁_snd, SSet.comp_const, lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem productCoordinates_right :
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) ≫ lcBase pairShape ≫ productCoordinates =
      lift (SSet.const intervalEnd) (SSet.const intervalStart) := by
  rw [productCoordinates_base, ← Category.assoc, productBase, coprod.inr_desc, Category.assoc,
    productSquareCospan_second]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, SSet.comp_const]
  · simp only [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const]

set_option backward.isDefEq.respectTransparency false in
private theorem pairShape_vertex (y : pairShape.{u} _⦋0⦌) :
    y = SSet.yonedaEquiv (coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape) ∨
      y = SSet.yonedaEquiv (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape) := by
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
  have h := isColimitOfPreserves ev (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0])
  obtain ⟨j, v, hv⟩ := Types.jointly_surjective_of_isColimit h y
  rcases j with ⟨_ | _⟩
  · left
    change (coprod.inl : (Δ[0] : SSet.{u}) ⟶ pairShape).app _ v = y at hv
    have he : v = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [he, ← SSet.yonedaEquiv_comp, Category.id_comp] at hv
    exact hv.symm
  · right
    change (coprod.inr : (Δ[0] : SSet.{u}) ⟶ pairShape).app _ v = y at hv
    have he : v = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
      SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [he, ← SSet.yonedaEquiv_comp, Category.id_comp] at hv
    exact hv.symm

set_option backward.isDefEq.respectTransparency false in
private theorem sweep_terminalEndpoint {X : SSet.{u}} (a : X ⊗ Δ[1] ⟶ X)
    {t : X _⦋0⦌} (ha : SSet.ι₁ ≫ a = SSet.const t) (v : X _⦋0⦌) :
    arrowTarget (atFirst v Δ[1] ≫ a) = t := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ atFirst v Δ[1] =
      (SSet.const v : Δ[0] ⟶ X) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [atFirst, Category.assoc, lift_fst, SSet.comp_const, SSet.ι₁_fst, Category.comp_id]
    · simp only [atFirst, Category.assoc, lift_snd, Category.comp_id, SSet.ι₁_snd,
        SSet.comp_const, stdSimplex.δ_zero_eq_const]
  rw [arrowTarget, ← Category.assoc, h, Category.assoc, ha, SSet.comp_const, SSet.yonedaEquiv_const]

private theorem sweep_row_coordinate {B L X : SSet.{u}} (q : B ⟶ X)
    (r : L ⟶ (Δ[1] : SSet.{u})) (v : L _⦋0⦌) :
    atLast v B ≫ lift (fst B L ≫ q) (snd B L ≫ r) =
      q ≫ atLast (r.app (op ⦋0⦌) v) X := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [atLast, Category.assoc, lift_fst, lift_fst_assoc, Category.id_comp, Category.comp_id]
  · simp only [atLast, Category.assoc, lift_snd, lift_snd_assoc, SSet.const_comp, SSet.comp_const]

private theorem sweep_column_coordinate {B L X : SSet.{u}} (q : B ⟶ X)
    (r : L ⟶ (Δ[1] : SSet.{u})) (v : B _⦋0⦌) :
    atFirst v L ≫ lift (fst B L ≫ q) (snd B L ≫ r) =
      r ≫ atFirst (q.app (op ⦋0⦌) v) Δ[1] := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [atFirst, Category.assoc, lift_fst, lift_fst_assoc, SSet.const_comp, SSet.comp_const]
  · simp only [atFirst, Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem preservesFiniteLimits_of_axesAndProducts
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hC : admitsFiniteLimits C) (hD : admitsFiniteLimits D)
    {F : C ⊗ D ⟶ E} (hAxes : axesPreserveFiniteLimits F) (hProduct : terminalArrowProducts F) :
    preservesFiniteLimits F := by
  intro K _ c hc
  obtain ⟨x, hx⟩ := exists_final_of_admits hC
  obtain ⟨y, hy⟩ := exists_final_of_admits hD
  obtain ⟨α, α₀, α₁⟩ := exists_terminalHomotopy hx
  obtain ⟨β, β₀, β₁⟩ := exists_terminalHomotopy hy
  let q := c ≫ fst C D
  let p := c ≫ snd C D
  have hp := (isLimitDiagram_tensor_iff c).1 hc
  let r := productCoordinates.{u} ≫ fst _ _
  let s := productCoordinates.{u} ≫ snd _ _
  let m := lift (fst (lc K) (lc pairShape) ≫ q) (snd _ _ ≫ r) ≫ α
  let n := lift (fst (lc K) (lc pairShape) ≫ p) (snd _ _ ≫ s) ≫ β
  let H := lift m n ≫ F
  have hcolumn (v : (lc K) _⦋0⦌) :
      atFirst v (lc pairShape) ≫ H =
        productCone F (atFirst (q.app (op ⦋0⦌) v) Δ[1] ≫ α)
          (atFirst (p.app (op ⦋0⦌) v) Δ[1] ≫ β) := by
    unfold productCone
    rw [← Category.assoc, ← Category.assoc (joinPointMap productBase)]
    apply congrArg (· ≫ F)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, m, ← Category.assoc (atFirst v (lc pairShape)),
        sweep_column_coordinate]
      simp only [r, joinPointMap, Category.assoc,
        tensorHom_fst]
    · simp only [Category.assoc, lift_snd, n, ← Category.assoc (atFirst v (lc pairShape)),
        sweep_column_coordinate]
      simp only [s, joinPointMap, Category.assoc,
        tensorHom_snd]
  have hrow (w : (lc pairShape) _⦋0⦌) :
      atLast w (lc K) ≫ H =
        lift (q ≫ atLast (r.app (op ⦋0⦌) w) C ≫ α) (p ≫ atLast (s.app (op ⦋0⦌) w) D ≫ β) ≫ F := by
    rw [← Category.assoc]
    apply congrArg (· ≫ F)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, m, ← Category.assoc (atLast w (lc K)), sweep_row_coordinate]
    · simp only [Category.assoc, lift_snd, n, ← Category.assoc (atLast w (lc K)), sweep_row_coordinate]
  have hcoords (w : (Δ[0] : SSet.{u}) ⟶ lc pairShape)
      (a b : (Δ[1] : SSet.{u}) _⦋0⦌)
      (hw : w ≫ productCoordinates = lift (SSet.const a) (SSet.const b)) :
      r.app (op ⦋0⦌) (SSet.yonedaEquiv w) = a ∧
        s.app (op ⦋0⦌) (SSet.yonedaEquiv w) = b := by
    constructor
    · rw [← SSet.yonedaEquiv_comp]
      change SSet.yonedaEquiv (w ≫ productCoordinates ≫ fst _ _) = a
      rw [← Category.assoc, hw, lift_fst, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp]
      change SSet.yonedaEquiv (w ≫ productCoordinates ≫ snd _ _) = b
      rw [← Category.assoc, hw, lift_snd, SSet.yonedaEquiv_const]
  have ha := hcoords (lcApex pairShape) intervalStart intervalStart
    (by rw [productCoordinates_apex, stdSimplex.δ_one_eq_const])
  have hat : atLast (SSet.yonedaEquiv (lcApex pairShape)) (lc K) ≫ H = c ≫ F := by
    rw [hrow, ha.1, ha.2]
    change lift (q ≫ SSet.ι₀ ≫ α) (p ≫ SSet.ι₀ ≫ β) ≫ F = _
    rw [α₀, β₀, Category.comp_id, Category.comp_id]
    exact congrArg (· ≫ F) (by apply CartesianMonoidalCategory.hom_ext <;> simp [q, p])
  rw [← hat]
  apply isLimitDiagram_productRows H
  · intro v
    rw [hcolumn]
    exact hProduct _ _ (by rwa [sweep_terminalEndpoint α α₁]) (by rwa [sweep_terminalEndpoint β β₁])
  · intro w
    rw [hrow]
    rcases pairShape_vertex w with rfl | rfl
    · rw [← SSet.yonedaEquiv_comp]
      have h := hcoords (coprod.inl ≫ lcBase pairShape) intervalStart intervalEnd
        (by rw [Category.assoc, productCoordinates_left])
      rw [h.1, h.2]
      change IsLimitDiagram (lift (q ≫ SSet.ι₀ ≫ α) (p ≫ SSet.ι₁ ≫ β) ≫ F)
      rw [α₀, β₁, Category.comp_id, SSet.comp_const]
      exact fixedSecondCone_postcomp hAxes.2 q hp.1 hy
    · rw [← SSet.yonedaEquiv_comp]
      have h := hcoords (coprod.inr ≫ lcBase pairShape) intervalEnd intervalStart
        (by rw [Category.assoc, productCoordinates_right])
      rw [h.1, h.2]
      change IsLimitDiagram (lift (q ≫ SSet.ι₁ ≫ α) (p ≫ SSet.ι₀ ≫ β) ≫ F)
      rw [α₁, β₀, Category.comp_id, SSet.comp_const]
      exact fixedFirstCone_postcomp hAxes.1 p hp.2 hx

/-- **HTT Lemma 7.3.3.4.** For a functor between finitely complete
quasicategories, left exactness is equivalent to left exactness on the two
terminal axes together with the terminal-arrow product test. It is also
equivalent to left exactness on those axes together with the pointwise right
Kan extension condition on their union. -/
theorem finiteLimitProductKan_tfae
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hC : admitsFiniteLimits C) (hD : admitsFiniteLimits D) (_hE : admitsFiniteLimits E)
    (F : C ⊗ D ⟶ E) :
    List.TFAE [preservesFiniteLimits F,
      axesPreserveFiniteLimits F ∧ terminalArrowProducts F,
      axesPreserveFiniteLimits F ∧ isRightKanExtension F] := by
  tfae_have 1 → 2 := fun h ↦ ⟨axesPreserveFiniteLimits_of_preserves h, terminalArrowProducts_of_preserves h⟩
  tfae_have 2 → 1 := fun h ↦ preservesFiniteLimits_of_axesAndProducts hC hD h.1 h.2
  tfae_have 2 → 3 := fun h ↦ ⟨h.1, (terminalArrowProducts_iff_isRightKanExtension hC hD h.1).1 h.2⟩
  tfae_have 3 → 2 := fun h ↦ ⟨h.1, (terminalArrowProducts_iff_isRightKanExtension hC hD h.1).2 h.2⟩
  tfae_finish

end LimitPreservation

end

end HigherToposTheory.FiniteLimitProductKan
