module

public import HigherToposTheory.Chapter5.PresheafSmallLimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import LeanFormalizations.Quasicategories.OvercategoryRelativeFiber

/-!
# Small limits in reflective localizations of presheaves

The proof of [HTT Corollary 5.5.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=482)
(April 2017, printed p. 464) can be organized around the presentation of
HTT Theorem 5.5.1.1(5): a presentable quasicategory is a reflective
localization of small-space presheaves on a small quasicategory. Here that
presentation is a hypothesis. Given it, the limit of the right image is formed
in presheaves and the cone is transferred along the fully faithful right
adjoint to a limiting cone on the original diagram.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal leftJoinExtensionsProjection
  isIso_leftJoinExtensionsProjection_initial quasicategory_ulift_iff)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

set_option linter.checkUnivs false in
/-- A reflective localization of the original small-space presheaves on a
small quasicategory, as in clause (5) of HTT Theorem 5.5.1.1: a left adjoint
out of presheaves whose right adjoint is fully faithful. -/
@[expose] def HasPresheafLocalization (C : SSet.{max (u + 1) w}) : Prop :=
  ∃ (A : SSet.{u}) (_ : A.Quasicategory)
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ C)
    (G : C ⟶ PresheafAmbient.presheaves.{u, w} A),
    IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G

/-- A reflective localization of small-space presheaves admits all small
limits. The joined cone restricts to the given diagram in the original
quasicategory, with smallness measured in the presheaf-value universe. -/
theorem HasPresheafLocalization.exists_limitDiagram {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] (hC : HasPresheafLocalization.{u, w} C)
    {K : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] (d : K ⟶ C) :
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨A, _, L, G, hAdj, hG⟩ := hC
  let : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, w} A).Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves A)).2 inferInstance
  exact ReflectiveTargetLimits.exists_target_limit (L := L) hAdj hG
    (PresheafAmbient.exists_limitDiagram A) d

set_option backward.isDefEq.respectTransparency false in
/-- The actual apex of a limit of the empty diagram is a final vertex in the
original quasicategory. -/
theorem isFinal_apex_of_empty_limit {C : SSet.{v}}
    (q : simplicialLeftCone (⊥_ SSet.{v}) ⟶ C) (hq : IsLimitDiagram q) :
    IsFinal C (SSet.yonedaEquiv (simplicialLeftConePoint.app (⊥_ SSet.{v}) ≫ q)) := by
  let p := initial.to C
  have hp : simplicialLeftConeDiagram.app (⊥_ SSet.{v}) ≫ q = p :=
    initialIsInitial.hom_ext _ _
  let x := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hp⟩
  have hCone : (simplicialOvercategoryVertexEquiv p x).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨q, hp⟩)
  have hx : IsInfinityLimit p x := (isInfinityLimit_iff_isLimitDiagram p x).2 (hCone.symm ▸ hq)
  let := isIso_leftJoinExtensionsProjection_initial C
  let e := simplicialOvercategoryIsoShared p ≪≫ asIso (leftJoinExtensionsProjection p)
  have he : e.hom = simplicialOvercategoryProjection p :=
    simplicialOvercategoryIsoShared_projection p
  have hProject := simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm x)
  rw [← simplicialOvercategoryVertexEquiv_apply_val, hCone] at hProject
  have hApex := congrArg SSet.yonedaEquiv hProject
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hApex
  have hf := IsFinal.map_iso hx e
  rwa [he, hApex] at hf

/-- The empty diagram has a limit cone whose literal apex is final. -/
theorem HasPresheafLocalization.exists_limitDiagram_empty {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] (hC : HasPresheafLocalization.{u, w} C) :
    ∃ q : simplicialLeftCone (⊥_ SSet.{max (u + 1) w}) ⟶ C,
      simplicialLeftConeDiagram.app _ ≫ q = initial.to C ∧ IsLimitDiagram q ∧
        IsFinal C (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q)) := by
  let empty : SSet.{max (u + 1) w} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty
  let f : (⊥_ SSet.{max (u + 1) w}) ⟶ empty := initial.to _
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{max (u + 1) w}) := fun n ↦
    let : IsEmpty ((⊥_ SSet.{max (u + 1) w}).obj n) := ⟨fun x ↦ PEmpty.elim (f.app n x)⟩
    inferInstance
  obtain ⟨q, hq, hlim⟩ := hC.exists_limitDiagram (initial.to C)
  exact ⟨q, hq, hlim, isFinal_apex_of_empty_limit q hlim⟩

/-- A reflective localization of small-space presheaves has a final vertex in
its original simplicial set. -/
theorem HasPresheafLocalization.exists_final {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] (hC : HasPresheafLocalization.{u, w} C) :
    ∃ x : C _⦋0⦌, IsFinal C x := by
  obtain ⟨q, _, _, h⟩ := hC.exists_limitDiagram_empty
  exact ⟨SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q), h⟩

end HigherToposTheory
