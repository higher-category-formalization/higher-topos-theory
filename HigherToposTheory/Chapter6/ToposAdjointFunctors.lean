module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafRightAdjoints
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.PointedGroupObjects
import all HigherToposTheory.Chapter6.RightFibrationLocalizations
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# Right adjoints of functors between ∞-topoi

Let `X` and `Y` be ∞-topoi. We show that every functor `X ⟶ Y` which preserves small colimits has a
right adjoint (`IsInfinityTopos.exists_rightAdjoint`). This is the case of ∞-topoi in
[HTT Corollary 5.5.2.9(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484), where the
source treats all presentable ∞-categories.

By the criterion of HTT Proposition 5.2.4.2, one has to show that `X ×_Y Y_{/y}` has a final object
for every object `y` of `Y`. Let `X` be a localization of `𝒫(C)`. Then `X ×_Y Y_{/y}` is a
localization of `𝒫(C) ×_Y Y_{/y}`, which is an ∞-category of presheaves and has a final object. A
localization of an ∞-category with a final object has a final object.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- An object which is isomorphic to a final object in the homotopy category is final. -/
theorem isFinal_of_nonempty_iso {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (hx : IsFinal C x)
    (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) : IsFinal C y := by
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := exists_edge_homMk_eq i.hom
  have h := (areHomotopic_const_of_isIso e (he ▸ inferInstance)).comp_left
    (stdSimplex.δ (0 : Fin 2))
  rw [SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
    show SSet.yonedaEquiv.symm y = SSet.const y from
      SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])] at h
  have h' := (isLimitDiagram_iff_of_areHomotopic
    (h.comp_left (stdSimplex.isTerminalObj₀.from _))).1 (by
      rw [SSet.comp_const]; exact (isFinal_iff_constCone x).1 hx)
  rw [SSet.comp_const] at h'
  exact (isFinal_iff_constCone y).2 h'

/-- In a reflective subcategory, a terminal object of the ambient category is local. -/
private theorem isIso_unit_app_of_isTerminal {P X : Type*} [Category* P] [Category* X] {L : P ⥤ X}
    {R : X ⥤ P} (A : L ⊣ R) [R.Full] {t : P} (ht : IsTerminal t) :
    IsIso (A.unit.app t) := by
  let η : t ⟶ R.obj (L.obj t) := A.unit.app t
  let r := ht.from (R.obj (L.obj t))
  have h₁ : η ≫ r = 𝟙 _ := ht.hom_ext _ _
  obtain ⟨k, hk⟩ := R.map_surjective (r ≫ η)
  have hk' : k = 𝟙 _ := by
    apply (A.homEquiv t (L.obj t)).injective
    rw [A.homEquiv_unit, A.homEquiv_unit, hk, R.map_id]
    exact (Category.assoc η r η).symm.trans ((congrArg (· ≫ η) h₁).trans
      ((Category.id_comp η).trans (Category.comp_id η).symm))
  exact ⟨r, h₁, hk.symm.trans ((congrArg R.map hk').trans (R.map_id _))⟩

/-- Let `L : P ⟶ X` be left adjoint to a fully faithful functor. If `P` has a final object, then so
does `X`. -/
theorem IsQuasicategoryLeftAdjoint.exists_isFinal {P X : SSet.{u}} {L : P ⟶ X} {R : X ⟶ P}
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hP : ∃ t, IsFinal P t) : ∃ z, IsFinal X z := by
  obtain ⟨M, -, -⟩ := id adj
  have : P.Quasicategory := M.sourceQuasicategory
  have : X.Quasicategory := M.targetQuasicategory
  obtain ⟨t, ht⟩ := hP
  obtain ⟨A⟩ := adj.nonempty_adjunction
  obtain ⟨ff⟩ := hR.ordinary
  have := ff.full
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  have h : IsFinal P (R.app (Opposite.op ⦋0⦌) (L.app (Opposite.op ⦋0⦌) t)) :=
    isFinal_of_nonempty_iso ht ⟨@asIso _ _ _ _ _ (isIso_unit_app_of_isTerminal A hterm)⟩
  refine ⟨L.app (Opposite.op ⦋0⦌) t, (isFinal_iff_constCone _).2
    (isLimitDiagram_of_fullyFaithful hR _ ((congrArg IsLimitDiagram
      (SSet.const_comp (L.app (Opposite.op ⦋0⦌) t) R)).mpr ((isFinal_iff_constCone _).1 h)))⟩

private theorem exists_rightAdjoint_of_mono {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) {B : SSet.{u}}
    (i : Y ⟶ PresheafAmbient.presheaves.{u, v} B) [Mono i] {f : X ⟶ Y}
    (hf : PreservesSmallColimits.{u} f) : ∃ g, IsQuasicategoryLeftAdjoint f g := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  have hYc : AdmitsSmallColimits.{u} Y := hY.admitsSmallColimits
  obtain ⟨C, _, L, R, adj, hR, -⟩ := hX
  rw [exists_rightAdjoint_iff_pullback_preservesRepresentability,
    preservesRepresentableRightFibrations_iff_pointOvercategories]
  intro y
  let q := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{max (u + 1) v}) ⟶ Y)
  have hq : IsRightFibration (pullback.snd q f) := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback q f) ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)))
  refine ⟨hq, ?_⟩
  have := hq.innerFibration
  have := quasicategory_of_innerFibration (pullback.snd q f)
  have hq' : IsRightFibration (pullback.snd q (L ≫ f)) := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback q (L ≫ f)) ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)))
  have := hq'.innerFibration
  have : (pullback q (L ≫ f)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd q (L ≫ f))
  -- The fibre product with the presheaves has a final object.
  have hT : PreservesSmallColimits.{u} (L ≫ f) := fun {K} _ c hc ↦
    (congrArg IsColimitDiagram (Category.assoc c L f)).mp
      (hf (K := K) _ (adj.isColimitDiagram_comp c hc))
  have : FunctorToTypes.Small.{u}
      (relativeLink ((PresheafAmbient.yoneda.{u, v} C ≫ L ≫ f) ≫ i)
        (SSet.const (i.app (op ⦋0⦌) y) : (Δ[0] : SSet.{max (u + 1) v}) ⟶ _)) :=
    small_relativeLink_presheaves _ _ _ _
  have := small_relativeLink_of_mono (PresheafAmbient.yoneda.{u, v} C ≫ L ≫ f) i y this
  obtain ⟨S, _, F, -, hF⟩ := exists_presheafEquivalence_pullback C (@hYc) (@hT) y
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves S
  have hQ := (isFinal_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hF) (ULift.up t)).2
      (isFinal_uliftFunctor ht)
  -- It has `X ×_Y Y_{/y}` as a localization.
  obtain ⟨R', adj', hR', -⟩ := adj.exists_rightAdjoint_pullback_fst hR hq
  exact adj'.exists_isFinal hR' ⟨_, hQ.map_iso (pullbackLeftPullbackSndIso q f L).symm⟩

/-- **The adjoint functor theorem for ∞-topoi.** A functor between ∞-topoi which preserves small
colimits has a right adjoint. -/
theorem IsInfinityTopos.exists_rightAdjoint {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) {f : X ⟶ Y}
    (hf : PreservesSmallColimits.{u} f) : ∃ g, IsQuasicategoryLeftAdjoint f g := by
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  obtain ⟨B, _, L, R, adj, hR, -⟩ := id hY
  -- Replace `Y` by a full subcategory of presheaves, whose comma categories are small.
  let D : SSet.{max (u + 1) v} := essentialImageSubcategory R
  have : D.Quasicategory := fullSubcategory_quasicategory _
  let ρ : Y ⟶ D := toEssentialImage R
  have hρ : categoricalEquivalences ρ := categoricalEquivalences_toEssentialImage hR
  obtain ⟨g, hg⟩ := exists_rightAdjoint_of_mono hX (hY.of_categoricalEquivalences hρ)
    (essentialImageSubcategory R).ι (f := f ≫ ρ) (fun {K} _ c hc ↦
      (congrArg IsColimitDiagram (Category.assoc c f ρ)).mp
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences hρ _).2 (hf (K := K) c hc)))
  refine ⟨ρ ≫ g, hg.of_categoricalEquivalences (categoricalEquivalences.id_mem X) hρ ?_ ?_⟩
  · rw [Category.id_comp]
    exact .refl _
  · rw [Category.comp_id]
    exact .refl _

end

end HigherToposTheory
