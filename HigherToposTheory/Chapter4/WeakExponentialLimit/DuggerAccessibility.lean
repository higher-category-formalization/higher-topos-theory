module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerComparison
import all HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerComparison
import HigherToposTheory.Chapter3.EnrichedModel.CardinalSurjectivity
import HigherToposTheory.Chapter3.EnrichedModel.BaseWeakTests

/-!
# Accessibility for the localization step of HTT A.3.6.15

The chosen replacement `cofReplacement` need not come with a cardinal bound.
Compute the same inverse image using an accessible small-object factorization,
then apply the small lifting tests in the original combinatorial model.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel

universe u v w

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {M : Type v} [Category.{u} M] [ModelCategory M] [IsLocallyPresentable.{u} M]
  {N : Type w} [Category.{u} N] [ModelCategory N] [IsLocallyPresentable.{u} N]
  {L : N ⥤ M} {G : M ⥤ N} {adj : L ⊣ G} (q : IsQuillenAdjunction adj)
  {I : MorphismProperty N} [IsSmall.{u} I] (hI : I.rlp = trivialFibrations N)

private theorem fromInitial_accessible {κ : Cardinal.{u}} [Fact κ.IsRegular] :
    (fromInitial (M := N)).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let W := (Functor.const N).obj (⊥_ N)
    let := W.preservesColimitsOfShape_of_isCardinalAccessible κ J
    refine ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves W hc
    · exact isColimitOfPreserves (𝟭 N) hc

include q in
private theorem accessible_presentation_test {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (h₁ : ∀ a : I.toSet, IsCardinalPresentable a.val.left κ)
    (h₂ : ∀ a : I.toSet, IsCardinalPresentable a.val.right κ) :
    ∃ T : Arrow N ⥤ Arrow M, T.IsCardinalAccessible κ ∧
      ∀ a : Arrow N, presentationEquivalences hI L a.hom ↔ WeakEquivalence (T.obj a).hom := by
  obtain ⟨d, hd⟩ := exists_smallObjectFactorization I
  let : (factorizationDiagram d).IsCardinalAccessible κ := hd κ h₁ h₂
  let : d.Z.IsCardinalAccessible κ := factorizationMiddle_accessible d
  let : (fromInitial (M := N)).IsCardinalAccessible κ := fromInitial_accessible
  let Q := fromInitial ⋙ d.Z
  let : Q.IsCardinalAccessible κ := by unfold Q; infer_instance
  let := adj.isLeftAdjoint
  refine ⟨(Q ⋙ L).mapArrow, ⟨fun J _ _ ↦ ?_⟩, ?_⟩
  · let := Q.preservesColimitsOfShape_of_isCardinalAccessible κ J
    refine ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves (Q ⋙ L) (isColimitOfPreserves (Arrow.leftFunc : Arrow N ⥤ N) hc)
    · exact isColimitOfPreserves (Q ⋙ L) (isColimitOfPreserves (Arrow.rightFunc : Arrow N ⥤ N) hc)
  intro a
  have hQ (X : N) : IsCofibrant (Q.obj X) := by
    apply (isCofibrant_iff_of_isInitial (d.i.app (fromInitial.obj X)) initialIsInitial).2
    apply (cofibration_iff _).2
    have e : weakSaturation.{u} I = cofibrations N := by
      rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hI, trivialFibrations_llp]
    exact e.le _ (d.hi _)
  let := hQ a.left
  let := hQ a.right
  let W := presentationEquivalences hI L
  let : W.HasTwoOutOfThreeProperty := by unfold W presentationEquivalences; infer_instance
  have hp (X : N) : W (d.p.app (fromInitial.obj X)) := by
    exact le_presentationEquivalences q hI _ (hI.le _ (d.hp _)).2
  have e : Q.map a.hom ≫ d.p.app (fromInitial.obj a.right) =
      d.p.app (fromInitial.obj a.left) ≫ a.hom := d.p.naturality (fromInitial.map a.hom)
  refine Iff.trans ?_ (presentationEquivalences_iff_of_cofibrant q hI (Q.map a.hom))
  exact ⟨fun h ↦ W.of_postcomp _ _ (hp _) (e.symm ▸ W.comp_mem _ _ (hp _) h),
    fun h ↦ W.of_precomp _ _ (hp _) (e ▸ W.comp_mem _ _ h (hp _))⟩

private theorem endpointBound {C : Type v} [Category.{u} C] [IsLocallyPresentable.{u} C]
    (K : MorphismProperty C) [IsSmall.{u} K] :
    ∃ ρ : Cardinal.{u}, ∃ _ : Fact ρ.IsRegular, ∀ (κ : Cardinal.{u}) [Fact κ.IsRegular], ρ ≤ κ →
      ∀ a : K.toSet, IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ := by
  let E (a : K.toSet × Bool) := if a.2 then a.1.val.left else a.1.val.right
  obtain ⟨ρ, hρ, hE⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj E)
  refine ⟨ρ, hρ, ?_⟩
  intro κ _ h a
  let : IsCardinalPresentable a.val.left ρ := hE _ ⟨(a,true)⟩
  let : IsCardinalPresentable a.val.right ρ := hE _ ⟨(a,false)⟩
  exact ⟨isCardinalPresentable_of_le _ h, isCardinalPresentable_of_le _ h⟩

variable {D J : MorphismProperty M} [IsSmall.{u} D] [IsSmall.{u} J]
  (hD : D.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)

include q hD hJ in
/-- The actual class used for localization is accessible. No accessibility
of the original choice of functorial factorization is required. -/
theorem presentationEquivalences_accessible :
    IsAccessibleSubcategory.{u} (fun a : Arrow N ↦ presentationEquivalences hI L a.hom) := by
  obtain ⟨μ, hμ, hN⟩ := IsLocallyPresentable.exists_cardinal.{u} N
  obtain ⟨ν, hν, hI'⟩ := endpointBound I
  let : IsSmall.{u} (D ⊔ J) := ⟨inferInstanceAs (Small.{u} (D.toSet ∪ J.toSet : Set (Arrow M)))⟩
  obtain ⟨ρ, hρ, hM⟩ := endpointBound (D ⊔ J)
  obtain ⟨κ, _, hκ, hνκ, hρκ⟩ := Cardinal.SharplyLT.exists_of_triple μ ν ρ
  let : IsCardinalAccessibleCategory (Arrow N) μ := inferInstance
  let : IsCardinalAccessibleCategory (Arrow N) κ := hκ.isCardinalAccessibleCategory _
  obtain ⟨T, hT, e⟩ := accessible_presentation_test q hI (fun a ↦ (hI' κ hνκ.le a).1)
    (fun a ↦ (hI' κ hνκ.le a).2)
  have hb (K : MorphismProperty M) (hK : K ≤ D ⊔ J) (a : K.toSet) :
      IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ :=
    hM κ hρκ.le ⟨a.val, hK _ a.prop⟩
  obtain ⟨d, hd⟩ := exists_accessibleModelFactorization J hJ
    (fun a ↦ (hb J le_sup_right a).1) (fun a ↦ (hb J le_sup_right a).2)
  let : (rightFactor d).IsCardinalAccessible κ := rightFactor_accessible d
  let U := T ⋙ rightFactor d
  let A := Shrink.{u} D.toSet
  let r : A ≃ D.toSet := (equivShrink D.toSet).symm
  let F (a : A) := U ⋙ lifts (r a).val
  let H (a : A) := U ⋙ squares (r a).val
  let θ (a : A) : F a ⟶ H a := Functor.whiskerLeft U (liftToSquare (r a).val)
  let (a : A) : (F a).IsCardinalAccessible κ := by
    let := (hb D le_sup_left (r a)).2
    let : (lifts (r a).val).IsCardinalAccessible κ := lifts_accessible _
    unfold F U
    infer_instance
  let (a : A) : (H a).IsCardinalAccessible κ := by
    obtain ⟨_, _⟩ := hb D le_sup_left (r a)
    let : (squares (r a).val).IsCardinalAccessible κ := squares_accessible _
    unfold H U
    infer_instance
  have eq : (fun a : Arrow N ↦ presentationEquivalences hI L a.hom) =
      (fun a ↦ ∀ i, Function.Surjective ((θ i).app a)) := by
    funext a
    apply propext
    rw [e, weakEquivalence_iff_rightFactor_tests d D hD]
    exact r.forall_congr_right.symm
  rw [eq]
  exact EnrichedModel.isAccessibleSubcategory_of_cardinalFilteredColimitSurjectivity (μ := κ) F H θ

include q hD hJ in
/-- With the original generating classes supplied, the only Smith condition
left to verify is weak saturation of the new trivial cofibrations. -/
theorem exists_localizedQuillenEquivalence_of_generators (hP : IsLeftProper N)
    (hs : HomotopicallySurjective hI adj)
    (hw : IsWeaklySaturated.{u} (cofibrations N ⊓ presentationEquivalences hI L)) :
    let C := cofibrations N
    let W := presentationEquivalences hI L
    ∃ m : ModelCategory N, letI := m
      IsLeftProper N ∧ cofibrations N = C ∧ weakEquivalences N = W ∧
      I.rlp = trivialFibrations N ∧ (∃ T : MorphismProperty N, IsSmall.{u} T ∧ T.rlp = fibrations N) ∧
      ∃ q' : IsQuillenAdjunction adj, q'.WeakEquivalenceCriterion :=
  exists_localizedQuillenEquivalence q hI hP hs
    (presentationEquivalences_accessible q hI hD hJ) hw

end

end HigherToposTheory.WeakExponentialLimit
