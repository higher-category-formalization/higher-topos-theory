module

public import HigherToposTheory.Chapter5.PresheafRightAdjoints
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.RightFibrationLocalizations

import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.RightFibrationColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ReflectiveTopos
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# Slices of ∞-topoi

Let `X` be an ∞-topos and let `y` be an object of `X`. We show that `X_{/y}` is an ∞-topos
(`isInfinityTopos_simplicialOvercategory`). This is
[HTT Proposition 6.3.5.1(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=634).

The source verifies the characterization of ∞-topoi by descent (Theorem 6.1.0.6). Here we use the
definition: `X` is a left exact accessible localization `L ⊣ R` of `𝒫(C)`, where `C` is small. The
base change of `L` along `X_{/y} ⟶ X` is a localization
```
  𝒫(C) ×_X X_{/y} ⟶ X_{/y}.
```
The fibre product is the slice of `𝒫(C)` over `R(y)`, so it is an ∞-category of presheaves on a
small ∞-category. The localization is left exact by `isLimitDiagram_comp_pullback_fst`, because
finite limits in a slice are limits of cones in the ambient ∞-category. Its right adjoint preserves
`κ`-filtered colimits if `R` does, because the projections of slices preserve and reflect colimits.

## Main results

- `isInfinityTopos_of_presheafEquivalence`: a left exact accessible localization of an ∞-category
  which is equivalent to one of presheaves is an ∞-topos.
- `IsInfinityTopos.of_categoricalEquivalences`: being an ∞-topos is invariant under equivalences.
- `isInfinityTopos_simplicialOvercategory`: slices of ∞-topoi are ∞-topoi.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Left exactness of base changes -/

private theorem overcategoryAmbientCone_pointSliceMap {C D K : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌)
    (d : simplicialJoin (Δ[0] : SSet.{u}) K ⟶
      simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) :
    overcategoryAmbientCone _ (d ≫ pointSliceMap F z) = overcategoryAmbientCone _ d ≫ F :=
  overcategoryAmbientCone_change _ F _ d

/-- Let `q : E ⟶ X` be a right fibration and `L : P ⟶ X` a left exact functor. If the fibre product
`E ×_X P` has a final object whose image in `E` is final, then the projection to `E` preserves
finite limits. -/
theorem isLimitDiagram_comp_pullback_fst {P X E K : SSet.{u}} [P.Quasicategory] [X.Quasicategory]
    [E.Quasicategory] [K.Finite] {L : P ⟶ X} (hL : IsLeftExact L) {q : E ⟶ X}
    (hq : IsRightFibration q) {t : (pullback q L) _⦋0⦌} (ht : IsFinal (pullback q L) t)
    (ht' : IsFinal E ((pullback.fst q L).app (op ⦋0⦌) t))
    (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ pullback q L) (hc : IsLimitDiagram c) :
    IsLimitDiagram (c ≫ pullback.fst q L) := by
  have := hq.innerFibration
  have := hq.quasicategory_pullback L
  have hq' : IsRightFibration (pullback.snd q L) := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback q L) ((isRightFibration_iff_rightFibrations _).1 hq))
  have := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ pullback q L)
  have hq₁ {Y : SSet.{u}} [Y.Quasicategory] (y : Y _⦋0⦌) :
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have htriv := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have htriv' := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 ht'
  have eq {A B : SSet.{u}} {f : A ⟶ B} (hf : trivialKanFibrations f) :
      categoricalEquivalences f :=
    categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialKanFibrations htriv
  let d := c ≫ σ
  have hd : d ≫ simplicialOvercategoryProjection _ = c := by
    rw [Category.assoc, hσ, Category.comp_id]
  have hdlim : IsLimitDiagram d := by
    rw [← isLimitDiagram_comp_iff_of_categoricalEquivalences (eq htriv), hd]
    exact hc
  let a := overcategoryAmbientCone _ d
  -- The image of the cone in `P`, and then in `X`, is a limit cone.
  have ha : IsLimitDiagram (a ≫ pullback.snd q L) := by
    have h := (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (eq (hq'.trivialKanFibrations_pointSliceMap t)) d).2 hdlim
    rwa [isLimitDiagram_overcategory_iff, overcategoryAmbientCone_pointSliceMap] at h
  have ha' : IsLimitDiagram ((a ≫ pullback.fst q L) ≫ q) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact hL.isLimitDiagram_postcomp (finite_rightCone K) ha
  -- Hence the image in the slice of `E` is a limit cone.
  have h : IsLimitDiagram (d ≫ pointSliceMap (pullback.fst q L) t) := by
    rw [← isLimitDiagram_comp_iff_of_categoricalEquivalences
      (eq (hq.trivialKanFibrations_pointSliceMap _)), isLimitDiagram_overcategory_iff,
      overcategoryAmbientCone_pointSliceMap, overcategoryAmbientCone_pointSliceMap]
    exact ha'
  have h' := (isLimitDiagram_comp_iff_of_categoricalEquivalences (eq htriv') _).2 h
  rwa [Category.assoc, pointSliceMap_projection, ← Category.assoc, hd] at h'

/-! ### Colimits in localizations -/

/-- A localization of an ∞-category with small colimits has small colimits. -/
theorem IsQuasicategoryLeftAdjoint.admitsSmallColimits {P X : SSet.{v}} {L : P ⟶ X} {R : X ⟶ P}
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hP : AdmitsSmallColimits.{u} P) : AdmitsSmallColimits.{u} X := by
  intro K _ d
  obtain ⟨c, hc, hcolim⟩ := hP (d ≫ R)
  obtain ⟨-, -, -, F, -, -, -, h, h'⟩ := adj.localizationColimit hR d c hc hcolim
  exact ⟨_, h, h'⟩

/-- Let `L : P ⟶ X` be left adjoint to a fully faithful functor `R`, and let `K` be a diagram shape
such that `P` has colimits of shape `K` and `L ≫ R` preserves them. Then `R` preserves colimits of
shape `K`. -/
theorem IsQuasicategoryLeftAdjoint.isColimitDiagram_comp_right {P X K : SSet.{v}}
    {L : P ⟶ X} {R : X ⟶ P} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R)
    (hP : ∀ d : K ⟶ P, ∃ c : simplicialRightCone K ⟶ P,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hLR : ∀ c : simplicialRightCone K ⟶ P, IsColimitDiagram c → IsColimitDiagram (c ≫ L ≫ R))
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ R) := by
  obtain ⟨M, -, -⟩ := id adj
  have : P.Quasicategory := M.sourceQuasicategory
  have : X.Quasicategory := M.targetQuasicategory
  obtain ⟨b, hb, hbcolim⟩ := hP ((simplicialRightConeDiagram.app K ≫ c) ≫ R)
  obtain ⟨-, -, -, F, hF, hF₀, -, h, h'⟩ :=
    adj.localizationColimit hR (simplicialRightConeDiagram.app K ≫ c) b hb hbcolim
  let b' : simplicialRightCone K ⟶ X := SSet.ι₁ ≫ F
  have hbb' : AreHomotopic (b ≫ L) b' := by
    refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      ((congrArg functionSpaceIsoClass hF₀).symm.trans ?_)
    exact functionSpaceIsoClass_eq_of_cylinder F fun t ↦ (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff F).1 hF t)
  have hb'R : IsColimitDiagram (b' ≫ R) :=
    (isColimitDiagram_iff_of_areHomotopic (hbb'.comp_right R)).1 (by
      rw [Category.assoc]; exact hLR b hbcolim)
  obtain ⟨H, h₀, h₁⟩ := exists_joinInterval_of_isColimitDiagram b' c h rfl h'
  have hH := apexEquivalence_of_colimitCones H (h₀ ▸ h') (h₁ ▸ hc)
  have hHR' : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ H ≫ R)))) := by
    have h := (isIso_homMk_iff_nonempty_invStruct _).1 hH
    exact (isIso_homMk_iff_nonempty_invStruct _).2 (h.map fun I ↦ (I.map R).ofEq rfl)
  have hHR := colimitCones_iff_of_apexEquivalence (H ≫ R) hHR'
  have e₀ : joinIntervalConeInclusion K 0 ≫ H ≫ R = b' ≫ R :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ R) h₀)
  have e₁ : joinIntervalConeInclusion K 1 ≫ H ≫ R = c ≫ R :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ R) h₁)
  exact (congrArg IsColimitDiagram e₁).mp (hHR.1 ((congrArg IsColimitDiagram e₀).mpr hb'R))

/-! ### Recognition and invariance of ∞-topoi -/

/-- The underlying simplicial set of an ∞-topos is a quasicategory. -/
theorem IsInfinityTopos.quasicategory_ambient {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : X.Quasicategory := by
  obtain ⟨_, _, _, _, ⟨M, -, -⟩, -⟩ := hX
  exact M.targetQuasicategory

/-- An ∞-topos has small colimits. -/
theorem IsInfinityTopos.admitsSmallColimits {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : AdmitsSmallColimits.{u} X := by
  obtain ⟨C, _, L, R, adj, hR, -⟩ := hX
  exact adj.admitsSmallColimits hR (admitsSmallColimits_presheaves C)

/-- **Recognition of ∞-topoi.** Let `F : 𝒫(S) ⟶ Q` be an equivalence, where `S` is a small
quasicategory, and let `L : Q ⟶ X` be a left exact functor with a fully faithful right adjoint which
preserves `κ`-filtered colimits. Then `X` is an ∞-topos. -/
theorem isInfinityTopos_of_presheafEquivalence {S : SSet.{u}} [S.Quasicategory]
    {Q X : SSet.{max (u + 1) v}} [Q.Quasicategory] [X.Quasicategory]
    {F : PresheafAmbient.presheaves.{u, v} S ⟶ Q} (hF : categoricalEquivalences F)
    {L : Q ⟶ X} {R : X ⟶ Q} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) (hL : IsLeftExact L) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular)
    (hRκ : ∀ {K : SSet.{max (u + 1) v}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ X, IsColimitDiagram c → IsColimitDiagram (c ≫ R)) :
    IsInfinityTopos.{u, v} X := by
  obtain ⟨G, h₁, h₂⟩ := exists_homotopyInverse hF
  have hG : categoricalEquivalences G := (categoricalEquivalences_iff_exists_inverse G).2 ⟨F,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩
  have adj' := isQuasicategoryLeftAdjoint_comp _ _ _ _
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂) adj
  refine ⟨S, inferInstance, F ≫ L, R ≫ G, adj',
    hR.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hG)).1,
    IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ hF)) hL, κ, inferInstance, inferInstance, hκ,
    fun _ d ↦ admitsSmallColimits_presheaves S d, fun hK c hc ↦ ?_⟩
  have h := (isColimitDiagram_comp_iff_of_categoricalEquivalences hG _).2
    (hRκ hK _ (adj'.isColimitDiagram_comp c hc))
  exact (congrArg IsColimitDiagram (show c ≫ (F ≫ L) ≫ R ≫ G = ((c ≫ F ≫ L) ≫ R) ≫ G by
    simp only [Category.assoc])).mpr h

/-- An ∞-category which is equivalent to an ∞-topos is an ∞-topos. -/
theorem IsInfinityTopos.of_categoricalEquivalences {X Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hX : IsInfinityTopos.{u, v} X) {e : X ⟶ Y} (he : categoricalEquivalences e) :
    IsInfinityTopos.{u, v} Y := by
  have := hX.quasicategory_ambient
  obtain ⟨C, _, L, R, adj, hR, hL, κ, hκ⟩ := hX
  obtain ⟨s, h₁, h₂⟩ := exists_homotopyInverse he
  have hs : categoricalEquivalences s := (categoricalEquivalences_iff_exists_inverse s).2 ⟨e,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩
  refine isInfinityTopos_of_presheafEquivalence (categoricalEquivalences.id_mem _)
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ adj
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id h₁ h₂))
    (SimplicialMap.IsFullyFaithful.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hs)).1 hR)
    (hL.comp (isLeftExact_of_isCategoricalEquivalence (.of_categoricalEquivalences _ he)))
    hκ.isRegular fun hK c hc ↦ ?_
  refine (congrArg IsColimitDiagram (Category.assoc c s R)).mp ?_
  exact adj.isColimitDiagram_comp_right hR (hκ.exists_colimit hK) (hκ.preserves_colimit hK) _
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences hs c).2 hc)

/-! ### Slices -/

private theorem isInfinityTopos_slice_of_mono {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {B : SSet.{u}} (i : X ⟶ PresheafAmbient.presheaves.{u, u + 1} B) [Mono i] (y : X _⦋0⦌) :
    IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
  have := hX.quasicategory_ambient
  have hXc : AdmitsSmallColimits.{u} X := hX.admitsSmallColimits
  obtain ⟨C, _, L, R, adj, hR, hL, κ, hκ⟩ := hX
  let y₀ : (Δ[0] : SSet.{u + 1}) ⟶ X := SSet.const y
  let q := simplicialOvercategoryProjection y₀
  have hq : IsRightFibration q := isRightFibration_simplicialOvercategoryProjection y₀
  have := quasicategory_simplicialOvercategory y₀
  have := hq.quasicategory_pullback L
  have hLc : PreservesSmallColimits.{u} L := fun c hc ↦ adj.isColimitDiagram_comp c hc
  have hEc : AdmitsSmallColimits.{u} (simplicialOvercategory y₀) :=
    admitsSmallColimits_diagramSlice (@hXc) y₀
  have hqc : PreservesSmallColimits.{u} q :=
    preservesSmallColimits_simplicialOvercategoryProjection (@hXc) y₀
  have hPc : AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u, u + 1} C) :=
    admitsSmallColimits_presheaves C
  have hq' : IsRightFibration (pullback.snd q L) := (isRightFibration_iff_rightFibrations _).2
    (LeanFormalizations.Quasicategories.rightFibrations.of_isPullback
      (IsPullback.of_hasPullback q L) ((isRightFibration_iff_rightFibrations _).1 hq))
  -- The fibre product of the slice with the presheaves is an ∞-category of presheaves.
  have : FunctorToTypes.Small.{u}
      (relativeLink ((PresheafAmbient.yoneda.{u, u + 1} C ≫ L) ≫ i)
        (SSet.const (i.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 1}) ⟶ _)) :=
    small_relativeLink_presheaves _ _ _ _
  have := small_relativeLink_of_mono (PresheafAmbient.yoneda.{u, u + 1} C ≫ L) i y this
  obtain ⟨S, _, F, -, hF⟩ := exists_presheafEquivalence_pullback C (@hXc) (@hLc) y
  obtain ⟨R', adj', hR', hcomp⟩ := adj.exists_rightAdjoint_pullback_fst hR hq
  have hS : IsInfinityTopos.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} S) :=
    isInfinityTopos_of_iso_presheaves (uliftFunctorSelfIso.{u + 1} (presheaves S)).symm
  have hQ : IsInfinityTopos.{u, u + 1} (pullback q L) := hS.of_categoricalEquivalences hF
  refine isInfinityTopos_of_presheafEquivalence hF adj' hR' ?_ hκ.isRegular fun {K} _ hK c hc ↦ ?_
  · -- Left exactness.
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_) _).2 fun K _ c hc ↦ ?_
    · obtain ⟨r, hr, hrlim⟩ := hQ.connectivityAmbient.exists_isLimitDiagram K p
      refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨r, hr⟩, ?_⟩
      rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    · obtain ⟨e, he⟩ := (isRepresentableRightFibration_pointOvercategory y).2
      refine isLimitDiagram_comp_pullback_fst hL hq (adj'.isFinal_map he) ?_ c hc
      have h := (isLimitDiagram_iff_of_areHomotopic
        ((adj'.areHomotopic_counit hR').comp_left (SSet.const e))).2
          (by rw [Category.comp_id]; exact (isFinal_iff_constCone e).1 he)
      rw [SSet.const_comp] at h
      exact (isFinal_iff_constCone _).2 h
  · -- Accessibility.
    have h₁ : IsColimitDiagram ((c ≫ R') ≫ pullback.snd q L) := by
      refine (congrArg IsColimitDiagram (Category.assoc c R' (pullback.snd q L))).mpr
        ((isColimitDiagram_iff_of_areHomotopic (hcomp.comp_left c)).2
          ((congrArg IsColimitDiagram (Category.assoc c q R)).mp ?_))
      exact adj.isColimitDiagram_comp_right hR (hκ.exists_colimit hK) (hκ.preserves_colimit hK) _
        (hqc c hc)
    obtain ⟨b, hb, hbcolim, hbcolim'⟩ := exists_isColimitDiagram_pullback (K := K) hq (@hEc) (@hqc)
      (@hPc) (@hLc) (simplicialRightConeDiagram.app K ≫ c ≫ R')
    exact isColimitDiagram_of_comp_isRightFibration hq' hb hbcolim hbcolim' h₁

/-- **HTT Proposition 6.3.5.1(1).** Let `X` be an ∞-topos and let `y` be an object of `X`. Then the
slice `X_{/y}` is an ∞-topos. -/
theorem isInfinityTopos_simplicialOvercategory {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (y : X _⦋0⦌) :
    IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
  have := hX.quasicategory_ambient
  obtain ⟨C, _, L, R, adj, hR, -⟩ := id hX
  -- Replace `X` by a full subcategory of presheaves, whose comma categories are small.
  let D : SSet.{u + 1} := essentialImageSubcategory R
  have : D.Quasicategory := fullSubcategory_quasicategory _
  let ρ : X ⟶ D := toEssentialImage R
  have hρ : categoricalEquivalences ρ := categoricalEquivalences_toEssentialImage hR
  have h := isInfinityTopos_slice_of_mono (hX.of_categoricalEquivalences hρ)
    (essentialImageSubcategory R).ι (ρ.app (Opposite.op ⦋0⦌) y)
  have he := categoricalEquivalences_simplicialOvercategoryPostcomp
    (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) ρ hρ
  rw [← SSet.const_comp] at h
  have := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have := quasicategory_simplicialOvercategory ((SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ ρ)
  obtain ⟨s, h₁, h₂⟩ := exists_homotopyInverse he
  exact h.of_categoricalEquivalences ((categoricalEquivalences_iff_exists_inverse s).2 ⟨_,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩)

end

end HigherToposTheory
