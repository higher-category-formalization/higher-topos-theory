module

public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter6.TopologicalStronglySaturated

import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.LocalizationColimits
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.TopologicalLocalizations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion

/-!
# Topological localizations of localic ∞-topoi

[HTT Proposition 6.4.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=675). Let `X` be an
`n`-localic ∞-topos. Then any topological localization of `X` is also `n`-localic.

`LocalicStableUnderTopologicalLocalization n` is this statement, for finite `n`, with
`n`-localic ∞-topoi as in `IsLocalic` (Definition 6.4.5.8) and topological localizations as in
`IsTopologicalLocalization` (Definition 6.2.1.4).

The printed proof uses the characterization obtained in the proof of Proposition 6.4.5.7: `X` is
`n`-localic if and only if it is equivalent to a topological localization of `𝒫(C)` for a small
`n`-category `C` which admits finite limits. It then observes that a topological localization of a
topological localization of `𝒫(C)` is again one. This file formalizes that argument relative to
two explicit, named inputs, both of which are proved in the Book:

- `LocalicPresheafCharacterization n`: the characterization above, with the equivalence absorbed
  into the localization functor `𝒫(C) ⟶ X`. It is proved downstream, as
  `localicPresheafCharacterization` in
  `HigherToposTheory.Chapter6.LocalicPresheafCharacterization`, using Lemma 6.4.5.5,
  Lemma 6.4.5.6, the implication (2) ⇒ (1) of Theorem 6.4.1.5, and Corollary 6.2.1.6.
- `PresheafTopologicalInvertedArrowsCompose`: for topological localizations
  `L₀ : 𝒫(C) ⟶ X` and `L : X ⟶ X'`, the class of morphisms inverted by `L₀ ≫ L` is a topological
  strongly saturated class. This is the remaining part of "it is clear that any topological
  localization of `X` has the same property".

The other half of that composition step is proved here: localization functors compose
(`IsLocalizationFunctor.comp`), so `IsTopologicalLocalization.comp` reduces composition of
topological localizations to the inverted-arrow condition.

`localicStableUnderTopologicalLocalization_of_characterization` derives
`LocalicStableUnderTopologicalLocalization n` from these two inputs.
`localicStableUnderTopologicalLocalization` in
`HigherToposTheory.Chapter6.LocalicPresheafCharacterization` is the resulting unconditional
Proposition 6.4.5.9 for finite `n`; `isInfinityTopos_of_isTopologicalLocalization` there is the
case `n = ∞`.

Two of the three conditions in `PresheafTopologicalInvertedArrowsCompose` are proved here: the
morphisms inverted by `L₀ ≫ L` form a strongly saturated class
(`isStronglySaturated_invertedArrows_comp_presheaves`, from HTT Remark 5.5.4.10) which is stable
under pullback (`isPullbackStable_invertedArrows_comp_presheaves`, from the left exactness part of
HTT Corollary 6.2.1.6). The remaining condition, generation by monomorphisms, is
`PresheafTopologicalInvertedArrowsMonomorphismGenerated`, proved as
`presheafTopologicalInvertedArrowsMonomorphismGenerated` with the tools of
`HigherToposTheory.Chapter6.StronglySaturatedReflections`;
`presheafTopologicalInvertedArrowsCompose_of_monomorphismGenerated` assembles the three. So
`PresheafTopologicalInvertedArrowsCompose` holds (`presheafTopologicalInvertedArrowsCompose`), and
`localicStableUnderTopologicalLocalization_of_presheafCharacterization` derives
Proposition 6.4.5.9 from `LocalicPresheafCharacterization n` alone.
-/

public section

open CategoryTheory SSet Opposite
open scoped Simplicial

universe u v w

namespace HigherToposTheory

set_option linter.checkUnivs false in
/-- **The statement of HTT Proposition 6.4.5.9** for finite `n`. If `X` is an `n`-localic
∞-topos and `L : X ⟶ X'` is a topological localization, then `X'` is an `n`-localic ∞-topos. -/
@[expose] def LocalicStableUnderTopologicalLocalization (n : ℕ) : Prop :=
  ∀ (X X' : SSet.{max (u + 1) v}) (hX : IsLocalic.{u, v} n X) (L : X ⟶ X'),
    let : X.Quasicategory := hX.isInfinityTopos.quasicategory
    IsTopologicalLocalization.{max (u + 1) v, u} L → IsLocalic.{u, v} n X'

/-! ### Composition of localizations -/

/-- Localization functors compose: if `L₀ ⊣ R₀` and `L ⊣ R` with `R₀` and `R` fully faithful, then
`L₀ ≫ L ⊣ R ≫ R₀` (HTT Proposition 5.2.2.6) and `R ≫ R₀` is fully faithful. -/
theorem IsLocalizationFunctor.comp {A B D : SSet.{w}} {L₀ : A ⟶ B} {L : B ⟶ D}
    (h₀ : IsLocalizationFunctor L₀) (h : IsLocalizationFunctor L) :
    IsLocalizationFunctor (L₀ ≫ L) := by
  obtain ⟨R₀, hAdj₀, hR₀⟩ := h₀
  obtain ⟨R, hAdj, hR⟩ := h
  exact ⟨R ≫ R₀, isQuasicategoryLeftAdjoint_comp L₀ L R₀ R hAdj₀ hAdj, SimplicialMap.IsFullyFaithful.comp hR hR₀⟩

/-- A morphism is inverted by `L₀ ≫ L` exactly when its image under `L₀` is inverted by `L`. -/
theorem mem_invertedArrows_comp_iff {A B D : SSet.{w}} (L₀ : A ⟶ B) (L : B ⟶ D)
    (f : (Δ[1] : SSet.{w}) ⟶ A) :
    f ∈ invertedArrows (L₀ ≫ L) ↔ f ≫ L₀ ∈ invertedArrows L := by
  change Nonempty _ ↔ Nonempty _
  rw [Category.assoc]

/-- The composite of localization functors whose composite inverts a topological strongly
saturated class of morphisms is a topological localization. -/
theorem IsTopologicalLocalization.comp {A B D : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    {L₀ : A ⟶ B} {L : B ⟶ D} (h₀ : IsLocalizationFunctor L₀) (h : IsLocalizationFunctor L)
    (hS : IsTopologicalStronglySaturated.{w, u} (invertedArrows (L₀ ≫ L))) :
    IsTopologicalLocalization.{w, u} (L₀ ≫ L) :=
  ⟨h₀.comp h, hS⟩

/-! ### The proof of Proposition 6.4.5.9 from the presheaf characterization -/

set_option linter.checkUnivs false in
/-- **The characterization of `n`-localic ∞-topoi from the proof of HTT Proposition 6.4.5.7**, as
used in the proof of Proposition 6.4.5.9, for finite `n`: `X` is `n`-localic if and only if there
are a small `n`-category `C` which admits finite limits and a topological localization
`𝒫(C) ⟶ X`. -/
@[expose] def LocalicPresheafCharacterization (n : ℕ) : Prop :=
  ∀ X : SSet.{max (u + 1) v}, IsLocalic.{u, v} n X ↔
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory n C ∧ AdmitsFiniteColimits C.op ∧
      ∃ L : PresheafAmbient.presheaves.{u, v} C ⟶ X,
        IsTopologicalLocalization.{max (u + 1) v, u} L

set_option linter.checkUnivs false in
/-- **Composition of topological localizations of `𝒫(C)`, inverted-arrow part.** For a small
∞-category `C` and topological localizations `L₀ : 𝒫(C) ⟶ X` and `L : X ⟶ X'`, the morphisms of
`𝒫(C)` inverted by `L₀ ≫ L` form a topological strongly saturated class. Together with
`IsLocalizationFunctor.comp`, this says that `L₀ ≫ L` is a topological localization. -/
@[expose] def PresheafTopologicalInvertedArrowsCompose : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (X X' : SSet.{max (u + 1) v}) [X.Quasicategory]
    (L₀ : PresheafAmbient.presheaves.{u, v} C ⟶ X) (L : X ⟶ X'),
    IsTopologicalLocalization.{max (u + 1) v, u} L₀ →
      IsTopologicalLocalization.{max (u + 1) v, u} L →
        IsTopologicalStronglySaturated.{max (u + 1) v, u} (invertedArrows (L₀ ≫ L))

/-- Under `PresheafTopologicalInvertedArrowsCompose`, a topological localization of a topological
localization of `𝒫(C)` is a topological localization of `𝒫(C)`. -/
theorem isTopologicalLocalization_comp_of_presheafTopologicalInvertedArrowsCompose
    (hcomp : PresheafTopologicalInvertedArrowsCompose.{u, v}) {C : SSet.{u}} [C.Quasicategory]
    {X X' : SSet.{max (u + 1) v}} [X.Quasicategory]
    {L₀ : PresheafAmbient.presheaves.{u, v} C ⟶ X} {L : X ⟶ X'}
    (h₀ : IsTopologicalLocalization.{max (u + 1) v, u} L₀)
    (h : IsTopologicalLocalization.{max (u + 1) v, u} L) :
    IsTopologicalLocalization.{max (u + 1) v, u} (L₀ ≫ L) :=
  IsTopologicalLocalization.comp h₀.1 h.1 (hcomp C X X' L₀ L h₀ h)

/-- **HTT Proposition 6.4.5.9, conditional form**, for finite `n`: from the characterization of
`n`-localic ∞-topoi in the proof of Proposition 6.4.5.7 and the inverted-arrow part of composing
topological localizations: following the printed proof, write `X` as a topological localization
`L₀ : 𝒫(C) ⟶ X`; then `L₀ ≫ L` exhibits `X'` as a topological localization of `𝒫(C)`. -/
theorem localicStableUnderTopologicalLocalization_of_characterization {n : ℕ}
    (hchar : LocalicPresheafCharacterization.{u, v} n)
    (hcomp : PresheafTopologicalInvertedArrowsCompose.{u, v}) :
    LocalicStableUnderTopologicalLocalization.{u, v} n := by
  intro X X' hX L _ hL
  obtain ⟨C, hC, hCn, hCfin, L₀, hL₀⟩ := (hchar X).1 hX
  exact (hchar X').2 ⟨C, hC, hCn, hCfin, L₀ ≫ L,
    isTopologicalLocalization_comp_of_presheafTopologicalInvertedArrowsCompose hcomp hL₀ hL⟩

/-! ### Composition of topological localizations of `𝒫(C)`: saturation and pullback stability -/

/-- The morphisms inverted by `L₀ ≫ L` are the preimage under `L₀` of those inverted by `L`. -/
theorem invertedArrows_comp_eq_preimage {A B D : SSet.{w}} (L₀ : A ⟶ B) (L : B ⟶ D) :
    invertedArrows (L₀ ≫ L) = (· ≫ L₀) ⁻¹' invertedArrows L :=
  Set.ext fun f ↦ mem_invertedArrows_comp_iff L₀ L f

/-- For a localization `L₀ : 𝒫(C) ⟶ X` and any functor `L : X ⟶ X'` whose inverted morphisms
form a strongly saturated class, the morphisms inverted by `L₀ ≫ L` form a strongly saturated
class: `L₀` preserves small colimits (HTT Proposition 5.2.3.5), `X` has small colimits
(HTT Remark 5.2.7.5), and preimages of strongly saturated classes under small-colimit-preserving
functors are strongly saturated (HTT Remark 5.5.4.10). -/
theorem isStronglySaturated_invertedArrows_comp_presheaves {C : SSet.{u}}
    {X X' : SSet.{max (u + 1) v}} [X.Quasicategory]
    {L₀ : PresheafAmbient.presheaves.{u, v} C ⟶ X} {L : X ⟶ X'}
    (h₀ : IsLocalizationFunctor L₀)
    (h : LocalEquivalences.IsStronglySaturated.{max (u + 1) v, u} (invertedArrows L)) :
    LocalEquivalences.IsStronglySaturated.{max (u + 1) v, u} (invertedArrows (L₀ ≫ L)) := by
  obtain ⟨R₀, hAdj₀, hR₀⟩ := id h₀
  have hP : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u, v} C) :=
    admitsSmallColimits_presheaves C
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj₀; exact M.sourceQuasicategory
  have hX : PresheafAmbient.AdmitsSmallColimits.{u} X := fun d ↦
    h₀.hasColimitsOfShape (fun p ↦ hP p) d
  have hL₀ : PresheafAmbient.PreservesSmallColimits.{u} L₀ := fun q hq ↦
    hAdj₀.isColimitDiagram_comp q hq
  rw [invertedArrows_comp_eq_preimage]
  exact LocalEquivalences.IsStronglySaturated.preimage L₀ hP hX hL₀ h

/-- For a topological localization `L₀ : 𝒫(C) ⟶ X` and any functor `L : X ⟶ X'` whose inverted
morphisms are stable under pullback, the morphisms inverted by `L₀ ≫ L` are stable under
pullback: `L₀` is left exact (HTT Corollary 6.2.1.6), so it carries pullback squares of `𝒫(C)`
to pullback squares of `X`. -/
theorem isPullbackStable_invertedArrows_comp_presheaves {C : SSet.{u}} [C.Quasicategory]
    {X X' : SSet.{max (u + 1) v}} [X.Quasicategory]
    {L₀ : PresheafAmbient.presheaves.{u, v} C ⟶ X} {L : X ⟶ X'}
    (h₀ : IsTopologicalLocalization.{max (u + 1) v, u} L₀)
    (h : IsPullbackStableArrowClass (invertedArrows L)) :
    IsPullbackStableArrowClass (invertedArrows (L₀ ≫ L)) := by
  have hP := PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C
  have hLex : IsLeftExact L₀ := isLeftExact_of_isTopologicalLocalization L₀
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hP) h₀
  have hpres := (isLeftExact_iff_preservesFiniteLimitDiagrams hP L₀).1 hLex
  rw [isPullbackStable_invertedArrows_iff] at h ⊢
  intro σ hσ hf
  rw [mem_invertedArrows_comp_iff, Category.assoc] at hf ⊢
  refine h (σ ≫ L₀) ?_ hf
  have hσL := hpres (Λ[2, 2] : SSet.{max (u + 1) v}) (horn22LeftConeIsoSquare.hom ≫ σ) hσ
  rw [Category.assoc] at hσL
  exact hσL

set_option linter.checkUnivs false in
/-- **Composition of topological localizations of `𝒫(C)`, monomorphism-generation part.** For a
small ∞-category `C` and topological localizations `L₀ : 𝒫(C) ⟶ X` and `L : X ⟶ X'`, the
morphisms of `𝒫(C)` inverted by `L₀ ≫ L` are generated, as a strongly saturated class, by a class
of monomorphisms (condition (1) of HTT Definition 6.2.1.4). -/
@[expose] def PresheafTopologicalInvertedArrowsMonomorphismGenerated : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (X X' : SSet.{max (u + 1) v}) [X.Quasicategory]
    (L₀ : PresheafAmbient.presheaves.{u, v} C ⟶ X) (L : X ⟶ X'),
    IsTopologicalLocalization.{max (u + 1) v, u} L₀ →
      IsTopologicalLocalization.{max (u + 1) v, u} L →
        ∃ M : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ PresheafAmbient.presheaves.{u, v} C),
          M ⊆ invertedArrows (L₀ ≫ L) ∧
            M ⊆ monomorphismArrows (PresheafAmbient.presheaves.{u, v} C) ∧
              stronglySaturatedClosure.{max (u + 1) v, u} M = invertedArrows (L₀ ≫ L)

/-- `PresheafTopologicalInvertedArrowsCompose` reduces to its monomorphism-generation part:
strong saturation and pullback stability of the morphisms inverted by `L₀ ≫ L` are proved by
`isStronglySaturated_invertedArrows_comp_presheaves` and
`isPullbackStable_invertedArrows_comp_presheaves`. -/
theorem presheafTopologicalInvertedArrowsCompose_of_monomorphismGenerated
    (hmono : PresheafTopologicalInvertedArrowsMonomorphismGenerated.{u, v}) :
    PresheafTopologicalInvertedArrowsCompose.{u, v} := by
  intro C _ X X' _ L₀ L h₀ h
  exact ⟨isStronglySaturated_invertedArrows_comp_presheaves h₀.1 h.2.stronglySaturated,
    hmono C X X' L₀ L h₀ h, isPullbackStable_invertedArrows_comp_presheaves h₀ h.2.pullbackStable⟩

/-- **HTT Proposition 6.4.5.9, conditional form**, for finite `n`: from the characterization of
`n`-localic ∞-topoi and the monomorphism-generation part of composing topological localizations of
`𝒫(C)`. -/
theorem localicStableUnderTopologicalLocalization_of_monomorphismGenerated {n : ℕ}
    (hchar : LocalicPresheafCharacterization.{u, v} n)
    (hmono : PresheafTopologicalInvertedArrowsMonomorphismGenerated.{u, v}) :
    LocalicStableUnderTopologicalLocalization.{u, v} n :=
  localicStableUnderTopologicalLocalization_of_characterization hchar
    (presheafTopologicalInvertedArrowsCompose_of_monomorphismGenerated hmono)

set_option linter.checkUnivs false in
/-- **Composition of topological localizations of `𝒫(C)`, monomorphism-generation part.** For
topological localizations `L₀ : 𝒫(C) ⟶ X` (with right adjoint `R₀`) and `L : X ⟶ X'`, the class
`S` of morphisms inverted by `L₀ ≫ L` is generated by its monomorphisms. Let `T` be the strongly
saturated class generated by `S ∩ monomorphisms`. It contains the morphisms inverted by `L₀`, which
are generated by monomorphisms, so `f ∈ T ↔ R₀ (L₀ f) ∈ T` by the unit squares. Hence
`{g | R₀ g ∈ T}` is strongly saturated (`IsStronglySaturated.preimage_of_reflection`); it contains
the monomorphisms inverted by `L`, since `R₀` is left exact and `L₀ R₀ m ≃ m`; so it contains every
morphism inverted by `L`. For `f ∈ S` this gives `R₀ (L₀ f) ∈ T`, hence `f ∈ T`. -/
theorem presheafTopologicalInvertedArrowsMonomorphismGenerated :
    PresheafTopologicalInvertedArrowsMonomorphismGenerated.{u, v} := by
  intro C _ X X' _ L₀ L h₀ h
  obtain ⟨R₀, hAdj₀, hR₀⟩ := id h₀.1
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj₀; exact M.sourceQuasicategory
  have hP : PresheafAmbient.AdmitsSmallColimits.{u} (PresheafAmbient.presheaves.{u, v} C) :=
    admitsSmallColimits_presheaves C
  have hX : PresheafAmbient.AdmitsSmallColimits.{u} X := fun d ↦
    IsLocalizationFunctor.hasColimitsOfShape h₀.1 (fun p ↦ hP p) d
  have hL₀ : PresheafAmbient.PreservesSmallColimits.{u} L₀ := fun q hq ↦
    hAdj₀.isColimitDiagram_comp q hq
  have hε : AreHomotopic (R₀ ≫ L₀) (𝟙 X) := hAdj₀.areHomotopic_counit hR₀
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L₀ R₀).1 hAdj₀
  let S := invertedArrows (L₀ ≫ L)
  let T := stronglySaturatedClosure.{max (u + 1) v, u}
    (S ∩ monomorphismArrows (PresheafAmbient.presheaves.{u, v} C))
  have hT : LocalEquivalences.IsStronglySaturated.{max (u + 1) v, u} T := isStronglySaturated_stronglySaturatedClosure _
  have hS : LocalEquivalences.IsStronglySaturated.{max (u + 1) v, u} S :=
    isStronglySaturated_invertedArrows_comp_presheaves h₀.1 h.2.stronglySaturated
  have hinvT : invertedArrows L₀ ⊆ T := by
    rw [← h₀.2.stronglySaturatedClosure_inter_monomorphisms]
    exact (stronglySaturatedClosure_subset_iff hT).2 fun f hf ↦
      subset_stronglySaturatedClosure _ ⟨invertedArrows_subset_invertedArrows_comp L₀ L hf.1, hf.2⟩
  have hU : ∀ f, f ∈ T ↔ f ≫ L₀ ≫ R₀ ∈ T := hT.mem_iff_comp_of_unit η fun x ↦
    hinvT (η.component_mem_invertedArrows hη hR₀ x)
  have hT' := hT.preimage_of_reflection hP hX hL₀ hε hU
  have hXfin := hAdj₀.exists_isInfinityLimit_target hR₀
    (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C))
  have hRlex : IsLeftExact R₀ :=
    hAdj₀.isLeftExact_right (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 hXfin)
  have hM : invertedArrows L ∩ monomorphismArrows X ⊆ (· ≫ R₀) ⁻¹' T := by
    rintro m ⟨hmL, hmM⟩
    apply subset_stronglySaturatedClosure
    refine ⟨?_, ?_⟩
    · change m ≫ R₀ ∈ invertedArrows (L₀ ≫ L)
      rw [mem_invertedArrows_comp_iff, Category.assoc]
      have hiso : Nonempty (HomotopyCategory.mk (arrowVertex (m ≫ R₀ ≫ L₀)) ≅
          HomotopyCategory.mk (arrowVertex m)) := by
        have := (areHomotopic_comp_ihom_map_of_areHomotopic_id hε
          (SSet.const (arrowVertex m) : (Δ[0] : SSet.{max (u + 1) v}) ⟶ _)).nonempty_iso_app
            (stdSimplex.obj₀Equiv.symm 0)
        have hc : (SSet.const (arrowVertex m) : (Δ[0] : SSet.{max (u + 1) v}) ⟶ _).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) = arrowVertex m := by simp
        rwa [NatTrans.comp_app_apply, hc, arrowVertex_ihom_map_app] at this
      have := h.2.stronglySaturated.mem_iff_of_nonempty_iso hiso
      rw [edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex] at this
      exact this.2 hmL
    · have := hRlex.isTruncatedMorphism_map (fun K hK p ↦ hXfin K p) (-1)
        (Edge.mk' (SSet.yonedaEquiv m)) hmM
      refine (isTruncatedMorphism_iff_of_edge ?_).1 this
      change R₀.app _ (SSet.yonedaEquiv m) = SSet.yonedaEquiv (m ≫ R₀)
      rw [SSet.yonedaEquiv_comp]
  have hLT' : invertedArrows L ⊆ (· ≫ R₀) ⁻¹' T := by
    rw [← h.2.stronglySaturatedClosure_inter_monomorphisms]
    exact (stronglySaturatedClosure_subset_iff hT').2 hM
  refine ⟨S ∩ monomorphismArrows _, Set.inter_subset_left, Set.inter_subset_right, ?_⟩
  refine Set.Subset.antisymm ((stronglySaturatedClosure_subset_iff hS).2 Set.inter_subset_left)
    fun f hf ↦ ?_
  have := hLT' ((mem_invertedArrows_comp_iff _ _ f).1 hf)
  exact (hU f).2 (by simpa only [Set.mem_preimage, Category.assoc] using this)

/-- **Composition of topological localizations of `𝒫(C)`, inverted-arrow part**, unconditionally:
for topological localizations `L₀ : 𝒫(C) ⟶ X` and `L : X ⟶ X'`, the morphisms inverted by
`L₀ ≫ L` form a topological strongly saturated class. -/
theorem presheafTopologicalInvertedArrowsCompose :
    PresheafTopologicalInvertedArrowsCompose.{u, v} :=
  presheafTopologicalInvertedArrowsCompose_of_monomorphismGenerated
    presheafTopologicalInvertedArrowsMonomorphismGenerated

/-- **HTT Proposition 6.4.5.9, conditional form**, for finite `n`: from the characterization of
`n`-localic ∞-topoi in the proof of Proposition 6.4.5.7 alone. -/
theorem localicStableUnderTopologicalLocalization_of_presheafCharacterization {n : ℕ}
    (hchar : LocalicPresheafCharacterization.{u, v} n) :
    LocalicStableUnderTopologicalLocalization.{u, v} n :=
  localicStableUnderTopologicalLocalization_of_characterization hchar
    presheafTopologicalInvertedArrowsCompose

end HigherToposTheory
