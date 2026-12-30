module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.EssentiallySmallInfinityCategories

import HigherToposTheory.Chapter2.MinimalQuasicategoryIsomorphisms
import HigherToposTheory.Chapter5.CoherentHomotopyFibers
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Essential `κ`-smallness of homotopy retracts

A step in the proof of the last paragraph of
[HTT Proposition 5.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=439)
(April 9, 2017, printed pp. 419–421).

Let `C` and `D` be quasicategories, with maps `i : C ⟶ D` and `r : D ⟶ C`. If `i ≫ r` is
homotopic to `𝟙 C` (`AreHomotopic`, an invertible homotopy in `Fun(C, C)`) and `D` is
essentially `κ`-small, then `C` is essentially `κ`-small for the same cardinal `κ`
(`isEssentiallyKappaSmall_of_homotopyRetract`). It suffices that `i ≫ r` be a categorical
equivalence (`isEssentiallyKappaSmall_of_retractCompositeEquivalence`).

The proof uses minimal models. Let `m : M ⟶ C` be a categorical equivalence from a minimal
quasicategory `M`, and let `q : Q ⟶ D` be a categorical equivalence from a `κ`-small
quasicategory `Q`. Choose homotopy inverses `m'` and `q'`. Then the maps
`a := m ≫ i ≫ q' : M ⟶ Q` and `b := q ≫ r ≫ m' : Q ⟶ M` satisfy `a ≫ b ≃ 𝟙 M`. Since `M` is
minimal, `a ≫ b` is an isomorphism, so `a` is a monomorphism, and `M` is `κ`-small. No
regularity of `κ` is used.

An ordinary simplicial homotopy is not enough: the collapse `Δ[1] ⟶ Δ[0]` followed by the
vertex `0` is related to `𝟙 Δ[1]` by a one-sided homotopy, but `Δ[1]` is not essentially
`2`-small while `Δ[0]` is (see `Examples/EssentiallySmallHomotopyRetracts.lean`).
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories (IsKappaSmall)

universe u v

namespace HigherToposTheory.EssentiallySmallInfinityCategories

/-- **Homotopy retracts of essentially `κ`-small quasicategories** (a step in the proof of HTT
Proposition 5.4.1.2). If `i ≫ r` is homotopic to the identity of `C` and `D` is essentially
`κ`-small, then `C` is essentially `κ`-small for the same `κ`. -/
theorem isEssentiallyKappaSmall_of_homotopyRetract
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} (i : C ⟶ D) (r : D ⟶ C)
    (h : AreHomotopic (i ≫ r) (𝟙 C))
    (hD : IsEssentiallyKappaSmall D κ) :
    IsEssentiallyKappaSmall C κ := by
  apply (isEssentiallyKappaSmall_iff_forall_minimalModel C κ).2
  intro M m hM hm
  let : M.Quasicategory := (SSet.quasicategory_iff_innerFibration M).2 hM.1
  obtain ⟨Q, q, hQ, hsmall, hq⟩ := hD
  let : Q.Quasicategory := hQ
  obtain ⟨m', hmm', -⟩ :=
    (SSet.categoricalEquivalences_iff_exists_inverse m).1 hm.categoricalEquivalences
  obtain ⟨q', -, hq'q⟩ :=
    (SSet.categoricalEquivalences_iff_exists_inverse q).1 hq.categoricalEquivalences
  have hmhom : AreHomotopic (m ≫ m') (𝟙 M) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hmm'
  have hqhom : AreHomotopic (q' ≫ q) (𝟙 D) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hq'q
  let a : M ⟶ Q := m ≫ i ≫ q'
  let b : Q ⟶ M := q ≫ r ≫ m'
  have h₁ : AreHomotopic (a ≫ b) (m ≫ i ≫ r ≫ m') := by
    simpa only [a, b, Category.assoc, Category.id_comp, Category.comp_id] using
      (hqhom.comp_left (m ≫ i)).comp_right (r ≫ m')
  have h₂ : AreHomotopic (m ≫ i ≫ r ≫ m') (m ≫ m') := by
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
      (h.comp_left m).comp_right m'
  have hab : AreHomotopic (a ≫ b) (𝟙 M) := h₁.trans (h₂.trans hmhom)
  have hcat : categoricalEquivalences (a ≫ b) :=
    categoricalEquivalences_of_isoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hab).symm
      (SSet.categoricalEquivalences.of_isIso (𝟙 M))
  have : IsIso (a ≫ b) :=
    hM.isIso_of_isCategoricalEquivalence hM
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hcat)
  have : Mono a := mono_of_mono a b
  exact hsmall.of_mono a

/-- **Retracts up to a categorical equivalence.** If `i ≫ r` is a categorical equivalence and
`D` is essentially `κ`-small, then `C` is essentially `κ`-small for the same `κ`. -/
theorem isEssentiallyKappaSmall_of_retractCompositeEquivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} (i : C ⟶ D) (r : D ⟶ C)
    (h : SimplicialMap.IsCategoricalEquivalence (i ≫ r))
    (hD : IsEssentiallyKappaSmall D κ) :
    IsEssentiallyKappaSmall C κ := by
  obtain ⟨s, hs, -⟩ :=
    (SSet.categoricalEquivalences_iff_exists_inverse (i ≫ r)).1 h.categoricalEquivalences
  have hh : AreHomotopic ((i ≫ r) ≫ s) (𝟙 C) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs
  exact isEssentiallyKappaSmall_of_homotopyRetract i (r ≫ s)
    (by simpa only [Category.assoc] using hh) hD

/-- The variant of `isEssentiallyKappaSmall_of_retractCompositeEquivalence` stated with the
morphism property `categoricalEquivalences`. -/
theorem isEssentiallyKappaSmall_of_retract_categoricalEquivalences
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {κ : Cardinal.{v}} (i : C ⟶ D) (r : D ⟶ C)
    (h : categoricalEquivalences (i ≫ r))
    (hD : IsEssentiallyKappaSmall D κ) :
    IsEssentiallyKappaSmall C κ :=
  isEssentiallyKappaSmall_of_retractCompositeEquivalence i r
    (.of_categoricalEquivalences _ h) hD

end HigherToposTheory.EssentiallySmallInfinityCategories
