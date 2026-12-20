module

public import HigherToposTheory.Chapter4.GeneralLeftKanExtension

import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences

/-!
# Independence of the left Kan extension factorization

[HTT Proposition 4.3.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=304),
April 9, 2017, printed p. 286. The pointwise condition on the prescribed shape
uses the quasicategorical setting of Definition 4.3.2.2 and Lemma 4.3.2.6(2).
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open LeftKanExtension PointwiseKanExtension

/-- A categorical equivalence of quasicategories over the interval preserves and
reflects the pointwise left Kan condition from the strict zero fiber. -/
theorem isLeftKanFromZeroFiber_iff_of_equivalence
    {Q Q' D : SSet.{u}} [Q.Quasicategory] [Q'.Quasicategory] [D.Quasicategory]
    {p : Q ⟶ Δ[1]} {q : Q' ⟶ Δ[1]} {r : Q ⟶ Q'} (over : r ≫ q = p)
    (hr : categoricalEquivalences r) (G : Q' ⟶ D) :
    IsLeftKanFromZeroFiber p (r ≫ G) ↔ IsLeftKanFromZeroFiber q G := by
  let r₀ : zeroFiber p ⟶ zeroFiber q :=
    pullback.lift (zeroFiberInclusion p ≫ r) (pullback.snd p zeroEndpoint) (by
      rw [Category.assoc, over, pullback.condition])
  have hfst : r₀ ≫ zeroFiberInclusion q = zeroFiberInclusion p ≫ r :=
    pullback.lift_fst _ _ _
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  have hr₀ : categoricalEquivalences r₀ := categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback p zeroEndpoint).flip
    (IsPullback.of_hasPullback q zeroEndpoint).flip
    (categoricalFibrations_le_quasicategoryIsofibrations _ (categoricalFibrations_toInterval p))
    (categoricalFibrations_le_quasicategoryIsofibrations _ (categoricalFibrations_toInterval q))
    (by simp) (by simpa using over.symm)
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) hr
    (by simp [r₀]) hfst
  let rFull : (fullSubcategory Q (zeroVertices p) : SSet.{u}) ⟶
      (fullSubcategory Q' (zeroVertices q) : SSet.{u}) :=
    (zeroFiberIsoFullSubcategory p).inv ≫ r₀ ≫ (zeroFiberIsoFullSubcategory q).hom
  have hrFull : categoricalEquivalences rFull := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences.comp_mem _ _ hr₀
      (categoricalEquivalences.of_isIso _))
  have hFull : (fullSubcategory Q (zeroVertices p)).ι ≫ r =
      rFull ≫ (fullSubcategory Q' (zeroVertices q)).ι := by
    simp [rFull, hfst, Category.assoc]
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  rw [isLeftKanFromZeroFiber_iff_pointwise, isLeftKanFromZeroFiber_iff_pointwise]
  simpa only [terminal.comp_from] using
    (isPointwiseRelativeLeftKanExtension_iff_of_categoricalEquivalences
      (F := r ≫ G) (F' := G)
      (d := 𝟙 D) (e := 𝟙 (⊤_ SSet.{u})) (p := terminal.from D) (p' := terminal.from D)
      hFull (by simp) (by simp) hrFull hr (categoricalEquivalences.id_mem _)
      (categoricalEquivalences.id_mem _))

/-- **HTT Proposition 4.3.3.4.** A left Kan extension along `δ` factors through
a prescribed monomorphic categorical equivalence to a quasicategory over the
interval, with the resulting diagram left Kan from the strict zero fiber. -/
theorem IsLeftKanExtensionAlong.exists_factorization_diagram
    {K K' Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    {δ : K ⟶ K'} {F : LeftExtensionCylinder δ ⟶ D} (hF : IsLeftKanExtensionAlong F)
    (p : Q ⟶ Δ[1]) (j : LeftExtensionCylinder δ ⟶ Q) [Mono j]
    (hj : categoricalEquivalences j) (over : j ≫ p = LeftExtensionCylinder.projection δ) :
    ∃ G : Q ⟶ D, j ≫ G = F ∧ IsLeftKanFromZeroFiber p G := by
  obtain ⟨w⟩ := hF
  let : w.shape.Quasicategory := w.quasicategory
  let sq : CommSq w.fromCylinder j w.projection p := ⟨w.overInterval.trans over.symm⟩
  obtain ⟨l⟩ := (((categoricalFibrations_toInterval w.projection) _
    ⟨show Mono j from inferInstance, hj⟩).sq_hasLift sq).exists_lift
  have hl : categoricalEquivalences l.l := categoricalEquivalences.of_precomp _ _ hj
    (l.fac_left.symm ▸ w.categoricalEquivalence)
  refine ⟨l.l ≫ w.diagram, ?_,
    (isLeftKanFromZeroFiber_iff_of_equivalence l.fac_right hl w.diagram).2 w.isLeftKan⟩
  rw [← Category.assoc, l.fac_left, w.fac]

end HigherToposTheory
