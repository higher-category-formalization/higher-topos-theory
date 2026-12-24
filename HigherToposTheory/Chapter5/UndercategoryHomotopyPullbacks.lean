module

public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HigherToposTheory.Chapter5.DiagramCorepresentingCones

import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

/-!
# Joyal homotopy pullbacks of undercategories

[HTT Lemma 5.4.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=454)
(April 9, 2017, printed p. 436). For an arbitrary diagram in the upper-left corner
of a Joyal homotopy Cartesian square of quasicategories, the square of the
undercategories of its four images is homotopy Cartesian.

The fibrational cospan and its comparison map come from the Joyal homotopy
pullback model used for HTT Lemma 5.4.5.2. On a strict pullback, maps into the
induced undercategory are obtained by lifting the two join extensions with
their given common restriction. The replacing leg remains a categorical
fibration by HTT Lemma 5.4.5.3. Fixed-shape slice invariance supplies the
categorical equivalences on all three comparison maps.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private theorem simplicialUndercategoryPostcompTo_comp {K X Y Z : SSet.{u}}
    (f : K ⟶ X) {g : K ⟶ Y} {d : K ⟶ Z} {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    (hp : f ≫ p = g) (hq : g ≫ q = d) (hr : p ≫ q = r) (hd : f ≫ r = d) :
    simplicialUndercategoryPostcompTo f p hp ≫ simplicialUndercategoryPostcompTo g q hq =
      simplicialUndercategoryPostcompTo f r hd := by
  apply (simplicialUndercategoryHomEquiv d _).injective
  apply Subtype.ext
  rw [← Category.id_comp (simplicialUndercategoryPostcompTo f p hp),
    ← Category.id_comp (simplicialUndercategoryPostcompTo f r hd)]
  simp only [simplicialUndercategoryHomEquiv_postcompTo]
  rw [Category.assoc, hr]

section StrictPullbacks

variable {K P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
  {f : K ⟶ P} {fA : K ⟶ A} {fB : K ⟶ B} {fS : K ⟶ S}

end StrictPullbacks

private theorem categoricalFibrations_simplicialUndercategoryPostcompTo
    {K X Y : SSet.{u}} (f : K ⟶ X) {g : K ⟶ Y} {p : X ⟶ Y} (h : f ≫ p = g)
    (hp : categoricalFibrations p) :
    categoricalFibrations (simplicialUndercategoryPostcompTo f p h) := by
  subst g
  exact categoricalFibrations_simplicialUndercategoryPostcomp f hp

/-- **HTT Lemma 5.4.5.4.** A Joyal homotopy Cartesian square of quasicategories
induces a Joyal homotopy Cartesian square on the undercategories of any diagram
in its upper-left corner. All four diagrams are the images of the original
`f`, and all four maps are ambient postcomposition. -/
theorem isJoyalHomotopyCartesian_simplicialUndercategory
    {K P A B S : SSet.{u}} [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ S} {q : B ⟶ S}
    (h : IsJoyalHomotopyCartesian a b p q) (f : K ⟶ P) :
    IsJoyalHomotopyCartesian (simplicialUndercategoryPostcomp f a)
      (simplicialUndercategoryPostcomp f b)
      (simplicialUndercategoryPostcompTo (f ≫ a) p (by rw [Category.assoc, h.w, ← Category.assoc]))
      (simplicialUndercategoryPostcomp (f ≫ b) q) := by
  obtain ⟨A', B', hB', p', q', i, j, hi, hj, hp', ei, ej, egap⟩ := h.exists_replacement
  let : B'.Quasicategory := hB'
  have hpIso := categoricalFibrations_le_quasicategoryIsofibrations _ hp'
  let : InnerFibration p' := ((quasicategoryIsofibrations_iff p').1 hpIso).1
  let : A'.Quasicategory := quasicategory_of_innerFibration p'
  let fA := f ≫ a
  let fB := f ≫ b
  let fS := fB ≫ q
  let fA' := fA ≫ i
  let fB' := fB ≫ j
  have hp : fA ≫ p = fS := by rw [Category.assoc, h.w, ← Category.assoc]
  have hpS : fA' ≫ p' = fS := by rw [Category.assoc, hi, hp]
  have hqS : fB' ≫ q' = fS := by rw [Category.assoc, hj]
  let pSlice := simplicialUndercategoryPostcompTo fA' p' hpS
  let qSlice := simplicialUndercategoryPostcompTo fB' q' hqS
  let iSlice := simplicialUndercategoryPostcomp fA i
  let jSlice := simplicialUndercategoryPostcomp fB j
  have hiSlice : iSlice ≫ pSlice = simplicialUndercategoryPostcompTo fA p hp :=
    simplicialUndercategoryPostcompTo_comp fA rfl hpS hi hp
  have hjSlice : jSlice ≫ qSlice = simplicialUndercategoryPostcomp fB q :=
    simplicialUndercategoryPostcompTo_comp fB rfl hqS hj rfl
  let sqSlice := simplicialUndercategoryPostcompTo_commSq h.toCommSq (f := f) rfl rfl hp rfl
  refine ⟨sqSlice, _, _, quasicategory_simplicialUndercategory fB', pSlice, qSlice,
    iSlice, jSlice, hiSlice, hjSlice, categoricalFibrations_simplicialUndercategoryPostcompTo fA' hpS hp',
    categoricalEquivalences_simplicialUndercategoryChange fA i ei,
    categoricalEquivalences_simplicialUndercategoryChange fB j ej, ?_⟩
  let cmp := joyalPullbackGap h.toCommSq i j hi hj
  let fP := f ≫ cmp
  have ha' : fP ≫ pullback.fst p' q' = fA' := by simp [fP, cmp, fA', fA, Category.assoc]
  have hb' : fP ≫ pullback.snd p' q' = fB' := by simp [fP, cmp, fB', fB, Category.assoc]
  let ambientPullback := IsPullback.of_hasPullback p' q'
  let pb := simplicialUndercategoryPostcompTo_isPullback ambientPullback ha' hb' hpS hqS
  let : (pullback p' q').Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback ambientPullback hpIso).1
  have hcmp := categoricalEquivalences_simplicialUndercategoryChange f cmp egap
  have hgap : joyalPullbackGap sqSlice iSlice jSlice hiSlice hjSlice =
      simplicialUndercategoryPostcomp f cmp ≫ pb.isoPullback.hom := by
    apply pullback.hom_ext
    · simp only [joyalPullbackGap_fst, Category.assoc]
      change simplicialUndercategoryPostcomp f a ≫ iSlice =
        simplicialUndercategoryPostcomp f cmp ≫ pb.isoPullback.hom ≫ pullback.fst _ _
      rw [pb.isoPullback_hom_fst]
      exact (simplicialUndercategoryPostcompTo_commSq
        (show CommSq cmp a (pullback.fst p' q') i from ⟨joyalPullbackGap_fst _ _ _ _ _⟩)
        (f := f) rfl rfl ha' rfl).w.symm
    · simp only [joyalPullbackGap_snd, Category.assoc]
      change simplicialUndercategoryPostcomp f b ≫ jSlice =
        simplicialUndercategoryPostcomp f cmp ≫ pb.isoPullback.hom ≫ pullback.snd _ _
      rw [pb.isoPullback_hom_snd]
      exact (simplicialUndercategoryPostcompTo_commSq
        (show CommSq cmp b (pullback.snd p' q') j from ⟨joyalPullbackGap_snd _ _ _ _ _⟩)
        (f := f) rfl rfl hb' rfl).w.symm
  rw [hgap]
  exact categoricalEquivalences.comp_mem _ _ hcmp (categoricalEquivalences.of_isIso _)

end

end HigherToposTheory
