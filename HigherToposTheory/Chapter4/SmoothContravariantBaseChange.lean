module

public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter4.Cofinality

import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import HigherToposTheory.Chapter4.RightAnodyneContravariantCofibration
import HigherToposTheory.Chapter4.SmoothMaps
import LeanFormalizations.Quasicategories.SimplicialDependentProduct

/-!
# Smooth maps and contravariant base change

[HTT Proposition 4.1.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=249)
(April 2017, pp. 231–232) characterizes smooth maps by preservation of
contravariant equivalences, or by a Quillen adjunction with pullback as left
adjoint, after every Cartesian base change.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open LeanFormalizations.Quasicategories (rightAnodyneExtensions rightFibrations
  simplicialSlicePullback_isLeftAdjoint)

universe u

namespace HigherToposTheory

noncomputable section

variable {X Y : SSet.{u}}

private theorem pullback_map_left_isPullback (p : X ⟶ Y) {A B : Over Y} (f : A ⟶ B) :
    IsPullback (pullback.fst A.hom p) ((Over.pullback p).map f).left
      f.left (pullback.fst B.hom p) :=
  isPullback_baseChangeMap f.w p

private theorem contravariantCofibrations_pullback (p : X ⟶ Y)
    {A B : Over Y} (f : A ⟶ B) (hf : contravariantCofibrations Y f) :
    contravariantCofibrations X ((Over.pullback p).map f) := by
  rw [contravariantCofibrations_iff] at hf ⊢
  exact (monomorphisms SSet.{u}).of_isPullback (pullback_map_left_isPullback p f) hf

private theorem isFibrant_of_rightFibrations [ModelCategory (Over Y)]
    (hC : cofibrations (Over Y) = contravariantCofibrations Y)
    (hW : weakEquivalences (Over Y) = contravariantHEquivalences Y)
    {Z : Over Y} (hZ : rightFibrations Z.hom) : IsFibrant Z := by
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
  intro A B i hi
  rw [trivialCofibrations, hC, hW] at hi
  let : Mono i.left := (contravariantCofibrations_iff i).1 hi.1
  constructor
  intro a b sq
  obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence i hi.2 hZ a
  exact ⟨⟨⟨l, hl, Subsingleton.elim _ _⟩⟩⟩

private theorem pullback_preserves_contravariantHEquivalences (p : X ⟶ Y) (hp : IsSmooth p)
    {A B : Over Y} (f : A ⟶ B) (hf : contravariantHEquivalences Y f) :
    contravariantHEquivalences X ((Over.pullback p).map f) := by
  obtain ⟨M, hC, hW, _⟩ := exists_contravariantModelCategory Y
  obtain ⟨N, hC', hW', _⟩ := exists_contravariantModelCategory X
  let := M
  let := N
  let F := Over.pullback p
  let A' := factorizationData rightAnodyneExtensions rightFibrations A.hom
  let B' := factorizationData rightAnodyneExtensions rightFibrations B.hom
  let i : A ⟶ Over.mk A'.p := Over.homMk A'.i A'.fac
  let j : B ⟶ Over.mk B'.p := Over.homMk B'.i B'.fac
  have hia : IsRightAnodyne i.left := (isRightAnodyne_iff_rightAnodyneExtensions _).2 A'.hi
  have hja : IsRightAnodyne j.left := (isRightAnodyne_iff_rightAnodyneExtensions _).2 B'.hi
  have hi := contravariantCofibrations_inf_contravariantHEquivalences_of_isRightAnodyne i hia
  let : Mono i.left := (contravariantCofibrations_iff i).1 hi.1
  obtain ⟨g, hg⟩ := extends_into_rightFibration_of_contravariantHEquivalence i hi.2 B'.hp (f ≫ j)
  let : IsFibrant (Over.mk A'.p) := isFibrant_of_rightFibrations hC hW A'.hp
  let : IsFibrant (Over.mk B'.p) := isFibrant_of_rightFibrations hC hW B'.hp
  have : WeakEquivalence i := (weakEquivalence_iff _).2 (hW ▸ hi.2)
  have : WeakEquivalence j := (weakEquivalence_iff _).2
    (hW ▸ contravariantHEquivalences_of_isRightAnodyne j hja)
  have : WeakEquivalence f := (weakEquivalence_iff _).2 (hW ▸ hf)
  have : WeakEquivalence g := (weakEquivalence_precomp_iff i g).1 (hg ▸ inferInstance)
  -- Brown's lemma here uses pullback as the right adjoint to postcomposition.
  have : WeakEquivalence (F.map g) :=
    (isQuillenAdjunction_contravariantBaseChange p hC' hW' hC hW).map_fibrant_weakEquivalence g
  have : WeakEquivalence (F.map i) := (weakEquivalence_iff _).2
    (hW' ▸ contravariantHEquivalences_of_isRightAnodyne _ (hp i hia))
  have : WeakEquivalence (F.map j) := (weakEquivalence_iff _).2
    (hW' ▸ contravariantHEquivalences_of_isRightAnodyne _ (hp j hja))
  have hcomp : F.map i ≫ F.map g = F.map f ≫ F.map j := by
    rw [← F.map_comp, hg, F.map_comp]
  exact hW' ▸ (weakEquivalence_iff _).1
    ((weakEquivalence_postcomp_iff (F.map f) (F.map j)).1 (hcomp ▸ inferInstance))

private theorem isSmooth_of_preserves_contravariantHEquivalences (p : X ⟶ Y)
    (h : ∀ ⦃X' Y' : SSet.{u}⦄ ⦃a : X' ⟶ X⦄ ⦃q : X' ⟶ Y'⦄ ⦃b : Y' ⟶ Y⦄,
      IsPullback a q p b →
      ∀ ⦃A B : Over Y'⦄ (f : A ⟶ B), contravariantHEquivalences Y' f →
        contravariantHEquivalences X' ((Over.pullback q).map f)) :
    IsSmooth p := by
  intro A B f hf
  let q := pullback.fst B.hom p
  let g : pullback A.hom p ⟶ pullback B.hom p := ((Over.pullback p).map f).left
  let i : Over.mk f.left ⟶ Over.mk (𝟙 B.left) := Over.homMk f.left (Category.comp_id _)
  let j : Over.mk g ⟶ Over.mk (𝟙 (pullback B.hom p)) := Over.homMk g (Category.comp_id _)
  let F := Over.pullback q
  have hi := (isRightAnodyne_iff_contravariantTrivialCofibration_over_target f.left).1 hf
  have he : contravariantHEquivalences _ (F.map i) :=
    h (IsPullback.of_hasPullback B.hom p).flip i hi.2
  -- Compare the two arrows in the slice over the total space of the pulled-back target.
  have hg := pullback_map_left_isPullback p f
  let sourceIso : Over.mk g ≅ F.obj (Over.mk f.left) :=
    Over.isoMk hg.isoPullback hg.isoPullback_hom_snd
  let targetIso : Over.mk (𝟙 (pullback B.hom p)) ≅ F.obj (Over.mk (𝟙 B.left)) :=
    (Over.isoMk (asIso (pullback.snd (𝟙 B.left) q)) (Category.comp_id _)).symm
  have e : Arrow.mk j ≅ Arrow.mk (F.map i) := by
    refine Arrow.isoMk sourceIso targetIso ?_
    apply Over.OverMorphism.ext
    apply (cancel_mono (pullback.snd (𝟙 B.left) q)).1
    calc
      (sourceIso.hom.left ≫ (F.map i).left) ≫ pullback.snd (𝟙 B.left) q = g := by
        change (sourceIso.hom.left ≫ (F.map i).left) ≫ (F.obj (Over.mk (𝟙 B.left))).hom = g
        rw [Category.assoc, Over.w (F.map i)]
        exact hg.isoPullback_hom_snd
      _ = (j.left ≫ targetIso.hom.left) ≫ pullback.snd (𝟙 B.left) q := by
        simp [targetIso, j, Category.assoc]
  obtain ⟨M, _, hW, _⟩ := exists_contravariantModelCategory (pullback B.hom p)
  let := M
  apply (isRightAnodyne_iff_contravariantTrivialCofibration_over_target g).2
  refine ⟨(contravariantCofibrations_iff j).2 ?_, ?_⟩
  · let : Mono f.left := mono_of_isRightAnodyne hf
    exact PullbackCone.mono_snd_of_is_pullback_of_mono hg.isLimit
  · change contravariantHEquivalences (pullback B.hom p) j
    rw [← hW] at he ⊢
    exact ((weakEquivalences _).arrow_mk_iso_iff e).2 he

/-- HTT Proposition 4.1.2.8 (1) and (2). Smoothness is equivalent to preservation
of all contravariant equivalences by pullback after every Cartesian base change. -/
theorem isSmooth_iff_preservesContravariantHEquivalences (p : X ⟶ Y) :
    IsSmooth p ↔
      ∀ ⦃X' Y' : SSet.{u}⦄ ⦃a : X' ⟶ X⦄ ⦃q : X' ⟶ Y'⦄ ⦃b : Y' ⟶ Y⦄,
        IsPullback a q p b →
        ∀ ⦃A B : Over Y'⦄ (f : A ⟶ B), contravariantHEquivalences Y' f →
          contravariantHEquivalences X' ((Over.pullback q).map f) :=
  ⟨fun hp _ _ _ q _ sq _ _ f hf ↦
      pullback_preserves_contravariantHEquivalences q (hp.of_isPullback sq) f hf,
    isSmooth_of_preserves_contravariantHEquivalences p⟩

private theorem contravariant_isCofibrant [ModelCategory (Over Y)]
    (hC : cofibrations (Over Y) = contravariantCofibrations Y) (A : Over Y) : IsCofibrant A := by
  rw [isCofibrant_iff, cofibration_iff, hC, contravariantCofibrations_iff]
  exact (initialIsInitial.isInitialObj (Over.forget Y)).mono_from _

/-- HTT Proposition 4.1.2.8 (1) and (3). Smoothness is equivalent to the
pullback–dependent product adjunction being Quillen for the contravariant
model structures after every Cartesian base change. -/
theorem isSmooth_iff_exists_contravariantPullbackQuillenAdjunction (p : X ⟶ Y) :
    IsSmooth p ↔
      ∀ ⦃X' Y' : SSet.{u}⦄ ⦃a : X' ⟶ X⦄ ⦃q : X' ⟶ Y'⦄ ⦃b : Y' ⟶ Y⦄,
        IsPullback a q p b →
        ∃ (M : ModelCategory (Over Y')) (N : ModelCategory (Over X')),
          letI := M
          letI := N
          cofibrations (Over Y') = contravariantCofibrations Y' ∧
          weakEquivalences (Over Y') = contravariantHEquivalences Y' ∧
          fibrations (Over Y') = contravariantHFibrations Y' ∧
          cofibrations (Over X') = contravariantCofibrations X' ∧
          weakEquivalences (Over X') = contravariantHEquivalences X' ∧
          fibrations (Over X') = contravariantHFibrations X' ∧
          ∃ (R : Over X' ⥤ Over Y') (adj : Over.pullback q ⊣ R), IsQuillenAdjunction adj := by
  rw [isSmooth_iff_preservesContravariantHEquivalences]
  constructor
  · intro h X' Y' a q b sq
    obtain ⟨M, hC, hW, hF⟩ := exists_contravariantModelCategory Y'
    obtain ⟨N, hC', hW', hF'⟩ := exists_contravariantModelCategory X'
    let := M
    let := N
    let := simplicialSlicePullback_isLeftAdjoint q
    refine ⟨M, N, hC, hW, hF, hC', hW', hF', _, Adjunction.ofIsLeftAdjoint _, ⟨?_, ?_⟩⟩
    · intro A B f hf
      rw [hC] at hf
      rw [hC']
      exact contravariantCofibrations_pullback q f hf
    · intro A B f hf
      rw [trivialCofibrations, hC, hW] at hf
      rw [trivialCofibrations, hC', hW']
      exact ⟨contravariantCofibrations_pullback q f hf.1, h sq f hf.2⟩
  · intro h X' Y' a q b sq A B f hf
    obtain ⟨M, N, hC, hW, _, _, hW', _, R, adj, hQ⟩ := h sq
    let := M
    let := N
    let := contravariant_isCofibrant hC A
    let := contravariant_isCofibrant hC B
    let : WeakEquivalence f := (weakEquivalence_iff _).2 (hW ▸ hf)
    exact hW' ▸ (weakEquivalence_iff _).1 (hQ.map_cofibrant_weakEquivalence f)

end

end HigherToposTheory
