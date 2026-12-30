module

import HigherToposTheory.Chapter1.ReedyFactorizationNerve
import HigherToposTheory.Chapter1.ReedyStagePushout
import HigherToposTheory.Chapter4.Idempotents
import Mathlib.Algebra.Order.SuccPred
import Mathlib.CategoryTheory.SingleObj

/-! The one-object category of the additive monoid of natural numbers satisfies the mounted
Reedy axioms with all maps on the left and isomorphisms on the right. Its unique filtration
stage has an empty earlier subcategory, even for the nonidentity endomorphism `1`. -/

namespace HigherToposTheory.Examples

open CategoryTheory
open ReedyCategory ReedyCategory.GoodFiltration

private abbrev NatEnd := SingleObj (Multiplicative ℕ)

private theorem iso_eq_id {X Y : NatEnd} (f : X ⟶ Y) [IsIso f] :
    Multiplicative.toAdd f = 0 := by
  let g : Y ⟶ X := inv f
  have h : f ≫ g = 𝟙 X := IsIso.hom_inv_id f
  change Multiplicative.toAdd (g : Multiplicative ℕ) + Multiplicative.toAdd f = 0 at h
  exact (Nat.add_eq_zero_iff.mp h).2

private theorem liftAgainstIso {A M N B : NatEnd} (i : A ⟶ M) (p : N ⟶ B) [IsIso p] :
    HasUniqueLiftingProperty i p := by
  refine hasUniqueLiftingProperty_iff.mpr fun {a b} sq ↦ ⟨b ≫ inv p, ⟨?_, by simp⟩, ?_⟩
  · rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · intro d hd
    rw [← hd.2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem natEndFactorizationSystem :
    IsOrthogonalFactorizationSystem (⊤ : MorphismProperty NatEnd)
      (MorphismProperty.isomorphisms NatEnd) where
  hasFactorization := ⟨fun f ↦ ⟨{
    Z := _
    i := f
    p := 𝟙 _
    hi := trivial
    hp := by infer_instance }⟩⟩
  left_iff i := by
    refine ⟨fun _ X Y p hp ↦ ?_, fun _ ↦ trivial⟩
    have : IsIso p := hp
    exact liftAgainstIso i p
  right_iff p := by
    refine ⟨fun hp A B i _ ↦ ?_, fun h ↦ ?_⟩
    · have : IsIso p := hp
      exact liftAgainstIso i p
    · obtain ⟨d, hd, _⟩ := hasUniqueLiftingProperty_iff.mp (h p trivial)
        (show CommSq (𝟙 _) p p (𝟙 _) from ⟨by simp⟩)
      exact ⟨⟨d, hd.1, hd.2⟩⟩

private def natEndReedy : ReedyCategory NatEnd where
  left := ⊤
  right := MorphismProperty.isomorphisms NatEnd
  factorizationSystem := natEndFactorizationSystem
  iso_eqToHom {X Y} f hIso := by
    cases X
    cases Y
    exact ⟨rfl, iso_eq_id f⟩
  wellFounded_step := ⟨fun X ↦ ⟨X, fun Y h ↦ ((reedyStep_iff.mp h).1 (Subsingleton.elim Y X)).elim⟩⟩

private def natEndFiltration : GoodFiltration natEndReedy where
  length := 1
  stage := Equiv.ofUnique _ _
  strictMono := by
    intro X Y h
    induction h with
    | single step => exact ((reedyStep_iff.mp step).1 (Subsingleton.elim _ _)).elim
    | tail _ step _ => exact ((reedyStep_iff.mp step).1 (Subsingleton.elim _ _)).elim

private abbrev firstStage : Set.Iio natEndFiltration.length :=
  ⟨0, show (0 : Ordinal) < 1 from zero_lt_one⟩

private abbrev shift : natEndFiltration.adjoined firstStage ⟶ natEndFiltration.adjoined firstStage :=
  Multiplicative.ofAdd 1

private theorem shift_ne_id : shift ≠ 𝟙 _ := by
  exact (show (1 : ℕ) ≠ 0 from Nat.one_ne_zero)

private theorem no_earlier_factorization :
    IsEmpty (natEndFiltration.EarlierFactorization firstStage shift) := by
  refine ⟨fun T ↦ ?_⟩
  have h := T.property
  change (natEndFiltration.stage T.mid).val < firstStage.val at h
  rw [Subsingleton.elim T.mid (natEndFiltration.adjoined firstStage),
    Equiv.apply_symm_apply] at h
  exact (lt_irrefl firstStage.val) h

/-- The literal universal claim of HTT A.2.9.17 fails with the mounted Reedy axioms. -/
theorem not_earlierFactorizationNerve_statement :
    ¬ (∀ {J : Type} [Category.{0} J] (R : ReedyCategory J) (F : GoodFiltration R)
      (β : Set.Iio F.length) (f : F.adjoined β ⟶ F.adjoined β), f ≠ 𝟙 _ →
        IsWeaklyContractible (nerve (F.EarlierFactorization β f))) := by
  intro h
  obtain ⟨T⟩ := isWeaklyContractible_earlierFactorization_iff.mp
    (h natEndReedy natEndFiltration firstStage shift shift_ne_id)
  exact no_earlier_factorization.false T

section WalkingRetract

open WalkingRetract

private def splitEpis : MorphismProperty WalkingRetract :=
  fun _ B f ↦ ∃ s, s ≫ f = 𝟙 B

private def splitMonos : MorphismProperty WalkingRetract :=
  fun A _ f ↦ ∃ r, f ≫ r = 𝟙 A

private theorem splitEpis_id (A : WalkingRetract) : splitEpis (𝟙 A) :=
  ⟨𝟙 A, Category.id_comp _⟩

private theorem splitMonos_id (A : WalkingRetract) : splitMonos (𝟙 A) :=
  ⟨𝟙 A, Category.id_comp _⟩

private noncomputable def retractFactor {A B : WalkingRetract} (f : A ⟶ B) :
    splitEpis.MapFactorizationData splitMonos f := by
  classical
  cases A <;> cases B
  · by_cases hf : f = 𝟙 X
    · subst f
      exact ⟨X, 𝟙 X, 𝟙 X, Category.id_comp _, splitEpis_id _, splitMonos_id _⟩
    · have he := (hom_X_X f).resolve_left hf
      subst f
      exact ⟨Y, r, i, r_comp_i, ⟨i, i_comp_r⟩, ⟨r, i_comp_r⟩⟩
  · exact ⟨Y, f, 𝟙 Y, Category.comp_id _, ⟨i, by rw [hom_X_Y f, i_comp_r]⟩, splitMonos_id _⟩
  · exact ⟨Y, 𝟙 Y, f, Category.id_comp _, splitEpis_id _, ⟨r, by rw [hom_Y_X f, i_comp_r]⟩⟩
  · exact ⟨Y, 𝟙 Y, 𝟙 Y, (Category.id_comp _).trans (hom_Y_Y f).symm,
      splitEpis_id _, splitMonos_id _⟩

private theorem splitLift {A M N B : WalkingRetract} {l : A ⟶ M} {p : N ⟶ B}
    (hl : splitEpis l) (hp : splitMonos p) : HasUniqueLiftingProperty l p := by
  obtain ⟨s, hs⟩ := hl
  obtain ⟨r, hr⟩ := hp
  refine hasUniqueLiftingProperty_iff.mpr fun {a b} sq ↦ ?_
  have hright : (s ≫ a) ≫ p = b := by
    rw [Category.assoc, sq.w, ← Category.assoc, hs, Category.id_comp]
  have hleft : l ≫ (s ≫ a) = a := by
    calc
      l ≫ (s ≫ a) = (l ≫ ((s ≫ a) ≫ p)) ≫ r := by simp [Category.assoc, hr]
      _ = a := by rw [hright, ← sq.w, Category.assoc, hr, Category.comp_id]
  exact ⟨s ≫ a, ⟨hleft, hright⟩, fun d hd ↦ by rw [← hd.1, ← Category.assoc, hs, Category.id_comp]⟩

private theorem retractFactorizationSystem : IsOrthogonalFactorizationSystem splitEpis splitMonos where
  hasFactorization := ⟨fun f ↦ ⟨retractFactor f⟩⟩
  left_iff f := by
    refine ⟨fun hf _ _ _ hp ↦ splitLift hf hp, fun h ↦ ?_⟩
    let d := retractFactor f
    obtain ⟨k, hk, _⟩ := hasUniqueLiftingProperty_iff.mp (h d.p d.hp)
      (show CommSq d.i f d.p (𝟙 _) from ⟨by rw [d.fac, Category.comp_id]⟩)
    obtain ⟨s, hs⟩ := d.hi
    refine ⟨k ≫ s, ?_⟩
    calc
      (k ≫ s) ≫ f = (k ≫ s) ≫ (d.i ≫ d.p) := congrArg ((k ≫ s) ≫ ·) d.fac.symm
      _ = 𝟙 _ := by rw [Category.assoc k, ← Category.assoc s, hs, Category.id_comp, hk.2]
  right_iff f := by
    refine ⟨fun hf _ _ _ hi ↦ splitLift hi hf, fun h ↦ ?_⟩
    let d := retractFactor f
    obtain ⟨k, hk, _⟩ := hasUniqueLiftingProperty_iff.mp (h d.i d.hi)
      (show CommSq (𝟙 _) d.i f d.p from ⟨by rw [Category.id_comp, d.fac]⟩)
    obtain ⟨r, hr⟩ := d.hp
    refine ⟨r ≫ k, ?_⟩
    calc
      f ≫ (r ≫ k) = (d.i ≫ d.p) ≫ (r ≫ k) := congrArg (· ≫ (r ≫ k)) d.fac.symm
      _ = 𝟙 _ := by rw [← Category.assoc _ r, Category.assoc d.i, hr, Category.comp_id, hk.1]

private theorem not_splitEpi_i : ¬ splitEpis i := by
  rintro ⟨s, hs⟩
  exact e_ne_id ((congrArg (· ≫ i) (hom_X_Y s)).symm.trans hs)

private theorem not_splitMono_r : ¬ splitMonos r := by
  rintro ⟨s, hs⟩
  exact e_ne_id ((congrArg (r ≫ ·) (hom_Y_X s)).symm.trans hs)

private theorem retractStep {A B : WalkingRetract}
    (h : reedyStep splitEpis splitMonos A B) : A = Y ∧ B = X := by
  obtain ⟨hne, steps⟩ := reedyStep_iff.mp h
  rcases eq_X_or_eq_Y A with rfl | rfl <;> rcases eq_X_or_eq_Y B with rfl | rfl
  · exact (hne rfl).elim
  · rcases steps with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact (not_splitMono_r (hom_X_Y f ▸ hf)).elim
    · exact (not_splitEpi_i (hom_Y_X f ▸ hf)).elim
  · exact ⟨rfl, rfl⟩
  · exact (hne rfl).elim

private def retractReedy : ReedyCategory WalkingRetract where
  left := splitEpis
  right := splitMonos
  factorizationSystem := retractFactorizationSystem
  iso_eqToHom {A B} f hIso := by
    have h₁ := IsIso.hom_inv_id f
    have h₂ := IsIso.inv_hom_id f
    cases A <;> cases B
    · rcases hom_X_X f with hf | hf
      · exact ⟨rfl, hf⟩
      · rcases hom_X_X (inv f) with hg | hg
        · exact (e_ne_id (by rwa [hg, hf, Category.comp_id] at h₁)).elim
        · exact (e_ne_id (by rwa [hg, hf, e_comp_e] at h₁)).elim
    · exact (e_ne_id (by rwa [hom_Y_X (inv f), hom_X_Y f, r_comp_i] at h₁)).elim
    · exact (e_ne_id (by rwa [hom_X_Y (inv f), hom_Y_X f, r_comp_i] at h₂)).elim
    · exact ⟨rfl, hom_Y_Y f⟩
  wellFounded_step := Subrelation.wf
    (fun h ↦ by
      obtain ⟨rfl, rfl⟩ := retractStep h
      exact Nat.zero_lt_one)
    (measure fun A : WalkingRetract ↦ match A with | Y => 0 | X => 1).wf

private noncomputable def retractFiltration : GoodFiltration retractReedy where
  length := 2
  stage :=
    { toFun := fun A ↦ match A with
        | Y => ⟨0, by simp⟩
        | X => ⟨1, by simp⟩
      invFun := fun β ↦ if β.val = 0 then Y else X
      left_inv := by intro A; cases A <;> simp
      right_inv := by
        intro β
        have h := β.property
        change β.val < (2 : Ordinal) at h
        rcases Order.le_one_iff.mp (Order.lt_two_iff.mp h) with hzero | heq
        · apply Subtype.ext
          simp [hzero]
        · apply Subtype.ext
          simp [heq] }
  strictMono := by
    intro A B h
    induction h with
    | single step =>
      obtain ⟨rfl, rfl⟩ := retractStep step
      exact zero_lt_one
    | tail _ step ih =>
      obtain ⟨rfl, rfl⟩ := retractStep step
      exact ih.trans zero_lt_one

private noncomputable abbrev secondStage : Set.Iio retractFiltration.length := retractFiltration.stage X

private theorem y_earlier : retractFiltration.earlier secondStage Y :=
  zero_lt_one

/-- The nonidentity idempotent `e = r ≫ i` has the lower-middle factorization through `Y`.
The public construction uses that very endomorphism and those two legs. -/
example : e.{0} ≠ 𝟙 X ∧
    IsWeaklyContractible (nerve (retractFiltration.EarlierFactorization secondStage e.{0})) := by
  let T := EarlierFactorization.mk r i r_comp_i y_earlier
  exact ⟨e_ne_id, isWeaklyContractible_earlierFactorization_iff.mpr ⟨T⟩⟩

open scoped CategoryTheory.Join

private theorem retract_distinguished_id (A : WalkingRetract) (g : A ⟶ A) :
    retractReedy.left g ∨ retractReedy.right g → g = 𝟙 _ := by
  intro hg
  cases A
  · rcases hom_X_X g with h | h
    · exact h
    · subst g
      rcases hg with ⟨s, hs⟩ | ⟨s, hs⟩
      · rcases hom_X_X s with h | h
        · exact (e_ne_id (by simpa only [h, Category.id_comp] using hs)).elim
        · exact (e_ne_id (by simpa only [h, e_comp_e] using hs)).elim
      · rcases hom_X_X s with h | h
        · exact (e_ne_id (by simpa only [h, Category.comp_id] using hs)).elim
        · exact (e_ne_id (by simpa only [h, e_comp_e] using hs)).elim
  · exact hom_Y_Y g

private theorem adjoined_X : retractFiltration.{0}.adjoined secondStage.{0} = X :=
  retractFiltration.{0}.stage.symm_apply_apply X

private noncomputable def stageE : retractFiltration.{0}.Endo secondStage.{0} :=
  eqToHom adjoined_X ≫ e ≫ eqToHom adjoined_X.symm

private theorem conjugate_nonidentity {A B : WalkingRetract} (h : A = B)
    {x : B ⟶ B} (hx : x ≠ 𝟙 B) : eqToHom h ≫ x ≫ eqToHom h.symm ≠ 𝟙 A := by
  subst B
  simpa using hx

private theorem stageE_ne : stageE ≠ 𝟙 _ := conjugate_nonidentity adjoined_X e_ne_id

/-- The actual special-face inclusion for the single nonidentity endomorphism of the retract. -/
example : SSet.categoricalEquivalences (retractFiltration.{0}.wordBoundaryMap secondStage.{0} [stageE]) :=
  retractFiltration.{0}.categoricalEquivalence_wordBoundaryMap secondStage.{0} stageE [] stageE_ne
    (retract_distinguished_id _)

/-- The canonical map of the one-letter cell sends the edge between its two distinguished
vertices to the original nonidentity endomorphism. -/
example :
    let F := retractFiltration.{0}
    let β := secondStage.{0}
    let fs : List (F.Endo β) := [stageE]
    let s₀ : Join Star.{0} (F.EarlierFactorization β stageE) := .left ⟨0⟩
    let s₁ : Join Star.{0} (F.Outgoing β) := .left ⟨0⟩
    let arrow : (Join.right (Join.left s₀) : Join (F.Incoming β) (F.wordTail β fs)) ⟶
      Join.right (Join.right s₁) := (Join.inclRight _ _).map (Join.edge s₀ s₁)
    (F.wordFunctor β fs).map arrow = F.stageEndo β stageE := by
  dsimp
  apply ObjectProperty.hom_ext
  change stageE ≫ 𝟙 _ = stageE
  exact Category.comp_id _

example :
    letI := joyalModelCategory.{0}
    IsHomotopyPushout (retractFiltration.{0}.stageSquare secondStage.{0}) :=
  retractFiltration.{0}.stage_homotopyPushout secondStage.{0} (retract_distinguished_id _)

end WalkingRetract

end HigherToposTheory.Examples
