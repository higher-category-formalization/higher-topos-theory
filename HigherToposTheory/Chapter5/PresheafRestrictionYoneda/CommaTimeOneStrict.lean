module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneFaces
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOne
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaConeTransport
import all HigherToposTheory.Chapter4.PointedYonedaTransport
import all HigherToposTheory.Chapter4.FatOvercategory

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev P := (Δ[0] : SSet.{v})
private abbrev I := (Δ[1] : SSet.{v})

private abbrev thinOver (q : P ⟶ C) := Over.mk (simplicialOvercategoryProjection q)
private abbrev fatOver (q : P ⟶ C) := Over.mk (fatOvercategoryProjection q)
private abbrev thinToFat (q : P ⟶ C) : thinOver q ⟶ fatOver q :=
  Over.homMk (fatOvercategoryComparison q) (fatOvercategoryComparison_projection _)

set_option backward.isDefEq.respectTransparency false in
private theorem fatOvercategory_classification {K C : SSet.{v}} [C.Quasicategory]
    (a : K ⟶ C) (q : P ⟶ C) (w : Over.mk a ⟶ fatOver q) :
    ∃ b : Over.mk a ⟶ thinOver q, SimplicialHomotopicOver (b ≫ thinToFat q) w := by
  have h₀ := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection q)
  have h₁ := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection q)
  have hi : HasSimplicialHomotopyInverseOver (thinToFat q) :=
    ((rightFibrationPointwiseEquivalence_tfae (thinToFat q) h₀ h₁).out 1 2).1
      (fun v ↦ hasSimplicialHomotopyInverse_fatOvercategoryFiberComparison q v)
  obtain ⟨r, _, hr⟩ := hi
  refine ⟨w ≫ r, ?_⟩
  simpa only [Category.assoc, Category.comp_id] using hr.precomp w

variable {A B : SSet.{u}} {f : A ⟶ B} (F : PointwiseFamily f)
    (d : B _⦋0⦌)

private abbrev K (f : A ⟶ B) (d : B _⦋0⦌) := originalComma f d
private abbrev q := SSet.const (X := P) (targetAt F (printedYonedaEvaluationVertex d))
private abbrev a := commaProjection f d ≫ s F
private abbrev long (T : ChosenTimeOneTriangle F d) : K f d ⊗ I ⟶ F.shape :=
  (K f d ◁ stdSimplex.δ (1 : Fin 3)) ≫ T.simplex

set_option backward.isDefEq.respectTransparency false in
private theorem chosenLong_zero (T : ChosenTimeOneTriangle F d) :
    SSet.ι₀ ≫ long F d T = a F d := by
  have h : SSet.ι₀ ≫ (K f d ◁ stdSimplex.δ (1 : Fin 3)) =
      SSet.ι₀ ≫ (K f d ◁ stdSimplex.δ (2 : Fin 3)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
      rfl
  rw [long, ← Category.assoc, h, Category.assoc, T.source, sourceFace, SSet.ι₀_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem chosenLong_one (T : ChosenTimeOneTriangle F d) :
    SSet.ι₁ ≫ long F d T = stdSimplex.isTerminalObj₀.from _ ≫ q F d := by
  have h : SSet.ι₁ ≫ (K f d ◁ stdSimplex.δ (1 : Fin 3)) =
      SSet.ι₁ ≫ (K f d ◁ stdSimplex.δ (0 : Fin 3)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
      rfl
  rw [long, ← Category.assoc, h, Category.assoc, T.target, targetFace, SSet.ι₁_comp_assoc,
    reassoc_of% pointOvercategoryArrowPrism_one]
  change _ ≫ SSet.const (printedYonedaEvaluationVertex d) ≫ t F = _
  simp only [SSet.const_comp, SSet.comp_const]

private def chosenFatCone (T : ChosenTimeOneTriangle F d) : fatJoin (K f d) P ⟶ F.shape :=
  fatJoin.desc (a F d) ((fst (K f d) P ▷ I) ≫ long F d T) (q F d)
    (by rw [SSet.ι₀_comp_assoc, chosenLong_zero])
    (by
      rw [SSet.ι₁_comp_assoc, chosenLong_one, ← Category.assoc]
      exact congrArg (· ≫ q F d) (stdSimplex.isTerminalObj₀.hom_ext _ _))

set_option backward.isDefEq.respectTransparency false in
private def chosenFatProbe (T : ChosenTimeOneTriangle F d) : Over.mk (a F d) ⟶ fatOver (q F d) := by
  let e := fatOvercategoryHomEquiv (q F d) (K f d)
  let c : {b : fatJoin (K f d) P ⟶ F.shape // fatJoinInr (K f d) P ≫ b = q F d} :=
    ⟨chosenFatCone F d T, fatJoin.inr_desc ..⟩
  refine Over.homMk (e.symm c) ?_
  change e.symm c ≫ fatOvercategoryProjection (q F d) = _
  rw [fatOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  exact fatJoin.inl_desc ..

private theorem chosenFatProbe_eval (T : ChosenTimeOneTriangle F d) :
    (fatOvercategoryHomEquiv (q F d) (K f d) (chosenFatProbe F d T).left).val =
      chosenFatCone F d T := by
  let e := fatOvercategoryHomEquiv (q F d) (K f d)
  let c : {b : fatJoin (K f d) P ⟶ F.shape // fatJoinInr (K f d) P ≫ b = q F d} :=
    ⟨chosenFatCone F d T, fatJoin.inr_desc ..⟩
  change (e (e.symm c)).val = _
  exact congrArg Subtype.val (e.apply_symm_apply c)

private theorem chosenFatCone_cylinder (T : ChosenTimeOneTriangle F d) :
    fatJoinCylinder (K f d) P ≫ chosenFatCone F d T =
      (fst (K f d) P ▷ I) ≫ long F d T :=
  fatJoin.cylinder_desc ..

private abbrev chosenStrictLink (b : Over.mk (a F d) ⟶ thinOver (q F d)) :
    K f d ⟶ relativeLink (s F) (q F d) :=
  pullback.lift b.left (commaProjection f d) (Over.w b)

set_option backward.isDefEq.respectTransparency false in
private theorem chosenStrictLink_evaluation (b : Over.mk (a F d) ⟶ thinOver (q F d)) :
    simplicialJoinBifunctor.map (chosenStrictLink F d b ×ₘ 𝟙 P) ≫ linkEvaluation (s F) (q F d) =
      (simplicialOvercategoryHomEquiv (q F d) (K f d) b.left).val := by
  rw [linkEvaluation_on_probe, chosenStrictLink, pullback.lift_fst]

/-- The prescribed chosen triangle admits a strict probe on the actual comma
over the original source. Its fat comparison is homotopic over that source. -/
theorem exists_chosenTimeOne_strict (T : ChosenTimeOneTriangle F d) :
    ∃ b : Over.mk (a F d) ⟶ thinOver (q F d),
      SimplicialHomotopicOver (b ≫ thinToFat (q F d)) (chosenFatProbe F d T) ∧
      simplicialJoinBifunctor.map (chosenStrictLink F d b ×ₘ 𝟙 P) ≫ linkEvaluation (s F) (q F d) =
        (simplicialOvercategoryHomEquiv (q F d) (K f d) b.left).val := by
  let : F.shape.Quasicategory := F.quasicategory
  obtain ⟨b, hb⟩ := fatOvercategory_classification (a F d) (q F d) (chosenFatProbe F d T)
  exact ⟨b, hb, chosenStrictLink_evaluation F d b⟩

end
end HigherToposTheory.presheaves
