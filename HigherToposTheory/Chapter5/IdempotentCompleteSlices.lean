module

public import HigherToposTheory.Chapter4.RetractInnerAnodyne

import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Idempotent completeness of slices

[HTT Lemma 5.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=340)
(April 2017, printed p. 322). Given strict extensions of coherent idempotents in
`C` to `Idem⁺`, lift such extensions along the projections of the two slices of
the original diagram. The inclusion is right anodyne by cofinality and left
anodyne by reversal, which fixes the idempotent and exchanges the section and
retraction of the walking retract.

The private reversal comparison adapts the walking-shape argument in
[Book PR #822](https://github.com/higher-category-formalization/higher-topos-theory/pull/822).
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (Idem WalkingIdempotent rightFibrations)

universe u

namespace HigherToposTheory

open WalkingRetract

private def reverseRetractHom {a b : WalkingRetract} (f : b ⟶ a) : a ⟶ b :=
  match a, b with
  | X, X => f
  | X, Y => r
  | Y, X => i
  | Y, Y => 𝟙 Y

private def reverseRetract : WalkingRetractᵒᵖ ⥤ WalkingRetract where
  obj a := a.unop
  map f := reverseRetractHom f.unop
  map_id := by
    rintro ⟨a⟩
    cases a <;> rfl
  map_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ f g
    change reverseRetractHom (g.unop ≫ f.unop) =
      reverseRetractHom f.unop ≫ reverseRetractHom g.unop
    cases a <;> cases b <;> cases c
    case X.X.X =>
      rcases f.unop with ⟨_ | _⟩ <;> rcases g.unop with ⟨_ | _⟩ <;> rfl
    all_goals rfl

private theorem reverseRetract_map_twice {a b : WalkingRetract} (f : a ⟶ b) :
    reverseRetract.{u}.map (reverseRetract.{u}.map f.op).op = f := by
  cases a <;> cases b <;> rfl

private def reverseIdempotent : (WalkingIdempotent.{u})ᵒᵖ ⥤ WalkingIdempotent.{u} where
  obj a := a.unop
  map f := f.unop
  map_id _ := rfl
  map_comp {a b c} f g := by
    rw [unop_comp]
    rcases f.unop with ⟨_ | _⟩ <;> rcases g.unop with ⟨_ | _⟩ <;> rfl

private def nerveIsoOfInverse {D E : Type} [Category.{u} D] [Category.{u} E]
    (F : D ⥤ E) (G : E ⥤ D) (h₁ : F ⋙ G = 𝟭 D) (h₂ : G ⋙ F = 𝟭 E) :
    nerve D ≅ nerve E :=
  nerveFunctor.mapIso
    { hom := F.toCatHom
      inv := G.toCatHom
      hom_inv_id := Cat.ext h₁
      inv_hom_id := Cat.ext h₂ }

private def idemPlusReversal : IdemPlus.{u}.op ≅ IdemPlus.{u} :=
  (nerveOpIso WalkingRetract).symm ≪≫
    nerveIsoOfInverse reverseRetract.{u} reverseRetract.{u}.rightOp
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
        change (reverseRetract.{u}.map (reverseRetract.{u}.map f).op).op = 𝟙 _ ≫ f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
        exact congrArg Quiver.Hom.op (reverseRetract_map_twice f.unop)))
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
        change reverseRetract.{u}.map (reverseRetract.{u}.map f.op).op = 𝟙 _ ≫ f ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
        exact reverseRetract_map_twice f))

private def idemReversal : (Idem : SSet.{u}).op ≅ Idem :=
  (nerveOpIso WalkingIdempotent.{u}).symm ≪≫
    nerveIsoOfInverse reverseIdempotent.{u} reverseIdempotent.{u}.rightOp
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [reverseIdempotent]))
      (CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp [reverseIdempotent]))

private theorem idemReversal_inclusion :
    opFunctor.map idemToIdemPlus.{u} ≫ idemPlusReversal.{u}.hom =
      idemReversal.{u}.hom ≫ idemToIdemPlus.{u} := by
  change opFunctor.map (nerveMap idemInclusion.{u}) ≫
      ((nerveOpIso WalkingRetract).inv ≫ nerveMap reverseRetract.{u}) =
    ((nerveOpIso WalkingIdempotent.{u}).inv ≫ nerveMap reverseIdempotent.{u}) ≫
      nerveMap idemInclusion.{u}
  have h := nerveMap_op_comp_nerveOpIso_hom idemInclusion.{u}
  have hn := congrArg
    (fun f ↦ (nerveOpIso WalkingIdempotent.{u}).inv ≫ f ≫ (nerveOpIso WalkingRetract).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at hn
  rw [← Category.assoc, ← hn, Category.assoc, Category.assoc]
  congr 1

private theorem idemToIdemPlus_rightAnodyne : IsRightAnodyne idemToIdemPlus.{u} :=
  (isCofinal_iff_isRightAnodyne_of_mono _).1 isCofinal_idemToIdemPlus

private theorem idemToIdemPlus_leftAnodyne : IsLeftAnodyne idemToIdemPlus.{u} := by
  apply (isLeftAnodyne_iff_op_isRightAnodyne _).2
  apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
  let comparison : Arrow.mk (opFunctor.map idemToIdemPlus.{u}) ≅ Arrow.mk idemToIdemPlus.{u} :=
    Arrow.isoMk idemReversal idemPlusReversal idemReversal_inclusion.symm
  exact (rightFibrations.llp.arrow_mk_iso_iff comparison).2
    ((isRightAnodyne_iff_rightAnodyneExtensions _).1 idemToIdemPlus_rightAnodyne)

/-- **HTT Lemma 5.1.4.3.** If every coherent idempotent in `C` extends to
`Idem⁺`, the same holds in the overcategory and undercategory of every
diagram `p`. The extensions restrict to the original maps into the slices. -/
theorem idempotentComplete_slices {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C)
    (hC : ∀ F : Idempotent C, ∃ G : StrongRetractionDiagram C, idemToIdemPlus ≫ G = F) :
    (∀ F : Idempotent (simplicialOvercategory p),
      ∃ G : StrongRetractionDiagram (simplicialOvercategory p), idemToIdemPlus ≫ G = F) ∧
    (∀ F : Idempotent (simplicialUndercategory p),
      ∃ G : StrongRetractionDiagram (simplicialUndercategory p), idemToIdemPlus ≫ G = F) := by
  constructor
  · intro F
    let π := simplicialOvercategoryProjection p
    obtain ⟨G, hG⟩ := hC (F ≫ π)
    have sq : CommSq F idemToIdemPlus π G := ⟨hG.symm⟩
    have : HasLiftingProperty idemToIdemPlus π :=
      idemToIdemPlus_rightAnodyne π (isRightFibration_simplicialOvercategoryProjection p)
    exact ⟨sq.lift, sq.fac_left⟩
  · intro F
    let π := simplicialUndercategoryProjection p
    obtain ⟨G, hG⟩ := hC (F ≫ π)
    have sq : CommSq F idemToIdemPlus π G := ⟨hG.symm⟩
    have : HasLiftingProperty idemToIdemPlus π :=
      idemToIdemPlus_leftAnodyne π (isLeftFibration_simplicialUndercategoryProjection p)
    exact ⟨sq.lift, sq.fac_left⟩

end HigherToposTheory
