module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem kanComplex_of_iso_for_square {X Y : SSet.{u}} [X.KanComplex] (e : X ≅ Y) :
    Y.KanComplex := by
  let : Fibration e.inv := inferInstance
  exact isFibrant_of_fibration e.inv

/-- Changing every object of a homotopy Cartesian square of Kan
complexes by an isomorphism preserves the homotopy Cartesian property. -/
theorem IsHomotopyCartesian.isoConjugate
    {P A B S P' A' B' S' : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (h : IsHomotopyCartesian fst snd f g)
    (eP : P ≅ P') (eA : A ≅ A') (eB : B ≅ B') (eS : S ≅ S') :
    IsHomotopyCartesian (eP.inv ≫ fst ≫ eA.hom) (eP.inv ≫ snd ≫ eB.hom)
      (eA.inv ≫ f ≫ eS.hom) (eB.inv ≫ g ≫ eS.hom) := by
  let f' := eA.inv ≫ f ≫ eS.hom
  let g' := eB.inv ≫ g ≫ eS.hom
  let l' := eP.inv ≫ fst ≫ eA.hom
  let r' := eP.inv ≫ snd ≫ eB.hom
  let : P'.KanComplex := kanComplex_of_iso_for_square eP
  let : A'.KanComplex := kanComplex_of_iso_for_square eA
  let : B'.KanComplex := kanComplex_of_iso_for_square eB
  let : S'.KanComplex := kanComplex_of_iso_for_square eS
  let sq : CommSq l' r' f' g' := ⟨by
    dsimp only [l', r', f', g']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc fst, h.w, Category.assoc]⟩
  obtain ⟨R, _⟩ := KanFibrationReplacement.exists_anodyne f
  let : R.obj.KanComplex := R.kanComplex_obj
  let a := eA.inv ≫ R.i
  let b := eB.inv
  let z := eS.inv
  have ha : a ≫ R.p = f' ≫ z := by
    dsimp only [a, f', z]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, R.fac]
  have hb : b ≫ g = g' ≫ z := by
    dsimp only [b, g', z]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hA : HasSimplicialHomotopyInverse a := (hasSimplicialHomotopyInverse_comp_iff_right _ _
    (hasSimplicialHomotopyInverse_of_isIso eA.inv)).2 R.hasSimplicialHomotopyInverse
  have hdW : (l' ≫ a) ≫ R.p = (r' ≫ b) ≫ g := by
    rw [Category.assoc l', Category.assoc r', ha, hb, ← Category.assoc l', sq.w, Category.assoc r']
  let d := pullback.lift (f := R.p) (g := g) (l' ≫ a) (r' ≫ b) hdW
  have hd : d = eP.inv ≫ R.gap h.toCommSq := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc eP.inv (R.gap h.toCommSq), KanFibrationReplacement.gap_fst]
      dsimp only [l', a]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    · rw [pullback.lift_snd, Category.assoc eP.inv (R.gap h.toCommSq), KanFibrationReplacement.gap_snd]
      dsimp only [r', b]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (isHomotopyCartesian_iff_of_kanCospan sq a b z ha hb hA
    (hasSimplicialHomotopyInverse_of_isIso b) (hasSimplicialHomotopyInverse_of_isIso z)).2
  change HasSimplicialHomotopyInverse d
  rw [hd]
  let : (pullback R.p g).KanComplex := kanComplex_pullback_of_fibration R.p g
  exact (hasSimplicialHomotopyInverse_comp_iff_right _ _
    (hasSimplicialHomotopyInverse_of_isIso eP.inv)).2 (h.hasSimplicialHomotopyInverse_gap R)

end

end HigherToposTheory
