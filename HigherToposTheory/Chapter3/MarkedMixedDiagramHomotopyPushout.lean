module

public import HigherToposTheory.Chapter3.MarkedMixedDiagonalColimits
public import HigherToposTheory.Chapter3.MarkedMixedDiagonalWeakEquivalence
public import HigherToposTheory.Chapter3.MarkedMixedArrowCylinder
import all HigherToposTheory.Chapter3.MarkedMixedRealizationHomotopyPushout
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import all HigherToposTheory.Chapter3.MarkedMixedArrowCylinder

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Row := SimplicialObject SSet.{u}

private theorem rowwiseMappingCylinderOut_weak {A B : Row.{u}} (f : A ⟶ B)
    (d : SimplexCategoryᵒᵖ) : simplicialGeometricWeakEquivalences ((rowwiseMappingCylinderOut f).app d) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hj := ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
    (anodyneExtensions_rowwiseMappingCylinderTarget f d)).2
  have hid : W (𝟙 (B.obj d)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance
  have h : (rowwiseMappingCylinderTarget f).app d ≫ (rowwiseMappingCylinderOut f).app d = 𝟙 (B.obj d) :=
    NatTrans.congr_app (rowwiseMappingCylinderTarget_out f) d
  exact W.of_precomp _ _ hj (h.symm ▸ hid)

variable {A B C P : Arrow (SimplicialObject SSet.{u})} {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
  (sq : CommSq f g l r)

private def comparedCylindersMap :
    pushout (mixedArrowCylinderIn f) (mixedArrowCylinderIn g) ⟶ P :=
  pushout.desc (mixedArrowCylinderOut f ≫ l) (mixedArrowCylinderOut g ≫ r) (by
    rw [mixedArrowCylinderIn_out_assoc, mixedArrowCylinderIn_out_assoc, sq.w])

private theorem geometricWeakEquivalences_doubleCylinderComparison_of_pushout
    {A B C M V : Row.{u}} {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ M} {r : C ⟶ M}
    {p : rowwiseMappingCylinder f ⟶ V} {q : rowwiseMappingCylinder g ⟶ V} {m : V ⟶ M}
    (sq : CommSq f g l r) (h : RowwiseKanHomotopyPushout sq)
    (hs : IsPushout (rowwiseMappingCylinderIn f) (rowwiseMappingCylinderIn g) p q)
    (h₀ : p ≫ m = rowwiseMappingCylinderOut f ≫ l)
    (h₁ : q ≫ m = rowwiseMappingCylinderOut g ≫ r) (d : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences (m.app d) := by
  let e := hs.isoPushout
  let c := doubleCylinderComparison sq
  have he : e.hom ≫ c = m := by
    apply hs.hom_ext
    · rw [← Category.assoc, hs.inl_isoPushout_hom, h₀]
      exact pushout.inl_desc _ _ _
    · rw [← Category.assoc, hs.inr_isoPushout_hom, h₁]
      exact pushout.inr_desc _ _ _
  let E := (CategoryTheory.evaluation _ SSet.{u}).obj d
  have hw := geometricWeakEquivalences_doubleCylinderComparison sq h d
  have heW : simplicialGeometricWeakEquivalences (E.map e.hom) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.IsMultiplicative := by
    dsimp [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hcomp := W.comp_mem (E.map e.hom) (E.map c) heW hw
  rw [← E.map_comp, he] at hcomp
  exact hcomp

private theorem comparedCylindersMap_weak_left
    (h : RowwiseKanHomotopyPushout (Arrow.leftFunc.map_commSq sq)) (d : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences ((comparedCylindersMap sq).left.app d) := by
  let T : Arrow Row.{u} ⥤ Row.{u} := Arrow.leftFunc
  let u := (IsPushout.of_hasPushout (mixedArrowCylinderIn f) (mixedArrowCylinderIn g)).map T
  apply geometricWeakEquivalences_doubleCylinderComparison_of_pushout (T.map_commSq sq) h u
  · change T.map (pushout.inl _ _) ≫ T.map (comparedCylindersMap sq) =
      T.map (mixedArrowCylinderOut f ≫ l)
    rw [← T.map_comp, comparedCylindersMap, pushout.inl_desc]
  · change T.map (pushout.inr _ _) ≫ T.map (comparedCylindersMap sq) =
      T.map (mixedArrowCylinderOut g ≫ r)
    rw [← T.map_comp, comparedCylindersMap, pushout.inr_desc]

private theorem comparedCylindersMap_weak_right
    (h : RowwiseKanHomotopyPushout (Arrow.rightFunc.map_commSq sq)) (d : SimplexCategoryᵒᵖ) :
    simplicialGeometricWeakEquivalences ((comparedCylindersMap sq).right.app d) := by
  let T : Arrow Row.{u} ⥤ Row.{u} := Arrow.rightFunc
  let u := (IsPushout.of_hasPushout (mixedArrowCylinderIn f) (mixedArrowCylinderIn g)).map T
  apply geometricWeakEquivalences_doubleCylinderComparison_of_pushout (T.map_commSq sq) h u
  · change T.map (pushout.inl _ _) ≫ T.map (comparedCylindersMap sq) =
      T.map (mixedArrowCylinderOut f ≫ l)
    rw [← T.map_comp, comparedCylindersMap, pushout.inl_desc]
  · change T.map (pushout.inr _ _) ≫ T.map (comparedCylindersMap sq) =
      T.map (mixedArrowCylinderOut g ≫ r)
    rw [← T.map_comp, comparedCylindersMap, pushout.inr_desc]

/-- Combine the core and full rowwise homotopy pushout squares into
a single absolute Cartesian homotopy pushout of the original exact
mixed marking. -/
theorem mixedDiagonalMarking_isHomotopyPushout [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences.{u})
    (hCore : RowwiseKanHomotopyPushout (Arrow.leftFunc.map_commSq sq))
    (hFull : RowwiseKanHomotopyPushout (Arrow.rightFunc.map_commSq sq)) :
    IsHomotopyPushout (mixedDiagonalMarkingFunctor.map_commSq sq) := by
  let T := mixedDiagonalMarkingFunctor.{u}
  let i := mixedArrowCylinderIn f
  let j := mixedArrowCylinderIn g
  let p := mixedArrowCylinderOut f
  let q := mixedArrowCylinderOut g
  let c := comparedCylindersMap sq
  let : Cofibration (T.map i) := cofibration_mixedDiagonalMarkingMap hC i
    (mono_rowwiseMappingCylinderIn_app f.right)
  let : Cofibration (T.map j) := cofibration_mixedDiagonalMarkingMap hC j
    (mono_rowwiseMappingCylinderIn_app g.right)
  let : WeakEquivalence (T.map p) := weakEquivalence_mixedDiagonalMarkingMap hC hW p
    (rowwiseMappingCylinderOut_weak f.left) (rowwiseMappingCylinderOut_weak f.right)
  let : WeakEquivalence (T.map q) := weakEquivalence_mixedDiagonalMarkingMap hC hW q
    (rowwiseMappingCylinderOut_weak g.left) (rowwiseMappingCylinderOut_weak g.right)
  let : IsCofibrant (T.obj A) := allMarkedCofibrant hC _
  let t : CofibrantSpanResolution (T.map f) (T.map g) := {
    apex := T.obj A
    left := T.obj (mixedArrowCylinder f)
    right := T.obj (mixedArrowCylinder g)
    i := T.map i
    j := T.map j
    π := 𝟙 _
    π₀ := T.map p
    π₁ := T.map q
    i_π₀ := by rw [Category.id_comp, ← T.map_comp, mixedArrowCylinderIn_out]
    j_π₁ := by rw [Category.id_comp, ← T.map_comp, mixedArrowCylinderIn_out]
    cofibrant_apex := inferInstance
    cofibration_i := inferInstance
    cofibration_j := inferInstance
    weakEquivalence_π := inferInstance
    weakEquivalence_π₀ := inferInstance
    weakEquivalence_π₁ := inferInstance }
  let u := (IsPushout.of_hasPushout i j).map T
  let e := u.isoPushout
  have hu : e.hom ≫ t.comparison (T.map_commSq sq) = T.map c := by
    apply u.hom_ext
    · rw [← Category.assoc, u.inl_isoPushout_hom]
      change pushout.inl t.i t.j ≫ t.comparison (T.map_commSq sq) = T.map (pushout.inl i j) ≫ T.map c
      rw [CofibrantSpanResolution.inl_comparison]
      change T.map p ≫ T.map l = T.map (pushout.inl i j) ≫ T.map c
      rw [← T.map_comp, ← T.map_comp]
      exact congrArg T.map (pushout.inl_desc _ _ _).symm
    · rw [← Category.assoc, u.inr_isoPushout_hom]
      change pushout.inr t.i t.j ≫ t.comparison (T.map_commSq sq) = T.map (pushout.inr i j) ≫ T.map c
      rw [CofibrantSpanResolution.inr_comparison]
      change T.map q ≫ T.map r = T.map (pushout.inr i j) ≫ T.map c
      rw [← T.map_comp, ← T.map_comp]
      exact congrArg T.map (pushout.inr_desc _ _ _).symm
  let : WeakEquivalence (T.map c) := weakEquivalence_mixedDiagonalMarkingMap hC hW c
    (comparedCylindersMap_weak_left sq hCore) (comparedCylindersMap_weak_right sq hFull)
  exact (isHomotopyPushout_iff _ t).2 (weakEquivalence_of_precomp_of_fac hu)

end

end HigherToposTheory.MarkedSSet
