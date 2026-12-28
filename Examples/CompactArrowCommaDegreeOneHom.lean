module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter7.CompactArrowCommaDegreeOneHom
import all Examples.CompactArrowPointComma
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# The compact comma Hom comparison under empty-to-point pullback
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory SliceClassification
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

/-- The actual map from the empty space to the point. -/
def emptyToPoint : Y.Edge V U :=
  spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom (PEmpty.elim : PEmpty → Fin 1)))

set_option backward.isDefEq.respectTransparency false in
/-- For the displayed compact arrow from four points, restrict the native
counit comparison along the actual empty-to-point map. Both copies of the
endpoint section are then over the empty space, where the canonical Kan
comparison is still induced by the same lifted arrow. -/
theorem moving_compactCommaDegreeOneCounitComparison :
    let d := overcategoryVertex emptyToPoint
    let q := compactArrowCommaCoreBase F
    ∃ s : Over.mk (sliceProj U) ⟶ Over.mk q,
      q.app (op ⦋0⦌) (s.left.app (op ⦋0⦌) d) = V ∧
      let D := originalFixedEndpointFamily isInfinityTopos_spaces F U s.left s.left
      letI : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
      let hD := rightFibrations_originalFixedEndpointFamily isInfinityTopos_spaces F U s s
      letI : InnerFibration D.hom := ((isRightFibration_iff_rightFibrations D.hom).2 hD).innerFibration
      letI : D.left.Quasicategory := quasicategory_of_innerFibration D.hom
      ∃ (T : Y _⦋0⦌) (test : sliceOver U ⟶ sliceOver T) (b : (sliceOver T) _⦋0⦌)
        (R : sliceOver T ⟶ sliceOver U) (ε : SSet.Homotopy (R ≫ test) (𝟙 (sliceOver T))),
        let p := arrowsIntoProjection test b
        let z := arrowsIntoVertex test (homEdge ε b)
        letI : (sliceOver T).Quasicategory := quasicategory_simplicialOvercategory _
        let hp := rightFibrations_arrowsIntoProjection test b
        letI : (arrowsInto test b).Quasicategory := quasicategory_arrowsInto test b
        ∃ (e : D.left _⦋0⦌)
          (h : SSet.const (X := Δ[0]) e ≫ D.hom = SSet.const (X := Δ[0]) z ≫ p)
          (k : rightFibrationFiberToKan D.hom hD d ≅ rightFibrationFiberToKan p hp d),
          rightFibrationSliceComparison D.hom hD e d ≫ k.hom =
            (rightFibrationBaseSliceToKanIsoOfEq D.hom p e z d h).hom ≫
              rightFibrationSliceComparison p hp z d := by
  intro d q
  let p := compactArrowPointCommaBase Y F
  let hC := isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F
  let x := SSet.yonedaEquiv y
  let a : compactArrowCommaCore F _⦋0⦌ := ⟨x, (hC.mem_cartesianEdgeSubcomplex_iff x).2
    (fun i j h ↦ (show False by omega).elim)⟩
  have ha : SSet.const (X := Δ[0]) a ≫ q = SSet.const U := by
    change SSet.const (X := Δ[0]) a ≫ (cartesianEdgeSubcomplex p).ι ≫ p = _
    rw [← Category.assoc, SSet.const_comp]
    change SSet.const (X := Δ[0]) x ≫ p = _
    have hx : SSet.const (X := Δ[0]) x = y := by
      apply SSet.yonedaEquiv.injective
      exact SSet.yonedaEquiv_const x
    rw [hx]
    exact y_base
  let hq := (isRightFibration_iff_rightFibrations q).1
    (isRightFibration_compactArrowCommaCoreBase isInfinityTopos_spaces F)
  let b : (Δ[0] : SSet.{1}) ⟶ Y := SSet.const U
  let C₀ : Over.mk (simplicialOvercategoryProjection b) ≅ Over.mk (leftJoinExtensionsProjection b) :=
    Over.isoMk (simplicialOvercategoryIsoShared b) (simplicialOvercategoryIsoShared_projection b)
  let C : Over.mk (sliceProj U) ≅ rightFibrationBaseSlice q a :=
    C₀ ≪≫ eqToIso (congrArg (fun f ↦ Over.mk (leftJoinExtensionsProjection f)) ha.symm)
  let s := C.hom ≫ rightFibrationSliceRepresentative q hq a
  have hs : q.app (op ⦋0⦌) (s.left.app (op ⦋0⦌) d) = V := by
    have h := congrArg (fun f : sliceOver U ⟶ Y ↦ f.app (op ⦋0⦌) d) s.w
    change q.app (op ⦋0⦌) (s.left.app (op ⦋0⦌) d) = (sliceProj U).app (op ⦋0⦌) d at h
    have hd : (sliceProj U).app (op ⦋0⦌) d = V :=
      simplicialOvercategoryProjection_overcategoryVertex emptyToPoint
    exact h.trans hd
  let hD := rightFibrations_originalFixedEndpointFamily isInfinityTopos_spaces F U s s
  obtain ⟨T, test, b, R, ε, _, _, e, h, _, _, _, hProbe⟩ :=
    exists_finalCompactProbeCounitAndComparison isInfinityTopos_spaces s s hD
  obtain ⟨k, hk⟩ := hProbe d
  exact ⟨s, hs, T, test, b, R, ε, e, h, k, hk⟩

end
end HigherToposTheory.Examples.CompactArrowPointComma
