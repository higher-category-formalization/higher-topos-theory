module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedApexClassCoherence
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEvaluatedPasting
import all HigherToposTheory.Chapter5.CompactPresheaves

/-! The original augmentation loop in its native Kan coordinates. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

universe u

noncomputable section

private abbrev PrismAugmentationLoop {V B : SSet.{u}} [V.KanComplex]
    (A : V ⟶ B) {p x z : V _⦋0⦌}
    (t : Edge p z) (s : Edge x z)
    (d : HomotopyCategory.mk (A.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (A.app (op ⦋0⦌) p)) : Prop :=
  letI := homotopyCategory_isGroupoid_of_kanComplex (X := V)
  (mapHomotopyCategory A).map (homMk t ≫ inv (homMk s)) ≫ d = 𝟙 _

private theorem prismAugmentationLoop_change_map {V B : SSet.{u}} [V.KanComplex]
    {A A' : V ⟶ B} (hA : A = A') {p x z : V _⦋0⦌} {c : B _⦋0⦌}
    (t : Edge p z) (s : Edge x z)
    (H : Edge (A'.app (op ⦋0⦌) x) c) (q : Edge c (A'.app (op ⦋0⦌) p))
    (h : PrismAugmentationLoop A t s
      (homMk (H.ofEq (congrArg (fun f => f.app (op ⦋0⦌) x) hA.symm) rfl) ≫
        homMk (q.ofEq rfl (congrArg (fun f => f.app (op ⦋0⦌) p) hA.symm)))) :
    PrismAugmentationLoop A' t s (homMk H ≫ homMk q) := by
  subst A'
  change PrismAugmentationLoop A t s (homMk H ≫ homMk q) at h
  exact h

private theorem prismAugmentationLoop_same_path_simplices {V B : SSet.{u}} [V.KanComplex]
    (A : V ⟶ B) {p x z : V _⦋0⦌} {c c' : B _⦋0⦌}
    (t : Edge p z) (s : Edge x z)
    (H : Edge (A.app (op ⦋0⦌) x) c) (H' : Edge (A.app (op ⦋0⦌) x) c')
    (q : Edge c (A.app (op ⦋0⦌) p)) (q' : Edge c' (A.app (op ⦋0⦌) p))
    (hH : H.edge = H'.edge) (hq : q.edge = q'.edge) :
    PrismAugmentationLoop A t s (homMk H ≫ homMk q) ↔
      PrismAugmentationLoop A t s (homMk H' ≫ homMk q') := by
  have hc : c = c' := edgeTarget_eq_of_simplex_eq hH
  subst c'
  rw [Edge.ext hH, Edge.ext hq]


end

end HigherToposTheory.HoyoisEquivalenceRecognition
