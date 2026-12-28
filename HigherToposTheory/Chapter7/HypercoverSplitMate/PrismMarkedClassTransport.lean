module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter5.CompactPresheaves
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-! Remove the endpoint casts used by the prism comparison and read its
class in the augmentation coordinates of the anchor and refined stages. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

universe u

noncomputable section

private theorem prismMarkedLocalClass_transport
    {U V B C : SSet.{u}} (m : U ⟶ V) (A₀ : V ⟶ B) (A₁ : V ⟶ C) (ρ : B ⟶ C)
    (hA : A₀ ≫ ρ = A₁)
    {x y y' : U _⦋0⦌} {g : V _⦋0⦌} {c₀ : B _⦋0⦌} {c₁ : C _⦋0⦌}
    (q : Edge x y) (q' : Edge x y') (hy : y = y') (hq : q.edge = q'.edge)
    (H₀ : Edge ((m ≫ A₀).app (op ⦋0⦌) x) c₀)
    (H₁ : Edge ((m ≫ A₁).app (op ⦋0⦌) y) (ρ.app (op ⦋0⦌) c₀))
    (H₁' : Edge ((m ≫ A₁).app (op ⦋0⦌) y') c₁)
    (hH : H₁.edge = H₁'.edge) (hc : ρ.app (op ⦋0⦌) c₀ = c₁)
    (s₀ : Edge c₀ (A₀.app (op ⦋0⦌) g)) (s₁ : Edge c₁ (A₁.app (op ⦋0⦌) g))
    (H₀' : Edge ((m ≫ A₁).app (op ⦋0⦌) x) (ρ.app (op ⦋0⦌) c₀))
    (s₀' s₁' : Edge (ρ.app (op ⦋0⦌) c₀) (A₁.app (op ⦋0⦌) g))
    (hh₀ : H₀'.edge = (H₀.map ρ).edge)
    (hs₀ : s₀'.edge = (s₀.map ρ).edge) (hs₁ : s₁'.edge = s₁.edge)
    (h :
      homMk ((q.map m).map A₁) ≫ (homMk H₁ ≫ homMk s₁') = homMk H₀' ≫ homMk s₀') :
    (mapHomotopyCategory (A₀ ≫ ρ)).map (homMk (q'.map m)) ≫
      (homMk (H₁'.ofEq (congrArg (fun f => (m ≫ f).app (op ⦋0⦌) y') hA.symm) rfl) ≫
        homMk (s₁.ofEq rfl (congrArg (fun f => f.app (op ⦋0⦌) g) hA.symm))) =
      (mapHomotopyCategory ρ).map (homMk H₀ ≫ homMk s₀) := by
  subst A₁ y' c₁
  have eqQ : q = q' := Edge.ext hq
  have eqH : H₁ = H₁' := Edge.ext hH
  have eqH₀ : H₀' = H₀.map ρ := Edge.ext hh₀
  have eqS₀ : s₀' = s₀.map ρ := Edge.ext hs₀
  have eqS₁ : s₁' = s₁ := Edge.ext hs₁
  subst q' H₁' H₀' s₀' s₁'
  change homMk ((q.map m).map (A₀ ≫ ρ)) ≫ homMk H₁ ≫ homMk s₁ =
    (mapHomotopyCategory ρ).map (homMk H₀ ≫ homMk s₀)
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  exact h

end

end HigherToposTheory.HoyoisEquivalenceRecognition
