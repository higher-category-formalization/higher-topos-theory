module

import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedApex
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage
import all HigherToposTheory.Chapter7.SpaceColimitComponents

/-! Evaluate a bounded diagram arrow on the actual components of its original stages. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisEquivalenceRecognition SliceClassification

universe v

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def stageValueHom {T V : SSet.{v}} {a b : T ⟶ V}
    (φ : functorHomotopyObj a ⟶ functorHomotopyObj b) (j : T _⦋0⦌) :
    HomotopyCategory.mk (a.app (op ⦋0⦌) j) ⟶ .mk (b.app (op ⦋0⦌) j) :=
  eqToHom (congrArg HomotopyCategory.mk (eval_functionSpaceVertex a j).symm) ≫
    (mapHomotopyCategory (evalAtVertex j V)).map φ ≫
    eqToHom (congrArg HomotopyCategory.mk (eval_functionSpaceVertex b j))

private theorem stageValueHom_comp {T V : SSet.{v}} {a b c : T ⟶ V}
    (φ : functorHomotopyObj a ⟶ functorHomotopyObj b)
    (ψ : functorHomotopyObj b ⟶ functorHomotopyObj c) (j : T _⦋0⦌) :
    stageValueHom (φ ≫ ψ) j = stageValueHom φ j ≫ stageValueHom ψ j := by
  simp only [stageValueHom, Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

private theorem stageValueHom_edge {T V : SSet.{v}} {a b : T ⟶ V}
    (e : Edge (functionSpaceVertexEquiv _ _ a) (functionSpaceVertexEquiv _ _ b)) (j : T _⦋0⦌) :
    stageValueHom (homMk e) j = homMk (functionSpaceEdgeValue e j) := by
  unfold stageValueHom
  rw [mapHomotopyCategory_map_homMk]
  have h := LeanFormalizations.Quasicategories.homMk_ofEq (e.map (evalAtVertex j V))
    (eval_functionSpaceVertex a j) (eval_functionSpaceVertex b j)
  have hh := congrArg (fun t ↦ eqToHom (congrArg HomotopyCategory.mk
    (eval_functionSpaceVertex a j).symm) ≫ t) h
  simpa only [functionSpaceEdgeValue, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    using hh.symm

private theorem stageValueHom_eqToHom {T V : SSet.{v}} {a b : T ⟶ V}
    (e : a = b) (j : T _⦋0⦌) :
    stageValueHom (eqToHom (congrArg functorHomotopyObj e)) j =
      eqToHom (congrArg (fun f : T ⟶ V ↦ HomotopyCategory.mk (f.app (op ⦋0⦌) j)) e) := by
  subst b
  simp [stageValueHom]

private theorem stageValueHom_homotopy {T V : SSet.{v}} {a b : T ⟶ V}
    (H : SSet.Homotopy a b) (j : T _⦋0⦌) :
    stageValueHom (natTransHom H) j = homMk (homEdge H j) :=
  evaluation_natTransHom H j

end

end HigherToposTheory.HoyoisTestSpaceNaturality
