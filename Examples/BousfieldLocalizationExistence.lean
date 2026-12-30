module

import HigherToposTheory.Chapter1.BousfieldLocalizationExistence
import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialSetSelfTensor
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter2.HomotopicMorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Simplicial sets localized at the boundary of an edge

Localize the Kan–Quillen model structure at the single map from the two endpoints of an edge
to the edge. This map becomes a weak equivalence. The walking isomorphism has two different
vertices and is local, since it is contractible. The singular simplicial set of a discrete
two-point space is a Kan complex which is not local: the map that names its two points does not
extend over the edge. Hence the localized model structure differs from the original one. The
characterization of the fibrant objects then says that the first object is local, and that the
second one is not.
-/

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace BousfieldLocalizationExistenceExamples

attribute [local instance] kanQuillenModelCategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private abbrev endpoints : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] := (boundary 1).ι

private abbrev localizingMaps : MorphismProperty SSet.{0} := .ofHoms fun _ : Unit ↦ endpoints

private abbrev twoPoints : SSet.{0} := TopCat.toSSet.obj (TopCat.of Bool)

private theorem boundary_constant {n : SimplexCategory} (x : (∂Δ[1] : SSet.{0}).obj (op n))
    (i j : Fin (n.len + 1)) : stdSimplex.asOrderHom x.1 i = stdSimplex.asOrderHom x.1 j := by
  by_contra h
  refine x.2 fun k ↦ ?_
  by_cases hk : stdSimplex.asOrderHom x.1 i = k
  · exact ⟨i, hk⟩
  · exact ⟨j, by omega⟩

/-- The map which names the two points. -/
private def namePoints : (∂Δ[1] : SSet.{0}) ⟶ twoPoints where
  app n := ↾fun x ↦ ((TopCat.of Bool).toSSetObjEquiv n).symm
    (ContinuousMap.const _ (decide (stdSimplex.asOrderHom x.1 0 = 0)))
  naturality m n φ := by
    ext x
    refine congrArg (fun b ↦ ((TopCat.of Bool).toSSetObjEquiv n).symm (ContinuousMap.const _ b)) ?_
    exact congrArg (fun k ↦ decide (k = 0)) (boundary_constant x (φ.unop.toOrderHom 0) 0)

private abbrev value {n : SimplexCategoryᵒᵖ} (x : twoPoints.obj n) :
    C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), Bool) := (TopCat.of Bool).toSSetObjEquiv n x

private theorem exists_value_vertex (g : (Δ[1] : SSet.{0}) ⟶ twoPoints) (k : Fin 2) :
    ∃ z, value (SSet.yonedaEquiv g) z =
      value (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k)) default := by
  let φ := stdSimplex.objEquiv.{0} (stdSimplex.obj₀Equiv.symm k)
  refine ⟨Convexity.StdSimplex.map φ default, ?_⟩
  have h : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) =
      twoPoints.map φ.op (SSet.yonedaEquiv g) := by
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]
  rfl

private theorem namePoints_not_extend (g : (Δ[1] : SSet.{0}) ⟶ twoPoints) :
    endpoints ≫ g ≠ namePoints := by
  intro h
  have hv (k : Fin 2) : ∃ z, value (SSet.yonedaEquiv g) z = decide (k = 0) := by
    obtain ⟨z, hz⟩ := exists_value_vertex g k
    have hk : (stdSimplex.obj₀Equiv.symm k : (Δ[1] : SSet.{0}) _⦋0⦌) ∈
        (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      intro hs
      obtain ⟨a, ha⟩ := hs (k + 1)
      have hk : k = k + 1 := ha
      omega
    refine ⟨z, hz.trans ?_⟩
    have := congrArg (fun f : (∂Δ[1] : SSet.{0}) ⟶ twoPoints ↦
      value (f.app (op ⦋0⦌) ⟨_, hk⟩) default) h
    exact this
  obtain ⟨z₀, h₀⟩ := hv 0
  obtain ⟨z₁, h₁⟩ := hv 1
  have hc : value (SSet.yonedaEquiv g) z₀ = value (SSet.yonedaEquiv g) z₁ :=
    (value (SSet.yonedaEquiv g)).continuous.isConst_of_preconnectedSpace z₀ z₁
  simp [h₀, h₁] at hc

private theorem exists_extension {C : Type*} [Category* C] [ModelCategory C] {A B X : C}
    (i : A ⟶ B) (hc : cofibrations C i) (hw : weakEquivalences C i) (hX : IsFibrant X)
    (f : A ⟶ X) : ∃ g, i ≫ g = f := by
  let : Cofibration i := ⟨hc⟩
  let : WeakEquivalence i := ⟨hw⟩
  let sq : CommSq f i (terminal.from X) (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

private theorem isFibrant_of_rlp {C : Type*} [Category* C] [ModelCategory C] {X : C}
    (h : (cofibrations C).rlp (terminal.from X)) : IsFibrant X := by
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
  exact antitone_rlp inf_le_left _ h

example : ∃ M : ModelCategory SSet.{0},
    modelCofibrations M = monomorphisms SSet.{0} ∧
      modelWeakEquivalences M endpoints ∧
      ¬ modelWeakEquivalences kanQuillenModelCategory endpoints ∧
      modelIsFibrant M coherentIso ∧ coherentIso.x₀.{0} ≠ coherentIso.x₁ ∧
      twoPoints.KanComplex ∧ ¬ modelIsFibrant M twoPoints ∧
      bousfieldLocalObjects (A := kanQuillenModelCategory) simplicialSetTensorCotensor.{0}
        simplicialSetTensorCotensor_isModelCompatible localizingMaps
          ((modelWeakEquivalences kanQuillenModelCategory).Q.obj coherentIso) ∧
      ¬ bousfieldLocalObjects (A := kanQuillenModelCategory) simplicialSetTensorCotensor.{0}
        simplicialSetTensorCotensor_isModelCompatible localizingMaps
          ((modelWeakEquivalences kanQuillenModelCategory).Q.obj twoPoints) := by
  have hK : twoPoints.KanComplex := singularSet_kanComplex _
  have hKan : modelIsFibrant kanQuillenModelCategory twoPoints := (isFibrant_iff _).2 hK
  obtain ⟨hP, hI, hJ, hc, ht⟩ := KanModelStructure.combinatorial.{0}
  let T := simplicialSetTensorCotensor.{0}
  have hT : T.IsModelCompatible := simplicialSetTensorCotensor_isModelCompatible
  have hS := le_bousfieldWeakEquivalences T hT localizingMaps _ ⟨()⟩
  obtain ⟨M, hcof, hweak, -, -, -, -, hfib⟩ := exists_bousfieldLocalization.{0} T hT
    KanModelStructure.leftProper _ _ hc ht localizingMaps
  have hmono : modelCofibrations M = monomorphisms SSet.{0} :=
    hcof.trans SSet.modelCategoryQuillen.cofibrations_eq
  have hw : modelWeakEquivalences M endpoints := hweak.ge _ hS
  have hnot (N : ModelCategory SSet.{0}) (hN : modelCofibrations N = monomorphisms SSet.{0})
      (hw : modelWeakEquivalences N endpoints) : ¬ modelIsFibrant N twoPoints := by
    intro h
    have hi : monomorphisms SSet.{0} endpoints := inferInstanceAs (Mono (boundary 1).ι)
    obtain ⟨g, hg⟩ := @exists_extension _ _ N _ _ _ endpoints (hN.ge _ hi) hw h namePoints
    exact namePoints_not_extend g hg
  have hlocal : modelIsFibrant M coherentIso := by
    refine @isFibrant_of_rlp _ _ M _ fun A B i hi ↦ ?_
    have : Mono i := hmono.le _ hi
    exact coherentIso.rlp_terminal_from i ‹_›
  exact ⟨M, hmono, hw,
    fun h ↦ hnot kanQuillenModelCategory SSet.modelCategoryQuillen.cofibrations_eq h hKan,
    hlocal, coherentIso_x₀_ne_x₁, hK, hnot M hmono hw, ((hfib _).1 hlocal).2,
    fun h ↦ hnot M hmono hw ((hfib _).2 ⟨hKan, h⟩)⟩

end BousfieldLocalizationExistenceExamples

end
