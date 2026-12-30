module

import HigherToposTheory.Chapter6.CartesianSectionsPrintedCounterexample

/-!
# Examples for the counterexample to printed HTT Proposition 6.3.3.8

Concrete universe-`0` witnesses and non-examples illustrating Yonoha's `[1] × 𝒮` counterexample
(Hub `#3638`) formalized in `HigherToposTheory.Chapter6.CartesianSectionsPrintedCounterexample`:

1. Both fibers over `0` and `1` contain the empty space `∅` (and are literally isomorphic to
   `spaces.{0}`), with all vertical identities present in `inhabitedBridgeTotal.{0}`.
2. There is **no** mixed 1-simplex in `inhabitedBridgeTotal.{0}` covering `0 ≤ 1` with target
   `(∅, 1)` (illustrating directly why `inhabitedBridgeProj.{0}` is an inner fibration whose fibers
   are `spaces.{0}` yet admits no Cartesian lift of `0 ≤ 1` at `(∅, 1)`).
3. `pointBridgeVertex.{0}` and `boolBridgeVertex.{0}` are concrete distinct Cartesian sections
   (evaluating at `1` to the one-point space vs the two-point space), and `pointBridgeFunctor.{0}`
   evaluates at both `0` and `1` to the terminal geometric morphism `Δ⁰ ⟶ spaces.{0}`, while
   `cartesianSections inhabitedBridgeProj.{0}` has no initial object and is not an ∞-topos.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.CartesianSectionsPrintedCounterexample
open HigherToposTheory.ProSpaceShapeCounitFailure
open scoped Simplicial

namespace HigherToposTheoryExamples

/-- The empty Kan complex in `KanCat.{0}`. -/
private def emptyKan0 : KanCat.{0} := discreteKan PEmpty.{1}

/-- Concrete fiber-0 and fiber-1 vertices representing the empty space in `inhabitedBridgeTotal.{0}`:
the vertical identity 1-simplex at `(∅, α)` lies in `inhabitedBridgeTotalSubcomplex.{0}` for both
`α = idx0` and `α = idx1`. -/
example (α : IndexPoset.{0}) :
    (SSet.yonedaEquiv
      (lift (SSet.const (spaces.ofKan emptyKan0))
        (SSet.const (nerveVertex α)) :
          (Δ[1] : SSet.{1}) ⟶ spaces.{0} ⊗ nerve IndexPoset.{0})) ∈
      inhabitedBridgeTotalSubcomplex.{0}.obj (op ⦋1⦌) := by
  rw [mem_inhabitedBridgeTotalSubcomplex_iff]
  intro i j hi hj
  have hsnd : (snd spaces.{0} (nerve IndexPoset.{0})).app (op ⦋1⦌)
      (SSet.yonedaEquiv (lift (SSet.const (spaces.ofKan emptyKan0))
        (SSet.const (nerveVertex α)) :
          (Δ[1] : SSet.{1}) ⟶ spaces.{0} ⊗ nerve IndexPoset.{0})) =
      SSet.yonedaEquiv (SSet.const (X := (Δ[1] : SSet.{1})) (nerveVertex α)) := by
    rw [← SSet.yonedaEquiv_comp, CartesianMonoidalCategory.lift_snd]
  rw [hsnd] at hi hj
  change α = idx0 at hi
  change α = idx1 at hj
  exact absurd (congrArg ULift.down (hi.symm.trans hj)) (by decide)

/-- Non-example (forbidden mixed arrow): there is no 1-simplex in `inhabitedBridgeTotal.{0}`
covering the unique nondegenerate arrow `0 ≤ 1` of `N([1])` whose target vertex in `spaces.{0}` is
the empty space `emptyKan0`. In particular, `inhabitedBridgeProj.{0}` is an inner fibration whose
fibers are `spaces.{0}`, yet has no arrow (hence no Cartesian lift) over `0 ≤ 1` ending at
`(∅, 1)`. -/
example :
    ¬ ∃ σ : inhabitedBridgeTotal.{0} _⦋1⦌,
      inhabitedBridgeProj.{0}.app (op ⦋1⦌) σ = SSet.yonedaEquiv edge01.{0} ∧
      spaces.vertexEquiv
        ((fst spaces.{0} (nerve IndexPoset.{0})).app (op ⦋0⦌)
          ((spaces.{0} ⊗ nerve IndexPoset.{0}).δ 0 σ.val)) = emptyKan0 := by
  rintro ⟨σ, hproj, htgt⟩
  rw [inhabitedBridgeProj_app_eq] at hproj
  have h0 : ((snd spaces.{0} (nerve IndexPoset.{0})).app (op ⦋1⦌) σ.val).obj 0 = idx0 := by
    rw [hproj]
    exact edge01_obj 0
  have h1 : ((snd spaces.{0} (nerve IndexPoset.{0})).app (op ⦋1⦌) σ.val).obj 1 = idx1 := by
    rw [hproj]
    exact edge01_obj 1
  have hpt : HasPoint (((fst spaces.{0} (nerve IndexPoset.{0})).app (op ⦋1⦌) σ.val).obj ⟨⟨1⟩⟩) :=
    (mem_inhabitedBridgeTotalSubcomplex_iff σ.val).1 σ.property 0 1 h0 h1
  have hnat : (fst spaces.{0} (nerve IndexPoset.{0})).app (op ⦋0⦌)
      ((spaces.{0} ⊗ nerve IndexPoset.{0}).δ 0 σ.val) =
      spaces.{0}.δ 0 ((fst spaces.{0} (nerve IndexPoset.{0})).app (op ⦋1⦌) σ.val) :=
    (NatTrans.naturality_apply (fst spaces.{0} (nerve IndexPoset.{0}))
      (SimplexCategory.δ (n := 0) 0).op σ.val).symm
  rw [hnat] at htgt
  have heq : (((fst spaces.{0} (nerve IndexPoset.{0})).app (op ⦋1⦌) σ.val).obj ⟨⟨1⟩⟩) =
      emptyKan0 := htgt
  rw [heq] at hpt
  exact hpt.elim fun x ↦ x.elim

/-- Concrete distinction of the two positive Cartesian-section witnesses `pointBridgeVertex.{0}` and
`boolBridgeVertex.{0}`: evaluating at `idx1` produces the one-point space vs the two-point space,
so the two Cartesian sections are not equal. -/
example : pointBridgeVertex.{0} ≠ boolBridgeVertex.{0} := by
  intro h
  let ev1 := cartesianSectionsEvaluation inhabitedBridgeProj.{0} (nerveVertex idx1) ≫
    (inhabitedBridgeFiberIso.{0} idx1).hom
  have hpt : SSet.const pointBridgeVertex.{0} ≫ ev1 = SSet.const (spaces.ofKan onePointSpace.{0}) :=
    constBridgeCartesianVertex_evaluation_comp_fiberIso onePointSpace.{0} ⟨PUnit.unit⟩ idx1
  have hbool : SSet.const boolBridgeVertex.{0} ≫ ev1 =
      SSet.const (spaces.ofKan (discreteKan (ULift.{0} Bool))) :=
    constBridgeCartesianVertex_evaluation_comp_fiberIso
      (discreteKan (ULift.{0} Bool)) ⟨ULift.up false⟩ idx1
  have hconst : SSet.const (X := (Δ[0] : SSet.{1})) (spaces.ofKan onePointSpace.{0}) =
      SSet.const (X := (Δ[0] : SSet.{1})) (spaces.ofKan (discreteKan (ULift.{0} Bool))) := by
    rw [← hpt, ← hbool, h]
  have hk : onePointSpace.{0} = discreteKan (ULift.{0} Bool) := by
    have hv := congrArg (fun m : (Δ[0] : SSet.{1}) ⟶ spaces.{0} ↦
      spaces.vertexEquiv (SSet.yonedaEquiv m)) hconst
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, spaces.vertexEquiv_ofKan,
      spaces.vertexEquiv_ofKan] at hv
    exact hv
  have hsub : Subsingleton ((discreteKan (ULift.{0} Bool)).obj _⦋0⦌) := by
    rw [← hk]
    exact ⟨fun _ _ ↦ rfl⟩
  have hft : ULift.up false = ULift.up true :=
    @Subsingleton.elim _ hsub (ULift.up false) (ULift.up true)
  exact Bool.false_ne_true (congrArg ULift.down hft)

/-- End-to-end universe-`0` summary of Yonoha's counterexample: `IndexPoset.{0}` is a nontrivial
small filtered poset, `inhabitedBridgeProj.{0}` is an inner fibration whose strict fibers are
∞-topoi, `pointBridgeFunctor.{0}` evaluates to a geometric morphism at every `α : IndexPoset.{0}`,
yet `cartesianSections inhabitedBridgeProj.{0}` has no initial object, is not an ∞-topos, and
`pointBridgeFunctor.{0}` is not a geometric morphism. -/
example :
    idx0.{0} ≠ idx1.{0} ∧
      SSet.InnerFibration inhabitedBridgeProj.{0} ∧
      (∀ α : IndexPoset.{0}, IsInfinityTopos.{0, 1}
        (pullback inhabitedBridgeProj.{0}
          (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex α)))) ∧
      (∀ α : IndexPoset.{0}, ∃ g : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1})
          (pullback inhabitedBridgeProj.{0}
            (SSet.const (X := (Δ[0] : SSet.{1})) (nerveVertex α))),
        g.pushforward =
          pointBridgeFunctor.{0} ≫
            cartesianSectionsEvaluation inhabitedBridgeProj.{0} (nerveVertex α)) ∧
      ¬ (∃ y : (cartesianSections inhabitedBridgeProj.{0} : SSet.{1}) _⦋0⦌,
        LeanFormalizations.Quasicategories.IsInitial
          (cartesianSections inhabitedBridgeProj.{0} : SSet.{1}) y) ∧
      ¬ IsInfinityTopos.{0, 1} (cartesianSections inhabitedBridgeProj.{0} : SSet.{1}) ∧
      ¬ (∃ g : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1})
          (cartesianSections inhabitedBridgeProj.{0} : SSet.{1}),
        g.pushforward = pointBridgeFunctor.{0}) :=
  ⟨by decide,
    inferInstance,
    isInfinityTopos_inhabitedBridgeFiber.{0},
    exists_geometricMorphism_pointBridgeFunctor_evaluation.{0},
    not_exists_isInitial_cartesianSections_inhabitedBridgeProj.{0},
    not_isInfinityTopos_cartesianSections_inhabitedBridgeProj.{0},
    not_exists_geometricMorphism_pointBridgeFunctor.{0}⟩

end HigherToposTheoryExamples
