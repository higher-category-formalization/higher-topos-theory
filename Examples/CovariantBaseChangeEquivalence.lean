module

import HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter4.ContravariantRightFibrationRecognition
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.FinalObjects

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd comp_lift)
open HigherToposTheory
open LeanFormalizations.Quasicategories (boundaryOneOfVertices boundaryOneOfVertices_face
  leftFibrations_iff_op_rightFibrations)
open scoped Simplicial

noncomputable section

private abbrev B : SSet.{0} := Δ[2]
private abbrev D : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev j : (Λ[2, 1] : SSet.{0}) ⟶ B := Λ[2, 1].ι
private abbrev p : B ⊗ D ⟶ B := fst _ _
private abbrev Y := Over.mk p
private abbrev ε := (Over.mapPullbackAdj j).counit.app Y

private theorem p_leftFibration : IsLeftFibration p := by
  intro n i _
  constructor
  intro a b sq
  let x : Bool := (a ≫ snd B D).app (op ⦋0⦌) (horn.distinguishedVertex i)
  have ha : a ≫ snd B D = SSet.const x := horn.hom_to_const_eq i _
  refine CommSq.HasLift.mk' ⟨lift b (SSet.const x), ?_, lift_fst _ _⟩
  rw [comp_lift, ← sq.w, SSet.comp_const, ← ha]
  exact CartesianMonoidalCategory.lift_comp_fst_snd a

private theorem p_not_trivial : ¬ (monomorphisms SSet.{0}).rlp p := by
  intro hp
  let i : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] := (boundary 1).ι
  let b : (Δ[1] : SSet.{0}) ⟶ B := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let d : (∂Δ[1] : SSet.{0}) ⟶ D := boundaryOneOfVertices false true
  let sq : CommSq (lift (i ≫ b) d) i p b := ⟨lift_fst _ _⟩
  obtain ⟨l⟩ := ((hp i inferInstance).sq_hasLift sq).exists_lift
  let e := l.l ≫ snd B D
  have he : i ≫ e = d := by
    rw [← Category.assoc, l.fac_left, lift_snd]
  have hv (k : Fin 2) : boundary.ι k ≫ i ≫ e =
      if k = 0 then SSet.const (Y := D) true else SSet.const (Y := D) false := by
    rw [he]
    exact boundaryOneOfVertices_face (SSet.const (Y := D) false) (SSet.const (Y := D) true) k
  have h₀ := hv 0
  have h₁ := hv 1
  rw [stdSimplex.hom_to_const_eq e] at h₀ h₁
  simp [SSet.comp_const] at h₀ h₁
  exact Bool.false_ne_true (congrArg SSet.yonedaEquiv (h₁.symm.trans h₀))

private theorem p_fibrant (M : ModelCategory (Over B)) : letI := M
    cofibrations (Over B) = covariantCofibrations B →
      weakEquivalences (Over B) = covariantHEquivalences B → IsFibrant Y := by
  let := M
  intro hC hW
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
  intro U V f hf
  rw [trivialCofibrations, hC, hW] at hf
  let F := (Over.postEquiv B opEquivalence).functor
  let : Mono f.left := (covariantCofibrations_iff f).1 hf.1
  let : opFunctor.{0}.IsEquivalence := opEquivalence.isEquivalence_functor
  let : Mono (F.map f).left := inferInstanceAs (Mono (opFunctor.map f.left))
  have hp := (leftFibrations_iff_op_rightFibrations p).1 ((isLeftFibration_iff_leftFibrations p).1
    p_leftFibration)
  constructor
  intro a b sq
  obtain ⟨l, hl⟩ := extends_into_rightFibration_of_contravariantHEquivalence (F.map f)
    (contravariantHEquivalences_op_of_covariantHEquivalences f hf.2) hp (F.map a)
  obtain ⟨m, hm⟩ := F.map_surjective l
  refine CommSq.HasLift.mk' ⟨m, F.map_injective ?_, Subsingleton.elim _ _⟩
  rw [Functor.map_comp, hm, hl]

private theorem j_misses_top : ¬ Function.Surjective (j.app (op ⦋2⦌)) := by
  intro hj
  obtain ⟨x, hx⟩ := hj (SSet.yonedaEquiv (𝟙 B))
  change x.val = _ at hx
  obtain ⟨i, _, hi⟩ := (mem_horn_iff_notMem_range x.val 1).1 x.property
  exact hi ⟨i, by rw [hx]; rfl⟩

private theorem counit_left : ε.left = pullback.fst p j := by
  simp [Over.mapPullbackAdj_counit_app]

private theorem counit_not_iso : ¬ IsIso ε.left := by
  intro he
  rw [counit_left] at he
  let y : B ⟶ B ⊗ D := lift (𝟙 B) (SSet.const false)
  let z := y ≫ inv (pullback.fst p j) ≫ pullback.snd p j
  have hz : z ≫ j = 𝟙 B := by
    dsimp only [z]
    rw [Category.assoc, Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    exact lift_fst _ _
  apply j_misses_top
  intro b
  exact ⟨z.app _ b, ConcreteCategory.congr_hom (congr_app hz (op ⦋2⦌)) b⟩

/-- The proper inner horn inclusion has a base that is not a quasicategory.
The two-sheeted projection over the triangle is a left fibration with discrete
two-point fibers. Its strict pullback counit misses the simplices lying above
the identity 2-simplex and is a categorical and covariant equivalence. -/
example : ¬ (Λ[2, 1] : SSet.{0}).Quasicategory ∧
    SimplicialMap.IsCategoricalEquivalence j ∧ ¬ Function.Surjective (j.app (op ⦋2⦌)) ∧
    IsLeftFibration p ∧ ¬ (monomorphisms SSet.{0}).rlp p ∧
    ((Over.pullback j).obj Y).hom = pullback.snd p j ∧
    ε.left = pullback.fst p j ∧ ¬ IsIso ε.left ∧
    SimplicialMap.IsCategoricalEquivalence ε.left ∧ covariantHEquivalences B ε := by
  have hj := SimplicialMap.isCategoricalEquivalence_horn_two_one.{0}
  refine ⟨not_quasicategory_horn_two_one, hj, j_misses_top, p_leftFibration, p_not_trivial,
    rfl, counit_left, counit_not_iso, ?_, covariantHEquivalences_covariantBaseChange_counit hj Y
      p_leftFibration⟩
  rw [counit_left]
  exact isCategoricalEquivalence_pullback_fst_of_leftFibration p_leftFibration hj

example : ∃ (M : ModelCategory (Over (Λ[2, 1] : SSet.{0}))) (N : ModelCategory (Over B)),
    letI := M; letI := N
    ∃ adj : IsQuillenAdjunction (Over.mapPullbackAdj j),
      IsFibrant Y ∧ WeakEquivalence ε ∧ adj.leftDerived.IsEquivalence := by
  obtain ⟨M, N, _, _, _, hC, hW, _, adj, he⟩ :=
    exists_covariantQuillenEquivalence SimplicialMap.isCategoricalEquivalence_horn_two_one.{0}
  let := M
  let := N
  refine ⟨M, N, adj, p_fibrant N hC hW, ?_, he⟩
  rw [weakEquivalence_iff, hW]
  exact covariantHEquivalences_covariantBaseChange_counit
    SimplicialMap.isCategoricalEquivalence_horn_two_one.{0} Y p_leftFibration
