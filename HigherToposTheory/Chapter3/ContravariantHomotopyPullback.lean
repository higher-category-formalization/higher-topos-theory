module

public import HigherToposTheory.Chapter2.ContravariantModelCategory
public import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence

import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Contravariant homotopy pullbacks of right fibrations

[HTT Corollary 3.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=226)
(April 9, 2017, printed pp. 208–209). A strict pullback square of right fibrations
over an arbitrary simplicial set is homotopy Cartesian in the contravariant model.
The word “covariant” in the proof describes the gap whose equivalence is tested by
Corollary 2.2.3.13. Both the statement and the cited criterion are contravariant.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private noncomputable abbrev vertexFiberFunctor {S : SSet.{u}} (v : Δ[0] ⟶ S) :=
  Over.pullback v ⋙ Over.forget _

private theorem vertexFiberFunctor_rightFibrations {S : SSet.{u}} (v : Δ[0] ⟶ S)
    {X Y : Over S} (p : X ⟶ Y) (hp : rightFibrations p.left) :
    rightFibrations ((vertexFiberFunctor v).map p) :=
  rightFibrations.of_isPullback (isPullback_vertexFiberMap X.hom Y.hom p.left p.w v) hp

private theorem rightFibrations_hom_of_fibrant {S : SSet.{u}} [ModelCategory (Over S)]
    (hF : fibrations (Over S) = contravariantHFibrations S)
    (X : Over S) [IsFibrant X] : rightFibrations X.hom := by
  let t := Over.mkIdTerminal.from X
  have ht := (isFibrant_iff_of_isTerminal t Over.mkIdTerminal).1
    (inferInstance : IsFibrant X)
  exact (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_hom_of_contravariantHFibrations t (hF ▸ (fibration_iff t).1 ht))

/-- An actual pullback square of right fibrations is a contravariant homotopy
pullback if one leg is a Kan fibration after pullback to each vertex. The
comparison with a fibrant replacement retains the original projections. -/
theorem contravariantHomotopyPullback_of_vertexFiberFibrations
    {S : SSet.{u}} [ModelCategory (Over S)]
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hF : fibrations (Over S) = contravariantHFibrations S)
    {W X Y Z X' Y' Z' : Over S} {i : W ⟶ X} {j : W ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}
    (sq : IsPullback i.left j.left p.left q.left)
    (hW₀ : rightFibrations W.hom) (hX : rightFibrations X.hom)
    (hY : rightFibrations Y.hom) (hZ : rightFibrations Z.hom)
    (hp : ∀ v : Δ[0] ⟶ S, Fibration ((Over.pullback v ⋙ Over.forget _).map p))
    {p' : X' ⟶ Z'} {q' : Y' ⟶ Z'} [Fibration p'] [Fibration q'] [IsFibrant Z']
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    [WeakEquivalence a] [WeakEquivalence b] [WeakEquivalence c]
    (ha : a ≫ p' = p ≫ c) (hb : b ≫ q' = q ≫ c) :
    let gap := pullback.lift (f := p') (g := q') (i ≫ a) (j ≫ b) (by
      have comm : i ≫ p = j ≫ q := Over.OverMorphism.ext sq.w
      rw [Category.assoc, ha, Category.assoc, hb, ← Category.assoc, comm, Category.assoc])
    gap ≫ pullback.fst p' q' = i ≫ a ∧
      gap ≫ pullback.snd p' q' = j ≫ b ∧ weakEquivalences (Over S) gap := by
  intro gap
  have hsq : IsPullback i j p q := sq.of_map_of_faithful (Over.forget S)
  have gap_fst : gap ≫ pullback.fst p' q' = i ≫ a := pullback.lift_fst _ _ _
  have gap_snd : gap ≫ pullback.snd p' q' = j ≫ b := pullback.lift_snd _ _ _
  refine ⟨gap_fst, gap_snd, ?_⟩
  let : IsFibrant X' := isFibrant_of_fibration p'
  let : IsFibrant Y' := isFibrant_of_fibration q'
  have hX' := rightFibrations_hom_of_fibrant hF X'
  have hY' := rightFibrations_hom_of_fibrant hF Y'
  have hZ' := rightFibrations_hom_of_fibrant hF Z'
  have hp' : rightFibrations p'.left :=
    (isRightFibration_iff_rightFibrations _).1
      (isRightFibration_of_contravariantHFibrations (hF ▸ (fibration_iff p').1 inferInstance))
  let : IsFibrant (pullback p' q') := isFibrant_of_fibration (pullback.snd p' q')
  have hP := rightFibrations_hom_of_fibrant hF (pullback p' q')
  have pointwise {A B : Over S} (f : A ⟶ B) [WeakEquivalence f]
      (hA : rightFibrations A.hom) (hB : rightFibrations B.hom) :
      RightFibrationPointwiseEquivalence f :=
    (contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence f hA hB).1
      (hW ▸ (weakEquivalence_iff f).1 inferInstance)
  rw [hW]
  apply (contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence gap hW₀ hP).2
  intro v
  let F := vertexFiberFunctor v
  let fiberKan {A : Over S} (hA : rightFibrations A.hom) : (F.obj A).KanComplex := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    exact kanComplex_pullback_of_rightFibrations _ hA v
  let : (F.obj W).KanComplex := fiberKan hW₀
  let : (F.obj X).KanComplex := fiberKan hX
  let : (F.obj Y).KanComplex := fiberKan hY
  let : (F.obj Z).KanComplex := fiberKan hZ
  let : (F.obj X').KanComplex := fiberKan hX'
  let : (F.obj Y').KanComplex := fiberKan hY'
  let : (F.obj Z').KanComplex := fiberKan hZ'
  let : (F.obj (pullback p' q')).KanComplex := fiberKan hP
  have fiberFibration {A B : Over S} (f : A ⟶ B) (hf : rightFibrations f.left)
      [(F.obj B).KanComplex] : Fibration (F.map f) :=
    fibration_of_isRightFibration_of_kanComplex _
      ((isRightFibration_iff_rightFibrations _).2 (vertexFiberFunctor_rightFibrations v f hf))
  let : Fibration (F.map p) := hp v
  let : Fibration (F.map p') := fiberFibration p' hp'
  let : Fibration (pullback.snd (F.map p) (F.map q)) := kanFibration_pullback_snd _ _
  let : Fibration (pullback.snd (F.map p') (F.map q')) := kanFibration_pullback_snd _ _
  let : (pullback (F.map p) (F.map q)).KanComplex :=
    isFibrant_of_fibration (pullback.snd _ _)
  let : (pullback (F.map p') (F.map q')).KanComplex :=
    isFibrant_of_fibration (pullback.snd _ _)
  have haᵥ : F.map a ≫ F.map p' = F.map p ≫ F.map c := by rw [← F.map_comp, ha, F.map_comp]
  have hbᵥ : F.map b ≫ F.map q' = F.map q ≫ F.map c := by rw [← F.map_comp, hb, F.map_comp]
  have h := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (F.map b) (F.map a) (F.map c) hbᵥ haᵥ
    (pointwise b hY hY' v) (pointwise a hX hX' v) (pointwise c hZ hZ' v)
  let src := hsq.map F
  let tgt := (IsPullback.of_hasPullback p' q').map F
  change HasSimplicialHomotopyInverse (F.map gap)
  apply hasSimplicialHomotopyInverse_of_iso_square _ _ src.isoPullback.inv tgt.isoPullback.inv _ h
  apply tgt.hom_ext
  · simp only [Category.assoc, tgt.isoPullback_inv_fst, pullback.lift_fst, ← F.map_comp, gap_fst]
    rw [F.map_comp, src.isoPullback_inv_fst_assoc]
  · simp only [Category.assoc, tgt.isoPullback_inv_snd, pullback.lift_snd, ← F.map_comp, gap_snd]
    rw [F.map_comp, src.isoPullback_inv_snd_assoc]

/-- **HTT Corollary 3.3.1.6.** In the contravariant model over any `S`, the
actual gap from a strict pullback square of right fibrations to the pullback of
any fibrant replacement cospan is a weak equivalence, with both original
projection composites. Strict base change supplies right fibrancy for the
original pullback projections. -/
theorem contravariantHomotopyPullback_of_rightFibrations
    {S : SSet.{u}} [ModelCategory (Over S)]
    (hW : weakEquivalences (Over S) = contravariantHEquivalences S)
    (hF : fibrations (Over S) = contravariantHFibrations S)
    {W X Y Z X' Y' Z' : Over S} {i : W ⟶ X} {j : W ⟶ Y} {p : X ⟶ Z} {q : Y ⟶ Z}
    (sq : IsPullback i.left j.left p.left q.left)
    (hp : rightFibrations p.left) (hq : rightFibrations q.left) (hZ : rightFibrations Z.hom)
    {p' : X' ⟶ Z'} {q' : Y' ⟶ Z'} [Fibration p'] [Fibration q'] [IsFibrant Z']
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    [WeakEquivalence a] [WeakEquivalence b] [WeakEquivalence c]
    (ha : a ≫ p' = p ≫ c) (hb : b ≫ q' = q ≫ c) :
    let gap := pullback.lift (f := p') (g := q') (i ≫ a) (j ≫ b) (by
      have comm : i ≫ p = j ≫ q := Over.OverMorphism.ext sq.w
      rw [Category.assoc, ha, Category.assoc, hb, ← Category.assoc, comm, Category.assoc])
    gap ≫ pullback.fst p' q' = i ≫ a ∧
      gap ≫ pullback.snd p' q' = j ≫ b ∧ weakEquivalences (Over S) gap := by
  have hX : rightFibrations X.hom := p.w ▸ rightFibrations.comp_mem _ _ hp hZ
  have hY : rightFibrations Y.hom := q.w ▸ rightFibrations.comp_mem _ _ hq hZ
  have hW₀ : rightFibrations W.hom :=
    i.w ▸ rightFibrations.comp_mem _ _ (rightFibrations.of_isPullback sq.flip hq) hX
  have hpf (v : Δ[0] ⟶ S) : Fibration ((Over.pullback v ⋙ Over.forget _).map p) := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : ((vertexFiberFunctor v).obj Z).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hZ v
    exact fibration_of_isRightFibration_of_kanComplex _
      ((isRightFibration_iff_rightFibrations _).2 (vertexFiberFunctor_rightFibrations v p hp))
  exact contravariantHomotopyPullback_of_vertexFiberFibrations hW hF sq hW₀ hX hY hZ hpf a b c ha hb

end HigherToposTheory
