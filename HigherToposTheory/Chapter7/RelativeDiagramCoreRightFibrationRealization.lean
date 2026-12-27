module

public import HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibration
public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
public import HigherToposTheory.Chapter1.HomotopyPullback
public import HigherToposTheory.Chapter2.ContravariantModelStructure
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import HigherToposTheory.Chapter3.ContravariantHomotopyPullback
import all HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibration
import all HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter3.ContravariantHomotopyPullback

/-! A right fibration over the actual Cartesian index gives a coherent map of
relative cores. Diagonal evaluation commutes with that map, and the right-anodyne
shape comparisons are homotopy pullbacks over the original site. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open CategoryTheory.MorphismProperty HomotopicalAlgebra HigherToposTheory.BisimplicialDiagonal
  LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {T Q B : SSet.{u}} {g : T ⟶ Q} {q : Q ⟶ B}

/-- The degree maps of the actual right fibration form a single natural transformation over the site. -/
def relativeDiagramCoresRightFibrationMap (hg : rightFibrations g) (hq : IsCartesianFibration q)
    (hT : IsCartesianFibration (g ≫ q)) : relativeDiagramCores hT ⟶ relativeDiagramCores hq where
  app K := Over.homMk (relativeDiagramCoreRightFibrationMap hg hq K.unop)
    (relativeDiagramCoreRightFibrationMap_base hg hq K.unop)
  naturality {_ _} a := Over.OverMorphism.ext (relativeDiagramCoreRightFibrationMap_restrict hg hq hT a.unop).symm

/-- The standard-simplex diagram map induced by the actual right fibration. -/
abbrev relativeDiagramCoreSimplicialRightFibrationMap (hg : rightFibrations g) (hq : IsCartesianFibration q)
    (hT : IsCartesianFibration (g ≫ q)) : relativeDiagramCoreSimplicialDiagram hT ⟶
      relativeDiagramCoreSimplicialDiagram hq :=
  Functor.whiskerRight (Functor.whiskerLeft SSet.stdSimplex.op (relativeDiagramCoresRightFibrationMap hg hq hT))
    (Over.forget B)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeDiagramCoreToCotensor_rightFibrationMap (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q)) :
    relativeDiagramCoreSimplicialRightFibrationMap hg hq hT ≫ relativeDiagramCoreToCotensor hq =
      relativeDiagramCoreToCotensor hT ≫ cotensorDiagram.map g := by
  apply NatTrans.ext
  funext n
  let K := stdSimplex.obj n.unop
  change relativeDiagramCoreRightFibrationMap hg hq K ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection q K)).ι ≫ relativeDiagramForgetBase q K =
    ((cartesianEdgeSubcomplex (leftFibrationCotensorProjection (g ≫ q) K)).ι ≫
      relativeDiagramForgetBase (g ≫ q) K) ≫ (ihom K).map g
  rw [relativeDiagramCoreRightFibrationMap_ι_assoc, relativeCotensorRightFibrationMap_fst, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The coherent map of relative-core diagonals recovers the original right-fibration map under evaluation. -/
theorem relativeDiagramCoreDiagonalEvaluation_rightFibrationMap (hg : rightFibrations g)
    (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q)) :
    diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq hT) ≫
        relativeDiagramCoreDiagonalEvaluation hq = relativeDiagramCoreDiagonalEvaluation hT ≫ g := by
  simp only [relativeDiagramCoreDiagonalEvaluation, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, relativeDiagramCoreToCotensor_rightFibrationMap hg hq hT,
    CategoryTheory.Functor.map_comp, Category.assoc, diagonalCounit_natural]

set_option backward.isDefEq.respectTransparency false in
/-- A right-anodyne shape restriction gives a homotopy pullback of the actual maps
of relative cores in the contravariant model over the original site. -/
theorem isHomotopyPullback_relativeDiagramCoresRightFibrationMap_of_rightAnodyne
    (hg : rightFibrations g) (hq : IsCartesianFibration q) (hT : IsCartesianFibration (g ≫ q))
    {K L : SSet.{u}} {a : K ⟶ L} (ha : rightAnodyneExtensions a)
    [ModelCategory (Over B)] (hW : weakEquivalences (Over B) = contravariantHEquivalences B)
    (hF : fibrations (Over B) = contravariantHFibrations B) :
    let η := relativeDiagramCoresRightFibrationMap hg hq hT
    IsHomotopyPullback (CommSq.mk (η.naturality a.op)) := by
  intro η
  let p := η.app (op K)
  let r := (relativeDiagramCores hq).map a.op
  let s := (relativeDiagramCores hT).map a.op
  let t := η.app (op L)
  let D := pullback p r
  let f := pullback.lift s t (η.naturality a.op)
  let sq := IsPullback.of_hasPullback p r
  let sq' := sq.map (Over.forget B)
  let w : s.left ≫ p.left = t.left ≫ r.left := congrArg Over.Hom.left (η.naturality a.op)
  let f' := pullback.lift s.left t.left w
  have hfp : f.left = f' ≫ sq'.isoPullback.inv := by
    apply sq'.hom_ext
    · rw [Category.assoc, sq'.isoPullback_inv_fst]
      exact (congrArg Over.Hom.left (pullback.lift_fst s t (η.naturality a.op))).trans
        (pullback.lift_fst s.left t.left w).symm
    · rw [Category.assoc, sq'.isoPullback_inv_snd]
      exact (congrArg Over.Hom.left (pullback.lift_snd s t (η.naturality a.op))).trans
        (pullback.lift_snd s.left t.left w).symm
  have hwf : weakEquivalences (Over B) f := by
    rw [hW]
    apply contravariantHEquivalences_of_rlp_monomorphisms
    rw [hfp]
    dsimp only [f']
    exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (rlp_monomorphisms_relativeDiagramCoreRightFibrationComparison hg hq hT ha) (rlp_of_isIso _ _)
  have hTR (K : SSet.{u}) : rightFibrations ((relativeDiagramCores hT).obj (op K)).hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hT K)
  have hQR (K : SSet.{u}) : rightFibrations ((relativeDiagramCores hq).obj (op K)).hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_relativeDiagramCoreBase hq K)
  have hp : rightFibrations p.left := rightFibrations_relativeDiagramCoreRightFibrationMap hg hq K
  have hD : rightFibrations D.hom := (pullback.snd p r).w ▸
    rightFibrations.comp_mem _ _ (rightFibrations.of_isPullback sq' hp) (hQR L)
  have hpf (v : (Δ[0] : SSet.{u}) ⟶ B) : Fibration ((Over.pullback v ⋙ Over.forget _).map p) := by
    let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    let : ((vertexFiberFunctor v).obj ((relativeDiagramCores hq).obj (op K))).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (hQR K) v
    exact fibration_of_isRightFibration_of_kanComplex _
      ((isRightFibration_iff_rightFibrations _).2 (vertexFiberFunctor_rightFibrations v p hp))
  let R := FibrantCospanResolution.ofCospan p r
  let : Fibration R.f := R.fibration_f
  let : Fibration R.g := R.fibration_g
  let : IsFibrant R.base := R.fibrant_base
  let : WeakEquivalence R.i := R.weakEquivalence_i
  let : WeakEquivalence R.j := R.weakEquivalence_j
  let : WeakEquivalence R.k := R.weakEquivalence_k
  obtain ⟨hi, hj, hw⟩ := contravariantHomotopyPullback_of_vertexFiberFibrations hW hF sq'
    hD (hTR K) (hQR L) (hQR K) hpf R.i R.j R.k R.i_f R.j_g
  have e : R.comparison (CommSq.mk (η.naturality a.op)) = f ≫ R.comparison sq.toCommSq := by
    apply pullback.hom_ext
    · rw [R.comparison_fst, Category.assoc, R.comparison_fst, ← Category.assoc, pullback.lift_fst]
    · rw [R.comparison_snd, Category.assoc, R.comparison_snd, ← Category.assoc, pullback.lift_snd]
  have hwR : weakEquivalences (Over B) (R.comparison sq.toCommSq) := by
    convert hw using 1
    apply pullback.hom_ext
    · exact (R.comparison_fst sq.toCommSq).trans hi.symm
    · exact (R.comparison_snd sq.toCommSq).trans hj.symm
  apply (isHomotopyPullback_iff _ R).2
  rw [e, weakEquivalence_iff]
  exact (weakEquivalences (Over B)).comp_mem _ _ hwf hwR

end
end HigherToposTheory
