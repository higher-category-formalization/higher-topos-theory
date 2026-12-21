module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentRightConsumer
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.BoundaryEvaluation
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.LeftRowPackaging
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.RightFamilyReconstruction

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet Opposite
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

open TwistedAttachment

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev J (n : ℕ) := (Δ[n] : SSet.{u})
private abbrev B (n : ℕ) := (boundary.{u} n).toSSet
private abbrev inc (n : ℕ) := (boundary.{u} n).ι

/-- The original final vertex of the boundary before reflection. -/
def leftBoundaryFinalVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ B (n+1) :=
  SSet.yonedaEquiv.symm (boundaryLastVertex n)

theorem leftBoundaryFinalVertex_ι (n : ℕ) :
    leftBoundaryFinalVertex.{u} n ≫ inc (n+1) =
      SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n+1))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, leftBoundaryFinalVertex, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_const]
  rfl

theorem rightBoundaryInitialVertex_yoneda (n : ℕ) :
    SSet.yonedaEquiv (rightBoundaryInitialVertex.{u} n) = boundaryFirstVertex n := by
  apply Subtype.ext
  apply stdSimplex.ext
  intro i
  rfl

theorem reflectedBoundary_first (n : ℕ) :
    rightBoundaryInitialVertex.{u} n ≫ (boundaryParameterIso (n+1)).hom =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (leftBoundaryFinalVertex n) := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  apply (cancel_mono (opFunctor.map (inc (n+1)))).mp
  rw [Category.assoc, boundaryParameterIso_ι, rightBoundaryInitialVertex_ι_assoc,
    Category.assoc, ← Functor.map_comp, leftBoundaryFinalVertex_ι]
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  change (0 : Fin (n+1+1)).rev = Fin.last (n+1)
  exact Fin.rev_zero _

private theorem reflectedFirst_to_final (n : ℕ) :
    (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (rightSimplexZero (n+1)) ≫
      (stdSimplex.opIso ⦋n+1⦌).hom = leftBoundaryFinalVertex n ≫ inc (n+1) := by
  rw [leftBoundaryFinalVertex_ι]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  change (0 : Fin (n+1+1)).rev = Fin.last (n+1)
  exact Fin.rev_zero _

theorem reflectedHigherRow_src (n : ℕ) :
    rightTwistedRow.{u} n ≫ twistedMirror n ≫ src (J n) = (stdSimplex.opIso ⦋n⦌).inv := by
  rw [twistedMirror_src, ← Category.assoc, rightTwistedRow_tgt, Category.id_comp]

theorem reflectedHigherRow_tgt (n : ℕ) :
    rightTwistedRow.{u} (n+1) ≫ twistedMirror (n+1) ≫ tgt (J (n+1)) =
      stdSimplex.isTerminalObj₀.from (J (n+1)) ≫ leftBoundaryFinalVertex n ≫ inc (n+1) := by
  rw [twistedMirror_tgt, reassoc_of% rightTwistedRow_src]
  simp only [reflectedFirst_to_final]

/-- Right-family parameter of the reflected higher shell, in the opposite
of the original boundary parameter. -/
abbrev leftHigherShellSource (n : ℕ) : (rightTwistedShell.{u} n).toSSet ⟶ (B n).op :=
  rightTwistedShellTarget n ≫ (boundaryParameterIso n).hom

/-- Left-family parameter of the reflected shell, in the prescribed
original simplex. -/
abbrev leftHigherShellTarget (n : ℕ) : (rightTwistedShell.{u} n).toSSet ⟶ J n :=
  (rightTwistedShell n).ι ≫ twistedMirror n ≫ tgt (J n)

theorem leftHigherShellSource_ι (n : ℕ) :
    leftHigherShellSource.{u} n ≫ opFunctor.map (inc n) =
      (rightTwistedShell n).ι ≫ twistedMirror n ≫ src (J n) := by
  dsimp only [leftHigherShellSource]
  rw [Category.assoc, boundaryParameterIso_ι, ← Category.assoc,
    rightTwistedShellTarget_ι, Category.assoc, twistedMirror_src]

theorem leftHigherBoundarySource (n : ℕ) :
    rightTwistedBoundaryToShell.{u} n ≫ leftHigherShellSource n =
      twistedMirrorBoundary n ≫ src (B n) := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  apply (cancel_mono (opFunctor.map (inc n))).mp
  rw [Category.assoc, leftHigherShellSource_ι, rightTwistedBoundaryToShell_ι_assoc,
    ← twistedMirrorBoundary_ι_assoc, Category.assoc, src_naturality]

theorem leftHigherBoundaryTarget (n : ℕ) :
    rightTwistedBoundaryToShell.{u} n ≫ leftHigherShellTarget n =
      twistedMirrorBoundary n ≫ tgt (B n) ≫ inc n := by
  dsimp only [leftHigherShellTarget]
  rw [rightTwistedBoundaryToShell_ι_assoc, ← twistedMirrorBoundary_ι_assoc, tgt_naturality]

theorem leftHigherRowBoundarySource (n : ℕ) :
    rightTwistedRowBoundary.{u} n ≫ leftHigherShellSource n = (boundaryParameterIso n).hom := by
  dsimp only [leftHigherShellSource]
  rw [rightTwistedRowBoundary_target_assoc]

theorem leftHigherRowBoundaryTarget (n : ℕ) :
    rightTwistedRowBoundary.{u} (n+1) ≫ leftHigherShellTarget (n+1) =
      stdSimplex.isTerminalObj₀.from (B (n+1)) ≫ leftBoundaryFinalVertex n ≫ inc (n+1) := by
  dsimp only [leftHigherShellTarget]
  rw [rightTwistedRowBoundary_ι_assoc, reflectedHigherRow_tgt]
  rw [reassoc_of% (show inc (n+1) ≫ stdSimplex.isTerminalObj₀.from (J (n+1)) =
    stdSimplex.isTerminalObj₀.from (B (n+1)) from stdSimplex.isTerminalObj₀.hom_ext _ _)]

theorem reflectedHigherRow_zero (n : ℕ) :
    twistedPoint.{u} ≫ Tmap (rightBoundaryInitialVertex n) ≫ twistedMirrorBoundary (n+1) =
      twistedPoint ≫ Tmap (leftBoundaryFinalVertex n) := by
  apply (cancel_mono (Tmap (inc (n+1)))).mp
  simp only [Category.assoc, twistedMirrorBoundary_ι]
  rw [← Category.assoc (Tmap (rightBoundaryInitialVertex n)), ← Tmap_comp,
    rightBoundaryInitialVertex_ι, ← Tmap_comp, leftBoundaryFinalVertex_ι]
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  change (0 : Fin (n+1+1)).rev = Fin.last (n+1)
  exact Fin.rev_zero _

end
end HigherToposTheory.AdjointFunctorCategories
