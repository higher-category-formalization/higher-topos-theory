module

public import HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
public import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
public import LeanFormalizations.Quasicategories.Cofinality
import HigherToposTheory.Chapter3.CartesianTrivialFibrations
import HigherToposTheory.Chapter3.MarkedAnodyneLeftBaseChange
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CofinalPushouts
import LeanFormalizations.Quasicategories.BoundaryFactorization

/-!
# Cartesian fibrations over left cofinal bases

[HTT Lemma 3.3.4.1, printed p. 217](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=235)
identifies the naturally marked projection of a Cartesian fibration pulled back
along a left cofinal map as a Cartesian equivalence over the point.

We use the source's graph factorization through a contractible Kan product.
For its left anodyne inclusion we reuse the absolute marked pullback theorem.
For its product projection we use trivial Kan lifting and reflection of the
natural markings.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.MarkedSSet

private theorem absoluteCartesianEquivalences_naturalBaseChangeMap_of_trivial
    {X' X S' S : SSet.{u}} {f : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {q : S' ⟶ S}
    (h : IsPullback f p' p q) (hp : IsCartesianFibration p)
    (hq : (monomorphisms SSet.{u}).rlp q) :
    absoluteCartesianEquivalences (naturalBaseChangeMap h hp) := by
  apply isCartesianEquivalence_of_rlp_cofibrationsOver
  exact (rlp_cofibrationsOver_iff _).2
    ⟨(monomorphisms SSet.{u}).rlp.of_isPullback h.flip hq,
      fun e he ↦ (mem_natural_baseChange_iff h hp e).2 he⟩

/-- HTT Lemma 3.3.4.1. The projection of any pullback of a Cartesian fibration along
a left cofinal map is an absolute Cartesian equivalence with the natural markings. -/
theorem absoluteCartesianEquivalences_naturalBaseChangeMap_of_isLeftCofinal
    {X' X S' S : SSet.{u}} {f : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {q : S' ⟶ S}
    (h : IsPullback f p' p q) (hp : IsCartesianFibration p) (hq : IsLeftCofinal q) :
    absoluteCartesianEquivalences (naturalBaseChangeMap h hp) := by
  let K := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp
    (terminal.from S')
  let g : S' ⟶ S ⨯ K.Z := prod.lift q K.i
  let r : S ⨯ K.Z ⟶ S := prod.fst
  have hgr : g ≫ r = q := prod.lift_fst _ _
  have : Mono K.i := K.hi
  have : Mono g := mono_of_mono_fac (prod.lift_snd q K.i)
  have hK : (monomorphisms SSet.{u}).rlp (terminal.from K.Z) := by
    rw [← terminalIsTerminal.hom_ext K.p (terminal.from K.Z)]
    exact K.hp
  have hr : (monomorphisms SSet.{u}).rlp r :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (IsPullback.of_hasBinaryProduct' S K.Z).flip hK
  have hrOp := SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms
    ((rlp_monomorphisms_op_iff r).2 hr)
  have hgOp : IsCofinal (SSet.opFunctor.map g) := by
    apply (isCofinal_comp_iff_of_isCategoricalEquivalence _ hrOp).1
    rw [← SSet.opFunctor.map_comp, hgr]
    exact (isLeftCofinal_iff_isCofinal_opFunctor q).1 hq
  have : Mono (SSet.opFunctor.map g) := SSet.opEquivalence.functor.map_mono g
  have hg : leftAnodyneExtensions g :=
    (isLeftAnodyne_iff_leftAnodyneExtensions g).1
      ((isLeftAnodyne_iff_op_isRightAnodyne g).2
        ((isCofinal_iff_isRightAnodyne_of_mono (SSet.opFunctor.map g)).1 hgOp))
  let right := IsPullback.of_hasPullback p r
  have hpMiddle := isCartesianFibration_of_isPullback right hp
  have outer : IsPullback f p' p (g ≫ r) := hgr.symm ▸ h
  let left := outer.of_right' right
  have hLeft := absoluteEquivalences_of_pullback_sharp_leftAnodyne hg
    (rlp_markedAnodyne_naturalHom hpMiddle) (isPullback_naturalHom_of_isPullback left hpMiddle).flip
  have hRight := absoluteCartesianEquivalences_naturalBaseChangeMap_of_trivial right hp hr
  have hcomp : naturalBaseChangeMap left hpMiddle ≫ naturalBaseChangeMap right hp =
      naturalBaseChangeMap h hp := hom_ext (right.lift_fst _ _ _)
  exact hcomp ▸ absoluteCartesianEquivalences.comp_mem _ _ hLeft hRight

end HigherToposTheory.MarkedSSet
