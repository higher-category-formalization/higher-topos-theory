module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityDiagonalPresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedMarking
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCoreNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCore
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalPushout
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityPresentation
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityDiagonalPresentation
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityNerve
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityFunctor
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityChains
import all HigherToposTheory.Chapter3.MarkedFreshNerveRealization

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x : D)

private abbrev C := relativeCategoryRows i F x
private abbrev U := relativeCategoryRows i (markedCoreDiagram F) x

/-- Before using the bar identification, keep the collapse between
the two actual native relative mixed marked nerves. -/
private def relativeFreshNativeCollapse :
    relativeFreshMixedMarkedNerve i F x ⟶ mixedDiagonalMarking (markedBarRelativeCoreNerveInclude i F x) :=
  mixedDiagonalMarkingFunctor.map (FreshIdentity.collapseNervesArrow (pairedRows i F x)) ≫
    (mixedDiagonalMarkingFunctor.mapIso (relativeThinNativePairIso i F x)).hom

/-- The original coefficient mark at the last object of a fresh edge. -/
def relativeFreshLastMarked (e : (Δ[1] : SSet.{u}) ⟶ (relativeFreshMixedMarkedNerve i F x).obj) : Prop :=
  let a : ComposableArrows (FreshIdentity (MarkedBarRelativeCategory i F x (op ⦋1⦌))) 1 := SSet.yonedaEquiv e
  let c := (a.obj (Fin.last 1)).original.2
  SSet.yonedaEquiv.symm c.coefficient ∈ (F.value (i.obj c.label)).marked

private theorem relativeFreshNativeCollapse_lastMarked
    (e : (Δ[1] : SSet.{u}) ⟶ (relativeFreshMixedMarkedNerve i F x).obj) :
    relativeFreshLastMarked i F x e ↔
      relativeLastMarked i F x (e ≫ (relativeFreshNativeCollapse i F x).hom) := by
  unfold relativeFreshLastMarked relativeLastMarked
  dsimp only
  rw [SSet.yonedaEquiv_comp]
  rfl

private theorem relativeFreshCoreChart
    {n : ℕ} (s : ⦋1⦌ ⟶ ⦋n⦌)
    (a : ComposableArrows (MarkedBarRelativeCategory i (markedCoreDiagram F) x (op ⦋1⦌)) n) :
    (markedBarDiagonalFunctor.map (FreshIdentity.freshNerves.map (relativeCategoryRowsInclude i F x))).app _
        (FreshIdentity.diagonalChart (U i F x) s a) =
      FreshIdentity.diagonalChart (C i F x) s (a ⋙ markedBarRelativeCoreInclude i F x (op ⦋1⦌)) := by
  let k := markedBarRelativeCoreInclude i F x (op ⦋1⦌)
  let v := (SimplexCategory.toCat.map s).toFunctor
  change (v ⋙ FreshIdentity.oldChain a) ⋙ FreshIdentity.mapFunctor k =
    v ⋙ FreshIdentity.oldChain (a ⋙ k)
  rw [FreshIdentity.oldChain_comp]
  rfl

private theorem relativeFreshMarked_of_chain {n : ℕ}
    (s : ⦋1⦌ ⟶ ⦋n⦌) (a : ComposableArrows (MarkedBarRelativeCategory i F x (op ⦋1⦌)) n)
    (h : let c := (a.obj (Fin.last n)).2;
      SSet.yonedaEquiv.symm c.coefficient ∈ (F.value (i.obj c.label)).marked) :
    (SSet.yonedaEquiv (X := (relativeFreshMixedMarkedNerve i F x).obj)).symm
      (FreshIdentity.diagonalChart (C i F x) s a) ∈ (relativeFreshMixedMarkedNerve i F x).marked := by
  let c := markedBarRelativeChainEquiv a
  let G := markedBarRelativeCoreChainEquiv i F x n (op ⦋1⦌)
  have hc : c.2.2 ∈ (markedCore (F.value (i.obj (c.1.obj (Fin.last n))))).obj (op ⦋1⦌) :=
    (edge_mem_markedCore_iff _ _).2 h
  let b := (G.symm ⟨c, hc⟩).toRelativeCategory
  have hb := markedBarRelativeCoreInclude_chain i F x (op ⦋1⦌) n (G.symm ⟨c, hc⟩)
  change b ⋙ markedBarRelativeCoreInclude i F x (op ⦋1⦌) =
    ((G (G.symm ⟨c, hc⟩)).val).toRelativeCategory at hb
  rw [Equiv.apply_symm_apply] at hb
  have hba : b ⋙ markedBarRelativeCoreInclude i F x (op ⦋1⦌) = a :=
    hb.trans (markedBarRelativeChainEquiv.symm_apply_apply a)
  let q : (Δ[1] : SSet.{u}) ⟶ FreshIdentity.diagonalNerve (U i F x) :=
    SSet.yonedaEquiv.symm (FreshIdentity.diagonalChart (U i F x) s b)
  apply Or.inr
  refine ⟨q, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp]
  let j : FreshIdentity.diagonalNerve (U i F x) ⟶ FreshIdentity.diagonalNerve (C i F x) :=
    markedBarDiagonalFunctor.map (FreshIdentity.freshNerves.map (relativeCategoryRowsInclude i F x))
  change j.app _ (SSet.yonedaEquiv q) = SSet.yonedaEquiv (SSet.yonedaEquiv.symm
    (FreshIdentity.diagonalChart (C i F x) s a))
  exact (congrArg (fun t ↦ j.app _ t) (Equiv.apply_symm_apply _ _)).trans
    ((relativeFreshCoreChart i F x s b).trans ((congrArg (FreshIdentity.diagonalChart (C i F x) s) hba).trans
      (Equiv.apply_symm_apply _ _).symm))

private theorem exists_coefficientMarked_diagonalChart
    (e : (Δ[1] : SSet.{u}) ⟶ (relativeFreshMixedMarkedNerve i F x).obj)
    (h : relativeFreshLastMarked i F x e) :
    ∃ (n : ℕ) (s : ⦋1⦌ ⟶ ⦋n⦌) (a : ComposableArrows (MarkedBarRelativeCategory i F x (op ⦋1⦌)) n),
      SSet.yonedaEquiv e = FreshIdentity.diagonalChart (C i F x) s a ∧
        (let c := (a.obj (Fin.last n)).2;
         SSet.yonedaEquiv.symm c.coefficient ∈ (F.value (i.obj c.label)).marked) := by
  let b := SSet.yonedaEquiv e
  let T := FreshIdentity.chartFactorization (C := MarkedBarRelativeCategory i F x (op ⦋1⦌)) b
  let : Epi T.opMap := T.epi
  have hb : b = FreshIdentity.diagonalChart (C i F x) T.opMap T.chain := T.fac
  have hs : T.opMap.toOrderHom (Fin.last 1) = Fin.last T.degree := by
    obtain ⟨j, hj⟩ := (SimplexCategory.epi_iff_surjective (f := T.opMap)).1 inferInstance (Fin.last T.degree)
    exact le_antisymm (Fin.le_last _) (hj ▸ T.opMap.toOrderHom.monotone (Fin.le_last j))
  refine ⟨T.degree, T.opMap, T.chain, hb, ?_⟩
  let P (a : (FreshIdentity.diagonalNerve (C i F x)).obj (op ⦋1⦌)) : Prop :=
    let c := (a.obj (Fin.last 1)).original.2
    SSet.yonedaEquiv.symm c.coefficient ∈ (F.value (i.obj c.label)).marked
  have h' : P (FreshIdentity.diagonalChart (C i F x) T.opMap T.chain) := hb ▸ (show P b from h)
  let Q (j : Fin (T.degree + 1)) : Prop :=
    let c := (T.chain.obj j).2
    SSet.yonedaEquiv.symm c.coefficient ∈ (F.value (i.obj c.label)).marked
  change Q (T.opMap.toOrderHom (Fin.last 1)) at h'
  exact hs ▸ h'

/-- The fresh-diagonal edge is marked exactly when its terminal
original coefficient is marked. This also accounts for the edges
supplied by the flat vertical weight. -/
theorem relativeFreshLastMarked_iff
    (e : (Δ[1] : SSet.{u}) ⟶ (relativeFreshMixedMarkedNerve i F x).obj) :
    e ∈ (relativeFreshMixedMarkedNerve i F x).marked ↔ relativeFreshLastMarked i F x e := by
  constructor
  · intro h
    apply (relativeFreshNativeCollapse_lastMarked i F x e).2
    rcases (relativeFreshNativeCollapse i F x).map_mem h with h | h
    · exact relativeLastMarked_outerDegenerate i F x _ h
    · exact (relativeLastMarked_iff_coreEdge i F x _).2 h
  · intro h
    obtain ⟨n, s, a, h, ha⟩ := exists_coefficientMarked_diagonalChart i F x e h
    have he : e = SSet.yonedaEquiv.symm (FreshIdentity.diagonalChart (C i F x) s a) :=
      SSet.yonedaEquiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm)
    rw [he]
    exact relativeFreshMarked_of_chain i F x s a ha

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
