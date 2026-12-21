module
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter4.PushoutPasting

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial
universe u
namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
private theorem op_preservesInitialObjects_iff {X Y : SSet.{u}} (L : X ⟶ Y) :
    PreservesInitialObjects (opFunctor.map L) ↔
      ∀ x : X _⦋0⦌, IsFinal X x → IsFinal Y (L.app (op ⦋0⦌) x) := by
  constructor
  · intro h x hx
    exact (isFinal_iff_isInitial_op _).2 (h _ ((isFinal_iff_isInitial_op x).1 hx))
  · intro h z hz
    let x := opObjEquiv z
    have hx : IsFinal X x := by
      apply (isFinal_iff_isInitial_op x).2
      rwa [Equiv.symm_apply_apply]
    have hy := (isFinal_iff_isInitial_op _).1 (h x hx)
    have he : opObjEquiv.symm (L.app (op ⦋0⦌) x) = (opFunctor.map L).app (op ⦋0⦌) z := rfl
    exact he ▸ hy

set_option backward.isDefEq.respectTransparency false in
private theorem op_preservesPushouts_of_preservesPullbackSquares {X Y : SSet.{u}}
    {L : X ⟶ Y} (hL : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ L)) :
    PreservesPushouts (opFunctor.map L) := by
  intro q hq
  let P := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  let s : P ⟶ X.op := horn20RightConeIsoSquare.inv ≫ q
  have hs : IsPushoutSquare s := by
    rw [IsPushoutSquare, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact hq
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let t := opFunctor.preimage (squareOpIso.hom ≫ s)
  have hts : squareOpIso.inv ≫ opFunctor.map t = s := by
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  have ht : IsPullbackSquare t := (isPullbackSquare_iff_isPushoutSquare_op t).2 (hts.symm ▸ hs)
  have hs' := (isPullbackSquare_iff_isPushoutSquare_op (t ≫ L)).1 (hL _ ht)
  rw [Functor.map_comp, ← Category.assoc, hts, IsPushoutSquare, Category.assoc, ← Category.assoc
    horn20RightConeIsoSquare.hom, Iso.hom_inv_id, Category.id_comp] at hs'
  exact hs'

/-- A map out of a finitely complete quasicategory is left exact if it preserves terminal
objects and the limits of the original pullback squares. -/
theorem isLeftExact_of_preservesFinalObjects_and_pullbackSquares
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y}
    (hX : AdmitsFiniteColimits X.op)
    (h₀ : ∀ x : X _⦋0⦌, IsFinal X x → IsFinal Y (L.app (op ⦋0⦌) x))
    (h₂ : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsPullbackSquare σ →
      IsPullbackSquare (σ ≫ L)) :
    IsLeftExact L := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  have hFinite : PreservesFiniteColimits (opFunctor.map L) :=
    (preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts hX _).2
      ⟨(op_preservesInitialObjects_iff L).2 h₀, op_preservesPushouts_of_preservesPullbackSquares h₂⟩
  have hClosed : IsKappaClosed X.op Cardinal.aleph0.{u} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
    intro K hK p
    let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
    exact (admitsFiniteColimits_iff_exists_isInfinityColimit X.op).1 hX K p
  exact (isKappaLeftExact_iff_op L Cardinal.aleph0.{u}).2
    ((isRightExact_iff_preservesFiniteColimits hClosed _).2
      (fun {K} hK {c} hc ↦ letI := hK; hFinite K c hc))

end HigherToposTheory
