module

public import HigherToposTheory.Chapter7.WielandBasisMove
public import HigherToposTheory.Chapter7.WielandBasisOrbit
public import HigherToposTheory.Chapter7.WielandBasisReduced
public import HigherToposTheory.Chapter7.WielandBasisReindex

/-!
# The standard basis of normalized permutation chains

Each nondegenerate homogeneous simplex is a unique translate of a reduced
tuple starting at the identity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange

noncomputable section

/-- Translate each based generator by every permutation. -/
def standard (n : ℕ) : Cofan (fun _ : Exchange.S × Based n => R) :=
  fan (fun z : Exchange.S × Based n => gen z.2.val ≫ (N (L z.1)).f n)

/-- The translated based generators form a coproduct in every degree. -/
theorem standard_colimit (n : ℕ) : Nonempty (IsColimit (standard n)) := by
  let e : {x : Tuple n // Reduced x} ≃ (E Exchange.S).nonDegenerate n :=
    Codiscrete.equivFun.symm.subtypeEquiv reduced_iff
  have h := reindex (n := n)
    (fun x : (E Exchange.S).nonDegenerate n => (E Exchange.S).ιNormalizedChainComplex x.val)
    ((orbit n).trans e) ((E Exchange.S).isColimitCofanNormalizedChainComplex R n)
  change Nonempty (IsColimit (fan (fun z : Exchange.S × Based n => gen (orbit n z).val))) at h
  simpa only [orbit_apply, gen_move, standard] using h

end

end HigherToposTheory.WielandTower.ShuffleBasis
