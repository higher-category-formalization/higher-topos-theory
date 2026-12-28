module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# Reindexing generators of normalized permutation chains

An equivalence of indices preserves the coproduct property of a family of chains.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange

noncomputable section

variable {n : ℕ}

/-- The cofan with the given chains as its coprojections. -/
def fan {I : Type} (f : I → Chain n) : Cofan (fun _ : I => R) :=
  Cofan.mk (C.X n) f

/-- Relabeling a basis by an equivalence preserves its universal property. -/
theorem reindex {I J : Type} (f : I → Chain n) (e : J ≃ I) (h : IsColimit (fan f)) :
    Nonempty (IsColimit (fan (fun j => f (e j)))) :=
  ⟨Cofan.isColimitEquivOfEquiv e (fan f) h⟩

end

end HigherToposTheory.WielandTower.ShuffleBasis
