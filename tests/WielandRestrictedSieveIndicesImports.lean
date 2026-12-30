module

import HigherToposTheory.Chapter7.WielandRestrictedSieveIndices

/-! Consumers of the orbit-probe comparison in the finite-site nerve and on individual sections. -/

open CategoryTheory Opposite HigherToposTheory
open HigherToposTheory.WielandProfiniteSite SieveComponents

variable {p : ℕ} [Fact p.Prime] {X Y : FiniteSite p}

-- Forgetting the target and viewing each probe as a finite action gives the same base map.
example (R : Sieve X) :
    nerveMap (branchOverOpIso R).hom.toFunctor ≫ nerveMap (restrictedOverProj R).op ≫
        nerveMap (orbitInclusion p).op =
      nerveMap (sigmaElementsProj (branchPresheaf p R)) ≫ nerveMap (orbitInclusion p).op := by
  rw [← Category.assoc, (branchOverOp_nerve R).2]

example (R : Sieve X) :
    branchesInclusion p (show R ≤ ⊤ from le_top) ≫ (restrictedSieveIso p ⊤).hom =
      (restrictedSieveIso p R).hom ≫ restrictedInclusion p le_top :=
  restrictedSieveIso_inclusion p le_top

-- Assemble a transported tagged probe and read its underlying finite-site arrow.
example (φ : X ⟶ Y) (T : Sieve Y) (U : WielandObj p) (c : Branch p X)
    (g : (branchPresheaf p (T.pullback φ) c).obj (op U)) :
    ((restrictedSieveIso p T).hom.app (op U)
      ((branchesPostcomp p φ T).app (op U) ⟨c, g⟩)).val = g.val ≫ branchι p X c ≫ φ := by
  have h := congrArg
    (fun η : branches p (T.pullback φ) ⟶ restrictedSieve p T ↦ (η.app (op U) ⟨c, g⟩).val)
    (restrictedSieveIso_postcomp p φ T)
  change _ = ((restrictedSieveIso p (T.pullback φ)).hom.app (op U) ⟨c, g⟩).val ≫ φ at h
  rw [restrictedSieveIso_hom_apply, Category.assoc] at h
  exact h

-- A cover gives a refinement of any arrow into a single chart with composite in the sieve.
example (R : Sieve X) (hR : R ∈ finiteTopology p X) (c : Branch p X) {U V : WielandObj p}
    (e : (orbitInclusion p).obj V ≅ branchObj p X c) (a : U ⟶ V) :
    ∃ (W : WielandObj p) (b : W ⟶ U), R ((orbitInclusion p).map (b ≫ a) ≫ e.hom ≫ branchι p X c) := by
  have hc := (chartSieve_cover_iff p R c e).2 ((covering_iff_probe_on_each_branch p R).1 hR c)
  obtain ⟨W, b, hb⟩ := (mem_wielandTopology_iff p _).1 ((wielandTopology p).pullback_stable a hc)
  exact ⟨W, b, (mem_chartSieve p R c e (b ≫ a)).1 hb⟩
