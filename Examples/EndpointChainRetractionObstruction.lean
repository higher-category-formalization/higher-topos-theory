import HigherToposTheory.Chapter1.EndpointChainRetractionObstruction

/-!
# Examples for HTT Example 1.1.5.9 strict-retraction obstruction and directed contractibility

Narrow-import witnesses exercising `HigherToposTheory.Chapter1.EndpointChainRetractionObstruction`
on concrete Book objects:

1. **Non-trivial finite poset (`Fin 3`, endpoints `0 ≤ 2`)**: the three-point chain `{0, 1, 2}`
   is strictly larger than `{0, 2}`, yet every unrestricted endpoint chain is finite, so both
   `finiteToAllNerve` and `coherentHomToAllNerve` admit strict simplicial retractions and are
   simplicial isomorphisms.
2. **Infinite ambient poset with finite intervals (`ℕ`, endpoints `0 ≤ 3`)**: the ambient
   partial order is infinite while every chain between `0` and `3` is finite, so both
   `finiteToAllNerve` and `coherentHomToAllNerve` admit strict simplicial retractions and
   simplicial isomorphisms.
3. **Incomparable endpoints (`Fin 2 × Fin 2`, `(1, 0)` and `(0, 1)`)**: both chain posets are
   empty, verifying the unconditional `iff` without assuming `a ≤ b`.
4. **Infinite-chain counterexample (`WithTop ℕ`, endpoints `withTopNatZero = 0` and `⊤`)**:
   `natWithTopFullChain` is infinite and has infinitely many predecessors, ruling out both any
   strict simplicial retraction and any (even noncanonical) simplicial isomorphism on both
   `nerve (EndpointChain withTopNatZero ⊤)` and the actual coherent realization hom
   `(endpoint withTopNatZero ⟶[SSet.{0}] endpoint ⊤)`.
5. **Directed contractibility contrast on `WithTop ℕ` (`0 ≤ ⊤`) and at a symbolic universe `u`**:
   explicit `Δ[1]` cylinders (`finiteCylinder`, `allCylinder`, `coherentHomCylinder`) satisfy
   all four endpoint cuts, strict compatibility with `finiteToAllNerve` / `coherentHomToAllNerve`,
   and directed contraction to `Δ[0]` even where no strict retraction exists.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.EndpointChain Opposite
open scoped Simplicial MonoidalCategory

namespace EndpointChainRetractionObstructionExamples

noncomputable section

-- 1. Non-trivial finite poset: `Fin 3` with endpoints `0 ≤ 2` and moving chain `{0, 1, 2} ≠ {0, 2}`.
private def fin3Middle : EndpointChain (0 : Fin 3) 2 :=
  tripleChain (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)

example : fin3Middle ≠ edge (by decide : (0 : Fin 3) ≤ 2) := by
  intro h
  have h1 : (1 : Fin 3) ∈ fin3Middle.chain.finset := by
    simp [fin3Middle]
  rw [h, mem_edge] at h1
  exact (by decide : ¬ ((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2)) h1

example :
    ∃ r : nerve (AllEndpointChain (0 : Fin 3) 2) ⟶ nerve (EndpointChain (0 : Fin 3) 2),
      finiteToAllNerve (0 : Fin 3) 2 ≫ r = 𝟙 _ :=
  (exists_retraction_finiteToAllNerve_iff (0 : Fin 3) 2).mpr fun C ↦ Set.toFinite C.toSet

example : IsIso (finiteToAllNerve (0 : Fin 3) 2) :=
  (exists_retraction_finiteToAllNerve_iff_isIso (0 : Fin 3) 2).mp
    ((exists_retraction_finiteToAllNerve_iff (0 : Fin 3) 2).mpr fun C ↦ Set.toFinite C.toSet)

example :
    ∃ r : nerve (AllEndpointChain (0 : Fin 3) 2) ⟶
        (endpoint (0 : Fin 3) ⟶[SSet.{0}] endpoint (2 : Fin 3)),
      coherentHomToAllNerve (0 : Fin 3) 2 ≫ r = 𝟙 _ :=
  (exists_retraction_coherentHomToAllNerve_iff (0 : Fin 3) 2).mpr fun C ↦ Set.toFinite C.toSet

-- 2. Infinite ambient poset (`ℕ`) with finite intervals (`0 ≤ 3`): still admits a strict retraction.
example :
    ∃ r : nerve (AllEndpointChain (0 : ℕ) 3) ⟶ nerve (EndpointChain (0 : ℕ) 3),
      finiteToAllNerve (0 : ℕ) 3 ≫ r = 𝟙 _ := by
  rw [exists_retraction_finiteToAllNerve_iff]
  intro C
  refine (Set.finite_le_nat 3).subset ?_
  intro x hx
  exact (C.bounds hx).2

example :
    Nonempty ((endpoint (0 : ℕ) ⟶[SSet.{0}] endpoint (3 : ℕ)) ≅
      nerve (AllEndpointChain (0 : ℕ) 3)) := by
  rw [nonempty_iso_coherentHom_allNerve_iff]
  intro C
  refine (Set.finite_le_nat 3).subset ?_
  intro x hx
  exact (C.bounds hx).2

-- 3. Incomparable endpoints in the diamond `Fin 2 × Fin 2`: unconditional `iff` holds vacuously.
private abbrev leftArm : Fin 2 × Fin 2 := (1, 0)
private abbrev rightArm : Fin 2 × Fin 2 := (0, 1)

example : IsIso (finiteToAllNerve leftArm rightArm) := by
  rw [← exists_retraction_finiteToAllNerve_iff_isIso, exists_retraction_finiteToAllNerve_iff]
  intro C
  exact ((by decide : ¬ leftArm ≤ rightArm) C.le).elim

-- 4. Infinite-chain counterexample (`WithTop ℕ`, endpoints `0` and `⊤`):
-- neither strict simplicial retraction nor any simplicial isomorphism exists.
example : {D : AllEndpointChain withTopNatZero (⊤ : WithTop ℕ) | D ≤ natWithTopFullChain}.Infinite :=
  infinite_predecessors_allEndpointChain natWithTopFullChain natWithTopFullChain_infinite

example :
    ¬ ∃ r : nerve (AllEndpointChain withTopNatZero (⊤ : WithTop ℕ)) ⟶
        nerve (EndpointChain withTopNatZero (⊤ : WithTop ℕ)),
      finiteToAllNerve withTopNatZero (⊤ : WithTop ℕ) ≫ r = 𝟙 _ :=
  not_exists_retraction_finiteToAllNerve_withTopNat

example :
    ¬ ∃ r : nerve (AllEndpointChain withTopNatZero (⊤ : WithTop ℕ)) ⟶
        (endpoint withTopNatZero ⟶[SSet.{0}] endpoint (⊤ : WithTop ℕ)),
      coherentHomToAllNerve withTopNatZero (⊤ : WithTop ℕ) ≫ r = 𝟙 _ :=
  not_exists_retraction_coherentHomToAllNerve_withTopNat

example :
    ¬ Nonempty (nerve (EndpointChain withTopNatZero (⊤ : WithTop ℕ)) ≅
      nerve (AllEndpointChain withTopNatZero (⊤ : WithTop ℕ))) :=
  not_nonempty_iso_finiteAllNerve_withTopNat

example :
    ¬ Nonempty ((endpoint withTopNatZero ⟶[SSet.{0}] endpoint (⊤ : WithTop ℕ)) ≅
      nerve (AllEndpointChain withTopNatZero (⊤ : WithTop ℕ))) :=
  not_nonempty_iso_coherentHom_allNerve_withTopNat

-- 5. Directed contractibility contrast on `WithTop ℕ` (`0 ≤ ⊤`):
-- all four endpoint cuts, cylinder compatibility with `I`, and coherent-Hom transport.
private theorem withTopNatZero_le_top : withTopNatZero ≤ (⊤ : WithTop ℕ) := le_top

example :
    SSet.ι₀ ≫ finiteCylinder withTopNatZero_le_top =
        finiteToAllNerve withTopNatZero (⊤ : WithTop ℕ) ≫ constEdgeFinite withTopNatZero_le_top ∧
      SSet.ι₁ ≫ finiteCylinder withTopNatZero_le_top = 𝟙 _ ∧
      SSet.ι₀ ≫ allCylinder withTopNatZero_le_top =
        constEdgeFinite withTopNatZero_le_top ≫ finiteToAllNerve withTopNatZero (⊤ : WithTop ℕ) ∧
      SSet.ι₁ ≫ allCylinder withTopNatZero_le_top = 𝟙 _ ∧
      (finiteToAllNerve withTopNatZero (⊤ : WithTop ℕ) ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫
          allCylinder withTopNatZero_le_top =
        finiteCylinder withTopNatZero_le_top ≫ finiteToAllNerve withTopNatZero (⊤ : WithTop ℕ) :=
  ⟨finiteCylinder_ι₀ withTopNatZero_le_top,
   finiteCylinder_ι₁ withTopNatZero_le_top,
   allCylinder_ι₀ withTopNatZero_le_top,
   allCylinder_ι₁ withTopNatZero_le_top,
   finiteCylinder_comp_finiteToAllNerve withTopNatZero_le_top⟩

example :
    SSet.ι₀ ≫ coherentHomCylinder withTopNatZero_le_top =
        coherentHomToAllNerve withTopNatZero (⊤ : WithTop ℕ) ≫
          constEdgeCoherentHom withTopNatZero_le_top ∧
      SSet.ι₁ ≫ coherentHomCylinder withTopNatZero_le_top = 𝟙 _ ∧
      SSet.ι₀ ≫ allCylinder withTopNatZero_le_top =
        constEdgeCoherentHom withTopNatZero_le_top ≫
          coherentHomToAllNerve withTopNatZero (⊤ : WithTop ℕ) ∧
      (coherentHomToAllNerve withTopNatZero (⊤ : WithTop ℕ) ⊗ₘ 𝟙 (Δ[1] : SSet.{0})) ≫
          allCylinder withTopNatZero_le_top =
        coherentHomCylinder withTopNatZero_le_top ≫
          coherentHomToAllNerve withTopNatZero (⊤ : WithTop ℕ) :=
  ⟨coherentHomCylinder_ι₀ withTopNatZero_le_top,
   coherentHomCylinder_ι₁ withTopNatZero_le_top,
   allCylinder_ι₀_coherentHom withTopNatZero_le_top,
   coherentHomCylinder_comp_coherentHomToAllNerve withTopNatZero_le_top⟩

-- Universe-polymorphic downstream check at a symbolic universe `u`.
section UniverseCheck
universe u
variable {A : Type u} [PartialOrder A] {a b : A}

example (h : a ≤ b) :
    (finiteToAllNerve a b ⊗ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ allCylinder h =
      finiteCylinder h ≫ finiteToAllNerve a b :=
  finiteCylinder_comp_finiteToAllNerve h

example (h : a ≤ b) :
    let toPt : nerve (EndpointChain a b) ⟶ (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.from _
    let fromPt : (Δ[0] : SSet.{u}) ⟶ nerve (EndpointChain a b) :=
      SSet.const (nerveEquiv.symm (edge h))
    fromPt ≫ toPt = 𝟙 (Δ[0] : SSet.{u}) ∧
      SSet.ι₀ ≫ finiteCylinder h = toPt ≫ fromPt ∧
      SSet.ι₁ ≫ finiteCylinder h = 𝟙 (nerve (EndpointChain a b)) :=
  finiteContractible_to_point h

example (h : a ≤ b) :
    let toPt : nerve (AllEndpointChain a b) ⟶ (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.from _
    let fromPt : (Δ[0] : SSet.{u}) ⟶ nerve (AllEndpointChain a b) :=
      SSet.const (nerveEquiv.symm (AllEndpointChain.edge h))
    fromPt ≫ toPt = 𝟙 (Δ[0] : SSet.{u}) ∧
      SSet.ι₀ ≫ allCylinder h = toPt ≫ fromPt ∧
      SSet.ι₁ ≫ allCylinder h = 𝟙 (nerve (AllEndpointChain a b)) :=
  allContractible_to_point h

end UniverseCheck

end

end EndpointChainRetractionObstructionExamples
