module

import HigherToposTheory.Chapter6.EtaleBaseChangeComparison

/-!
# Examples and negative controls for HTT Lemma 6.3.5.21 (`EtaleBaseChangeComparison`)

Exercises the exported theorems of `HigherToposTheory.Chapter6.EtaleBaseChangeComparison` on
non-trivial moving quasicategory objects at a symbolic universe `u`:

1. **Proper identity-containing arrow subcategory & non-constant diagram on `C = Δ[2]`**:
   Defines the strictly proper arrow class `properArrowClass` on `Δ[2]` consisting of all
   identities together with arrows targeting vertex `2` (so `0 → 2` and `1 → 2` belong to
   `properArrowClass`, while the non-identity arrow `0 → 1` is excluded). Verifies
   `ContainsIdentities`, exhibits `targetEval ⊣ identityArrowEmbedding`, `δ^* ⊣ v^*`, and the
   categorical equivalences `Fun(Δ[2], Δ[1]) ≃ Fun_η(E, Δ[1])`, and tests all five equivalent
   conditions of `corrected_conditions_tfae` on the non-constant diagram `S = targetEval ≫ F`
   where `F : Δ[2] ⟶ Δ[1]` collapses `{0, 1} ↦ 0` and sends `2 ↦ 1`.
2. **Fiberwise sheaf restriction equivalence**: Instantiates
   `isCategoricalEquivalence_sheafTargetPrecomposition` and
   `isCategoricalEquivalence_sheafIdentityRestriction` on `properArrowClass` with a non-empty
   family of fiber inclusions into `E`.
3. **Negative controls (refuting printed `(b) ⇒ (c)` and `(b) ⇒ (d)`)**:
   Invokes `refute_printed_b_implies_c_arrow`, `refute_printed_b_implies_leftKan_arrow`,
   `invertsPrintedSourceComparison_iff_isPointwiseLeftKan`, and the nondegenerate ∞-topos
   separation witness `nondegenerate_spacesProd_printed_c_failure` on `spaces.{u} ⊗ spaces.{u}`.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleBaseChangeComparison
open SSet.HomotopyCategory (mk)
open scoped Simplicial

set_option autoImplicit false

universe u

namespace EtaleBaseChangeComparisonExamples

noncomputable section

/-- A strictly proper class of arrows in `Δ[2]`: an arrow `f : Δ[1] ⟶ Δ[2]` belongs to
`properArrowClass` if it is constant (an identity) or targets vertex `2`. This contains all
identities and the non-identity arrows `0 → 2`, `1 → 2`, while excluding `0 → 1`. -/
private def properArrowClass :
    ObjectProperty ((ihom (Δ[1] : SSet.{u})).obj Δ[2]).HomotopyCategory :=
  fun z ↦
    let f : (Δ[1] : SSet.{u}) ⟶ Δ[2] :=
      (functionSpaceVertexEquiv Δ[1] Δ[2]).symm (HomotopyCategory.objEquiv z)
    f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) ∨
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.obj₀Equiv.symm 2

/-- Satisfiability witness: `properArrowClass` contains all identity arrows of `Δ[2]`. -/
private theorem properArrowClass_containsIdentities :
    ContainsIdentities (Δ[2] : SSet.{u}) properArrowClass.{u} := by
  intro x
  dsimp only [properArrowClass]
  change ((functionSpaceVertexEquiv Δ[1] Δ[2]).symm
      ((constArrowFunctor (Δ[2] : SSet.{u})).app (op ⦋0⦌) x)).app (op ⦋0⦌) _ = _ ∨ _
  rw [constArrowFunctor_app_zero, Equiv.symm_apply_apply]
  exact Or.inl rfl

/-- `properArrowClass` is strictly proper (`properArrowClass < ⊤`): the non-identity arrow
`δ₂ : 0 → 1` is excluded. -/
example : ¬ properArrowClass.{u} (mk (functionSpaceVertexEquiv Δ[1] Δ[2]
    (stdSimplex.δ (2 : Fin 3)))) := by
  dsimp only [properArrowClass]
  change ¬ (((functionSpaceVertexEquiv Δ[1] Δ[2]).symm
      (functionSpaceVertexEquiv Δ[1] Δ[2] (stdSimplex.δ (2 : Fin 3)))).app (op ⦋0⦌) _ = _ ∨ _)
  rw [Equiv.symm_apply_apply]
  rintro (h | h)
  · have h' := congrArg (fun v : (Δ[2] : SSet.{u}) _⦋0⦌ ↦ (v.down.toOrderHom 0).val) h
    exact Nat.zero_ne_one h'
  · have h' := congrArg (fun v : (Δ[2] : SSet.{u}) _⦋0⦌ ↦ (v.down.toOrderHom 0).val) h
    exact (by decide : (1 : ℕ) ≠ 2) h'

/-- `properArrowClass` contains the non-identity arrow `δ₁ : 0 → 2`. -/
example : properArrowClass.{u} (mk (functionSpaceVertexEquiv Δ[1] Δ[2]
    (stdSimplex.δ (1 : Fin 3)))) := by
  dsimp only [properArrowClass]
  change ((functionSpaceVertexEquiv Δ[1] Δ[2]).symm
      (functionSpaceVertexEquiv Δ[1] Δ[2] (stdSimplex.δ (1 : Fin 3)))).app (op ⦋0⦌) _ = _ ∨ _
  rw [Equiv.symm_apply_apply]
  right
  apply stdSimplex.ext
  intro j
  fin_cases j
  rfl

/-- A non-constant diagram `F : Δ[2] ⟶ Δ[1]` sending `0, 1 ↦ 0` and `2 ↦ 1` (`σ₀`). -/
private abbrev movingBaseDiagram : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.σ (0 : Fin 2)

/-- Positive moving witness: `S = targetEval ≫ movingBaseDiagram` moves between `0` and `1`
and satisfies all five equivalent conditions of `corrected_conditions_tfae` on the proper arrow
subcategory `arrowSubcategory Δ[2] properArrowClass`. -/
example :
    let E := arrowSubcategory (Δ[2] : SSet.{u}) properArrowClass.{u}
    let S : (E : SSet.{u}) ⟶ Δ[1] :=
      targetEval (Δ[2] : SSet.{u}) properArrowClass.{u} ≫ movingBaseDiagram.{u}
    InvertsCommonTargetTriangles (Δ[2] : SSet.{u}) properArrowClass.{u} S ∧
      InvertsTargetEquivalences (Δ[2] : SSet.{u}) properArrowClass.{u} S ∧
      InvertsTargetUnitComponents (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u} S ∧
      IsPointwiseRightKan
        (identityArrowImage (Δ[2] : SSet.{u}) properArrowClass.{u}
          properArrowClass_containsIdentities.{u}) S ∧
      AreHomotopic S
        (targetEval (Δ[2] : SSet.{u}) properArrowClass.{u} ≫
          identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
            properArrowClass_containsIdentities.{u} ≫ S) := by
  let S := targetEval (Δ[2] : SSet.{u}) properArrowClass.{u} ≫ movingBaseDiagram.{u}
  have hInv : InvertsTargetEquivalences (Δ[2] : SSet.{u}) properArrowClass.{u} S := by
    intro _ _ e he
    change IsIso ((mapHomotopyCategory movingBaseDiagram.{u}).map
      (SSet.HomotopyCategory.homMk (e.map (targetEval (Δ[2] : SSet.{u}) properArrowClass.{u}))))
    have := he
    exact (mapHomotopyCategory movingBaseDiagram.{u}).map_isIso _
  have hTfae := corrected_conditions_tfae (Δ[2] : SSet.{u}) properArrowClass.{u}
    properArrowClass_containsIdentities.{u} S
  exact ⟨(hTfae.out 2 1).mp hInv, hInv, (hTfae.out 2 3).mp hInv, (hTfae.out 2 4).mp hInv,
    (hTfae.out 2 5).mp hInv⟩

/-- The moving diagram `S = targetEval ≫ movingBaseDiagram` takes distinct values `0 ≠ 1` on the
vertices `id_0` and `0 → 2` of `arrowSubcategory Δ[2] properArrowClass`. -/
example :
    let v₀ : (arrowSubcategory (Δ[2] : SSet.{u}) properArrowClass.{u} : SSet.{u}) _⦋0⦌ :=
      (identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let v₂ : (arrowSubcategory (Δ[2] : SSet.{u}) properArrowClass.{u} : SSet.{u}) _⦋0⦌ :=
      (identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2)
    let S := targetEval (Δ[2] : SSet.{u}) properArrowClass.{u} ≫ movingBaseDiagram.{u}
    S.app (op ⦋0⦌) v₀ ≠ S.app (op ⦋0⦌) v₂ := by
  intro v₀ v₂ S h
  have h' := congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (v.down.toOrderHom 0).val) h
  have hv₀ : ((identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
      properArrowClass_containsIdentities.{u} ≫
      targetEval (Δ[2] : SSet.{u}) properArrowClass.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)) = stdSimplex.obj₀Equiv.symm 0 := by
    rw [identityArrowEmbedding_comp_targetEval]; rfl
  have hv₂ : ((identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
      properArrowClass_containsIdentities.{u} ≫
      targetEval (Δ[2] : SSet.{u}) properArrowClass.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 2)) = stdSimplex.obj₀Equiv.symm 2 := by
    rw [identityArrowEmbedding_comp_targetEval]; rfl
  change ((movingBaseDiagram.{u}.app (op ⦋0⦌)
      ((identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u} ≫
        targetEval (Δ[2] : SSet.{u}) properArrowClass.{u}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))).down.toOrderHom 0).val =
    ((movingBaseDiagram.{u}.app (op ⦋0⦌)
      ((identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u} ≫
        targetEval (Δ[2] : SSet.{u}) properArrowClass.{u}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 2))).down.toOrderHom 0).val at h'
  rw [hv₀, hv₂] at h'
  exact Nat.zero_ne_one h'

/-- Functor-category adjunction `δ^* ⊣ v^*` and mutually inverse categorical equivalences
`Fun(Δ[2], Δ[1]) ≃ Fun_η(E, Δ[1])` at symbolic universe `u`. -/
example :
    IsQuasicategoryLeftAdjoint
      (targetEval (Δ[2] : SSet.{u}) properArrowClass.{u})
      (identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u}) ∧
    IsQuasicategoryLeftAdjoint
      ((MonoidalClosed.pre (identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u})).app (Δ[1] : SSet.{u}))
      ((MonoidalClosed.pre (targetEval (Δ[2] : SSet.{u}) properArrowClass.{u})).app
        (Δ[1] : SSet.{u})) ∧
    SimplicialMap.IsCategoricalEquivalence
      (targetPrecomposition (Δ[2] : SSet.{u}) properArrowClass.{u} (Δ[1] : SSet.{u})) ∧
    SimplicialMap.IsCategoricalEquivalence
      (identityRestrictionOnInverting (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u} (Δ[1] : SSet.{u})) :=
  ⟨isQuasicategoryLeftAdjoint_targetEval (Δ[2] : SSet.{u}) properArrowClass.{u}
      properArrowClass_containsIdentities.{u},
    isQuasicategoryLeftAdjoint_identityRestriction (Δ[2] : SSet.{u}) properArrowClass.{u}
      properArrowClass_containsIdentities.{u} (Δ[1] : SSet.{u}),
    isCategoricalEquivalence_targetPrecomposition (Δ[2] : SSet.{u}) properArrowClass.{u}
      properArrowClass_containsIdentities.{u} (Δ[1] : SSet.{u}),
    isCategoricalEquivalence_identityRestrictionOnInverting (Δ[2] : SSet.{u}) properArrowClass.{u}
      properArrowClass_containsIdentities.{u} (Δ[1] : SSet.{u})⟩

/-- Fiberwise sheaf restriction equivalence on `arrowSubcategory Δ[2] properArrowClass` at
symbolic universe `u`. -/
example :
    let fiberIn : Unit → ((Δ[0] : SSet.{u}).op ⟶
        (arrowSubcategory (Δ[2] : SSet.{u}) properArrowClass.{u} : SSet.{u})) :=
      fun _ ↦ SSet.const ((identityArrowEmbedding (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 2))
    SimplicialMap.IsCategoricalEquivalence
      (sheafTargetPrecomposition.{u, u} (Δ[2] : SSet.{u}) properArrowClass.{u} fiberIn
        (Δ[1] : SSet.{u})) ∧
    SimplicialMap.IsCategoricalEquivalence
      (sheafIdentityRestriction.{u, u} (Δ[2] : SSet.{u}) properArrowClass.{u}
        properArrowClass_containsIdentities.{u} fiberIn (Δ[1] : SSet.{u})) :=
  ⟨isCategoricalEquivalence_sheafTargetPrecomposition.{u, u} (Δ[2] : SSet.{u}) properArrowClass.{u}
      properArrowClass_containsIdentities.{u} _ (Δ[1] : SSet.{u}),
    isCategoricalEquivalence_sheafIdentityRestriction.{u, u} (Δ[2] : SSet.{u}) properArrowClass.{u}
      properArrowClass_containsIdentities.{u} _ (Δ[1] : SSet.{u})⟩

/-- Negative control 1: walking-arrow refutation of printed `(b) ⇒ (c)` and `(b) ⇒ (d)`
at symbolic universe `u`, while confirming that printed `(c) ⇔ (d)` (left Kan) holds. -/
example :
    InvertsCommonTargetTriangles (Δ[1] : SSet.{u}) ⊤ (targetEval (Δ[1] : SSet.{u}) ⊤) ∧
      ¬ InvertsPrintedSourceComparison (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial)
          (targetEval (Δ[1] : SSet.{u}) ⊤) ∧
      ¬ FullInclusionKanExtension.IsPointwiseLeftKan
          (identityArrowImage (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial))
          (targetEval (Δ[1] : SSet.{u}) ⊤) ∧
      (InvertsPrintedSourceComparison (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial)
          (targetEval (Δ[1] : SSet.{u}) ⊤) ↔
        FullInclusionKanExtension.IsPointwiseLeftKan
          (identityArrowImage (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial))
          (targetEval (Δ[1] : SSet.{u}) ⊤)) :=
  ⟨refute_printed_b_implies_c_arrow.{u}.1,
    refute_printed_b_implies_c_arrow.{u}.2.2.2.2,
    refute_printed_b_implies_leftKan_arrow.{u}.2,
    invertsPrintedSourceComparison_iff_isPointwiseLeftKan (Δ[1] : SSet.{u}) ⊤ (fun _ ↦ trivial)
      (targetEval (Δ[1] : SSet.{u}) ⊤)⟩

/-- Negative control 2: nondegenerate ∞-topos separation witness on `spaces.{u} ⊗ spaces.{u}`
at symbolic universe `u`. -/
example :
    let X : SSet.{u + 1} := spaces.{u} ⊗ spaces.{u}
    let pr₁ : X ⟶ spaces.{u} := CartesianMonoidalCategory.fst spaces.{u} spaces.{u}
    let diag : spaces.{u} ⟶ X := CartesianMonoidalCategory.lift (𝟙 spaces.{u}) (𝟙 spaces.{u})
    (𝟙 X ≫ pr₁ = (pr₁ ≫ diag) ≫ pr₁) ∧ ¬ AreHomotopic (𝟙 X) (pr₁ ≫ diag) :=
  nondegenerate_spacesProd_printed_c_failure.{u}

end

end EtaleBaseChangeComparisonExamples
