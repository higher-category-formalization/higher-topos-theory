module

import HigherToposTheory.Chapter5.IdempotentCompletionReflective

/-!
# Examples and negative controls for HTT Proposition 5.4.2.16

1. **Positive witness — reflectivity of `Cat∞∨ ⊆ Cat∞` (HTT Proposition 5.4.2.16)**:
   `isReflectiveSubcategory_catInfinityIdempotentComplete.{0}` and
   `exists_idempotentCompletionFunctor.{0}` produce a localization left adjoint
   `L : catInfinity.{0} ⟶ catInfinityIdempotentComplete.{0}` to the full subcategory
   inclusion `Cat∞∨ ⊆ Cat∞`.
2. **Positive witness — an explicit idempotent-complete object in `Cat∞∨`**:
   The terminal quasicategory `Δ[0]` is idempotent complete, so its vertex lies in
   `Cat∞∨` (`idempotentCompleteProperty`) and `𝟙 Δ[0]` represents a `Cat∞∨`-localization
   morphism in `Cat∞`.
3. **Negative control & non-trivial reflection — `Idem ∈ Cat∞ \ Cat∞∨`**:
   The walking idempotent `Idem` is NOT idempotent complete, so its vertex lies strictly
   outside `Cat∞∨` and `𝟙 Idem` is NOT a `Cat∞∨`-localization morphism. Nevertheless,
   `exists_small_idempotentCompletion` and `isLocalizationMorphism_idempotentCompletion`
   produce a small idempotent completion `f : Idem ⟶ D` whose edge in `Cat∞` IS a
   `Cat∞∨`-localization morphism, and `f` is genuinely not a categorical equivalence.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.WalkingRetract
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

namespace IdempotentCompletionReflectiveExamples

noncomputable section

private def starVertex : (Idem : SSet.{0}) _⦋0⦌ := nerveVertex (SingleObj.star _)

private def ε : (SingleObj.star _ : WalkingIdempotent.{0}) ⟶ SingleObj.star _ :=
  ULift.up WalkingIdempotentEnd.idempotent

private theorem epsilon_image :
    (nerve.edgeMk ε).map idemToIdemPlus.{0} = nerve.edgeMk e.{0} := by
  apply Edge.ext
  change idemToIdemPlus.app (op ⦋1⦌) (ComposableArrows.mk₁ ε) = ComposableArrows.mk₁ e
  rw [idemToIdemPlus, nerveMap_app_mk₁]
  rfl

/-- The walking idempotent `Idem` is not idempotent complete: any splitting `IdemPlus ⟶ Idem`
of `𝟙 Idem` would force the non-identity idempotent `ε` to equal `𝟙`, since `WalkingIdempotent`
has a single object whose endomorphism monoid is commutative. -/
private theorem not_isIdempotentComplete_idem : ¬ IsIdempotentComplete (Idem : SSet.{0}) := by
  intro hIdem
  obtain ⟨R, hR⟩ := hIdem (𝟙 (Idem : SSet.{0}))
  let F : (Idem : SSet.{0}).HomotopyCategory ⥤ WalkingIdempotent.{0} :=
    Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv x)
      (fun f ↦ nerve.homEquiv f) (fun _ ↦ nerve.homEquiv_id _) (fun t ↦ nerve.homEquiv_comp t)
  let x := HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex X))
  let y := HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex Y))
  let i₀ : y ⟶ x := HomotopyCategory.homMk ((nerve.edgeMk i).map R)
  let r₀ : x ⟶ y := HomotopyCategory.homMk ((nerve.edgeMk r).map R)
  have hir : i₀ ≫ r₀ = 𝟙 y := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff i r (𝟙 Y)).2 i_comp_r
    have ht := HomotopyCategory.homMk_comp_homMk (t.map R)
    rw [nerve.edgeMk_id] at ht
    exact ht.trans ((congrArg HomotopyCategory.homMk (Edge.map_id (nerveVertex Y) R)).trans
      (HomotopyCategory.homMk_id _))
  have hri : r₀ ≫ i₀ = HomotopyCategory.homMk ((nerve.edgeMk e).map R) := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff r i e).2 r_comp_i
    exact HomotopyCategory.homMk_comp_homMk (t.map R)
  have hFe : F.map (r₀ ≫ i₀) = ε := by
    have hstep : ((nerve.edgeMk e).map R) = (nerve.edgeMk ε).map (idemToIdemPlus.{0} ≫ R) := by
      rw [← epsilon_image]
      rfl
    have hcomp : ∀ (g : (Idem : SSet.{0}) ⟶ Idem), g = 𝟙 (Idem : SSet.{0}) →
        F.map (HomotopyCategory.homMk ((nerve.edgeMk ε).map g)) = ε := by
      rintro g rfl
      have hidEdge : (nerve.edgeMk ε).map (𝟙 (Idem : SSet.{0})) = nerve.edgeMk ε :=
        Edge.ext rfl
      rw [hidEdge]
      exact (Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _).trans (nerve.homEquiv_edgeMk _)
    rw [hri, hstep]
    exact hcomp _ hR
  have hFid : F.map (i₀ ≫ r₀) = 𝟙 (SingleObj.star _) := by
    rw [hir, F.map_id]
    rfl
  have hcomm : F.map (r₀ ≫ i₀) = F.map (i₀ ≫ r₀) := by
    rw [F.map_comp, F.map_comp]
    let a : (SingleObj.star _ : WalkingIdempotent.{0}) ⟶ SingleObj.star _ := F.map r₀
    let b : (SingleObj.star _ : WalkingIdempotent.{0}) ⟶ SingleObj.star _ := F.map i₀
    change a ≫ b = b ≫ a
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl
  have hEq : ε = 𝟙 (SingleObj.star _ : WalkingIdempotent.{0}) := hFe.symm.trans (hcomm.trans hFid)
  exact (by decide : WalkingIdempotentEnd.idempotent ≠ .identity) (congrArg ULift.down hEq)

/-- Positive witness for HTT Proposition 5.4.2.16: `Cat∞∨ ⊆ Cat∞` is a reflective subcategory
admitting an idempotent completion localization left adjoint `L : Cat∞ ⟶ Cat∞∨`. -/
example :
    IsReflectiveSubcategory idempotentCompleteProperty.{0} ∧
      ∃ L : catInfinity.{0} ⟶ (catInfinityIdempotentComplete.{0} : SSet.{1}),
        IsQuasicategoryLeftAdjoint L catInfinityIdempotentComplete.{0}.ι ∧
          IsLocalizationFunctor L :=
  ⟨isReflectiveSubcategory_catInfinityIdempotentComplete.{0},
    exists_idempotentCompletionFunctor.{0}⟩

/-- Positive witness: the terminal ∞-category `Δ[0]` belongs to `Cat∞∨`, and `𝟙 Δ[0]`
represents a `Cat∞∨`-localization morphism in `Cat∞`. -/
example :
    let pt : SmallQuasicategory.{0} := ⟨(Δ[0] : SSet.{0}), quasicategory_stdSimplex 0⟩
    idempotentCompleteProperty.{0} (HomotopyCategory.mk (catInfinity.vertexEquiv.symm pt)) ∧
      IsLocalizationMorphism idempotentCompleteProperty.{0}
        ((catInfinity.edgeEquiv pt pt).symm (𝟙 pt.1)).val := by
  let pt : SmallQuasicategory.{0} := ⟨(Δ[0] : SSet.{0}), quasicategory_stdSimplex 0⟩
  let : pt.1.Quasicategory := pt.2
  have hpt : IsIdempotentComplete pt.1 := fun G ↦
    ⟨stdSimplex.isTerminalObj₀.from IdemPlus.{0}, stdSimplex.isTerminalObj₀.hom_ext _ G⟩
  have hid : IsIdempotentCompletion (𝟙 pt.1) :=
    ⟨((SimplicialMap.isGeometricEquivalence_iff (𝟙 pt.1)).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 pt.1))).1,
      hpt, fun y ↦ ⟨y, ⟨Retract.refl _⟩⟩⟩
  exact ⟨by rwa [idempotentCompleteProperty_mk, Equiv.apply_symm_apply],
    isLocalizationMorphism_idempotentCompletion (C := pt) (D := pt) hid⟩

/-- Negative control and non-trivial reflection witness: `Idem` is not in `Cat∞∨`, so `𝟙 Idem`
is not a `Cat∞∨`-localization morphism, while its small idempotent completion `f : Idem ⟶ D`
represents a `Cat∞∨`-localization morphism in `Cat∞` that is not a categorical equivalence. -/
example :
    let IdemCat : SmallQuasicategory.{0} := ⟨(Idem : SSet.{0}), inferInstance⟩
    ¬ idempotentCompleteProperty.{0} (HomotopyCategory.mk (catInfinity.vertexEquiv.symm IdemCat)) ∧
      ¬ IsLocalizationMorphism idempotentCompleteProperty.{0}
          ((catInfinity.edgeEquiv IdemCat IdemCat).symm (𝟙 IdemCat.1)).val ∧
      ∃ (D : SmallQuasicategory.{0}) (f : IdemCat.1 ⟶ D.1),
        IsLocalizationMorphism idempotentCompleteProperty.{0}
          ((catInfinity.edgeEquiv IdemCat D).symm f).val ∧
        idempotentCompleteProperty.{0} (HomotopyCategory.mk (catInfinity.vertexEquiv.symm D)) ∧
        ¬ SimplicialMap.IsCategoricalEquivalence f := by
  let IdemCat : SmallQuasicategory.{0} := ⟨(Idem : SSet.{0}), inferInstance⟩
  let : IdemCat.1.Quasicategory := IdemCat.2
  have hNotMem : ¬ idempotentCompleteProperty.{0}
      (HomotopyCategory.mk (catInfinity.vertexEquiv.symm IdemCat)) := by
    rw [idempotentCompleteProperty_mk, Equiv.apply_symm_apply]
    exact not_isIdempotentComplete_idem
  have hNotLoc : ¬ IsLocalizationMorphism idempotentCompleteProperty.{0}
      ((catInfinity.edgeEquiv IdemCat IdemCat).symm (𝟙 IdemCat.1)).val := by
    intro hLoc
    rw [isLocalizationMorphism_iff] at hLoc
    have hTarget := hLoc.1
    rw [catInfinity_edge_vertex_one (C := IdemCat) (D := IdemCat) (𝟙 IdemCat.1)] at hTarget
    exact hNotMem hTarget
  obtain ⟨D, hD, f, hf⟩ := exists_small_idempotentCompletion (Idem : SSet.{0})
  let D' : SmallQuasicategory.{0} := ⟨D, hD⟩
  let : D'.1.Quasicategory := D'.2
  have hMemD : idempotentCompleteProperty.{0}
      (HomotopyCategory.mk (catInfinity.vertexEquiv.symm D')) := by
    rw [idempotentCompleteProperty_mk, Equiv.apply_symm_apply]
    exact hf.isIdempotentComplete
  have hNotEquiv : ¬ SimplicialMap.IsCategoricalEquivalence f := by
    intro hEq
    exact not_isIdempotentComplete_idem
      ((isIdempotentComplete_iff_of_categoricalEquivalence hEq).2 hf.isIdempotentComplete)
  exact ⟨hNotMem, hNotLoc, D', f,
    isLocalizationMorphism_idempotentCompletion (C := IdemCat) (D := D') hf, hMemD, hNotEquiv⟩

end

end IdempotentCompletionReflectiveExamples
