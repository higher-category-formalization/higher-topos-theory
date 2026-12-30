module

import HigherToposTheory.Chapter5.PresentableTensorProduct

/-! Narrow-import consumers of the universal tensor product of presentable ∞-categories. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.PresentableTensorProduct
open scoped Simplicial

universe u

variable {C C' D : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]

-- Combining existence and uniqueness: any two universal tensor products of `C` and `C'`
-- (one produced by `exists_universal_tensorProduct`, one arbitrary cocomplete recipient)
-- are connected by a colimit-preserving categorical equivalence intertwining the universal
-- bifunctors up to homotopy.
example (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hC' : IsPresentableQuasicategory.{u, u + 1} C')
    {E₂ : SSet.{u + 1}} [E₂.Quasicategory] (hE₂ : PresheafAmbient.AdmitsSmallColimits.{u} E₂)
    {μ₂ : C ⊗ C' ⟶ E₂} (hμ₂ : PreservesSmallColimitsSeparately.{u, u + 1} μ₂)
    (hUniv₂ : ∀ {K : SSet.{u + 1}} [K.Quasicategory],
      PresheafAmbient.AdmitsSmallColimits.{u} K →
        categoricalEquivalences (tensorPrecomp.{u, u + 1} hμ₂ K)) :
    ∃ (E₁ : SSet.{u + 1}) (_ : E₁.Quasicategory) (μ₁ : C ⊗ C' ⟶ E₁) (e : E₁ ⟶ E₂),
      IsPresentableQuasicategory.{u, u + 1} E₁ ∧
        PresheafAmbient.PreservesSmallColimits.{u} e ∧
        categoricalEquivalences e ∧
        AreHomotopic (μ₁ ≫ e) μ₂ := by
  obtain ⟨E₁, hEq₁, μ₁, hμ₁, hE₁, hUniv₁⟩ := exists_universal_tensorProduct hC hC'
  obtain ⟨e, hePres, heEquiv, hHom⟩ :=
    exists_equivalence_of_universal_tensorBifunctor hμ₁ hμ₂
      (hUniv₁ hE₁.2) (hUniv₁ hE₂) (hUniv₂ hE₁.2) (hUniv₂ hE₂)
  exact ⟨E₁, hEq₁, μ₁, e, hE₁, hePres, heEquiv, hHom⟩

-- `tensorCurriedPrecomp` unfolds for a consumer that only has a normal `import`.
example {E : SSet.{u + 1}} {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    tensorCurriedPrecomp.{u, u + 1} hμ hD =
      tensorPrecomp.{u, u + 1} hμ D ≫ (funLCurryingIso.{u, u + 1} hD).inv :=
  rfl

-- The uncurried universal property can be recovered from the curried one.
example {E : SSet.{u + 1}} {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D)
    (h : categoricalEquivalences (tensorCurriedPrecomp.{u, u + 1} hμ hD)) :
    categoricalEquivalences (tensorPrecomp.{u, u + 1} hμ D) := by
  rw [← tensorCurriedPrecomp_comp_funLCurryingIso_hom hμ hD]
  exact categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences_funLCurryingIso_hom hD)

-- The curried universal equivalence sends a vertex `G` to `curry (μ ≫ G)`.
example (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hC' : IsPresentableQuasicategory.{u, u + 1} C')
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    ∃ (E : SSet.{u + 1}) (_ : E.Quasicategory) (μ : C ⊗ C' ⟶ E)
      (hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ),
      IsPresentableQuasicategory.{u, u + 1} E ∧
        categoricalEquivalences (tensorCurriedPrecomp.{u, u + 1} hμ hD) ∧
        ∀ (G : E ⟶ D) (hG : PresheafAmbient.PreservesSmallColimits.{u} G),
          (((ihom C').map (funL.{u, u + 1} C D).ι).app (op ⦋0⦌))
              (((tensorCurriedPrecomp.{u, u + 1} hμ hD).app (op ⦋0⦌)
                ⟨functionSpaceVertexEquiv E D G,
                  (functionSpaceVertexEquiv_mem_funL G).2 hG⟩).val) =
            functionSpaceVertexEquiv C' ((ihom C).obj D) (curry (μ ≫ G)) := by
  obtain ⟨E, hEq, μ, hμ, hE, hUniv⟩ := exists_universal_tensorProduct_curried hC hC'
  exact ⟨E, hEq, μ, hμ, hE, hUniv hD, fun G hG ↦ tensorCurriedPrecomp_vertex hμ hD G hG⟩

-- Combining `exists_smallSetPresheafLocalization` with `funLInverting` gives a small-set
-- presheaf localization whose inverting functor category `Fun^L_S(P(A), D)` admits small colimits.
example (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory)
      (L : PresheafAmbient.presheaves.{u, 0} A ⟶ C)
      (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A))
      (hL : PresheafAmbient.PreservesSmallColimits.{u} L)
      (hSR : ∀ s ∈ S, IsEquivalenceEdge (s ≫ L)),
      Small.{u} S ∧
        PresheafAmbient.AdmitsSmallColimits.{u} (funLInverting.{u, u + 1} S D : SSet.{u + 1}) ∧
        funLInvertingPrecomp.{u, u + 1} hL hSR D ≫ (funLInverting.{u, u + 1} S D).ι =
          (funL.{u, u + 1} C D).ι ≫ (pre L).app D := by
  obtain ⟨A, hA, L, _, S, hSmall, hAdj, _, hS⟩ := exists_smallSetPresheafLocalization hC
  exact ⟨A, hA, L, S, fun q hq ↦ hAdj.isColimitDiagram_comp q hq,
    fun s hs ↦ (hS s).1 (subset_stronglySaturatedClosure S hs),
    hSmall, admitsSmallColimits_funLInverting S hD,
    funLInvertingPrecomp_ι _ _ D⟩

-- Small-colimit universal property of a reflective localization `L ⊣ G`.
example {B : SSet.{u + 1}} [B.Quasicategory]
    (hB : PresheafAmbient.AdmitsSmallColimits.{u} B)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D)
    {L : B ⟶ C} {G : C ⟶ B} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ B)}
    (hS : ∀ f : (Δ[1] : SSet.{u + 1}) ⟶ B,
      f ∈ stronglySaturatedClosure.{u + 1, u} S ↔ IsEquivalenceEdge (f ≫ L)) :
    categoricalEquivalences (funLInvertingPrecomp.{u, u + 1}
      (fun q hq ↦ hAdj.isColimitDiagram_comp q hq)
      (fun s hs ↦ (hS s).1 (subset_stronglySaturatedClosure S hs)) D) :=
  categoricalEquivalences_funLInvertingPrecomp hB hD hAdj hG hS

-- Left and right unitality on an arbitrary cocomplete quasicategory `C`.
example (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    (∃ (lUnit : spaces.{u} ⊗ C ⟶ C) (hl : PreservesSmallColimitsSeparately.{u, u + 1} lUnit),
        categoricalEquivalences (tensorPrecomp.{u, u + 1} hl D)) ∧
      (∃ (rUnit : C ⊗ spaces.{u} ⟶ C) (hr : PreservesSmallColimitsSeparately.{u, u + 1} rUnit),
        categoricalEquivalences (tensorPrecomp.{u, u + 1} hr D)) := by
  obtain ⟨lUnit, hl, _, hL⟩ := exists_leftUnit_tensorBifunctor hC
  obtain ⟨rUnit, hr, _, hR⟩ := exists_rightUnit_tensorBifunctor hC
  exact ⟨⟨lUnit, hl, hL hD⟩, ⟨rUnit, hr, hR hD⟩⟩
