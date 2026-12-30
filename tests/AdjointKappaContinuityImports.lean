module

import HigherToposTheory.Chapter5.AdjointKappaContinuity

/-!
Narrow-import surface checks for `HigherToposTheory.Chapter5.AdjointKappaContinuity`
(HTT Proposition 5.5.7.2).
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory.Tests.AdjointKappaContinuityImports

example : List Lean.Name :=
  [ ``HigherToposTheory.IsQuasicategoryLeftAdjoint.isColimitDiagram_compactTestCone_iff,
    ``HigherToposTheory.IsKappaAccessibleQuasicategory.isColimitDiagram_of_compactTestCone,
    ``HigherToposTheory.IsKappaAccessibleQuasicategory.isColimitDiagram_iff_compactTestCone,
    ``HigherToposTheory.IsQuasicategoryLeftAdjoint.preserves_isKappaCompactObject_of_isSmallKappaContinuous,
    ``HigherToposTheory.IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_of_preserves_isKappaCompactObject,
    ``HigherToposTheory.IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_iff_preserves_isKappaCompactObject,
    ``HigherToposTheory.IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_aleph0_iff_preserves_isCompactObject,
    ``HigherToposTheory.IsQuasicategoryLeftAdjoint.isKappaContinuous_iff_preserves_isKappaCompactObject ]

/-- Multi-step narrow-import derivation combining HTT Proposition 5.5.7.2(2) and 5.5.7.2(1)
across two composable adjunctions: when `F₁ ⊣ G₁` has `κ`-accessible domain `C`, small
`κ`-filtered colimits in `D`, and `F₁` preserving `κ`-compactness, while `F₂ ⊣ G₂` has
`κ`-continuous `G₂`, then `G₁` is `κ`-continuous and `F₁ ≫ F₂` preserves `κ`-compactness. -/
example {C D E : SSet.{v}}
    {F₁ : C ⟶ D} {G₁ : D ⟶ C} {F₂ : D ⟶ E} {G₂ : E ⟶ D}
    {κ : Cardinal.{w}}
    (hAdj₁ : HigherToposTheory.IsQuasicategoryLeftAdjoint F₁ G₁)
    (hAdj₂ : HigherToposTheory.IsQuasicategoryLeftAdjoint F₂ G₂)
    (hC : HigherToposTheory.IsKappaAccessibleQuasicategory.{v, w, u} C κ)
    (hD : HigherToposTheory.HasSmallKappaFilteredColimits.{v, w, u} D κ)
    (hF₁ : ∀ x : C _⦋0⦌, HigherToposTheory.IsKappaCompactObject.{v, w, u} κ x →
      HigherToposTheory.IsKappaCompactObject.{v, w, u} κ (F₁.app (op ⦋0⦌) x))
    (hG₂ : HigherToposTheory.IsSmallKappaContinuous.{v, w, u} G₂ κ) :
    HigherToposTheory.IsSmallKappaContinuous.{v, w, u} G₁ κ ∧
      ∀ x : C _⦋0⦌, HigherToposTheory.IsKappaCompactObject.{v, w, u} κ x →
        HigherToposTheory.IsKappaCompactObject.{v, w, u} κ ((F₁ ≫ F₂).app (op ⦋0⦌) x) := by
  refine ⟨hAdj₁.isSmallKappaContinuous_of_preserves_isKappaCompactObject hC hD hF₁, fun x hx ↦ ?_⟩
  exact hAdj₂.preserves_isKappaCompactObject_of_isSmallKappaContinuous hG₂
    (F₁.app (op ⦋0⦌) x) (hF₁ x hx)

/-- Multi-step narrow-import derivation combining the `κ = ℵ₀` equivalence with compact-object
colimit detection and adjoint test-cone transport: if `F ⊣ G` with `C` `ℵ₀`-accessible, `D`
having small `ℵ₀`-filtered colimits, and `F` preserving compact objects, then for every small
`ℵ₀`-filtered colimit cone `c` in `D`, both `c ≫ G` is a colimit cone in `C` and every compact
object `x` of `C` yields a colimit diagram `compactTestCone (F x) c` of spaces. -/
example {C D : SSet.{v}} {F : C ⟶ D} {G : D ⟶ C}
    (hAdj : HigherToposTheory.IsQuasicategoryLeftAdjoint F G)
    (hC : HigherToposTheory.IsKappaAccessibleQuasicategory.{v, w, u} C Cardinal.aleph0)
    (hD : HigherToposTheory.HasSmallKappaFilteredColimits.{v, w, u} D Cardinal.aleph0)
    (hF : ∀ x : C _⦋0⦌, HigherToposTheory.IsCompactObject.{v, u} x →
      HigherToposTheory.IsCompactObject.{v, u} (F.app (op ⦋0⦌) x))
    {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (hK : HigherToposTheory.IsKappaFiltered K (Cardinal.aleph0.{w}))
    (c : HigherToposTheory.simplicialRightCone K ⟶ D)
    (hc : HigherToposTheory.IsColimitDiagram c) :
    HigherToposTheory.IsColimitDiagram (c ≫ G) ∧
      ∀ x : C _⦋0⦌, HigherToposTheory.IsCompactObject.{v, u} x →
        HigherToposTheory.IsColimitDiagram
          (HigherToposTheory.compactTestCone (F.app (op ⦋0⦌) x) c) := by
  have hG := (hAdj.isSmallKappaContinuous_aleph0_iff_preserves_isCompactObject hC hD).2 hF
  have hCG : HigherToposTheory.IsColimitDiagram (c ≫ G) := hG.preserves_colimit hK c hc
  refine ⟨hCG, fun x hx ↦ ?_⟩
  let : C.Quasicategory := hC.1.quasicategory
  let : D.Quasicategory := hD.quasicategory
  have hxK : HigherToposTheory.IsKappaCompactObject.{v, w, u} Cardinal.aleph0 x :=
    (HigherToposTheory.isCompactObject_iff_isKappaCompactObject x).1 hx
  exact (hAdj.isColimitDiagram_compactTestCone_iff x c).1
    ((hC.isColimitDiagram_iff_compactTestCone hK (c ≫ G)).1 hCG x hxK)

end HigherToposTheory.Tests.AdjointKappaContinuityImports
