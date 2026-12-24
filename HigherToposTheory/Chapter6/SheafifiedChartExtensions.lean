module

public import HigherToposTheory.Chapter6.SheafifiedChartMatching
public import HigherToposTheory.Chapter7.LocalSimplicialExtensions

/-!
# Local extensions along finite monomorphisms for sheafified chart-label presheaves

This module connects `HCFMatching.locOpens` (from `Chapter6.SheafifiedChartMatching`) to the
Book Chapter 7 local simplicial extension API (`HigherToposTheory.HasLocalBoundaryFillers` and
`HasLocalBoundaryFillers.exists_local_extension`).

Given a topological basis `D : I → Set X`, the sheafified chart-label presheaf
`HCFMatching.locOpens (HCFMatching.atlas D (HCFMatching.chart_open D basis))` has local boundary
fillers below every open subset `U : Opens X` (`hasLocalBoundaryFillers_locOpens`), is locally
`n`-connective for every `n` (`isLocallyConnective_locOpens`), and admits local extensions along
every monomorphism `A ⟶ B` with `B` finite (`exists_local_extension_locOpens`).
-/

@[expose] public section

open CategoryTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace HCFMatching

variable {X I : Type u} [TopologicalSpace X] (D : I → Set X)

/-- For any topological basis `D : I → Set X`, the sheafified chart-label presheaf `locOpens`
satisfies `HigherToposTheory.HasLocalBoundaryFillers` below every open subset `U : Opens X`. -/
theorem hasLocalBoundaryFillers_locOpens (basis : IsTopologicalBasis (Set.range D)) (U : Opens X) :
    HasLocalBoundaryFillers (locOpens (atlas D (chart_open D basis))) U := by
  intro V _ k g x hx
  obtain ⟨W, hWV, hxW, h, hh⟩ :=
    site_boundary D basis (siteOpenEquivOpens.symm U) (siteOpenEquivOpens.symm V)
      (by assumption) k g x hx
  exact ⟨siteOpenEquivOpens W, hWV, hxW, h, hh⟩

/-- For any topological basis `D : I → Set X`, the sheafified chart-label presheaf `locOpens`
is locally `n`-connective for every `n : ℕ`. -/
theorem isLocallyConnective_locOpens (basis : IsTopologicalBasis (Set.range D)) (n : ℕ) :
    IsLocallyConnective id (locOpens (atlas D (chart_open D basis))) n :=
  hasLocalBoundaryFillers_top_iff.1 (hasLocalBoundaryFillers_locOpens D basis ⊤) n

/-- For any topological basis `D : I → Set X`, every map from `A` into the sheafified chart-label
presheaf over `U` extends locally along any monomorphism `i : A ⟶ B` with `B` finite. -/
theorem exists_local_extension_locOpens (basis : IsTopologicalBasis (Set.range D))
    {A B : SSet.{u}} [B.Finite] (i : A ⟶ B) [Mono i] {U : Opens X}
    (g : A ⟶ (locOpens (atlas D (chart_open D basis))).obj (op U)) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (hWU : W ≤ U), x ∈ W ∧
      ∃ h : B ⟶ (locOpens (atlas D (chart_open D basis))).obj (op W),
        i ≫ h = g ≫ (locOpens (atlas D (chart_open D basis))).map (homOfLE hWU).op :=
  (hasLocalBoundaryFillers_locOpens D basis U).exists_local_extension i g hx

end HCFMatching

end HigherToposTheory
