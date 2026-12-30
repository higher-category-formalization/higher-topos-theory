module

public import HigherToposTheory.Chapter7.CoherentProperGlobalSections
public import HigherToposTheory.Chapter7.CompactHausdorffProperGlobalSections

/-!
# Properness of global sections on a coherent space (HTT Corollary 7.3.5.3)

[HTT Corollary 7.3.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798) (printed p. 780,
PDF p. 798): *Let `X` be a coherent topological space. Then the global sections functor
`Γ : Shv(X) ⟶ 𝒮` is a proper map of ∞-topoi.*

Here coherent means compact, quasi-separated and prespectral (`CompactSpace`,
`QuasiSeparatedSpace`, `PrespectralSpace`), and the space is small, as in HTT Theorem 7.3.3.9.
Proper means HTT Definition 7.3.1.4 (`ProperGeometricMorphisms.IsProperGeometricMorphism`).

## Proof

The printed proof is that of Corollary 7.3.4.11, with Theorem 7.3.5.2 in place of Corollary
7.3.4.10. The proof of Corollary 7.3.4.11 reduces properness of `Γ` to left adjointability of the
squares
```
  Shv(X; 𝒴'') --f_*--> Shv(X; 𝒴')
      |Γ                   |Γ
      𝒴''  -----f_*----->  𝒴'
```
for all geometric morphisms `f_*`, using Theorem 7.3.3.9 and the comparison of Cartesian rectangles
in `RTop`
(`CompactHausdorffProperGlobalSections.isProperGeometricMorphism_sheafGlobalSections_of_isLeftAdjointableSquare`).
For a coherent space these squares are left adjointable by Theorem 7.3.5.2
(`GeometricMorphism.isLeftAdjointableSquare_sheafGlobalSections_of_small`).

## Main results

- `isProperGeometricMorphism_sheafGlobalSections`: HTT Corollary 7.3.5.3 for
  `SheafToposProducts.sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces`.
- `isProperGeometricMorphism_of_sheavesOfSpace_to_spaces`: the same for every geometric morphism
  `Shv(X) ⟶ 𝒮`, which is unique up to homotopy (HTT Proposition 6.3.4.1).
-/

public section

open CategoryTheory TopologicalSpace
open HigherToposTheory.ProperGeometricMorphisms

universe u

namespace HigherToposTheory.CoherentSpaceProperGlobalSections

variable (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] [CompactSpace X]
  [QuasiSeparatedSpace X] [PrespectralSpace X]

/-- **HTT Corollary 7.3.5.3.** Let `X` be a small coherent topological space. Then the global
sections geometric morphism `Γ : Shv(X) ⟶ 𝒮` is proper (HTT Definition 7.3.1.4). -/
theorem isProperGeometricMorphism_sheafGlobalSections :
    IsProperGeometricMorphism
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) := by
  have : Small.{u} (CompactOpen X) :=
    small_of_injective (f := fun U : CompactOpen X ↦ (U.1 : Set X)) fun _ _ h ↦
      Subtype.ext (Opens.ext h)
  exact CompactHausdorffProperGlobalSections.isProperGeometricMorphism_sheafGlobalSections_of_isLeftAdjointableSquare X
    fun f ↦ GeometricMorphism.isLeftAdjointableSquare_sheafGlobalSections_of_small (X := X) f

/-- **HTT Corollary 7.3.5.3, for any geometric morphism `Shv(X) ⟶ 𝒮`.** Let `X` be a small
coherent topological space. Every geometric morphism `p_* : Shv(X) ⟶ 𝒮` is proper. -/
theorem isProperGeometricMorphism_of_sheavesOfSpace_to_spaces
    (p : GeometricMorphism.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) spaces.{u}) :
    IsProperGeometricMorphism p :=
  (isProperGeometricMorphism_iff_of_areHomotopic
    (areHomotopic_pushforward_to_spaces
      (SheafToposProducts.sheafGlobalSectionsGeometricMorphism X isInfinityTopos_spaces.{u}) p)).1
    (isProperGeometricMorphism_sheafGlobalSections X)

end HigherToposTheory.CoherentSpaceProperGlobalSections
