module

import HigherToposTheory.Chapter7.ProperGeometricMorphismComposition
import HigherToposTheory.Chapter7.CompactHausdorffProperGlobalSections

/-!
# Examples for Composites of Proper Geometric Morphisms

1. **Grids.** For geometric morphisms `p_* : X ⟶ Y` and `q_* : Y ⟶ Z`, every Cartesian rectangle
   in `RTop` over `q_* ∘ p_*` is the outer rectangle of a grid with Cartesian upper and lower
   rectangles over `p_*` and `q_*`.
2. **HTT Proposition 7.3.1.6(4).** A composite of proper geometric morphisms is proper.
3. **Threefold composites.** Applying clause (4) twice, a threefold composite of proper geometric
   morphisms is proper.
4. **Concrete composites.** For the Cantor space `2^ℕ` and the discrete two-point space, the
   global sections geometric morphism `Γ : Shv(X) ⟶ 𝒮` is proper (HTT Corollary 7.3.4.11). Its
   composites with the identities of `Shv(X)` and of `𝒮` are proper by clause (4), and the
   composite of all three has the same pushforward as `Γ`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ProperGeometricMorphisms
  HigherToposTheory.ProperGeometricMorphismComposition
  HigherToposTheory.CompactHausdorffProperGlobalSections

namespace ProperGeometricMorphismCompositionExamples

universe u

/-- Every Cartesian rectangle over a composite extends to a grid. -/
example {X Y Z : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y Z) : HasCompositionGrids p q :=
  hasCompositionGrids p q

/-- A composite of proper geometric morphisms is proper. -/
example {X Y Z : SSet.{u + 1}} {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y Z} (hp : IsProperGeometricMorphism p)
    (hq : IsProperGeometricMorphism q) : IsProperGeometricMorphism (p.comp q) :=
  isProperGeometricMorphism_comp hp hq

/-- A threefold composite of proper geometric morphisms is proper. -/
example {W X Y Z : SSet.{u + 1}} {p : GeometricMorphism.{u, u + 1} W X}
    {q : GeometricMorphism.{u, u + 1} X Y} {r : GeometricMorphism.{u, u + 1} Y Z}
    (hp : IsProperGeometricMorphism p) (hq : IsProperGeometricMorphism q)
    (hr : IsProperGeometricMorphism r) : IsProperGeometricMorphism ((p.comp q).comp r) :=
  isProperGeometricMorphism_comp (isProperGeometricMorphism_comp hp hq) hr

/-! ### Concrete composites of proper geometric morphisms -/

/-- The Cantor space `ℕ → Bool`, lifted to `Type 1`. -/
abbrev CantorSpace : Type 1 := ULift.{1} (ℕ → Bool)

/-- The discrete two-point space, lifted to `Type 1`. -/
abbrev TwoPointSpace : Type 1 := ULift.{1} Bool

/-- The global sections geometric morphism `Γ : Shv(2^ℕ) ⟶ 𝒮`. -/
noncomputable abbrev cantorΓ :
    GeometricMorphism.{0, 1} (sheavesOfSpace CantorSpace spaces.{0} : SSet.{1}) spaces.{0} :=
  SheafToposProducts.sheafGlobalSectionsGeometricMorphism CantorSpace isInfinityTopos_spaces.{0}

/-- The global sections geometric morphism `Γ : Shv(2) ⟶ 𝒮` of the two-point space. -/
noncomputable abbrev twoPointΓ :
    GeometricMorphism.{0, 1} (sheavesOfSpace TwoPointSpace spaces.{0} : SSet.{1}) spaces.{0} :=
  SheafToposProducts.sheafGlobalSectionsGeometricMorphism TwoPointSpace isInfinityTopos_spaces.{0}

/-- The identity geometric morphism of `𝒮`. -/
noncomputable abbrev spacesId : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} :=
  identityGeometricMorphism isInfinityTopos_spaces.{0}

/-- Grids exist over the concrete composite `id_𝒮 ∘ Γ` for the Cantor space. -/
example : HasCompositionGrids cantorΓ spacesId :=
  hasCompositionGrids cantorΓ spacesId

/-- `id_𝒮 ∘ Γ : Shv(2^ℕ) ⟶ 𝒮` is proper, from properness of `Γ` and of `id_𝒮`. -/
example : IsProperGeometricMorphism (cantorΓ.comp spacesId) :=
  isProperGeometricMorphism_comp (isProperGeometricMorphism_sheafGlobalSections CantorSpace)
    (isProperGeometricMorphism_id isInfinityTopos_spaces.{0})

/-- `Γ ∘ id : Shv(2^ℕ) ⟶ 𝒮` is proper, from properness of `id` and of `Γ`. -/
example : IsProperGeometricMorphism
    ((identityGeometricMorphism cantorΓ.sourceTopos).comp cantorΓ) :=
  isProperGeometricMorphism_comp (isProperGeometricMorphism_id cantorΓ.sourceTopos)
    (isProperGeometricMorphism_sheafGlobalSections CantorSpace)

/-- The threefold composite `id_𝒮 ∘ Γ ∘ id` for the two-point space is proper. -/
example : IsProperGeometricMorphism
    (((identityGeometricMorphism twoPointΓ.sourceTopos).comp twoPointΓ).comp spacesId) :=
  isProperGeometricMorphism_comp
    (isProperGeometricMorphism_comp (isProperGeometricMorphism_id twoPointΓ.sourceTopos)
      (isProperGeometricMorphism_sheafGlobalSections TwoPointSpace))
    (isProperGeometricMorphism_id isInfinityTopos_spaces.{0})

/-- The threefold composite has the same pushforward as `Γ`, so it is a genuine global sections
geometric morphism and not an identity. -/
example : (((identityGeometricMorphism twoPointΓ.sourceTopos).comp twoPointΓ).comp
    spacesId).pushforward = twoPointΓ.pushforward := by
  simp [GeometricMorphism.comp, identityGeometricMorphism]

end ProperGeometricMorphismCompositionExamples
