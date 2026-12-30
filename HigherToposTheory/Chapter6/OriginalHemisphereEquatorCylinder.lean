module

public import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
public import LeanFormalizations.Quasicategories.PointFatJoinComparison

/-!
# Restriction of a moving pair of cones to the marked equator

For HTT Remark 6.5.1.5 (printed p. 660), restrict the lower cylinder
and the sphere simultaneously. The matching equation, the entire marked
edge and the two base diagrams survive restriction, not just their vertices.
The cone functor is a parameter so the same calculation applies to
`fatJoinFixedLeft Δ[0]` and the shared `pointFatJoin` presentation.
-/

public section

open CategoryTheory MonoidalCategory SSet CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

section

variable (F : SSet.{u} ⥤ SSet.{u}) (i : ℕ) {C T : SSet.{u}}

local notation "I" => (Δ[1])
local notation "E" => (∂Δ[i + 1] : SSet)
local notation "L" => simplicialJoin (Δ[0]) E
local notation "U" => (Δ[i + 1])
local notation "S" => (∂Δ[i + 2] : SSet)
local notation "l" => simplicialJoinInr (Δ[0]) E
local notation "r" => Subcomplex.ι (boundary (i + 1))
local notation "d" => prefixPointJoinBoundaryToBoundary (i + 1)
local notation "a" => (boundary.ι 0 : U ⟶ S)

/-- Restrict over the **whole** parameter `T`. The mark `b` may be any
vertex; taking the last vertex retains the original last-edge cylinder `V`.
The diagram inclusion `j` is the right inclusion of the cone. -/
theorem restrictHemisphereCylinder (j : 𝟭 SSet.{u} ⟶ F)
    (b : (Δ[0] : SSet.{u}) ⟶ E)
    (H : F.obj (L ⊗ I) ⊗ T ⟶ C) (G : F.obj S ⊗ T ⟶ C)
    (V : F.obj I ⊗ T ⟶ C) (W : I ⊗ T ⟶ C)
    (hjoin : (F.map d ▷ T) ≫ G = (F.map (SSet.ι₁ : L ⟶ L ⊗ I) ▷ T) ≫ H)
    (hmark : (F.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I) ≫
      ((b ≫ l) ▷ I)) ▷ T) ≫ H = V)
    (hH : (j.app (L ⊗ I) ▷ T) ≫ H = (snd L I ▷ T) ≫ W)
    (hG : (j.app S ▷ T) ≫ G =
      ((stdSimplex.isTerminalObj₀.from S ≫ stdSimplex.δ (0 : Fin 2)) ▷ T) ≫ W) :
    let A := (F.map (l ▷ I) ▷ T) ≫ H
    let B := (F.map a ▷ T) ≫ G
    (F.map r ▷ T) ≫ B = (F.map (SSet.ι₁ : E ⟶ E ⊗ I) ▷ T) ≫ A ∧
    (F.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I) ≫ (b ▷ I)) ▷ T) ≫ A = V ∧
    (j.app (E ⊗ I) ▷ T) ≫ A = (snd E I ▷ T) ≫ W ∧
    (j.app U ▷ T) ≫ B =
      ((stdSimplex.isTerminalObj₀.from U ≫ stdSimplex.δ (0 : Fin 2)) ▷ T) ≫ W ∧
    ∀ v : T _⦋0⦌,
      lift (𝟙 _) (SSet.const v) ≫ A = F.map (l ▷ I) ≫ lift (𝟙 _) (SSet.const v) ≫ H ∧
      lift (𝟙 _) (SSet.const v) ≫ B = F.map a ≫ lift (𝟙 _) (SSet.const v) ≫ G := by
  have base {X Y : SSet.{u}} (f : X ⟶ Y) : j.app X ≫ F.map f = f ≫ j.app Y :=
    (j.naturality f).symm
  have atVertex {X Y : SSet.{u}} (f : X ⟶ Y) (v : T _⦋0⦌) :
      lift (𝟙 X) (SSet.const v) ≫ (f ▷ T) = f ≫ lift (𝟙 Y) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [← comp_whiskerRight_assoc, ← F.map_comp,
      ← (prefixPointJoinBoundary_isPushout (i + 1)).w, F.map_comp, comp_whiskerRight_assoc,
      hjoin, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← F.map_comp,
      ← F.map_comp, SSet.ι₁_comp]
  · rw [← comp_whiskerRight_assoc, ← F.map_comp, Category.assoc, ← comp_whiskerRight, hmark]
  · rw [← comp_whiskerRight_assoc, base, comp_whiskerRight_assoc, hH,
      ← comp_whiskerRight_assoc, whiskerRight_snd]
  · have ht : a ≫ stdSimplex.isTerminalObj₀.from S = stdSimplex.isTerminalObj₀.from U :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← comp_whiskerRight_assoc, base, comp_whiskerRight_assoc, hG,
      ← comp_whiskerRight_assoc, ← Category.assoc, ht]
  · rw [← Category.assoc, atVertex, Category.assoc]
  · rw [← Category.assoc, atVertex, Category.assoc]

end

end HigherToposTheory.RelativeHomotopyBoundary
