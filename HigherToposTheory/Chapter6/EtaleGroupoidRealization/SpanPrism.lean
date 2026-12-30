module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSpan
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TetrahedronIso
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import all HigherToposTheory.Chapter7.ToposSquareCoherence

/-!
# Prism coherence for `ShiftSpan.SquareTransportData`

Supports HTT Theorem 6.3.5.13 Step `(b″)`, printed pp. 623–626, following Lurie's terminal shift
argument as detailed by Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

For the prism `P = d.prism : Δ[2] ⟶ Fun(Δ[1], LTop)` of `ShiftSpan.SquareTransportData`
transporting a square `t₀ : Sq ⟶ LTop` along a specified triangle `τ : Δ[2] ⟶ LTop` (with
`δ₂ τ = vert 0 ≫ t₀`, `δ₀ τ = φ`, `δ₁ τ = b'`) to `t' = d.t'`:

1. Uncurries `P` to `spanPrism d : Δ[2] ⊗ Δ[1] ⟶ LTop`, proving the actual three square face
   identities in `LTop` (`(δ₂ ▷ Δ[1]) ≫ spanPrism d = (β_ Δ[1] Δ[1]).hom ≫ vertSquare τ hτ₁`,
   `(δ₁ ▷ Δ[1]) ≫ spanPrism d = t₀`, `(δ₀ ▷ Δ[1]) ≫ spanPrism d = d.t'`), the degenerate source
   endpoint (`prismEnd 0 ≫ spanPrism d = σ₀ ≫ (horiz 0 ≫ t₀)`), and the specified target triangle
   (`prismEnd 1 ≫ spanPrism d = P ≫ arrowEndpoint LTop 1`, conjugating `horiz 1` by `φ`).
2. Decomposes `Δ[2] ⊗ Δ[1]` into its three 3-simplices `prismTetra 0, 1, 2`, proving all twelve
   triangular face identities and the two shared interior diagonal faces (`δ₂ S₀ = δ₂ S₁` and
   `δ₁ S₁ = δ₁ S₂`).
3. Applies `TetrahedronIso.tetrahedronIso_of_map` on the three 3-simplices in `LTop` and
   `IdempotentCoherence.coherentNerveTrianglePath_degenerate` on the two `σ₀`-degenerate faces to
   extract the exact functor-isomorphism and pointwise coherence equations relating
   `legIso (lTopSqDownComp s) ≪≫ (legIso (lTopSqAcrossComp s)).symm` for `s = t₀` and `s = d.t'`
   via `τ` and `P ≫ arrowEndpoint LTop 1`, without inferring equality from `AreHomotopic` alone.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleTransition
open HigherToposTheory.SliceClassification
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ToposSquareCoherence
open HigherToposTheory.CoherentNerveBoundaryFillers
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Uncurried prism `Δ[2] ⊗ Δ[1] ⟶ C`, boundary faces, and three 3-simplices -/

section SimplicialPrism

/-- Uncurried prism `Δ[2] ⊗ Δ[1] ⟶ C` associated to `d : SquareTransportData t₀ τ hτ₁`. -/
private def spanPrism {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (Δ[2] : SSet.{v}) ⊗ Δ[1] ⟶ C :=
  (β_ (Δ[2] : SSet.{v}) Δ[1]).hom ≫ uncurry d.prism

/-- Endpoint triangle inclusion `Δ[2] ⟶ Δ[2] ⊗ Δ[1]` at `j : Fin 2`. -/
private def prismEnd (j : Fin 2) : (Δ[2] : SSet.{v}) ⟶ (Δ[2] : SSet.{v}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j))

private theorem whiskerRight_δ_spanPrism {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) (k : Fin 3) :
    (stdSimplex.δ k ▷ (Δ[1] : SSet.{v})) ≫ spanPrism d =
      (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ uncurry (stdSimplex.δ k ≫ d.prism) := by
  unfold spanPrism
  rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
    uncurry_natural_left]

/-- Actual `δ₂` square face of `spanPrism d`: transposed `vertSquare τ hτ₁`. -/
private theorem spanPrism_face₂ {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{v})) ≫ spanPrism d =
      (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ vertSquare τ hτ₁ := by
  rw [whiskerRight_δ_spanPrism, d.prism_δ₂, uncurry_curry]

/-- Actual `δ₁` (outer) square face of `spanPrism d`: the original square `t₀`. -/
private theorem spanPrism_face₁ {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{v})) ≫ spanPrism d = t₀ := by
  rw [whiskerRight_δ_spanPrism, d.prism_δ₁, uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- Actual `δ₀` (right) square face of `spanPrism d`: the transported square `d.t'`. -/
private theorem spanPrism_face₀ {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{v})) ≫ spanPrism d = d.t' := by
  rw [whiskerRight_δ_spanPrism, d.prism_δ₀, uncurry_curry, SymmetricCategory.symmetry_assoc]

private theorem prismEnd_spanPrism {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) (j : Fin 2) :
    prismEnd j ≫ spanPrism d = d.prism ≫ arrowEndpoint C j := by
  change prismEnd j ≫ (β_ (Δ[2] : SSet.{v}) Δ[1]).hom ≫ uncurry d.prism =
    d.prism ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) C
  rw [comp_evalAtVertex, ← Category.assoc, prismEnd, lift_braiding_hom]

/-- Source endpoint triangle (`j = 0`) of `spanPrism d`: degenerate `σ₀` on `horiz 0 ≫ t₀`. -/
private theorem spanPrism_end₀ {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    prismEnd 0 ≫ spanPrism d = stdSimplex.σ (0 : Fin 2) ≫ (horiz 0 ≫ t₀) :=
  (prismEnd_spanPrism d 0).trans d.prism_endpoint0

/-- Target endpoint triangle (`j = 1`) of `spanPrism d`: the specified triangle
`d.prism ≫ arrowEndpoint C 1` conjugating `horiz 1` by `φ`. -/
private theorem spanPrism_end₁ {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    prismEnd 1 ≫ spanPrism d = d.prism ≫ arrowEndpoint C 1 :=
  prismEnd_spanPrism d 1

private theorem squareDown_braiding :
    squareDown.{v} ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom = SimplicialSquareGluing.triangle10 :=
  lift_braiding_hom ..

private theorem squareAcross_braiding :
    squareAcross.{v} ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom = SimplicialSquareGluing.triangle01 :=
  lift_braiding_hom ..

private theorem squareDiagHom_braiding :
    squareDiagHom.{v} ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom = SimplicialSquareGluing.diagonal :=
  lift_braiding_hom ..

/-- Lower triangle of the `δ₂` square face of `spanPrism d` is the specified triangle `τ`. -/
private theorem squareDown_spanPrism_face₂ {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    squareDown ≫ (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{v})) ≫ spanPrism d = τ := by
  rw [spanPrism_face₂, ← Category.assoc, squareDown_braiding, triangle10_vertSquare]

/-- Upper triangle of the `δ₂` square face of `spanPrism d` is the degenerate `σ₀ ≫ b'`. -/
private theorem squareAcross_spanPrism_face₂ {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    squareAcross ≫ (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{v})) ≫ spanPrism d =
      stdSimplex.σ (0 : Fin 2) ≫ b' := by
  rw [spanPrism_face₂, ← Category.assoc, squareAcross_braiding, triangle01_vertSquare]

/-- Diagonal of the `δ₂` square face of `spanPrism d` is `b'`. -/
private theorem squareDiagHom_spanPrism_face₂ {C : SSet.{v}} {t₀ : Sq.{v} ⟶ C}
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} {τ : (Δ[2] : SSet.{v}) ⟶ C}
    {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    squareDiagHom ≫ (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{v})) ≫ spanPrism d = b' := by
  rw [spanPrism_face₂, ← Category.assoc, squareDiagHom_braiding, vertSquare,
    SimplicialSquareGluing.diagonal_glue, hτ₁]

private def prismSimplexHom₁ (k : Fin 3) : ⦋3⦌ ⟶ ⦋2⦌ :=
  match k with
  | 0 => SimplexCategory.Hom.mk ⟨![0, 1, 2, 2], by decide⟩
  | 1 => SimplexCategory.Hom.mk ⟨![0, 1, 1, 2], by decide⟩
  | 2 => SimplexCategory.Hom.mk ⟨![0, 0, 1, 2], by decide⟩

private def prismSimplexHom₂ (k : Fin 3) : ⦋3⦌ ⟶ ⦋1⦌ :=
  match k with
  | 0 => SimplexCategory.Hom.mk ⟨![0, 0, 0, 1], by decide⟩
  | 1 => SimplexCategory.Hom.mk ⟨![0, 0, 1, 1], by decide⟩
  | 2 => SimplexCategory.Hom.mk ⟨![0, 1, 1, 1], by decide⟩

/-- The three 3-simplices of `Δ[2] ⊗ Δ[1]`:
- `0`: `(0,0) → (1,0) → (2,0) → (2,1)`
- `1`: `(0,0) → (1,0) → (1,1) → (2,1)`
- `2`: `(0,0) → (0,1) → (1,1) → (2,1)`. -/
private def prismTetra (k : Fin 3) : (Δ[3] : SSet.{v}) ⟶ (Δ[2] : SSet.{v}) ⊗ Δ[1] :=
  lift (SSet.stdSimplex.map (prismSimplexHom₁ k)) (SSet.stdSimplex.map (prismSimplexHom₂ k))

/-- First shared interior diagonal 2-face `(0,0) → (1,0) → (2,1)` (`δ₂ S₀ = δ₂ S₁`). -/
private def prismDiag₁ : (Δ[2] : SSet.{v}) ⟶ (Δ[2] : SSet.{v}) ⊗ Δ[1] :=
  stdSimplex.δ (2 : Fin 4) ≫ prismTetra.{v} 0

/-- Second shared interior diagonal 2-face `(0,0) → (1,1) → (2,1)` (`δ₁ S₁ = δ₁ S₂`). -/
private def prismDiag₂ : (Δ[2] : SSet.{v}) ⟶ (Δ[2] : SSet.{v}) ⊗ Δ[1] :=
  stdSimplex.δ (1 : Fin 4) ≫ prismTetra.{v} 1

private theorem prismTetra₀_faces :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetra.{v} 0 =
      squareAcross ≫ (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{v})) ∧
    stdSimplex.δ (1 : Fin 4) ≫ prismTetra.{v} 0 =
      squareAcross ≫ (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{v})) ∧
    stdSimplex.δ (2 : Fin 4) ≫ prismTetra.{v} 0 = prismDiag₁ ∧
    stdSimplex.δ (3 : Fin 4) ≫ prismTetra.{v} 0 = prismEnd 0 := by
  refine ⟨?_, ?_, rfl, ?_⟩
  all_goals
    apply CartesianMonoidalCategory.hom_ext <;>
      (simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, prismTetra, prismEnd,
        squareAcross, lift_fst, lift_snd]
       apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)

private theorem prismTetra₁_faces :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetra.{v} 1 =
      squareDown ≫ (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{v})) ∧
    stdSimplex.δ (1 : Fin 4) ≫ prismTetra.{v} 1 = prismDiag₂ ∧
    stdSimplex.δ (2 : Fin 4) ≫ prismTetra.{v} 1 = prismDiag₁ ∧
    stdSimplex.δ (3 : Fin 4) ≫ prismTetra.{v} 1 =
      squareAcross ≫ (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{v})) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  all_goals
    apply CartesianMonoidalCategory.hom_ext <;>
      (simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, prismTetra, prismDiag₁,
        squareDown, squareAcross, lift_fst, lift_snd]
       apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)

private theorem prismTetra₂_faces :
    stdSimplex.δ (0 : Fin 4) ≫ prismTetra.{v} 2 = prismEnd 1 ∧
    stdSimplex.δ (1 : Fin 4) ≫ prismTetra.{v} 2 = prismDiag₂ ∧
    stdSimplex.δ (2 : Fin 4) ≫ prismTetra.{v} 2 =
      squareDown ≫ (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{v})) ∧
    stdSimplex.δ (3 : Fin 4) ≫ prismTetra.{v} 2 =
      squareDown ≫ (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{v})) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply CartesianMonoidalCategory.hom_ext <;>
      (simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, prismTetra, prismDiag₂,
        prismEnd, squareDown, lift_fst, lift_snd]
       apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)

private theorem prismDiag₁_edges :
    stdSimplex.δ (2 : Fin 3) ≫ prismDiag₁.{v} = stdSimplex.δ (2 : Fin 3) ≫ prismEnd 0 ∧
    stdSimplex.δ (0 : Fin 3) ≫ prismDiag₁.{v} =
      squareDiagHom ≫ (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{v})) ∧
    stdSimplex.δ (1 : Fin 3) ≫ prismDiag₁.{v} =
      squareDiagHom ≫ (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{v})) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply CartesianMonoidalCategory.hom_ext <;>
      (simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, prismDiag₁, prismTetra,
        prismEnd, squareDiagHom, lift_fst, lift_snd]
       apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)

private theorem prismDiag₂_edges :
    stdSimplex.δ (2 : Fin 3) ≫ prismDiag₂.{v} =
      squareDiagHom ≫ (stdSimplex.δ (2 : Fin 3) ▷ (Δ[1] : SSet.{v})) ∧
    stdSimplex.δ (0 : Fin 3) ≫ prismDiag₂.{v} =
      horiz 1 ≫ (stdSimplex.δ (0 : Fin 3) ▷ (Δ[1] : SSet.{v})) ∧
    stdSimplex.δ (1 : Fin 3) ≫ prismDiag₂.{v} =
      squareDiagHom ≫ (stdSimplex.δ (1 : Fin 3) ▷ (Δ[1] : SSet.{v})) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply CartesianMonoidalCategory.hom_ext <;>
      (simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, prismDiag₂, prismTetra,
        squareDiagHom, horiz, lift_fst, lift_snd]
       apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl)

end SimplicialPrism

/-! ### Section 2: Degenerate `σ₀` triangles in `LTop` and category-level cancellation -/

section DegenerateCoherence

private theorem mapHomotopyCategory_edgeInverseImage_id
    (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    mapHomotopyCategory (edgeInverseImage (Edge.id x)) = 𝟭 _ := by
  rw [edgeInverseImage_id]
  exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)

/-- Package `stdSimplex.σ 0 ≫ e` (where `SSet.yonedaEquiv e = r.edge`) as an `Edge.CompStruct`
from `Edge.id x` and `r` to `r`. -/
private def degenerateLeftComp {x y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (r : Edge x y)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (he : r.edge = SSet.yonedaEquiv e) :
    Edge.CompStruct (Edge.id x) r r :=
  readTriangle (stdSimplex.σ (0 : Fin 2) ≫ e)
    (by
      have hterm : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) =
          stdSimplex.σ (0 : Fin 1) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc, δ₂_comp_σ₀, Category.assoc, hterm, stdSimplex.yonedaEquiv_σ_comp,
        stdSimplex.yonedaEquiv_δ_comp, ← he, r.src_eq]
      rfl)
    (by rw [← Category.assoc, δ₀_comp_σ₀, Category.id_comp, he])
    (by rw [← Category.assoc, δ₁_comp_σ₀, Category.id_comp, he])

/-- On any `σ₀`-degenerate 2-simplex `stdSimplex.σ 0 ≫ e` in `LTop`, `legIso` is the canonical
`eqToIso` identifying `mapHomotopyCategory (edgeInverseImage (Edge.id x)) ⋙ _` with `_`,
evaluated via `coherentNerveTrianglePath_degenerate` (without using `AreHomotopic`). -/
private theorem legIso_of_σ₀ {x y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} {r : Edge x y}
    (c : Edge.CompStruct (Edge.id x) r r)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (hc : c.simplex = SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 2) ≫ e)) :
    legIso c =
      eqToIso (by rw [mapHomotopyCategory_edgeInverseImage_id x]; rfl) := by
  have hval : SSet.yonedaEquiv.symm c.simplex.1 =
      stdSimplex.σ (0 : Fin 2) ≫ (e ≫ LTop.{u}.ι) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, hc, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hconst : ∃ a, coherentNerveTrianglePath (SSet.yonedaEquiv.symm c.simplex.1) =
      SSet.const a := by
    rw [hval]
    exact coherentNerveTrianglePath_degenerate (e ≫ LTop.{u}.ι) 0
  obtain ⟨_, hiso⟩ := natIsoOfTwoSimplex_of_constant_path
    (C₀ := catInfinity.vertexEquiv x.1)
    (C₁ := catInfinity.vertexEquiv x.1)
    (C₂ := catInfinity.vertexEquiv y.1)
    (f := edgeInverseImage (Edge.id x))
    (g := edgeInverseImage r)
    (h := edgeInverseImage r)
    (SSet.yonedaEquiv.symm c.simplex.1)
    (triangleEdgeEqs c).1 (triangleEdgeEqs c).2.1 (triangleEdgeEqs c).2.2 hconst
  have htri : legIso c = (natIsoOfTwoSimplex (SSet.yonedaEquiv.symm c.simplex.1)
      (triangleEdgeEqs c).1 (triangleEdgeEqs c).2.1 (triangleEdgeEqs c).2.2).symm :=
    triangleIso_eq_symm_natIsoOfTwoSimplex c _ rfl _ _ _
  rw [htri, hiso]
  apply Iso.ext
  ext z
  simp only [Iso.symm_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_trans]

/-- Combine the three tetrahedral functor-isomorphism equations of `Δ[2] ⊗ Δ[1]` when the top
left edge is `I = 𝟭 CX` and the two `σ₀`-degenerate faces (`τDegA`, `τDegB`) are `eqToIso`,
cancelling both shared interior faces `τM₁` and `τM₂`. -/
private theorem combine_three_tetrahedra_isos
    {CX CY CZ CM CD : Type*}
    [Category CX] [Category CY] [Category CZ] [Category CM] [Category CD]
    {I : CX ⥤ CX} (hI : I = 𝟭 CX)
    {A : CX ⥤ CY} {R : CY ⥤ CD}
    {B₀ : CX ⥤ CZ} {Φ : CZ ⥤ CM} {B' : CX ⥤ CM}
    {K₀ : CZ ⥤ CD} {K' : CM ⥤ CD}
    {D' D₀ : CX ⥤ CD}
    (τAcross' : A ⋙ R ≅ D')
    (τAcross₀ : A ⋙ R ≅ D₀)
    (τDown' : B' ⋙ K' ≅ D')
    (τDown₀ : B₀ ⋙ K₀ ≅ D₀)
    (τM₁ : I ⋙ D' ≅ D₀)
    (τM₂ : B' ⋙ K' ≅ D₀)
    (τDegA : I ⋙ A ≅ A) (hDegA : τDegA = eqToIso (by rw [hI]; rfl))
    (τDegB : I ⋙ B' ≅ B') (hDegB : τDegB = eqToIso (by rw [hI]; rfl))
    (τTarget : Φ ⋙ K' ≅ K₀)
    (τSource : B₀ ⋙ Φ ≅ B')
    (hS₀ : Functor.associator I A R ≪≫ Functor.isoWhiskerLeft I τAcross' ≪≫ τM₁ =
      Functor.isoWhiskerRight τDegA R ≪≫ τAcross₀)
    (hS₁ : Functor.associator I B' K' ≪≫ Functor.isoWhiskerLeft I τDown' ≪≫ τM₁ =
      Functor.isoWhiskerRight τDegB K' ≪≫ τM₂)
    (hS₂ : Functor.associator B₀ Φ K' ≪≫ Functor.isoWhiskerLeft B₀ τTarget ≪≫ τDown₀ =
      Functor.isoWhiskerRight τSource K' ≪≫ τM₂) :
    (τM₂ ≪≫ τAcross₀.symm = τDown' ≪≫ τAcross'.symm) ∧
    (Functor.associator B₀ Φ K' ≪≫ Functor.isoWhiskerLeft B₀ τTarget ≪≫
        (τDown₀ ≪≫ τAcross₀.symm) =
      Functor.isoWhiskerRight τSource K' ≪≫ (τDown' ≪≫ τAcross'.symm)) := by
  have hCancel : τM₂ ≪≫ τAcross₀.symm = τDown' ≪≫ τAcross'.symm := by
    subst hI hDegA hDegB
    apply Iso.ext
    ext x
    have h0 := NatTrans.congr_app (congrArg Iso.hom hS₀) x
    have h1 := NatTrans.congr_app (congrArg Iso.hom hS₁) x
    simp only [eqToIso_refl, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.refl_hom, NatTrans.id_app,
      Functor.id_obj, Functor.comp_obj, Category.id_comp] at h0 h1 ⊢
    rw [R.map_id, Category.id_comp] at h0
    rw [K'.map_id, Category.id_comp] at h1
    rw [← h1, Category.assoc]
    congr 1
    rw [← cancel_mono (τAcross₀.hom.app x), Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
      ← h0, Iso.inv_hom_id_app_assoc]
  refine ⟨hCancel, ?_⟩
  have h2 := congrArg (· ≪≫ τAcross₀.symm) hS₂
  simpa only [Iso.trans_assoc, hCancel] using h2

private theorem iso_eq_eqToIso_whisker_of_eq_id
    {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (η : F ≅ G)
    {I₀ : C ⥤ C} {I₁ : D ⥤ D} (hI₀ : I₀ = 𝟭 C) (hI₁ : I₁ = 𝟭 D)
    (hF : F = I₀ ⋙ F ⋙ I₁) (hG : G = I₀ ⋙ G ⋙ I₁) :
    η = eqToIso hF ≪≫
      Functor.isoWhiskerLeft I₀ (Functor.isoWhiskerRight η I₁) ≪≫
      (eqToIso hG).symm := by
  subst hI₀ hI₁
  ext x
  simp

end DegenerateCoherence

private theorem triangleIso_eq_legIso {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {r : Edge x y} {e : Edge y z} {r' : Edge x z} (c : Edge.CompStruct r e r') :
    triangleIso c = legIso c := rfl

/-! ### Section 3: Prism faces, typed simplices, and coherence in `LTop` -/

section LTopSpanPrism

attribute [local irreducible] edgeInverseImage legIso

private abbrev vCarrier (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : SSet.{u + 1} :=
  (catInfinity.vertexEquiv v.1).1

private theorem horiz_app_zero (s : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) (a b : Fin 2) :
    (horiz b ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) = lTopSqVertex s a b := by
  change s.app (op ⦋0⦌) ((horiz b).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a)) = _
  apply congrArg (s.app (op ⦋0⦌))
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro m <;> fin_cases m <;> rfl

private theorem vert_app_zero (s : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) (a b : Fin 2) :
    (vert a ≫ s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b) = lTopSqVertex s a b := by
  change s.app (op ⦋0⦌) ((vert a).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)) = _
  apply congrArg (s.app (op ⦋0⦌))
  apply Prod.ext <;> apply SSet.stdSimplex.ext <;> intro m <;> fin_cases m <;> rfl

variable {t₀ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})}
  {b' φ : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})}
  {τ : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})}
  {hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b'}

private theorem spanPrism_vertex00_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    lTopSqVertex d.t' 0 0 = lTopSqVertex t₀ 0 0 := by
  rw [← horiz_app_zero d.t' 0 0, ← horiz_app_zero t₀ 0 0, d.horiz0_eq]

private theorem spanPrism_vertex10_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    lTopSqVertex d.t' 1 0 = lTopSqVertex t₀ 1 0 := by
  rw [← horiz_app_zero d.t' 1 0, ← horiz_app_zero t₀ 1 0, d.horiz0_eq]

private theorem spanPrism_vertex11_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    lTopSqVertex d.t' 1 1 = lTopSqVertex t₀ 1 1 := by
  rw [← vert_app_zero d.t' 1 1, ← vert_app_zero t₀ 1 1, d.vert1_eq]

private theorem δ₁_comp_δ₀_eq :
    (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
      (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) =
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl

private theorem δ₀_comp_δ₀_eq :
    (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :
      (Δ[0] : SSet.{u + 2}) ⟶ Δ[2]) =
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl

/-- The bottom-corner equivalence edge `φ : Z ⟶ M` in `LTop` from `(0, 1)` of `t₀` to `(0, 1)`
of `d.t'`. -/
private def spanPrismPhiEdge (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ) :
    Edge (lTopSqVertex t₀ 0 1) (lTopSqVertex d.t' 0 1) :=
  Edge.mk (SSet.yonedaEquiv φ)
    (by
      have h1 : (LTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv φ) =
          SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ τ) := by
        rw [Category.assoc, hτ₀, stdSimplex.yonedaEquiv_δ_comp]
      rw [h1, δ₁_comp_δ₀_eq, Category.assoc, hτ₂, stdSimplex.yonedaEquiv_δ_comp]
      exact (lTopSqVert t₀ 0).tgt_eq)
    (by
      have h0 : (LTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv φ) =
          SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ τ) := by
        rw [Category.assoc, hτ₀, stdSimplex.yonedaEquiv_δ_comp]
      have hb' : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ b') =
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (vert 0 ≫ d.t')) :=
        congrArg (fun g ↦ SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g)) d.vert0_eq.symm
      rw [h0, δ₀_comp_δ₀_eq, Category.assoc, hτ₁, hb', stdSimplex.yonedaEquiv_δ_comp]
      exact (lTopSqVert d.t' 0).tgt_eq)

/-- When `φ` is an equivalence edge in `LTop`, `edgeInverseImage (spanPrismPhiEdge ...)` is a
categorical equivalence of ∞-topoi. -/
private theorem categoricalEquivalences_spanPrismPhiEdge
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (hφ : IsEquivalenceEdge φ) :
    categoricalEquivalences (edgeInverseImage (spanPrismPhiEdge d hτ₂ hτ₀)) := by
  have key : ∀ {x y x' y' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e₁ : Edge x y) (e₂ : Edge x' y'),
      e₁.edge = e₂.edge → IsIso (homMk e₁) → IsIso (homMk e₂) := by
    rintro x y x' y' ⟨e₁, rfl, rfl⟩ ⟨e₂, rfl, rfl⟩ rfl h; exact h
  exact (HigherToposTheory.isIso_homMk_LTop_iff (spanPrismPhiEdge d hτ₂ hτ₀)).1
    (key (Edge.mk' (SSet.yonedaEquiv φ)) (spanPrismPhiEdge d hτ₂ hτ₀) rfl hφ)

/-- Left vertical edge `vert 0 ≫ d.t' = b'` of `d.t'`, typed from `(0, 0)` of `t₀` to `(0, 1)` of
`d.t'`. -/
private def spanPrismVert0'Edge (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    Edge (lTopSqVertex t₀ 0 0) (lTopSqVertex d.t' 0 1) :=
  (lTopSqVert d.t' 0).ofEq (spanPrism_vertex00_eq d) rfl

/-- Bottom horizontal edge `horiz 1 ≫ d.t'` of `d.t'`, typed from `(0, 1)` of `d.t'` to `(1, 1)`
of `t₀`. -/
private def spanPrismHoriz1'Edge (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    Edge (lTopSqVertex d.t' 0 1) (lTopSqVertex t₀ 1 1) :=
  (lTopSqHoriz d.t' 1).ofEq rfl (spanPrism_vertex11_eq d)

/-- Diagonal edge `squareDiagHom ≫ d.t'` of `d.t'`, typed from `(0, 0)` of `t₀` to `(1, 1)` of
`t₀`. -/
private def spanPrismDiag'Edge (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    Edge (lTopSqVertex t₀ 0 0) (lTopSqVertex t₀ 1 1) :=
  (lTopSqDiag d.t').ofEq (spanPrism_vertex00_eq d) (spanPrism_vertex11_eq d)

/-- The specified triangle `τ` (`b₀ ≫ φ ≃ b'`), retaining its exact 2-simplex `SSet.yonedaEquiv τ`. -/
private def spanPrismSourceTauComp (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ) :
    Edge.CompStruct (lTopSqVert t₀ 0) (spanPrismPhiEdge d hτ₂ hτ₀) (spanPrismVert0'Edge d) :=
  readTriangle τ
    (congrArg SSet.yonedaEquiv hτ₂.symm)
    (congrArg SSet.yonedaEquiv hτ₀.symm)
    (congrArg SSet.yonedaEquiv (d.vert0_eq.trans hτ₁.symm))

/-- The specified target triangle `d.prism ≫ arrowEndpoint LTop 1` (`φ ≫ k' ≃ k₀`), conjugating
the bottom horizontal edge by `φ` and retaining its exact 2-simplex. -/
private def spanPrismTargetComp (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ) :
    Edge.CompStruct (spanPrismPhiEdge d hτ₂ hτ₀) (spanPrismHoriz1'Edge d) (lTopSqHoriz t₀ 1) :=
  readTriangle (d.prism ≫ arrowEndpoint (LTop.{u} : SSet.{u + 2}) 1)
    (congrArg SSet.yonedaEquiv d.right_δ₂.symm)
    (congrArg SSet.yonedaEquiv d.right_δ₀.symm)
    (congrArg SSet.yonedaEquiv d.right_δ₁.symm)

/-- Lower triangle `squareDown ≫ d.t'` of `d.t'`, typed at the shared corners `(0, 0)` and `(1, 1)`
of `t₀` and retaining `(lTopSqDownComp d.t').simplex`. -/
private def spanPrismDown'Comp (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    Edge.CompStruct (spanPrismVert0'Edge d) (spanPrismHoriz1'Edge d) (spanPrismDiag'Edge d) :=
  readTriangle (squareDown ≫ d.t')
    (congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ d.t')) squareTriangle_faces.2.2.2.1.symm)
    (congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ d.t')) squareTriangle_faces.2.2.2.2.1.symm)
    (congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ d.t')) squareTriangle_faces.2.2.2.2.2.symm)

/-- Upper triangle `squareAcross ≫ d.t'` of `d.t'`, typed at the shared edges `lTopSqHoriz t₀ 0`
and `lTopSqVert t₀ 1` and retaining `(lTopSqAcrossComp d.t').simplex`. -/
private def spanPrismAcross'Comp (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    Edge.CompStruct (lTopSqHoriz t₀ 0) (lTopSqVert t₀ 1) (spanPrismDiag'Edge d) :=
  readTriangle (squareAcross ≫ d.t')
    (by rw [← Category.assoc, squareTriangle_faces.1, d.horiz0_eq]; rfl)
    (by rw [← Category.assoc, squareTriangle_faces.2.1, d.vert1_eq]; rfl)
    (by rw [← Category.assoc, squareTriangle_faces.2.2.1]; rfl)

/-- First shared interior diagonal face `prismDiag₁ ≫ spanPrism d` (`δ₂ S₀ = δ₂ S₁`). -/
private def spanPrismDiag₁Comp (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    Edge.CompStruct (Edge.id (lTopSqVertex t₀ 0 0)) (spanPrismDiag'Edge d) (lTopSqDiag t₀) :=
  readTriangle (prismDiag₁ ≫ spanPrism d)
    (by
      rw [← Category.assoc, prismDiag₁_edges.1, Category.assoc, spanPrism_end₀]
      exact (degenerateLeftComp (lTopSqHoriz t₀ 0) (horiz 0 ≫ t₀) rfl).d₂.symm.trans
        (stdSimplex.yonedaEquiv_δ_comp (stdSimplex.σ (0 : Fin 2) ≫ (horiz 0 ≫ t₀)) 2).symm)
    (by rw [← Category.assoc, prismDiag₁_edges.2.1, Category.assoc, spanPrism_face₀]; rfl)
    (by rw [← Category.assoc, prismDiag₁_edges.2.2, Category.assoc, spanPrism_face₁]; rfl)

/-- Second shared interior diagonal face `prismDiag₂ ≫ spanPrism d` (`δ₁ S₁ = δ₁ S₂`). -/
private def spanPrismDiag₂Comp (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    Edge.CompStruct (spanPrismVert0'Edge d) (spanPrismHoriz1'Edge d) (lTopSqDiag t₀) :=
  readTriangle (prismDiag₂ ≫ spanPrism d)
    (by
      rw [← Category.assoc, prismDiag₂_edges.1, Category.assoc, squareDiagHom_spanPrism_face₂]
      exact congrArg SSet.yonedaEquiv d.vert0_eq)
    (by rw [← Category.assoc, prismDiag₂_edges.2.1, Category.assoc, spanPrism_face₀]; rfl)
    (by rw [← Category.assoc, prismDiag₂_edges.2.2, Category.assoc, spanPrism_face₁]; rfl)

/-- Exact functor-isomorphism coherence equation for `d : SquareTransportData t₀ τ hτ₁`, derived
from the three 3-simplices of `Δ[2] ⊗ Δ[1]` via `TetrahedronIso.tetrahedronIso_of_map` and the
two `σ₀`-degenerate triangles via `coherentNerveTrianglePath_degenerate`. -/
private theorem spanPrism_coherence_iso (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ) :
    (legIso (spanPrismDiag₂Comp d) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm =
      legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm) ∧
    (Functor.associator
        (mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0)))
        (mapHomotopyCategory (edgeInverseImage (spanPrismPhiEdge d hτ₂ hτ₀)))
        (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))) ≪≫
      Functor.isoWhiskerLeft
        (mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0)))
        (legIso (spanPrismTargetComp d hτ₂ hτ₀)) ≪≫
      (legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm) =
    Functor.isoWhiskerRight
        (legIso (spanPrismSourceTauComp d hτ₂ hτ₀))
        (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))) ≪≫
      (legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm)) := by
  let cDegA := degenerateLeftComp (lTopSqHoriz t₀ 0) (horiz 0 ≫ t₀) rfl
  let cDegB := degenerateLeftComp (spanPrismVert0'Edge d) b'
    (congrArg SSet.yonedaEquiv d.vert0_eq)
  have hS₀ := tetrahedronIso_of_map
    (spanPrismAcross'Comp d) (lTopSqAcrossComp t₀) (spanPrismDiag₁Comp d) cDegA
    (prismTetra 0 ≫ spanPrism d)
    (by rw [← Category.assoc, prismTetra₀_faces.1, Category.assoc, spanPrism_face₀]; rfl)
    (by rw [← Category.assoc, prismTetra₀_faces.2.1, Category.assoc, spanPrism_face₁]; rfl)
    (by rw [← Category.assoc, prismTetra₀_faces.2.2.1]; rfl)
    (by rw [← Category.assoc, prismTetra₀_faces.2.2.2, spanPrism_end₀]; rfl)
  have hS₁ := tetrahedronIso_of_map
    (spanPrismDown'Comp d) (spanPrismDiag₂Comp d) (spanPrismDiag₁Comp d) cDegB
    (prismTetra 1 ≫ spanPrism d)
    (by rw [← Category.assoc, prismTetra₁_faces.1, Category.assoc, spanPrism_face₀]; rfl)
    (by rw [← Category.assoc, prismTetra₁_faces.2.1]; rfl)
    (by rw [← Category.assoc, prismTetra₁_faces.2.2.1]; rfl)
    (by rw [← Category.assoc, prismTetra₁_faces.2.2.2, Category.assoc,
      squareAcross_spanPrism_face₂]; rfl)
  have hS₂ := tetrahedronIso_of_map
    (spanPrismTargetComp d hτ₂ hτ₀) (spanPrismDiag₂Comp d) (lTopSqDownComp t₀)
    (spanPrismSourceTauComp d hτ₂ hτ₀)
    (prismTetra 2 ≫ spanPrism d)
    (by rw [← Category.assoc, prismTetra₂_faces.1, spanPrism_end₁]; rfl)
    (by rw [← Category.assoc, prismTetra₂_faces.2.1]; rfl)
    (by rw [← Category.assoc, prismTetra₂_faces.2.2.1, Category.assoc, spanPrism_face₁]; rfl)
    (by rw [← Category.assoc, prismTetra₂_faces.2.2.2, Category.assoc,
      squareDown_spanPrism_face₂]; rfl)
  simp only [triangleIso_eq_legIso] at hS₀ hS₁ hS₂
  exact combine_three_tetrahedra_isos
    (mapHomotopyCategory_edgeInverseImage_id (lTopSqVertex t₀ 0 0))
    (legIso (spanPrismAcross'Comp d))
    (legIso (lTopSqAcrossComp t₀))
    (legIso (spanPrismDown'Comp d))
    (legIso (lTopSqDownComp t₀))
    (legIso (spanPrismDiag₁Comp d))
    (legIso (spanPrismDiag₂Comp d))
    (legIso cDegA) (legIso_of_σ₀ cDegA (horiz 0 ≫ t₀) rfl)
    (legIso cDegB) (legIso_of_σ₀ cDegB b' rfl)
    (legIso (spanPrismTargetComp d hτ₂ hτ₀))
    (legIso (spanPrismSourceTauComp d hτ₂ hτ₀))
    hS₀ hS₁ hS₂

/-- Pointwise coherence extracted from `d.prism`, conjugating the bottom horizontal edge by `φ` via
`τ` and `d.prism ≫ arrowEndpoint LTop 1`. -/
private theorem spanPrism_coherence_app (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (x : (vCarrier (lTopSqVertex t₀ 0 0)).HomotopyCategory) :
    (legIso (spanPrismTargetComp d hτ₂ hτ₀)).hom.app
        ((mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0))).obj x) ≫
      (legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm).hom.app x =
    (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))).map
        ((legIso (spanPrismSourceTauComp d hτ₂ hτ₀)).hom.app x) ≫
      (legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm).hom.app x := by
  have hx := NatTrans.congr_app (congrArg Iso.hom (spanPrism_coherence_iso d hτ₂ hτ₀).2) x
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app] using hx

private theorem lTopSqHoriz0_edge_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (lTopSqHoriz t₀ 0).edge = (lTopSqHoriz d.t' 0).edge :=
  congrArg SSet.yonedaEquiv d.horiz0_eq.symm

private theorem lTopSqVert1_edge_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (lTopSqVert t₀ 1).edge = (lTopSqVert d.t' 1).edge :=
  congrArg SSet.yonedaEquiv d.vert1_eq.symm

private theorem spanPrismVert0'_edge_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (spanPrismVert0'Edge d).edge = (lTopSqVert d.t' 0).edge := rfl

private theorem spanPrismHoriz1'_edge_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (spanPrismHoriz1'Edge d).edge = (lTopSqHoriz d.t' 1).edge := rfl

private theorem spanPrismDown'_simplex_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (spanPrismDown'Comp d).simplex = (lTopSqDownComp d.t').simplex := rfl

private theorem spanPrismAcross'_simplex_eq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    (spanPrismAcross'Comp d).simplex = (lTopSqAcrossComp d.t').simplex := rfl

/-! ### Section 4: Direct relation with literal `lTopSqDownComp d.t'` and arbitrary `CompStruct`s -/

section CastComparison

private theorem edgeInverseImage_eq_of_edge_eq
    {a b a' b' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e₁ : Edge a b) (e₂ : Edge a' b') (ha : a = a') (hb : b = b') (he : e₁.edge = e₂.edge) :
    edgeInverseImage e₁ =
      eqToHom (congrArg vCarrier ha) ≫
        edgeInverseImage e₂ ≫
        eqToHom (congrArg vCarrier hb.symm) := by
  subst ha hb
  obtain rfl : e₁ = e₂ := Edge.ext he
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Exact functor equalities relating `spanPrismVert0'Edge`, `spanPrismHoriz1'Edge`,
`lTopSqHoriz t₀ 0`, and `lTopSqVert t₀ 1` to the literal square edges of `d.t'`. -/
private theorem spanPrism_edgeInverseImage_eqs (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    let eX := congrArg vCarrier (spanPrism_vertex00_eq d)
    let eY := congrArg vCarrier (spanPrism_vertex10_eq d)
    let eD := congrArg vCarrier (spanPrism_vertex11_eq d)
    edgeInverseImage (spanPrismVert0'Edge d) =
      eqToHom eX.symm ≫ edgeInverseImage (lTopSqVert d.t' 0) ∧
    edgeInverseImage (spanPrismHoriz1'Edge d) =
      edgeInverseImage (lTopSqHoriz d.t' 1) ≫ eqToHom eD ∧
    edgeInverseImage (lTopSqHoriz t₀ 0) =
      eqToHom eX.symm ≫ edgeInverseImage (lTopSqHoriz d.t' 0) ≫ eqToHom eY ∧
    edgeInverseImage (lTopSqVert t₀ 1) =
      eqToHom eY.symm ≫ edgeInverseImage (lTopSqVert d.t' 1) ≫ eqToHom eD := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact edgeInverseImage_eq_of_edge_eq (spanPrismVert0'Edge d) (lTopSqVert d.t' 0)
      (spanPrism_vertex00_eq d).symm rfl (spanPrismVert0'_edge_eq d) |> fun h ↦ by
      simpa only [eqToHom_refl, Category.comp_id] using h
  · exact edgeInverseImage_eq_of_edge_eq (spanPrismHoriz1'Edge d) (lTopSqHoriz d.t' 1)
      rfl (spanPrism_vertex11_eq d).symm (spanPrismHoriz1'_edge_eq d) |> fun h ↦ by
      simpa only [eqToHom_refl, Category.id_comp] using h
  · exact edgeInverseImage_eq_of_edge_eq (lTopSqHoriz t₀ 0) (lTopSqHoriz d.t' 0)
      (spanPrism_vertex00_eq d).symm (spanPrism_vertex10_eq d).symm (lTopSqHoriz0_edge_eq d)
  · exact edgeInverseImage_eq_of_edge_eq (lTopSqVert t₀ 1) (lTopSqVert d.t' 1)
      (spanPrism_vertex10_eq d).symm (spanPrism_vertex11_eq d).symm (lTopSqVert1_edge_eq d)

private theorem spanPrism_castPath_eq
    {v₀₀ v'₀₀ vₘ v'ₘ v₁₁ v'₁₁ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (hv₀₀ : v'₀₀ = v₀₀) (hvₘ : v'ₘ = vₘ) (hv₁₁ : v'₁₁ = v₁₁)
    (e₁ : Edge v₀₀ vₘ) (e₂ : Edge vₘ v₁₁)
    (e'₁ : Edge v'₀₀ v'ₘ) (e'₂ : Edge v'ₘ v'₁₁)
    (he₁ : e₁.edge = e'₁.edge) (he₂ : e₂.edge = e'₂.edge) :
    mapHomotopyCategory (edgeInverseImage e₁) ⋙ mapHomotopyCategory (edgeInverseImage e₂) =
      mapHomotopyCategory (eqToHom (congrArg vCarrier hv₀₀.symm)) ⋙
        (mapHomotopyCategory (edgeInverseImage e'₁) ⋙
          mapHomotopyCategory (edgeInverseImage e'₂)) ⋙
        mapHomotopyCategory (eqToHom (congrArg vCarrier hv₁₁)) := by
  subst hv₀₀ hvₘ hv₁₁
  obtain rfl : e₁ = e'₁ := Edge.ext he₁
  obtain rfl : e₂ = e'₂ := Edge.ext he₂
  have hid₀ : mapHomotopyCategory (𝟙 (vCarrier v'₀₀)) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)
  have hid₁ : mapHomotopyCategory (𝟙 (vCarrier v'₁₁)) = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)
  simp only [eqToHom_refl, hid₀, hid₁]
  rfl

private theorem legIso_comp_symm_cast_eq
    {v₀₀ v'₀₀ v₁₀ v'₁₀ v₀₁ v'₀₁ v₁₁ v'₁₁ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (hv₀₀ : v'₀₀ = v₀₀) (hv₁₀ : v'₁₀ = v₁₀) (hv₀₁ : v'₀₁ = v₀₁) (hv₁₁ : v'₁₁ = v₁₁)
    {ea : Edge v₀₀ v₁₀} {eb : Edge v₀₀ v₀₁} {er : Edge v₁₀ v₁₁} {ek : Edge v₀₁ v₁₁}
    {ed : Edge v₀₀ v₁₁}
    {ea' : Edge v'₀₀ v'₁₀} {eb' : Edge v'₀₀ v'₀₁} {er' : Edge v'₁₀ v'₁₁} {ek' : Edge v'₀₁ v'₁₁}
    {ed' : Edge v'₀₀ v'₁₁}
    (cDown : Edge.CompStruct eb ek ed) (cAcross : Edge.CompStruct ea er ed)
    (cDown' : Edge.CompStruct eb' ek' ed') (cAcross' : Edge.CompStruct ea' er' ed')
    (hea : ea.edge = ea'.edge) (heb : eb.edge = eb'.edge)
    (her : er.edge = er'.edge) (hek : ek.edge = ek'.edge)
    (hDown : cDown.simplex = cDown'.simplex) (hAcross : cAcross.simplex = cAcross'.simplex) :
    legIso cDown ≪≫ (legIso cAcross).symm =
      eqToIso (spanPrism_castPath_eq hv₀₀ hv₀₁ hv₁₁ eb ek eb' ek' heb hek) ≪≫
        Functor.isoWhiskerLeft (mapHomotopyCategory (eqToHom (congrArg vCarrier hv₀₀.symm)))
          (Functor.isoWhiskerRight (legIso cDown' ≪≫ (legIso cAcross').symm)
            (mapHomotopyCategory (eqToHom (congrArg vCarrier hv₁₁)))) ≪≫
        (eqToIso (spanPrism_castPath_eq hv₀₀ hv₁₀ hv₁₁ ea er ea' er' hea her)).symm := by
  subst hv₀₀ hv₁₀ hv₀₁ hv₁₁
  obtain rfl : ea = ea' := Edge.ext hea
  obtain rfl : eb = eb' := Edge.ext heb
  obtain rfl : er = er' := Edge.ext her
  obtain rfl : ek = ek' := Edge.ext hek
  have hed : ed.edge = ed'.edge := cDown.d₁.symm.trans ((congrArg _ hDown).trans cDown'.d₁)
  obtain rfl : ed = ed' := Edge.ext hed
  obtain rfl : cDown = cDown' := compStruct_eq_of_simplex_eq hDown
  obtain rfl : cAcross = cAcross' := compStruct_eq_of_simplex_eq hAcross
  exact iso_eq_eqToIso_whisker_of_eq_id
    (legIso cDown ≪≫ (legIso cAcross).symm)
    (by simp only [eqToHom_refl]; exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))
    (by simp only [eqToHom_refl]; exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))
    _ _

/-- Exact relation between `legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm`
and the literal `legIso (lTopSqDownComp d.t') ≪≫ (legIso (lTopSqAcrossComp d.t')).symm`. -/
private theorem spanPrism_down'_across'_eq_lTopSq (d : SquareTransportData t₀ (φ := φ) τ hτ₁) :
    legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm =
      eqToIso (spanPrism_castPath_eq (spanPrism_vertex00_eq d) rfl (spanPrism_vertex11_eq d)
          (spanPrismVert0'Edge d) (spanPrismHoriz1'Edge d)
          (lTopSqVert d.t' 0) (lTopSqHoriz d.t' 1)
          (spanPrismVert0'_edge_eq d) (spanPrismHoriz1'_edge_eq d)) ≪≫
        Functor.isoWhiskerLeft
          (mapHomotopyCategory (eqToHom (congrArg vCarrier (spanPrism_vertex00_eq d).symm)))
          (Functor.isoWhiskerRight
            (legIso (lTopSqDownComp d.t') ≪≫ (legIso (lTopSqAcrossComp d.t')).symm)
            (mapHomotopyCategory (eqToHom (congrArg vCarrier (spanPrism_vertex11_eq d))))) ≪≫
        (eqToIso (spanPrism_castPath_eq (spanPrism_vertex00_eq d) (spanPrism_vertex10_eq d)
          (spanPrism_vertex11_eq d) (lTopSqHoriz t₀ 0) (lTopSqVert t₀ 1)
          (lTopSqHoriz d.t' 0) (lTopSqVert d.t' 1)
          (lTopSqHoriz0_edge_eq d) (lTopSqVert1_edge_eq d))).symm :=
  legIso_comp_symm_cast_eq
    (spanPrism_vertex00_eq d) (spanPrism_vertex10_eq d) rfl (spanPrism_vertex11_eq d)
    (spanPrismDown'Comp d) (spanPrismAcross'Comp d)
    (lTopSqDownComp d.t') (lTopSqAcrossComp d.t')
    (lTopSqHoriz0_edge_eq d) (spanPrismVert0'_edge_eq d)
    (lTopSqVert1_edge_eq d) (spanPrismHoriz1'_edge_eq d)
    (spanPrismDown'_simplex_eq d) (spanPrismAcross'_simplex_eq d)

/-- Direct functor-isomorphism coherence equation relating the two actual composites
`legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm` and
`legIso (lTopSqDownComp d.t') ≪≫ (legIso (lTopSqAcrossComp d.t')).symm`. -/
private theorem spanPrism_coherence_lTopSq_iso (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ) :
    Functor.associator
        (mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0)))
        (mapHomotopyCategory (edgeInverseImage (spanPrismPhiEdge d hτ₂ hτ₀)))
        (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))) ≪≫
      Functor.isoWhiskerLeft
        (mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0)))
        (legIso (spanPrismTargetComp d hτ₂ hτ₀)) ≪≫
      (legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm) =
    Functor.isoWhiskerRight
        (legIso (spanPrismSourceTauComp d hτ₂ hτ₀))
        (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))) ≪≫
      (eqToIso (spanPrism_castPath_eq (spanPrism_vertex00_eq d) rfl (spanPrism_vertex11_eq d)
          (spanPrismVert0'Edge d) (spanPrismHoriz1'Edge d)
          (lTopSqVert d.t' 0) (lTopSqHoriz d.t' 1)
          (spanPrismVert0'_edge_eq d) (spanPrismHoriz1'_edge_eq d)) ≪≫
        Functor.isoWhiskerLeft
          (mapHomotopyCategory (eqToHom (congrArg vCarrier (spanPrism_vertex00_eq d).symm)))
          (Functor.isoWhiskerRight
            (legIso (lTopSqDownComp d.t') ≪≫ (legIso (lTopSqAcrossComp d.t')).symm)
            (mapHomotopyCategory (eqToHom (congrArg vCarrier (spanPrism_vertex11_eq d))))) ≪≫
        (eqToIso (spanPrism_castPath_eq (spanPrism_vertex00_eq d) (spanPrism_vertex10_eq d)
          (spanPrism_vertex11_eq d) (lTopSqHoriz t₀ 0) (lTopSqVert t₀ 1)
          (lTopSqHoriz d.t' 0) (lTopSqVert d.t' 1)
          (lTopSqHoriz0_edge_eq d) (lTopSqVert1_edge_eq d))).symm) := by
  rw [← spanPrism_down'_across'_eq_lTopSq d]
  exact (spanPrism_coherence_iso d hτ₂ hτ₀).2

/-- Direct pointwise coherence relating the two actual composites
`legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm` and
`legIso (lTopSqDownComp d.t') ≪≫ (legIso (lTopSqAcrossComp d.t')).symm` at every object `x`. -/
private theorem spanPrism_coherence_lTopSq_app (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (x : (vCarrier (lTopSqVertex t₀ 0 0)).HomotopyCategory) :
    (legIso (spanPrismTargetComp d hτ₂ hτ₀)).hom.app
        ((mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0))).obj x) ≫
      (legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm).hom.app x =
    (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))).map
        ((legIso (spanPrismSourceTauComp d hτ₂ hτ₀)).hom.app x) ≫
      eqToHom (congrArg (fun F ↦ F.obj x) (spanPrism_castPath_eq (spanPrism_vertex00_eq d) rfl
        (spanPrism_vertex11_eq d) (spanPrismVert0'Edge d) (spanPrismHoriz1'Edge d)
        (lTopSqVert d.t' 0) (lTopSqHoriz d.t' 1)
        (spanPrismVert0'_edge_eq d) (spanPrismHoriz1'_edge_eq d))) ≫
      (mapHomotopyCategory (eqToHom (congrArg vCarrier (spanPrism_vertex11_eq d)))).map
        ((legIso (lTopSqDownComp d.t') ≪≫ (legIso (lTopSqAcrossComp d.t')).symm).hom.app
          ((mapHomotopyCategory
            (eqToHom (congrArg vCarrier (spanPrism_vertex00_eq d).symm))).obj x)) ≫
      eqToHom (congrArg (fun F ↦ F.obj x) (spanPrism_castPath_eq (spanPrism_vertex00_eq d)
        (spanPrism_vertex10_eq d) (spanPrism_vertex11_eq d)
        (lTopSqHoriz t₀ 0) (lTopSqVert t₀ 1) (lTopSqHoriz d.t' 0) (lTopSqVert d.t' 1)
        (lTopSqHoriz0_edge_eq d) (lTopSqVert1_edge_eq d)).symm) := by
  have hx := NatTrans.congr_app (congrArg Iso.hom (spanPrism_coherence_lTopSq_iso d hτ₂ hτ₀)) x
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Category.id_comp, Category.assoc, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, eqToIso.hom, eqToIso.inv,
    eqToHom_app] using hx

/-- Arbitrary `Edge.CompStruct` transport on `d.t'` (matching `ApexPaste.ApexPath.dst` from
`compareApexPaths` / `compareApexMate_lTopSquare`): any two triangles `cDown'` and `cAcross'`
realizing `squareDown ≫ d.t'` and `squareAcross ≫ d.t'` have vertices equal to those of `d.t'`
and comparison isomorphism canonically equal to
`legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm`. -/
private theorem spanPrism_down'_across'_eq_of_compStructs
    (d : SquareTransportData t₀ (φ := φ) τ hτ₁)
    {v'₀₀ v'₁₀ v'₀₁ v'₁₁ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {ea' : Edge v'₀₀ v'₁₀} {eb' : Edge v'₀₀ v'₀₁} {er' : Edge v'₁₀ v'₁₁}
    {ek' : Edge v'₀₁ v'₁₁} {ed' : Edge v'₀₀ v'₁₁}
    (cDown' : Edge.CompStruct eb' ek' ed')
    (cAcross' : Edge.CompStruct ea' er' ed')
    (hDown' : cDown'.simplex = SSet.yonedaEquiv (squareDown ≫ d.t'))
    (hAcross' : cAcross'.simplex = SSet.yonedaEquiv (squareAcross ≫ d.t')) :
    ∃ (hv₀₀ : v'₀₀ = lTopSqVertex t₀ 0 0) (hv₁₀ : v'₁₀ = lTopSqVertex t₀ 1 0)
      (hv₀₁ : v'₀₁ = lTopSqVertex d.t' 0 1) (hv₁₁ : v'₁₁ = lTopSqVertex t₀ 1 1)
      (hea : (lTopSqHoriz t₀ 0).edge = ea'.edge)
      (heb : (spanPrismVert0'Edge d).edge = eb'.edge)
      (her : (lTopSqVert t₀ 1).edge = er'.edge)
      (hek : (spanPrismHoriz1'Edge d).edge = ek'.edge),
      legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm =
        eqToIso (spanPrism_castPath_eq hv₀₀ hv₀₁ hv₁₁
            (spanPrismVert0'Edge d) (spanPrismHoriz1'Edge d) eb' ek' heb hek) ≪≫
          Functor.isoWhiskerLeft
            (mapHomotopyCategory (eqToHom (congrArg vCarrier hv₀₀.symm)))
            (Functor.isoWhiskerRight (legIso cDown' ≪≫ (legIso cAcross').symm)
              (mapHomotopyCategory (eqToHom (congrArg vCarrier hv₁₁)))) ≪≫
          (eqToIso (spanPrism_castPath_eq hv₀₀ hv₁₀ hv₁₁
            (lTopSqHoriz t₀ 0) (lTopSqVert t₀ 1) ea' er' hea her)).symm := by
  have heb_t' : (lTopSqVert d.t' 0).edge = eb'.edge := by
    rw [← cDown'.d₂, hDown', ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      squareTriangle_faces.2.2.2.1]
    rfl
  have hek_t' : (lTopSqHoriz d.t' 1).edge = ek'.edge := by
    rw [← cDown'.d₀, hDown', ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      squareTriangle_faces.2.2.2.2.1]
    rfl
  have hea_t' : (lTopSqHoriz d.t' 0).edge = ea'.edge := by
    rw [← cAcross'.d₂, hAcross', ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      squareTriangle_faces.1]
    rfl
  have her_t' : (lTopSqVert d.t' 1).edge = er'.edge := by
    rw [← cAcross'.d₀, hAcross', ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      squareTriangle_faces.2.1]
    rfl
  have hv₀₀ : v'₀₀ = lTopSqVertex t₀ 0 0 :=
    (eb'.src_eq.symm.trans ((congrArg ((LTop.{u} : SSet.{u + 2}).δ 1) heb_t'.symm).trans
      (lTopSqVert d.t' 0).src_eq)).trans (spanPrism_vertex00_eq d)
  have hv₁₀ : v'₁₀ = lTopSqVertex t₀ 1 0 :=
    (ea'.tgt_eq.symm.trans ((congrArg ((LTop.{u} : SSet.{u + 2}).δ 0) hea_t'.symm).trans
      (lTopSqHoriz d.t' 0).tgt_eq)).trans (spanPrism_vertex10_eq d)
  have hv₀₁ : v'₀₁ = lTopSqVertex d.t' 0 1 :=
    eb'.tgt_eq.symm.trans ((congrArg ((LTop.{u} : SSet.{u + 2}).δ 0) heb_t'.symm).trans
      (lTopSqVert d.t' 0).tgt_eq)
  have hv₁₁ : v'₁₁ = lTopSqVertex t₀ 1 1 :=
    (ek'.tgt_eq.symm.trans ((congrArg ((LTop.{u} : SSet.{u + 2}).δ 0) hek_t'.symm).trans
      (lTopSqHoriz d.t' 1).tgt_eq)).trans (spanPrism_vertex11_eq d)
  have hea : (lTopSqHoriz t₀ 0).edge = ea'.edge :=
    (lTopSqHoriz0_edge_eq d).trans hea_t'
  have heb : (spanPrismVert0'Edge d).edge = eb'.edge :=
    (spanPrismVert0'_edge_eq d).trans heb_t'
  have her : (lTopSqVert t₀ 1).edge = er'.edge :=
    (lTopSqVert1_edge_eq d).trans her_t'
  have hek : (spanPrismHoriz1'Edge d).edge = ek'.edge :=
    (spanPrismHoriz1'_edge_eq d).trans hek_t'
  refine ⟨hv₀₀, hv₁₀, hv₀₁, hv₁₁, hea, heb, her, hek, ?_⟩
  exact legIso_comp_symm_cast_eq hv₀₀ hv₁₀ hv₀₁ hv₁₁
    (spanPrismDown'Comp d) (spanPrismAcross'Comp d) cDown' cAcross'
    hea heb her hek hDown'.symm hAcross'.symm

end CastComparison

/-- Specialization of `spanPrism_coherence_iso`, `spanPrism_coherence_app`, and
`categoricalEquivalences_spanPrismPhiEdge` directly to `tr : EtaleSquareSpanTransport t₀`. -/
private theorem etaleSquareSpanTransport_prism_coherence
    (tr : EtaleSquareSpanTransport t₀) :
    let d := tr.sq
    let hτ₂ := tr.span.τ_δ₂
    let hτ₀ := tr.span.transport.τ_δ₀
    categoricalEquivalences (edgeInverseImage (spanPrismPhiEdge d hτ₂ hτ₀)) ∧
    (Functor.associator
        (mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0)))
        (mapHomotopyCategory (edgeInverseImage (spanPrismPhiEdge d hτ₂ hτ₀)))
        (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))) ≪≫
      Functor.isoWhiskerLeft
        (mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0)))
        (legIso (spanPrismTargetComp d hτ₂ hτ₀)) ≪≫
      (legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm) =
    Functor.isoWhiskerRight
        (legIso (spanPrismSourceTauComp d hτ₂ hτ₀))
        (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))) ≪≫
      (legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm)) ∧
    (∀ x : (vCarrier (lTopSqVertex t₀ 0 0)).HomotopyCategory,
      (legIso (spanPrismTargetComp d hτ₂ hτ₀)).hom.app
          ((mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0))).obj x) ≫
        (legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm).hom.app x =
      (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge d))).map
          ((legIso (spanPrismSourceTauComp d hτ₂ hτ₀)).hom.app x) ≫
        (legIso (spanPrismDown'Comp d) ≪≫ (legIso (spanPrismAcross'Comp d)).symm).hom.app x) :=
  ⟨categoricalEquivalences_spanPrismPhiEdge tr.sq tr.span.τ_δ₂ tr.span.transport.τ_δ₀
    tr.span.transport.hφ_equiv,
   (spanPrism_coherence_iso tr.sq tr.span.τ_δ₂ tr.span.transport.τ_δ₀).2,
   spanPrism_coherence_app tr.sq tr.span.τ_δ₂ tr.span.transport.τ_δ₀⟩

end LTopSpanPrism

/-! ### Section 5: Moving (nonconstant) witness in `LTop.{0}` -/

private theorem exists_nonEquivalence_lTopEt_edge :
    ∃ b : (Δ[1] : SSet.{2}) ⟶ (LTop.{0} : SSet.{2}),
      ¬ IsEquivalenceEdge b ∧
      SSet.yonedaEquiv b ∈ lTopEt.{0}.obj (op ⦋1⦌) := by
  have hX : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces.{0}
  have := hX.quasicategory_ambient
  let U : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace.{0}
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice U
  have := π.sourceTopos.quasicategory_ambient
  let bEdge : Edge (lTopVertex (.of hX)) (lTopVertex (.of π.sourceTopos)) :=
    lTopEdge (.of_geometricMorphism π)
  let b : (Δ[1] : SSet.{2}) ⟶ (LTop.{0} : SSet.{2}) := SSet.yonedaEquiv.symm bEdge.edge
  have hb_mem : SSet.yonedaEquiv b ∈ lTopEt.{0}.obj (op ⦋1⦌) := by
    rw [Equiv.apply_symm_apply]
    refine (edge_mem_lTopEt_iff bEdge).2 ?_
    refine (edgeInverseImage_eq_lTopEdgeFunctor_aux bEdge
      (fun {A B} F ↦ IsEtaleLeftGeometricMorphism.{0, 1} F)).2 ?_
    rw [lTopEdgeFunctor_lTopEdge]
    exact (isEtaleLeftGeometricMorphism_inverseImage_iff π).2
      ⟨SSet.const U, 𝟙 (sliceOver U), categoricalEquivalences.id_mem _,
        by rw [Category.comp_id]; exact hπ⟩
  have hb_not_equiv : ¬ IsEquivalenceEdge b := by
    intro hIso0
    have hIsoB : IsIso (homMk bEdge) := by
      have key : ∀ {x y x' y' : (LTop.{0} : SSet.{2}) _⦋0⦌} (e₁ : Edge x y) (e₂ : Edge x' y'),
          e₁.edge = e₂.edge → IsIso (homMk e₁) → IsIso (homMk e₂) := by
        rintro x y x' y' ⟨e₁, rfl, rfl⟩ ⟨e₂, rfl, rfl⟩ rfl h; exact h
      exact key _ bEdge (Equiv.apply_symm_apply _ _) hIso0
    have hπCat : categoricalEquivalences π.inverseImage := by
      have h1 := (HigherToposTheory.isIso_homMk_LTop_iff bEdge).1 hIsoB
      have h2 := (edgeInverseImage_eq_lTopEdgeFunctor_aux bEdge
        (fun {A B} F ↦ categoricalEquivalences F)).1 h1
      rwa [lTopEdgeFunctor_lTopEdge] at h2
    exact not_categoricalEquivalence_slice_empty π hπCat
  exact ⟨b, hb_not_equiv, hb_mem⟩

section MovingWitness

attribute [local irreducible] edgeInverseImage legIso

/-- Nonconstant square witness in `LTop.{0}` with non-identity étale vertical leg `vert 0 ≫ t₀`
(`horiz 0 ≫ t₀ ≠ vert 0 ≫ t₀`), verifying `etaleSquareSpanTransport_prism_coherence` and
`spanPrism_coherence_lTopSq_app`. -/
private theorem moving_spanPrism_witness :
    ∃ (t₀ : Sq.{2} ⟶ (LTop.{0} : SSet.{2})) (tr : EtaleSquareSpanTransport t₀),
      horiz 0 ≫ t₀ ≠ vert 0 ≫ t₀ ∧
      categoricalEquivalences
        (edgeInverseImage (spanPrismPhiEdge tr.sq tr.span.τ_δ₂ tr.span.transport.τ_δ₀)) ∧
      (∀ x : (vCarrier (lTopSqVertex t₀ 0 0)).HomotopyCategory,
        (legIso (spanPrismTargetComp tr.sq tr.span.τ_δ₂ tr.span.transport.τ_δ₀)).hom.app
            ((mapHomotopyCategory (edgeInverseImage (lTopSqVert t₀ 0))).obj x) ≫
          (legIso (lTopSqDownComp t₀) ≪≫ (legIso (lTopSqAcrossComp t₀)).symm).hom.app x =
        (mapHomotopyCategory (edgeInverseImage (spanPrismHoriz1'Edge tr.sq))).map
            ((legIso (spanPrismSourceTauComp tr.sq tr.span.τ_δ₂ tr.span.transport.τ_δ₀)).hom.app x) ≫
          (legIso (spanPrismDown'Comp tr.sq) ≪≫
            (legIso (spanPrismAcross'Comp tr.sq)).symm).hom.app x) := by
  obtain ⟨b, hb_not_equiv, hb_mem⟩ := exists_nonEquivalence_lTopEt_edge
  let t₀ : Sq.{2} ⟶ (LTop.{0} : SSet.{2}) := snd (Δ[1] : SSet.{2}) Δ[1] ≫ b
  have hvert0 : vert 0 ≫ t₀ = b := by
    change vert 0 ≫ snd Δ[1] Δ[1] ≫ b = b
    rw [← Category.assoc, vert, lift_snd, Category.id_comp]
  have hb_mem_t₀ : SSet.yonedaEquiv (vert 0 ≫ t₀) ∈ lTopEt.{0}.obj (op ⦋1⦌) := by
    rwa [hvert0]
  obtain ⟨tr⟩ := exists_etaleSquareSpanTransport t₀ hb_mem_t₀
  have hne : horiz 0 ≫ t₀ ≠ vert 0 ≫ t₀ := by
    intro h
    have hconst : horiz 0 ≫ t₀ =
        SSet.const (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      change horiz 0 ≫ snd Δ[1] Δ[1] ≫ b = _
      rw [← Category.assoc, horiz, lift_snd, SSet.const_comp]
    have hIso0 : IsEquivalenceEdge (horiz 0 ≫ t₀) := by
      change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (horiz 0 ≫ t₀))))
      rw [hconst]
      exact isIso_homMk_const_edge _
    rw [h, hvert0] at hIso0
    exact hb_not_equiv hIso0
  have hcoh := etaleSquareSpanTransport_prism_coherence tr
  exact ⟨t₀, tr, hne, hcoh.1, hcoh.2.2⟩

end MovingWitness

end
end HigherToposTheory.ShiftSection
