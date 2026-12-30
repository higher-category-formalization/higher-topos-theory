module

public import LeanFormalizations.Quasicategories.SubcomplexRangePushout
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Shared unmarked `SSet` prism-edge and monomorphism cell-attachment helpers (Hub #1848)

Provides plain-simplicial-set helpers placed low in Chapter 2 (with zero `MarkedSSet` imports
and zero reverse Chapter 2 → Chapter 3 dependencies) to consolidate the recurring unmarked
`SSet` constructions tracked in Hub #1848:

1. **Vertical prism edges (`HigherToposTheory.SimplicialPrisms`)**:
   - `vertexPrismEdge x : Δ[1] ⟶ K ⊗ Δ[1]` (`lift (SSet.const x) (𝟙 _)`),
     with projection lemmas `vertexPrismEdge_fst`, `vertexPrismEdge_snd`, and naturality
     `vertexPrismEdge_comp_whiskerRight`.
   - `initialVertexPrismEdge n` (`{0} × Δ¹ ⊆ Δⁿ × Δ¹`, definitionally equal by `rfl` to
     `HigherToposTheory.prismVerticalEdge n` in `Chapter2/CocartesianEdges.lean`) and
     `finalVertexPrismEdge n` (`{n} × Δ¹ ⊆ Δⁿ × Δ¹`, definitionally equal by `rfl` to
     `HigherToposTheory.MarkedSSet.finalVertexPrismEdge n` in `Chapter3/FinalVertexMarkedPrism.lean`).
   - `eq_const_of_comp_eq_const`: plain-`SSet` version of the monomorphism constancy lemma
     (previously scoped in `MarkedSSet`).
2. **General monomorphism / preimage cell-attachment pushouts (Hub #1848 Item 1)**:
   - `isPushout_attachMono`: delegates directly to `SSet.Subcomplex.isPushout_of_range_sup_inf`
     (`LeanFormalizations.Quasicategories.SubcomplexRangePushout`) to show that attaching any
     monomorphism `f : X ⟶ Y` (including non-simplex maps such as `prismFace`) along an
     intersection `Subcomplex.range f ⊓ A = range (C.ι ≫ f)` to produce
     `B = Subcomplex.range f ⊔ A` is a pushout with all four original legs.
   - `range_inf_eq_range_preimage_comp` and `isPushout_attachOfPreimage`: derives the
     intersection equation directly from `A.preimage f = C` and applies `isPushout_attachMono`
     (unifying the proof bodies of `LeftAnodynePrism.prismStage_isPushout`,
     `MarkedPrismFiltration.isPushout_attachSimplex`, and `CocartesianEdges.isPushout_prismFace`).

## Attribution

- Consolidation design, unmarked prism-edge factorization, and `isPushout_attachMono` /
  `isPushout_attachOfPreimage` architecture follow `@Yonoha`'s verification notes in
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1848#issuecomment-7941020017`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialPrisms

/-! ### Unmarked vertical prism edges -/

/-- The vertical edge `{x} × Δ¹` of the prism `K ⊗ Δ[1]` over a vertex `x` of `K`. -/
@[expose] def vertexPrismEdge {K : SSet.{u}} (x : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] :=
  lift (SSet.const x) (𝟙 _)

@[simp]
theorem vertexPrismEdge_fst {K : SSet.{u}} (x : K _⦋0⦌) :
    vertexPrismEdge x ≫ fst K (Δ[1] : SSet.{u}) = SSet.const x :=
  lift_fst _ _

@[simp]
theorem vertexPrismEdge_snd {K : SSet.{u}} (x : K _⦋0⦌) :
    vertexPrismEdge x ≫ snd K (Δ[1] : SSet.{u}) = 𝟙 _ :=
  lift_snd _ _

/-- Vertical prism edges are natural under `f ▷ Δ[1]`. -/
theorem vertexPrismEdge_comp_whiskerRight {K L : SSet.{u}} (x : K _⦋0⦌) (f : K ⟶ L) :
    vertexPrismEdge x ≫ f ▷ Δ[1] = vertexPrismEdge (f.app _ x) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, vertexPrismEdge, vertexPrismEdge, lift_fst_assoc,
      lift_fst, SSet.const_comp]
  · rw [Category.assoc, whiskerRight_snd, vertexPrismEdge_snd, vertexPrismEdge_snd]

/-- The initial vertical edge `{0} × Δ¹` of `Δⁿ × Δ¹`. Definitionally equal to
`HigherToposTheory.prismVerticalEdge n`. -/
@[expose] def initialVertexPrismEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
  vertexPrismEdge (stdSimplex.obj₀Equiv.symm 0)

/-- The final vertical edge `{n} × Δ¹` of `Δⁿ × Δ¹`. Definitionally equal to
`HigherToposTheory.MarkedSSet.finalVertexPrismEdge n`. -/
@[expose] def finalVertexPrismEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1] :=
  vertexPrismEdge (stdSimplex.obj₀Equiv.symm (Fin.last n))

/-- Plain-`SSet` constancy along a monomorphism: if `e ≫ i` is constant, then `e` is constant
at its target vertex. -/
theorem eq_const_of_comp_eq_const {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {e : (Δ[1] : SSet.{u}) ⟶ A} {b : B _⦋0⦌} (h : e ≫ i = SSet.const b) :
    e = SSet.const (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ e)) := by
  rw [← cancel_mono i, h, SSet.const_comp, ← SSet.yonedaEquiv_comp, Category.assoc, h,
    SSet.comp_const, SSet.yonedaEquiv_const]

/-! ### General monomorphism and preimage cell-attachment pushouts -/

/-- Attaching any monomorphism `f : X ⟶ Y` to a subcomplex `A` along a subcomplex `C ⊆ X`
whose image under `f` is `range f ⊓ A` produces a pushout square with the four original legs. -/
theorem isPushout_attachMono {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    {A B : Y.Subcomplex} {C : X.Subcomplex}
    (hSup : Subcomplex.range f ⊔ A = B)
    (hInf : Subcomplex.range f ⊓ A = Subcomplex.range (C.ι ≫ f))
    (h₁ : Subcomplex.range (C.ι ≫ f) ≤ A)
    (h₂ : Subcomplex.range f ≤ B)
    (h₃ : A ≤ B) :
    IsPushout C.ι (A.lift (C.ι ≫ f) h₁) (B.lift f h₂) (Subcomplex.homOfLE h₃) := by
  have hA : Subcomplex.range A.ι = A := Subfunctor.range_ι _
  have hSup' : Subcomplex.range f ⊔ Subcomplex.range A.ι = B := by rw [hA]; exact hSup
  have hInf' : Subcomplex.range f ⊓ Subcomplex.range A.ι = Subcomplex.range (C.ι ≫ f) := by
    rw [hA]; exact hInf
  have hp := Subcomplex.isPushout_of_range_sup_inf (f := C.ι) (g := A.lift (C.ι ≫ f) h₁)
    (a := f) (b := A.ι) ⟨(Subcomplex.lift_ι _ _).symm⟩ hSup' hInf'
  have hRight : B.lift A.ι (hSup' ▸ le_sup_right) = Subcomplex.homOfLE h₃ :=
    (cancel_mono B.ι).1 (Subcomplex.lift_ι _ _)
  rwa [hRight] at hp

/-- If `C = A.preimage f`, then `range f ⊓ A = range (C.ι ≫ f)`. -/
theorem range_inf_eq_range_preimage_comp {X Y : SSet.{u}} (f : X ⟶ Y)
    {A : Y.Subcomplex} {C : X.Subcomplex} (hPre : A.preimage f = C) :
    Subcomplex.range f ⊓ A = Subcomplex.range (C.ι ≫ f) := by
  rw [Subcomplex.range_comp, show Subcomplex.range C.ι = C from Subfunctor.range_ι _, ← hPre]
  ext d y
  change (∃ x, f.app d x = y) ∧ y ∈ A.obj d ↔
    ∃ x, x ∈ (A.preimage f).obj d ∧ f.app d x = y
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩

/-- Attaching any monomorphism `f : X ⟶ Y` to a subcomplex `A` along its preimage
`C = A.preimage f` gives a pushout square onto `B = A ⊔ range f`. -/
theorem isPushout_attachOfPreimage {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    {A B : Y.Subcomplex} {C : X.Subcomplex}
    (hSup : A ⊔ Subcomplex.range f = B)
    (hPre : A.preimage f = C)
    (h₁ : Subcomplex.range (C.ι ≫ f) ≤ A)
    (h₂ : Subcomplex.range f ≤ B)
    (h₃ : A ≤ B) :
    IsPushout C.ι (A.lift (C.ι ≫ f) h₁) (B.lift f h₂) (Subcomplex.homOfLE h₃) :=
  isPushout_attachMono f (by rw [sup_comm]; exact hSup) (range_inf_eq_range_preimage_comp f hPre)
    h₁ h₂ h₃

end HigherToposTheory.SimplicialPrisms
