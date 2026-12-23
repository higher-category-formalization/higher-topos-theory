/-
The proofs of `hasLift_of_lastVertices_of_cells` and `hasLift_ihom_map_of_lastVertex` follow
`hasLift_of_firstVertices_of_cells` and `hasLift_productBoundary_of_firstVertex` in
LeanFormalizations/Quasicategories/ProductBoundaryFirstVertex.lean
at add9228c0df77a23adcc9653d123929c556bdde1, with last vertices in place of first vertices and a
bound on the dimension of the cells.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.TruncatedObjects

import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Functor.OfSequence
import all HigherToposTheory.Chapter2.InitialFinalObjects
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Diagrams of truncated objects

Let `K` be a simplicial set and `C` a quasicategory. We show that truncatedness of a diagram
`K ⟶ C` can be checked on its values, and that morphisms into a diagram of `0`-truncated objects
are the natural families of morphisms in the homotopy category of `C`. Truncated objects are
those of [HTT Definition 5.5.6.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=511). The
first statement is close to Proposition 5.5.6.5 there, which concerns limits of truncated objects,
but here nothing is assumed about limits in `C`, and `K` is any simplicial set in its universe. When
all objects of `C` are truncated, it is Corollary 2.3.4.20 there.

## Main results

- `isTruncatedObject_functionSpaceVertexEquiv`: a diagram `K ⟶ C` whose values are all
  `k`-truncated is a `k`-truncated object of `Fun(K, C)`.
- `exists_edge_functionSpace_of_natural`: let the values of `b : K ⟶ C` be `0`-truncated. A family
  of morphisms `a x ⟶ b x` in the homotopy category of `C`, natural for the edges of `K`, comes
  from a morphism `a ⟶ b` of `Fun(K, C)`.
- `homMk_eq_of_functionSpaceEdgeValue`: with `b` as above, two morphisms `a ⟶ b` of `Fun(K, C)`
  are equal in its homotopy category if their values at each vertex of `K` are equal in that of `C`.
  The converse `homMk_functionSpaceEdgeValue_eq` holds for all `b`.
- `functionSpaceEdgeValue_naturality`: the values of any morphism of diagrams are natural for the
  edges of `K`.
- `hasLift_ihom_map_of_lastVertex`: the lifting statement behind these results.

## The argument

By Lemma 5.5.6.3, an object `c` is `k`-truncated if and only if every boundary `∂Δ[n] ⟶ C` with
`n ≥ k + 3` and last vertex `c` extends to `Δ[n]`. A simplex of `K ⊗ Δ[n]` outside `K ⊗ ∂Δ[n]` has
dimension at least `n`, and its last vertex lies over the last vertex of `Δ[n]`. So a map
`K ⊗ ∂Δ[n] ⟶ C` extends one cell at a time if its values over the last vertex are truncated.

For morphisms we apply this to the unit `C ⟶ N(hC)` in place of `C ⟶ Δ[0]`. It lifts against
`∂Δ[n] ⟶ Δ[n]` for every `n ≥ 1` when the last vertex is `0`-truncated: for `n = 1` since each
morphism of `hC` comes from an edge, for `n = 2` since each commuting triangle of `hC` with given
edges comes from a triangle of `C`, and for `n ≥ 3` by truncatedness. So the lifting problems for
`Fun(K, C)` reduce to those for `Fun(K, N(hC))`, where a natural family of morphisms is a map
`K ⊗ Δ[1] ⟶ N(hC)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Cells

open SSet.relativeCellComplexOfMono

/-- Lifting along a monomorphism one missing cell at a time. All vertices of `L` are in `K`, the
missing cells have dimension at least `m + 1`, and the last vertex of each of them goes to a vertex
of `X` with the property `P`. If `p` lifts against `∂Δ[d + 1] ⟶ Δ[d + 1]` for `m ≤ d` whenever the
last vertex has `P`, then the square has a lift. -/
private theorem hasLift_of_lastVertices_of_cells
    {K L X S : SSet.{u}} {i : K ⟶ L} [Mono i] {p : X ⟶ S} {f : K ⟶ X} {g : L ⟶ S}
    (sq : CommSq f i p g) (P : X _⦋0⦌ → Prop) (m : ℕ)
    (onto : Function.Surjective (i.app (op ⦋0⦌)))
    (dims : ∀ d, Cell i (d + 1) → m ≤ d)
    (last : ∀ (d : ℕ) (c : Cell i (d + 1)), ∃ a : K _⦋0⦌,
      i.app (op ⦋0⦌) a = c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (d + 1))) ∧
        P (f.app (op ⦋0⦌) a))
    (fill : ∀ (d : ℕ), m ≤ d → ∀ {b : (∂Δ[d + 1] : SSet.{u}) ⟶ X} {v : (Δ[d + 1] : SSet.{u}) ⟶ S}
      (s : CommSq b (boundary (d + 1)).ι p v),
      P (b.app (op ⦋0⦌) (boundaryLastVertex d)) → s.HasLift) :
    sq.HasLift := by
  let cells := relativeCellComplexOfMono i
  let inc (d : ℕ) : (skeletonOfMono i d : SSet.{u}) ⟶ L := (skeletonOfMono i d).ι
  let old (d : ℕ) : K ⟶ (skeletonOfMono i d : SSet.{u}) :=
    Subcomplex.toRange i ≫ Subcomplex.homOfLE le_sup_left
  have old_inc (d : ℕ) : old d ≫ inc d = i := rfl
  -- `import all` brings in private declarations named `r`, so this name is qualified.
  let step (d : ℕ) := SSet.relativeCellComplexOfMono.r i d
  have old_step (d : ℕ) : old d ≫ step d = old (d + 1) := rfl
  let Stage (d : ℕ) :=
    { h : (skeletonOfMono i d : SSet.{u}) ⟶ X // h ≫ p = inc d ≫ g ∧ old d ≫ h = f }
  let isoBot : (skeletonOfMono i 0 : SSet.{u}) ≅ K := cells.isoBot
  have isoBot_inc : isoBot.inv ≫ inc 0 = i := cells.fac
  have old_zero : old 0 = isoBot.inv :=
    (cancel_mono (inc 0)).1 ((old_inc 0).trans isoBot_inc.symm)
  let start : Stage 0 := ⟨isoBot.hom ≫ f, by
    refine ⟨?_, by rw [old_zero, Iso.inv_hom_id_assoc]⟩
    rw [Category.assoc, sq.w, ← Iso.eq_inv_comp, ← Category.assoc, isoBot_inc]⟩
  have advance (d : ℕ) (prev : Stage d) : ∃ next : Stage (d + 1),
      step d ≫ next.val = prev.val := by
    have lifts (c : Cell i d) : ∃ h : (Δ[d] : SSet.{u}) ⟶ X,
        (boundary d).ι ≫ h = c.ιSigmaBoundary ≫ t i d ≫ prev.val ∧ h ≫ p = c.map ≫ g := by
      cases d with
      | zero => exact (c.notMem (onto c.simplex)).elim
      | succ n =>
        let β := c.ιSigmaBoundary ≫ t i (n + 1)
        have β_inc : β ≫ inc (n + 1) = (boundary (n + 1)).ι ≫ c.map := by
          dsimp only [β, inc]
          rw [Category.assoc, c.ι_t_ι_eq_ι_l_b_ι, c.ι_b_ι]
        let s : CommSq (β ≫ prev.val) (boundary (n + 1)).ι p (c.map ≫ g) := ⟨by
          rw [Category.assoc, prev.property.1, ← Category.assoc, β_inc, Category.assoc]⟩
        obtain ⟨a, ha, hP⟩ := last n c
        have hβ : β.app (op ⦋0⦌) (boundaryLastVertex n) = (old (n + 1)).app (op ⦋0⦌) a := by
          apply Subtype.ext
          change (β ≫ inc (n + 1)).app (op ⦋0⦌) (boundaryLastVertex n) =
            (old (n + 1) ≫ inc (n + 1)).app (op ⦋0⦌) a
          rw [old_inc, ha, β_inc]
          rfl
        have := fill n (dims n c) s (by
          change P (prev.val.app (op ⦋0⦌) (β.app (op ⦋0⦌) (boundaryLastVertex n)))
          rw [hβ]
          exact (ConcreteCategory.congr_hom (congr_app prev.property.2 (op ⦋0⦌)) a).symm ▸ hP)
        exact ⟨s.lift, s.fac_left, s.fac_right⟩
    choose cellLift hl hr using lifts
    have hw : t i d ≫ prev.val = l i d ≫ Sigma.desc cellLift := by
      ext c : 1
      rw [c.ι_l_assoc, Sigma.ι_comp_desc]
      exact (hl c).symm
    obtain ⟨next, hprev, hcell⟩ : ∃ next : (skeletonOfMono i (d + 1) : SSet.{u}) ⟶ X,
        step d ≫ next = prev.val ∧ b i d ≫ next = Sigma.desc cellLift :=
      ⟨(isPushout i d).desc _ _ hw, (isPushout i d).inl_desc _ _ _, (isPushout i d).inr_desc _ _ _⟩
    refine ⟨⟨next, (isPushout i d).hom_ext ?_ ?_, ?_⟩, hprev⟩
    · rw [← Category.assoc, hprev, prev.property.1]
      rfl
    · rw [← Category.assoc, hcell]
      ext c : 1
      rw [Sigma.ι_comp_desc_assoc, c.ι_b_ι_assoc]
      exact hr c
    · rw [← old_step, Category.assoc, hprev, prev.property.2]
  let build : ∀ d : ℕ, Stage d := Nat.rec start (fun d prev ↦ (advance d prev).choose)
  let c : Cocone cells.F := ⟨X, NatTrans.ofSequence (fun d ↦ (build d).val) fun d ↦
    (advance d (build d)).choose_spec.trans (Category.comp_id _).symm⟩
  have stage (d : ℕ) : inc d ≫ cells.isColimit.desc c = (build d).val := cells.isColimit.fac c d
  refine CommSq.HasLift.mk' ⟨cells.isColimit.desc c, ?_, cells.isColimit.hom_ext fun d ↦ ?_⟩
  · change old 0 ≫ inc 0 ≫ cells.isColimit.desc c = f
    rw [stage, (build 0).property.2]
  · change inc d ≫ cells.isColimit.desc c ≫ p = inc d ≫ g
    rw [← Category.assoc, stage]
    exact (build d).property.1

end Cells

/-- **Lifting for diagrams, one cell at a time.** Let `p : X ⟶ S` lift against
`∂Δ[d + 1] ⟶ Δ[d + 1]` for all `d ≥ m`, for squares whose last vertex goes to a vertex with the
property `P`. Then `Fun(K, X) ⟶ Fun(K, S)` lifts against `∂Δ[m + 1] ⟶ Δ[m + 1]` for squares whose
last vertex goes to a diagram with all values in `P`. -/
theorem hasLift_ihom_map_of_lastVertex {K X S : SSet.{u}} {p : X ⟶ S} (P : X _⦋0⦌ → Prop) (m : ℕ)
    (fill : ∀ (d : ℕ), m ≤ d → ∀ {b : (∂Δ[d + 1] : SSet.{u}) ⟶ X} {v : (Δ[d + 1] : SSet.{u}) ⟶ S}
      (s : CommSq b (boundary (d + 1)).ι p v),
      P (b.app (op ⦋0⦌) (boundaryLastVertex d)) → s.HasLift)
    {φ : (∂Δ[m + 1] : SSet.{u}) ⟶ (ihom K).obj X} {γ : (Δ[m + 1] : SSet.{u}) ⟶ (ihom K).obj S}
    (sq : CommSq φ (boundary (m + 1)).ι ((ihom K).map p) γ)
    (last : ∀ x : K _⦋0⦌,
      P ((evalAtVertex x X).app (op ⦋0⦌) (φ.app (op ⦋0⦌) (boundaryLastVertex m)))) :
    sq.HasLift := by
  let i := K ◁ (boundary.{u} (m + 1)).ι
  have : Mono i := inferInstanceAs (Mono ((tensorLeft K).map (boundary (m + 1)).ι))
  have hsq : CommSq (uncurry φ) i p (uncurry γ) :=
    ⟨by rw [← uncurry_natural_right, sq.w, uncurry_natural_left]⟩
  -- A simplex outside `K ⊗ ∂Δ[m + 1]` surjects onto `Δ[m + 1]`.
  have onto (d : ℕ) (c : SSet.relativeCellComplexOfMono.Cell i (d + 1)) :
      Function.Surjective (stdSimplex.asOrderHom c.simplex.2) := by
    by_contra h
    exact c.notMem ⟨(c.simplex.1, ⟨c.simplex.2, h⟩), rfl⟩
  have hlift : hsq.HasLift := by
    refine hasLift_of_lastVertices_of_cells hsq P m ?_ ?_ ?_ fill
    · rintro ⟨x, s⟩
      have hs : s ∈ (∂Δ[m + 1]).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (m + 1) (Nat.succ_pos m)]
        trivial
      exact ⟨(x, ⟨s, hs⟩), rfl⟩
    · intro d c
      have := Fintype.card_le_of_surjective _ (onto d c)
      simp only [Fintype.card_fin] at this
      omega
    · intro d c
      let x := K.map (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op c.simplex.1
      refine ⟨(x, boundaryLastVertex m), ?_, ?_⟩
      · change (x, stdSimplex.obj₀Equiv.symm (Fin.last (m + 1))) = _
        rw [show stdSimplex.obj₀Equiv.symm (Fin.last (d + 1)) = stdSimplex.objEquiv.symm
          (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))) from rfl,
          yonedaEquiv_symm_app_objEquiv_symm]
        refine Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ ?_)
        fin_cases j
        obtain ⟨k, hk⟩ := onto d c (Fin.last (m + 1))
        exact le_antisymm (hk ▸ stdSimplex.monotone_apply c.simplex.2 (Fin.le_last k))
          (Fin.le_last _)
      · have h := last x
        have he := ConcreteCategory.congr_hom (congr_app (comp_evalAtVertex x φ) (op ⦋0⦌))
          (boundaryLastVertex m)
        have hx : (SSet.const x : (∂Δ[m + 1] : SSet.{u}) ⟶ K).app (op ⦋0⦌)
            (boundaryLastVertex m) = x := by
          simp
        change P ((φ ≫ evalAtVertex x X).app (op ⦋0⦌) (boundaryLastVertex m)) at h
        rw [he] at h
        change P ((uncurry φ).app (op ⦋0⦌) ((SSet.const x : (∂Δ[m + 1] : SSet.{u}) ⟶ K).app
          (op ⦋0⦌) (boundaryLastVertex m), boundaryLastVertex m)) at h
        rwa [hx] at h
  refine CommSq.HasLift.mk' ⟨curry hsq.lift, ?_, ?_⟩
  · rw [← curry_natural_left, hsq.fac_left, curry_uncurry]
  · rw [← curry_natural_right, hsq.fac_right, curry_uncurry]

/-! ### Truncated diagrams -/

private theorem uncurry_functionSpaceVertex {K C : SSet.{u}} (g : K ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K C g)) = fst _ _ ≫ g := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [h, Category.id_comp] using uncurry_functionSpaceDiagramPoint g Δ[0]

private theorem eval_functionSpaceVertex {K C : SSet.{u}} (g : K ⟶ C) (x : K _⦋0⦌) :
    (evalAtVertex x C).app (op ⦋0⦌) (functionSpaceVertexEquiv K C g) = g.app (op ⦋0⦌) x := by
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv K C g),
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_functionSpaceVertex,
    CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]

/-- **Diagrams of truncated objects are truncated.** If all values of a diagram `g : K ⟶ C` in a
quasicategory `C` are `k`-truncated, then `g` is a `k`-truncated object of `Fun(K, C)`. -/
theorem isTruncatedObject_functionSpaceVertexEquiv {K C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    (g : K ⟶ C) (hg : ∀ x, IsTruncatedObject k (g.app (op ⦋0⦌) x)) :
    IsTruncatedObject k (functionSpaceVertexEquiv K C g) := by
  refine isTruncatedObject_iff_exists_boundary_extension.2 fun m hm φ hφ ↦ ?_
  have sq : CommSq φ (boundary (m + 1)).ι ((ihom K).map (terminal.from C))
      (curry (terminal.from _)) :=
    ⟨uncurry_injective (terminalIsTerminal.hom_ext _ _)⟩
  have : sq.HasLift := by
    refine hasLift_ihom_map_of_lastVertex (IsTruncatedObject k) m ?_ sq fun x ↦ ?_
    · intro d hd b v s hb
      obtain ⟨l, hl⟩ := isTruncatedObject_iff_exists_boundary_extension.1 hb d (by omega) b rfl
      exact CommSq.HasLift.mk' ⟨l, hl, terminalIsTerminal.hom_ext _ _⟩
    · rw [hφ, eval_functionSpaceVertex]
      exact hg x
  exact ⟨sq.lift, sq.fac_left⟩

/-! ### The unit `C ⟶ N(hC)` -/

/-- The unit of the nerve adjunction sends an edge to its class in the homotopy category. -/
private theorem unit_edge {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    (nerveAdjunction.unit.app C).app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (HomotopyCategory.homMk e) :=
  (nerveAdjunction_unit_edge _).trans (ComposableArrows.arrowEquiv.injective
    (Truncated.HomotopyCategory.congr_arrowMk_homMk (Edge.mk' e.edge).toTruncated
      e.toTruncated rfl))

private theorem homMk_eq_of_unit_eq {C : SSet.{u}} {x y : C _⦋0⦌} {e e' : Edge x y}
    (h : (nerveAdjunction.unit.app C).app (op ⦋1⦌) e.edge =
      (nerveAdjunction.unit.app C).app (op ⦋1⦌) e'.edge) :
    HomotopyCategory.homMk e = HomotopyCategory.homMk e' :=
  mk₁_injective (by rw [← unit_edge, h, unit_edge])

/-- For a quasicategory `C` the unit `C ⟶ N(hC)` lifts against `∂Δ[d + 1] ⟶ Δ[d + 1]` whenever the
last vertex goes to a `0`-truncated object. -/
private theorem hasLift_nerveUnit {C : SSet.{u}} [C.Quasicategory] (d : ℕ)
    {b : (∂Δ[d + 1] : SSet.{u}) ⟶ C} {v : (Δ[d + 1] : SSet.{u}) ⟶ nerve C.HomotopyCategory}
    (sq : CommSq b (boundary (d + 1)).ι (nerveAdjunction.unit.app C) v)
    (hb : IsTruncatedObject 0 (b.app (op ⦋0⦌) (boundaryLastVertex d))) : sq.HasLift := by
  let u : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
  have hsq : b ≫ u = (boundary (d + 1)).ι ≫ v := sq.w
  -- Simplices of a nerve of dimension at least two are determined by their boundaries.
  have key (n : ℕ) {b : (∂Δ[n + 2] : SSet.{u}) ⟶ C}
      {v : (Δ[n + 2] : SSet.{u}) ⟶ nerve C.HomotopyCategory}
      (sq : CommSq b (boundary (n + 2)).ι u v) {l : (Δ[n + 2] : SSet.{u}) ⟶ C}
      (hl : (boundary (n + 2)).ι ≫ l = b) : sq.HasLift :=
    CommSq.HasLift.mk' ⟨l, hl, eq_of_boundary_ι_comp_eq (by rw [← Category.assoc, hl, sq.w])⟩
  match d with
  | 0 =>
    obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv v)
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    have he : SSet.yonedaEquiv.symm e.edge ≫ u = v := by
      rw [SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_eq, hf]
      exact unit_edge e
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm e.edge, boundary.hom_ext fun i ↦ ?_, he⟩
    apply SSet.yonedaEquiv.injective
    apply (bijective_nerveAdjunction_unit_zero C).1
    change u.app _ _ = u.app _ _
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
      Category.assoc, he, hsq]
  | 1 =>
    let E (i : Fin 3) : C _⦋1⦌ := SSet.yonedaEquiv (boundary.ι i ≫ b)
    have face (i : Fin 3) (j : Fin 2) : C.δ j (E i) =
        b.app _ (SSet.yonedaEquiv (stdSimplex.δ j ≫ boundary.ι i)) :=
      (stdSimplex.yonedaEquiv_δ_comp _ j).symm.trans
        (by rw [← Category.assoc, SSet.yonedaEquiv_comp])
    have h₁ : C.δ 1 (E 0) = C.δ 0 (E 2) := by
      rw [face, face]
      exact congrArg _ (Subtype.ext (by decide))
    have h₀ : C.δ 1 (E 1) = C.δ 1 (E 2) := by
      rw [face, face]
      exact congrArg _ (Subtype.ext (by decide))
    have h₂ : C.δ 0 (E 1) = C.δ 0 (E 0) := by
      rw [face, face]
      exact congrArg _ (Subtype.ext (by decide))
    let e₀₁ : Edge (C.δ 1 (E 2)) (C.δ 0 (E 2)) := Edge.mk' _
    let e₁₂ : Edge (C.δ 0 (E 2)) (C.δ 0 (E 0)) := Edge.mk (E 0) h₁ rfl
    let e₀₂ : Edge (C.δ 1 (E 2)) (C.δ 0 (E 0)) := Edge.mk (E 1) h₀ h₂
    have hv (i : Fin 3) : (nerve C.HomotopyCategory).δ i (SSet.yonedaEquiv v) =
        u.app _ (E i) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hsq,
        boundary.ι_ι_assoc]
    -- The image triangle commutes, so the three edges bound a triangle of `C`.
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
      (HomotopyCategory.homMk e₀₁ ≫ HomotopyCategory.homMk e₁₂)
    obtain ⟨c⟩ := compStruct_of_homMk_comp_eq he.symm
    let T : Edge.CompStruct (e₀₁.map u) (e₁₂.map u) (e₀₂.map u) :=
      Edge.CompStruct.mk (SSet.yonedaEquiv v) (hv 2) (hv 0) (hv 1)
    have hu : u.app _ e.edge = u.app _ e₀₂.edge := congrArg Edge.edge (nerve.homEquiv.injective
      ((nerve.homEquiv_comp (c.map u)).symm.trans (nerve.homEquiv_comp T)))
    obtain ⟨c'⟩ := compStruct_of_homMk_comp_eq (he.symm.trans (homMk_eq_of_unit_eq hu))
    refine key 0 sq (l := SSet.yonedaEquiv.symm c'.simplex) (extension_of_δ _ fun i ↦ ?_)
    match i with
    | 0 => exact c'.d₀
    | 1 => exact c'.d₁
    | 2 => exact c'.d₂
  | d + 2 =>
    obtain ⟨l, hl⟩ :=
      isTruncatedObject_iff_exists_boundary_extension.1 hb (d + 2) (by push_cast; omega) b rfl
    exact key _ sq hl

/-! ### Cylinders in a nerve -/

/-- Two triangles in a nerve with the same first and last edges are equal. -/
private theorem nerve_two_ext {D : Type u} [Category.{u} D] {s s' : (nerve D) _⦋2⦌}
    (h₀ : (nerve D).δ 0 s = (nerve D).δ 0 s') (h₂ : (nerve D).δ 2 s = (nerve D).δ 2 s') :
    s = s' := by
  apply SSet.yonedaEquiv.symm.injective
  refine eq_of_horn_ι_comp_eq (k := 0) (i := 1) (by decide) (by decide) ?_
  refine horn.hom_ext' fun j hj ↦ ?_
  rw [horn.ι_ι_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm]
  match j with
  | 0 => rw [h₀]
  | 1 => exact (hj rfl).elim
  | 2 => rw [h₂]

/-- Maps into a nerve are determined by their values on edges. -/
private theorem nerve_hom_ext {X : SSet.{u}} {D : Type u} [Category.{u} D] {f g : X ⟶ nerve D}
    (h : ∀ s : X _⦋1⦌, f.app (op ⦋1⦌) s = g.app (op ⦋1⦌) s) : f = g := by
  have h₀ (x : X _⦋0⦌) : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x := by
    have := congrArg ((nerve D).δ 0) (h (X.σ 0 x))
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply] at this
    have hx : X.δ 0 (X.σ 0 x) = x := SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) x
    rwa [hx] at this
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply (StrictSegal.ofIsStrictSegal (nerve D)).spineInjective (n := n)
  apply SSet.Path.ext
  · funext i
    let c := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
    exact (NatTrans.naturality_apply f c x).symm.trans
      ((h₀ _).trans (NatTrans.naturality_apply g c x))
  · funext i
    let c := (SimplexCategory.mkOfSucc i).op
    exact (NatTrans.naturality_apply f c x).symm.trans
      ((h _).trans (NatTrans.naturality_apply g c x))

/-- On edges, a constant map takes the degenerate edge as its value. -/
private theorem const_app_one {X Y : SSet.{u}} (x : X _⦋0⦌) (τ : Y _⦋1⦌) :
    (SSet.const x : Y ⟶ X).app (op ⦋1⦌) τ = X.σ 0 x :=
  congrArg (fun c : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map c.op x) (Subsingleton.elim _ _)

/-- A cylinder `K ⊗ Δ[1] ⟶ N(D)` is determined by its two ends and its values on the vertices
of `K`. -/
private theorem nerve_cylinder_ext {K : SSet.{u}} {D : Type u} [Category.{u} D]
    {Ψ Ψ' : K ⊗ (Δ[1] : SSet.{u}) ⟶ nerve D}
    (ends : ∀ i : Fin 2, K ◁ stdSimplex.δ i ≫ Ψ = K ◁ stdSimplex.δ i ≫ Ψ')
    (values : ∀ x : K _⦋0⦌, lift (SSet.const x) (𝟙 _) ≫ Ψ = lift (SSet.const x) (𝟙 _) ≫ Ψ') :
    Ψ = Ψ' := by
  refine nerve_hom_ext fun ⟨s, τ⟩ ↦ ?_
  let ω : (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋2⦌ := (K.σ 1 s, (Δ[1] : SSet.{u}).σ 0 τ)
  have hω : (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).δ 1 ω = (s, τ) :=
    Prod.ext (SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) s)
      (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) τ)
  suffices h : Ψ.app _ ω = Ψ'.app _ ω by
    rw [← hω, SSet.δ_naturality_apply, SSet.δ_naturality_apply, h]
  apply nerve_two_ext
  · have h₀ : (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).δ 0 ω =
        (lift (SSet.const (K.δ 0 s)) (𝟙 (Δ[1] : SSet.{u}))).app _ τ := by
      refine Prod.ext ((SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (by decide) s).trans
        (const_app_one (Y := Δ[1]) _ τ).symm) (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) τ)
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, h₀]
    exact ConcreteCategory.congr_hom (congr_app (values _) _) τ
  · let pt : (K ⊗ (Δ[0] : SSet.{u}) : SSet.{u}) _⦋1⦌ :=
      (s, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))
    have h₂ : ∃ i : Fin 2, (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).δ 2 ω =
        (K ◁ stdSimplex.δ i).app _ pt := by
      have hs : K.δ 2 (K.σ 1 s) = s := SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) s
      match h : τ 0 with
      | 0 =>
        refine ⟨1, Prod.ext hs (stdSimplex.ext _ _ fun j ↦ ?_)⟩
        fin_cases j <;> exact h
      | 1 =>
        refine ⟨0, Prod.ext hs (stdSimplex.ext _ _ fun j ↦ ?_)⟩
        fin_cases j <;> exact h
    obtain ⟨i, hi⟩ := h₂
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hi]
    exact ConcreteCategory.congr_hom (congr_app (ends i) _) pt

/-! ### Morphisms into a truncated diagram -/

/-- The value at a vertex `x` of `K` of a morphism of diagrams `K ⟶ C`, as an edge of `C`. -/
def functionSpaceEdgeValue {K C : SSet.{u}} {a b : K ⟶ C}
    (h : Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b)) (x : K _⦋0⦌) :
    Edge (a.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) x) :=
  (h.map (evalAtVertex x C)).ofEq (eval_functionSpaceVertex a x) (eval_functionSpaceVertex b x)

/-- The value at `x` is the image under evaluation at `x`. -/
@[simp]
theorem functionSpaceEdgeValue_edge {K C : SSet.{u}} {a b : K ⟶ C}
    (h : Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b)) (x : K _⦋0⦌) :
    (functionSpaceEdgeValue h x).edge = (evalAtVertex x C).app (op ⦋1⦌) h.edge := by
  rfl

private theorem whiskerLeft_δ (K : SSet.{u}) :
    K ◁ stdSimplex.δ (1 : Fin 2) = fst K (Δ[0] : SSet.{u}) ≫ ι₀ ∧
      K ◁ stdSimplex.δ (0 : Fin 2) = fst K (Δ[0] : SSet.{u}) ≫ ι₁ := by
  have h (i j : Fin 2) (hij : (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm j)) : K ◁ stdSimplex.δ i =
        fst K (Δ[0] : SSet.{u}) ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [hij]
      simp [SSet.comp_const]
  exact ⟨h 1 0 stdSimplex.δ_one_eq_const, h 0 1 stdSimplex.δ_zero_eq_const⟩

/-- The cylinder in `N(hC)` of a natural transformation between the functors of `a` and `b`. -/
private def homotopyCategoryCylinder {K C : SSet.{u}} {a b : K ⟶ C}
    (τ : mapHomotopyCategory a ⟶ mapHomotopyCategory b) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ nerve C.HomotopyCategory :=
  nerveAdjunction.unit.app K ▷ _ ≫ nerveNatTransCylinder τ

private theorem homotopyCategoryCylinder_value {K C : SSet.{u}} {a b : K ⟶ C}
    (τ : mapHomotopyCategory a ⟶ mapHomotopyCategory b) (x : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ homotopyCategoryCylinder τ) =
      ComposableArrows.mk₁ (τ.app (HomotopyCategory.mk x)) := by
  let v : K ⟶ nerve K.HomotopyCategory := nerveAdjunction.unit.app K
  have hx : v.app (op ⦋0⦌) x = nerveEquiv.symm (HomotopyCategory.mk x) :=
    nerveEquiv.injective ((nerveAdjunction_unit_vertex x).trans (Equiv.apply_symm_apply _ _).symm)
  have hx' : v.app (op ⦋1⦌) ((SSet.const x : (Δ[1] : SSet.{u}) ⟶ K).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 _))) = ComposableArrows.mk₁ (𝟙 (HomotopyCategory.mk x)) := by
    rw [const_app_one, SSet.σ_naturality_apply, hx]
    exact nerve.σ_zero_nerveEquiv_symm _
  have h : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ homotopyCategoryCylinder τ) =
      (nerveNatTransCylinder τ).app (op ⦋1⦌) (v.app (op ⦋1⦌)
        ((SSet.const x : (Δ[1] : SSet.{u}) ⟶ K).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))),
          SSet.yonedaEquiv (𝟙 _)) := by
    rfl
  rw [h, hx', nerveNatTransCylinder_eq]
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (mapHomotopyCategory a).map (𝟙 (HomotopyCategory.mk x)) ≫ τ.app _ = 𝟙 _ ≫ τ.app _ ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Morphisms into a diagram of discrete objects, existence.** Let `a` and `b` be diagrams
`K ⟶ C` in a quasicategory and let the values of `b` be `0`-truncated. Let `t x : a x ⟶ b x` be
morphisms in the homotopy category of `C` such that the square of every edge of `K` commutes. Then
some morphism `a ⟶ b` of `Fun(K, C)` has the class `t x` at each vertex `x`. For the uniqueness of
its class see `homMk_eq_of_functionSpaceEdgeValue`. -/
theorem exists_edge_functionSpace_of_natural {K C : SSet.{u}} [C.Quasicategory] (a b : K ⟶ C)
    (hb : ∀ x, IsTruncatedObject 0 (b.app (op ⦋0⦌) x))
    (t : ∀ x : K _⦋0⦌, HomotopyCategory.mk (a.app (op ⦋0⦌) x) ⟶
      HomotopyCategory.mk (b.app (op ⦋0⦌) x))
    (ht : ∀ ⦃x y : K _⦋0⦌⦄ (e : Edge x y), HomotopyCategory.homMk (e.map a) ≫ t y =
      t x ≫ HomotopyCategory.homMk (e.map b)) :
    ∃ h : Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b),
      ∀ x, HomotopyCategory.homMk (functionSpaceEdgeValue h x) = t x := by
  let A := functionSpaceVertexEquiv K C a
  let B := functionSpaceVertexEquiv K C b
  let u : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
  let τ : mapHomotopyCategory a ⟶ mapHomotopyCategory b :=
    Truncated.HomotopyCategory.mkNatTrans (V := (truncation 2).obj K) (fun x ↦ t x)
      (fun _ _ e ↦ ht (Edge.ofTruncated e))
  let φ : (∂Δ[1] : SSet.{u}) ⟶ (ihom K).obj C := boundaryOneOfVertices A B
  have hφ (i : Fin 2) : boundary.ι i ≫ φ = SSet.yonedaEquiv.symm (if i = 0 then B else A) := by
    have := boundaryOneOfVertices_face (SSet.yonedaEquiv.symm A) (SSet.yonedaEquiv.symm B) i
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    rw [this]
    split_ifs <;> rfl
  have hB : φ.app (op ⦋0⦌) (boundaryLastVertex 0) = B := by
    have := congrArg SSet.yonedaEquiv (hφ 0)
    rw [SSet.yonedaEquiv_comp, ite_eq_left rfl, Equiv.apply_symm_apply] at this
    rw [← this]
    exact congrArg _ (Subtype.ext (by decide))
  have sq : CommSq φ (boundary 1).ι ((ihom K).map u) (curry (homotopyCategoryCylinder τ)) := by
    refine ⟨boundary.hom_ext fun i ↦ uncurry_injective ?_⟩
    rw [boundary.ι_ι_assoc, ← Category.assoc, hφ, uncurry_natural_right, uncurry_natural_left,
      uncurry_curry]
    have ha : a ≫ u = nerveAdjunction.unit.app K ≫ nerveMap (mapHomotopyCategory a) :=
      nerveAdjunction.unit.naturality a
    have hb : b ≫ u = nerveAdjunction.unit.app K ≫ nerveMap (mapHomotopyCategory b) :=
      nerveAdjunction.unit.naturality b
    match i with
    | 0 =>
      rw [ite_eq_left rfl, uncurry_functionSpaceVertex, Category.assoc, hb, (whiskerLeft_δ K).2,
        Category.assoc, homotopyCategoryCylinder, ← ι₁_nerveNatTransCylinder τ]
      rfl
    | 1 =>
      rw [ite_eq_right (by decide), uncurry_functionSpaceVertex, Category.assoc, ha,
        (whiskerLeft_δ K).1, Category.assoc, homotopyCategoryCylinder,
        ← ι₀_nerveNatTransCylinder τ]
      rfl
  have : sq.HasLift := hasLift_ihom_map_of_lastVertex (IsTruncatedObject 0) 0
    (fun d _ _ _ s hs ↦ hasLift_nerveUnit d s hs) sq fun x ↦ by
      rw [hB, eval_functionSpaceVertex]
      exact hb x
  have hl (i : Fin 2) : ((ihom K).obj C).δ i (SSet.yonedaEquiv sq.lift) =
      if i = 0 then B else A := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left, hφ,
      Equiv.apply_symm_apply]
  let h : Edge A B := Edge.mk (SSet.yonedaEquiv sq.lift) (hl 1) (hl 0)
  refine ⟨h, fun x ↦ mk₁_injective ?_⟩
  have hx : sq.lift ≫ evalAtVertex x C ≫ u =
      lift (SSet.const x) (𝟙 _) ≫ homotopyCategoryCylinder τ := by
    rw [← ihom_map_comp_evalAtVertex, sq.fac_right_assoc, comp_evalAtVertex, uncurry_curry]
  calc
    _ = u.app _ ((evalAtVertex x C).app _ (SSet.yonedaEquiv sq.lift)) := (unit_edge _).symm
    _ = SSet.yonedaEquiv (sq.lift ≫ evalAtVertex x C ≫ u) := by
      rw [SSet.yonedaEquiv_comp]
      rfl
    _ = _ := by
      rw [hx, homotopyCategoryCylinder_value]
      rfl

/-- **Morphisms into a diagram of discrete objects, uniqueness.** Let `h` and `h'` be morphisms
`a ⟶ b` of `Fun(K, C)`, where the values of `b` are `0`-truncated. If their values at each vertex
of `K` agree in the homotopy category of `C`, then `h` and `h'` agree in that of `Fun(K, C)`. -/
theorem homMk_eq_of_functionSpaceEdgeValue {K C : SSet.{u}} [C.Quasicategory] {a b : K ⟶ C}
    (hb : ∀ x, IsTruncatedObject 0 (b.app (op ⦋0⦌) x))
    {h h' : Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b)}
    (hh : ∀ x, HomotopyCategory.homMk (functionSpaceEdgeValue h x) =
      HomotopyCategory.homMk (functionSpaceEdgeValue h' x)) :
    HomotopyCategory.homMk h = HomotopyCategory.homMk h' := by
  let u : C ⟶ nerve C.HomotopyCategory := nerveAdjunction.unit.app C
  have hp : ((ihom K).map u).app _ h.edge = ((ihom K).map u).app _ h'.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
    apply uncurry_injective
    refine nerve_cylinder_ext (fun i ↦ ?_) fun x ↦ ?_
    · rw [← uncurry_natural_left, ← uncurry_natural_left, ← Category.assoc, ← Category.assoc,
        stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      match i with
      | 0 => rw [h.tgt_eq, h'.tgt_eq]
      | 1 => rw [h.src_eq, h'.src_eq]
    · rw [← comp_evalAtVertex, ← comp_evalAtVertex, Category.assoc, Category.assoc,
        ihom_map_comp_evalAtVertex, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      apply congrArg SSet.yonedaEquiv.symm
      exact (unit_edge (functionSpaceEdgeValue h x)).trans
        ((congrArg ComposableArrows.mk₁ (hh x)).trans
          (unit_edge (functionSpaceEdgeValue h' x)).symm)
  obtain ⟨T⟩ := exists_prescribedTriangleBoundary h (Edge.id _) h'
  have sq : CommSq T.map (boundary 2).ι ((ihom K).map u)
      (SSet.yonedaEquiv.symm ((Edge.CompStruct.compId h).map ((ihom K).map u)).simplex) := by
    refine ⟨boundary.hom_ext fun i ↦ ?_⟩
    rw [boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, ← Category.assoc]
    match i with
    | 0 => rw [T.last, SSet.yonedaEquiv_symm_comp, Edge.CompStruct.d₀]; rfl
    | 1 => rw [T.long, SSet.yonedaEquiv_symm_comp, Edge.CompStruct.d₁, ← hp]; rfl
    | 2 => rw [T.first, SSet.yonedaEquiv_symm_comp, Edge.CompStruct.d₂]; rfl
  have hlast : T.map.app (op ⦋0⦌) (boundaryLastVertex 1) = functionSpaceVertexEquiv K C b := by
    have := congrArg (((ihom K).obj C).δ 0) (congrArg SSet.yonedaEquiv T.last)
    rw [Equiv.apply_symm_apply, (Edge.id (functionSpaceVertexEquiv K C b)).tgt_eq,
      ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at this
    exact (congrArg _ (Subtype.ext (by decide))).trans this
  have : sq.HasLift := hasLift_ihom_map_of_lastVertex (IsTruncatedObject 0) 1
    (fun d _ _ _ s hs ↦ hasLift_nerveUnit d s hs) sq fun x ↦ by
      rw [hlast, eval_functionSpaceVertex]
      exact hb x
  have hl (i : Fin 3) : ((ihom K).obj C).δ i (SSet.yonedaEquiv sq.lift) =
      SSet.yonedaEquiv (boundary.ι i ≫ T.map) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left]
  have c : Edge.CompStruct h (Edge.id _) h' := Edge.CompStruct.mk (SSet.yonedaEquiv sq.lift)
    (by rw [hl, T.first, Equiv.apply_symm_apply]) (by rw [hl, T.last, Equiv.apply_symm_apply])
    (by rw [hl, T.long, Equiv.apply_symm_apply])
  rw [← HomotopyCategory.homMk_comp_homMk c, HomotopyCategory.homMk_id, Category.comp_id]

/-- Morphisms of `Fun(K, C)` with the same class have values with the same class. This is the
converse of `homMk_eq_of_functionSpaceEdgeValue` and needs no truncatedness. -/
theorem homMk_functionSpaceEdgeValue_eq {K C : SSet.{u}} {a b : K ⟶ C}
    {h h' : Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b)}
    (hh : HomotopyCategory.homMk h = HomotopyCategory.homMk h') (x : K _⦋0⦌) :
    HomotopyCategory.homMk (functionSpaceEdgeValue h x) =
      HomotopyCategory.homMk (functionSpaceEdgeValue h' x) := by
  have key {y z y' z' : C _⦋0⦌} {e e' : Edge y z} (hy : y = y') (hz : z = z')
      (he : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
      HomotopyCategory.homMk (e.ofEq hy hz) = HomotopyCategory.homMk (e'.ofEq hy hz) := by
    subst hy hz
    exact he
  exact key _ _ (congrArg (mapHomotopyCategory (evalAtVertex x C)).map hh)

/-- A map `K ⊗ Δ[1] ⟶ C` restricts to a commutative square in the homotopy category of `C` over
each edge of `K`. -/
private theorem homMk_comp_eq_of_cylinder {K C : SSet.{u}} {a b : K ⟶ C}
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (ha : K ◁ stdSimplex.δ 1 ≫ H = CartesianMonoidalCategory.fst _ _ ≫ a)
    (hb : K ◁ stdSimplex.δ 0 ≫ H = CartesianMonoidalCategory.fst _ _ ≫ b)
    {x y : K _⦋0⦌} (e : SSet.Edge x y)
    {vx : SSet.Edge (a.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) x)}
    {vy : SSet.Edge (a.app (op ⦋0⦌) y) (b.app (op ⦋0⦌) y)}
    (hx : H.app (op ⦋1⦌) (K.σ 0 x, SSet.yonedaEquiv (𝟙 _)) = vx.edge)
    (hy : H.app (op ⦋1⦌) (K.σ 0 y, SSet.yonedaEquiv (𝟙 _)) = vy.edge) :
    HomotopyCategory.homMk (e.map a) ≫ HomotopyCategory.homMk vy =
      HomotopyCategory.homMk vx ≫ HomotopyCategory.homMk (e.map b) := by
  let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have hend (i : Fin 2) (g : K ⟶ C)
      (hg : K ◁ stdSimplex.δ i ≫ H = CartesianMonoidalCategory.fst _ _ ≫ g) (s : K _⦋1⦌) :
      H.app (op ⦋1⦌) (s, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ i ι)) =
        g.app (op ⦋1⦌) s := by
    let pt : (K ⊗ (Δ[0] : SSet.{u}) : SSet.{u}) _⦋1⦌ :=
      (s, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))
    have hpt : ((s, (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ i ι)) :
        (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋1⦌) = (K ◁ stdSimplex.δ i).app (op ⦋1⦌) pt := by
      refine Prod.ext rfl (stdSimplex.ext _ _ fun j ↦ ?_)
      fin_cases i <;> fin_cases j <;> rfl
    exact (congrArg (H.app (op ⦋1⦌)) hpt).trans
      (ConcreteCategory.congr_hom (congr_app hg (op ⦋1⦌)) pt)
  let T₁ : (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋2⦌ := (K.σ 1 e.edge, (Δ[1] : SSet.{u}).σ 0 ι)
  let T₂ : (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋2⦌ := (K.σ 0 e.edge, (Δ[1] : SSet.{u}).σ 1 ι)
  have h₁₂ : C.δ 2 (H.app _ T₁) = (e.map a).edge :=
    (SSet.δ_naturality_apply H 2 T₁).symm.trans ((congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) e.edge)
      (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) ι))).trans
        (hend 1 a ha e.edge))
  have h₁₀ : C.δ 0 (H.app _ T₁) = vy.edge :=
    (SSet.δ_naturality_apply H 0 T₁).symm.trans ((congrArg (H.app _) (Prod.ext
      ((SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (by decide) e.edge).trans
        (congrArg (K.σ 0) e.tgt_eq))
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) ι))).trans hy)
  have h₂₂ : C.δ 2 (H.app _ T₂) = vx.edge :=
    (SSet.δ_naturality_apply H 2 T₂).symm.trans ((congrArg (H.app _) (Prod.ext
      ((SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) e.edge).trans
        (congrArg (K.σ 0) e.src_eq))
      (SSet.δ_comp_σ_succ_apply (i := (1 : Fin 2)) ι))).trans hx)
  have h₂₀ : C.δ 0 (H.app _ T₂) = (e.map b).edge :=
    (SSet.δ_naturality_apply H 0 T₂).symm.trans ((congrArg (H.app _) (Prod.ext
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) e.edge)
      (SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (by decide) ι))).trans
        (hend 0 b hb e.edge))
  have h₁ : C.δ 1 (H.app _ T₁) = C.δ 1 (H.app _ T₂) :=
    (SSet.δ_naturality_apply H 1 T₁).symm.trans ((congrArg (H.app _) (Prod.ext
      ((SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) e.edge).trans
        (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) e.edge).symm)
      ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) ι).trans
        (SSet.δ_comp_σ_self_apply (i := (1 : Fin 2)) ι).symm))).trans
          (SSet.δ_naturality_apply H 1 T₂))
  let d : SSet.Edge (a.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) y) :=
    Edge.mk (C.δ 1 (H.app _ T₁))
      ((SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) (H.app _ T₁)).trans
        ((congrArg (C.δ 1) h₁₂).trans (e.map a).src_eq))
      ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) (H.app _ T₁)).symm.trans
        ((congrArg (C.δ 0) h₁₀).trans vy.tgt_eq))
  exact (HomotopyCategory.homMk_comp_homMk (e₀₂ := d) (Edge.CompStruct.mk _ h₁₂ h₁₀ rfl)).trans
    (HomotopyCategory.homMk_comp_homMk (e₀₂ := d) (Edge.CompStruct.mk _ h₂₂ h₂₀ h₁.symm)).symm

/-- The values of a morphism of diagrams `a ⟶ b` are natural for the edges of the index. -/
theorem functionSpaceEdgeValue_naturality {K C : SSet.{u}} {a b : K ⟶ C}
    (h : SSet.Edge (functionSpaceVertexEquiv K C a) (functionSpaceVertexEquiv K C b))
    {x y : K _⦋0⦌} (e : SSet.Edge x y) :
    HomotopyCategory.homMk (e.map a) ≫ HomotopyCategory.homMk (functionSpaceEdgeValue h y) =
      HomotopyCategory.homMk (functionSpaceEdgeValue h x) ≫ HomotopyCategory.homMk (e.map b) := by
  have hend (i : Fin 2) (g : K ⟶ C) (hg : ((ihom K).obj C).δ i h.edge =
      functionSpaceVertexEquiv K C g) :
      K ◁ stdSimplex.δ i ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm h.edge) =
        CartesianMonoidalCategory.fst _ _ ≫ g := by
    rw [← MonoidalClosed.uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, hg,
      uncurry_functionSpaceVertex]
  have hval (z : K _⦋0⦌) : (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm h.edge)).app (op ⦋1⦌)
      (K.σ 0 z, SSet.yonedaEquiv (𝟙 _)) = (functionSpaceEdgeValue h z).edge := by
    have h₂ := congrArg SSet.yonedaEquiv
      (comp_evalAtVertex z (SSet.yonedaEquiv.symm h.edge))
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h₂
    have h₁ : ((K.σ 0 z, SSet.yonedaEquiv (𝟙 _)) : (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋1⦌) =
        SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 _)) :=
      Prod.ext (const_app_one (Y := Δ[1]) z (SSet.yonedaEquiv (𝟙 _))).symm rfl
    exact (congrArg _ h₁).trans h₂.symm
  exact homMk_comp_eq_of_cylinder _ (hend 1 a h.src_eq) (hend 0 b h.tgt_eq) e (hval x) (hval y)

end

end HigherToposTheory
