module

import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter2.PrismEdgeAndAttachment
import HigherToposTheory.Chapter3.MarkedPrismFiltration
import HigherToposTheory.Chapter3.RelativeMarkedPrism

/-!
# Moving witnesses and guards for `HigherToposTheory.Chapter2.PrismEdgeAndAttachment` (Hub #1848)

Exercises `HigherToposTheory.SimplicialPrisms`:

1. **Definitional (`rfl`) compatibility with existing Book definitions**:
   `initialVertexPrismEdge n = prismVerticalEdge n`,
   `finalVertexPrismEdge n = MarkedSSet.finalVertexPrismEdge n`, and
   `vertexPrismEdge x = MarkedSSet.vertexPrismEdge x`.
2. **Moving prism-edge witness (`δ₂ ▷ Δ[1]` on `finalVertexPrismEdge 1`)**:
   Composing `finalVertexPrismEdge 1 : Δ[1] ⟶ Δ[1] ⊗ Δ[1]` with
   `stdSimplex.δ (2 : Fin 3) ▷ Δ[1] : Δ[1] ⊗ Δ[1] ⟶ Δ[2] ⊗ Δ[1]` gives the middle
   vertical edge `vertexPrismEdge (stdSimplex.obj₀Equiv.symm 1)` with parameter projection
   `SSet.const (middle vertex 1)` and time projection `𝟙 Δ[1]`, equal to neither
   `initialVertexPrismEdge 2` nor `finalVertexPrismEdge 2`.
3. **Attachment pushout replays (Hub #1848 Item 1)**:
   - Simplex preimage attachment via `isPushout_attachOfPreimage` on `MarkedPrismFiltration`
     (`prismSimplex k` into `terminalPrismStage`).
   - Non-simplex monomorphism attachment via `isPushout_attachMono` on
     `δ₀ ▷ Δ[1] : Δ[1] ⊗ Δ[1] ⟶ Δ[2] ⊗ Δ[1]` attaching the prism over the 0-th face
     onto `(Λ²₀ × Δ¹) ∪ (Δ² × {0})` to obtain `(∂Δ² × Δ¹) ∪ (Δ² × {0})`.
4. **Sharp negative mono guard (`σ₀` vs `δ₀`)**:
   `stdSimplex.σ (0 : Fin 2) : Δ[2] ⟶ Δ[1]` is not a monomorphism (it equates
   `stdSimplex.δ (0 : Fin 3)` and `stdSimplex.δ (1 : Fin 3)`), whereas
   `stdSimplex.δ (0 : Fin 3) : Δ[1] ⟶ Δ[2]` is a monomorphism.

## Attribution

- Moving prism-edge witness, attachment replays, and `σ₀` non-mono guard follow `@Yonoha`'s
  verification notes in
  `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1848#issuecomment-7941020017`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.SimplicialPrisms
open scoped Simplicial

namespace HigherToposTheory.Examples.PrismEdgeAndAttachment

universe u

/-! ### 1. Definitional compatibility with existing Chapter 2 and Chapter 3 aliases -/

example (n : ℕ) :
    SimplicialPrisms.initialVertexPrismEdge.{u} n = HigherToposTheory.prismVerticalEdge.{u} n :=
  rfl

example (n : ℕ) :
    SimplicialPrisms.finalVertexPrismEdge.{u} n = MarkedSSet.finalVertexPrismEdge.{u} n :=
  rfl

example {K : SSet.{u}} (x : K _⦋0⦌) :
    SimplicialPrisms.vertexPrismEdge x = MarkedSSet.vertexPrismEdge x :=
  rfl

/-! ### 2. Moving prism-edge witness: middle vertex `1` of `Δ[2]`, neither endpoint alias -/

/-- Composing `finalVertexPrismEdge 1` with `δ₂ ▷ Δ[1]` yields the middle vertical edge
`{1} × Δ¹` of `Δ[2] × Δ[1]`, with parameter projection `const 1`, time projection `𝟙 Δ[1]`,
distinct from both `initialVertexPrismEdge 2` and `finalVertexPrismEdge 2`. -/
example :
    let e : (Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] :=
      finalVertexPrismEdge.{u} 1 ≫ stdSimplex.δ (2 : Fin 3) ▷ Δ[1]
    e = vertexPrismEdge (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) ∧
    e ≫ fst (Δ[2] : SSet.{u}) Δ[1] = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) ∧
    e ≫ snd (Δ[2] : SSet.{u}) Δ[1] = 𝟙 (Δ[1] : SSet.{u}) ∧
    e ≠ initialVertexPrismEdge.{u} 2 ∧
    e ≠ finalVertexPrismEdge.{u} 2 := by
  have he : finalVertexPrismEdge.{u} 1 ≫ stdSimplex.δ (2 : Fin 3) ▷ Δ[1] =
      vertexPrismEdge (stdSimplex.obj₀Equiv.symm (1 : Fin 3)) := by
    rw [finalVertexPrismEdge, vertexPrismEdge_comp_whiskerRight]
    rfl
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · rw [he, vertexPrismEdge_fst]
  · rw [he, vertexPrismEdge_snd]
  · intro h
    have hfst := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] ↦
      stdSimplex.obj₀Equiv ((k ≫ fst (Δ[2] : SSet.{u}) Δ[1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))) (he.symm.trans h)
    simp only [initialVertexPrismEdge, vertexPrismEdge_fst, SSet.const_app] at hfst
    exact absurd hfst (by decide)
  · intro h
    have hfst := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] ↦
      stdSimplex.obj₀Equiv ((k ≫ fst (Δ[2] : SSet.{u}) Δ[1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))) (he.symm.trans h)
    simp only [finalVertexPrismEdge, vertexPrismEdge_fst, SSet.const_app] at hfst
    exact absurd hfst (by decide)

/-! ### 3. Attachment pushout replays via `isPushout_attachOfPreimage` and `isPushout_attachMono` -/

/-- Replay of `MarkedPrismFiltration` simplex attachment via `isPushout_attachOfPreimage`. -/
example {m : ℕ} (k : Fin (m + 1)) :
    IsPushout (horn (m + 1) k.succ).ι
      ((terminalPrismStage m k.val).lift ((horn (m + 1) k.succ).ι ≫ prismSimplex k)
        (by
          rw [Subcomplex.range_comp, show Subcomplex.range (horn (m + 1) k.succ).ι =
            horn (m + 1) k.succ from Subfunctor.range_ι _, Subcomplex.image_le_iff,
            terminalPrismStage_preimage]))
      ((terminalPrismStage m (k.val + 1)).lift (prismSimplex k)
        (le_sup_right.trans_eq (terminalPrismStage_succ k)))
      (Subcomplex.homOfLE (le_sup_left.trans_eq (terminalPrismStage_succ k))) :=
  isPushout_attachOfPreimage (prismSimplex k) (terminalPrismStage_succ k)
    (terminalPrismStage_preimage k) _ _ _

/-- Replay of a non-simplex monomorphism attachment via `isPushout_attachMono`:
attaching `δ₀ ▷ Δ[1] : Δ[1] ⊗ Δ[1] ⟶ Δ[2] ⊗ Δ[1]` onto `(Λ²₀ × Δ¹) ∪ (Δ² × {0})` along
`initialPrism 1` yields `initialPrism 2 = (∂Δ² × Δ¹) ∪ (Δ² × {0})`. -/
example :
    let f : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] ⊗ Δ[1] :=
      stdSimplex.δ (0 : Fin 3) ▷ Δ[1]
    let A : (Δ[2] ⊗ Δ[1] : SSet.{u}).Subcomplex := (horn 2 0).unionProd initialEndpoint
    let B : (Δ[2] ⊗ Δ[1] : SSet.{u}).Subcomplex := initialPrism 2
    let C : (Δ[1] ⊗ Δ[1] : SSet.{u}).Subcomplex := initialPrism 1
    have hSup : Subcomplex.range f ⊔ A = B := by
      ext ⟨⟨d⟩⟩ y
      change y ∈ (Subcomplex.range f).obj _ ∨
          y ∈ ((horn 2 0).unionProd initialEndpoint).obj _ ↔
        y ∈ ((boundary 2).unionProd initialEndpoint).obj _
      constructor
      · rintro (⟨x, rfl⟩ | h)
        · exact (Subcomplex.mem_unionProd_iff _ _ _).2
            (Or.inr ((mem_boundary_iff_notMem_range _).2
              ⟨0, fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero (x.1 j) hj⟩))
        · rcases (Subcomplex.mem_unionProd_iff _ _ y).1 h with h | h
          · exact (Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl h)
          · obtain ⟨k, -, hk⟩ := (mem_horn_iff_notMem_range _ _).1 h
            exact (Subcomplex.mem_unionProd_iff _ _ y).2
              (Or.inr ((mem_boundary_iff_notMem_range _).2 ⟨k, hk⟩))
      · intro h
        rcases (Subcomplex.mem_unionProd_iff _ _ y).1 h with h | h
        · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ y).2 (Or.inl h))
        · obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range _).1 h
          by_cases hk₀ : k = 0
          · subst hk₀
            left
            let g : (Δ[1] : SSet.{u}) _⦋d⦌ :=
              stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.mk
                (fun j ↦ (y.1 j).pred (fun hj ↦ hk ⟨j, hj⟩))
                (fun _ _ hij ↦ by
                  change ((y.1 _).val - 1) ≤ ((y.1 _).val - 1)
                  exact Nat.sub_le_sub_right ((stdSimplex.objEquiv y.1).toOrderHom.monotone hij) 1)))
            refine ⟨(g, y.2), Prod.ext ?_ rfl⟩
            apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext
            apply OrderHom.ext
            funext j
            exact Fin.succ_pred (y.1 j) (fun hj ↦ hk ⟨j, hj⟩)
          · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ y).2
              (Or.inr ((mem_horn_iff_notMem_range _ _).2 ⟨k, hk₀, hk⟩)))
    have hInf : Subcomplex.range f ⊓ A = Subcomplex.range (C.ι ≫ f) := by
      ext ⟨⟨d⟩⟩ y
      change y ∈ (Subcomplex.range f).obj _ ∧
          y ∈ ((horn 2 0).unionProd initialEndpoint).obj _ ↔
        y ∈ (Subcomplex.range ((initialPrism 1).ι ≫ f)).obj _
      constructor
      · rintro ⟨⟨x, rfl⟩, hy⟩
        refine ⟨⟨x, ?_⟩, rfl⟩
        change x ∈ ((boundary 1).unionProd initialEndpoint).obj _
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with hy | hy
        · exact (Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inl hy)
        · obtain ⟨k, hk, hmiss⟩ := (mem_horn_iff_notMem_range _ _).1 hy
          obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
          exact (Subcomplex.mem_unionProd_iff _ _ x).2 (Or.inr ((mem_boundary_iff_notMem_range _).2
            ⟨k', fun ⟨j, hj⟩ ↦ hmiss ⟨j, congrArg Fin.succ hj⟩⟩))
      · rintro ⟨⟨x, hx⟩, rfl⟩
        refine ⟨⟨x, rfl⟩, ?_⟩
        change x ∈ ((boundary 1).unionProd initialEndpoint).obj _ at hx
        rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with hx | hx
        · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hx)
        · obtain ⟨k, hk⟩ := (mem_boundary_iff_notMem_range _).1 hx
          refine (Subcomplex.mem_unionProd_iff _ _ _).2
            (Or.inr ((mem_horn_iff_notMem_range _ _).2 ⟨k.succ, Fin.succ_ne_zero _, ?_⟩))
          rintro ⟨j, hj⟩
          exact hk ⟨j, Fin.succ_injective _ hj⟩
    IsPushout C.ι (A.lift (C.ι ≫ f) (hInf.symm.trans_le inf_le_right))
      (B.lift f (le_sup_left.trans_eq hSup))
      (Subcomplex.homOfLE (le_sup_right.trans_eq hSup)) := by
  intro f A B C hSup hInf
  have : Mono f := by
    refine (NatTrans.mono_iff_mono_app f).2 fun d ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext ?_ h2
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    exact Fin.succ_injective _ (congrArg (fun k ↦ (stdSimplex.objEquiv k) j) h1)
  exact isPushout_attachMono f hSup hInf
    (hInf.symm.trans_le inf_le_right)
    (le_sup_left.trans_eq hSup)
    (le_sup_right.trans_eq hSup)

/-! ### 4. Sharp negative mono guard (`σ₀` vs `δ₀`) -/

/-- `σ₀ : Δ[2] ⟶ Δ[1]` is not a monomorphism (it collapses the two distinct faces
`δ₀, δ₁ : Δ[1] ⟶ Δ[2]`), so `isPushout_attachMono`'s `[Mono f]` hypothesis cannot be
dropped; by contrast, `δ₀ : Δ[1] ⟶ Δ[2]` is a monomorphism. -/
example :
    ¬ Mono (stdSimplex.σ (0 : Fin 2) : (Δ[2] : SSet.{u}) ⟶ Δ[1]) ∧
    Mono (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
  refine ⟨fun hMono ↦ ?_, inferInstance⟩
  have hcomp : (stdSimplex.δ (0 : Fin 2).castSucc : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
        stdSimplex.σ (0 : Fin 2) =
      (stdSimplex.δ (0 : Fin 2).succ : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫
        stdSimplex.σ (0 : Fin 2) := by
    rw [stdSimplex.δ_comp_σ_self (i := (0 : Fin 2)), stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2))]
  have heq : (stdSimplex.δ (0 : Fin 2).castSucc : (Δ[1] : SSet.{u}) ⟶ Δ[2]) =
      stdSimplex.δ (0 : Fin 2).succ := (cancel_mono (stdSimplex.σ (0 : Fin 2))).1 hcomp
  have h0 := congrArg (fun k : (Δ[1] : SSet.{u}) ⟶ Δ[2] ↦
    stdSimplex.obj₀Equiv (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) heq
  exact absurd h0 (by decide)

end HigherToposTheory.Examples.PrismEdgeAndAttachment
