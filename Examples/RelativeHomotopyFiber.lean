module

import HigherToposTheory.Chapter2.RelativeHomotopyFiber

/-!
# Examples: relative homotopy over a base (HTT §2.3.3)

Witnesses and controls for `HigherToposTheory.RelativeHomotopyFiber` (Hub #4944).

1. **Distinct fillers identified in the fiber, over an arbitrary base**
   (`coherentIso_fillers_ne`, `coherentIso_fillers_iso_in_relativeFiber`). For any simplicial
   set `S`, in particular one that is neither terminal nor a quasicategory, and any vertex
   `s` of `S`, the projection `S ⨯ J ⟶ S` from the product with the nerve `J` of the walking
   isomorphism is an inner fibration. The two vertices `(s, x₀)` and `(s, x₁)` over `s` are
   distinct, and their points in the fiber of the Leibniz cotensor are isomorphic.

2. **The base condition cannot be dropped** (`endpoints_not_homotopicRelOver`). Over the
   identity of `Δ[1]`, the two vertices are joined by an edge of the total space, but they are
   not homotopic relative to `∂Δ[0] = ∅` over `Δ[1]` for any choice of base map: both ends of
   a relative homotopy lie over the same map.
-/

open CategoryTheory Limits MonoidalCategory SSet SSet.HomotopyCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.RelativeHomotopyFiber

open HigherToposTheory.RelativeHomotopyFiber

noncomputable section

variable (S : SSet.{u})

/-- The inclusion of the fiber `J` of `S ⨯ J ⟶ S` over a vertex `s`. -/
private abbrev fiberInclusion (s : (Δ[0] : SSet.{u}) ⟶ S) : coherentIso.{u} ⟶ S ⨯ coherentIso.{u} :=
  prod.lift (stdSimplex.isTerminalObj₀.from _ ≫ s) (𝟙 _)

private theorem innerFibration_fst : InnerFibration (prod.fst : S ⨯ coherentIso.{u} ⟶ S) :=
  (innerFibration_iff _).2 (innerFibrations.of_isPullback
    (IsPullback.of_hasBinaryProduct' S coherentIso.{u}).flip
    ((innerFibration_iff (terminal.from coherentIso.{u})).1 inferInstance))

/-- The two vertices of `S ⨯ J` over a vertex `s` are distinct. -/
theorem coherentIso_fillers_ne (s : (Δ[0] : SSet.{u}) ⟶ S) :
    (SSet.const coherentIso.x₀ ≫ fiberInclusion S s : (Δ[0] : SSet.{u}) ⟶ _) ≠
      SSet.const coherentIso.x₁ ≫ fiberInclusion S s := by
  intro h
  have h' := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ prod.snd)) h
  simp only [Category.assoc, prod.lift_snd, Category.comp_id, SSet.yonedaEquiv_const] at h'
  exact coherentIso_x₀_ne_x₁ h'

/-- The two vertices of `S ⨯ J` over `s` are homotopic relative to `∂Δ[0]` over `S`. -/
theorem coherentIso_fillers_homotopicRelOver (s : (Δ[0] : SSet.{u}) ⟶ S) :
    IsHomotopicRelOver (prod.fst : S ⨯ coherentIso.{u} ⟶ S) (boundary 0).ι
      ((boundary 0).ι ≫ SSet.const coherentIso.x₀ ≫ fiberInclusion S s) s
      (SSet.const coherentIso.x₀ ≫ fiberInclusion S s)
      (SSet.const coherentIso.x₁ ≫ fiberInclusion S s) := by
  obtain ⟨F, h₀, h₁, -, -, hF⟩ := isHomotopicRelOver_coherentIso.{u}
  have w : fiberInclusion S s ≫ prod.fst = stdSimplex.isTerminalObj₀.from _ ≫ s :=
    prod.lift_fst _ _
  refine ⟨F ≫ fiberInclusion S s, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁],
    ?_, boundary_zero_tensor_hom_ext _ _, fun b ↦ ?_⟩
  · rw [Category.assoc, w, ← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [cylinderEdge_comp]
    exact IsFiberEquivalence.map w
      ((isFiberEquivalence_iff_of_isTerminal _ stdSimplex.isTerminalObj₀ _).2
        (hF b).nonempty_invStruct)

/-- Over an arbitrary base `S`, the points of the two distinct vertices `(s, x₀)` and
`(s, x₁)` are isomorphic in the homotopy category of the fiber of the Leibniz cotensor. -/
theorem coherentIso_fillers_iso_in_relativeFiber (s : (Δ[0] : SSet.{u}) ⟶ S) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv
        (relativePoint (boundary 0).ι (prod.fst : S ⨯ coherentIso.{u} ⟶ S)
          ((boundary 0).ι ≫ SSet.const coherentIso.x₀ ≫ fiberInclusion S s) s
          (SSet.const coherentIso.x₀ ≫ fiberInclusion S s) rfl
          (coherentIso_fillers_homotopicRelOver S s).fills.1.2)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv
        (relativePoint (boundary 0).ι (prod.fst : S ⨯ coherentIso.{u} ⟶ S)
          ((boundary 0).ι ≫ SSet.const coherentIso.x₀ ≫ fiberInclusion S s) s
          (SSet.const coherentIso.x₁ ≫ fiberInclusion S s)
          (coherentIso_fillers_homotopicRelOver S s).fills.2.1
          (coherentIso_fillers_homotopicRelOver S s).fills.2.2))) := by
  have := innerFibration_fst S
  exact (isHomotopicRelOver_iff_relativeFiber_iso _ _ _ _ _ _ _ _ _ _).1
    (coherentIso_fillers_homotopicRelOver S s)

/-- The two vertices of `Δ[1]` are not homotopic relative to the empty boundary over the
identity of `Δ[1]`, whatever the base map. -/
theorem endpoints_not_homotopicRelOver
    (u : (∂Δ[0] : SSet.{u}) ⟶ Δ[1]) (v : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :
    ¬ IsHomotopicRelOver (𝟙 (Δ[1] : SSet.{u})) (boundary 0).ι u v
      (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (0 : Fin 2)) := by
  intro h
  obtain ⟨⟨-, h₀⟩, -, h₁⟩ := h.fills
  rw [Category.comp_id] at h₀ h₁
  have h01 : stdSimplex.δ (1 : Fin 2) = (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    h₀.trans h₁.symm
  have := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
    stdSimplex.objEquiv (SSet.yonedaEquiv f) (0 : Fin 1)) h01
  revert this
  decide

end

end HigherToposTheory.Examples.RelativeHomotopyFiber
