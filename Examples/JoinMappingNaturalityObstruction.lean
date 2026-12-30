module

import HigherToposTheory.Chapter4.JoinMappingNaturalityObstruction

/-!
Non-trivial discriminating examples for HTT Remark 4.1.1.6's stronger naturality obstruction
(`HigherToposTheory.Chapter4.JoinMappingNaturalityObstruction`, following Yonoha's proof in
[Hub #4115#issuecomment-8042343875](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4115#issuecomment-8042343875)):

1. **Rigid `C₂`-Kan complex non-vacuity and separation** (at an arbitrary universe `u`):
   `rigidIntervalKan.{u}` is a Kan complex whose involution `rigidIntervalKanInvolution.{u}`
   fixes `rigidIntervalKanIncl.{u} : Δ[1] ⟶ rigidIntervalKan.{u}` pointwise and has strict
   fixed subcomplex `Δ[1]`; it genuinely admits a (non-fixed) reverse edge `ι(1) ⟶ ι(0)`
   (`rigidIntervalKan_exists_reverse_edge`) while admitting no `C₂`-fixed reverse edge
   (`rigidIntervalKan_no_fixed_reverse_edge`).
2. **Two-object Kan-enriched quasicategory and `C₂`-fixed left-mapping `1`-simplex**:
   `twoObjCoherentNerve rigidIntervalKan.{u}` is a quasicategory (HTT Proposition 1.1.5.10),
   `twoObjLeftMappingEdge rigidIntervalKan.{u} rigidIntervalKanIncl.{u}` is fixed by the
   non-identity automorphism `twoObjCoherentNerveMap rigidIntervalKanInvolution.{u}` and has
   faces `d₁ = ι(1)` and `d₀ = ι(0)`, and `twoObjMiddleToHom` commutes strictly with
   `rigidIntervalKanInvolution.{u}`.
3. **Stronger naturality obstruction vs. positive contrasts**:
   `no_natural_leftMappingRealization_to_coherentHom.{u}` (and its fixed-shape and Kan-enriched
   refinements) rules out any strictly natural simplicial map `|N|_{Q•} ⟶ Hom_{C[D]}(x, y)` on
   quasicategory triples, whereas (a) a non-natural map DOES exist at `W = Δ[0]`
   (`exists_leftMappingRealization_to_coherentHom_point.{u}`), and (b) the corrected subdivision
   zig-zag `M ← |M|_{Q•} → Hom_{C[D]}(x, y) ← Sd(N) → N` of `JoinMappingFourArrowChain` provides
   four strictly natural geometric weak equivalences on `(twoObjCoherentNerve rigidIntervalKan.{u},
   twoObjLeftPoint, twoObjRightPoint)` compatible with `rigidIntervalKanInvolution.{u}`.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial
open HigherToposTheory

namespace JoinMappingNaturalityObstructionExamples

noncomputable section

universe u

/-- Non-vacuity and separation on `rigidIntervalKan.{u}`: it is a Kan complex with a non-trivial
involution fixing `Δ[1]` pointwise, admitting a non-fixed reverse edge `1 ⟶ 0` but no fixed
reverse edge. -/
example :
    rigidIntervalKan.{u}.KanComplex ∧
    rigidIntervalKanInvolution.{u} ≫ rigidIntervalKanInvolution.{u} = 𝟙 rigidIntervalKan.{u} ∧
    rigidIntervalKanIncl.{u} ≫ rigidIntervalKanInvolution.{u} = rigidIntervalKanIncl.{u} ∧
    (∃ e : rigidIntervalKan.{u} _⦋1⦌,
      rigidIntervalKan.{u}.map (SimplexCategory.δ (1 : Fin 2)).op e =
        rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ∧
      rigidIntervalKan.{u}.map (SimplexCategory.δ (0 : Fin 2)).op e =
        rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ∧
      rigidIntervalKanInvolution.{u}.app (op ⦋1⦌) e ≠ e) ∧
    (¬ ∃ e : rigidIntervalKan.{u} _⦋1⦌,
      rigidIntervalKanInvolution.{u}.app (op ⦋1⦌) e = e ∧
      rigidIntervalKan.{u}.map (SimplexCategory.δ (1 : Fin 2)).op e =
        rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ∧
      rigidIntervalKan.{u}.map (SimplexCategory.δ (0 : Fin 2)).op e =
        rigidIntervalKanIncl.{u}.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) :=
  ⟨rigidIntervalKan_kanComplex.{u},
    rigidIntervalKanInvolution_comp_self.{u},
    rigidIntervalKanIncl_fixed.{u},
    rigidIntervalKan_exists_reverse_edge.{u},
    rigidIntervalKan_no_fixed_reverse_edge.{u}⟩

/-- On the quasicategory `twoObjCoherentNerve rigidIntervalKan.{u}`, the left-mapping `1`-simplex
`twoObjLeftMappingEdge rigidIntervalKan.{u} rigidIntervalKanIncl.{u}` is fixed by the non-identity
involution, reverses the interval endpoints (`d₁ = ι(1)`, `d₀ = ι(0)`), and `twoObjMiddleToHom`
is strictly equivariant under `rigidIntervalKanInvolution.{u}`. -/
example :
    let V := rigidIntervalKan.{u}
    let ι := rigidIntervalKanIncl.{u}
    let τ := rigidIntervalKanInvolution.{u}
    let p := twoObjLeftPoint V
    let q := twoObjRightPoint V
    (twoObjCoherentNerve V).Quasicategory ∧
    twoObjLeftMappingEdge V ι ≫
        joinRightMappingChange p q (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap τ)
          (twoObjLeftPoint_naturality τ) (twoObjRightPoint_naturality τ) =
      twoObjLeftMappingEdge V ι ∧
    SSet.stdSimplex.δ (1 : Fin 2) ≫ twoObjLeftMappingEdge V ι =
      twoObjLeftMappingVertex V (SSet.stdSimplex.δ (0 : Fin 2) ≫ ι) ∧
    SSet.stdSimplex.δ (0 : Fin 2) ≫ twoObjLeftMappingEdge V ι =
      twoObjLeftMappingVertex V (SSet.stdSimplex.δ (1 : Fin 2) ≫ ι) ∧
    joinMappingChainMiddleChange p q (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap τ)
        (twoObjLeftPoint_naturality τ) (twoObjRightPoint_naturality τ) ≫
      twoObjMiddleToHom V =
      twoObjMiddleToHom V ≫ τ := by
  let V := rigidIntervalKan.{u}
  let ι := rigidIntervalKanIncl.{u}
  let τ := rigidIntervalKanInvolution.{u}
  refine ⟨quasicategory_twoObjCoherentNerve V, ?_, twoObjLeftMappingEdge_d1 V ι,
    twoObjLeftMappingEdge_d0 V ι, twoObjMiddleToHom_naturality τ⟩
  rw [twoObjLeftMappingEdge_naturality τ ι, rigidIntervalKanIncl_fixed]

/-- Main stronger naturality obstruction (at symbolic universe `u`) contrasted with:
(1) existence of a non-natural map at `W = Δ[0]` (`exists_leftMappingRealization_to_coherentHom_point`),
and (2) the strictly natural corrected barycentric-subdivision arrow `joinMappingChainArrow3`
on `twoObjCoherentNerve rigidIntervalKan.{u}` (which IS a geometric weak equivalence and strictly
equivariant under `rigidIntervalKanInvolution.{u}`). -/
example :
    let V := rigidIntervalKan.{u}
    let τ := rigidIntervalKanInvolution.{u}
    let p := twoObjLeftPoint V
    let q := twoObjRightPoint V
    (¬ ∃ η : ∀ {K L C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (q : L ⟶ C),
        rightMappingRealization.{u}.obj (joinRightMapping p q) ⟶ joinMappingChainMiddle p q,
      ∀ {K L C K' L' C' : SSet.{u}} [C.Quasicategory] [C'.Quasicategory]
        {p : K ⟶ C} {q : L ⟶ C} {p' : K' ⟶ C'} {q' : L' ⟶ C'}
        (a : K' ⟶ K) (b : L' ⟶ L) (c : C ⟶ C') (hp : a ≫ p ≫ c = p') (hq : b ≫ q ≫ c = q'),
        rightMappingRealization.{u}.map (joinRightMappingChange p q a b c hp hq) ≫ η p' q' =
        η p q ≫ joinMappingChainMiddleChange p q a b c hp hq) ∧
    Nonempty
      (rightMappingRealization.{u}.obj
          (joinRightMapping (twoObjLeftPoint (Δ[0] : SSet.{u}))
            (twoObjRightPoint (Δ[0] : SSet.{u}))) ⟶
        joinMappingChainMiddle (twoObjLeftPoint (Δ[0] : SSet.{u}))
          (twoObjRightPoint (Δ[0] : SSet.{u}))) ∧
    simplicialGeometricWeakEquivalences (joinMappingChainArrow3 p q) ∧
    SSet.sd.{u}.map
        (joinRightMappingChange p q (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap τ)
          (twoObjLeftPoint_naturality τ) (twoObjRightPoint_naturality τ)) ≫
      joinMappingChainArrow3 p q =
      joinMappingChainArrow3 p q ≫
        joinMappingChainMiddleChange p q (𝟙 Δ[0]) (𝟙 Δ[0]) (twoObjCoherentNerveMap τ)
          (twoObjLeftPoint_naturality τ) (twoObjRightPoint_naturality τ) :=
  ⟨no_natural_leftMappingRealization_to_coherentHom.{u},
    exists_leftMappingRealization_to_coherentHom_point.{u},
    joinMappingChainArrow3_geometricWeakEquivalence (twoObjLeftPoint rigidIntervalKan.{u})
      (twoObjRightPoint rigidIntervalKan.{u}),
    joinMappingChainArrow3_naturality (twoObjLeftPoint rigidIntervalKan.{u})
      (twoObjRightPoint rigidIntervalKan.{u}) (𝟙 Δ[0]) (𝟙 Δ[0])
      (twoObjCoherentNerveMap rigidIntervalKanInvolution.{u})
      (twoObjLeftPoint_naturality rigidIntervalKanInvolution.{u})
      (twoObjRightPoint_naturality rigidIntervalKanInvolution.{u})⟩

end

end JoinMappingNaturalityObstructionExamples
