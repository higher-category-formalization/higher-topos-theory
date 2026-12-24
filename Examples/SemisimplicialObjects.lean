module

import HigherToposTheory.Chapter6.SemisimplicialObjects
import LeanFormalizations.Quasicategories.Isofibrations

/-!
# Examples for the semisimplex category and semisimplicial objects (HTT Notation 6.5.3.6)

Discriminating witnesses on non-trivial `∞`-categories (`Δ[1]`, `Δ[2]`, and `SSet.coherentIso`):
1. Category-level separation: every coface map `δ i` belongs to `Δ_s`, whereas the codegeneracy
   `σ 0 : ⦋1⦌ ⟶ ⦋0⦌` does not.
2. Restriction of a genuinely non-constant simplicial object in `SSet.coherentIso` to a
   semisimplicial object, preserving distinct degrees.
3. A strict face-only semisimplicial object in `Δ[1]` (`U_0 = 1`, `U_n = 0` for `n ≥ 1`) together
   with a proof that it does NOT extend to any simplicial object in `Δ[1]`.
4. Agreement with HTT Lemmas 6.5.3.7 (cofinality) and 6.5.3.8 (coskeletality) on the non-constant
   simplicial object in `SSet.coherentIso`.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SemisimplicialObjects

noncomputable section

/-! ### 1. Coface maps lie in `Δ_s`; codegeneracy `σ 0 : [1] → [0]` does not -/

example (i : Fin 3) :
    SimplexCategory.δ i ∈
      Set.range (SemiSimplexCategory.toSimplexCategory.map (X := ⦋1⦌ₛ) (Y := ⦋2⦌ₛ)) :=
  ⟨semiSimplexδ i, toSimplexCategory_map_semiSimplexδ i⟩

example :
    SimplexCategory.σ (0 : Fin 1) ∉
      Set.range (SemiSimplexCategory.toSimplexCategory.map (X := ⦋1⦌ₛ) (Y := ⦋0⦌ₛ)) :=
  not_mem_range_toSimplexCategory_map_σ (0 : Fin 1)

example :
    (semiSimplexHomEquivStrictMono ⦋1⦌ₛ ⦋2⦌ₛ (semiSimplexδ (1 : Fin 3))).1 0 = 0 ∧
    (semiSimplexHomEquivStrictMono ⦋1⦌ₛ ⦋2⦌ₛ (semiSimplexδ (1 : Fin 3))).1 1 = 2 := by
  constructor <;> decide

/-! ### 2. Restriction of a non-constant simplicial object in `SSet.coherentIso` -/

/-- A genuinely non-constant simplicial object in the walking isomorphism `SSet.coherentIso`,
taking value `WalkingIso.zero` at degree `0` and `WalkingIso.one` at every positive degree. -/
private def movingSimplicialObject : SimplicialObjectIn (SSet.coherentIso.{0}) :=
  simplexNerveOpIso.{0}.inv ≫
    ((SSet.coherentIso.homEquivVertices _).symm fun z =>
      if (AsSmall.down.obj (z.obj 0).unop).len = 0 then WalkingIso.zero else WalkingIso.one)

example : (semisimplicialObjectCategory (Δ[2] : SSet.{0})).Quasicategory := inferInstance

example : (semisimplicialObjectCategory SSet.coherentIso.{0}).Quasicategory := inferInstance

example :
    SSet.yonedaEquiv (movingSimplicialObject.toSemisimplicial.degree 0) ≠
      SSet.yonedaEquiv (movingSimplicialObject.toSemisimplicial.degree 1) := by
  rw [SemisimplicialObjectIn.yonedaEquiv_degree, SemisimplicialObjectIn.yonedaEquiv_degree]
  intro h
  have hval (n : ℕ) :
      movingSimplicialObject.toSemisimplicial.app (op ⦋0⦌)
          (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌ₛ))) =
        ((SSet.coherentIso.homEquivVertices _).symm fun z =>
          if (AsSmall.down.obj (z.obj 0).unop).len = 0 then WalkingIso.zero else WalkingIso.one).app
            (op ⦋0⦌) (nerveVertex (op (AsSmall.up.obj ⦋n⦌))) := by
    have hdeg :
        SSet.yonedaEquiv (movingSimplicialObject.toSemisimplicial.degree n) =
          ((simplexNerveOpIso.{0}.hom ≫ movingSimplicialObject).app (op ⦋0⦌)
            (nerveVertex (op (AsSmall.up.obj ⦋n⦌)))) := by
      dsimp only [SemisimplicialObjectIn.degree, SimplicialObjectIn.toSemisimplicial]
      rw [← Category.assoc semiSimplexNerveOpIso.{0}.hom,
        ← semiSimplexInclusion_comp_simplexNerveOpIso_hom, Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    rw [SemisimplicialObjectIn.yonedaEquiv_degree] at hdeg
    rw [hdeg]
    dsimp only [movingSimplicialObject]
    rw [Iso.hom_inv_id_assoc]
  rw [hval 0, hval 1] at h
  have h0 : SSet.coherentIso.homEquivVertices _
      ((SSet.coherentIso.homEquivVertices _).symm fun z =>
        if (AsSmall.down.obj (z.obj 0).unop).len = 0 then WalkingIso.zero else WalkingIso.one)
      (nerveVertex (op (AsSmall.up.obj ⦋0⦌))) = WalkingIso.zero := by
    rw [Equiv.apply_symm_apply]; rfl
  have h1 : SSet.coherentIso.homEquivVertices _
      ((SSet.coherentIso.homEquivVertices _).symm fun z =>
        if (AsSmall.down.obj (z.obj 0).unop).len = 0 then WalkingIso.zero else WalkingIso.one)
      (nerveVertex (op (AsSmall.up.obj ⦋1⦌))) = WalkingIso.one := by
    rw [Equiv.apply_symm_apply]; rfl
  have hw := congrArg (fun x : SSet.coherentIso.{0} _⦋0⦌ => (nerveEquiv x : WalkingIso)) h
  change SSet.coherentIso.homEquivVertices _ _ _ = SSet.coherentIso.homEquivVertices _ _ _ at hw
  rw [h0, h1] at hw
  cases hw

/-! ### 3. A strict face-only semisimplicial object in `Δ[1]` that cannot come from any simplicial object -/

private abbrev WalkingArrow := ULift.{0} (Fin 2)

/-- Functor `Δ_sᵒᵖ ⥤ ULift (Fin 2)` sending `[0]` to `1` and `[n]` to `0` for `n ≥ 1`.
This is functorial ONLY because every morphism `[m] ⟶ [n]` in `Δ_s` has `m ≤ n`, so every
morphism in `Δ_sᵒᵖ` lowers (or preserves) degree. -/
private def faceOnlyFunctor : SemiSimplexCategoryᵒᵖ ⥤ WalkingArrow where
  obj x := ULift.up (if x.unop.len = 0 then (1 : Fin 2) else (0 : Fin 2))
  map {x y} f := by
    have hle : y.unop.len ≤ x.unop.len := le_of_semiSimplexHom f.unop
    refine homOfLE (ULift.up_le.2 ?_)
    by_cases hx : x.unop.len = 0
    · have hy : y.unop.len = 0 := Nat.le_zero.1 (hx ▸ hle)
      simp [hx, hy]
    · simp [hx]
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The induced semisimplicial object of `Δ[1]` (via `nerve (ULift (Fin 2)) ≅ Δ[1]`). -/
private def faceOnlySemisimplicial : SemisimplicialObjectIn (Δ[1] : SSet.{0}) :=
  semisimplicialObjectOfFunctor faceOnlyFunctor ≫ (stdSimplex.isoNerve.{0} 1).inv

private theorem faceOnlySemisimplicial_degree_zero :
    faceOnlySemisimplicial.degree 0 = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  dsimp only [faceOnlySemisimplicial]
  rw [SemisimplicialObjectIn.degree_comp, semisimplicialObjectOfFunctor_degree, SSet.const_comp]
  congr 1

private theorem faceOnlySemisimplicial_degree_one :
    faceOnlySemisimplicial.degree 1 = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  dsimp only [faceOnlySemisimplicial]
  rw [SemisimplicialObjectIn.degree_comp, semisimplicialObjectOfFunctor_degree, SSet.const_comp]
  congr 1

example :
    faceOnlySemisimplicial.degree 0 = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ∧
      faceOnlySemisimplicial.degree 1 = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
  ⟨faceOnlySemisimplicial_degree_zero, faceOnlySemisimplicial_degree_one⟩

/-- `faceOnlySemisimplicial` cannot be obtained by restricting ANY simplicial object of `Δ[1]`:
the codegeneracy `σ 0 : [1] ⟶ [0]` in `Δ` would induce an edge `1 ⟶ 0` in `Δ[1]`, which does
not exist. -/
example : ¬ ∃ U : SimplicialObjectIn (Δ[1] : SSet.{0}),
    U.toSemisimplicial = faceOnlySemisimplicial := by
  rintro ⟨U, hU⟩
  let edgeIdx : SemiSimplexCoskeletal.SimplexIndex.{0} _⦋1⦌ :=
    ComposableArrows.mk₁ ((AsSmall.up (C := SimplexCategory)).map (SimplexCategory.σ (0 : Fin 1))).op
  let e : (Δ[1] : SSet.{0}) _⦋1⦌ :=
    (simplexNerveOpIso.{0}.hom ≫ U).app (op ⦋1⦌) edgeIdx
  have h0 : U.degree 0 = SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    rw [← SimplicialObjectIn.toSemisimplicial_degree, hU]
    exact faceOnlySemisimplicial_degree_zero
  have h1 : U.degree 1 = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    rw [← SimplicialObjectIn.toSemisimplicial_degree, hU]
    exact faceOnlySemisimplicial_degree_one
  have hUdeg (n : ℕ) :
      (simplexNerveOpIso.{0}.hom ≫ U).app (op ⦋0⦌) (nerveVertex (op (AsSmall.up.obj ⦋n⦌))) =
        SSet.yonedaEquiv (U.degree n) := by
    rw [SimplicialObjectIn.yonedaEquiv_degree]
    change U.app (op ⦋0⦌) (simplexNerveOpIso.{0}.hom.app (op ⦋0⦌)
      (nerveVertex (op (AsSmall.up.obj ⦋n⦌)))) = _
    refine congrArg (U.app (op ⦋0⦌)) ?_
    apply SSet.opObjEquiv.injective
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  have he0 : e.down.toOrderHom (0 : Fin 2) = 1 := by
    have hv := congrArg (fun x : (Δ[0] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) =>
      (SSet.yonedaEquiv x).down.toOrderHom (0 : Fin 1)) h0
    have hsrc : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op e =
        SSet.yonedaEquiv (U.degree 0) := by
      rw [← hUdeg 0]
      have hnat := ConcreteCategory.congr_hom ((simplexNerveOpIso.{0}.hom ≫ U).naturality
        (SimplexCategory.δ (1 : Fin 2)).op) edgeIdx
      simp only [ConcreteCategory.comp_apply] at hnat
      refine hnat.symm.trans (congrArg ((simplexNerveOpIso.{0}.hom ≫ U).app (op ⦋0⦌)) ?_)
      apply ComposableArrows.ext₀
      rfl
    have hsrc' := congrArg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ => x.down.toOrderHom (0 : Fin 1)) hsrc
    exact (show e.down.toOrderHom (0 : Fin 2) =
      (((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op e).down.toOrderHom (0 : Fin 1))
      from rfl).trans (hsrc'.trans (by simpa [SSet.yonedaEquiv_const] using hv))
  have he1 : e.down.toOrderHom (1 : Fin 2) = 0 := by
    have hv := congrArg (fun x : (Δ[0] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) =>
      (SSet.yonedaEquiv x).down.toOrderHom (0 : Fin 1)) h1
    have htgt : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op e =
        SSet.yonedaEquiv (U.degree 1) := by
      rw [← hUdeg 1]
      have hnat := ConcreteCategory.congr_hom ((simplexNerveOpIso.{0}.hom ≫ U).naturality
        (SimplexCategory.δ (0 : Fin 2)).op) edgeIdx
      simp only [ConcreteCategory.comp_apply] at hnat
      refine hnat.symm.trans (congrArg ((simplexNerveOpIso.{0}.hom ≫ U).app (op ⦋0⦌)) ?_)
      apply ComposableArrows.ext₀
      rfl
    have htgt' := congrArg (fun x : (Δ[1] : SSet.{0}) _⦋0⦌ => x.down.toOrderHom (0 : Fin 1)) htgt
    exact (show e.down.toOrderHom (1 : Fin 2) =
      (((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op e).down.toOrderHom (0 : Fin 1))
      from rfl).trans (htgt'.trans (by simpa [SSet.yonedaEquiv_const] using hv))
  have hmono : e.down.toOrderHom (0 : Fin 2) ≤ e.down.toOrderHom (1 : Fin 2) :=
    e.down.toOrderHom.monotone (by decide)
  rw [he0, he1] at hmono
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hmono

/-! ### 4. Agreement with HTT 6.5.3.7 and 6.5.3.8 -/

example : IsCofinal semiSimplexNerveOpInclusion.{0} :=
  isCofinal_semiSimplexNerveOpInclusion

example :
    SemiSimplexCoskeletal.IsCoskeletal 2 (simplexNerveOpIso.{0}.hom ≫ movingSimplicialObject) ↔
      SemiSimplexCoskeletal.IsSemiCoskeletal 2
        (semiSimplexNerveOpIso.{0}.hom ≫ movingSimplicialObject.toSemisimplicial) :=
  isCoskeletal_iff_isSemiCoskeletal_toSemisimplicial 2 movingSimplicialObject

end

end HigherToposTheory.Examples.SemisimplicialObjects
