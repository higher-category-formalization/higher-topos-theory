module

import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all Examples.ProductFiniteLimits

/-!
Concrete positive witnesses and genuine negative controls for **HTT Definition 6.3.4.3**
(`HigherToposTheory.Chapter6.LeftExactInfinityCategories`): the subcategory
`Cat_∞^lex ⊆ Cat_∞` of small ∞-categories admitting finite limits and left exact
(finite-limit-preserving) functors between them.

1. **Positive objects in `Cat_∞^lex`:** `Δ[0]`, `Δ[1]`, and `Δ[1] ⊗ Δ[1]` all admit finite limits,
   so their classifying vertices in `catInfinity.{0}` belong to `catInfinityLex.{0}`.
2. **Positive morphisms and 2-simplices in `Cat_∞^lex`:**
   - The identity edge on `Δ[1]` belongs to `catInfinityLex.{0}`.
   - The binary meet functor `minMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` is left exact, so its classifying
     edge `(functorEdge minMap).edge` belongs to `catInfinityLex.{0}` and preserves all finite
     limit diagrams.
   - A degenerate 2-simplex composing `minMap` with `𝟙 Δ[1]` belongs to `catInfinityLex.{0}`.
3. **Negative object controls (properness `Cat_∞^lex ≠ ⊤`):**
   - The empty ∞-category `(SimplicialObject.const (Type 0)).obj PEmpty` has no final object,
     hence does not admit finite limits and is not an object of `Cat_∞^lex`.
   - The non-empty discrete 2-object ∞-category `(SimplicialObject.const (Type 0)).obj Bool` has
     no final object either, hence does not admit finite limits and is not an object of
     `Cat_∞^lex`.
   - Consequently `catInfinityLex.{0} ≠ ⊤`.
4. **Negative morphism control (strict non-fullness):**
   - Both endpoints `Δ[1] ⊗ Δ[1]` and `Δ[1]` of the binary join functor
     `maxMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` belong to `Cat_∞^lex`, yet `maxMap` is not left exact.
   - Hence `(functorEdge maxMap).edge ∉ catInfinityLex.{0}.obj (op ⦋1⦌)`, proving that
     `catInfinityLex.{0}` is strictly smaller than the full subcategory of `catInfinity.{0}`
     spanned by the same objects.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.LeftExactInfinityCategories
open HigherToposTheory.Examples.ProductFiniteLimits
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.LeftExactInfinityCategories

noncomputable section

private abbrev pointCat : SmallQuasicategory.{0} :=
  ⟨(Δ[0] : SSet.{0}), inferInstance⟩

private abbrev intervalCat : SmallQuasicategory.{0} :=
  ⟨(Δ[1] : SSet.{0}), inferInstance⟩

private abbrev squareCat : SmallQuasicategory.{0} :=
  ⟨(Δ[1] : SSet.{0}) ⊗ Δ[1], quasicategory_of_innerFibration (snd (Δ[1] : SSet.{0}) Δ[1])⟩

private abbrev emptyCat : SmallQuasicategory.{0} :=
  ⟨(SimplicialObject.const (Type 0)).obj PEmpty,
    have := kanComplex_const PEmpty; inferInstance⟩

private abbrev boolCat : SmallQuasicategory.{0} :=
  ⟨(SimplicialObject.const (Type 0)).obj Bool,
    have := kanComplex_const Bool; inferInstance⟩

private theorem isFinal_deltaZero (x : (Δ[0] : SSet.{0}) _⦋0⦌) :
    IsFinal (Δ[0] : SSet.{0}) x := by
  intro n f _
  refine ⟨stdSimplex.isTerminalObj₀.from Δ[n + 1], stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem admitsFiniteLimits_pointCat : AdmitsFiniteLimits pointCat.1 := by
  rw [admitsFiniteLimits_iff_exists_isLimitDiagram]
  intro K _ p
  refine ⟨stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{0}) K),
    stdSimplex.isTerminalObj₀.hom_ext _ _,
    isLimitDiagram_of_all_isFinal _ fun z ↦ isFinal_deltaZero _⟩

private theorem admitsFiniteLimits_intervalCat : AdmitsFiniteLimits intervalCat.1 :=
  admitsFiniteColimits_op_deltaOne

private theorem admitsFiniteLimits_squareCat : AdmitsFiniteLimits squareCat.1 :=
  admitsFiniteColimits_op_prod admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne

private theorem not_admitsFiniteLimits_emptyCat : ¬ AdmitsFiniteLimits emptyCat.1 := by
  intro h
  obtain ⟨t, _⟩ := exists_isFinal_of_admitsFiniteColimits_op h
  exact t.elim

private theorem not_isFinal_const_bool (b : boolCat.1 _⦋0⦌) :
    ¬ IsFinal boolCat.1 b := by
  intro hfin
  let f : (∂Δ[1] : SSet.{0}) ⟶ boolCat.1 :=
    { app := fun _ ↦ TypeCat.ofHom fun s ↦
        if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then !b else b
      naturality := fun {d₁ d₂} α ↦ by
        apply ConcreteCategory.hom_ext
        intro s
        change (if (stdSimplex.objEquiv s.1).toOrderHom (α.unop.toOrderHom 0) = 0 then !b else b) =
          if (stdSimplex.objEquiv s.1).toOrderHom 0 = 0 then !b else b
        have hconst : (stdSimplex.objEquiv s.1).toOrderHom (α.unop.toOrderHom 0) =
            (stdSimplex.objEquiv s.1).toOrderHom 0 := by
          obtain ⟨k, hk⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
          have hi : (stdSimplex.objEquiv s.1).toOrderHom (α.unop.toOrderHom 0) ≠ k :=
            fun h ↦ hk ⟨α.unop.toOrderHom 0, h⟩
          have hj : (stdSimplex.objEquiv s.1).toOrderHom 0 ≠ k := fun h ↦ hk ⟨0, h⟩
          generalize (stdSimplex.objEquiv s.1).toOrderHom (α.unop.toOrderHom 0) = a at hi ⊢
          generalize (stdSimplex.objEquiv s.1).toOrderHom 0 = c at hj ⊢
          fin_cases k <;> fin_cases a <;> fin_cases c <;> simp_all
        rw [hconst] }
  have hf : f.app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryLastVertex 0) = b := rfl
  obtain ⟨g, hg⟩ := hfin 0 f hf
  have hmem0 : stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∈
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨1, ?_⟩
    rintro ⟨a, ha⟩
    rw [Fin.eq_zero a] at ha
    exact absurd ha (by decide)
  have hmem1 : stdSimplex.obj₀Equiv.symm (1 : Fin 2) ∈
      (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨0, ?_⟩
    rintro ⟨a, ha⟩
    rw [Fin.eq_zero a] at ha
    exact absurd ha (by decide)
  have h0 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = !b :=
    congrArg (fun m ↦ m.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, hmem0⟩) hg
  have h1 : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b :=
    congrArg (fun m ↦ m.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 1, hmem1⟩) hg
  have hconst : g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    have hn0 := congrArg (fun m ↦ m (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))))
      (g.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    have hn1 := congrArg (fun m ↦ m (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))))
      (g.naturality (SimplexCategory.δ (0 : Fin 2)).op)
    have hv0 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    have hv1 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) = stdSimplex.obj₀Equiv.symm 1 := by
      apply stdSimplex.obj₀Equiv.injective; rfl
    change g.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))) = _ at hn0
    change g.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))) = _ at hn1
    rw [hv0] at hn0
    rw [hv1] at hn1
    exact hn0.trans hn1.symm
  rw [h0, h1] at hconst
  cases b <;> simp at hconst

private theorem not_admitsFiniteLimits_boolCat : ¬ AdmitsFiniteLimits boolCat.1 := by
  intro h
  obtain ⟨b, hb⟩ := exists_isFinal_of_admitsFiniteColimits_op h
  exact not_isFinal_const_bool b hb

/-- **Positive object witnesses (HTT Definition 6.3.4.3(1)):** `Δ[0]`, `Δ[1]`, and `Δ[1] ⊗ Δ[1]`
belong to `Cat_∞^lex`. -/
example :
    catInfinity.vertexEquiv.symm pointCat ∈ catInfinityLex.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm intervalCat ∈ catInfinityLex.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm squareCat ∈ catInfinityLex.{0}.obj (op ⦋0⦌) :=
  ⟨(vertex_mem_catInfinityLex_iff pointCat).2 admitsFiniteLimits_pointCat,
   (vertex_mem_catInfinityLex_iff intervalCat).2 admitsFiniteLimits_intervalCat,
   (vertex_mem_catInfinityLex_iff squareCat).2 admitsFiniteLimits_squareCat⟩

/-- **Positive morphism witnesses (HTT Definition 6.3.4.3(2)):** both the identity on `Δ[1]` and
the binary meet `minMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` belong to `Cat_∞^lex`, and `minMap` preserves all
finite limit diagrams. -/
example :
    (SSet.Edge.id (catInfinity.vertexEquiv.symm intervalCat)).edge ∈
      catInfinityLex.{0}.obj (op ⦋1⦌) ∧
    (functorEdge (C := squareCat) (D := intervalCat) minMap).edge ∈
      catInfinityLex.{0}.obj (op ⦋1⦌) ∧
    (∀ (K : SSet.{0}) [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ squareCat.1),
      IsLimitDiagram q → IsLimitDiagram (q ≫ minMap)) := by
  have hMinEdge :
      (functorEdge (C := squareCat) (D := intervalCat) minMap).edge ∈
        catInfinityLex.{0}.obj (op ⦋1⦌) :=
    (edge_mem_catInfinityLex_iff admitsFiniteLimits_squareCat admitsFiniteLimits_intervalCat
      minMap).2 isLeftExact_minMap
  have hPres :
      ∀ (K : SSet.{0}) [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{0}) K ⟶ squareCat.1),
        IsLimitDiagram q → IsLimitDiagram (q ≫ minMap) :=
    (edge_mem_catInfinityLex_iff_preservesFiniteLimitDiagrams
      admitsFiniteLimits_squareCat admitsFiniteLimits_intervalCat minMap).1 hMinEdge
  exact ⟨id_edge_mem_catInfinityLex
      ((vertex_mem_catInfinityLex_iff intervalCat).2 admitsFiniteLimits_intervalCat),
    hMinEdge, hPres⟩

/-- **Composition / 2-simplex closure in `Cat_∞^lex`:** a 2-simplex witnessing composition of
`minMap` with `𝟙 Δ[1]` lies in `Cat_∞^lex`. -/
example :
    ∃ c : SSet.Edge.CompStruct
      (functorEdge (C := squareCat) (D := intervalCat) minMap)
      (SSet.Edge.id (catInfinity.vertexEquiv.symm intervalCat))
      (functorEdge (C := squareCat) (D := intervalCat) minMap),
      c.simplex ∈ catInfinityLex.{0}.obj (op ⦋2⦌) := by
  have hMinEdge :
      (functorEdge (C := squareCat) (D := intervalCat) minMap).edge ∈
        catInfinityLex.{0}.obj (op ⦋1⦌) :=
    (edge_mem_catInfinityLex_iff admitsFiniteLimits_squareCat admitsFiniteLimits_intervalCat
      minMap).2 isLeftExact_minMap
  have hIdEdge :
      (SSet.Edge.id (catInfinity.vertexEquiv.symm intervalCat)).edge ∈
        catInfinityLex.{0}.obj (op ⦋1⦌) :=
    id_edge_mem_catInfinityLex
      ((vertex_mem_catInfinityLex_iff intervalCat).2 admitsFiniteLimits_intervalCat)
  refine ⟨SSet.Edge.CompStruct.compId (functorEdge (C := squareCat) (D := intervalCat) minMap),
    (compStruct_mem_catInfinityLex _ hMinEdge hIdEdge).2⟩

/-- **Negative object controls and properness (`Cat_∞^lex ≠ ⊤`):** neither the empty ∞-category
nor the non-empty discrete 2-object ∞-category `const Bool` belongs to `Cat_∞^lex`. -/
example :
    catInfinity.vertexEquiv.symm emptyCat ∉ catInfinityLex.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm boolCat ∉ catInfinityLex.{0}.obj (op ⦋0⦌) ∧
    catInfinityLex.{0} ≠ ⊤ := by
  have hEmpty : catInfinity.vertexEquiv.symm emptyCat ∉ catInfinityLex.{0}.obj (op ⦋0⦌) := by
    rw [vertex_mem_catInfinityLex_iff]
    exact not_admitsFiniteLimits_emptyCat
  have hBool : catInfinity.vertexEquiv.symm boolCat ∉ catInfinityLex.{0}.obj (op ⦋0⦌) := by
    rw [vertex_mem_catInfinityLex_iff]
    exact not_admitsFiniteLimits_boolCat
  refine ⟨hEmpty, hBool, fun hTop ↦ hBool ?_⟩
  rw [hTop]
  trivial

/-- **Negative morphism control and strict non-fullness:** both endpoints of
`maxMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` belong to `Cat_∞^lex`, yet `maxMap` is not in `Cat_∞^lex`.
Hence `Cat_∞^lex` is strictly smaller than the full subcategory of `Cat_∞` on the same objects. -/
example :
    catInfinity.vertexEquiv.symm squareCat ∈ catInfinityLex.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm intervalCat ∈ catInfinityLex.{0}.obj (op ⦋0⦌) ∧
    (functorEdge (C := squareCat) (D := intervalCat) maxMap).edge ∉
      catInfinityLex.{0}.obj (op ⦋1⦌) ∧
    catInfinityLex.{0} ≠
      fullSubcategory catInfinity.{0}
        (fun X ↦ AdmitsFiniteLimits (catInfinity.vertexEquiv (HomotopyCategory.objEquiv X)).1) := by
  have hSrc : catInfinity.vertexEquiv.symm squareCat ∈ catInfinityLex.{0}.obj (op ⦋0⦌) :=
    (vertex_mem_catInfinityLex_iff squareCat).2 admitsFiniteLimits_squareCat
  have hTgt : catInfinity.vertexEquiv.symm intervalCat ∈ catInfinityLex.{0}.obj (op ⦋0⦌) :=
    (vertex_mem_catInfinityLex_iff intervalCat).2 admitsFiniteLimits_intervalCat
  have hNotMax :
      (functorEdge (C := squareCat) (D := intervalCat) maxMap).edge ∉
        catInfinityLex.{0}.obj (op ⦋1⦌) := by
    rw [edge_mem_catInfinityLex_iff admitsFiniteLimits_squareCat admitsFiniteLimits_intervalCat maxMap]
    exact not_isLeftExact_maxMap.2.1
  refine ⟨hSrc, hTgt, hNotMax, fun hFull ↦ hNotMax ?_⟩
  rw [hFull]
  intro v
  change AdmitsFiniteLimits
    (catInfinity.vertexEquiv
      (catInfinity.{0}.map v.op
        (functorEdge (C := squareCat) (D := intervalCat) maxMap).edge)).1
  rcases h : v.toOrderHom 0 with ⟨k, hk⟩
  match k, hk with
  | 0, _ =>
    have hv : v = SimplexCategory.δ (1 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a
      exact Fin.ext (congrArg Fin.val h)
    rw [hv]
    change AdmitsFiniteLimits
      (catInfinity.vertexEquiv
        (catInfinity.{0}.δ 1 (functorEdge (C := squareCat) (D := intervalCat) maxMap).edge)).1
    rw [(functorEdge (C := squareCat) (D := intervalCat) maxMap).src_eq, Equiv.apply_symm_apply]
    exact admitsFiniteLimits_squareCat
  | 1, _ =>
    have hv : v = SimplexCategory.δ (0 : Fin 2) := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext a; fin_cases a
      exact Fin.ext (congrArg Fin.val h)
    rw [hv]
    change AdmitsFiniteLimits
      (catInfinity.vertexEquiv
        (catInfinity.{0}.δ 0 (functorEdge (C := squareCat) (D := intervalCat) maxMap).edge)).1
    rw [(functorEdge (C := squareCat) (D := intervalCat) maxMap).tgt_eq, Equiv.apply_symm_apply]
    exact admitsFiniteLimits_intervalCat
  | n + 2, hlt => exact absurd hlt (by change ¬ (n + 2 < 2); omega)

end

end HigherToposTheory.Examples.LeftExactInfinityCategories
