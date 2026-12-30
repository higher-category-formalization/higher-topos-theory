module

import HigherToposTheory.Chapter1.EnrichedPresheafEmbeddingComplete
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Concrete witnesses for the simplicial model category embedding (HTT Remark 1.2.6.2)

Exercises the exported theorems of
`HigherToposTheory.Chapter1.EnrichedPresheafEmbeddingComplete` on non-trivial Book objects:

1. **Positive witness 1 (non-discrete locally Kan simplicial category → bifibrant embedding
   into a combinatorial simplicial model category)**:
   On the walking-arrow simplicial category `B_kan` whose forward hom is the non-discrete Kan
   complex `SSet.coherentIso.{0}`, `exists_fullyFaithful_simplicialModelEmbedding B_kan` and
   `exists_simplicialModelCategory_simplicialPresheafCategory B_kan` equip
   `SimplicialPresheafCategory B_kan` with both projective and injective combinatorial
   simplicial model structures; every representable `(enrichedYonedaEmbedding B_kan).obj a` is
   projectively bifibrant and injectively cofibrant; and the all-degree isomorphism
   `(enrichedYonedaEmbedding B_kan).map .source .target` separates the two distinct vertices
   `0 ≠ 1` of `SSet.coherentIso.{0}`.
2. **Positive witness 2 (bifibrant embedding + non-monomorphic coherent-diagram straightening)**:
   On `I := discreteSimplicialCategory (Cat.of (ULift.{0} (Fin 3)))` and
   `B_ord := discreteSimplicialCategory (Cat.of (ULift.{0} (Fin 2)))` with the non-monomorphic,
   non-constant collapse map `collapseMap : N(I) ⟶ N(B_ord)` (`¬ Mono collapseMap` and
   `collapseMap (vertex 1) ≠ collapseMap (vertex 2)`),
   `exists_simplicialModelEmbedding_and_strictCoherentDiagram` produces simultaneously the
   bifibrant combinatorial simplicial model category embedding of `B_ord` and a strict
   enriched diagram `Q : I ⟶ C` straightening `collapseMap` along a categorical equivalence
   `j : N(B_ord) ⟶ N(C)`.
3. **Negative control (non-Kan hom breaks projective fibrancy while preserving cofibrancy)**:
   On the walking-arrow simplicial category `B_nonKan` whose forward hom is
   `nerve WalkingParallelPair`, `SimplicialPresheafCategory B_nonKan` still admits both
   projective and injective combinatorial simplicial model structures, both representables are
   projectively and injectively cofibrant, `(enrichedYonedaEmbedding B_nonKan).obj .source` is
   projectively fibrant, and `(enrichedYonedaEmbedding B_nonKan).obj .target` is NOT
   projectively fibrant (since `¬ (nerve WalkingParallelPair).KanComplex`).
4. **Downstream symbolic-universe check**:
   `exists_fullyFaithful_simplicialModelEmbedding` elaborates cleanly at a symbolic universe `u`
   from a normal downstream `module`.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
open Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedPresheafEmbedding
open HigherToposTheory.EnrichedPresheafEmbeddingComplete
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.EnrichedPresheafEmbeddingComplete

noncomputable section

private theorem kanComplex_unit : (𝟙_ SSet.{0}).KanComplex :=
  (kanComplex_iff_hornFilling (𝟙_ SSet.{0})).2 fun _ _ _ ↦
    ⟨CartesianMonoidalCategory.toUnit _, CartesianMonoidalCategory.toUnit_unique _ _⟩

private theorem kanComplex_initial : (⊥_ SSet.{0}).KanComplex := by
  refine (kanComplex_iff_hornFilling (⊥_ SSet.{0})).2 fun n i f ↦ ?_
  let v : ⊥_ SSet.{0} ⟶ (Functor.const _).obj PEmpty.{1} := initial.to _
  let j : Fin (n + 2) := if i = 0 then 1 else 0
  have hj : j ≠ i := by
    by_cases h : i = 0
    · simp [j, h]
    · simp [j, h, Ne.symm h]
  let x : (Δ[n + 1] : SSet.{0}) _⦋0⦌ :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i)
  have hx : x ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨a, ha⟩
    exact hj ha.symm
  exact (v.app (op ⦋0⦌) (f.app (op ⦋0⦌) ⟨x, hx⟩)).elim

/-! ### Positive witness 1: non-discrete locally Kan walking-arrow category -/

private abbrev B_kan : SmallSimplicialCategory.{0} :=
  EnrichedCat.of SSet.{0} (WalkingArrow.Obj.{0} SSet.coherentIso.{0})

private theorem B_kan_locallyKan (x y : B_kan) : (x ⟶[SSet.{0}] y).KanComplex := by
  cases x <;> cases y
  · exact kanComplex_unit
  · exact coherentIso_kanComplex
  · exact kanComplex_initial
  · exact kanComplex_unit

private abbrev J_v0 : SSet.coherentIso.{0} _⦋0⦌ :=
  ComposableArrows.mk₀ (WalkingIso.zero : WalkingIso)

private abbrev J_v1 : SSet.coherentIso.{0} _⦋0⦌ :=
  ComposableArrows.mk₀ (WalkingIso.one : WalkingIso)

private theorem J_v0_ne_J_v1 : J_v0 ≠ J_v1 := by
  intro h
  have h' := congrArg (fun q : SSet.coherentIso.{0} _⦋0⦌ ↦ q.obj 0) h
  change WalkingIso.zero = WalkingIso.one at h'
  cases h'

/-- Positive witness 1: on the non-discrete locally Kan simplicial category `B_kan` (forward hom
`SSet.coherentIso.{0}`), `SimplicialPresheafCategory B_kan` admits both projective and
injective combinatorial simplicial model structures, every representable is projectively
bifibrant and injectively cofibrant, and the enriched Yoneda hom isomorphism separates the
two distinct vertices `J_v0 ≠ J_v1` of `SSet.coherentIso.{0}`. -/
example :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    let D := SimplicialPresheafCategory B_kan
    ∃ (P M : ModelCategory D) (I_P J_P K_M L_M : MorphismProperty D)
      (_ : IsSmall.{0} I_P) (_ : IsSmall.{0} J_P)
      (_ : IsSmall.{0} K_M) (_ : IsSmall.{0} L_M),
      IsLocallyPresentable.{0} D ∧
      (letI := P
       cofibrations D = weakSaturation.{0} I_P ∧
       trivialCofibrations D = weakSaturation.{0} J_P ∧
       IsSimplicialModelCategory.{0} D ∧
       (∀ a : B_kan, IsCofibrant ((enrichedYonedaEmbedding B_kan).obj a) ∧
         IsFibrant ((enrichedYonedaEmbedding B_kan).obj a))) ∧
      (letI := M
       cofibrations D = weakSaturation.{0} K_M ∧
       trivialCofibrations D = weakSaturation.{0} L_M ∧
       IsSimplicialModelCategory.{0} D ∧
       (∀ a : B_kan, IsCofibrant ((enrichedYonedaEmbedding B_kan).obj a))) ∧
      IsIso ((enrichedYonedaEmbedding B_kan).map WalkingArrow.Obj.source WalkingArrow.Obj.target) ∧
      SimplicialFunctor.IsFullyFaithful (enrichedYonedaEmbedding B_kan) ∧
      ((enrichedYonedaEmbedding B_kan).map WalkingArrow.Obj.source WalkingArrow.Obj.target).app
        (op ⦋0⦌) J_v0 ≠
      ((enrichedYonedaEmbedding B_kan).map WalkingArrow.Obj.source WalkingArrow.Obj.target).app
        (op ⦋0⦌) J_v1 := by
  let := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  obtain ⟨P, I_P, J_P, hIP, hJP, hLP, hCofP, hTrivP, hSimpP, hIso, hCofRep, hFibRep⟩ :=
    exists_fullyFaithful_simplicialModelEmbedding B_kan
  obtain ⟨_, M, K_M, L_M, hKM, hLM, _, _, hM⟩ :=
    exists_simplicialModelCategory_simplicialPresheafCategory B_kan
  refine ⟨P, M, I_P, J_P, K_M, L_M, hIP, hJP, hKM, hLM, hLP, ?_, ?_, hIso .source .target,
    isFullyFaithful_enrichedYonedaEmbedding B_kan, ?_⟩
  · let := P
    exact ⟨hCofP, hTrivP, hSimpP, fun a ↦ ⟨hCofRep a, (hFibRep a).2 (fun x ↦ B_kan_locallyKan x a)⟩⟩
  · let := M
    exact ⟨hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.2,
      fun a ↦ isCofibrant_enrichedYonedaEmbedding_of_injective B_kan hM.1 a⟩
  · intro hEq
    let := isIso_enrichedYonedaEmbedding_map B_kan WalkingArrow.Obj.source WalkingArrow.Obj.target
    have hInj := (mono_iff_injective
      (((enrichedYonedaEmbedding B_kan).map WalkingArrow.Obj.source WalkingArrow.Obj.target).app
        (op ⦋0⦌))).1
      ((NatTrans.mono_iff_mono_app _).1 inferInstance (op ⦋0⦌))
    exact J_v0_ne_J_v1 (hInj hEq)

/-! ### Positive witness 2: bifibrant embedding + non-monomorphic straightening -/

private abbrev I_fin3 : SmallSimplicialCategory.{0} :=
  discreteSimplicialCategory (Cat.of (ULift.{0} (Fin 3)))

private abbrev B_fin2 : SmallSimplicialCategory.{0} :=
  discreteSimplicialCategory (Cat.of (ULift.{0} (Fin 2)))

private theorem discrete_locallyKan {C : Type} [SmallCategory C]
    (a b : discreteSimplicialCategory (Cat.of C)) : (a ⟶[SSet.{0}] b).KanComplex := by
  let A : Type := (show C from a) ⟶ (show C from b)
  let e : (a ⟶[SSet.{0}] b) ≅ (SimplicialObject.const (Type 0)).obj A :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro d d' f
      simp only [Iso.refl_hom]
      apply ConcreteCategory.hom_ext
      exact discreteSimplicialHom_restrict f)
  have : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{0}).of_isIso _)
  exact isFibrant_of_fibration e.hom

private instance (a b : I_fin3) : (a ⟶[SSet.{0}] b).KanComplex := discrete_locallyKan a b
private instance (a b : B_fin2) : (a ⟶[SSet.{0}] b).KanComplex := discrete_locallyKan a b

private def nerveFin3 : simplicialNerveFunctor.obj I_fin3 ≅ (Δ[2] : SSet.{0}) :=
  (discreteSimplicialNerveIso _).symm ≪≫ (stdSimplex.isoNerve 2).symm

private def nerveFin2 : simplicialNerveFunctor.obj B_fin2 ≅ (Δ[1] : SSet.{0}) :=
  (discreteSimplicialNerveIso _).symm ≪≫ (stdSimplex.isoNerve 1).symm

private def collapseMap :
    simplicialNerveFunctor.obj I_fin3 ⟶ simplicialNerveFunctor.obj B_fin2 :=
  nerveFin3.hom ≫ stdSimplex.σ (0 : Fin 2) ≫ nerveFin2.inv

private def fin3Vertex (i : Fin 3) : (simplicialNerveFunctor.obj I_fin3) _⦋0⦌ :=
  nerveFin3.inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

private theorem collapseMap_not_mono : ¬ Mono collapseMap := by
  intro hMono
  have h01 : collapseMap.app (op ⦋0⦌) (fin3Vertex 0) =
      collapseMap.app (op ⦋0⦌) (fin3Vertex 1) := by
    have hc (i : Fin 3) :
        collapseMap.app (op ⦋0⦌) (fin3Vertex i) =
          nerveFin2.inv.app (op ⦋0⦌)
            ((stdSimplex.σ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
      have hcomp : nerveFin3.inv ≫ collapseMap = stdSimplex.σ (0 : Fin 2) ≫ nerveFin2.inv := by
        simp [collapseMap]
      exact congrArg (fun φ : (Δ[2] : SSet.{0}) ⟶ _ ↦
        φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) hcomp
    rw [hc 0, hc 1]
    rfl
  have hInj := (mono_iff_injective (collapseMap.app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app collapseMap).1 hMono (op ⦋0⦌))
  have hv := hInj h01
  have hN3Inj := (mono_iff_injective (nerveFin3.inv.app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app nerveFin3.inv).1 inferInstance (op ⦋0⦌))
  exact (by decide : (0 : Fin 3) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective (hN3Inj hv))

private theorem collapseMap_moves :
    collapseMap.app (op ⦋0⦌) (fin3Vertex 1) ≠ collapseMap.app (op ⦋0⦌) (fin3Vertex 2) := by
  have hc (i : Fin 3) :
      collapseMap.app (op ⦋0⦌) (fin3Vertex i) =
        nerveFin2.inv.app (op ⦋0⦌)
          ((stdSimplex.σ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
    have hcomp : nerveFin3.inv ≫ collapseMap = stdSimplex.σ (0 : Fin 2) ≫ nerveFin2.inv := by
      simp [collapseMap]
    exact congrArg (fun φ : (Δ[2] : SSet.{0}) ⟶ _ ↦
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) hcomp
  rw [hc 1, hc 2]
  intro hEq
  have hN2Inj := (mono_iff_injective (nerveFin2.inv.app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app nerveFin2.inv).1 inferInstance (op ⦋0⦌))
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg stdSimplex.obj₀Equiv (hN2Inj hEq))

/-- Positive witness 2: on the non-monomorphic, non-constant diagram `collapseMap : N(I_fin3) ⟶
N(B_fin2)`, `exists_simplicialModelEmbedding_and_strictCoherentDiagram` produces simultaneously
the bifibrant combinatorial simplicial model category embedding of `B_fin2` and a strict
enriched functor `Q : I_fin3 ⟶ C` straightening `collapseMap` along a categorical equivalence
`j : N(B_fin2) ⟶ N(C)`. -/
example :
    ¬ Mono collapseMap ∧
    collapseMap.app (op ⦋0⦌) (fin3Vertex 1) ≠ collapseMap.app (op ⦋0⦌) (fin3Vertex 2) ∧
    (letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
     let D := SimplicialPresheafCategory B_fin2
     ∃ (P : ModelCategory D) (I_D J_D : MorphismProperty D)
       (_ : IsSmall.{0} I_D) (_ : IsSmall.{0} J_D),
       IsLocallyPresentable.{0} D ∧
       (letI := P
        cofibrations D = weakSaturation.{0} I_D ∧
        trivialCofibrations D = weakSaturation.{0} J_D ∧
        IsSimplicialModelCategory.{0} D ∧
        (∀ a b : B_fin2, IsIso ((enrichedYonedaEmbedding B_fin2).map a b)) ∧
        (∀ a : B_fin2, IsCofibrant ((enrichedYonedaEmbedding B_fin2).obj a) ∧
          IsFibrant ((enrichedYonedaEmbedding B_fin2).obj a)))) ∧
    (∃ (C : SmallSimplicialCategory.{0}) (_ : ∀ a b : C, (a ⟶[SSet.{0}] b).KanComplex)
      (Q : I_fin3 ⟶ C)
      (j : simplicialNerveFunctor.obj B_fin2 ⟶ simplicialNerveFunctor.obj C),
      SimplicialMap.IsCategoricalEquivalence j ∧
      AreHomotopic (collapseMap ≫ j) (simplicialNerveFunctor.map Q)) := by
  obtain ⟨hEmb, hStrict⟩ :=
    exists_simplicialModelEmbedding_and_strictCoherentDiagram I_fin3 B_fin2 collapseMap
  exact ⟨collapseMap_not_mono, collapseMap_moves, hEmb, hStrict⟩

/-! ### Negative control: non-Kan forward hom breaks projective fibrancy -/

private abbrev B_nonKan : SmallSimplicialCategory.{0} :=
  EnrichedCat.of SSet.{0} (WalkingArrow.Obj.{0} (nerve WalkingParallelPair))

private theorem not_kanComplex_nerve_walkingParallelPair :
    ¬ (nerve WalkingParallelPair).KanComplex := by
  intro _
  let e := nerve.edgeMk (C := WalkingParallelPair)
    (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)
  have hm : e.edge ∈ (equivalenceCore (nerve WalkingParallelPair)).obj (op ⦋1⦌) :=
    range_le_equivalenceCore_of_kanComplex (𝟙 _) _ ⟨e.edge, rfl⟩
  obtain ⟨inv⟩ := hm (𝟙 ⦋1⦌)
  let ei : e.InvStruct := inv.ofEq rfl
  have hinv : WalkingParallelPair.one ⟶ WalkingParallelPair.zero := by
    simpa using nerve.homEquiv ei.inv
  change WalkingParallelPairHom WalkingParallelPair.one WalkingParallelPair.zero at hinv
  cases hinv

/-- Negative control: on `B_nonKan` (walking arrow with forward hom `nerve WalkingParallelPair`),
`SimplicialPresheafCategory B_nonKan` still admits both projective and injective combinatorial
simplicial model structures, both representables are projectively and injectively cofibrant,
`(enrichedYonedaEmbedding B_nonKan).obj .source` is projectively fibrant, and
`(enrichedYonedaEmbedding B_nonKan).obj .target` is NOT projectively fibrant. -/
example :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
    let D := SimplicialPresheafCategory B_nonKan
    ∃ (P M : ModelCategory D),
      IsLocallyPresentable.{0} D ∧
      (letI := P
       IsSimplicialModelCategory.{0} D ∧
       IsCofibrant ((enrichedYonedaEmbedding B_nonKan).obj WalkingArrow.Obj.source) ∧
       IsCofibrant ((enrichedYonedaEmbedding B_nonKan).obj WalkingArrow.Obj.target) ∧
       IsFibrant ((enrichedYonedaEmbedding B_nonKan).obj WalkingArrow.Obj.source) ∧
       ¬ IsFibrant ((enrichedYonedaEmbedding B_nonKan).obj WalkingArrow.Obj.target)) ∧
      (letI := M
       IsSimplicialModelCategory.{0} D ∧
       IsCofibrant ((enrichedYonedaEmbedding B_nonKan).obj WalkingArrow.Obj.source) ∧
       IsCofibrant ((enrichedYonedaEmbedding B_nonKan).obj WalkingArrow.Obj.target)) := by
  let := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
  obtain ⟨P, M, _, _, _, _, hLP, hP, hM⟩ :=
    exists_simplicialModelCategory_simplicialPresheafCategory B_nonKan
  refine ⟨P, M, hLP, ?_, ?_⟩
  · let := P
    refine ⟨hP.2.2.2.2.2.2,
      isCofibrant_enrichedYonedaEmbedding_of_projective B_nonKan hP.1 .source,
      isCofibrant_enrichedYonedaEmbedding_of_projective B_nonKan hP.1 .target,
      (isFibrant_enrichedYonedaEmbedding_iff_of_projective B_nonKan hP.2.2.1 .source).2 ?_, ?_⟩
    · rintro (_ | _)
      · exact kanComplex_unit
      · exact kanComplex_initial
    · intro hFib
      exact not_kanComplex_nerve_walkingParallelPair
        ((isFibrant_enrichedYonedaEmbedding_iff_of_projective B_nonKan hP.2.2.1 .target).1
          hFib .source)
  · let := M
    exact ⟨hM.2.2.2.2.2.2,
      isCofibrant_enrichedYonedaEmbedding_of_injective B_nonKan hM.1 .source,
      isCofibrant_enrichedYonedaEmbedding_of_injective B_nonKan hM.1 .target⟩

/-! ### Downstream symbolic-universe ergonomics check -/

universe u

/-- Symbolic-universe check: `exists_fullyFaithful_simplicialModelEmbedding` elaborates cleanly
at a symbolic universe `u` from a normal downstream `module`. -/
example (B : SmallSimplicialCategory.{u}) :
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
    let D := SimplicialPresheafCategory B
    ∃ (P : ModelCategory D) (I_D J_D : MorphismProperty D)
      (_ : IsSmall.{u} I_D) (_ : IsSmall.{u} J_D),
      IsLocallyPresentable.{u} D ∧
      (letI := P
       cofibrations D = weakSaturation.{u} I_D ∧
       trivialCofibrations D = weakSaturation.{u} J_D ∧
       IsSimplicialModelCategory.{u} D ∧
       (∀ a b : B, IsIso ((enrichedYonedaEmbedding B).map a b)) ∧
       (∀ a : B, IsCofibrant ((enrichedYonedaEmbedding B).obj a)) ∧
       (∀ a : B, IsFibrant ((enrichedYonedaEmbedding B).obj a) ↔
         ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex)) :=
  exists_fullyFaithful_simplicialModelEmbedding B

end

end HigherToposTheory.Examples.EnrichedPresheafEmbeddingComplete
