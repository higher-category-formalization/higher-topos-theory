module

import HigherToposTheory.Chapter1.EnrichedPresheafEmbedding
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Concrete witnesses for the ambient enriched presheaf embedding (HTT Remark 1.2.6.2)

On the walking-arrow simplicial category `B` whose forward hom is `K := nerve WalkingParallelPair`:

1. **Positive all-degree discriminating witness**: Two distinct `1`-simplices
   `leftSimplex ≠ rightSimplex` in `K` with identical `0`- and `1`-faces map via the enriched
   Yoneda isomorphism `(representableDiagramEnrichedHomIso B Wsrc Wtgt).inv` to two distinct
   `1`-simplices in the literal Book equalizer `diagramEnrichedHom` with identical faces whose
   images under `.hom` recover `leftSimplex` and `rightSimplex`.
2. **Projective cofibrancy & fibrancy**: In the mounted projective Kan–Quillen model structure
   (`SimplicialPresheafDiagram.exists_projectiveModelCategory B`), both representables
   `representableDiagram B Wsrc` and `representableDiagram B Wtgt` are projectively cofibrant,
   and `representableDiagram B Wsrc` is projectively fibrant (its values are `𝟙_ SSet` and
   `⊥_ SSet`, both Kan complexes).
3. **Negative control (fibrancy boundary)**: `representableDiagram B Wtgt` is NOT projectively
   fibrant, because its value at `Wsrc` is `nerve WalkingParallelPair`, which fails `KanComplex`
   because the non-invertible morphism `WalkingParallelPairHom.left : zero ⟶ one` has no inverse
   in `WalkingParallelPair`.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedPresheafEmbedding HigherToposTheory.SimplicialPresheafDiagram
open scoped Simplicial

namespace HigherToposTheory.Examples.EnrichedPresheafEmbedding

noncomputable section

local instance (A : SSet.{0}) : (tensorRight A).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight A)

local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}

private abbrev K : SSet.{0} := nerve WalkingParallelPair

private abbrev W := WalkingArrow.Obj.{0} K

private abbrev B : SmallSimplicialCategory.{0} := EnrichedCat.of SSet.{0} W

private abbrev Wsrc : B := WalkingArrow.Obj.source

private abbrev Wtgt : B := WalkingArrow.Obj.target

private def homLabel {a b : WalkingParallelPair} (f : a ⟶ b) : Nat :=
  match f with
  | .left => 0
  | .right => 1
  | .id _ => 2

private abbrev leftSimplex : K _⦋1⦌ :=
  ComposableArrows.mk₁ (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)

private abbrev rightSimplex : K _⦋1⦌ :=
  ComposableArrows.mk₁ (WalkingParallelPairHom.right : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)

private theorem leftSimplex_ne_rightSimplex : leftSimplex ≠ rightSimplex := by
  intro h
  have h' := congrArg (fun q : K _⦋1⦌ ↦ homLabel (q.map' 0 1)) h
  simp [leftSimplex, rightSimplex, homLabel] at h'

private theorem equal_faces (k : Fin 2) : K.δ k leftSimplex = K.δ k rightSimplex := by
  fin_cases k <;> apply ComposableArrows.ext₀ <;> rfl

/-- Positive all-degree discriminating witness: the two parallel `1`-simplices of
`nerve WalkingParallelPair` (with identical endpoints) map to distinct `1`-simplices with
identical faces in the literal Book equalizer `diagramEnrichedHom`. -/
example :
    ∃ s t : (diagramEnrichedHom (representablePresheaf B Wsrc) (representablePresheaf B Wtgt)) _⦋1⦌,
      s ≠ t ∧
      (∀ i : Fin 2,
        (diagramEnrichedHom (representablePresheaf B Wsrc) (representablePresheaf B Wtgt)).δ i s =
          (diagramEnrichedHom (representablePresheaf B Wsrc) (representablePresheaf B Wtgt)).δ i t) ∧
      (representableDiagramEnrichedHomIso B Wsrc Wtgt).hom.app (op ⦋1⦌) s = leftSimplex ∧
      (representableDiagramEnrichedHomIso B Wsrc Wtgt).hom.app (op ⦋1⦌) t = rightSimplex := by
  let E := representableDiagramEnrichedHomIso B Wsrc Wtgt
  let edge (k : K _⦋1⦌) := E.inv.app (op ⦋1⦌) k
  have hRet (k : K _⦋1⦌) : E.hom.app (op ⦋1⦌) (edge k) = k :=
    (E.app (op ⦋1⦌)).toEquiv.apply_symm_apply k
  refine ⟨edge leftSimplex, edge rightSimplex, ?_, ?_, hRet leftSimplex, hRet rightSimplex⟩
  · intro hEq
    exact leftSimplex_ne_rightSimplex
      ((hRet leftSimplex).symm.trans ((congrArg (E.hom.app (op ⦋1⦌)) hEq).trans (hRet rightSimplex)))
  · intro i
    have hn (k : K _⦋1⦌) := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
      (E.inv.naturality (SimplexCategory.δ i).op) k
    exact (hn leftSimplex).symm.trans ((congrArg (E.inv.app _) (equal_faces i)).trans (hn rightSimplex))

private theorem not_kanComplex_nerve_walkingParallelPair : ¬ K.KanComplex := by
  intro _
  let e := nerve.edgeMk (C := WalkingParallelPair)
    (WalkingParallelPairHom.left : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)
  have hm : e.edge ∈ (equivalenceCore K).obj (op ⦋1⦌) :=
    range_le_equivalenceCore_of_kanComplex (𝟙 _) _ ⟨e.edge, rfl⟩
  obtain ⟨inv⟩ := hm (𝟙 ⦋1⦌)
  let ei : e.InvStruct := inv.ofEq rfl
  have hinv : WalkingParallelPair.one ⟶ WalkingParallelPair.zero := by
    simpa using nerve.homEquiv ei.inv
  change WalkingParallelPairHom WalkingParallelPair.one WalkingParallelPair.zero at hinv
  cases hinv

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

/-- Projective cofibrancy and fibrancy witness with negative control: in the mounted projective
Kan–Quillen model structure on `SimplicialPresheafDiagram B`, both representables
`representableDiagram B Wsrc` and `representableDiagram B Wtgt` are projectively cofibrant,
`representableDiagram B Wsrc` is projectively fibrant, and `representableDiagram B Wtgt` is NOT
projectively fibrant. -/
example :
    ∃ M : ModelCategory (SimplicialPresheafDiagram B), letI := M
      IsCofibrant (representableDiagram B Wsrc) ∧
      IsCofibrant (representableDiagram B Wtgt) ∧
      IsFibrant (representableDiagram B Wsrc) ∧
      ¬ IsFibrant (representableDiagram B Wtgt) := by
  obtain ⟨M, hC, _, hF⟩ := exists_projectiveModelCategory B
  let := M
  refine ⟨M,
    isCofibrant_representableDiagram_of_projectiveModel B hC Wsrc,
    isCofibrant_representableDiagram_of_projectiveModel B hC Wtgt,
    (isFibrant_representableDiagram_iff_of_projectiveModel B hF Wsrc).2 ?_, ?_⟩
  · rintro (_ | _)
    · exact kanComplex_unit
    · exact kanComplex_initial
  · intro hFib
    exact not_kanComplex_nerve_walkingParallelPair
      ((isFibrant_representableDiagram_iff_of_projectiveModel B hF Wtgt).1 hFib Wsrc)

end

end HigherToposTheory.Examples.EnrichedPresheafEmbedding
