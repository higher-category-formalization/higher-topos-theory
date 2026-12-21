module

import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import HigherToposTheory.Chapter1.LocalEquivalenceMappingFibrations
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Restriction to the initial vertex of an edge

The strict fiber over the source vertex of the walking isomorphism contains
both its constant edge and its forward isomorphism. Restriction of the other
constant edge gives a different vertex.
-/

open CategoryTheory HomotopicalAlgebra HigherToposTheory Limits MorphismProperty
open MonoidalClosed SSet LeanFormalizations.CompleteSegalSpaces
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

attribute [local instance] kanQuillenModelCategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private abbrev initialVertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private abbrev walking := coherentIso.{0}

private abbrev restrict := eHomWhiskerRight SSet.{0} initialVertex walking

private abbrev chosen := mappingVertexEquiv (Δ[0] : SSet.{0}) walking (SSet.const coherentIso.x₀)

private abbrev other := mappingVertexEquiv (Δ[0] : SSet.{0}) walking (SSet.const coherentIso.x₁)

private abbrev constantEdge := SSet.const coherentIso.x₀ (X := (Δ[1] : SSet.{0}))

private abbrev forwardEdge : (Δ[1] : SSet.{0}) ⟶ walking :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem restrict_vertex (e : (Δ[1] : SSet.{0}) ⟶ walking) :
    mappingVertexEquiv (Δ[1] : SSet.{0}) walking e ≫ restrict =
      mappingVertexEquiv (Δ[0] : SSet.{0}) walking (initialVertex ≫ e) :=
  (mappingVertexEquiv_pre initialVertex e).symm

private theorem forward_src : initialVertex ≫ forwardEdge = SSet.const coherentIso.x₀ := by
  rw [forwardEdge, initialVertex, coherentIso.hom.δ_one_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero]

private theorem forward_tgt :
    stdSimplex.δ (0 : Fin 2) ≫ forwardEdge = SSet.const coherentIso.x₁ := by
  rw [forwardEdge, coherentIso.hom.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

private theorem chosen_ne_other : chosen ≠ other := by
  intro h
  apply coherentIso_x₀_ne_x₁
  have eq := (mappingVertexEquiv _ _).injective h
  simpa only [SSet.yonedaEquiv_const] using congrArg (SSet.yonedaEquiv (X := walking)) eq

private def fiberVertex (e : (Δ[1] : SSet.{0}) ⟶ walking)
    (h : initialVertex ≫ e = SSet.const coherentIso.x₀) :
    (Δ[0] : SSet.{0}) ⟶ pullback restrict chosen :=
  pullback.lift (mappingVertexEquiv _ _ e) (𝟙 _) (by
    rw [restrict_vertex, h, Category.id_comp])

private theorem restrict_trivial : (monomorphisms SSet.{0}).rlp restrict := by
  let : walking.KanComplex := coherentIso_kanComplex
  have he : restrict = (pre initialVertex).app walking :=
    enrichedOrdinaryCategorySelf_eHomWhiskerRight SSet.{0} initialVertex walking
  exact (congrArg (fun f ↦ (monomorphisms SSet.{0}).rlp f) he).mpr
    (SSet.anodyneExtensions.rlp_pre anodyneExtensions_initialVertexStdSimplexOne)

example :
    (monomorphisms SSet.{0}).rlp restrict ∧
      ∃ a b : (Δ[0] : SSet.{0}) ⟶ pullback restrict chosen,
        a ≠ b ∧
        a ≫ pullback.fst restrict chosen = mappingVertexEquiv _ _ constantEdge ∧
        b ≫ pullback.fst restrict chosen = mappingVertexEquiv _ _ forwardEdge ∧
        mappingVertexEquiv _ _ (SSet.const coherentIso.x₁) ≫ restrict = other ∧
        other ≠ chosen := by
  refine ⟨restrict_trivial, fiberVertex constantEdge (by simp), fiberVertex forwardEdge forward_src,
    ?_, pullback.lift_fst _ _ _, pullback.lift_fst _ _ _, ?_, chosen_ne_other.symm⟩
  · intro h
    have he := congrArg (· ≫ pullback.fst restrict chosen) h
    have eq : constantEdge = forwardEdge := (mappingVertexEquiv _ _).injective
      (by simpa [fiberVertex] using he)
    have ht := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) eq
    rw [forward_tgt] at ht
    exact chosen_ne_other (by
      simpa [constantEdge, SSet.comp_const] using congrArg (mappingVertexEquiv _ _) ht)
  · simp only [restrict_vertex, SSet.comp_const, other]

example (T : SimplicialTensorCotensor (C := SSet.{0})) (hT : T.IsModelCompatible) :
    (monomorphisms SSet.{0}).rlp restrict := by
  let Q := (weakEquivalences SSet.{0}).Q
  let S := MorphismProperty.ofHoms (fun _ : Unit ↦ Q.map initialVertex)
  have hcof (K : SSet.{0}) : IsCofibrant K :=
    (isCofibrant_iff K).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  have hL : IsLeftProper SSet.{0} := isLeftProper_of_all_cofibrant _ hcof
  let : Cofibration initialVertex := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
  have h : IsDerivedLocalEquivalence T hT S (Q.map initialVertex) := by
    intro K _ hK
    exact hK _ ⟨()⟩
  let : IsFibrant walking := (isFibrant_iff walking).2 coherentIso_kanComplex
  exact (isDerivedLocalEquivalence_iff_mapping_trivialKanFibration T hT hL S initialVertex).1 h walking
    (by
      let F := derivedMappingInto T hT walking
      have hF : S.IsInvertedBy F.rightOp := by
        rintro _ _ _ ⟨⟨⟩⟩
        let : IsCofibrant (Δ[0] : SSet.{0}) := hcof _
        let : IsCofibrant (Δ[1] : SSet.{0}) := hcof _
        let : Fibration restrict := (SSet.modelCategoryQuillen.fibration_iff restrict).2
          (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ restrict_trivial)
        have : IsIso (F.map (Q.map initialVertex).op) :=
          (isIso_derivedMappingInto_map_iff T hT walking initialVertex).2
            ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration restrict).1
              restrict_trivial)
        exact inferInstanceAs (IsIso (F.map (Q.map initialVertex).op).op)
      simpa only [IsFibrantMappingLocal, Functor.rightOp_leftOp_eq] using hF.leftOp)

end
