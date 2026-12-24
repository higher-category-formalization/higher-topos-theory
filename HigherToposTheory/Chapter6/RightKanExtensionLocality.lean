module

public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.EffectiveGroupoidResolution
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Right Kan extensions and local equivalences

Let `P` be a full subcategory of an ∞-category `B`, and let `F : B ⟶ C` be a right Kan extension of
its restriction to `P`
([HTT Definition 4.3.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=289),
April 2017).

* `isIso_nativePrecomposition_of_isIso_restriction`: a morphism `f` of `Fun(B, C)` whose
  restriction to `P` is an equivalence induces an equivalence on mapping spaces into `F`. Indeed
  `Map(G, F)` is `Map(G|_P, F|_P)` (HTT Proposition 4.3.2.17).
* `isPointwiseRightKan_of_isFinal`: let the complement of `P` be closed under targets of
  morphisms, and let the values of `F` on the complement be final. Then `F` is a right Kan
  extension of its restriction to `P`. For `x` outside `P` no object of `P` receives a morphism
  from `x`, so the value of the Kan extension at `x` is the limit of the empty diagram.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Locality

open LocalEquivalences GroupoidResolution

private abbrev W := simplicialGeometricWeakEquivalences.{u}

private theorem isIso_nativePrecomposition_iff {X : SSet.{u}} [X.Quasicategory] (z : X _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsIso (nativePrecomposition z f) ↔
      W (sectionSpaceRestriction (stdSimplex.δ (1 : Fin 2)) (mappingProjection z) f) := by
  refine (isIso_reverseEdgeTransport_iff_geometricRestriction _ _ f).trans ?_
  exact (geometric_sectionSpaceRestriction_iff_of_targetIso
    (simplicialOvercategoryIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))
    (simplicialOvercategoryIsoShared_projection _) f _).symm

private theorem isIso_nativePrecomposition_iff_precomposition {X : SSet.{u}} [X.Quasicategory]
    (z : X _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsIso (nativePrecomposition z f) ↔ IsIso (precomposition f z) := by
  refine (isIso_nativePrecomposition_iff z f).trans
    ((isIso_reverseEdgeTransport_iff_geometricRestriction _
      (mappingProjection_rightFibrations z) f).symm.trans ?_)
  rw [isIso_reverseEdgeTransport_iff_geometric,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact (isIso_comp_right_iff _ _).symm

/-- Let `F` be a right Kan extension of its restriction to a full subcategory. A morphism of
functors which becomes invertible on the subcategory is seen by `F` as an equivalence. -/
theorem isIso_nativePrecomposition_of_isIso_restriction {B C : SSet.{u}} [B.Quasicategory]
    [C.Quasicategory] (P : ObjectProperty B.HomotopyCategory) {F : B ⟶ C}
    (hF : IsPointwiseRightKan P F) (f : (Δ[1] : SSet.{u}) ⟶ (ihom B).obj C)
    (h : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (f ≫ (MonoidalClosed.pre (fullSubcategory B P).ι).app C))))) :
    let _ : ((ihom B).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
    IsIso (nativePrecomposition (functionSpaceVertexEquiv B C F) f) := by
  intro _
  let : ((ihom (fullSubcategory B P : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine (isIso_nativePrecomposition_iff_precomposition _ f).2 ?_
  refine (precomposition_isIso_iff_of_geometric_restriction
    ((MonoidalClosed.pre (fullSubcategory B P).ι).app C) _ f fun i ↦ ?_).2
      (isIso_precomposition_of_iso_edge _ h _)
  obtain ⟨X, hX⟩ := (functionSpaceVertexEquiv B C).surjective
    (SSet.yonedaEquiv (stdSimplex.δ i ≫ f))
  rw [← hX]
  exact geometric_rightMappingSpace_pre_of_pointwiseRightKan P X F hF

end Locality

section FinalValues

open PointwiseKanExtension

private theorem nonempty_edge_of_rightCommaLink {B : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory)
    (x : B _⦋0⦌) (k : (rightCommaLink P x) _⦋0⦌) :
    ∃ y : B _⦋0⦌, P (HomotopyCategory.mk y) ∧ Nonempty (B.Edge x y) := by
  let i := (fullSubcategory B P).ι
  let σ : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm x
  let y := (coLinkProjection i σ).app (op ⦋0⦌) k
  let k' : (Δ[0] : SSet.{u}) ⟶ rightCommaLink P x := SSet.yonedaEquiv.symm k
  let E : (Δ[1] : SSet.{u}) ⟶ B := (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k') ≫ coLinkEvaluation i σ
  have h₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (0 : Fin 2) =
      AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ from by decide)
  have h₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    exact congrArg (stdSimplex.{u}.map) (show SimplexCategory.δ (1 : Fin 2) =
      AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ from by decide)
  have hE₁ : stdSimplex.δ (1 : Fin 2) ≫ E = σ := by
    rw [reassoc_of% h₁, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
    exact coLinkEvaluation_inl i σ
  have hE₀ : stdSimplex.δ (0 : Fin 2) ≫ E = k' ≫ coLinkProjection i σ ≫ i := by
    rw [reassoc_of% h₀, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      coLinkEvaluation_inr]
  refine ⟨y.1, (mem_fullSubcategory_obj_zero P y.1).1 y.2,
    ⟨SSet.Edge.mk (SSet.yonedaEquiv E) ?_ ?_⟩⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hE₁, Equiv.apply_symm_apply]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hE₀, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- A functor whose values off a full subcategory `P` are final is a right Kan extension of its
restriction to `P`, if no morphism leads from an object off `P` to an object of `P`. -/
theorem isPointwiseRightKan_of_isFinal {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ C)
    (hP : ∀ {x y : B _⦋0⦌}, B.Edge x y → P (HomotopyCategory.mk y) → P (HomotopyCategory.mk x))
    (hF : ∀ x : B _⦋0⦌, ¬ P (HomotopyCategory.mk x) → IsFinal C (F.app (op ⦋0⦌) x)) :
    IsPointwiseRightKan P F := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) :=
    (quasicategory_iff_innerFibration C).1 inferInstance
  intro x
  by_cases hx : P (HomotopyCategory.mk x)
  · refine (isRelativeLimitDiagram_terminal_iff _).1
      (isRelativeLimitDiagram_inducedRightCommaCone_of_included P (terminal.from C) F x ?_)
    rwa [vertexAt_zero]
  · refine isLimitDiagram_of_forall_isFinal _ fun z ↦ ?_
    rcases simplicialJoin_vertex_mem_range _ _ z with ⟨w, rfl⟩ | ⟨k, rfl⟩
    · have h : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm w ≫ simplicialJoinInl _ _) ≫
          inducedRightCommaCone P F x) = F.app (op ⦋0⦌) x := by
        rw [Category.assoc, inducedRightCommaCone, coLinkEvaluation_inl_assoc,
          SSet.yonedaEquiv_symm_zero x, SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const]
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      exact h ▸ hF x hx
    · obtain ⟨y, hy, ⟨e⟩⟩ := nonempty_edge_of_rightCommaLink P x k
      exact absurd (hP e hy) hx

end FinalValues

end

end HigherToposTheory
