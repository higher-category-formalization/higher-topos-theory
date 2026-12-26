module

import HigherToposTheory.Chapter7.VerdierMarkedComparison
import all HigherToposTheory.Chapter7.VerdierBasepoint
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import all Examples.VerdierBasepoint
import Examples.HypercoverFiniteRefinement

/-! The local comparison in both degrees at an original moving global point. -/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace HigherToposTheory.VerdierMarkedComparisonExample

open HypercoverIndex HypercoverFiniteRefinement LocalModelStructure VerdierClasses
open VerdierBasepointExample

noncomputable section

attribute [local instance] kanQuillenModelCategory

private abbrev J₀ : GrothendieckTopology Site := ⊥

private theorem coefficient_fibrant (M : ModelCategory (Siteᵒᵖ ⥤ SSet))
    (hc : letI := M; cofibrations (Siteᵒᵖ ⥤ SSet) = injectiveCofibrations Siteᵒᵖ SSet) :
    letI := M; IsFibrant G := by
  let := M
  rw [isFibrant_iff, fibration_iff, ← trivialCofibrations_rlp]
  intro A B i hi
  have hi' := hi.1
  rw [hc, injectiveCofibrations_iff] at hi'
  have hm : Mono (i.app (op base)) :=
    (SSet.modelCategoryQuillen.cofibration_iff _).1 (hi' (op base))
  constructor
  intro g b _
  have sq : CommSq (g.app (op base)) (i.app (op base)) (terminal.from Y) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let := rlp_terminal_from_nerveCodiscrete Bool (i.app (op base)) hm
  let τ (T : Siteᵒᵖ) : T ⟶ op base := (Codiscrete.iso base T.unop).hom.op
  let l : B ⟶ G :=
    { app := fun T => B.map (τ T) ≫ sq.lift
      naturality := by
        intro T U e
        change B.map e ≫ B.map (τ U) ≫ sq.lift = (B.map (τ T) ≫ sq.lift) ≫ 𝟙 _
        rw [← Category.assoc, ← Functor.map_comp, Category.comp_id,
          Subsingleton.elim (e ≫ τ U) (τ T)] }
  refine CommSq.HasLift.mk' ⟨l, ?_, terminal.hom_ext _ _⟩
  apply NatTrans.ext
  funext T
  change i.app T ≫ B.map (τ T) ≫ sq.lift = g.app T
  rw [← Category.assoc, ← i.naturality (τ T), Category.assoc, sq.fac_left]
  exact (Category.comp_id _).symm.trans (g.naturality (τ T))

/-- The identity hypercover represents the true global point by the false
point and the actual intervening edge. Both degree comparisons apply, and
the original constant zero-sphere maps to the component of the true vertex. -/
theorem moving_markedLocalComparison (n : ℕ) :
    ∃ (V : Index (ObjectClass.split J₀ base)) (v : V.obj.left ⟶ G) (p : BaseMap base G _⦋0⦌)
      (a : Marked V) (_ : RepresentsBasepoint v (𝟙 G) p)
      (_ : ColimitCocone (markedSource V (n + 1) v))
      (T : ColimitCocone (markedSource V 0 v)) (hp : T.cocone.pt = π₀ (BaseMap base G)),
      simplicialPresheafMappingVertexEquiv V.obj.left G (v ≫ 𝟙 G) ≠ pointRestriction V p ∧
      Eq.mp hp (T.cocone.ι.app (op a) (Quot.mk _ (constantSphere 0 (mark a).hom.left v))) =
        π₀.mk p := by
  obtain ⟨M, hc, hw, _⟩ := exists_localModelStructure J₀
  let V : Index (ObjectClass.split J₀ base) := ofAugmentation _ (𝟙 _)
    (HypercoverFiniteRefinementExample.Split.id_isSplitHypercover base J₀)
  let v := label V.obj.left false
  let p : BaseMap base G _⦋0⦌ := simplicialPresheafMappingVertexEquiv _ _
    (label (representableSSet base) true)
  let a := marked (𝟙 V) StrictLocalLifting.StrictLocalAcyclic.id
  let e := (simplicialPresheafMappingHomEquiv V.obj.left G Δ[1]).symm (prism V.obj.left)
  let d := pointPathOfPrism (prism V.obj.left)
  have h₀ : pathEnd d 0 = simplicialPresheafMappingVertexEquiv V.obj.left G (v ≫ 𝟙 G) := by
    rw [pathEnd_pointPathOfPrism, prism_face, Category.comp_id, simplicialPresheafMappingVertexEquiv_apply]
    rfl
  have h₁ : pathEnd d 1 = pointRestriction V p := by
    change pathEnd (pointPathOfPrism (prism V.obj.left)) 1 =
      (simplicialPresheafMappingPrecomp G (𝟙 (representableSSet base))).app (op ⦋0⦌) p
    rw [pathEnd_pointPathOfPrism, prism_face, simplicialPresheafMappingPrecomp_id,
      NatTrans.id_app, types_id_apply]
    rw [show p = simplicialPresheafMappingVertexEquiv _ _ (label (representableSSet base) true) from rfl,
      simplicialPresheafMappingVertexEquiv_apply]
    rfl
  let path : RepresentsBasepoint v (𝟙 G) p := Edge.mk (SSet.yonedaEquiv e) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp]
    exact (pathEnd_pointPathVertex e 0).symm.trans h₀) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp]
    exact (pathEnd_pointPathVertex e 1).symm.trans h₁)
  have hη : IsLocalEquivalence J₀ (𝟙 G) := by
    let := M
    change localEquivalences J₀ (𝟙 G)
    rw [← hw]
    exact MorphismProperty.id_mem _ _
  have hkan : ∀ T, (G.obj T).KanComplex := by
    intro T
    refine (isFibrant_iff _).2 ⟨?_⟩
    rw [modelCategoryQuillen.fibrations_eq]
    exact MorphismProperty.antitone_rlp modelCategoryQuillen.J_le_monomorphisms _
      (rlp_terminal_from_nerveCodiscrete Bool)
  let hG := coefficient_fibrant M hc
  let T := zeroMarkedLocalComparison M hc hw (𝟙 G) v hG hη hkan
  let T' := pointedMarkedLocalComparison M hc hw (𝟙 G) v hG n p d h₀ h₁ hη hkan
  refine ⟨V, v, p, a, path, T', T, rfl, ?_,
    zeroMarkedLocalComparison_constant M hc hw (𝟙 G) v hG hη hkan a path⟩
  intro he
  have he' := congrArg (fun φ : simplicialPresheafMappingSpace V.obj.left G _⦋0⦌ =>
    (((φ.app (op base)).app (op ⦋0⦌) (PUnit.unit, stdSimplex.obj₀Equiv.symm 0)).obj 0).as) he
  exact Bool.false_ne_true he'



end

end HigherToposTheory.VerdierMarkedComparisonExample
