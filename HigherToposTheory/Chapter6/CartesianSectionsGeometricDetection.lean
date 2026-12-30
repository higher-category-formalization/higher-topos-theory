module

public import HigherToposTheory.Chapter6.FilteredToposEvaluationUnconditional
public import HigherToposTheory.Chapter6.CartesianSectionsColimitFormula
public import HigherToposTheory.Chapter5.PresentableAdjointFunctor
public import HigherToposTheory.Chapter7.ToposFilteredColimits
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.ToposSectionLimits
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Geometric morphisms into Cartesian sections over a filtered poset (corrected HTT 6.3.3.8)

[HTT Proposition 6.3.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=627)
(April 9, 2017, printed p. 609) considers a small filtered partially ordered set `A`, a map
`p : X ⟶ N(A)`, the full subcategory `Y` of Cartesian sections of `p`, an ∞-topos `Z` and a
functor `π_* : Z ⟶ Y` such that every composite `Z ⟶ Y ⟶ X_α` with an evaluation is a
geometric morphism. It concludes that `π_*` is a geometric morphism.

As printed, `p` carries no hypothesis, while the proof uses Lemma 6.3.3.7 (which needs a
presentable fibration) and the fact that `Y` is an ∞-topos (Proposition 6.3.3.3, which needs a
topos fibration). Following the audit in Hub #3638, we prove the statement for a **topos
fibration** `p` (`exists_geometricMorphism_of_cartesianSectionsEvaluation`).

## Proof

`Y` and `Z` are presentable (6.3.3.3, 6.3.3.5). Small limits and small colimits in the section
category of a topos fibration are detected by the evaluations (5.1.2.2 and its dual), and a
full subcategory reflects them. Every composite `π ≫ ev_α` is a right adjoint, hence preserves
small limits and is continuous at some regular rank; since `A` is small one rank works for all
`α`. So `π` preserves small limits and is accessible, and the adjoint functor theorem
(5.5.2.9(2)) gives a left adjoint `G`.

For left exactness of `G` we follow the printed proof: by Lemma 6.3.3.7, `id_Y` is the colimit
of a diagram `N(A) ⟶ Fun(Y, Y)` with values `ev_α ≫ L_α`. Postcomposing with `G` gives a
pointwise colimit with values `ev_α ≫ L_α ≫ G`. Here `L_α ≫ G` and the given inverse image
`M_α` are both left adjoint to `π ≫ ev_α`, so `L_α ≫ G` is left exact. Since filtered colimits
in `Z` are left exact (Example 7.3.4.7), `G` is left exact.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite SSet
open LeanFormalizations.Quasicategories (sectionSpace)
open scoped Simplicial
open HigherToposTheory.PresentableAdjointFunctor
  (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient)

universe u

namespace HigherToposTheory

noncomputable section

section

variable {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] [IsDirected A (· ≤ ·)]
  {X : SSet.{u + 1}} {p : X ⟶ nerve A}

/-- The nerve of a nonempty directed poset is filtered. -/
theorem isFiltered_nerve_of_isDirected (A : Type (u + 1)) [PartialOrder A] [Nonempty A]
    [IsDirected A (· ≤ ·)] : IsFiltered (nerve A) := by
  refine (isKappaFiltered_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_nerve_of_upperBounds
      Cardinal.isRegular_aleph0 fun S hS ↦ ?_)
  have hfin : S.Finite := by
    rw [hasCardinalLT_aleph0_iff] at hS
    exact Set.toFinite S
  obtain ⟨b, hb⟩ := hfin.bddAbove
  exact ⟨b, hb⟩

/-- In the section category of a topos fibration, a small cone of Cartesian sections is a limit
diagram if every evaluation of it is one. -/
theorem IsToposFibration.isLimitDiagram_cartesianSections_of_evaluation
    {S : SSet.{u + 1}} {Q : SSet.{u + 1}} {q : Q ⟶ S} (hq : IsToposFibration.{u, u + 1} q)
    {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J]
    (c : simplicialLeftCone J ⟶ (cartesianSections q : SSet.{u + 1}))
    (hc : ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ cartesianSectionsEvaluation q s)) :
    IsLimitDiagram c := by
  apply isLimitDiagram_of_fullSubcategory
  refine ((hq.isLimitDiagram_sectionSpace_iff (𝟙 S)) _).2 fun s ↦ ?_
  rw [sectionEvaluation_id_eq_strictFiberSectionEvaluation]
  exact hc s

/-- In the section category of a topos fibration, a small cocone of Cartesian sections is a
colimit diagram if every evaluation of it is one. -/
theorem IsToposFibration.isColimitDiagram_cartesianSections_of_evaluation
    {S : SSet.{u + 1}} {Q : SSet.{u + 1}} {q : Q ⟶ S} (hq : IsToposFibration.{u, u + 1} q)
    {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J]
    (c : simplicialRightCone J ⟶ (cartesianSections q : SSet.{u + 1}))
    (hc : ∀ s : S _⦋0⦌, IsColimitDiagram (c ≫ cartesianSectionsEvaluation q s)) :
    IsColimitDiagram c := by
  apply isColimitDiagram_of_fullSubcategory
  refine ((hq.isColimitDiagram_sectionSpace_iff (𝟙 S)) _).2 fun s ↦ ?_
  rw [sectionEvaluation_id_eq_strictFiberSectionEvaluation]
  exact hc s

private theorem evalAtVertex_postcomp' {B C D : SSet.{u + 1}} (v : B _⦋0⦌) (R : C ⟶ D) :
    (ihom B).map R ≫ evalAtVertex v D = evalAtVertex v C ≫ R := by
  rw [evalAtVertex, evalAtVertex,
    LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation,
    LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation]
  have h : lift (SSet.const v) (𝟙 ((ihom B).obj C)) ≫ (B ◁ (ihom B).map R) =
      lift (SSet.const v) ((ihom B).map R) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc
    (ihom B).map R ≫ lift (SSet.const v) (𝟙 ((ihom B).obj D)) ≫ (ihom.ev B).app D
        = lift (SSet.const v) ((ihom B).map R) ≫ (ihom.ev B).app D := by
          rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]
    _ = lift (SSet.const v) (𝟙 ((ihom B).obj C)) ≫ (B ◁ (ihom B).map R) ≫ (ihom.ev B).app D := by
          rw [← Category.assoc, h]
    _ = lift (SSet.const v) (𝟙 ((ihom B).obj C)) ≫ (ihom.ev B).app C ≫ R :=
          congrArg (lift (SSet.const v) (𝟙 ((ihom B).obj C)) ≫ ·) ((ihom.ev B).naturality R)
    _ = (lift (SSet.const v) (𝟙 ((ihom B).obj C)) ≫ (ihom.ev B).app C) ≫ R := by
          rw [Category.assoc]

private theorem functionSpaceVertexEquiv_symm_postcomp' {B C D : SSet.{u + 1}} (R : C ⟶ D)
    (v : ((ihom B).obj C) _⦋0⦌) :
    (functionSpaceVertexEquiv B D).symm (((ihom B).map R).app (op ⦋0⦌) v) =
      (functionSpaceVertexEquiv B C).symm v ≫ R := by
  apply (functionSpaceVertexEquiv B D).injective
  rw [Equiv.apply_symm_apply]
  let f : B ⟶ C := (functionSpaceVertexEquiv B C).symm v
  have hv : v = functionSpaceVertexEquiv B C f :=
    ((functionSpaceVertexEquiv B C).apply_symm_apply v).symm
  rw [hv, SSet.functionSpaceVertexEquiv_post,
    Equiv.symm_apply_apply]

/-- A regular cardinal bounding a `u`-small family of cardinals. -/
private theorem exists_isRegular_ge {ι : Type (u + 1)} [Small.{u} ι] (κ : ι → Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ ∀ i, κ i ≤ τ := by
  let σ : Cardinal.{u} := sSup (Set.range κ)
  have hσ : ∀ i, κ i ≤ σ := fun i ↦ le_csSup Cardinal.bddAbove_of_small ⟨i, rfl⟩
  refine ⟨Order.succ (max Cardinal.aleph0 σ),
    Cardinal.isRegular_succ (le_max_left _ _), fun i ↦ ?_⟩
  exact ((hσ i).trans (le_max_right _ _)).trans (Order.le_succ _)

variable [Nonempty A]

/-- **HTT Proposition 6.3.3.8, corrected** (April 9, 2017, printed p. 609, PDF p. 627).
Let `A` be a `u`-small filtered partially ordered set, let `p : X ⟶ N(A)` be a **topos
fibration** (the hypothesis missing from the printed statement, Hub #3638), and let
`Y = cartesianSections p` be the full subcategory of `Map_{N(A)}(N(A), X)` spanned by the
Cartesian sections. Let `Z` be an ∞-topos and `π : Z ⟶ Y` an arbitrary functor. If for every
`α ∈ A` the composite `π ≫ ev_α : Z ⟶ Y ⟶ X_α` is the pushforward of a geometric morphism, then
`π` is the pushforward of a geometric morphism. -/
theorem exists_geometricMorphism_of_cartesianSectionsEvaluation
    (hp : IsToposFibration.{u, u + 1} p) {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (π : Z ⟶ (cartesianSections p : SSet.{u + 1}))
    (hπ : ∀ α : A, ∃ g : GeometricMorphism.{u, u + 1} Z
        (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
      g.pushforward = π ≫ cartesianSectionsEvaluation p (nerveVertex α)) :
    ∃ g : GeometricMorphism.{u, u + 1} Z (cartesianSections p : SSet.{u + 1}),
      g.pushforward = π := by
  let Y := (cartesianSections p : SSet.{u + 1})
  have hY : IsInfinityTopos.{u, u + 1} Y := isInfinityTopos_cartesianSections hp
  let : Y.Quasicategory := hY.quasicategory
  let : Z.Quasicategory := hZ.quasicategory
  let : FunctorToTypes.Small.{u} (nerve A) := ContinuousOrdinalDiagrams.small_nerve A
  have hvert (s : (nerve A) _⦋0⦌) : nerveVertex (nerveEquiv s) = s :=
    nerveEquiv.symm_apply_apply s
  -- The evaluations and the given composites, at every vertex of `N(A)`.
  have hE (s : (nerve A) _⦋0⦌) : ∃ L : pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) ⟶ Y,
      IsQuasicategoryLeftAdjoint L (cartesianSectionsEvaluation p s) := by
    rw [← hvert s]
    obtain ⟨g, hg⟩ := exists_geometricMorphism_cartesianSectionsEvaluation (nerveEquiv s) hp
    exact ⟨g.inverseImage, hg ▸ g.adjunction⟩
  have hMex (s : (nerve A) _⦋0⦌) : ∃ M : pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) s) ⟶ Z,
      IsQuasicategoryLeftAdjoint M (π ≫ cartesianSectionsEvaluation p s) ∧ IsLeftExact M := by
    rw [← hvert s]
    obtain ⟨g, hg⟩ := hπ (nerveEquiv s)
    exact ⟨g.inverseImage, hg ▸ g.adjunction, g.leftExact⟩
  choose L hL using hE
  choose M hM hMlex using hMex
  -- One regular rank at which every composite `π ≫ ev_s` is continuous.
  have hκ (α : A) : ∃ κ : Cardinal.{u},
      IsKappaContinuousOfSize (π ≫ cartesianSectionsEvaluation p (nerveVertex α)) κ :=
    FilteredToposCartesianSections.IsInfinityTopos.exists_isKappaContinuousOfSize_rightAdjoint
      hZ (hp.fiberTopos _) (hM _)
  choose κ hκ using hκ
  obtain ⟨τ, hτ, hκτ⟩ := exists_isRegular_ge κ
  have hπτ : IsKappaContinuousOfSize π τ := {
    sourceQuasicategory := inferInstance
    targetQuasicategory := inferInstance
    isRegular := hτ
    exists_colimit _ d := hZ.exists_smallColimitDiagram d
    preserves_colimit hK c hc := by
      refine hp.isColimitDiagram_cartesianSections_of_evaluation _ fun s ↦ ?_
      rw [← hvert s]
      exact (FilteredToposCartesianSections.isKappaContinuousOfSize_of_le (hκ _) hτ
        (hκτ _)).preserves_colimit hK c hc }
  have hπlim : PreservesSmallLimits.{u} π := fun {_} _ q hq ↦
    hp.isLimitDiagram_cartesianSections_of_evaluation _ fun s ↦
      (hM s).isLimitDiagram_comp q hq
  -- The adjoint functor theorem.
  obtain ⟨G, hG⟩ :=
    (exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u}
      π hZ.isPresentableQuasicategory hY.isPresentableQuasicategory).2
      ⟨⟨τ, FilteredToposCartesianSections.isKappaContinuousOfSize_iff_isSmallKappaContinuous.1 hπτ⟩,
        hπlim⟩
  -- Left exactness of `G`, by the colimit formula of Lemma 6.3.3.7.
  obtain ⟨c, hc, hcapex, hcleg⟩ :=
    exists_isColimitDiagram_id_cartesianSections p hp.isCartesian L hL
  obtain ⟨LE⟩ := hZ.hasLeftExactFilteredColimits (nerve A) (isFiltered_nerve_of_isDirected A)
  have hGlex : IsLeftExact G := by
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams hY.admitsFiniteColimits_op G).2
      fun K _ c₀ hc₀ ↦ ?_
    let q := c ≫ (ihom Y).map G
    have hq (x : (simplicialLeftCone K) _⦋0⦌) :
        IsColimitDiagram (q ≫ evalAtVertex (c₀.app (op ⦋0⦌) x) Z) := by
      have heq : q ≫ evalAtVertex (c₀.app (op ⦋0⦌) x) Z =
          (c ≫ evalAtVertex (c₀.app (op ⦋0⦌) x) Y) ≫ G := by
        show (c ≫ (ihom Y).map G) ≫ _ = _
        rw [Category.assoc, evalAtVertex_postcomp', Category.assoc]
      rw [heq]
      exact hG.isColimitDiagram_comp _
        ((isColimitDiagram_functorSimplicialSet_iff c fun _ ↦ hY.exists_smallColimitDiagram _).1
          hc _)
    have hbase (s : (nerve A) _⦋0⦌) :
        IsLimitDiagram (c₀ ≫ (functionSpaceVertexEquiv Y Z).symm
          ((simplicialRightConeDiagram.app (nerve A) ≫ q).app (op ⦋0⦌) s)) := by
      have hv : (simplicialRightConeDiagram.app (nerve A) ≫ q).app (op ⦋0⦌) s =
          ((ihom Y).map G).app (op ⦋0⦌)
            ((simplicialJoinInl (nerve A) Δ[0] ≫ c).app (op ⦋0⦌) s) := rfl
      rw [hv, functionSpaceVertexEquiv_symm_postcomp']
      have hLG : IsLeftExact (L s ≫ G) :=
        (hMlex s).of_commonRightAdjoint (hM s) (isQuasicategoryLeftAdjoint_comp _ _ _ _ (hL s) hG)
      have hlim : IsLimitDiagram (c₀ ≫ cartesianSectionsEvaluation p s ≫ L s ≫ G) := by
        rw [← Category.assoc]
        exact hLG.isLimitDiagram_postcomp inferInstance ((hL s).isLimitDiagram_comp c₀ hc₀)
      refine (isLimitDiagram_iff_of_areHomotopic ?_).2 hlim
      refine (((hcleg s).comp_right G).trans ?_).comp_left c₀
      rw [Category.assoc]
      exact AreHomotopic.refl _
    have hapex := LE.isLimitDiagram_comp_of_pointwise_colimitDiagram c₀ q hq hbase
    have hGeq : (functionSpaceVertexEquiv Y Z).symm (colimitConeApex q) = G := by
      change (functionSpaceVertexEquiv Y Z).symm (((ihom Y).map G).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInr (nerve A) Δ[0] ≫ c))) = G
      rw [functionSpaceVertexEquiv_symm_postcomp', hcapex, Equiv.symm_apply_apply,
        Category.id_comp]
    exact hGeq ▸ hapex
  exact ⟨{ sourceTopos := hZ
           targetTopos := hY
           pushforward := π
           inverseImage := G
           adjunction := hG
           leftExact := hGlex }, rfl⟩

/-- **HTT Proposition 6.3.3.8, corrected, as an equivalence.** For a topos fibration
`p : X ⟶ N(A)` over a `u`-small filtered poset, a functor `π : Z ⟶ Y` from an ∞-topos to the
Cartesian sections is the pushforward of a geometric morphism if and only if every composite
`π ≫ ev_α` is. The forward implication composes with the geometric evaluations of
Proposition 6.3.3.5. -/
theorem exists_geometricMorphism_iff_forall_cartesianSectionsEvaluation
    (hp : IsToposFibration.{u, u + 1} p) {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (π : Z ⟶ (cartesianSections p : SSet.{u + 1})) :
    (∃ g : GeometricMorphism.{u, u + 1} Z (cartesianSections p : SSet.{u + 1}),
        g.pushforward = π) ↔
      ∀ α : A, ∃ g : GeometricMorphism.{u, u + 1} Z
          (pullback p (SSet.const (X := (Δ[0] : SSet.{u + 1})) (nerveVertex α))),
        g.pushforward = π ≫ cartesianSectionsEvaluation p (nerveVertex α) := by
  refine ⟨fun ⟨g, hg⟩ α ↦ ?_, exists_geometricMorphism_of_cartesianSectionsEvaluation hp hZ π⟩
  obtain ⟨e, he⟩ := exists_geometricMorphism_cartesianSectionsEvaluation α hp
  exact ⟨g.comp e, (congrArg₂ (· ≫ ·) hg he : _)⟩

end

end

end HigherToposTheory
