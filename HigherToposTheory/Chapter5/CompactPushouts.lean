module

public import HigherToposTheory.Chapter5.CompactColimitConeClosure
import HigherToposTheory.Chapter5.FilteredConeLeftFibrations
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Compact pushouts

The original horn presents the span. Restriction to the two actual edges
and their common source gives a strict pullback of diagram undercategories.
The comparison for each edge agrees with the comparison for its target.
-/

public noncomputable section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

private theorem isPullback_undercategoryChange_of_isPushout {A K L P C : SSet.{u}}
    {i : A ⟶ K} {j : A ⟶ L} {a : K ⟶ P} {b : L ⟶ P}
    (w : IsPushout i j a b)
    (p : P ⟶ C) :
    IsPullback
      (simplicialUndercategoryChange (r := a ≫ p) p a (𝟙 C) (by simp))
      (simplicialUndercategoryChange (r := b ≫ p) p b (𝟙 C) (by simp))
      (simplicialUndercategoryChange (r := (i ≫ a) ≫ p) (a ≫ p) i (𝟙 C) (by simp))
      (simplicialUndercategoryChange (r := (i ≫ a) ≫ p) (b ≫ p) j (𝟙 C) (by
        simp [w.w])) := by
  let fL := simplicialUndercategoryChange (r := a ≫ p) p a (𝟙 C) (by simp)
  let fR := simplicialUndercategoryChange (r := b ≫ p) p b (𝟙 C) (by simp)
  let gL := simplicialUndercategoryChange (r := (i ≫ a) ≫ p) (a ≫ p) i (𝟙 C) (by simp)
  let gR := simplicialUndercategoryChange (r := (i ≫ a) ≫ p) (b ≫ p) j (𝟙 C) (by simp [w.w])
  have hcomm : fL ≫ gL = fR ≫ gR := by
    apply Yoneda.fullyFaithful.map_injective
    ext T x
    change (x ≫ fL) ≫ gL = (x ≫ fR) ≫ gR
    apply (simplicialUndercategoryHomEquiv ((i ≫ a) ≫ p) T.unop).injective
    apply Subtype.ext
    simp only [gL, gR, fL, fR, simplicialUndercategoryHomEquiv_change, Category.comp_id,
      ← Category.assoc, ← Functor.map_comp, prod_comp, w.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk fL fR hcomm) fun s ↦ ?_)
  let T := s.pt
  let J := simplicialJoinFixedRight T
  let : PreservesColimitsOfShape WalkingSpan J :=
    simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan T
  let po : IsPushout (simplicialJoinBifunctor.map (i ×ₘ 𝟙 T))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 T))
      (simplicialJoinBifunctor.map (a ×ₘ 𝟙 T))
      (simplicialJoinBifunctor.map (b ×ₘ 𝟙 T)) := w.map J
  let eL := simplicialUndercategoryHomEquiv (a ≫ p) T s.fst
  let eR := simplicialUndercategoryHomEquiv (b ≫ p) T s.snd
  have hagree : simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) ≫ eL.val =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 T) ≫ eR.val := by
    have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv ((i ≫ a) ≫ p) T u).val) s.condition
    simpa only [gL, gR, simplicialUndercategoryHomEquiv_change, Category.comp_id] using h
  let extMap : simplicialJoin P T ⟶ C := po.desc eL.val eR.val hagree
  have hextP : simplicialJoinInl P T ≫ extMap = p := by
    apply w.hom_ext
    · rw [← Category.assoc, ← simplicialJoinInl_naturality a (𝟙 T), Category.assoc,
        po.inl_desc]
      exact eL.property
    · rw [← Category.assoc, ← simplicialJoinInl_naturality b (𝟙 T), Category.assoc,
        po.inr_desc]
      exact eR.property
  refine ⟨(simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩, ?_, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv (a ≫ p) T).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv (a ≫ p) T
      ((simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩ ≫ fL)).val = eL.val
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Category.comp_id]
    exact po.inl_desc _ _ _
  · apply (simplicialUndercategoryHomEquiv (b ≫ p) T).injective
    apply Subtype.ext
    change (simplicialUndercategoryHomEquiv (b ≫ p) T
      ((simplicialUndercategoryHomEquiv p T).symm ⟨extMap, hextP⟩ ≫ fR)).val = eR.val
    rw [simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply, Category.comp_id]
    exact po.inr_desc _ _ _
  · intro m hmL hmR
    apply (simplicialUndercategoryHomEquiv p T).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    apply po.hom_ext
    · rw [po.inl_desc]
      have hmL' : m ≫ fL = s.fst := by simpa only [PullbackCone.mk_fst] using hmL
      have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (a ≫ p) T u).val) hmL'
      simpa only [fL, simplicialUndercategoryHomEquiv_change, Category.comp_id] using h
    · rw [po.inr_desc]
      have hmR' : m ≫ fR = s.snd := by simpa only [PullbackCone.mk_snd] using hmR
      have h := congrArg (fun u ↦ (simplicialUndercategoryHomEquiv (b ≫ p) T u).val) hmR'
      simpa only [fR, simplicialUndercategoryHomEquiv_change, Category.comp_id] using h


set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_diagramUndercategoryRestrict_of_isPushout {A K L P C : SSet.{u}}
    {i : A ⟶ K} {j : A ⟶ L} {a : K ⟶ P} {b : L ⟶ P}
    (w : IsPushout i j a b) (p : P ⟶ C) :
    IsPullback (diagramUndercategoryRestrict (p := p) a rfl)
      (diagramUndercategoryRestrict (p := p) b rfl)
      (diagramUndercategoryRestrict (p := a ≫ p) i (Category.assoc _ _ _).symm)
      (diagramUndercategoryRestrict (p := b ≫ p) j
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) w.w.symm))) := by
  apply IsPullback.of_map_of_faithful (Over.forget C)
  exact isPullback_undercategoryChange_of_isPushout w p

private theorem leftFibrations_diagramUndercategory {A C : SSet.{u}} [C.Quasicategory]
    (p : A ⟶ C) : leftFibrations (diagramUndercategory p).hom :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p)

private theorem leftFibrations_diagramUndercategoryRestrict {A B C : SSet.{u}}
    [C.Quasicategory] {p : B ⟶ C} {r : A ⟶ C} (i : A ⟶ B) [Mono i] (e : i ≫ p = r) :
    leftFibrations (diagramUndercategoryRestrict i e).left := by
  subst r
  exact (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryRestrict i p)

private theorem geometric_undercategoryConeComparison_edge_iff {C L : SSet.{u}} [C.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ C) (d : simplicialRightCone L ⟶ C) :
    simplicialGeometricWeakEquivalences (undercategoryConeComparison e d) ↔
      simplicialGeometricWeakEquivalences (undercategoryConeComparison
        (SSet.stdSimplex.δ (0 : Fin 2) ≫ e) d) :=
  geometric_undercategoryConeComparison_iff_of_trivialKanFibration
    (diagramUndercategoryRestrict _ rfl)
    (trivialKanFibrations_simplicialUndercategoryRestrict _
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 rightAnodyneExtensions_terminalEndpoint) e) d

set_option backward.isDefEq.respectTransparency false in
/-- The native compactness conclusion for the original pushout cone of a span.
The three hypotheses are the actual corner maps of the original diagram. -/
theorem IsColimitDiagram.isKappaCompactObject_pushout {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    {q : simplicialRightCone (Λ[2, 0] : SSet.{u}) ⟶ C} (hq : IsColimitDiagram q)
    (hp : ∀ x : (Λ[2, 0] : SSet.{u}) _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u}) ≫ q).app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u,v,w} κ
      (SSet.yonedaEquiv (simplicialRightConePoint.app (Λ[2, 0] : SSet.{u}) ≫ q)) := by
  let : C.Quasicategory := hC.quasicategory
  let p := simplicialRightConeDiagram.app (Λ[2, 0] : SSet.{u}) ≫ q
  let a := SSet.horn₂₀.ι₀₁.{u}
  let b := SSet.horn₂₀.ι₀₂.{u}
  let i := SSet.stdSimplex.δ.{u} (1 : Fin 2)
  let τ := SSet.stdSimplex.δ.{u} (0 : Fin 2)
  let pb := isPullback_diagramUndercategoryRestrict_of_isPushout SSet.horn₂₀.isPushout p
  apply hq.isKappaCompactObject_of_undercategoryConeComparison hC
  intro L _ hL d hd
  have corner (z : (Δ[0] : SSet.{u}) ⟶ Λ[2, 0]) :
      simplicialGeometricWeakEquivalences (undercategoryConeComparison (z ≫ p) d) := by
    apply (isKappaCompactObject_iff_undercategoryConeComparison hC (z ≫ p)).1 _ hL d hd
    rw [SSet.yonedaEquiv_comp]
    exact hp (SSet.yonedaEquiv z)
  have ha : simplicialGeometricWeakEquivalences (undercategoryConeComparison (a ≫ p) d) :=
    (geometric_undercategoryConeComparison_edge_iff (a ≫ p) d).2
      (Category.assoc τ a p ▸ corner (τ ≫ a))
  have hb : simplicialGeometricWeakEquivalences (undercategoryConeComparison (b ≫ p) d) :=
    (geometric_undercategoryConeComparison_edge_iff (b ≫ p) d).2
      (Category.assoc τ b p ▸ corner (τ ≫ b))
  exact FilteredCone.geometric_baseComparison_of_pullback hL d pb
    (leftFibrations_diagramUndercategory p) (leftFibrations_diagramUndercategory (a ≫ p))
    (leftFibrations_diagramUndercategory (b ≫ p)) (leftFibrations_diagramUndercategory ((i ≫ a) ≫ p))
    (leftFibrations_diagramUndercategoryRestrict i (Category.assoc _ _ _).symm)
    ha hb (corner (i ≫ a))

end HigherToposTheory
