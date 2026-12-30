module

public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Chapter6.RelativeHomotopyGroups
public import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.IteratedConstantCones
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.SquareShapeComparison
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all LeanFormalizations.Quasicategories.PointOvercategoryFinal
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SphereHomotopyGroups

/-!
# Homotopy groups of a morphism and of its diagonal

Let `f : x ⟶ y` be a morphism and let `δ : x ⟶ x ×_y x` be its diagonal. We prove the second part of
[HTT Remark 6.5.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=677):
for `n > 0` the homotopy group `πₙ(f)` is `πₙ₋₁(δ)`, as objects of the slice over `x` with their
base points (`isRelativeSphereHomotopyGroup_diagonal_iff`). The reason is that `f ^ (K ⋆ L)` over
`x` is the cotensor of the diagonal of `f ^ L` with `K`, and that `S⁰ ⋆ Sⁿ⁻¹` is a sphere of
dimension `n`. Degree zero is in `HigherToposTheory.Chapter6.SphereHomotopyGroupsZero`.

As a consequence, the homotopy groups defined by spheres satisfy
[HTT Proposition 6.5.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678)
(`sphereHomotopyGroups_of_isTruncatedMorphism`). They vanish exactly when the recursively defined
`RelativeHomotopyGroup` vanishes (`IsRelativeSphereHomotopyGroup.isFinal_iff_isTrivial`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint boundaryLastVertex
  exists_edge_of_homotopyCategory_hom leftJoinExtensions leftJoinExtensionsProjection)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The diagonal of an object -/

section Diagonal

variable {D : SSet.{u}} [D.Quasicategory] {v : D _⦋0⦌}

/-- The constant cone on two points at `v` is `(k - 1)`-truncated in the slice if and only if `v` is
`k`-truncated. -/
private theorem isTruncatedObject_const_twoPoints_iff {k : ℤ} (hk : -1 ≤ k) :
    IsTruncatedObject k v ↔ IsTruncatedObject (k - 1) (coneSliceVertex
      (SSet.const v : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D)
        (SSet.comp_const (simplicialJoinInr _ _) v)) := by
  let P : SSet.{u} := Δ[0]
  let π := leftJoinExtensionsProjection (SSet.const v : P ⟶ D)
  let idV := LeanFormalizations.Quasicategories.pointOvercategoryIdentity v
  have hpush : IsPushout (initial.to P) (initial.to P) (coprod.inl : P ⟶ twoPoints) coprod.inr :=
    IsPushout.of_hasBinaryCoproduct' P P
  let pBot : (⊥_ SSet.{u}) ⟶ D := initial.to D
  have hpb := isPullback_simplicialOvercategoryRestrict_of_isPushout hpush
    (p := (SSet.const v : twoPoints ⟶ D)) (pB := (SSet.const v : P ⟶ D))
    (pD := (SSet.const v : P ⟶ D)) (pA := pBot) (SSet.comp_const _ v) (SSet.comp_const _ v)
    (initialIsInitial.hom_ext _ _) (initialIsInitial.hom_ext _ _)
  have : IsIso (simplicialOvercategoryProjection pBot) :=
    isIso_simplicialOvercategoryProjection_of_isInitial
      (initialIsInitial : IsInitial (⊥_ SSet.{u})) pBot
  let e := simplicialOvercategoryIsoShared (SSet.const v : P ⟶ D)
  have hbot : simplicialOvercategoryRestrict (initial.to P) (initialIsInitial.hom_ext _ _) ≫
      simplicialOvercategoryProjection pBot = e.hom ≫ π := by
    rw [simplicialOvercategoryRestrict_projection, simplicialOvercategoryIsoShared_projection]
  have hpb' : IsPullback
      (simplicialOvercategoryRestrict (coprod.inl : P ⟶ twoPoints) (SSet.comp_const _ v) ≫ e.hom)
      (simplicialOvercategoryRestrict (coprod.inr : P ⟶ twoPoints) (SSet.comp_const _ v) ≫ e.hom)
      π π :=
    hpb.of_iso (Iso.refl _) e e (asIso (simplicialOvercategoryProjection pBot))
      (Category.id_comp _).symm (Category.id_comp _).symm hbot hbot
  have hid : e.hom.app (op ⦋0⦌) (overcategoryVertex (Edge.id v)) = idV := by
    have hid : SSet.yonedaEquiv.symm (Edge.id v).edge = SSet.const v := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) v,
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have h : sharedOvercategoryVertex (Edge.id v) =
        LeanFormalizations.Quasicategories.pointOvercategoryIdentity v := by
      rw [sharedOvercategoryVertex, LeanFormalizations.Quasicategories.pointOvercategoryIdentity]
      congr 2
      rw [hid, SSet.comp_const]
    refine Eq.trans ?_ h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _
  let w := coneSliceVertex (SSet.const v : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D)
    (SSet.comp_const (simplicialJoinInr _ _) v)
  have hw (i : P ⟶ twoPoints) : (simplicialOvercategoryRestrict i (SSet.comp_const _ v)).app
      (op ⦋0⦌) w = overcategoryVertex (Edge.id v) := by
    rw [← coneSliceVertex_const]
    refine (constantSliceRestrict_coneSliceVertex i _).trans ?_
    congr 1
  have : (leftJoinExtensions (SSet.const v : P ⟶ D)).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_leftJoinExtensions _
  have hsnd : LeanFormalizations.Quasicategories.rightFibrations (pullback.snd π π) :=
    LeanFormalizations.Quasicategories.rightFibrations.of_isPullback (IsPullback.of_hasPullback π π)
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
  have : InnerFibration (pullback.snd π π) := (innerFibration_iff _).2
    (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ hsnd)
  let : (pullback π π).Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd π π)
  have hdiag : hpb'.isoPullback.hom.app (op ⦋0⦌) w =
      SSet.yonedaEquiv (pullback.lift (SSet.const idV) (SSet.const idV) rfl) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, hpb'.isoPullback_hom_fst, pullback.lift_fst, ← Category.assoc,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      erw [hw, hid]
      exact SSet.yonedaEquiv_symm_zero _
    · rw [Category.assoc, hpb'.isoPullback_hom_snd, pullback.lift_snd, ← Category.assoc,
        SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      erw [hw, hid]
      exact SSet.yonedaEquiv_symm_zero _
  let : (simplicialOvercategory (SSet.const v : twoPoints ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine (isTruncatedObject_selfDiagonal_iff v hk).trans ?_
  rw [← hdiag]
  exact isTruncatedObject_iff_of_categoricalEquivalence
    (SSet.categoricalEquivalences.of_isIso hpb'.isoPullback.hom) w

/-- **The diagonal criterion for objects.** Let `δ : v → v × v` be the diagonal of an object, given
as the constant map of the cotensor by two points. For `k ≥ -1`, the object `v` is `k`-truncated if
and only if `δ` is `(k - 1)`-truncated. In the slice over `y` this is
[HTT Lemma 5.5.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514). -/
theorem IsConstantConeMorphism.isTruncatedObject_iff_apexEdge
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶ D} (h : IsConstantConeMorphism v q κ)
    (hlim : IsLimitDiagram q) {k : ℤ} (hk : -1 ≤ k) :
    IsTruncatedObject k v ↔ IsTruncatedMorphism (k - 1) h.apexEdge := by
  let : (simplicialOvercategory (SSet.const v : twoPoints ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [isTruncatedObject_const_twoPoints_iff hk,
    ← isTruncatedMorphism_iff_of_edge h.map_projection_coneEdge_edge,
    ← (isRightFibration_simplicialOvercategoryProjection _).isTruncatedMorphism_map_iff]
  exact isTruncatedObject_source_iff_isTruncatedMorphism
    (isTruncatedObject_of_isFinal _ (isFinal_coneSliceVertex hlim h.inr_comp_target)) _

end Diagonal

/-! ### Homotopy groups of the diagonal -/

section Shift

variable {C K L : SSet.{u}}

private theorem overcategoryVertex_eq_of_edge_eq {x x' y : C _⦋0⦌} {f : Edge x y} {f' : Edge x' y}
    (h : f.edge = f'.edge) : overcategoryVertex f = overcategoryVertex f' := by
  obtain rfl : x = x' := by rw [← f.src_eq, h, f'.src_eq]
  rw [Edge.ext h]

/-- **Iterated cotensors and base points.** Let `f : x ⟶ y` be a morphism and `δ : x ⟶ p` the
constant map of the cotensor `f ^ L` in the slice over `y`. Then the components of `δ ^ K` over `x`
are the components of `f ^ (K ⋆ L)` over `x`, evaluated at the same vertex of `K`, and the base
points agree. -/
theorem isRelativeCotensorComponents_apexEdge_iff [C.Quasicategory] {x y p : C _⦋0⦌} (f : Edge x y)
    {q : simplicialJoin (Δ[0] : SSet.{u}) L ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) L ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism (overcategoryVertex f) q κ) (hlim : IsLimitDiagram q)
    {δ : Edge x p} (hδ : δ.edge = (h.apexEdge.map (simplicialOvercategoryProjection _)).edge)
    (hR : ∃ R : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K L) ⟶
        simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
      simplicialJoinInr _ _ ≫ R = SSet.const (overcategoryVertex f) ∧ IsLimitDiagram R)
    (k : K _⦋0⦌) {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) :
    IsRelativeCotensorComponents (simplicialOvercategoryProjection _)
        (simplicialOvercategoryProjection_overcategoryVertex δ) k b ↔
      IsRelativeCotensorComponents (simplicialOvercategoryProjection _)
        (simplicialOvercategoryProjection_overcategoryVertex f)
          ((simplicialJoinInl K L).app (op ⦋0⦌) k) b := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q', κ', h', R, ρ, hρ, hq', hR', -, hκ'⟩ := h.exists_iterated_restrict hlim hR
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  obtain rfl : p = π.app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q)) := by
    rw [← δ.tgt_eq, hδ, (h.apexEdge.map π).tgt_eq]
  let F := pointSliceMap π (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q))
  let : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv
    (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q)) : (Δ[0] : SSet.{u}) ⟶ _)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) (SSet.yonedaEquiv
    (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q))) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hF : categoricalEquivalences F := categoricalEquivalences_sliceMapOfEq hπ _ rfl
  have hv : F.app (op ⦋0⦌) (overcategoryVertex h.apexEdge) = overcategoryVertex δ :=
    (pointSliceMap_overcategoryVertex _ _).trans (overcategoryVertex_eq_of_edge_eq hδ.symm)
  have h'' : IsConstantConeMorphism (overcategoryVertex δ) (q' ≫ F) (κ' ≫ F) := hv ▸ h'.comp F
  have h₁ : IsConstantConeMorphism x ((q' ≫ F) ≫ simplicialOvercategoryProjection _)
      ((κ' ≫ F) ≫ simplicialOvercategoryProjection _) := by
    have := h''.comp (simplicialOvercategoryProjection _)
    rwa [simplicialOvercategoryProjection_overcategoryVertex δ] at this
  have h₂ : IsConstantConeMorphism x (R ≫ π) (ρ ≫ π) := by
    have := hρ.comp π
    rwa [simplicialOvercategoryProjection_overcategoryVertex f] at this
  rw [isRelativeCotensorComponents_iff (isRightFibration_simplicialOvercategoryProjection _) _ k b
      h'' ((isLimitDiagram_comp_iff_of_categoricalEquivalences hF _).2 hq') h₁,
    isRelativeCotensorComponents_iff hπ _ _ b hρ hR' h₂]
  have key : (h₁.constantPoint k).edge =
      (h₂.constantPoint ((simplicialJoinInl K L).app (op ⦋0⦌) k)).edge := by
    refine h₁.constantPoint_edge_eq k h₂ _ ?_
    have hF' : F ≫ simplicialOvercategoryProjection _ = simplicialOvercategoryProjection _ ≫ π :=
      pointSliceMap_projection _ _
    have hk : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
        (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ simplicialJoinInl K L) =
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
          SSet.const ((simplicialJoinInl K L).app (op ⦋0⦌) k)) := by
      rw [← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]
    rw [Category.assoc κ', hF', ← Category.assoc κ', hκ', ← hk]
    simp only [Category.assoc]
  exact ⟨fun hb ↦ hb.of_edge_eq key rfl, fun hb ↦ hb.of_edge_eq key.symm rfl⟩

/-- **HTT Remark 6.5.1.3, second part.** Let `f : x ⟶ y` be a morphism and let `δ : x ⟶ x ×_y x` be
its diagonal, given by a limit cone `q` on two copies of `f` in the slice over `y`. Then
`π_n(δ)` and `π_{n+1}(f)` are the same objects of the slice over `x`, with the same base points. -/
theorem isRelativeSphereHomotopyGroup_diagonal_iff [C.Quasicategory] {x y p : C _⦋0⦌} (f : Edge x y)
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism (overcategoryVertex f) q κ) (hlim : IsLimitDiagram q)
    {δ : Edge x p} (hδ : δ.edge = (h.apexEdge.map (simplicialOvercategoryProjection _)).edge)
    {n : ℕ} (hR : ∃ R : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶
        simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
      simplicialJoinInr _ _ ≫ R = SSet.const (overcategoryVertex f) ∧ IsLimitDiagram R)
    (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) (k' : (∂Δ[n + 1 + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) :
    IsRelativeSphereHomotopyGroup δ n k b ↔ IsRelativeSphereHomotopyGroup f (n + 1) k' b := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let g := joinTwoPointsToSphere.{u} n
  have hg := weakEquivalence_joinTwoPointsToSphere.{u} n
  obtain ⟨R, hR, hRlim⟩ := hR
  have hR' : ∃ R' : simplicialJoin (Δ[0] : SSet.{u})
        (simplicialJoin (∂Δ[n + 1] : SSet.{u}) twoPoints) ⟶
          simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
      simplicialJoinInr _ _ ≫ R' = SSet.const (overcategoryVertex f) ∧ IsLimitDiagram R' := by
    obtain ⟨ρ, hρ⟩ := hRlim.exists_isConstantConeMorphism hR
    exact ⟨_, (hρ.precomp g).inr_comp_target, hRlim.precomp_of_weakEquivalence hR g hg⟩
  refine (isRelativeCotensorComponents_apexEdge_iff f h hlim hδ hR' k b).trans
    (Iff.trans ?_ (isRelativeSphereHomotopyGroup_iff_of_basePoint f
      (g.app (op ⦋0⦌) ((simplicialJoinInl _ _).app (op ⦋0⦌) k)) k' b))
  exact exists_congr fun T ↦ exists_congr fun B ↦ and_congr_left fun _ ↦
    (IsCotensorComponents.iff_of_weakEquivalence hg ⟨R, hR, hRlim⟩).symm

end Shift

/-! ### Truncated morphisms -/

section Truncated

variable {C : SSet.{u}} [C.Quasicategory]

/-- Base changes of `k`-truncated morphisms are `k`-truncated, for squares with given sides. -/
theorem isTruncatedMorphism_left_of_isPullbackSquare {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : IsPullbackSquare s) {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) {k : ℤ} (hbc : IsTruncatedMorphism k bc) :
    IsTruncatedMorphism k xa := by
  obtain ⟨v₀, v₁, F, hF, h₁, -, -, h₄⟩ :=
    exists_edge_of_square h.left h.top h.bottom h.right
  have hC : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge) := by
    rw [hF, isCartesianEdge_arrowTarget_iff_isPullbackSquare, MonoidalClosed.uncurry_curry]
    exact hs
  have ht := ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
    hC).isTruncatedMorphism_of_pullback (k := k) (by
      rw [edgeMap_target F]
      exact (isTruncatedMorphism_iff_of_edge h₄).1 hbc)
  rw [edgeMap_source F] at ht
  exact (isTruncatedMorphism_iff_of_edge h₁).2 ht

variable {x y : C _⦋0⦌} {f : Edge x y}

/-- For a `0`-truncated morphism `f : x ⟶ y` the evaluation `x ×_y x ⟶ x` is `0`-truncated, so it
is `π_0(f)`. It is an equivalence if and only if `f` is a monomorphism. -/
private theorem hasTrivialHomotopyGroup_zero_iff_of_isTruncatedMorphism
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)}
    (h : IsConstantConeMorphism (overcategoryVertex f) q κ) (hlim : IsLimitDiagram q)
    (hR : ∃ R : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[0 + 1] : SSet.{u}) ⟶
        simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C),
      simplicialJoinInr _ _ ≫ R = SSet.const (overcategoryVertex f) ∧ IsLimitDiagram R)
    (hf : IsTruncatedMorphism 0 f) :
    HasTrivialHomotopyGroup (overcategoryVertex f) 0 ↔ IsTruncatedMorphism (-1) f := by
  let v := overcategoryVertex f
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hπ := isRightFibration_simplicialOvercategoryProjection
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hq := h.inr_comp_target
  let k : (twoPoints : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv coprod.inl
  let k' : (twoPoints : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv coprod.inr
  have hk : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ twoPoints) = coprod.inl := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hk' : (SSet.const k' : (Δ[0] : SSet.{u}) ⟶ twoPoints) = coprod.inr := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨ev, hev⟩ := exists_edge_cotensorEvaluation q hq k
  obtain ⟨ev', hev'⟩ := exists_edge_cotensorEvaluation q hq k'
  have he := cotensorEvaluation_eq_overcategoryVertex hq hev
  rw [hk] at hev
  rw [hk'] at hev'
  obtain ⟨S, hS, hsq⟩ := hlim.exists_isPullbackSquare_twoPoints hq hev hev'
  -- The evaluation is a base change of `f`.
  have hv : IsTruncatedMorphism 0 (overVertexEdgeStruct y v) := by
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      overcategoryVertex_overVertexEdgeStruct]
    exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 f).1 hf
  have hevT : IsTruncatedObject 0 (cotensorEvaluation q hq k) := by
    rw [he, ← isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      hπ.isTruncatedMorphism_map_iff]
    exact isTruncatedMorphism_left_of_isPullbackSquare hS hsq hv
  -- The evaluation is final if and only if the diagonal is an equivalence.
  have hfin : IsFinal _ (cotensorEvaluation q hq k) ↔ IsTruncatedMorphism (-1) f := by
    rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      h.isTruncatedObject_iff_apexEdge hlim le_rfl,
      ← isTruncatedMorphism_iff_of_edge (h.map_projection_constantPoint_edge k),
      ← (isRightFibration_simplicialOvercategoryProjection _).isTruncatedMorphism_map_iff]
    have hid := (isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_overcategoryVertex_id v)
    constructor
    · intro ht
      exact (isTruncatedObject_source_iff_isTruncatedMorphism
        ((isTruncatedObject_neg_two_iff_isFinal _).2 ht) _).1 hid
    · intro ht
      have := (isTruncatedMorphism_neg_two_iff_isIso _).1 ht
      exact (isTruncatedObject_neg_two_iff_isFinal _).1
        ((isTruncatedObject_iff_of_iso (asIso (homMk (h.constantPoint k))) (-2)).1 hid)
  rw [← hfin, hasTrivialHomotopyGroup_iff_exists_isFinal 0 (twoPointsBoundaryIso.hom.app _ k)]
  have hloc (T) (B : Edge (overcategoryVertex (Edge.id v)) T) :
      IsSphereHomotopyGroup 0 (twoPointsBoundaryIso.hom.app _ k) B →
        Nonempty (HomotopyCategory.mk (cotensorEvaluation q hq k) ≅ HomotopyCategory.mk T) := by
    intro hB
    obtain ⟨τ, hτ, -⟩ := (IsCotensorComponents.precomp_of_weakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso _) hB).isPointedZeroTruncation h hlim
    have := isIso_homMk_of_isLocalizationMorphism_zero hτ hevT
    exact ⟨asIso (homMk τ)⟩
  constructor
  · rintro ⟨T, B, hB, hT⟩
    obtain ⟨i⟩ := hloc T B hB
    exact (isTruncatedObject_neg_two_iff_isFinal _).1 ((isTruncatedObject_iff_of_iso i (-2)).2
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hT))
  · intro ht
    refine ⟨_, h.constantPoint k, (IsCotensorComponents.iff_of_weakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso _) hR).2 ⟨q, κ, h, hlim, Edge.id _, ?_, ?_⟩, ht⟩
    · rw [isLocalizationMorphism_zero_iff_bijective]
      refine ⟨hevT, fun z _ ↦ ?_⟩
      have : (fun s : HomotopyCategory.mk (cotensorEvaluation q hq k) ⟶ HomotopyCategory.mk z ↦
          homMk (Edge.id _) ≫ s) = id := by
        funext s
        rw [HomotopyCategory.homMk_id, Category.id_comp]
        rfl
      rw [this]
      exact Function.bijective_id
    · rw [HomotopyCategory.homMk_id, Category.comp_id]

variable (hC : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ C),
  ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C, simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q)

include hC

omit [C.Quasicategory] in
/-- Finite limits of the ambient quasicategory give finite limits in its slices. -/
private theorem exists_isLimitDiagram_slice (y : C _⦋0⦌) (K : SSet.{u}) [K.Finite]
    (d : K ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory _,
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q := by
  have : (simplicialJoin K (Δ[0] : SSet.{u})).Finite := finite_rightCone K
  obtain ⟨r, hr, hlim⟩ := hC _ (overcategoryJoinDiagram _ d)
  obtain ⟨q, hq, -, hq'⟩ := exists_limitDiagram_overcategory _ d hr hlim
  exact ⟨q, hq, hq'⟩

/-- The homotopy groups of the diagonal are trivial when those of the morphism are, one degree
higher. -/
private theorem exists_diagonal (f : Edge x y) :
    ∃ (p : C _⦋0⦌) (δ : Edge x p),
      (∀ n : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) (n + 1) ↔
        HasTrivialHomotopyGroup (overcategoryVertex δ) n) ∧
      (∀ k : ℤ, -1 ≤ k → (IsTruncatedMorphism k f ↔ IsTruncatedMorphism (k - 1) δ)) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := exists_isLimitDiagram_slice hC y twoPoints
    (SSet.const (overcategoryVertex f))
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let δ : Edge x _ := (h.apexEdge.map π).ofEq
    (simplicialOvercategoryProjection_overcategoryVertex f) rfl
  refine ⟨_, δ, fun n ↦ ?_, fun k hk ↦ ?_⟩
  · let k₀ := boundaryLastVertex.{u} n
    rw [hasTrivialHomotopyGroup_iff_exists_isFinal_relative f (n + 1) (boundaryLastVertex (n + 1)),
      hasTrivialHomotopyGroup_iff_exists_isFinal_relative δ n k₀]
    exact exists_congr fun t ↦ exists_congr fun b ↦ and_congr_left fun _ ↦
      (isRelativeSphereHomotopyGroup_diagonal_iff f h hlim rfl
        (exists_isLimitDiagram_slice hC y _ _) k₀ _ b).symm
  · rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      h.isTruncatedObject_iff_apexEdge hlim hk,
      (isRightFibration_simplicialOvercategoryProjection _).isTruncatedMorphism_map_iff]
    exact isTruncatedMorphism_iff_of_edge rfl

/-- For an `n`-truncated morphism `f`, `n ≥ 0`, the homotopy group of `f` in degree `n` is trivial
if and only if `f` is `(n - 1)`-truncated. -/
theorem hasTrivialHomotopyGroup_iff_of_isTruncatedMorphism {n : ℕ} (hf : IsTruncatedMorphism n f) :
    HasTrivialHomotopyGroup (overcategoryVertex f) n ↔ IsTruncatedMorphism ((n : ℤ) - 1) f := by
  induction n generalizing x y with
  | zero =>
    let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
    obtain ⟨q, hq, hlim⟩ := exists_isLimitDiagram_slice hC y twoPoints
      (SSet.const (overcategoryVertex f))
    obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
    exact hasTrivialHomotopyGroup_zero_iff_of_isTruncatedMorphism h hlim
      (exists_isLimitDiagram_slice hC y _ _) hf
  | succ n ih =>
    obtain ⟨p, δ, h₁, h₂⟩ := exists_diagonal hC f
    have hn : (((n + 1 : ℕ) : ℤ) - 1) = n := by omega
    have hδ : IsTruncatedMorphism n δ := by
      have := (h₂ _ (by omega)).1 hf
      rwa [hn] at this
    rw [h₁ n, ih hδ, hn, h₂ n (by omega)]

/-- **Comparison with the recursive homotopy groups.** Let `f` be an `n`-truncated morphism. The
homotopy group of `f` in degree `n`, defined by spheres, is trivial if and only if the one computed
from iterated diagonals in `RelativeHomotopyGroup` is trivial. -/
theorem IsRelativeSphereHomotopyGroup.isFinal_iff_isTrivial {n : ℕ}
    (hf : IsTruncatedMorphism n f) {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsRelativeSphereHomotopyGroup f n k b)
    (P : RelativeHomotopyGroup n f) : IsFinal _ t ↔ P.IsTrivial hf := by
  rw [hb.isFinal_iff, hasTrivialHomotopyGroup_iff_of_isTruncatedMorphism hC hf, P.isTrivial_iff hf]

/-- **HTT Proposition 6.5.1.7 for the homotopy groups defined by spheres.** Let `f` be an
`n`-truncated morphism. Its homotopy groups in degrees above `n` are trivial, and if `n ≥ 0` and
the homotopy group in degree `n` is trivial, then `f` is `(n - 1)`-truncated. -/
theorem sphereHomotopyGroups_of_isTruncatedMorphism {n : ℤ} (hf : IsTruncatedMorphism n f) {m : ℕ}
    {k : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsRelativeSphereHomotopyGroup f m k b) :
    (n < m → IsFinal _ t) ∧ ((m : ℤ) = n → IsFinal _ t → IsTruncatedMorphism (n - 1) f) := by
  constructor
  · intro hm
    exact hb.isFinal_iff.2 ((hasTrivialHomotopyGroup_iff_of_isTruncatedMorphism hC
      (hf.mono hm.le)).2 (hf.mono (by omega)))
  · rintro rfl ht
    exact (hasTrivialHomotopyGroup_iff_of_isTruncatedMorphism hC hf).1 (hb.isFinal_iff.1 ht)

end Truncated

end

end HigherToposTheory
