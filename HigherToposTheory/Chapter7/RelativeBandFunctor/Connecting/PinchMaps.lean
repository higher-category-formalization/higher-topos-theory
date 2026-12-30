module

public import HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
public import HigherToposTheory.Chapter7.SphereComultiplication
import HigherToposTheory.Chapter2.UndercategoryFibers
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

/-!
# Pinch maps and limits of arrow diagrams

The two pinch maps of a sphere comultiplication determine the product diagrams
used to check that the connecting map of HTT Remark 6.5.1.5 preserves multiplication.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- Restriction of slices over constant diagrams at `w` along an anodyne map is a trivial Kan
fibration. -/
theorem wedgeRestrict {D K L : SSet.{u}} [D.Quasicategory] (w : D _⦋0⦌)
    {i : L ⟶ K} (hj : anodyneExtensions i) :
    trivialKanFibrations (simplicialOvercategoryRestrict i (p := SSet.const w)
      (r := SSet.const w) (SSet.comp_const i w)) := by
  have hi : i ≫ (SSet.const w : K ⟶ D) = SSet.const w := SSet.comp_const i w
  let z : (Δ[0] : SSet.{u}) ⟶ D := SSet.const w
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B k hk
  let : Mono k := hk
  refine ⟨fun {t s} sq ↦ ?_⟩
  let S := simplicialOvercategoryHomEquiv (SSet.const w : L ⟶ D) B s
  let T := simplicialOvercategoryHomEquiv (SSet.const w : K ⟶ D) A t
  let g : B ⟶ D := simplicialJoinInl B L ≫ S.val
  have hTS : simplicialJoinBifunctor.map (𝟙 A ×ₘ i) ≫ T.val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 L) ≫ S.val := by
    rw [← simplicialOvercategoryHomEquiv_restrict i hi, ← simplicialOvercategoryHomEquiv_naturality]
    exact congrArg (fun u ↦ (simplicialOvercategoryHomEquiv _ _ u).val) sq.w
  have hT : simplicialJoinInl A K ≫ T.val = k ≫ g := by
    have h := congrArg (simplicialJoinInl A L ≫ ·) hTS
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      simplicialJoinInl_naturality, Category.assoc] at h
    exact h
  let s' : L ⟶ simplicialUndercategoryFiber g z :=
    pullback.lift ((simplicialUndercategoryHomEquiv g L).symm ⟨S.val, rfl⟩)
      (stdSimplex.isTerminalObj₀.from L) (by
        rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
        exact S.property.trans (SSet.comp_const _ _).symm)
  let t' : K ⟶ simplicialUndercategoryFiber (k ≫ g) z :=
    pullback.lift ((simplicialUndercategoryHomEquiv (k ≫ g) K).symm ⟨T.val, hT⟩)
      (stdSimplex.isTerminalObj₀.from K) (by
        rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
        exact T.property.trans (SSet.comp_const _ _).symm)
  have sq' : CommSq s' i (simplicialUndercategoryFiberRestrict g k z) t' := by
    refine ⟨pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    apply (simplicialUndercategoryHomEquiv (k ≫ g) L).injective
    apply Subtype.ext
    rw [Category.assoc, simplicialUndercategoryFiberChange_fst, ← Category.assoc s',
      pullback.lift_fst, simplicialUndercategoryHomEquiv_change, Category.comp_id,
      Equiv.apply_symm_apply, Category.assoc i, pullback.lift_fst,
      simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hTS.symm
  let := fibration_simplicialUndercategoryFiberRestrict g k z
  have := hj (simplicialUndercategoryFiberRestrict g k z) (HomotopicalAlgebra.mem_fibrations _)
  let G := simplicialUndercategoryHomEquiv g K
    (sq'.lift ≫ pullback.fst (simplicialUndercategoryProjection g) z)
  have hG_inr : simplicialJoinInr B K ≫ G.val = SSet.const w := by
    rw [← simplicialUndercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (sq'.lift ≫ pullback.snd (simplicialUndercategoryProjection g) z)
        (stdSimplex.isTerminalObj₀.from K)]
    exact SSet.comp_const _ _
  have hG₁ : simplicialJoinBifunctor.map (𝟙 B ×ₘ i) ≫ G.val = S.val := by
    rw [← simplicialUndercategoryHomEquiv_naturality, ← Category.assoc, sq'.fac_left,
      pullback.lift_fst, Equiv.apply_symm_apply]
  have hG₂ : simplicialJoinBifunctor.map (k ×ₘ 𝟙 K) ≫ G.val = T.val := by
    have h := congrArg (fun u ↦
      (simplicialUndercategoryHomEquiv (k ≫ g) K
        (u ≫ pullback.fst (simplicialUndercategoryProjection (k ≫ g)) z)).val) sq'.fac_right
    rw [Category.assoc, simplicialUndercategoryFiberChange_fst, ← Category.assoc sq'.lift,
      simplicialUndercategoryHomEquiv_change, Category.comp_id, pullback.lift_fst,
      Equiv.apply_symm_apply] at h
    exact h
  refine ⟨⟨(simplicialOvercategoryHomEquiv (SSet.const w : K ⟶ D) B).symm ⟨G.val, hG_inr⟩,
    ?_, ?_⟩⟩
  · apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    exact hG₂
  · apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
    exact hG₁

namespace RelativeHomotopySequence

attribute [local instance] quasicategory_simplicialOvercategory

/-- Transport existence of a limit diagram along a categorical equivalence of overcategories from a
finite diagram in an ∞-topos. -/
theorem fromFiniteDiagram {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsInfinityTopos.{u, u + 1} D)
    {K L : SSet.{u + 1}} [K.Finite] (f : K ⟶ D) (g : L ⟶ D)
    {P : simplicialOvercategory g ⟶ simplicialOvercategory f} (hP : categoricalEquivalences P) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u + 1}) L ⟶ D,
      simplicialJoinInr _ _ ≫ q = g ∧ IsLimitDiagram q := by
  obtain ⟨t, ht, hl⟩ := hD.connectivityAmbient.exists_isLimitDiagram K f
  have hx : IsFinal (simplicialOvercategory f) ((simplicialOvercategoryVertexEquiv f).symm ⟨t, ht⟩) := by
    change IsInfinityLimit f _
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  obtain ⟨Q, hPQ, hQP⟩ := (categoricalEquivalences_iff_exists_inverse P).1 hP
  have hQ : categoricalEquivalences Q :=
    (categoricalEquivalences_iff_exists_inverse Q).2 ⟨P, hQP, hPQ⟩
  let y := Q.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv f).symm ⟨t, ht⟩)
  have hy : IsFinal (simplicialOvercategory g) y :=
    (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hQ _).1 hx
  exact ⟨_, (simplicialOvercategoryVertexEquiv g y).property,
    (isInfinityLimit_iff_isLimitDiagram g y).1 hy⟩

/-- Constant diagrams of shape `R` admit limit cones whenever there is an anodyne map from a finite
simplicial set `W` into `R`. -/
theorem wedgeLimit {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsInfinityTopos.{u, u + 1} D)
    {W R : SSet.{u + 1}} [W.Finite] {j : W ⟶ R} (hj : anodyneExtensions j) (x : D _⦋0⦌) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u + 1}) R ⟶ D,
      simplicialJoinInr _ _ ≫ q = SSet.const x ∧ IsLimitDiagram q :=
  fromFiniteDiagram hD (SSet.const x : W ⟶ D) _
    (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ wedgeRestrict x hj))

/-- Arrow-shape limit cones exist for any map `i : A ⟶ B` receiving anodyne comparisons from a map
`i' : A' ⟶ B'` of finite simplicial sets. -/
theorem wedgeArrow {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsInfinityTopos.{u, u + 1} D)
    {x y : D _⦋0⦌} (e : Edge x y) {A B A' B' : SSet.{u + 1}} [A'.Finite] [B'.Finite]
    {i : A ⟶ B} {i' : A' ⟶ B'} {a : A' ⟶ A} {b : B' ⟶ B}
    (ha : anodyneExtensions a) (hb : anodyneExtensions b) (hw : a ≫ i = i' ≫ b) :
    Nonempty (EdgeLimitCone e (arrowShapeProj i)) := by
  have H := categoricalEquivalences_restrict_arrowShapeMap e a b hw
    (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ wedgeRestrict x ha))
    (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ wedgeRestrict y ha))
    (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ wedgeRestrict y hb))
  obtain ⟨q, hq, hl⟩ := fromFiniteDiagram hD _ _ H
  exact ⟨⟨q, hq, hl⟩⟩

/-- Existence of a sphere comultiplication wedge and Kan replacement in every degree `m + 1`. -/
theorem hasPinch (m : ℕ) : ∃ (W R : SSet.{u + 1}) (_ : R.KanComplex) (r : R _⦋0⦌)
    (i₁ i₂ : Equator (m + 1) ⟶ W) (j : W ⟶ R) (c : Equator (m + 1) ⟶ R),
    IsSphereComultiplication i₁ i₂ j r c := by
  let pt := (SSet.const (boundaryLastVertex (m + 1)) : (Δ[0] : SSet.{u + 1}) ⟶ Equator (m + 1))
  obtain ⟨R, hR, j, r, c, h, -⟩ := exists_isSphereComultiplication (n := m) (IsPushout.of_hasPushout pt pt)
  exact ⟨_, R, hR, r, _, _, j, c, h⟩

/-- Both arrow-shape limit cones needed by `BoundaryMul` for a sphere comultiplication `W ⟶ R`. -/
theorem pinchArrows {D : SSet.{u + 1}} [D.Quasicategory] (hD : IsInfinityTopos.{u, u + 1} D)
    {x y : D _⦋0⦌} (e : Edge x y) {m : ℕ} {W R : SSet.{u + 1}} [R.KanComplex]
    {r : R _⦋0⦌} {i₁ i₂ : Equator (m + 1) ⟶ W} {j : W ⟶ R} {c : Equator (m + 1) ⟶ R}
    (h : IsSphereComultiplication i₁ i₂ j r c) :
    Nonempty (EdgeLimitCone e (arrowShapeProj (SSet.const r : (Δ[0] : SSet.{u + 1}) ⟶ R))) ∧
    Nonempty (EdgeLimitCone e (arrowShapeProj (stdSimplex.isTerminalObj₀.from R))) := by
  let := h.finite
  constructor
  · refine wedgeArrow hD e
      (i' := (SSet.const (i₁.app (op ⦋0⦌) (boundaryLastVertex (m + 1))) : (Δ[0] : SSet.{u + 1}) ⟶ W))
      (a := 𝟙 (Δ[0] : SSet.{u + 1})) (anodyneExtensions.of_isIso _) h.anodyne ?_
    rw [Category.id_comp, SSet.const_comp]
    exact congrArg SSet.const h.inl_app.symm
  · exact wedgeArrow hD e (i' := stdSimplex.isTerminalObj₀.from W)
      (b := 𝟙 (Δ[0] : SSet.{u + 1})) h.anodyne (anodyneExtensions.of_isIso _)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)

end RelativeHomotopySequence

end

end HigherToposTheory
