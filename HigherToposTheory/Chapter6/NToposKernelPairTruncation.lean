module

public import HigherToposTheory.Chapter6.PullbackObjects
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
public import HigherToposTheory.Chapter6.CechDegeneracyConnectivity
public import HigherToposTheory.Chapter6.NToposCechInduction
import all HigherToposTheory.Chapter6.CanonicalTopologyAdjoint
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import all HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import all HigherToposTheory.Chapter6.CechDegeneracyConnectivity
import all HigherToposTheory.Chapter6.CechDecalage
import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

/-!
# Kernel pairs of covers of truncated maps

In the inductive step of the proof of
[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) (April 9, 2017,
printed p. 647), `A` is a sheaf with a `k`-truncated map `A → Y`, covered by `U → A`. The proof uses
that the kernel pair `U ×_A U` has a `(k - 1)`-truncated map to `U ×_Y U`: it is the base change of
the relative diagonal `A → A ×_Y A`, which is `(k - 1)`-truncated by
[HTT Lemma 5.5.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=514). This file proves this
step in any quasicategory with pullbacks, and specialises it to presheaves. That discharges the
hypothesis `hker` of `SiteSheaves.essentialImageProperty_of_isTruncatedMorphism`.

The argument is phrased with pullback squares and the pasting law
(`IsPullbackSquare.exists_paste`), and uses the diagonal only through sections. A section of a
`k`-truncated morphism is a base change of its diagonal
(`IsPullbackSquare.exists_section_eq_baseChange_diagonal`), so it is `(k - 1)`-truncated. The map
`e ×_a e → e ×_y e` is then a base change of the section `(p, 1) : e → a ×_y e` of the projection
`a ×_y e → e`, which is a base change of `f`.

## Main results

* `isTruncatedMorphism_sub_one_of_section`: a section of a `k`-truncated morphism, `k ≥ -1`, is
  `(k - 1)`-truncated.
* `exists_isTruncatedMorphism_of_isPullbackObject`: for `f : a ⟶ y` `k`-truncated and
  `p : e ⟶ a`, every pullback `e ×_a e` has a `(k - 1)`-truncated morphism to a pullback
  `e ×_y e`.
* `IsCechNerveOf.isPullbackObject_degree_one`: the term `V₁` of a Čech nerve of `p` is a pullback
  `e ×_a e`.
* `IsCechNerveOf.exists_isTruncatedMorphism_degree_one`: the two together, for `V₁`.
* `SiteSheaves.exists_isTruncatedMorphism_cechNerve_degree_one`: the hypothesis `hker` of
  `SiteSheaves.essentialImageProperty_of_isTruncatedMorphism`, for a fully faithful right adjoint
  `G : X ⟶ P(C)` with `X` having finite limits. The target `G(U) ×_{G(Y)} G(U)` lies in the
  essential image of `G` because that essential image is stable under finite limits.
* `SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_covers`:
  `SiteSheaves.essentialImageProperty_of_isTruncatedObject` without the hypothesis `hker`.

## Boundary

The hypotheses `hGtrunc` (the values of `G` are `(n - 1)`-truncated) and `hcover` (every
`(n - 1)`-truncated canonical sheaf is covered by a value of `G`) of the induction remain. So do
the first half of the printed proof and the identification of `X` with `Shv≤n−1(C)`; see the module
docstring of `HigherToposTheory.Chapter6.NToposCechInduction`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

section General

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
private theorem homMk_comp_eq_id_of_edge_eq {y w w' : C _⦋0⦌} {s : Edge y w} {p : Edge w y}
    {s' : Edge y w'} {p' : Edge w' y} (h₁ : s.edge = s'.edge) (h₂ : p.edge = p'.edge)
    (h : homMk s ≫ homMk p = 𝟙 _) : homMk s' ≫ homMk p' = 𝟙 _ := by
  obtain rfl : w = w' := s.tgt_eq.symm.trans ((congrArg _ h₁).trans s'.tgt_eq)
  rw [← Edge.ext h₁, ← Edge.ext h₂]
  exact h

/-- **Sections of truncated morphisms.** In a quasicategory with pullbacks, let `p : w ⟶ y` be
`k`-truncated, `k ≥ -1`, and let `s : y ⟶ w` be a section of `p` in the homotopy category. Then `s`
is `(k - 1)`-truncated: it is a base change of the diagonal of `p`
(`IsPullbackSquare.exists_section_eq_baseChange_diagonal`), which is `(k - 1)`-truncated by
HTT Lemma 5.5.6.15. -/
theorem isTruncatedMorphism_sub_one_of_section (hC : IsCartesianFibration (arrowEndpoint C 1))
    {k : ℤ} (hk : -1 ≤ k) {w y : C _⦋0⦌} {p : Edge w y} (hp : IsTruncatedMorphism k p)
    {s : Edge y w} (hs : homMk s ≫ homMk p = 𝟙 _) : IsTruncatedMorphism (k - 1) s := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨Q, q₁, q₂, σ, hσ, hσs⟩ := exists_isPullbackSquare_isSquareWithSides hC p p
  obtain ⟨q, -, -, hlim, hq, -⟩ := hσ.exists_isLimitDiagram_pair hσs
  have hq' : simplicialJoinInr _ _ ≫ q = SSet.const (overcategoryVertex p) := by
    rw [hq]
    apply coprod.hom_ext <;> simp
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq'
  have hδ : IsTruncatedMorphism (k - 1)
      (hκ.apexEdge.map (simplicialOvercategoryProjection (SSet.const y))) :=
    ((isRightFibration_simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).isTruncatedMorphism_map_iff (k - 1) hκ.apexEdge).1
      ((hκ.isTruncatedObject_iff_apexEdge hlim hk).1
        ((isTruncatedMorphism_iff_isTruncatedObject_overcategory k p).1 hp))
  obtain ⟨r₁, r₂, S, hS, hSs, h₁, h₂⟩ := hκ.exists_isPullbackSquare_diagonal hlim hq'
  have hw : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
      (overcategoryVertex p) = w := simplicialOvercategoryProjection_overcategoryVertex p
  let s' : Edge y ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
      (overcategoryVertex p)) := Edge.mk s.edge s.src_eq (s.tgt_eq.trans hw.symm)
  have hs' : homMk s' ≫ homMk (overVertexEdgeStruct y (overcategoryVertex p)) = 𝟙 _ :=
    homMk_comp_eq_id_of_edge_eq (s := s) (p := p) rfl
      (overVertexEdgeStruct_overcategoryVertex p).symm hs
  obtain ⟨_, _, _, _, ρ, _, _, S₂, -, ⟨hS₂, hS₂s⟩, hρ⟩ :=
    hS.exists_section_eq_baseChange_diagonal hC hSs h₁ h₂ hs'
  have hρt := isTruncatedMorphism_left_of_isPullbackSquare hS₂ hS₂s hδ
  exact (isTruncatedMorphism_iff_of_edge (f := s') (g := s) rfl).1
    ((isTruncatedMorphism_congr_of_areHomotopic hρ).1 hρt)

/-- **Kernel pairs of covers of truncated maps.** In a quasicategory with pullbacks, let
`f : a ⟶ y` be `k`-truncated, `k ≥ -1`, let `p : e ⟶ a` be any morphism and let `x` be a pullback
`e ×_a e`. Then some pullback `P = e ×_y e` (over the composite `e ⟶ a ⟶ y` on both sides) receives a
`(k - 1)`-truncated morphism from `x`.

The map `e ×_a e ⟶ e ×_y e` is a base change of the relative diagonal of `f` (HTT Lemma 5.5.6.15).
We present it as a base change of a section instead. Let `R = a ×_y e`. Its projection `r : R ⟶ e`
is a base change of `f`, so it is `k`-truncated, and the section `σ = (p, 1) : e ⟶ R` of `r` is
`(k - 1)`-truncated (`isTruncatedMorphism_sub_one_of_section`). Let `P = e ×_a R`, which is
`e ×_y e` by pasting. Then `K = e ×_R P` is `e ×_a e` by pasting again, and its projection `K ⟶ P`
is a base change of `σ`. -/
theorem exists_isTruncatedMorphism_of_isPullbackObject
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {k : ℤ} (hk : -1 ≤ k) {a y e : C _⦋0⦌}
    {f : Edge a y} (hf : IsTruncatedMorphism k f) (p : Edge e a) {x : C _⦋0⦌}
    (hx : IsPullbackObject (homMk p) (homMk p) x) :
    ∃ (P : C _⦋0⦌) (g : Edge x P),
      IsPullbackObject (homMk p ≫ homMk f) (homMk p ≫ homMk f) P ∧
        IsTruncatedMorphism (k - 1) g := by
  obtain ⟨fp, hfp⟩ := exists_edge_homMk (homMk p ≫ homMk f)
  -- `R = a ×_y e`, with projections `c : R ⟶ a` and `r : R ⟶ e`.
  obtain ⟨R, c, r, s₁, hs₁, hs₁s⟩ := exists_isPullbackSquare_isSquareWithSides hC f fp
  have hr : IsTruncatedMorphism k r :=
    isTruncatedMorphism_left_of_isPullbackSquare ((isPullbackSquare_swap s₁).2 hs₁)
      hs₁s.swapSelfProduct hf
  -- The section `σ = (p, 1) : e ⟶ R`.
  obtain ⟨χ, hχc, hχr⟩ := hs₁.exists_hom hs₁s.left hs₁s.top hs₁s.bottom hs₁s.right (homMk p)
    (𝟙 _) (by rw [hfp, Category.id_comp])
  obtain ⟨σ, rfl⟩ := exists_edge_homMk χ
  have hσ : IsTruncatedMorphism (k - 1) σ := isTruncatedMorphism_sub_one_of_section hC hk hr hχr
  -- `P = e ×_a R`, which is `e ×_y e`.
  obtain ⟨P, π₁, π₂, sA, hsA, hsAs⟩ := exists_isPullbackSquare_isSquareWithSides hC p c
  obtain ⟨sP, _, hsP, hsPs⟩ := hsA.exists_paste hs₁ hsAs hs₁s hfp.symm
  -- `K = e ×_R P`, which is `e ×_a e`, with the base change `g : K ⟶ P` of `σ`.
  obtain ⟨K, κ₁, g, sB, hsB, hsBs⟩ := exists_isPullbackSquare_isSquareWithSides hC σ π₂
  have hg : IsTruncatedMorphism (k - 1) g :=
    isTruncatedMorphism_left_of_isPullbackSquare ((isPullbackSquare_swap sB).2 hsB)
      hsBs.swapSelfProduct hσ
  obtain ⟨sK, _, hsK, hsKs⟩ := hsB.exists_paste ((isPullbackSquare_swap sA).2 hsA) hsBs
    hsAs.swapSelfProduct hχc
  obtain ⟨i⟩ := hx.nonempty_iso (hsK.isPullbackObject hsKs)
  obtain ⟨j, hj⟩ := exists_edge_homMk i.hom
  obtain ⟨g', hg'⟩ := exists_edge_homMk (i.hom ≫ homMk g)
  have hjt : IsTruncatedMorphism (k - 1) j :=
    ((isTruncatedMorphism_neg_two_iff_isIso j).2 (by rw [hj]; infer_instance)).mono (by omega)
  refine ⟨P, g', hfp ▸ hsP.isPullbackObject hsPs, ?_⟩
  exact (isTruncatedMorphism_iff_of_homMk_comp_eq (by rw [hj, hg']) hg).1 hjt

omit [C.Quasicategory] in
/-- The corner of a pullback square over a cospan whose two sides are `f` is a pullback of `f`
with itself. -/
private theorem IsPullbackSquare.isPullbackObject_of_edge_eq {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : IsPullbackSquare s) {x a b c x' c' d' : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) {f : Edge c' d'}
    (hx : x = x') (hac : ac.edge = f.edge) (hbc : bc.edge = f.edge) :
    IsPullbackObject (homMk f) (homMk f) x' := by
  subst hx
  obtain rfl : a = c' := by rw [← ac.src_eq, hac, f.src_eq]
  obtain rfl : c = d' := by rw [← ac.tgt_eq, hac, f.tgt_eq]
  obtain rfl : b = a := by rw [← bc.src_eq, hbc, f.src_eq]
  obtain rfl := Edge.ext hac
  obtain rfl := Edge.ext hbc
  exact hs.isPullbackObject h

open AugmentedSimplicialObjectIn in
/-- **The kernel pair in a Čech nerve.** For a Čech nerve `V` of `f : c ⟶ d`, the term `V₁` is a
pullback `c ×_d c`. The square is the décalage square of `V` in degree `0`
(`isCartesianEdge_decalageTransformation_of_isCechNerve`). -/
theorem IsCechNerveOf.isPullbackObject_degree_one {V : AugmentedSimplicialObjectIn C}
    {c d : C _⦋0⦌} {f : Edge c d} (hV : IsCechNerveOf V f) :
    IsPullbackObject (homMk f) (homMk f) (SSet.yonedaEquiv (V.forget.degree 1)) := by
  have hs := (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1
    (isCartesianEdge_decalageTransformation_of_isCechNerve hV.1 0)
  let g : augmentedOrdinal.{u} 0 ⟶ op (AsSmall.up.obj WithInitial.star) :=
    augmentedEmptyIsTerminal.from _
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge) ≫
      augmentedShiftArrow ≫ V
  have hs' : IsPullbackSquare s := by
    refine (congrArg IsPullbackSquare ?_).mp hs
    rw [uncurry_natural_left, decalageTransformation, uncurry_curry]
    rfl
  have hfirst (i : Fin 2) (b : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)
      (hb : (SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) = augmentedOrdinalVertex b) :
      SSet.yonedaEquiv.symm (V.structureEdge (augmentedShiftProjection.app b)).edge =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s := by
    dsimp only [s]
    rw [← Category.assoc, lift_whiskerLeft, SSet.const_comp, hb, ← Category.assoc,
      lift_const_comp_shiftArrow, yonedaEquiv_symm_structureEdge]
  have hsecond (i : Fin 2) :
      SSet.yonedaEquiv.symm
          (V.structureEdge ((augmentedShiftArrowCurried.{u}.obj (ULift.up i)).map g)).edge =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ s := by
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge) =
          SSet.yonedaEquiv.symm (augmentedOrdinalEdge g).edge ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := by
      rw [lift_whiskerLeft, Category.id_comp, comp_lift, SSet.comp_const, Category.comp_id]
    dsimp only [s]
    rw [← Category.assoc, h, Category.assoc, ← Category.assoc _ augmentedShiftArrow,
      lift_const_comp_augmentedShiftArrow, yonedaEquiv_symm_structureEdge]
    refine Eq.trans (congrArg (· ≫ V) ?_) (Category.assoc _ _ V)
    apply SSet.yonedaEquiv.injective
    refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    refine Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _).symm)
    refine ComposableArrows.ext₁ rfl rfl ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  have hsq := (⟨hfirst 0 _ rfl, hsecond 0, hsecond 1,
    hfirst 1 (op (AsSmall.up.obj WithInitial.star)) rfl⟩ : IsSquareWithSides s _ _ _ _)
  refine hs'.isPullbackObject_of_edge_eq hsq ?_ ?_ ?_
  · rw [AugmentedSimplicialObjectIn.forget_degree]
    rfl
  · refine (congrArg (V.app (op ⦋1⦌)) ?_).trans hV.2
    exact ComposableArrows.ext₁ rfl rfl (augmentedEmptyIsTerminal.hom_ext _ _)
  · refine (congrArg (V.app (op ⦋1⦌)) ?_).trans hV.2
    exact ComposableArrows.ext₁ rfl rfl (augmentedEmptyIsTerminal.hom_ext _ _)

/-- **HTT Lemma 5.5.6.15, for the kernel pair of a cover** (the step "`U ×_X U` is
`(k - 1)`-truncated over `U ×_Y U`" of the proof of HTT Proposition 6.4.3.6). In a quasicategory
with pullbacks, let `f : a ⟶ y` be `k`-truncated, `k ≥ -1`, let `p : e ⟶ a` be a morphism and let
`V` be a Čech nerve of `p`. Then `V₁ = e ×_a e` has a `(k - 1)`-truncated morphism to some pullback
`P = e ×_y e` of the composite `e ⟶ a ⟶ y` with itself. -/
theorem IsCechNerveOf.exists_isTruncatedMorphism_degree_one
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {k : ℤ} (hk : -1 ≤ k) {a y e : C _⦋0⦌}
    {f : Edge a y} (hf : IsTruncatedMorphism k f) {p : Edge e a}
    {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerveOf V p) :
    ∃ (P : C _⦋0⦌) (g : Edge (SSet.yonedaEquiv (V.forget.degree 1)) P),
      IsPullbackObject (homMk p ≫ homMk f) (homMk p ≫ homMk f) P ∧
        IsTruncatedMorphism (k - 1) g :=
  exists_isTruncatedMorphism_of_isPullbackObject hC hk hf p hV.isPullbackObject_degree_one

end General

/-! ### Presheaves -/

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory]
variable {X : SSet.{u + 1}} [X.Quasicategory] {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}

omit [C.Quasicategory] in
/-- **The kernel-pair step of HTT Proposition 6.4.3.6** (the hypothesis `hker` of
`essentialImageProperty_of_isTruncatedMorphism`). Let `G : X ⟶ P(C)` be a fully faithful right
adjoint, with `X` admitting finite limits. Let `f : A ⟶ G(Y)` be `k`-truncated, `k ≥ -1`, let
`p : G(U) ⟶ A` be a morphism and `V` a Čech nerve of `p`. Then `V₁ = G(U) ×_A G(U)` has a
`(k - 1)`-truncated morphism to a value of `G`, namely to `G(U) ×_{G(Y)} G(U)`, which lies in the
essential image of `G` because that essential image is stable under finite limits. -/
theorem exists_isTruncatedMorphism_cechNerve_degree_one (adj : IsQuasicategoryLeftAdjoint F G)
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {k : ℤ}
    (hk : -1 ≤ k) {A : (presheaves C) _⦋0⦌} {Y U : X _⦋0⦌}
    (f : (presheaves C).Edge A (G.app (op ⦋0⦌) Y)) (hf : IsTruncatedMorphism k f)
    (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A) (V : AugmentedSimplicialObjectIn (presheaves C))
    (hV : IsCechNerveOf V p) :
    ∃ (Y' : X _⦋0⦌) (g : (presheaves C).Edge (SSet.yonedaEquiv (V.forget.degree 1))
      (G.app (op ⦋0⦌) Y')), IsTruncatedMorphism (k - 1) g := by
  obtain ⟨P, g, hP, hg⟩ :=
    hV.exists_isTruncatedMorphism_degree_one isCartesianFibration_arrowEndpoint_presheaves hk hf
  have hG : IsLeftExact G := IsQuasicategoryLeftAdjoint.isLeftExact_right adj hX
  obtain ⟨Y', ⟨i⟩⟩ := (isStableUnderFiniteLimits_essentialImageProperty hX hG hGff).prop_of_isPullbackObject hP
    ⟨HomotopyCategory.mk U, ⟨Iso.refl _⟩⟩ ⟨HomotopyCategory.mk U, ⟨Iso.refl _⟩⟩
    ⟨HomotopyCategory.mk Y, ⟨Iso.refl _⟩⟩
  obtain ⟨y', rfl⟩ : ∃ y', HomotopyCategory.mk y' = Y' := ⟨HomotopyCategory.objEquiv Y', rfl⟩
  obtain ⟨j, hj⟩ := exists_edge_homMk (x := P) (y := G.app (op ⦋0⦌) y') i.inv
  obtain ⟨g', hg'⟩ := exists_edge_homMk (homMk g ≫ homMk j)
  have hjt : IsTruncatedMorphism (k - 1) j :=
    ((isTruncatedMorphism_neg_two_iff_isIso j).2 (by rw [hj]; exact i.symm.isIso_hom)).mono
      (by omega)
  exact ⟨y', g', (isTruncatedMorphism_iff_of_homMk_comp_eq hg'.symm hjt).1 hg⟩

/-- **HTT Proposition 6.4.3.6, the induction without the kernel-pair hypothesis.** Under the
hypotheses of `essentialImageProperty_of_isTruncatedObject` other than `hker`, which is discharged by
`exists_isTruncatedMorphism_cechNerve_degree_one`, every `(n - 1)`-truncated sheaf for the canonical
topology lies in the essential image of `G`. The hypotheses `hGtrunc` and `hcover` remain. -/
theorem essentialImageProperty_of_isTruncatedObject_of_covers
    (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {n : ℕ}
    (heff : ∀ Q : SimplicialObjectIn X, IsNEfficientGroupoid n Q → IsEffectiveGroupoid Q)
    (hGtrunc : ∀ x : X _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) (G.app (op ⦋0⦌) x))
    (hcover : ∀ A : (presheaves C) _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) A →
      A ∈ (sheavesOnSite
        (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌) →
      ∃ (U : X _⦋0⦌) (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A), IsEffectiveEpimorphism p)
    {A : (presheaves C) _⦋0⦌} (hA : IsTruncatedObject ((n : ℤ) - 1) A)
    (hAsh : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    essentialImageProperty G (HomotopyCategory.mk A) :=
  essentialImageProperty_of_isTruncatedObject adj hC hf hUniv hColim hff hgen hGff hX heff
    hGtrunc hcover (fun hk _ _ _ f hf p V hV ↦
      exists_isTruncatedMorphism_cechNerve_degree_one adj hGff hX hk f hf p V hV) hA hAsh

end SiteSheaves

end

end HigherToposTheory
