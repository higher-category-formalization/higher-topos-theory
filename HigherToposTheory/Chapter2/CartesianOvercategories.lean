/-
The private `opStdSimplexMap_bijective'` and `opVertexMap_comp'` are adapted from the private
`opStdSimplexMap_bijective` and `opVertexMap_comp` in
LeanFormalizations/Quasicategories/CartesianFibrationOpposite.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41. The passage to opposites in
`IsCocartesianFibration.isCocartesianEdge_simplicialOvercategoryPostcomp_iff` follows the proof
of `cocartesianFibrations_iff_op_cartesianFibrations` in the same file.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.OvercategoryRelativeFiber
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting

/-!
# Cartesian fibrations and overcategories

HTT Propositions 2.4.3.1 and 2.4.3.2 (April 9, 2017, printed pp. 127–130,
[PDF pp. 145–148](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=145)). Let `p : C ⟶ D` be a
map and `q : K ⟶ C` a diagram. The induced map `p' : C_{/q} ⟶ D_{/pq}` is
`simplicialOvercategoryPostcomp q p`, and the image of an edge of `C_{/q}` in `C` is its composite
with `simplicialOvercategoryProjection q`.

## Proposition 2.4.3.1

For an inner fibration `p`, the map `C_{/q} ⟶ C ×_D D_{/pq}` is a right fibration. This is the
dual of the first assertion of Proposition 2.1.2.1 for the empty subdiagram, transferred from the
shared `rightFibrations_leftJoinExtensionsRelativeProjection`. So `p'` is an inner fibration, and an
edge of `C_{/q}` whose image in `C` is `p`-Cartesian is `p'`-Cartesian by Proposition 2.4.1.3.
This is assertion (ii) of the source proof. The source extends over the simplices of `K` with
Zorn's lemma; here that extension is the lifting property of the right fibration. For a Cartesian
fibration `p`, assertion (i) lifts a
`p`-Cartesian edge of `C` along the right fibration, and `p'` is a Cartesian fibration.

The source leaves the "only if" direction of (2) implicit. A `p'`-Cartesian edge `f` is compared
with a lift `f₁` from (i) through a 2-simplex whose first edge `u` lies over a degenerate edge of
`D_{/pq}` (`IsCartesianFibration.isCartesianEdge_comp_of_forall_exists`). By Proposition 2.4.1.7
for Cartesian fibrations over an arbitrary base, `u` is `p'`-Cartesian. It is then an equivalence in
its fiber, and its image in `C` is `p`-Cartesian
(`IsCartesianFibration.isCartesianEdge_comp_of_comp_eq_const`).

## Proposition 2.4.3.2

The statements use the shared coCartesian edges `IsCocartesianEdge`, given by the relative
undercategory comparison at the initial vertex. The source defines a `p`-coCartesian edge as a
`pᵒᵖ`-Cartesian edge of the opposite. The two agree by the shared
`isCocartesianEdge_iff_isCartesianEdge_op`, and (2) is also stated in the source's form.

The source proves (i) and (ii) by extending over the simplices of `K` with Zorn's lemma, filling
first outer horns whose initial edge is `p`-coCartesian. Here each is a single lifting problem
against the relative undercategory comparison of a `p`-coCartesian edge, which lifts against every
monomorphism. For (i) the monomorphism is `∅ ⟶ K`. For (ii) the join is reassociated, so that
`(Δ¹ ⋆ A ⊔_{Δ⁰ ⋆ A} Δ⁰ ⋆ B) ⋆ K ⟶ (Δ¹ ⋆ B) ⋆ K` becomes the joined pushout for the monomorphism
`A ⋆ K ⟶ B ⋆ K`. Both hold for every map `p`. The "only if" direction of (2) applies the argument
for Proposition 2.4.3.1 to the opposites of `p'` and `p`, which are Cartesian fibrations.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The relative projection of an overcategory -/

/-- The map `C_{/q} ⟶ C ×_D D_{/pq}` induced by the projection and by `p`. It is the
overcategory comparison of the dual of HTT Proposition 2.1.2.1 for the empty subdiagram of `K`,
with `C_{/∅}` and `D_{/∅}` identified with `C` and `D`. It differs from
`relativeSimplicialOvercategoryProjection` in `CartesianMappingFibers`, which projects the target
of the general relative overcategory comparison to the ambient simplicial set: the map here is
itself a comparison map, not a projection out of its target. -/
def simplicialOvercategoryRelativeProjection {K C D : SSet.{u}} (q : K ⟶ C) (p : C ⟶ D) :
    simplicialOvercategory q ⟶ pullback p (simplicialOvercategoryProjection (q ≫ p)) :=
  pullback.lift (simplicialOvercategoryProjection q) (simplicialOvercategoryPostcomp q p)
    (simplicialOvercategoryChange_projection q (𝟙 K) p (Category.id_comp _)).symm

@[reassoc (attr := simp)]
theorem simplicialOvercategoryRelativeProjection_fst {K C D : SSet.{u}} (q : K ⟶ C)
    (p : C ⟶ D) :
    simplicialOvercategoryRelativeProjection q p ≫ pullback.fst _ _ =
      simplicialOvercategoryProjection q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem simplicialOvercategoryRelativeProjection_snd {K C D : SSet.{u}} (q : K ⟶ C)
    (p : C ⟶ D) :
    simplicialOvercategoryRelativeProjection q p ≫ pullback.snd _ _ =
      simplicialOvercategoryPostcomp q p :=
  pullback.lift_snd _ _ _

/-- The overcategory projections commute with `p` and the induced map. -/
theorem simplicialOvercategoryPostcomp_projection {K C D : SSet.{u}} (q : K ⟶ C) (p : C ⟶ D) :
    simplicialOvercategoryPostcomp q p ≫ simplicialOvercategoryProjection (q ≫ p) =
      simplicialOvercategoryProjection q ≫ p :=
  simplicialOvercategoryChange_projection q (𝟙 K) p (Category.id_comp _)

private theorem isPullback_relativeProjection_shared {K C D : SSet.{u}} (q : K ⟶ C)
    (p : C ⟶ D) :
    IsPullback (pullback.fst p (simplicialOvercategoryProjection (q ≫ p)))
      (pullback.snd p (simplicialOvercategoryProjection (q ≫ p)) ≫
        (simplicialOvercategoryIsoShared (q ≫ p)).hom)
      p (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (q ≫ p)) :=
  (IsPullback.of_hasPullback p (simplicialOvercategoryProjection (q ≫ p))).of_iso (Iso.refl _)
    (Iso.refl _) (simplicialOvercategoryIsoShared (q ≫ p)) (Iso.refl _)
    (by simp) (by simp) (by simp)
    (by rw [Iso.refl_hom, Category.comp_id, simplicialOvercategoryIsoShared_projection])

/-- The Book relative projection is isomorphic, as an arrow, to the shared one. -/
private def simplicialOvercategoryRelativeProjectionIsoShared {K C D : SSet.{u}} (q : K ⟶ C)
    (p : C ⟶ D) :
    Arrow.mk (simplicialOvercategoryRelativeProjection q p) ≅
      Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeProjection q p) :=
  Arrow.isoMk (simplicialOvercategoryIsoShared q)
    (isPullback_relativeProjection_shared q p).isoPullback (by
      change (simplicialOvercategoryIsoShared q).hom ≫
          LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeProjection q p =
        simplicialOvercategoryRelativeProjection q p ≫
          (isPullback_relativeProjection_shared q p).isoPullback.hom
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst,
          LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeProjection_fst,
          simplicialOvercategoryRelativeProjection_fst, simplicialOvercategoryIsoShared_projection]
      · rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd,
          LeanFormalizations.Quasicategories.leftJoinExtensionsRelativeProjection_snd,
          simplicialOvercategoryRelativeProjection_snd_assoc]
        exact (simplicialOvercategoryPostcomp_isoShared q p).symm)

/-- For an inner fibration `p`, the map `C_{/q} ⟶ C ×_D D_{/pq}` is a right fibration. This is
the dual of the first assertion of HTT Proposition 2.1.2.1 for the empty subdiagram. -/
theorem isRightFibration_simplicialOvercategoryRelativeProjection {K C D : SSet.{u}}
    (q : K ⟶ C) (p : C ⟶ D) [InnerFibration p] :
    IsRightFibration (simplicialOvercategoryRelativeProjection q p) :=
  (isRightFibration_iff_rightFibrations _).2
    ((LeanFormalizations.Quasicategories.rightFibrations.arrow_mk_iso_iff
      (simplicialOvercategoryRelativeProjectionIsoShared q p)).2
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsRelativeProjection q p))

/-- By the dual of HTT Proposition 2.1.2.1, for an inner fibration `p` the induced map
`p' : C_{/q} ⟶ D_{/pq}` is an inner fibration. It is the right fibration
`C_{/q} ⟶ C ×_D D_{/pq}` followed by a base change of `p`. -/
instance innerFibration_simplicialOvercategoryPostcomp {K C D : SSet.{u}} (q : K ⟶ C)
    (p : C ⟶ D) [InnerFibration p] : InnerFibration (simplicialOvercategoryPostcomp q p) := by
  rw [← simplicialOvercategoryRelativeProjection_snd, innerFibration_iff]
  exact innerFibrations.comp_mem _ _
    (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryRelativeProjection q p)))
    ((innerFibration_iff _).1 inferInstance)

/-! ### Cartesian edges detected by a map of Cartesian fibrations -/

/-- Let `P : X ⟶ T` be an inner fibration and `p : C ⟶ D` a Cartesian fibration, related by a
commutative square `F ≫ p = P ≫ G`. If `u` is a `P`-Cartesian edge over a degenerate edge of
`T`, then `F(u)` is `p`-Cartesian. The edge `u` is Cartesian in its fiber, a quasicategory over
`Δ[0]`, so it is an equivalence there by Remark 2.4.1.4 (∗). Its image in the fiber of `p` is an
equivalence, hence Cartesian over `Δ[0]`. So `F(u)` is locally `p`-Cartesian, hence
`p`-Cartesian by Proposition 2.4.2.8. -/
theorem IsCartesianFibration.isCartesianEdge_comp_of_comp_eq_const {X T C D : SSet.{u}}
    {P : X ⟶ T} [InnerFibration P] {p : C ⟶ D} (hp : IsCartesianFibration p)
    {F : X ⟶ C} {G : T ⟶ D} (w : F ≫ p = P ≫ G) {u : (Δ[1] : SSet.{u}) ⟶ X}
    {t : (Δ[0] : SSet.{u}) ⟶ T} (hu : IsCartesianEdge P u)
    (hut : u ≫ P = stdSimplex.σ 0 ≫ t) : IsCartesianEdge p (u ≫ F) := by
  have : InnerFibration p := hp.innerFibration
  have : (pullback P t).Quasicategory := quasicategory_of_innerFibration (pullback.snd P t)
  have : (pullback p (t ≫ G)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (t ≫ G))
  let u' : (Δ[1] : SSet.{u}) ⟶ pullback P t := pullback.lift u (stdSimplex.σ 0) hut
  have hu' : IsCartesianEdge (pullback.snd P t) u' :=
    isCartesianEdge_of_isPullback (IsPullback.of_hasPullback P t) u' (by
      rw [pullback.lift_fst]
      exact hu)
  let m : pullback P t ⟶ pullback p (t ≫ G) :=
    pullback.lift (pullback.fst P t ≫ F) (pullback.snd P t) (by
      rw [Category.assoc, w, ← Category.assoc, pullback.condition, Category.assoc])
  have he : yonedaEquiv.symm (Edge.mk' (yonedaEquiv u')).edge = u' := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]
  rw [← he, isCartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal _
      stdSimplex.isTerminalObj₀] at hu'
  obtain ⟨I⟩ := hu'
  have hc : IsCartesianEdge (pullback.snd p (t ≫ G)) (u' ≫ m) := by
    have he' : yonedaEquiv.symm (Edge.mk' (yonedaEquiv (u' ≫ m))).edge = u' ≫ m := by
      rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    rw [← he', isCartesianEdge_iff_shared,
      LeanFormalizations.Quasicategories.isCartesianEdge_iff_invStruct_of_isTerminal _
        stdSimplex.isTerminalObj₀]
    exact ⟨(I.map m).ofEq (by rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, yonedaEquiv_comp])⟩
  have hm : (u' ≫ m) ≫ pullback.fst p (t ≫ G) = u ≫ F := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
  rw [← hm]
  exact hp.isCartesianEdge_of_isLocallyCartesianEdge
    ((isLocallyCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p (t ≫ G)) _).1
      hc.isLocallyCartesianEdge)

/-- Let `P : X ⟶ T` and `p : C ⟶ D` be Cartesian fibrations related by a commutative square
`F ≫ p = P ≫ G`. Suppose that every edge of `T` ending at the image of a vertex `y` of `X` has
a `P`-Cartesian lift ending at `y` whose image under `F` is `p`-Cartesian. Then `F` carries every
`P`-Cartesian edge `f` to a `p`-Cartesian edge. Compare `f` with such a lift `f₁` of `P(f)`
through a 2-simplex `σ` with last edge `f₁` and long edge `f` over a degenerate 2-simplex. The
first edge `u` of `σ` is `P`-Cartesian by Proposition 2.4.1.7, and it lies over a degenerate
edge, so `F(u)` is `p`-Cartesian. Then `F(f)` is `p`-Cartesian by Proposition 2.4.1.7. -/
theorem IsCartesianFibration.isCartesianEdge_comp_of_forall_exists {X T C D : SSet.{u}}
    {P : X ⟶ T} (hP : IsCartesianFibration P) {p : C ⟶ D} (hp : IsCartesianFibration p)
    {F : X ⟶ C} {G : T ⟶ D} (w : F ≫ p = P ≫ G)
    (hlift : ∀ (y : (Δ[0] : SSet.{u}) ⟶ X) (e : (Δ[1] : SSet.{u}) ⟶ T),
      y ≫ P = stdSimplex.δ (0 : Fin 2) ≫ e →
      ∃ f₁ : (Δ[1] : SSet.{u}) ⟶ X, stdSimplex.δ (0 : Fin 2) ≫ f₁ = y ∧ f₁ ≫ P = e ∧
        IsCartesianEdge P f₁ ∧ IsCartesianEdge p (f₁ ≫ F))
    {f : (Δ[1] : SSet.{u}) ⟶ X} (hf : IsCartesianEdge P f) : IsCartesianEdge p (f ≫ F) := by
  have : InnerFibration P := hP.innerFibration
  obtain ⟨f₁, hf₁y, hf₁e, hf₁, hf₁F⟩ := hlift (stdSimplex.δ 0 ≫ f) (f ≫ P) (Category.assoc _ _ _)
  obtain ⟨t, ht₀, ht₁, htP⟩ := exists_triangle_of_isCartesianEdge P hf₁ hf₁y hf₁e
  have hu : IsCartesianEdge P (stdSimplex.δ 2 ≫ t) :=
    (hP.isCartesianEdge_first_iff_long t (by rw [ht₀]; exact hf₁)).2 (by rw [ht₁]; exact hf)
  have hut : (stdSimplex.δ 2 ≫ t) ≫ P =
      stdSimplex.σ 0 ≫ (stdSimplex.δ (1 : Fin 2) ≫ f ≫ P) := by
    rw [Category.assoc, htP, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have huF := hp.isCartesianEdge_comp_of_comp_eq_const w hu hut
  have h := (hp.isCartesianEdge_first_iff_long (t ≫ F)
    (by rw [← Category.assoc, ht₀]; exact hf₁F)).1
    (by rw [← Category.assoc]; exact huF)
  rwa [← Category.assoc, ht₁] at h

/-! ### Proposition 2.4.3.1 -/

/-- Part of the proof of HTT Proposition 2.4.3.1: for an inner fibration `p`, an edge of
`C_{/q}` whose image in `C` is `p`-Cartesian is `p'`-Cartesian, where
`p' : C_{/q} ⟶ D_{/pq}` is the induced map. Factor `p'` as the right fibration
`C_{/q} ⟶ C ×_D D_{/pq}`, for which every edge is Cartesian, followed by a base change of `p`,
for which the edge is Cartesian by Proposition 2.4.1.3 (2). Proposition 2.4.1.3 (3) concludes. -/
theorem isCartesianEdge_simplicialOvercategoryPostcomp_of_isCartesianEdge {K C D : SSet.{u}}
    (q : K ⟶ C) (p : C ⟶ D) [InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q)
    (hf : IsCartesianEdge p (f ≫ simplicialOvercategoryProjection q)) :
    IsCartesianEdge (simplicialOvercategoryPostcomp q p) f := by
  rw [← simplicialOvercategoryRelativeProjection_snd]
  exact isCartesianEdge_comp _ _ f
    (((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      (isRightFibration_simplicialOvercategoryRelativeProjection q p)).2 f)
    (isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p _) _ (by
      rw [Category.assoc, simplicialOvercategoryRelativeProjection_fst]
      exact hf))

/-- Assertion (i) in the proof of HTT Proposition 2.4.3.1. Let `p` be a Cartesian fibration. For
a vertex `y` of `C_{/q}` and an edge `e` of `D_{/pq}` ending at `p'(y)`, there is an edge of
`C_{/q}` ending at `y` over `e` whose image in `C` is `p`-Cartesian. It is `p'`-Cartesian. The
source lifts a `p`-Cartesian edge of `C` along the inner anodyne map of Lemma 2.1.2.3; here it is
lifted along the right fibration `C_{/q} ⟶ C ×_D D_{/pq}`. -/
theorem IsCartesianFibration.exists_isCartesianEdge_simplicialOvercategoryPostcomp
    {K C D : SSet.{u}} {p : C ⟶ D} (hp : IsCartesianFibration p) (q : K ⟶ C)
    (y : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (q ≫ p))
    (he : y ≫ simplicialOvercategoryPostcomp q p = stdSimplex.δ (0 : Fin 2) ≫ e) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q,
      stdSimplex.δ (0 : Fin 2) ≫ f = y ∧ f ≫ simplicialOvercategoryPostcomp q p = e ∧
        IsCartesianEdge (simplicialOvercategoryPostcomp q p) f ∧
          IsCartesianEdge p (f ≫ simplicialOvercategoryProjection q) := by
  have : InnerFibration p := hp.innerFibration
  let F := simplicialOvercategoryProjection q
  let G := simplicialOvercategoryProjection (q ≫ p)
  let φ := simplicialOvercategoryRelativeProjection q p
  have hφ := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge φ).1
    (isRightFibration_simplicialOvercategoryRelativeProjection q p)).1
  obtain ⟨g, hgy, hge, hg⟩ := hp.2 (e ≫ G) (y ≫ F) (by
    rw [Category.assoc, ← simplicialOvercategoryPostcomp_projection, ← Category.assoc, he,
      Category.assoc])
  let h : (Δ[1] : SSet.{u}) ⟶ pullback p G := pullback.lift g e hge
  obtain ⟨f, hfy, hfh, -⟩ := hφ.2 h y (by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, simplicialOvercategoryRelativeProjection_fst,
        pullback.lift_fst, hgy]
    · rw [Category.assoc, Category.assoc, simplicialOvercategoryRelativeProjection_snd,
        pullback.lift_snd, he])
  have hfF : f ≫ F = g := by
    change f ≫ simplicialOvercategoryProjection q = g
    rw [← simplicialOvercategoryRelativeProjection_fst q p, ← Category.assoc, hfh,
      pullback.lift_fst]
  have hfe : f ≫ simplicialOvercategoryPostcomp q p = e := by
    rw [← simplicialOvercategoryRelativeProjection_snd q p, ← Category.assoc, hfh,
      pullback.lift_snd]
  refine ⟨f, hfy, hfe, ?_, by rw [hfF]; exact hg⟩
  exact isCartesianEdge_simplicialOvercategoryPostcomp_of_isCartesianEdge q p f (by
    rw [hfF]
    exact hg)

/-- HTT Proposition 2.4.3.1 (1). Let `p : C ⟶ D` be a Cartesian fibration and `q : K ⟶ C` a
diagram. Then the induced map `p' : C_{/q} ⟶ D_{/pq}` is a Cartesian fibration. -/
theorem IsCartesianFibration.isCartesianFibration_simplicialOvercategoryPostcomp
    {K C D : SSet.{u}} {p : C ⟶ D} (hp : IsCartesianFibration p) (q : K ⟶ C) :
    IsCartesianFibration (simplicialOvercategoryPostcomp q p) := by
  have : InnerFibration p := hp.innerFibration
  refine ⟨inferInstance, fun e y he ↦ ?_⟩
  obtain ⟨f, hfy, hfe, hf, -⟩ := hp.exists_isCartesianEdge_simplicialOvercategoryPostcomp q y e he
  exact ⟨f, hfy, hfe, hf⟩

/-- HTT Proposition 2.4.3.1 (2). Let `p : C ⟶ D` be a Cartesian fibration and `q : K ⟶ C` a
diagram. An edge of `C_{/q}` is Cartesian for `p' : C_{/q} ⟶ D_{/pq}` if and only if its image
in `C` is `p`-Cartesian. The "if" direction holds for every inner fibration `p`
(`isCartesianEdge_simplicialOvercategoryPostcomp_of_isCartesianEdge`). -/
theorem IsCartesianFibration.isCartesianEdge_simplicialOvercategoryPostcomp_iff
    {K C D : SSet.{u}} {p : C ⟶ D} (hp : IsCartesianFibration p) (q : K ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q) :
    IsCartesianEdge (simplicialOvercategoryPostcomp q p) f ↔
      IsCartesianEdge p (f ≫ simplicialOvercategoryProjection q) := by
  have : InnerFibration p := hp.innerFibration
  refine ⟨fun hf ↦ ?_, isCartesianEdge_simplicialOvercategoryPostcomp_of_isCartesianEdge q p f⟩
  have hP := hp.isCartesianFibration_simplicialOvercategoryPostcomp q
  exact hP.isCartesianEdge_comp_of_forall_exists hp
    (simplicialOvercategoryPostcomp_projection q p).symm
    (fun y e he ↦ hp.exists_isCartesianEdge_simplicialOvercategoryPostcomp q y e he) hf

/-! ### Proposition 2.4.3.2 -/

section Cocartesian

open LeanFormalizations.Quasicategories (IsCocartesianEdge opEdgeMap opVertexMap
  hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift)
open scoped CategoryTheory.Prod

/-- Assertion (i) in the proof of HTT Proposition 2.4.3.2, for every map `p`. Let `x` be a
vertex of `C_{/q}` and `e` an edge of `D_{/pq}` starting at `p'(x)`. A `p`-coCartesian edge `g`
of `C` starting at the image of `x` and lying over the image of `e` is the image of an edge of
`C_{/q}` starting at `x` and lying over `e`. The source extends the edge over the simplices of
`K` one at a time by Zorn's lemma. Here the required extension `Δ¹ ⋆ K ⟶ C` is one lifting
problem of the inclusion `∅ ⊆ K` against the relative undercategory comparison of `g`, which is
a trivial Kan fibration. -/
theorem exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge {K C D : SSet.{u}}
    (q : K ⟶ C) (p : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory q)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (q ≫ p)) {g : (Δ[1] : SSet.{u}) ⟶ C}
    (hg : IsCocartesianEdge p g)
    (hgx : stdSimplex.δ (1 : Fin 2) ≫ g = x ≫ simplicialOvercategoryProjection q)
    (hge : g ≫ p = e ≫ simplicialOvercategoryProjection (q ≫ p))
    (hxe : x ≫ simplicialOvercategoryPostcomp q p = stdSimplex.δ (1 : Fin 2) ≫ e) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q,
      stdSimplex.δ (1 : Fin 2) ≫ f = x ∧ f ≫ simplicialOvercategoryPostcomp q p = e ∧
        f ≫ simplicialOvercategoryProjection q = g := by
  let k : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let j : (⊥_ SSet.{u}) ⟶ K := initial.to K
  have : Mono j := inferInstanceAs (Mono (initial.to K))
  let P := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor.{u}) k j
  let eL := simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) (Δ[1] : SSet.{u})
  let eK := simplicialJoinRightUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})
  let xb := simplicialOvercategoryHomEquiv q (Δ[0] : SSet.{u}) x
  let ec := simplicialOvercategoryHomEquiv (q ≫ p) (Δ[1] : SSet.{u}) e
  have h1 : eK.hom ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) = k ≫ eL.hom :=
    simplicialJoinInl_naturality k (𝟙 _)
  have h2 : eK.hom ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) = simplicialJoinInl _ K :=
    (simplicialJoinInl_naturality (𝟙 _) j).trans (Category.id_comp _)
  have h3 : eL.hom ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) = simplicialJoinInl _ K :=
    (simplicialJoinInl_naturality (𝟙 _) j).trans (Category.id_comp _)
  have hab : simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫ eL.inv ≫ g =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ xb.val := by
    rw [← cancel_epi eK.hom]
    simp only [reassoc_of% h1, reassoc_of% h2, Iso.hom_inv_id_assoc]
    exact hgx.trans (simplicialOvercategoryProjection_homEquiv q x)
  let d : P.pt ⟶ C := P.isPushout.desc (eL.inv ≫ g) xb.val hab
  have hdl : P.inl ≫ d = eL.inv ≫ g := P.isPushout.inl_desc _ _ _
  have hdr : P.inr ≫ d = xb.val := P.isPushout.inr_desc _ _ _
  have sq : CommSq d P.ι p ec.val := ⟨by
    apply P.isPushout.hom_ext
    · rw [reassoc_of% hdl, reassoc_of% P.inl_ι, ← cancel_epi eL.hom, Iso.hom_inv_id_assoc]
      change g ≫ p = eL.hom ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ≫ ec.val
      rw [reassoc_of% h3, hge, simplicialOvercategoryProjection_homEquiv]
    · rw [reassoc_of% hdr, reassoc_of% P.inr_ι]
      change xb.val ≫ p = simplicialJoinBifunctor.map (k ×ₘ 𝟙 K) ≫ ec.val
      rw [← simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryHomEquiv_naturality,
        hxe]⟩
  have hgd : simplicialJoinInl (Δ[1] : SSet.{u}) (⊥_ SSet.{u}) ≫ P.inl ≫ d = g := by
    rw [hdl]
    exact eL.hom_inv_id_assoc g
  have h : HasLiftingProperty j
      (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison k
        (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ P.inl ≫ d) p) := by
    change HasLiftingProperty j
      (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison k
        (simplicialJoinInl _ _ ≫ P.inl ≫ d) p)
    rw [hgd]
    exact hg j (monomorphisms.infer_property j)
  obtain ⟨ℓ, hℓd, hℓc⟩ : ∃ ℓ : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ C,
      P.ι ≫ ℓ = d ∧ ℓ ≫ p = ec.val := by
    obtain ⟨l⟩ := (LeanFormalizations.Quasicategories.hasLift_of_joinExtensionsRelativeComparison
      j k p P.isPushout P.inl_ι P.inr_ι sq h).exists_lift
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  have hr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 K) =
      simplicialJoinInr (Δ[1] : SSet.{u}) K :=
    (simplicialJoinInr_naturality k (𝟙 K)).trans (Category.id_comp _)
  have hkℓ : simplicialJoinBifunctor.map (k ×ₘ 𝟙 K) ≫ ℓ = xb.val := by
    rw [← hdr, ← hℓd, ← Category.assoc, P.inr_ι]
    rfl
  have hlq : simplicialJoinInr (Δ[1] : SSet.{u}) K ≫ ℓ = q := by
    rw [← hr, Category.assoc, hkℓ]
    exact xb.property
  let f := (simplicialOvercategoryHomEquiv q (Δ[1] : SSet.{u})).symm ⟨ℓ, hlq⟩
  have hf : (simplicialOvercategoryHomEquiv q (Δ[1] : SSet.{u}) f).val = ℓ := by
    simp only [f, Equiv.apply_symm_apply]
  refine ⟨f, ?_, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv q (Δ[0] : SSet.{u})).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hf]
    exact hkℓ
  · apply (simplicialOvercategoryHomEquiv (q ≫ p) (Δ[1] : SSet.{u})).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, hf, hℓc]
  · rw [simplicialOvercategoryProjection_homEquiv, hf, ← h3, ← hgd, ← hℓd]
    simp only [Category.assoc]
    rw [← Category.assoc P.inl, P.inl_ι]
    rfl

/-- Assertion (ii) in the proof of HTT Proposition 2.4.3.2, for every map `p`: an edge of
`C_{/q}` whose image in `C` is `p`-coCartesian is coCartesian for `p' : C_{/q} ⟶ D_{/pq}`. The
source extends over the simplices of `K` one at a time by Zorn's lemma, filling first outer horns
whose initial edge is `p`-coCartesian. Here a lifting problem of a monomorphism `A ⟶ B` against
the relative undercategory comparison of the edge for `p'` is an extension problem along
`(Δ¹ ⋆ A ⊔_{Δ⁰ ⋆ A} Δ⁰ ⋆ B) ⋆ K ⟶ (Δ¹ ⋆ B) ⋆ K`. After reassociating the join it is a lifting
problem of the monomorphism `A ⋆ K ⟶ B ⋆ K` against the relative undercategory comparison of the
image edge for `p`, which is a trivial Kan fibration. -/
theorem isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge {K C D : SSet.{u}}
    (q : K ⟶ C) (p : C ⟶ D) (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q)
    (hf : IsCocartesianEdge p (f ≫ simplicialOvercategoryProjection q)) :
    IsCocartesianEdge (simplicialOvercategoryPostcomp q p) f := by
  intro A B j hj
  have : Mono j := hj
  let k : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor.{u}) k j
  suffices H : ∀ {d : P.pt ⟶ simplicialOvercategory q}
      {c : simplicialJoin (Δ[1] : SSet.{u}) B ⟶ simplicialOvercategory (q ≫ p)}
      (sq : CommSq d P.ι (simplicialOvercategoryPostcomp q p) c),
      simplicialJoinInl (Δ[1] : SSet.{u}) A ≫ P.inl ≫ d = f → sq.HasLift from
    hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
      j k f _ P.isPushout P.inl_ι P.inr_ι (fun sq hd ↦ H sq hd)
  intro d c sq hd
  let jK := simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)
  have : Mono jK := LeanFormalizations.Quasicategories.simplicialJoin_map_mono j (𝟙 K)
  have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedRight K) :=
    simplicialJoinFixedRight_preservesConnectedColimits WalkingSpan K
  have po₀ := (simplicialJoinFixedRight K).map_isPushout P.isPushout
  let ι : P.pt ⟶ simplicialJoin (Δ[1] : SSet.{u}) B := P.ι
  let s' := (simplicialJoinAssocIso (Δ[1] : SSet.{u}) A K).inv ≫
    simplicialJoinBifunctor.map (P.inl ×ₘ 𝟙 K)
  let t' := (simplicialJoinAssocIso (Δ[0] : SSet.{u}) B K).inv ≫
    simplicialJoinBifunctor.map (P.inr ×ₘ 𝟙 K)
  let v' := simplicialJoinBifunctor.map (ι ×ₘ 𝟙 K) ≫
    (simplicialJoinAssocIso (Δ[1] : SSet.{u}) B K).hom
  have hid (X Y : SSet.{u}) : simplicialJoinBifunctor.map (𝟙 X ×ₘ 𝟙 Y) = 𝟙 _ := by
    rw [← prod_id, CategoryTheory.Functor.map_id]
  have po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (simplicialJoin A K)))
      (simplicialJoinBifunctor.map (𝟙 _ ×ₘ jK)) s' t' := by
    refine po₀.of_iso (simplicialJoinAssocIso _ A K) (simplicialJoinAssocIso _ A K)
      (simplicialJoinAssocIso _ B K) (Iso.refl _) ?_ ?_ ?_ ?_
    · change simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ×ₘ 𝟙 K) ≫ _ = _
      rw [simplicialJoinAssocIso_naturality, hid]
    · change simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) ×ₘ 𝟙 K) ≫ _ = _
      rw [simplicialJoinAssocIso_naturality]
    · change simplicialJoinBifunctor.map (P.inl ×ₘ 𝟙 K) ≫ 𝟙 _ = _ ≫ _ ≫ _
      rw [Category.comp_id, Iso.hom_inv_id_assoc]
    · change simplicialJoinBifunctor.map (P.inr ×ₘ 𝟙 K) ≫ 𝟙 _ = _ ≫ _ ≫ _
      rw [Category.comp_id, Iso.hom_inv_id_assoc]
  have hcomp {X Y Z W : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
      simplicialJoinBifunctor.map (a ×ₘ 𝟙 W) ≫ simplicialJoinBifunctor.map (b ×ₘ 𝟙 W) =
        simplicialJoinBifunctor.map ((a ≫ b) ×ₘ 𝟙 W) := by
    rw [← Functor.map_comp, prod_comp, Category.id_comp]
  have hinl : P.inl ≫ ι = simplicialJoinBifunctor.map (𝟙 _ ×ₘ j) := P.inl_ι
  have hinr : P.inr ≫ ι = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) := P.inr_ι
  have hs' : s' ≫ v' = simplicialJoinBifunctor.map (𝟙 _ ×ₘ jK) := by
    simp only [s', v', Category.assoc]
    rw [← Category.assoc (simplicialJoinBifunctor.map (P.inl ×ₘ 𝟙 K)), hcomp, hinl,
      simplicialJoinAssocIso_naturality, Iso.inv_hom_id_assoc]
  have ht' : t' ≫ v' = simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) := by
    simp only [t', v', Category.assoc]
    rw [← Category.assoc (simplicialJoinBifunctor.map (P.inr ×ₘ 𝟙 K)), hcomp, hinr,
      simplicialJoinAssocIso_naturality, Iso.inv_hom_id_assoc, hid]
  let dv := simplicialOvercategoryHomEquiv q P.pt d
  let cv := simplicialOvercategoryHomEquiv (q ≫ p) _ c
  have sq' : CommSq dv.val v' p ((simplicialJoinAssocIso (Δ[1] : SSet.{u}) B K).inv ≫ cv.val) := ⟨by
    simp only [dv, cv, v', Category.assoc, Iso.hom_inv_id_assoc]
    rw [← simplicialOvercategoryHomEquiv_postcomp, sq.w, simplicialOvercategoryHomEquiv_naturality]
    rfl⟩
  have hdf : simplicialJoinInl (Δ[1] : SSet.{u}) (simplicialJoin A K) ≫ s' ≫ dv.val =
      f ≫ simplicialOvercategoryProjection q := by
    simp only [s', Category.assoc]
    rw [inl_simplicialJoinAssocIso_inv_assoc, reassoc_of% simplicialJoinInl_naturality,
      ← simplicialOvercategoryProjection_homEquiv, ← hd]
    simp only [Category.assoc]
  have h : HasLiftingProperty jK
      (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison k
        (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫ s' ≫ dv.val) p) := by
    change HasLiftingProperty jK
      (LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison k
        (simplicialJoinInl _ _ ≫ s' ≫ dv.val) p)
    rw [hdf]
    exact hf jK (monomorphisms.infer_property jK)
  obtain ⟨ℓ, hℓd, hℓc⟩ : ∃ ℓ : simplicialJoin (Δ[1] : SSet.{u}) (simplicialJoin B K) ⟶ C,
      v' ≫ ℓ = dv.val ∧ ℓ ≫ p = (simplicialJoinAssocIso (Δ[1] : SSet.{u}) B K).inv ≫ cv.val := by
    obtain ⟨l⟩ := (LeanFormalizations.Quasicategories.hasLift_of_joinExtensionsRelativeComparison
      jK k p po hs' ht' sq' h).exists_lift
    exact ⟨l.l, l.fac_left, l.fac_right⟩
  have hlq : simplicialJoinInr (simplicialJoin (Δ[1] : SSet.{u}) B) K ≫
      (simplicialJoinAssocIso (Δ[1] : SSet.{u}) B K).hom ≫ ℓ = q := by
    have hr : simplicialJoinInr P.pt K ≫ simplicialJoinBifunctor.map (ι ×ₘ 𝟙 K) =
        simplicialJoinInr _ K :=
      (simplicialJoinInr_naturality ι (𝟙 K)).trans (Category.id_comp _)
    rw [← hr, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _), hℓd]
    exact dv.property
  let m := (simplicialOvercategoryHomEquiv q _).symm ⟨_, hlq⟩
  have hm : (simplicialOvercategoryHomEquiv q _ m).val =
      (simplicialJoinAssocIso (Δ[1] : SSet.{u}) B K).hom ≫ ℓ := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv q P.pt).injective
    apply Subtype.ext
    change (simplicialOvercategoryHomEquiv q P.pt (ι ≫ m)).val = dv.val
    rw [simplicialOvercategoryHomEquiv_naturality, hm, ← Category.assoc]
    exact hℓd
  · apply (simplicialOvercategoryHomEquiv (q ≫ p) _).injective
    apply Subtype.ext
    change (simplicialOvercategoryHomEquiv (q ≫ p) _ (m ≫ _)).val = cv.val
    rw [simplicialOvercategoryHomEquiv_postcomp, hm, Category.assoc, hℓc, Iso.hom_inv_id_assoc]

/-- HTT Proposition 2.4.3.2 (1). Let `p : C ⟶ D` be a coCartesian fibration and `q : K ⟶ C` a
diagram. Then the induced map `p' : C_{/q} ⟶ D_{/pq}` is a coCartesian fibration. It is an inner
fibration by the dual of Proposition 2.1.2.1, and assertions (i) and (ii) supply coCartesian
lifts. -/
theorem IsCocartesianFibration.isCocartesianFibration_simplicialOvercategoryPostcomp
    {K C D : SSet.{u}} {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C) :
    IsCocartesianFibration (simplicialOvercategoryPostcomp q p) := by
  rw [isCocartesianFibration_iff_shared] at hp ⊢
  have : InnerFibration p := (innerFibration_iff p).2 hp.1
  refine ⟨(innerFibration_iff _).1 inferInstance, fun x e hx ↦ ?_⟩
  obtain ⟨g, hgx, hge, hg⟩ := hp.2 (x ≫ simplicialOvercategoryProjection q)
    (e ≫ simplicialOvercategoryProjection (q ≫ p)) (by
      rw [Category.assoc, ← simplicialOvercategoryPostcomp_projection, ← Category.assoc, hx,
        Category.assoc])
  obtain ⟨f, hfx, hfe, hfg⟩ :=
    exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge q p x e hg hgx hge hx
  exact ⟨f, hfx, hfe, isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge q p f
    (by rw [hfg]; exact hg)⟩

private theorem opStdSimplexMap_bijective' (n : SimplexCategory) (X : SSet.{u}) :
    Function.Bijective (fun e : SSet.stdSimplex.obj n ⟶ X ↦
      (stdSimplex.opIso n).inv ≫ SSet.opFunctor.map e) := by
  let ff : SSet.opFunctor.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  constructor
  · intro a b h
    exact ff.map_injective ((cancel_epi (stdSimplex.opIso n).inv).1 h)
  · intro f
    let i := stdSimplex.opIso.{u} n
    refine ⟨ff.preimage (i.hom ≫ f), ?_⟩
    dsimp only
    rw [ff.map_preimage, i.inv_hom_id_assoc]

private theorem opVertexMap_comp' {X Y : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    opVertexMap (x ≫ p) = opVertexMap x ≫ SSet.opFunctor.map p := by
  dsimp only [opVertexMap]
  rw [Functor.map_comp, Category.assoc]

/-- HTT Proposition 2.4.3.2 (2). Let `p : C ⟶ D` be a coCartesian fibration and `q : K ⟶ C` a
diagram. An edge of `C_{/q}` is coCartesian for `p' : C_{/q} ⟶ D_{/pq}` if and only if its image
in `C` is `p`-coCartesian. The "if" direction holds for every map `p`
(`isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge`). For the converse,
the opposites of `p'` and `p` are Cartesian fibrations, and the coCartesian lifts of assertions
(i) and (ii) are Cartesian lifts for them. Then
`IsCartesianFibration.isCartesianEdge_comp_of_forall_exists` applies, as for Proposition 2.4.3.1. -/
theorem IsCocartesianFibration.isCocartesianEdge_simplicialOvercategoryPostcomp_iff
    {K C D : SSet.{u}} {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q) :
    IsCocartesianEdge (simplicialOvercategoryPostcomp q p) f ↔
      IsCocartesianEdge p (f ≫ simplicialOvercategoryProjection q) := by
  refine ⟨fun hf ↦ ?_, isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge q p f⟩
  have hP : IsCartesianFibration (opFunctor.map (simplicialOvercategoryPostcomp q p)) :=
    hp.isCocartesianFibration_simplicialOvercategoryPostcomp q
  have hp' : IsCartesianFibration (opFunctor.map p) := hp
  have w : opFunctor.map (simplicialOvercategoryProjection q) ≫ opFunctor.map p =
      opFunctor.map (simplicialOvercategoryPostcomp q p) ≫
        opFunctor.map (simplicialOvercategoryProjection (q ≫ p)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, simplicialOvercategoryPostcomp_projection]
  have hiff {X Y : SSet.{u}} (r : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
      IsCocartesianEdge r e ↔ IsCartesianEdge (opFunctor.map r) (opEdgeMap e) :=
    (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op r e).trans
      (isCartesianEdge_iff_shared _ _).symm
  have terminal {Z : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ Z) :
      stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap e = opVertexMap (stdSimplex.δ (1 : Fin 2) ≫ e) :=
    LeanFormalizations.Quasicategories.opEdgeMap_endpoint e 0
  have key := hP.isCartesianEdge_comp_of_forall_exists hp' w ?_ ((hiff _ f).1 hf)
  · rw [← LeanFormalizations.Quasicategories.opEdgeMap_comp, ← hiff] at key
    exact key
  intro y e he
  obtain ⟨y₀, rfl⟩ := (opStdSimplexMap_bijective' ⦋0⦌ (simplicialOvercategory q)).2 y
  obtain ⟨e₀, rfl⟩ := (opStdSimplexMap_bijective' ⦋1⦌ (simplicialOvercategory (q ≫ p))).2 e
  change opVertexMap y₀ ≫ _ = stdSimplex.δ 0 ≫ opEdgeMap e₀ at he
  rw [← opVertexMap_comp', terminal] at he
  have he₀ : y₀ ≫ simplicialOvercategoryPostcomp q p = stdSimplex.δ (1 : Fin 2) ≫ e₀ :=
    (opStdSimplexMap_bijective' ⦋0⦌ (simplicialOvercategory (q ≫ p))).1 he
  rw [isCocartesianFibration_iff_shared] at hp
  obtain ⟨g, hgx, hge, hg⟩ := hp.2 (y₀ ≫ simplicialOvercategoryProjection q)
    (e₀ ≫ simplicialOvercategoryProjection (q ≫ p)) (by
      rw [Category.assoc, ← simplicialOvercategoryPostcomp_projection, ← Category.assoc, he₀,
        Category.assoc])
  obtain ⟨f₀, hfx, hfe, hfg⟩ :=
    exists_simplicialOvercategoryPostcomp_of_isCocartesianEdge q p y₀ e₀ hg hgx hge he₀
  refine ⟨opEdgeMap f₀, ?_, ?_, ?_, ?_⟩
  · rw [terminal, hfx]
    rfl
  · rw [← LeanFormalizations.Quasicategories.opEdgeMap_comp, hfe]
    rfl
  · exact (hiff _ _).1 (isCocartesianEdge_simplicialOvercategoryPostcomp_of_isCocartesianEdge q p
      f₀ (by rw [hfg]; exact hg))
  · rw [← LeanFormalizations.Quasicategories.opEdgeMap_comp, hfg]
    exact (hiff _ _).1 hg

/-- HTT Proposition 2.4.3.2 (2) with the source's definition of coCartesian edges: an edge is
`p`-coCartesian if its reversal is Cartesian for `pᵒᵖ`. -/
theorem IsCocartesianFibration.isCartesianEdge_op_simplicialOvercategoryPostcomp_iff
    {K C D : SSet.{u}} {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C)
    (f : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory q) :
    IsCartesianEdge (opFunctor.map (simplicialOvercategoryPostcomp q p)) (opEdgeMap f) ↔
      IsCartesianEdge (opFunctor.map p) (opEdgeMap (f ≫ simplicialOvercategoryProjection q)) := by
  rw [isCartesianEdge_iff_shared, isCartesianEdge_iff_shared,
    ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
    ← LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op]
  exact hp.isCocartesianEdge_simplicialOvercategoryPostcomp_iff q f

end Cocartesian

end

end HigherToposTheory
