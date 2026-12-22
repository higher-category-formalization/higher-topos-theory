module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
public import HigherToposTheory.Chapter6.MonomorphismImages
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Detecting connective morphisms by maps to truncated objects

Let `C` be a quasicategory with the exactness properties of `ConnectivityAmbient`, for example an
∞-topos. By `ConnectiveTruncatedOrthogonality`, an `(n + 1)`-connective morphism `f : x ⟶ y`
satisfies

`(∗)` the map `Map_{/y}(id_y, w) ⟶ Map_{/y}(f, w)` is an equivalence for every `n`-truncated object
`w` of `C_{/y}`.

[HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680) says that `(∗)`
is also sufficient. We prove this for a morphism `f` which factors as an `(n + 1)`-connective
morphism followed by an `n`-truncated morphism
(`ConnectivityAmbient.isNConnective_iff_of_factorization`). In HTT the factorization is the
`n`-truncation of `f` in `C_{/y}`. We do not construct it here for `n ≥ 0`. For `n = -1` it is the
image of `f`, so `(∗)` characterizes effective epimorphisms with a Čech nerve
(`ConnectivityAmbient.isEffectiveEpimorphism_iff_nativePrecomposition`).

A pushout of an `(n + 1)`-connective morphism satisfies `(∗)` without any further hypothesis
(`ConnectivityAmbient.isIso_nativePrecomposition_overcategory_of_isPushout`). Hence it is
`(n + 1)`-connective if it has a factorization as above
(`ConnectivityAmbient.isNConnective_of_isPushout_of_factorization`), and a pushout of an effective
epimorphism is an effective epimorphism if it has a Čech nerve
(`ConnectivityAmbient.isEffectiveEpimorphism_of_isPushout`). These are cases of
[HTT Corollary 6.5.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=682).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
private theorem exists_edge_ofEq [C.Quasicategory] {a b a' b' : C _⦋0⦌} (e : Edge a b)
    (ha : a = a') (hb : b = b') :
    ∃ e' : Edge a' b', homMk e' = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hb) ∧
      ∀ n : ℤ, IsTruncatedMorphism n e → IsTruncatedMorphism n e' := by
  subst ha hb
  exact ⟨e, by simp, fun _ h ↦ h⟩

/-- Let `w` be the object of the slice over `y` given by `p : z ⟶ y`. If precomposition with a
morphism `e` from `f : x ⟶ y` to the identity of `y` is an equivalence on mapping spaces into `w`,
then every factorization of `f` through `p` comes from a section of `p`. -/
private theorem exists_section {x y z : C _⦋0⦌} {f : Edge x y} {p : Edge z y}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    (he : IsIso (nativePrecomposition (overcategoryVertex p) (SSet.yonedaEquiv.symm e.edge)))
    (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk z) (hg : g ≫ homMk p = homMk f) :
    ∃ s : Edge y z, homMk s ≫ homMk p = 𝟙 _ ∧ homMk f ≫ homMk s = g ∧
      ∀ n : ℤ, -2 ≤ n → IsTruncatedMorphism n p → IsTruncatedMorphism n s := by
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨k, rfl⟩ := exists_sourceHom_eq g hg
  obtain ⟨v, hv⟩ := exists_homMk_comp_eq_of_isIso_nativePrecomposition e he k
  obtain ⟨v, rfl⟩ := exists_edge_of_homotopyCategory_hom v
  change Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex p) at v
  replace hv : homMk e ≫ homMk v = k := hv
  obtain ⟨s, hs', hs''⟩ := exists_edge_ofEq (v.map π)
    (simplicialOvercategoryProjection_overcategoryVertex _)
    (simplicialOvercategoryProjection_overcategoryVertex _)
  have hs : homMk s = sourceHom (homMk v) := by
    rw [hs', sourceHom, overHomotopyFunctor_map_homMk]
    simp only [overIso, eqToIso.inv, eqToIso.hom, Over.comp_left, Over.eqToHom_left]
    rfl
  have hef : sourceHom (homMk e) = homMk f := by
    have := sourceHom_comp_homMk (homMk e)
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at this
  refine ⟨s, ?_, ?_, fun n hn hp ↦ ?_⟩
  · rw [hs, sourceHom_comp_homMk, HomotopyCategory.homMk_id]
  · rw [hs, ← hef, ← sourceHom_comp, hv]
  · have hfin := (isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_overcategoryVertex_id y)
    have hv' : IsTruncatedMorphism n v := (isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory n p).1 hp) v).1 (hfin.mono hn)
    exact hs'' n (((isRightFibration_simplicialOvercategoryProjection
      _).isTruncatedMorphism_map_iff n v).1 hv')

namespace ConnectivityAmbient

/-- A morphism `f : x ⟶ y` with a factorization `f = p ∘ g` into an `(n + 1)`-connective morphism
`g` and an `n`-truncated morphism `p` is `(n + 1)`-connective, if the object `p` of the slice over
`y` satisfies the mapping space condition of HTT Corollary 6.5.1.14 for `f`. -/
theorem isNConnective_of_factorization (hC : ConnectivityAmbient C) {n : ℤ} (hn : -2 ≤ n)
    {x y z : C _⦋0⦌}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    {f : Edge x y} {g : Edge x z} {p : Edge z y} (hgp : homMk g ≫ homMk p = homMk f)
    (hg : IsNConnective (connectivityDegreeOfInt (n + 1)) g) (hp : IsTruncatedMorphism n p)
    (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    (he : IsIso (nativePrecomposition (overcategoryVertex p) (SSet.yonedaEquiv.symm e.edge))) :
    IsNConnective (connectivityDegreeOfInt (n + 1)) f := by
  -- The truncated part `p` has a section `s` with `s ∘ f = g`.
  obtain ⟨s, hsp, hfs, hs⟩ := exists_section e he (homMk g) hgp
  -- The section is `n`-truncated, so it has a section by the orthogonality with `g`.
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e', -⟩ := exists_edge_overcategoryVertex (f := g) (g := Edge.id z) (h := g) (by
    rw [HomotopyCategory.homMk_id, Category.comp_id])
  obtain ⟨d, hds, -, -⟩ := exists_section e' (hC.isIso_nativePrecomposition_overcategoryVertex hg e'
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory n s).1 (hs n hn hp))) (homMk f) hfs
  have hdp : homMk d = homMk p := by
    rw [← Category.comp_id (homMk d), ← hsp, ← Category.assoc, hds, Category.id_comp]
  let i : HomotopyCategory.mk y ≅ HomotopyCategory.mk z := ⟨homMk s, homMk p, hsp, hdp ▸ hds⟩
  refine (isNConnective_iff_of_commSq (Iso.refl _) i ?_ _).2 hg
  exact hfs.trans (Category.id_comp _).symm

/-- **HTT Corollary 6.5.1.14 under a factorization.** Suppose that `f : x ⟶ y` has a factorization
into an `(n + 1)`-connective morphism `g` and an `n`-truncated morphism `p`. Then `f` is
`(n + 1)`-connective if and only if `Map_{/y}(id_y, w) ⟶ Map_{/y}(f, w)` is an equivalence for
every `n`-truncated object `w` of the slice over `y`. -/
theorem isNConnective_iff_of_factorization (hC : ConnectivityAmbient C) {n : ℤ} (hn : -2 ≤ n)
    {x y z : C _⦋0⦌}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    {f : Edge x y} {g : Edge x z} {p : Edge z y} (hgp : homMk g ≫ homMk p = homMk f)
    (hg : IsNConnective (connectivityDegreeOfInt (n + 1)) g) (hp : IsTruncatedMorphism n p)
    (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y))) :
    IsNConnective (connectivityDegreeOfInt (n + 1)) f ↔ ∀ w, IsTruncatedObject n w →
      IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm e.edge)) :=
  ⟨fun hf _ hw ↦ hC.isIso_nativePrecomposition_overcategoryVertex hf e hw,
    fun h ↦ hC.isNConnective_of_factorization hn hgp hg hp e
      (h _ ((isTruncatedMorphism_iff_isTruncatedObject_overcategory n p).1 hp))⟩

omit [C.Quasicategory] in
private theorem isNConnective_neg_one_add_one_iff {x y : C _⦋0⦌} (f : Edge x y) :
    IsNConnective (connectivityDegreeOfInt (-1 + 1)) f ↔ IsEffectiveEpimorphism f := by
  rw [show (-1 : ℤ) + 1 = (0 : ℕ) by norm_num, connectivityDegreeOfInt_natCast]
  exact isNConnective_zero_iff f

/-- **HTT Corollary 6.5.1.14 in degree zero.** A morphism `f : x ⟶ y` with a Čech nerve is an
effective epimorphism if and only if `Map_{/y}(id_y, w) ⟶ Map_{/y}(f, w)` is an equivalence for
every `(-1)`-truncated object `w` of the slice over `y`. -/
theorem isEffectiveEpimorphism_iff_nativePrecomposition (hC : ConnectivityAmbient C)
    {x y : C _⦋0⦌} [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    {f : Edge x y} {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerveOf V f)
    (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y))) :
    IsEffectiveEpimorphism f ↔ ∀ w, IsTruncatedObject (-1) w →
      IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm e.edge)) := by
  obtain ⟨z, g, p, hgp, hg, hp⟩ := hC.exists_image_of_isCechNerveOf hV
  rw [← isNConnective_neg_one_add_one_iff] at hg ⊢
  exact hC.isNConnective_iff_of_factorization (by norm_num) hgp hg hp e

/-! ### Pushouts -/

omit [C.Quasicategory] in
private theorem exists_lift_with_target {E B : SSet.{u}} {r : E ⟶ B} (hr : IsRightFibration r)
    (f : (Δ[1] : SSet.{u}) ⟶ B) (b : E _⦋0⦌) (hb : edgeTarget f = r.app (op ⦋0⦌) b) :
    ∃ f' : (Δ[1] : SSet.{u}) ⟶ E, f' ≫ r = f ∧ edgeTarget f' = b := by
  have ht {X : SSet.{u}} (k : (Δ[1] : SSet.{u}) ⟶ X) (v : X _⦋0⦌) :
      stdSimplex.δ 0 ≫ k = SSet.const v ↔ edgeTarget k = v := by
    rw [delta_zero_comp_eq_const_edgeTarget]
    exact ⟨fun h ↦ (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _)), fun h ↦ h ▸ rfl⟩
  obtain ⟨γ, hγ₀, hγ, -⟩ :=
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge r).1 hr).1.2 f (SSet.const b)
      (by rw [SSet.const_comp]; exact ((ht _ _).2 hb).symm)
  exact ⟨γ, hγ, (ht _ _).1 hγ₀⟩

omit [C.Quasicategory] in
private theorem edgeOfArrowVertex_ihom_map {D : SSet.{u}} (r : D ⟶ C)
    (v : ((ihom (Δ[1] : SSet.{u})).obj D) _⦋0⦌) :
    edgeOfArrowVertex (((ihom (Δ[1] : SSet.{u})).map r).app (op ⦋0⦌) v) =
      edgeOfArrowVertex v ≫ r := by
  unfold edgeOfArrowVertex
  rw [← SSet.yonedaEquiv_symm_comp, uncurry_natural_right, Category.assoc]

/-- A pushout square in `C` lifts to the slice over `z` along any lift of its last vertex. -/
private theorem exists_pushout_lift {z : C _⦋0⦌}
    [(simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C))
    (he : edgeOfArrowVertex (edgeTarget F) = e ≫ simplicialOvercategoryProjection _) :
    ∃ F' : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj
        (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)),
      F' ≫ (ihom (Δ[1] : SSet.{u})).map (simplicialOvercategoryProjection _) = F ∧
      IsColimitDiagram (arrowCoherentPushoutSquare F') ∧ edgeOfArrowVertex (edgeTarget F') = e := by
  let π := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨F', hF', ht⟩ := exists_lift_with_target (isRightFibration_ihom_map (Δ[1] : SSet.{u})
    (isRightFibration_simplicialOvercategoryProjection _)) F (arrowVertex e) (by
    rw [← arrowVertex_edgeOfArrowVertex (((ihom (Δ[1] : SSet.{u})).map _).app _ _),
      edgeOfArrowVertex_ihom_map, edgeOfArrowVertex_arrowVertex, ← he,
      arrowVertex_edgeOfArrowVertex])
  refine ⟨F', hF', ?_, by rw [ht, edgeOfArrowVertex_arrowVertex]⟩
  have hs : arrowCoherentPushoutSquare F' ≫ π = arrowCoherentPushoutSquare F := by
    rw [← hF']
    simp only [arrowCoherentPushoutSquare, arrowCoherentSquare_eq, uncurry_natural_right]
    rfl
  refine (isColimitDiagram_iff_isColimitDiagram_comp_projection _ _ ?_).2 (by rwa [hs])
  · rw [Category.assoc, hs]
    let c := (simplicialUndercategoryVertexEquiv
      (simplicialJoinInl _ _ ≫ arrowCoherentPushoutSquare F)).symm
        ⟨arrowCoherentPushoutSquare F, rfl⟩
    refine ⟨c, (isInfinityColimit_iff_isColimitDiagram _ c).2 ?_⟩
    rwa [Equiv.apply_symm_apply]

/-- **Pushouts of connective morphisms and truncated objects.** Let `e : α ⟶ β` be a morphism of the
slice over `z` whose image in `C` is a pushout of an `(n + 1)`-connective morphism `f`, and let `w`
be an `n`-truncated object of the slice. Then precomposition with `e` is an equivalence
`Map_{/z}(β, w) ⟶ Map_{/z}(α, w)`. -/
theorem isIso_nativePrecomposition_overcategory_of_isPushout (hC : ConnectivityAmbient C) {n : ℤ}
    {x x' z : C _⦋0⦌} {f : Edge x x'}
    [(simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hF₀ : edgeOfArrowVertex (edgeSource F) = SSet.yonedaEquiv.symm f.edge)
    (hf : IsNConnective (connectivityDegreeOfInt (n + 1)) f)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C))
    (he : edgeOfArrowVertex (edgeTarget F) = e ≫ simplicialOvercategoryProjection _)
    {w : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hw : IsTruncatedObject n w) : IsIso (nativePrecomposition w e) := by
  obtain ⟨F', hF', hcolim, rfl⟩ := exists_pushout_lift hF e he
  rw [isIso_nativePrecomposition_iff_representedEdge]
  refine representedEquivalences_pushout w hcolim ?_
  rw [← isIso_nativePrecomposition_iff_representedEdge]
  let g := Edge.mk' (SSet.yonedaEquiv (edgeOfArrowVertex (edgeSource F')))
  have h := hC.isIso_nativePrecomposition_overcategory g
    ((isNConnective_iff_of_edge_eq ?_ _).1 hf) hw
  · rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h
  · apply SSet.yonedaEquiv.symm.injective
    rw [← hF₀, ← hF']
    refine Eq.trans (edgeOfArrowVertex_ihom_map _ _) ?_
    refine Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _)
    exact congrArg (· ≫ _) (Equiv.symm_apply_apply _ _).symm

omit [C.Quasicategory] in
private theorem homMk_comp_eq_of_edge_eq [C.Quasicategory] {a b d : C _⦋0⦌} {k : Edge a b}
    {v : Edge b d} {g : Edge a d} (hv : v.edge = (Edge.id d).edge) (hk : k.edge = g.edge) :
    homMk k ≫ homMk v = homMk g := by
  obtain rfl : b = d := by rw [← v.src_eq, hv, (Edge.id d).src_eq]
  obtain rfl : v = Edge.id b := Edge.ext hv
  obtain rfl : k = g := Edge.ext hk
  rw [HomotopyCategory.homMk_id, Category.comp_id]

/-- **HTT Corollary 6.5.1.17 under a factorization.** Let `g : y ⟶ y'` be a pushout of an
`(n + 1)`-connective morphism. If `g` has a factorization into an `(n + 1)`-connective morphism `h`
and an `n`-truncated morphism `p`, then `g` is `(n + 1)`-connective. -/
theorem isNConnective_of_isPushout_of_factorization (hC : ConnectivityAmbient C) {n : ℤ}
    (hn : -2 ≤ n) {x x' y y' z : C _⦋0⦌} {f : Edge x x'} {g : Edge y y'}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hF₀ : edgeOfArrowVertex (edgeSource F) = SSet.yonedaEquiv.symm f.edge)
    (hF₁ : edgeOfArrowVertex (edgeTarget F) = SSet.yonedaEquiv.symm g.edge)
    (hf : IsNConnective (connectivityDegreeOfInt (n + 1)) f)
    {h : Edge y z} {p : Edge z y'} (hhp : homMk h ≫ homMk p = homMk g)
    (hh : IsNConnective (connectivityDegreeOfInt (n + 1)) h) (hp : IsTruncatedMorphism n p) :
    IsNConnective (connectivityDegreeOfInt (n + 1)) g := by
  let : (simplicialOvercategory (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ C)
  -- Lift `g` to a morphism `e` of the slice over `y'` with target the identity.
  obtain ⟨e, he, ht⟩ := exists_lift_with_target
    (isRightFibration_simplicialOvercategoryProjection (SSet.const y'))
    (SSet.yonedaEquiv.symm g.edge) (overcategoryVertex (Edge.id y')) (by
      rw [simplicialOvercategoryProjection_overcategoryVertex, edgeTarget_eq_d0,
        Equiv.apply_symm_apply, g.tgt_eq])
  obtain ⟨a, e, rfl⟩ : ∃ (a : _) (e' : Edge a (overcategoryVertex (Edge.id y'))),
      e = SSet.yonedaEquiv.symm e'.edge := by
    exact ⟨_, (Edge.mk' (SSet.yonedaEquiv e)).ofEq rfl ((edgeTarget_eq_d0 e).symm.trans ht),
      (Equiv.symm_apply_apply _ _).symm⟩
  have heg : (e.map π).edge = g.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← he, SSet.yonedaEquiv_symm_comp]
    rfl
  obtain rfl : π.app (op ⦋0⦌) a = y := by rw [← (e.map π).src_eq, heg, g.src_eq]
  -- The structure morphism of the source of `e` is `g` up to homotopy.
  let g' := overVertexEdgeStruct y' a
  have hg' : homMk g' = homMk g := by
    rw [← overEdge_comp_homMk y' e]
    exact homMk_comp_eq_of_edge_eq (overVertexEdgeStruct_overcategoryVertex _) heg
  rw [← isNConnective_iff_of_homMk_eq hg']
  refine hC.isNConnective_of_factorization hn (hhp.trans hg'.symm) hh hp
    (e.ofEq (overcategoryVertex_overVertexEdgeStruct y' a).symm rfl) ?_
  exact hC.isIso_nativePrecomposition_overcategory_of_isPushout hF hF₀ hf
    (SSet.yonedaEquiv.symm e.edge) (hF₁.trans he.symm)
    ((isTruncatedMorphism_iff_isTruncatedObject_overcategory n p).1 hp)

/-- **HTT Corollary 6.5.1.17 in degree zero.** Let `g` be a pushout of an effective epimorphism `f`.
If `g` has a Čech nerve, then `g` is an effective epimorphism. -/
theorem isEffectiveEpimorphism_of_isPushout (hC : ConnectivityAmbient C)
    {x x' y y' : C _⦋0⦌} {f : Edge x x'} {g : Edge y y'}
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsColimitDiagram (arrowCoherentPushoutSquare F))
    (hF₀ : edgeOfArrowVertex (edgeSource F) = SSet.yonedaEquiv.symm f.edge)
    (hF₁ : edgeOfArrowVertex (edgeTarget F) = SSet.yonedaEquiv.symm g.edge)
    {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerveOf V g) (hf : IsEffectiveEpimorphism f) :
    IsEffectiveEpimorphism g := by
  obtain ⟨z, h, p, hhp, hh, hp⟩ := hC.exists_image_of_isCechNerveOf hV
  rw [← isNConnective_neg_one_add_one_iff] at hf hh ⊢
  exact hC.isNConnective_of_isPushout_of_factorization (by norm_num) hF hF₀ hF₁ hf hhp hh hp

end ConnectivityAmbient

end

end HigherToposTheory
