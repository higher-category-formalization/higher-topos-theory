module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms

/-!
# Composites, images and functoriality of monomorphisms

A monomorphism of an ∞-category is a `(-1)`-truncated morphism
([HTT Definition 5.5.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=512), April 2017).

* `isMonomorphism_comp_iff`: if `f = m ≫ w` in the homotopy category and `w` is a monomorphism,
  then `f` is a monomorphism exactly when `m` is. The triangle is a morphism of the slice over the
  target of `w`, where `w` is a `(-1)`-truncated object, so HTT Lemma 5.5.6.14 applies.
* `isMonomorphism_iff_of_homMk_eq`: being a monomorphism depends only on the homotopy class.
* `isMonomorphism_map_of_preserves`: a functor which preserves limits of cospans preserves
  monomorphisms.
* `isMonomorphism_of_map`: a fully faithful functor which preserves pullback squares reflects
  monomorphisms.
* `exists_effectiveEpimorphism_comp_monomorphism`: every morphism is an effective epimorphism
  followed by a monomorphism (HTT Example 5.2.8.16 for a general ∞-category with universal geometric
  realizations). The monomorphism is the `(-1)`-truncation of the morphism in the slice.
* `IsEffectiveEpimorphism.isIso_of_isMonomorphism`: an effective epimorphism which is a
  monomorphism is an equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
universe u
namespace HigherToposTheory
set_option backward.isDefEq.respectTransparency false
open DisjointCoproductPullback TruncatedCoproductMorphisms

variable {X : SSet.{u}}

/-- The two remaining sides of a square with given right and bottom sides. -/
private theorem exists_sides (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) {x y z : X _⦋0⦌}
    (r : X.Edge z y) (b : X.Edge x y) (hr : SSet.yonedaEquiv.symm r.edge = rightSide ≫ S)
    (hb : SSet.yonedaEquiv.symm b.edge = bottomSide ≫ S) :
    ∃ (w : X _⦋0⦌) (l : X.Edge w x) (t : X.Edge w z),
      SSet.yonedaEquiv.symm l.edge = leftSide ≫ S ∧
        SSet.yonedaEquiv.symm t.edge = upperSide ≫ S := by
  have key {x y : X _⦋0⦌} (e : X.Edge x y) :
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) = x := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]
  have h₁ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ leftSide ≫ S) = x := by
    rw [← Category.assoc, ← bottomSide_source, Category.assoc, ← hb, key]
  have h₂ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ upperSide ≫ S) = z := by
    rw [← Category.assoc, ← rightSide_source, Category.assoc, ← hr, key]
  refine ⟨SSet.yonedaEquiv (cornerPoint ≫ S),
    Edge.mk (SSet.yonedaEquiv (leftSide ≫ S)) ?_ ?_,
    Edge.mk (SSet.yonedaEquiv (upperSide ≫ S)) ?_ ?_, Equiv.symm_apply_apply _ _,
    Equiv.symm_apply_apply _ _⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, leftSide_source_assoc]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, upperSide_source_assoc]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₂]

private theorem isTruncatedMorphism_of_same_edge [X.Quasicategory] {k : ℤ}
    {a b a' b' : X _⦋0⦌} {f : Edge a b} {f' : Edge a' b'} (h : f.edge = f'.edge)
    (hf : IsTruncatedMorphism k f) : IsTruncatedMorphism k f' := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg _ h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg _ h).trans f'.tgt_eq)
  exact Edge.ext h ▸ hf

private theorem arrowVertexEdge_edge (E : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X) (i : Fin 2) :
    SSet.yonedaEquiv.symm (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ asCylinder E := by
  rw [arrowVertexEdge_edge_of_eq E (stdSimplex.obj₀Equiv.symm i)
    ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp _ _).symm), Equiv.symm_apply_apply,
    asCylinder, lift_braiding_hom_assoc]

/-- The square of an edge of the arrow ∞-category, in the homotopy category. If the edge is
Cartesian and its base is a monomorphism, then so is the opposite side. -/
private theorem exists_square [X.Quasicategory] (E : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X)
    {x y z : X _⦋0⦌} (r : X.Edge z y) (b : X.Edge x y)
    (hr : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E)) =
      SSet.yonedaEquiv.symm r.edge)
    (hb : E ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm b.edge) :
    ∃ (w : X _⦋0⦌) (l : X.Edge w x) (t : X.Edge w z),
      SSet.yonedaEquiv.symm l.edge =
        arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ E)) ∧
      SSet.yonedaEquiv.symm t.edge = E ≫ arrowEndpoint X 0 ∧
      homMk t ≫ homMk r = homMk l ≫ homMk b ∧
      (IsCartesianEdge (arrowEndpoint X 1) E →
        (∀ (v : X _⦋0⦌) (φ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk z)
          (ψ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk x), φ ≫ homMk r = ψ ≫ homMk b →
            ∃ χ : HomotopyCategory.mk v ⟶ HomotopyCategory.mk w,
              χ ≫ homMk t = φ ∧ χ ≫ homMk l = ψ) ∧
        (IsMonomorphism b → IsMonomorphism t)) := by
  let S := asCylinder E
  have hrS : SSet.yonedaEquiv.symm r.edge = rightSide ≫ S :=
    hr.symm.trans (cylinder_vertical 1 E).symm
  have hbS : SSet.yonedaEquiv.symm b.edge = bottomSide ≫ S :=
    hb.symm.trans (cylinder_horizontal 1 E).symm
  obtain ⟨w, l, t, hl, ht⟩ := exists_sides S r b hrS hbS
  refine ⟨w, l, t, hl.trans (cylinder_vertical 0 E), ht.trans (cylinder_horizontal 0 E),
    homMk_comp_eq_of_square ht hl hrS hbS, fun hE ↦ ?_⟩
  have hS : IsPullbackSquare S :=
    (isPullbackSquare_iff_isLimitDiagram_cospan S).2 ((isPullback_cylinder_iff E).2 hE)
  refine ⟨fun v φ ψ h ↦ hS.exists_hom ht hl hrS hbS φ ψ h, fun hm ↦ ?_⟩
  let E' := asArrow ((β_ _ _).hom ≫ S)
  have hE' : IsCartesianEdge (arrowEndpoint X 1) E' :=
    (isCartesianEdge_horizontalArrowDiagram_iff ((β_ _ _).hom ≫ S)).2
      ((isPullbackSquare_swap S).2 hS)
  have hcyl : asCylinder E' = (β_ _ _).hom ≫ S := asCylinder_asArrow _
  refine isTruncatedMorphism_of_same_edge (SSet.yonedaEquiv.symm.injective ?_)
    (((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hE').isTruncatedMorphism_of_pullback
      (isTruncatedMorphism_of_same_edge (SSet.yonedaEquiv.symm.injective ?_) hm))
  · rw [arrowVertexEdge_edge, hcyl, lift_braiding_hom_assoc, ht]
  · rw [arrowVertexEdge_edge, hcyl, lift_braiding_hom_assoc, hbS]


private theorem constArrow_target {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (SSet.const ((arrowVertexEquiv X).symm f) : (Δ[0] : SSet.{u}) ⟶ _) ≫ arrowEndpoint X 1 =
      stdSimplex.δ (0 : Fin 2) ≫ f := by
  rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
    edgeEndpointPoint_one]

/-- A triangle over `c` is a morphism of `X_{/c}` lying over its first edge. -/
private theorem exists_overcategoryEdge_of_compStruct {X : SSet.{u}} {a b c : X _⦋0⦌}
    {m : X.Edge a b}
    {w : X.Edge b c} {f : X.Edge a c} (cs : m.CompStruct w f) :
    ∃ k : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)).Edge
      (overcategoryVertex f) (overcategoryVertex w),
      (k.map (simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X))).edge =
        m.edge := by
  let σ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm cs.simplex
  have hσ0 : stdSimplex.δ 0 ≫ σ = SSet.yonedaEquiv.symm w.edge := cs.δ_zero_yonedaEquiv_symm
  have hσ1 : stdSimplex.δ 1 ≫ σ = SSet.yonedaEquiv.symm f.edge := cs.δ_one_yonedaEquiv_symm
  have hσ2 : stdSimplex.δ 2 ≫ σ = SSet.yonedaEquiv.symm m.edge := cs.δ_two_yonedaEquiv_symm
  let J : simplicialJoin (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ X :=
    (simplicialJoinStdIso 1 0).hom ≫ σ
  have hJ : simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ J = SSet.const c := by
    dsimp only [J]
    rw [← Category.assoc, simplicialJoinStdIso_inr, stdSimplex_map_inr'_one_zero, Category.assoc,
      hσ0]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const, w.tgt_eq]
  let θ := (simplicialOvercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X) Δ[1]).symm
    ⟨J, hJ⟩
  have hend (i : Fin 2) {d : X _⦋0⦌} (k : SSet.Edge d c)
      (hk : stdSimplex.δ i.castSucc ≫ σ = SSet.yonedaEquiv.symm k.edge) :
      (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)).δ i (SSet.yonedaEquiv θ) =
        overcategoryVertex k := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
      simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    dsimp only [J]
    have key : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
          (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← δ_comp_simplicialJoinStdIso_one_zero_inv i,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← hk, ← Category.assoc, key, Category.assoc]
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv θ) (hend 1 f hσ1) (hend 0 w hσ0), ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.Edge.map_edge]
  change SSet.yonedaEquiv.symm ((simplicialOvercategoryProjection _).app _
    (SSet.yonedaEquiv θ)) = _
  rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, simplicialOvercategoryProjection_homEquiv,
    Equiv.apply_symm_apply, ← hσ2]
  dsimp only [J]
  rw [← Category.assoc, simplicialJoinStdIso_inl]
  congr 1
  change stdSimplex.map _ = stdSimplex.map _
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Let `w` be a monomorphism and `f = m ≫ w`. Then `f` is a monomorphism exactly when `m` is. -/
theorem isMonomorphism_comp_iff [X.Quasicategory] {a b c : X _⦋0⦌} {m : X.Edge a b}
    {w : X.Edge b c} {f : X.Edge a c} (hw : IsMonomorphism w)
    (h : homMk m ≫ homMk w = homMk f) : IsMonomorphism f ↔ IsMonomorphism m := by
  let : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨cs⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
  obtain ⟨k, hk⟩ := exists_overcategoryEdge_of_compStruct cs
  refine (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) f).trans
    ((isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) w).1 hw) k).trans
      ((IsRightFibration.isTruncatedMorphism_map_iff
        (isRightFibration_simplicialOvercategoryProjection _) (-1) k).trans ?_))
  exact ⟨isTruncatedMorphism_of_same_edge hk, isTruncatedMorphism_of_same_edge hk.symm⟩

/-- A morphism homotopic to a monomorphism is a monomorphism. -/
theorem isMonomorphism_iff_of_homMk_eq [X.Quasicategory] {a b : X _⦋0⦌}
    {f g : X.Edge a b} (h : homMk f = homMk g) : IsMonomorphism f ↔ IsMonomorphism g :=
  isMonomorphism_comp_iff (isMonomorphism_of_isIso (SSet.Edge.id b) (by
    rw [HomotopyCategory.homMk_id]; infer_instance)) (by
      rw [HomotopyCategory.homMk_id, Category.comp_id, h])

private theorem selfPullbackCone_map {X Y : SSet.{u}} {x y : X _⦋0⦌} (f : X.Edge x y) (F : X ⟶ Y) :
    selfPullbackCone (f.map F) = selfPullbackCone f ≫ F := by
  apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
  · rw [selfPullbackCone, selfPullbackCone, IsPushout.inl_desc, IsPushout.inl_desc_assoc,
      Category.assoc, SSet.Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  · rw [selfPullbackCone, selfPullbackCone, IsPushout.inr_desc, IsPushout.inr_desc_assoc,
      Category.assoc, SSet.Edge.map_edge, SSet.yonedaEquiv_symm_comp]

/-- In an ∞-category with pullbacks, a functor which carries limit cones over cospans to limit
cones carries monomorphisms to monomorphisms. -/
theorem isMonomorphism_map_of_preserves {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsCartesianFibration (arrowEndpoint X 1)) (F : X ⟶ Y)
    (hF : ∀ q : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X, IsLimitDiagram q →
      IsLimitDiagram (q ≫ F)) {x y : X _⦋0⦌} {f : X.Edge x y} (hf : IsMonomorphism f) :
    IsMonomorphism (f.map F) := by
  have h := (isCartesianEdge_minSquare_iff f).1
    ((isMonomorphism_iff_isCartesianEdge_minSquare hX f).1 hf)
  refine isMonomorphism_of_isCartesianEdge_minSquare _ ((isCartesianEdge_minSquare_iff _).2 ?_)
  rw [isInfinityLimit_iff_isLimitDiagram, selfPullbackVertex, Equiv.apply_symm_apply] at h ⊢
  refine (congrArg IsLimitDiagram (selfPullbackCone_map f F)).mpr (hF _ h)

/-- An effective epimorphism which is a monomorphism is an equivalence. -/
theorem IsEffectiveEpimorphism.isIso_of_isMonomorphism [X.Quasicategory]
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit p c)
    {x y : X _⦋0⦌} {f : X.Edge x y} (hf : IsEffectiveEpimorphism f) (hm : IsMonomorphism f) :
    IsIso (homMk f) :=
  hf.isIso_of_isTruncatedMorphism hColim hm (𝟙 _) (Category.id_comp _)

/-- **Image factorization.** In an ∞-category with universal `N(Δ)ᵒᵖ`-indexed colimits and all
colimits of this shape, every morphism is the composite of an effective epimorphism and a
monomorphism. -/
theorem exists_effectiveEpimorphism_comp_monomorphism [X.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op X)
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ X, ∃ c, IsInfinityColimit p c)
    {x y : X _⦋0⦌} (f : X.Edge x y) :
    ∃ (z : X _⦋0⦌) (v : X.Edge x z) (w : X.Edge z y),
      IsEffectiveEpimorphism v ∧ IsMonomorphism w ∧ homMk v ≫ homMk w = homMk f := by
  obtain ⟨q, hq, hf⟩ := exists_isTruncatedObject_overcategory_of_universal hU hColim f
  obtain ⟨z, w, rfl⟩ : ∃ (z : X _⦋0⦌) (w : X.Edge z y), overcategoryVertex w = q :=
    exists_overcategoryVertex_eq q
  have hw : IsMonomorphism w := (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) w).2 hq
  obtain ⟨h, hh⟩ := exists_comp_eq_of_edge_overcategoryVertex
    ((hf hq).1 ⟨SSet.Edge.id _⟩).some
  obtain ⟨v, rfl⟩ := exists_edge_of_homotopyCategory_hom h
  refine ⟨z, v, w, (isEffectiveEpimorphism_iff_forall_isIso hU hColim v).2 ?_, hw, hh⟩
  rintro m ⟨k, hk⟩
  obtain ⟨g, hg⟩ := exists_edge_of_homotopyCategory_hom (homMk m.hom ≫ homMk w)
  have hgm : IsMonomorphism g := (isMonomorphism_comp_iff hw hg.symm).2 m.isMonomorphism
  obtain ⟨s, hs⟩ := exists_comp_eq_of_edge_overcategoryVertex
    ((hf ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) g).1 hgm)).2
      (nonempty_edge_overcategoryVertex_of_comp_eq k (by
        rw [hg, ← Category.assoc, hk, hh]))).some
  exact InfinityMonoOver.isIso_of_id_le hU.1 m ⟨s, by
    change s ≫ homMk m.hom = homMk (SSet.Edge.id _)
    rw [HomotopyCategory.homMk_id]
    refine hw.homMk_cancel ?_
    rw [Category.assoc, ← hg, hs, Category.id_comp]⟩

/-- A fully faithful functor from an ∞-category with pullbacks which carries pullback squares to
pullback squares reflects monomorphisms. -/
theorem isMonomorphism_of_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsCartesianFibration (arrowEndpoint X 1)) {F : X ⟶ Y}
    (hF : SimplicialMap.IsFullyFaithful F)
    (hP : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    {x y : X _⦋0⦌} {f : X.Edge x y} (hf : IsMonomorphism (f.map F)) : IsMonomorphism f := by
  obtain ⟨ff⟩ := hF.ordinary
  let : InnerFibration (arrowEndpoint X 1) := hX.1
  let e := SSet.yonedaEquiv.symm f.edge
  obtain ⟨E, hEnd, hBase, hE⟩ := hX.2 e (SSet.const ((arrowVertexEquiv X).symm e))
    (constArrow_target _)
  have hr : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E)) = e := by
    rw [hEnd, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  obtain ⟨w, l, t, hl, ht, hcomm, h⟩ := exists_square E f f hr hBase
  obtain ⟨s, hs₁, hs₂⟩ := (h hE).1 x (𝟙 _) (𝟙 _) rfl
  let E' := asArrow (asCylinder E ≫ F)
  have hcyl : asCylinder E' = asCylinder E ≫ F := asCylinder_asArrow _
  have hE' : IsCartesianEdge (arrowEndpoint Y 1) E' :=
    (isPullback_cylinder_iff E').1 (hcyl ▸ (isPullbackSquare_iff_isLimitDiagram_cospan _).1
      (hP _ ((isPullbackSquare_iff_isLimitDiagram_cospan _).2 ((isPullback_cylinder_iff E).2 hE))))
  obtain ⟨w', l', t', hl', ht', -, h'⟩ := exists_square E' (f.map F) (f.map F) (by
      refine (cylinder_vertical 1 E').symm.trans ?_
      rw [hcyl, ← Category.assoc, cylinder_vertical, SSet.Edge.map_edge,
        ← SSet.yonedaEquiv_symm_comp]
      exact congrArg (· ≫ F) hr) (by
      refine (cylinder_horizontal 1 E').symm.trans ?_
      rw [hcyl, ← Category.assoc, cylinder_horizontal, SSet.Edge.map_edge,
        ← SSet.yonedaEquiv_symm_comp]
      exact congrArg (· ≫ F) hBase)
  have htm : IsMonomorphism (t.map F) := by
    refine isTruncatedMorphism_of_same_edge (SSet.yonedaEquiv.symm.injective ?_) ((h' hE').2 hf)
    refine ht'.trans ((cylinder_horizontal 0 E').symm.trans ?_)
    rw [hcyl, ← Category.assoc, cylinder_horizontal, SSet.Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp]
    exact congrArg (· ≫ F) ht.symm
  have hts : homMk t ≫ s = 𝟙 _ := by
    refine ff.map_injective (htm.homMk_cancel ?_)
    change (mapHomotopyCategory F).map (homMk t ≫ s) ≫ (mapHomotopyCategory F).map (homMk t) =
      (mapHomotopyCategory F).map (𝟙 _) ≫ (mapHomotopyCategory F).map (homMk t)
    rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hs₁, Category.comp_id,
      Category.id_comp]
  have : IsIso s := ⟨homMk t, hs₁, hts⟩
  have : IsIso (homMk l) := by
    rw [← IsIso.inv_eq_of_hom_inv_id hs₂]
    infer_instance
  refine isMonomorphism_of_isCartesianEdge f hE hBase hr ?_
  rw [← hl]
  exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm this

end HigherToposTheory
