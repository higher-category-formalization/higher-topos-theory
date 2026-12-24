module

public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.ConnectivityBaseChange
public import HigherToposTheory.Chapter6.EffectiveEpimorphismDescent
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SlicePullbacks
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.CechMonomorphism
import all HigherToposTheory.Chapter6.ConnectivityInvariance
import all HigherToposTheory.Chapter6.EffectiveEpimorphismDescent
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Descent of truncation along effective epimorphisms

This module proves **HTT Proposition 6.2.3.17** (`isTruncatedMorphism_of_slicePullback`,
`isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism`). In a quasicategory with
pullbacks and universal simplicial colimits (in particular, in any semitopos or ∞-topos), take a
pullback square along `g : S' ⟶ S` pulling back `f : X ⟶ S` to `f' : X' ⟶ S'`. If `f` is
`k`-truncated, then so is `f'`. The converse holds whenever `g` is an effective epimorphism. The
proof follows Lurie's induction on `k`. The base case `k ≤ -2` uses HTT Lemma 6.2.3.16
(`isIso_of_effectiveEpimorphism_pullback`), and the inductive step uses HTT Lemma 5.5.6.15
(`isTruncatedMorphism_iff_diagonal`) and left exactness of slice pullback functors.

The invariance of `k`-truncatedness under equivalence in `Fun(Δ¹, C)` is
`isTruncatedMorphism_iff_of_areHomotopic` of `ConnectivityInvariance`. The corresponding descent
of `n`-connectivity (HTT Proposition 6.5.1.16(6)) is
`ConnectivityAmbient.isNConnective_iff_of_isPullbackSquare` of `ConnectiveMorphisms`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom
  rightMappingSpace rightMappingSpace_kanComplex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Invariance of `k`-truncatedness under equivalence -/

/-- `k`-truncatedness of a morphism depends only on its underlying `1`-simplex. -/
theorem isTruncatedMorphism_iff_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {a b a' b' : C _⦋0⦌} {f : Edge a b} {f' : Edge a' b'} (h : f.edge = f'.edge) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k f' := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg _ h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg _ h).trans f'.tgt_eq)
  rw [Edge.ext h]

/-- For `k ≤ -2`, `k`-truncatedness of a morphism is equivalent to `(-2)`-truncatedness. -/
theorem isTruncatedMorphism_iff_neg_two_of_le {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    (hk : k ≤ -2) {a b : C _⦋0⦌} (f : Edge a b) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism (-2) f := by
  constructor
  · intro hf e R v
    have : (pullback R.p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
      @kanComplex_vertexFiber _ _
        (LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e b) R.p R.fibration v
    exact (isHomotopyTruncated_iff_neg_two_of_le hk).1 (hf e R v)
  · intro hf e R v
    have : (pullback R.p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).KanComplex :=
      @kanComplex_vertexFiber _ _
        (LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex e b) R.p R.fibration v
    exact (isHomotopyTruncated_iff_neg_two_of_le hk).2 (hf e R v)

/-- `k`-truncatedness is invariant under isomorphisms of arrows in the homotopy category. -/
theorem isTruncatedMorphism_iff_of_commSq {C : SSet.{u}} [C.Quasicategory] {x y x' y' : C _⦋0⦌}
    {f : Edge x y} {g : Edge x' y'} (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (j : HomotopyCategory.mk y ≅ HomotopyCategory.mk y')
    (w : homMk f ≫ j.hom = i.hom ≫ homMk g) (k : ℤ) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g :=
  isTruncatedMorphism_iff_of_areHomotopic (k := k) (areHomotopic_of_commSq i j w)

/-! ### Effective epimorphisms and HTT Proposition 6.2.3.17 -/

set_option backward.isDefEq.respectTransparency false in
/-- Every effective epimorphism admits an effective Čech nerve in the sense of
`EffectiveEpimorphismDescent`. -/
theorem IsEffectiveEpimorphism.hasEffectiveCechNerve {C : SSet.{u}} {x y : C _⦋0⦌}
    {f : Edge x y} (hf : IsEffectiveEpimorphism f) :
    HasEffectiveCechNerve (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C) := by
  obtain ⟨V, ⟨hVcech, hVedge⟩, hVres⟩ := hf
  refine ⟨V, hVcech, ⟨rfl, hVres⟩, ?_⟩
  unfold cechAugmentationEdge
  rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc]
  have hinc : cechDegreeZeroInclusion.{u} ≫ simplicialObjectAugmentationIso.hom =
      augmentationEdgeMap := by
    rw [cechDegreeZeroInclusion, Category.assoc]
    have hdeg : (SSet.opObjEquiv.symm (nerveVertex ((AsSmall.up (C := SimplexCategory)).obj ⦋0⦌)) :
        (simplexCategoryNerve.{u}).op _⦋0⦌) = CechTruncation.degreeVertex.{u} 0 :=
      (index_opNerveVertex ((AsSmall.up (C := SimplexCategory)).obj ⦋0⦌)).symm
    rw [hdeg]
    exact CechTruncation.joinEdge_degreeVertex_zero_augmentation
  rw [hinc, augmentationEdgeMap_comp, hVedge]

/-- Pullback-square form of HTT Lemma 6.2.3.16: if a pullback square has bottom horizontal edge an
effective epimorphism and left vertical edge an equivalence, then its right vertical edge is an
equivalence. -/
theorem isIso_of_pullbackSquare_effectiveEpimorphism {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    {x' s' x z : C _⦋0⦌} {f' : Edge x' s'} {f : Edge x z} {g : Edge s' z}
    (hf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s =
      SSet.yonedaEquiv.symm f'.edge)
    (hf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s =
      SSet.yonedaEquiv.symm f.edge)
    (hg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ s =
      SSet.yonedaEquiv.symm g.edge)
    (hgEff : IsEffectiveEpimorphism g)
    (hIso' : IsIso (homMk f')) :
    IsIso (homMk f) := by
  let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry s
  have hCart : IsCartesianEdge (arrowEndpoint C 1) F :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare F).2 (by rwa [uncurry_curry])
  have hlim : IsLimitDiagram (arrowCoherentSquare F) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hCart
  have hF1 : F ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm g.edge := by
    rw [← hg]
    exact LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 s
  have hCover : HasEffectiveCechNerve (F ≫ arrowEndpoint C 1) := by
    rw [hF1]
    exact hgEff.hasEffectiveCechNerve
  have hside (i : Fin 2) :
      (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge =
        SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s) := by
    rw [arrowVertexEdge_edge_of_eq F (stdSimplex.obj₀Equiv.symm i)
      ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp _ _).symm), uncurry_curry]
  have h0 : (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge = f'.edge := by
    rw [hside 0, hf', Equiv.apply_symm_apply]
  have h1 : (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).edge = f.edge := by
    rw [hside 1, hf, Equiv.apply_symm_apply]
  have hIso0 : IsIso (homMk (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) :=
    (isTruncatedMorphism_neg_two_iff_isIso _).1
      ((isTruncatedMorphism_iff_of_edge_eq (k := -2) h0).2
        ((isTruncatedMorphism_neg_two_iff_isIso _).2 hIso'))
  have hIso1 := isIso_of_effectiveEpimorphism_pullback hU hColim F hlim hCover hIso0
  exact (isTruncatedMorphism_neg_two_iff_isIso _).1
    ((isTruncatedMorphism_iff_of_edge_eq (k := -2) h1).1
      ((isTruncatedMorphism_neg_two_iff_isIso _).2 hIso1))

/-- The projection `t ×_z x ⟶ x` of a slice pullback along an effective epimorphism `e : t ⟶ z`
is itself an effective epimorphism. -/
theorem SlicePullback.isEffectiveEpimorphism_edge {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {t z : C _⦋0⦌} {e : Edge t z} (he : IsEffectiveEpimorphism e)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (x : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsEffectiveEpimorphism (P.edge x) := by
  have hs : IsPullbackSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ P.objectSquare x) :=
    (isPullbackSquare_swap _).2 (P.isPullbackSquare_objectSquare x)
  refine IsEffectiveEpimorphism.baseChange_of_isPullbackSquare hU hColim hs ?_ ?_ he
  · rw [← Category.assoc, lift_braiding_hom, P.objectSquare_one]
  · rw [← Category.assoc, lift_braiding_hom, P.objectSquare_zero]

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 6.2.3.17 (slice form).** Let `e : t ⟶ z` be an effective epimorphism in a
quasicategory with pullbacks and universal simplicial colimits, and let `P` be a slice pullback
functor `C_{/z} ⟶ C_{/t}` along `e`. If a morphism `σ : a ⟶ b` in `C_{/z}` pulls back to a
`k`-truncated morphism `P(σ)` in `C_{/t}`, then `σ` is `k`-truncated in `C_{/z}`. -/
theorem isTruncatedMorphism_of_slicePullback {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {t z : C _⦋0⦌} {e : Edge t z} (he : IsEffectiveEpimorphism e)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (k : ℤ) {a b : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (σ : Edge a b)
    (hσ : IsTruncatedMorphism k ((σ.map P.functor).map (simplicialOvercategoryProjection _))) :
    IsTruncatedMorphism k (σ.map (simplicialOvercategoryProjection _)) := by
  let Dz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let Dt := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  let : Dz.Quasicategory := quasicategory_simplicialOvercategory _
  let : Dt.Quasicategory := quasicategory_simplicialOvercategory _
  let πz := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  have hπz : IsRightFibration πz := isRightFibration_simplicialOvercategoryProjection _
  have hπt : IsRightFibration πt := isRightFibration_simplicialOvercategoryProjection _
  have hσ' : IsTruncatedMorphism k (σ.map P.functor) :=
    (hπt.isTruncatedMorphism_map_iff k (σ.map P.functor)).2 hσ
  suffices h : IsTruncatedMorphism k σ from (hπz.isTruncatedMorphism_map_iff k σ).1 h
  have hBase : ∀ {a b : Dz _⦋0⦌} (u : Edge a b),
      IsTruncatedMorphism (-2) (u.map P.functor) → IsTruncatedMorphism (-2) u := by
    intro a b u hu
    have hu' : IsIso (homMk ((u.map P.functor).map πt)) :=
      (isTruncatedMorphism_neg_two_iff_isIso _).1
        ((hπt.isTruncatedMorphism_map_iff (-2) (u.map P.functor)).1 hu)
    have hs : IsPullbackSquare
        ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ P.morphismSquare (SSet.yonedaEquiv.symm u.edge)) :=
      (isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare (SSet.yonedaEquiv.symm u.edge))
    have hIso := isIso_of_pullbackSquare_effectiveEpimorphism hU hColim hs
      (f' := (u.map P.functor).map πt) (f := u.map πz) (g := P.edge b)
      (by rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_map_functor])
      (by rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_map_projection])
      (by rw [← Category.assoc, lift_braiding_hom, P.yonedaEquiv_symm_edge_target])
      (P.isEffectiveEpimorphism_edge hU hColim he b) hu'
    exact (hπz.isTruncatedMorphism_map_iff (-2) u).2
      ((isTruncatedMorphism_neg_two_iff_isIso _).2 hIso)
  by_cases hk : k ≤ -2
  · exact (isTruncatedMorphism_iff_neg_two_of_le hk σ).2
      (hBase σ ((isTruncatedMorphism_iff_neg_two_of_le hk (σ.map P.functor)).1 hσ'))
  · have hInd : ∀ (m : ℕ) {a b : Dz _⦋0⦌} (u : Edge a b),
        IsTruncatedMorphism ((m : ℤ) - 2) (u.map P.functor) →
          IsTruncatedMorphism ((m : ℤ) - 2) u := by
      intro m
      induction m with
      | zero => exact fun u hu ↦ hBase u hu
      | succ m ih =>
        intro a b u hu
        have hm1 : (-1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 2 := by omega
        have hmEq : (((m + 1 : ℕ) : ℤ) - 2) - 1 = (m : ℤ) - 2 := by omega
        have hDzCart : IsCartesianFibration (arrowEndpoint Dz 1) :=
          isCartesianFibration_arrowTarget_simplicialOvercategory hU.1 z
        obtain ⟨vQ, hvQ⟩ := isCartesianFibration_arrowTarget_iff_cospanLimits.1 hDzCart (cospanDiag u)
        let : (simplicialOvercategory (cospanDiag u)).Quasicategory :=
          quasicategory_simplicialOvercategory _
        let : (rightMappingSpace (selfPullbackVertex u) vQ).KanComplex :=
          rightMappingSpace_kanComplex _ _
        have htrMap : IsHomotopyTruncated (-2) (rightMappingSpace (selfPullbackVertex u) vQ) :=
          (isTruncatedObject_neg_two_iff_isFinal vQ).2 hvQ (selfPullbackVertex u)
        obtain ⟨eVtx, _⟩ := htrMap.exists_simplex_extension 0 (by omega)
          (by
            have h0 : (boundary.{u} 0 : SSet.{u}) =
                ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
              congrArg Subcomplex.toSSet SSet.boundary_zero
            exact eqToHom h0 ≫ SSet.Subcomplex.isInitialBot.to _)
        let eDiag : Edge (selfPullbackVertex u) vQ :=
          LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv (selfPullbackVertex u) vQ
            ((rightMappingSpaceIso (selfPullbackVertex u) vQ).hom.app (op ⦋0⦌)
              (SSet.yonedaEquiv eVtx))
        -- Transport `vQ` and `eDiag` along `P.functor : Dz ⟶ Dt`.
        have hcospanF : cospanDiag u ≫ P.functor = cospanDiag (u.map P.functor) := by
          apply SSet.horn₂₂.isPushout.hom_ext
          · rw [← Category.assoc, horn₂₂_ι₀₂_comp_cospanDiag, horn₂₂_ι₀₂_comp_cospanDiag]
            exact SSet.yonedaEquiv_symm_comp u.edge P.functor
          · rw [← Category.assoc, horn₂₂_ι₁₂_comp_cospanDiag, horn₂₂_ι₁₂_comp_cospanDiag]
            exact SSet.yonedaEquiv_symm_comp u.edge P.functor
        let postF : simplicialOvercategory (cospanDiag u) ⟶
            simplicialOvercategory (cospanDiag (u.map P.functor)) :=
          simplicialOvercategoryChange (cospanDiag u) (𝟙 _) P.functor
            (by rw [Category.id_comp, hcospanF])
        have hpostF_proj : postF ≫ simplicialOvercategoryProjection (cospanDiag (u.map P.functor)) =
            simplicialOvercategoryProjection (cospanDiag u) ≫ P.functor :=
          simplicialOvercategoryChange_projection (cospanDiag u) (𝟙 _) P.functor _
        have hpostF_vtx (v : (simplicialOvercategory (cospanDiag u)) _⦋0⦌) :
            (simplicialOvercategoryVertexEquiv (cospanDiag (u.map P.functor))
              (postF.app (op ⦋0⦌) v)).val =
            (simplicialOvercategoryVertexEquiv (cospanDiag u) v).val ≫ P.functor := by
          rw [simplicialOvercategoryVertexEquiv_apply_val,
            ← SSet.yonedaEquiv_symm_comp,
            simplicialOvercategoryHomEquiv_change,
            show simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) =
              𝟙 _ from simplicialJoinBifunctor.map_id _,
            Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val]
        have hpostF_self : postF.app (op ⦋0⦌) (selfPullbackVertex u) =
            selfPullbackVertex (u.map P.functor) := by
          apply (simplicialOvercategoryVertexEquiv (cospanDiag (u.map P.functor))).injective
          apply Subtype.ext
          rw [hpostF_vtx]
          have hv0 : (simplicialOvercategoryVertexEquiv (cospanDiag u) (selfPullbackVertex u)).val =
              selfPullbackCone u :=
            congrArg Subtype.val
              ((simplicialOvercategoryVertexEquiv (cospanDiag u)).apply_symm_apply _)
          have hv1 : (simplicialOvercategoryVertexEquiv (cospanDiag (u.map P.functor))
              (selfPullbackVertex (u.map P.functor))).val =
              selfPullbackCone (u.map P.functor) :=
            congrArg Subtype.val
              ((simplicialOvercategoryVertexEquiv (cospanDiag (u.map P.functor))).apply_symm_apply _)
          rw [hv0, hv1]
          apply LeanFormalizations.Quasicategories.isPushout_cospanCone.hom_ext
          · dsimp only [selfPullbackCone]
            rw [← Category.assoc, LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc,
              LeanFormalizations.Quasicategories.isPushout_cospanCone.inl_desc, Category.assoc,
              SSet.yonedaEquiv_symm_comp]; rfl
          · dsimp only [selfPullbackCone]
            rw [← Category.assoc, LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc,
              LeanFormalizations.Quasicategories.isPushout_cospanCone.inr_desc, Category.assoc,
              SSet.yonedaEquiv_symm_comp]; rfl
        let vQF : (simplicialOvercategory (cospanDiag (u.map P.functor))) _⦋0⦌ :=
          postF.app (op ⦋0⦌) vQ
        have hvQF : IsInfinityLimit (cospanDiag (u.map P.functor)) vQF := by
          rw [isInfinityLimit_iff_isLimitDiagram]
          dsimp only [vQF]
          rw [hpostF_vtx]
          exact P.isLimitDiagram_comp_functor
            ((isInfinityLimit_iff_isLimitDiagram (cospanDiag u) vQ).1 hvQ)
        let eDiagF : Edge (selfPullbackVertex (u.map P.functor)) vQF :=
          Edge.mk (eDiag.map postF).edge
            ((eDiag.map postF).src_eq.trans hpostF_self) (eDiag.map postF).tgt_eq
        have hFδ' : IsTruncatedMorphism ((m : ℤ) - 2)
            (eDiagF.map (simplicialOvercategoryProjection (cospanDiag (u.map P.functor)))) := by
          rw [← hmEq]
          exact (isTruncatedMorphism_iff_diagonal hm1 (u.map P.functor) hvQF eDiagF).1 hu
        have hed : (eDiagF.map (simplicialOvercategoryProjection (cospanDiag (u.map P.functor)))).edge =
            ((eDiag.map (simplicialOvercategoryProjection (cospanDiag u))).map P.functor).edge :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hpostF_proj (op ⦋1⦌)) eDiag.edge
        have hFδ : IsTruncatedMorphism ((m : ℤ) - 2)
            ((eDiag.map (simplicialOvercategoryProjection (cospanDiag u))).map P.functor) :=
          (isTruncatedMorphism_iff_of_edge_eq hed).1 hFδ'
        have hδ : IsTruncatedMorphism ((m : ℤ) - 2)
            (eDiag.map (simplicialOvercategoryProjection (cospanDiag u))) :=
          ih _ hFδ
        rw [isTruncatedMorphism_iff_diagonal hm1 u hvQ eDiag, hmEq]
        exact hδ
    have hm : ((k + 2).toNat : ℤ) - 2 = k := by omega
    rw [← hm] at hσ' ⊢
    exact hInd (k + 2).toNat σ hσ'

/-- Two pullbacks of the same morphism `f : x ⟶ z` along the same morphism `g : t ⟶ z` are
canonically equivalent in `C_{/t}` (inducing a commutative square with vertical isomorphisms in
the homotopy category). -/
theorem exists_iso_of_two_pullbackSquares {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂)
    {x₁ x₂ t x z : C _⦋0⦌} {f₁ : Edge x₁ t} {p₁ : Edge x₁ x}
    {f₂ : Edge x₂ t} {p₂ : Edge x₂ x} {g : Edge t z} {f : Edge x z}
    (hf₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s₁ =
      SSet.yonedaEquiv.symm f₁.edge)
    (hp₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s₁ =
      SSet.yonedaEquiv.symm p₁.edge)
    (hg₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s₁ =
      SSet.yonedaEquiv.symm g.edge)
    (hf₁' : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s₁ =
      SSet.yonedaEquiv.symm f.edge)
    (hf₂ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s₂ =
      SSet.yonedaEquiv.symm f₂.edge)
    (hp₂ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s₂ =
      SSet.yonedaEquiv.symm p₂.edge)
    (hg₂ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s₂ =
      SSet.yonedaEquiv.symm g.edge)
    (hf₂' : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s₂ =
      SSet.yonedaEquiv.symm f.edge) :
    ∃ α : HomotopyCategory.mk x₁ ≅ HomotopyCategory.mk x₂,
      homMk f₁ = α.hom ≫ homMk f₂ ∧ homMk p₁ = α.hom ≫ homMk p₂ := by
  -- Use uniqueness of Cartesian lifts over `g` in `Fun(Δ¹, C)` via `hs₁` and `hs₂`.
  let F₁ : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry s₁
  let F₂ : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry s₂
  have hCart₁ : IsCartesianEdge (arrowEndpoint C 1) F₁ :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare F₁).2 (by rwa [uncurry_curry])
  have hCart₂ : IsCartesianEdge (arrowEndpoint C 1) F₂ :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare F₂).2 (by rwa [uncurry_curry])
  have hcomm₁ : homMk f₁ ≫ homMk g = homMk p₁ ≫ homMk f :=
    homMk_comp_eq_of_square hf₁.symm hp₁.symm hg₁.symm hf₁'.symm
  have hcomm₂ : homMk f₂ ≫ homMk g = homMk p₂ ≫ homMk f :=
    homMk_comp_eq_of_square hf₂.symm hp₂.symm hg₂.symm hf₂'.symm
  -- Lift `f₁, p₁` into `s₂` and `f₂, p₂` into `s₁` as Cartesian edges in `C_{/z}` / `Fun(Δ¹, C)`.
  -- More directly: use `exists_hom` on `hs₁` and `hs₂`, plus uniqueness in `Fun(Δ¹, C)` via
  -- `isIso_of_cartesian` on the comparison triangle over `g`!
  -- Actually, construct a triangle in `Fun(Δ¹, C)` over `s₀(g)` using `hCart₂.exists_triangle`!
  have hF_tgt : F₁ ≫ arrowEndpoint C 1 = F₂ ≫ arrowEndpoint C 1 := by
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 s₁,
      LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 s₂]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ s₁ =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ s₂
    rw [hg₁, hg₂]
  have hF_v1 : stdSimplex.δ (0 : Fin 2) ≫ F₁ = stdSimplex.δ (0 : Fin 2) ≫ F₂ := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      uncurry_curry, uncurry_curry]
    have hconst : (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) =
        fst (Δ[1] : SSet.{u}) Δ[0] ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const]
    rw [hconst, Category.assoc, Category.assoc, hf₁', hf₂']
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ C
  have hF_base (j : (Δ[1] : SSet.{u}) ⟶ C) :
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ j = j := by
    rw [← Category.assoc]
    change (stdSimplex.δ (Fin.castSucc (0 : Fin 2)) ≫ stdSimplex.σ (0 : Fin 2)) ≫ j = j
    rw [CosimplicialObject.δ_comp_σ_self (X := stdSimplex.{u}) (i := (0 : Fin 2)),
      Category.id_comp]
  have hF_base1 (j : (Δ[1] : SSet.{u}) ⟶ C) :
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ j = j := by
    rw [← Category.assoc]
    change (stdSimplex.δ (Fin.succ (0 : Fin 2)) ≫ stdSimplex.σ (0 : Fin 2)) ≫ j = j
    rw [CosimplicialObject.δ_comp_σ_succ (X := stdSimplex.{u}) (i := (0 : Fin 2)),
      Category.id_comp]
  obtain ⟨σ, hσ0, hσ1, hσbase⟩ := hCart₂.exists_triangle F₁ hF_v1
    (stdSimplex.σ (0 : Fin 2) ≫ (F₂ ≫ arrowEndpoint C 1))
    (by rw [hF_base]) (by rw [hF_base1, hF_tgt])
  let αE : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := stdSimplex.δ (2 : Fin 3) ≫ σ
  have hF2_1 : F₂ ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm g.edge := by
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint 1 s₂]
    exact hg₂
  have hα_base : αE ≫ arrowEndpoint C 1 = SSet.const t := by
    have h1 : αE ≫ arrowEndpoint C 1 =
        stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ (F₂ ≫ arrowEndpoint C 1) := by
      dsimp only [αE]; rw [Category.assoc, hσbase]
    have hδ2σ0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [h1, ← Category.assoc, hδ2σ0, Category.assoc, hF2_1,
      g.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have hαCart : IsPCartesianEdge (arrowEndpoint C 1) αE := by
    have h0 : IsPCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
      rw [hσ0]; exact hCart₂
    have h1 : IsPCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
      rw [hσ1]; exact hCart₁
    exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
      (arrowEndpoint C 1) σ h0).2 h1
  let αArr := Edge.mk' (SSet.yonedaEquiv αE)
  have hα_iso_arr : IsIso (homMk αArr) := by
    rw [isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)]
    refine ⟨?_, ?_⟩
    · rw [Edge.mk'_edge, Equiv.symm_apply_apply]; exact hαCart
    · have hid : (αArr.map (arrowEndpoint C 1)).edge = (Edge.id t).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.mk'_edge, Equiv.symm_apply_apply,
          hα_base]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have h1 : (SSet.const t : (Δ[1] : SSet.{u}) ⟶ C) =
            stdSimplex.σ (0 : Fin 1) ≫ SSet.const t := (SSet.comp_const _ _).symm
        rw [h1, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]; rfl
      exact (isTruncatedMorphism_neg_two_iff_isIso _).1
        ((isTruncatedMorphism_iff_of_edge_eq (k := -2) hid).2
          ((isTruncatedMorphism_neg_two_iff_isIso _).2
            (by rw [HomotopyCategory.homMk_id]; infer_instance)))
  -- Project `αArr` to `arrowEndpoint C 0` to obtain an isomorphism `x₁ ≅ x₂`!
  let α0 := αArr.map (arrowEndpoint C 0)
  have hα0_iso : IsIso (homMk α0) := by
    have h := Functor.map_isIso (SSet.mapHomotopyCategory (arrowEndpoint C 0)) (homMk αArr)
    rwa [mapHomotopyCategory_map_homMk] at h
  -- Identify endpoints of `αE` with `F₁(0)` and `F₂(0)`.
  have hα_src : stdSimplex.δ (1 : Fin 2) ≫ αE = stdSimplex.δ (1 : Fin 2) ≫ F₁ := by
    dsimp only [αE]
    rw [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hσ1]
  have hα_tgt : stdSimplex.δ (0 : Fin 2) ≫ αE = stdSimplex.δ (1 : Fin 2) ≫ F₂ := by
    dsimp only [αE]
    rw [← Category.assoc, stdSimplex_δ_zero_δ_two, Category.assoc, hσ0]
  have hArr_src : (((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv αE)) =
      F₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← αArr.δ_one_yonedaEquiv_symm, Edge.mk'_edge, Equiv.symm_apply_apply, hα_src,
      SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, stdSimplex.δ_one_eq_const]
  have hArr_tgt : (((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv αE)) =
      F₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← αArr.δ_zero_yonedaEquiv_symm, Edge.mk'_edge, Equiv.symm_apply_apply, hα_tgt,
      SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, stdSimplex.δ_one_eq_const]
  have hside (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hF : F = curry s)
      {a b : C _⦋0⦌} {e : Edge a b}
      (he : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s =
        SSet.yonedaEquiv.symm e.edge) :
      (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge = e.edge := by
    rw [arrowVertexEdge_edge_of_eq F (stdSimplex.obj₀Equiv.symm 0)
      ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp _ _).symm), hF, uncurry_curry,
      he, Equiv.apply_symm_apply]
  have hv₁ := hside F₁ rfl hf₁
  have hv₂ := hside F₂ rfl hf₂
  have hEval0 (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) {a b : C _⦋0⦌} {e : Edge a b}
      (he : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s =
        SSet.yonedaEquiv.symm e.edge) :
      (arrowEndpoint C 0).app (op ⦋0⦌) ((curry s).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = a := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, ← SSet.const_comp, Category.assoc,
      LeanFormalizations.Quasicategories.curry_arrowEndpoint 0 s, ← stdSimplex.δ_one_eq_const]
    have hl : stdSimplex.δ (1 : Fin 2) ≫
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) =
        stdSimplex.δ (1 : Fin 2) ≫
          lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
      dsimp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, hl, Category.assoc, he, e.δ_one_yonedaEquiv_symm]
  have hsrc_eq : (arrowEndpoint C 0).app (op ⦋0⦌)
      (((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv αE)) = x₁ := by
    rw [hArr_src]; exact hEval0 s₁ hf₁
  have htgt_eq : (arrowEndpoint C 0).app (op ⦋0⦌)
      (((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv αE)) = x₂ := by
    rw [hArr_tgt]; exact hEval0 s₂ hf₂
  let αEdge : Edge x₁ x₂ := α0.ofEq hsrc_eq htgt_eq
  have hαEdge_iso : IsIso (homMk αEdge) := by
    have h : αEdge.edge = α0.edge := rfl
    exact (isTruncatedMorphism_neg_two_iff_isIso _).1
      ((isTruncatedMorphism_iff_of_edge_eq (k := -2) h).2
        ((isTruncatedMorphism_neg_two_iff_isIso _).2 hα0_iso))
  refine ⟨@asIso _ _ _ _ (homMk αEdge) hαEdge_iso, ?_, ?_⟩
  · -- `homMk f₁ = homMk αEdge ≫ homMk f₂` from the square of `αE`!
    have hsq := comp_eq_comp_ofEq αArr (xa := f₁) (xb := αEdge) (ac := Edge.id t) (bc := f₂)
      (by rw [hArr_src]; exact hv₁.symm)
      rfl
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.mk'_edge, Equiv.symm_apply_apply,
          hα_base]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        have h1 : (SSet.const t : (Δ[1] : SSet.{u}) ⟶ C) =
            stdSimplex.σ (0 : Fin 1) ≫ SSet.const t := (SSet.comp_const _ _).symm
        rw [h1, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]; rfl)
      (by rw [hArr_tgt]; exact hv₂.symm)
    simpa [HomotopyCategory.homMk_id] using hsq
  · -- `homMk p₁ = homMk αEdge ≫ homMk p₂` from the 2-simplex `σ ≫ arrowEndpoint C 0`!
    let τ : (Δ[2] : SSet.{u}) ⟶ C := σ ≫ arrowEndpoint C 0
    have hτ2 : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm αEdge.edge := by
      dsimp only [τ, αEdge, α0, αArr]
      rw [← Category.assoc]
      change αE ≫ arrowEndpoint C 0 =
        SSet.yonedaEquiv.symm ((arrowEndpoint C 0).app (op ⦋1⦌) (SSet.yonedaEquiv αE))
      rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
    have hτ1 : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm p₁.edge := by
      dsimp only [τ]
      rw [← Category.assoc, hσ1, LeanFormalizations.Quasicategories.curry_arrowEndpoint 0 s₁]
      exact hp₁
    have hτ0 : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm p₂.edge := by
      dsimp only [τ]
      rw [← Category.assoc, hσ0, LeanFormalizations.Quasicategories.curry_arrowEndpoint 0 s₂]
      exact hp₂
    exact (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (SSet.yonedaEquiv τ)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ2, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ0, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hτ1, Equiv.apply_symm_apply]))).symm

/-- **Base change of truncated morphisms** (the first assertion of HTT Proposition 6.2.3.17). Let
`s : Δ¹ ⊗ Δ¹ ⟶ C` be a pullback square with left side `f' : x' ⟶ t` and right side `f : x ⟶ z`.
If `f` is `k`-truncated, then so is `f'`. -/
theorem isTruncatedMorphism_of_pullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    {x' t x z : C _⦋0⦌} {f' : Edge x' t} {f : Edge x z}
    (hf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s =
      SSet.yonedaEquiv.symm f'.edge)
    (hf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s =
      SSet.yonedaEquiv.symm f.edge)
    {k : ℤ} (hfk : IsTruncatedMorphism k f) : IsTruncatedMorphism k f' := by
  let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry s
  have hlim : IsLimitDiagram (arrowCoherentSquare F) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1
      ((isCartesianEdge_arrowTarget_iff_isPullbackSquare F).2 (by rwa [uncurry_curry]))
  have hside (i : Fin 2) :
      (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge =
        SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s) := by
    rw [arrowVertexEdge_edge_of_eq F (stdSimplex.obj₀Equiv.symm i)
      ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp _ _).symm), uncurry_curry]
  have h0 : (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge = f'.edge := by
    rw [hside 0, hf', Equiv.apply_symm_apply]
  have h1 : (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).edge = f.edge := by
    rw [hside 1, hf, Equiv.apply_symm_apply]
  exact (isTruncatedMorphism_iff_of_edge_eq h0).1
    (hlim.isTruncatedMorphism_of_pullback ((isTruncatedMorphism_iff_of_edge_eq h1).2 hfk))

/-- **HTT Proposition 6.2.3.17 (pullback-square form).** Let `C` be a quasicategory with pullbacks
and universal simplicial colimits (e.g., any semitopos or ∞-topos), and let `s : Δ¹ ⊗ Δ¹ ⟶ C` be
a pullback square pulling back `f : x ⟶ z` along `g : t ⟶ z` to `f' : x' ⟶ t`.
1. If `f` is `k`-truncated, then `f'` is `k`-truncated.
2. If `g` is an effective epimorphism, then the converse holds: `f` is `k`-truncated if and only if
   `f'` is `k`-truncated. -/
theorem isTruncatedMorphism_iff_of_pullbackSquare_effectiveEpimorphism
    {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    {x' t x z : C _⦋0⦌} {f' : Edge x' t} {p' : Edge x' x} {g : Edge t z} {f : Edge x z}
    (hf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s =
      SSet.yonedaEquiv.symm f'.edge)
    (hp' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ s =
      SSet.yonedaEquiv.symm p'.edge)
    (hg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ s =
      SSet.yonedaEquiv.symm g.edge)
    (hf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s =
      SSet.yonedaEquiv.symm f.edge)
    (hgEff : IsEffectiveEpimorphism g) (k : ℤ) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k f' := by
  refine ⟨isTruncatedMorphism_of_pullbackSquare hs hf' hf, fun hf'k ↦ ?_⟩
  obtain ⟨P⟩ := nonempty_slicePullback hU.1 g
  let Dz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let Dt := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  let : Dz.Quasicategory := quasicategory_simplicialOvercategory _
  let : Dt.Quasicategory := quasicategory_simplicialOvercategory _
  let πz := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
  let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  have hπz : IsRightFibration πz := isRightFibration_simplicialOvercategoryProjection _
  have hπt : IsRightFibration πt := isRightFibration_simplicialOvercategoryProjection _
  let v : Dz _⦋0⦌ := overcategoryVertex f
  let idz : Dz _⦋0⦌ := overcategoryVertex (Edge.id z)
  have hv_edge : (overVertexEdgeStruct z v).edge = f.edge :=
    overVertexEdgeStruct_overcategoryVertex f
  have hv_proj : πz.app (op ⦋0⦌) v = x := simplicialOvercategoryProjection_overcategoryVertex f
  -- Compare `f'` with `overVertexEdgeStruct t (P.functor v)`.
  let Pv := P.functor.app (op ⦋0⦌) v
  let fPv := overVertexEdgeStruct t Pv
  let pPv : Edge (πt.app (op ⦋0⦌) Pv) x := (P.edge v).ofEq rfl hv_proj
  obtain ⟨α, hαf, -⟩ := exists_iso_of_two_pullbackSquares hs (P.isPullbackSquare_objectSquare v)
    (p₂ := pPv) hf' hp' hg hf
    (P.yonedaEquiv_symm_overVertexEdgeStruct_functor v).symm
    (by exact P.objectSquare_zero v)
    (P.objectSquare_one v)
    (by rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, hv_edge])
  have hfPv_k : IsTruncatedMorphism k fPv :=
    (isTruncatedMorphism_iff_of_commSq α (Iso.refl _) (by simpa using hαf) k).1 hf'k
  -- Express `v ⟶ idz` as a morphism `σ` in `Dz`, where `idz` and `P.functor idz` are final.
  obtain ⟨σ, hσ⟩ := exists_edge_overcategoryVertex (f := f) (g := Edge.id z) (h := f)
    (by rw [HomotopyCategory.homMk_id, Category.comp_id])
  have hP_idz_final : LeanFormalizations.Quasicategories.IsFinal Dt (P.functor.app (op ⦋0⦌) idz) := by
    have hiso_id : IsTruncatedMorphism (-2) (overVertexEdgeStruct z idz) := by
      rw [isTruncatedMorphism_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex (Edge.id z))]
      exact (isTruncatedMorphism_neg_two_iff_isIso _).2 (by rw [HomotopyCategory.homMk_id]; infer_instance)
    have hP_iso : IsTruncatedMorphism (-2) (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) idz)) := by
      let F := IntervalCorrespondence.intervalEdge idz ≫ P.square
      have hlim : IsLimitDiagram (arrowCoherentSquare F) :=
        (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 (P.isCartesianEdge_square idz)
      have h0 : (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge =
          (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) idz)).edge := by
        rw [arrowVertexEdge_edge_of_eq F _ ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp _ _).symm)]
        change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ P.objectSquare idz) = _
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct_functor idz, Equiv.apply_symm_apply]
      have h1 : (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).edge =
          (overVertexEdgeStruct z idz).edge := by
        rw [arrowVertexEdge_edge_of_eq F _ ((SSet.yonedaEquiv_symm_zero _).trans (SSet.const_comp _ _).symm)]
        change SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ P.objectSquare idz) = _
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct idz, Equiv.apply_symm_apply]
      exact (isTruncatedMorphism_iff_of_edge_eq h0).1
        (hlim.isTruncatedMorphism_of_pullback ((isTruncatedMorphism_iff_of_edge_eq h1).2 hiso_id))
    rw [← overcategoryVertex_overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) idz)]
    exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) _).1 hP_iso)
  have hPv_trunc : IsTruncatedObject k Pv := by
    rw [← overcategoryVertex_overVertexEdgeStruct t Pv]
    exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory k fPv).1 hfPv_k
  have hPσ_trunc : IsTruncatedMorphism k ((σ.map P.functor).map πt) :=
    (hπt.isTruncatedMorphism_map_iff k (σ.map P.functor)).1
      ((isTruncatedObject_source_iff_isTruncatedMorphism (f := σ.map P.functor)
        (isTruncatedObject_of_isFinal k hP_idz_final)).1 hPv_trunc)
  have hσ_trunc : IsTruncatedMorphism k (σ.map πz) :=
    isTruncatedMorphism_of_slicePullback hU hColim hgEff P k σ hPσ_trunc
  exact (isTruncatedMorphism_iff_of_areHomotopic (k := k) hσ).1 hσ_trunc

end

end HigherToposTheory
