module

public import HigherToposTheory.Chapter1.RealizationCompactlyGenerated
public import HigherToposTheory.Chapter7.ConstantRealizationProduct
public import HigherToposTheory.Chapter7.KSpaceRelativeRealization
public import HigherToposTheory.Chapter7.ParacompactConstantSheaf

/-!
# Constant-presheaf relative realization in k-spaces (HTT Remark 7.1.5.4)

[HTT Remark 7.1.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725) (April 9, 2017,
printed p. 707) observes that working in a suitable category of compactly generated spaces—where
base change has a right adjoint and hence preserves all colimits—avoids the technical difficulty
that `X ⊗ K → X × |K|` need not be a homeomorphism in `Top`, and leads to a proof of
HTT Theorem 7.1.0.1 in the special case where `X` is itself compactly generated.

Building on `HigherToposTheory.KSpaceDependentProduct.piAdj` (right adjoint to base change in
k-spaces over a weakly Hausdorff base) and `HigherToposTheory.KSpaceRelativeRealization`
(strict k-space base-change isomorphism and `isWeakEquivalence_baseChangeComparison_of_compactlyGenerated`),
this module supplies the constant-presheaf specialization along `p : X ⟶ *`:

* `kSpaceRealization`: the geometric realization `|K|` as an object of `CompactlyGenerated.{u, u}`,
  reusing `HigherToposTheory.compactlyGenerated_realization`.
* `isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated` and
  `isIso_relativeSingularBasisPresheaf_constantRealizationToProduct_of_compactlyGenerated`:
  for any k-space `X` and simplicial set `K`, the comparison
  `constantRealizationToProduct X K : |K_X|_X ⟶ X × |K|` induces an isomorphism on
  `relativeSingularSet _ U` for every open `U ⊆ X` (and hence an isomorphism of simplicial
  presheaves on `paracompactOpens X`), with no paracompactness, Hausdorffness, or projective
  cofibrancy hypothesis.
* `constantRealizationToProduct_weakEquivalence_of_compactlyGenerated`:
  `constantRealizationToProduct X K` is a weak equivalence in
  `spacesOverBaseModelCategory X (paracompactOpens X)` for every k-space `X` and simplicial set
  `K`, derived directly from `isWeakEquivalence_baseChangeComparison_of_compactlyGenerated`
  (without HTT Proposition 7.1.5.1 or projective cofibrancy).
* `homotopyClassesEquivPi0KFunction` and `kFunction_pi0_equiv_paracompact_constantSheaf`:
  for any k-space `X` and simplicial set `K`, `[X, |K|] ≃ π₀(Sing([X, |K|]ₖ))`; when `X` is also
  paracompact Hausdorff and `K` is a Kan complex, combining with `paracompact_constantSheaf_equiv`
  (HTT Theorem 7.1.0.1) identifies `π₀(Sing([X, |K|]ₖ))` with `π₀((p_* p^* K_*)(⊤))`.
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra Limits Opposite SSet TopologicalSpace Topology
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.KSpaceDependentProduct
open HigherToposTheory.KSpaceRelativeRealization
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Geometric realization `|K|` as an object of `CompactlyGenerated.{u, u}`, reusing
`HigherToposTheory.compactlyGenerated_realization`. -/
@[expose] def kSpaceRealization (K : SSet.{u}) : CompactlyGenerated.{u, u} :=
  { toTop := toTop.obj K
    is_compactly_generated := compactlyGenerated_realization K }

/-- `kSpaceRealization K` agrees on the nose with `KSpaceRelativeRealization.kToTop K`. -/
theorem kSpaceRealization_eq_kToTop (K : SSet.{u}) :
    kSpaceRealization K = kToTop K :=
  rfl

section ConstantPresheafKSpace

/-- General factorization of `constantRealizationToProduct X K` through
`BaseChangeRealization.baseChangeComparison` along `X ⟶ *`, requiring no separation,
paracompactness, or cofibrancy assumptions. -/
private theorem constantRealizationToProduct_factorization (X : TopCat.{u}) (K : SSet.{u}) :
    let pt : TopCat.{u} := TopCat.of PUnit.{u + 1}
    let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
    let Fpt : (paracompactOpens pt)ᵒᵖ ⥤ SSet.{u} := constantBasisPresheaf pt K
    let FX : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u} := constantBasisPresheaf X K
    let LF : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u} := (BaseChangeRealization.pullbackPresheaf p).obj Fpt
    ∃ (eL : LF ≅ FX)
      (eR : (BaseChangeRealization.pullbackOver p).obj (RelativeRealization.obj Fpt) ≅
        trivialRealizationOver X K),
      (relativeRealizationFunctor X (paracompactOpens X)).map eL.inv ≫
        BaseChangeRealization.baseChangeComparison p Fpt ≫ eR.hom =
        constantRealizationToProduct X K := by
  let pt : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let L := BaseChangeRealization.openFσPreimageOp p
  let Fpt : (paracompactOpens pt)ᵒᵖ ⥤ SSet.{u} := constantBasisPresheaf pt K
  let FX : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u} := constantBasisPresheaf X K
  let LF : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u} := (BaseChangeRealization.pullbackPresheaf p).obj Fpt
  let : OrderTop (paracompactOpens pt) := instOrderTopParacompactOpens (X := pt)
  let top : paracompactOpens pt := ⊤
  let P : paracompactOpens X := BaseChangeRealization.openFσPreimage p top
  have hle : ∀ W : paracompactOpens X, W ≤ P :=
    fun _ x _ ↦ show p x ∈ ((⊤ : Opens pt) : Set pt) from Set.mem_univ _
  -- `q^* (const K) ≅ const K`.
  let ι0 : K ⟶ LF.obj (op P) := (L.lanUnit.app Fpt).app (op top)
  let inv : FX ⟶ LF :=
    { app := fun W ↦ ι0 ≫ LF.map (homOfLE (hle W.unop)).op
      naturality := fun {W₁ W₂} f ↦ by
        change 𝟙 K ≫ _ = (_ ≫ _) ≫ _
        rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
        congr 2 }
  let φ : Fpt ⟶ L ⋙ FX :=
    { app := fun _ ↦ 𝟙 K
      naturality := fun _ _ _ ↦ rfl }
  let lanAdj := L.lanAdjunction SSet.{u}
  let hom : LF ⟶ FX := (lanAdj.homEquiv Fpt FX).symm φ
  have hhom : L.lanUnit.app Fpt ≫ Functor.whiskerLeft L hom = φ := by
    have hh := (lanAdj.homEquiv Fpt FX).apply_symm_apply φ
    rw [Adjunction.homEquiv_unit] at hh
    exact hh
  have hunitTop : ∀ U : paracompactOpens pt,
      (L.lanUnit.app Fpt).app (op U) =
        ι0 ≫ LF.map (homOfLE (hle (BaseChangeRealization.openFσPreimage p U))).op := by
    intro U
    have hnat := (L.lanUnit.app Fpt).naturality (homOfLE (show U ≤ top from le_top)).op
    refine (Category.id_comp _).symm.trans (hnat.trans ?_)
    change ι0 ≫ LF.map _ = ι0 ≫ LF.map _
    congr 2
  let eL : LF ≅ FX :=
    { hom := hom
      inv := inv
      hom_inv_id := by
        have : (L.lan.obj Fpt).IsLeftKanExtension (L.lanUnit.app Fpt) := inferInstance
        apply Functor.hom_ext_of_isLeftKanExtension (L.lan.obj Fpt) (L.lanUnit.app Fpt)
        rw [Functor.whiskerLeft_comp, ← Category.assoc, hhom]
        change φ ≫ L.whiskerLeft inv = L.lanUnit.app Fpt ≫ 𝟙 _
        rw [Category.comp_id]
        apply NatTrans.ext; funext U; rcases U with ⟨U⟩
        change 𝟙 K ≫ inv.app (L.obj (op U)) = (L.lanUnit.app Fpt).app (op U)
        rw [Category.id_comp, hunitTop U]
      inv_hom_id := by
        apply NatTrans.ext; funext W
        change (ι0 ≫ LF.map _) ≫ hom.app W = 𝟙 K
        rw [Category.assoc, hom.naturality]
        have hTop : ι0 ≫ hom.app (op P) = 𝟙 K := congr_app hhom (op top)
        change (ι0 ≫ hom.app (op P)) ≫ 𝟙 K = 𝟙 K
        rw [hTop, Category.id_comp] }
  -- `|Fpt|_* ≅ |K|` over `*`.
  let ptOverK : Over pt :=
    Over.mk (TopCat.ofHom (X := toTop.obj K) (Y := pt) (ContinuousMap.const _ (PUnit.unit : pt)))
  let τPt : Fpt ⟶ relativeSingularBasisPresheaf (paracompactOpens pt) ptOverK :=
    { app := fun _ ↦
        { app := fun n ↦ TypeCat.ofHom fun a ↦
            ⟨⟨fun q ↦ realizationPoint a q.2, (continuous_realizationPoint a).comp continuous_snd⟩,
             fun _ ↦ rfl⟩
          naturality := fun {m₁ m₂} θ ↦ by
            rcases m₁ with ⟨d₁⟩; rcases m₂ with ⟨d₂⟩
            apply ConcreteCategory.hom_ext; intro a; apply Subtype.ext; ext ⟨u, lam⟩
            change realizationPoint (K.map θ a) lam = realizationPoint a (lam.map θ.unop.toOrderHom)
            rw [← Quiver.Hom.op_unop θ, realizationPoint_map]; rfl }
      naturality := fun _ _ _ ↦ rfl }
  let homPt : RelativeRealization.obj Fpt ⟶ ptOverK :=
    (RelativeRealization.homEquiv Fpt ptOverK).symm τPt
  have hhomPt : ∀ (V : paracompactOpens pt) (n : SimplexCategory) (a : K.obj (op n))
      (u : V.1) (t : StdSimplex ℝ (Fin (n.len + 1))),
      homPt.left (RelativeRealization.ι Fpt V n a (u, t)) = realizationPoint a t := by
    intro V n a u t
    have h1 := (RelativeRealization.homEquiv_apply Fpt ptOverK homPt V n a (u, t)).symm
    have h2 := congrArg (fun ξ : Fpt ⟶ relativeSingularBasisPresheaf (paracompactOpens pt) ptOverK ↦
        ((ξ.app (op V)).app (op n) a).val (u, t))
      ((RelativeRealization.homEquiv Fpt ptOverK).apply_symm_apply τPt)
    exact h1.trans h2
  let ePt : RelativeRealization.obj Fpt ≅ ptOverK := by
    let invTop : toTop.obj K ⟶ (RelativeRealization.obj Fpt).left :=
      (sSetTopAdj.homEquiv K _).symm
        { app := fun n ↦ TypeCat.ofHom fun a ↦
            (TopCat.toSSetObjEquiv _ n).symm
              ((RelativeRealization.ι Fpt (⊤ : paracompactOpens pt) n.unop a).comp
                ((ContinuousMap.const _ (⟨PUnit.unit, trivial⟩ : (⊤ : paracompactOpens pt).1)).prodMk
                  (ContinuousMap.id _)))
          naturality := fun {m₁ m₂} θ ↦ by
            apply ConcreteCategory.hom_ext; intro a
            apply (TopCat.toSSetObjEquiv _ m₂).injective; ext lam
            change (TopCat.toSSetObjEquiv _ m₂) ((TopCat.toSSetObjEquiv _ m₂).symm _) lam =
              (TopCat.toSSetObjEquiv _ m₂) ((TopCat.toSSet.obj _).map θ
                ((TopCat.toSSetObjEquiv _ m₁).symm _)) lam
            rw [Equiv.apply_symm_apply, ← Quiver.Hom.op_unop θ, TopCat.toSSetObjEquiv_naturality_apply,
              Equiv.apply_symm_apply]
            exact RelativeRealization.ι_simplex Fpt ⊤ θ.unop a ⟨PUnit.unit, trivial⟩ lam }
    let invPt : ptOverK ⟶ RelativeRealization.obj Fpt :=
      Over.homMk invTop (by apply ConcreteCategory.hom_ext; intro _; rfl)
    refine ⟨homPt, invPt, ?_, ?_⟩
    · apply (RelativeRealization.homEquiv Fpt (RelativeRealization.obj Fpt)).injective
      apply NatTrans.ext; funext V; rcases V with ⟨V⟩
      apply NatTrans.ext; funext n; rcases n with ⟨n⟩
      apply ConcreteCategory.hom_ext; intro a
      apply Subtype.ext; ext ⟨u, t⟩
      rw [RelativeRealization.homEquiv_apply, RelativeRealization.homEquiv_apply]
      change invTop (homPt.left (RelativeRealization.ι Fpt V n a (u, t))) =
        RelativeRealization.ι Fpt V n a (u, t)
      rw [hhomPt V n a u t]
      rcases n with ⟨d⟩
      have hr := realizationPoint_homEquiv_apply invTop a t
      rw [Equiv.apply_symm_apply] at hr
      refine hr.trans ?_
      change (TopCat.toSSetObjEquiv (RelativeRealization.obj Fpt).left (op ⦋d⦌)
        ((TopCat.toSSetObjEquiv (RelativeRealization.obj Fpt).left (op ⦋d⦌)).symm _)) t =
        RelativeRealization.ι Fpt V ⦋d⦌ a (u, t)
      rw [Equiv.apply_symm_apply]
      change RelativeRealization.ι Fpt ⊤ ⦋d⦌ a (⟨PUnit.unit, trivial⟩, t) =
        RelativeRealization.ι Fpt V ⦋d⦌ a (u, t)
      have hleV : V ≤ (⊤ : paracompactOpens pt) := le_top
      have hu : (⟨u.1, hleV u.2⟩ : (⊤ : paracompactOpens pt).1) = ⟨PUnit.unit, trivial⟩ := rfl
      rw [← hu]
      exact (RelativeRealization.ι_restrict Fpt (homOfLE hleV) ⦋d⦌ a u t).symm
    · apply Over.OverMorphism.ext; ext y
      obtain ⟨d, a, t, rfl⟩ := exists_realizationPoint y
      change homPt.left (invTop (realizationPoint a t)) = realizationPoint a t
      have hr := realizationPoint_homEquiv_apply invTop a t
      rw [Equiv.apply_symm_apply] at hr
      rw [hr]
      change homPt.left ((TopCat.toSSetObjEquiv (RelativeRealization.obj Fpt).left (op ⦋d⦌)
        ((TopCat.toSSetObjEquiv (RelativeRealization.obj Fpt).left (op ⦋d⦌)).symm _)) t) =
        realizationPoint a t
      rw [Equiv.apply_symm_apply]
      exact hhomPt ⊤ ⦋d⦌ a ⟨PUnit.unit, trivial⟩ t
  let eR : (BaseChangeRealization.pullbackOver p).obj (RelativeRealization.obj Fpt) ≅
      trivialRealizationOver X K :=
    (BaseChangeRealization.pullbackOver p).mapIso ePt ≪≫
      { hom := Over.homMk (TopCat.ofHom ⟨fun q ↦ (q.1.2, q.1.1),
          (continuous_snd.comp continuous_subtype_val).prodMk
            (continuous_fst.comp continuous_subtype_val)⟩) (by ext _; rfl)
        inv := Over.homMk (TopCat.ofHom ⟨fun q ↦ ⟨(q.2, q.1), rfl⟩,
          (continuous_snd.prodMk continuous_fst).subtype_mk _⟩) (by ext _; rfl)
        hom_inv_id := by
          apply Over.OverMorphism.ext; ext q; apply Subtype.ext; exact Prod.ext rfl rfl
        inv_hom_id := rfl }
  refine ⟨eL, eR, ?_⟩
  apply (RelativeRealization.homEquiv FX (trivialRealizationOver X K)).injective
  apply NatTrans.ext; funext W; rcases W with ⟨W⟩
  apply NatTrans.ext; funext n; rcases n with ⟨n⟩
  apply ConcreteCategory.hom_ext; intro a
  apply Subtype.ext; ext ⟨u, t⟩
  rw [RelativeRealization.homEquiv_apply]
  have hR_val : ((((RelativeRealization.homEquiv FX
      (trivialRealizationOver X K)) (constantRealizationToProduct X K)).app (op W)).app (op n) a).val
        (u, t) = (u.1, realizationPoint a t) := by
    have hunit := congrArg (fun τ : FX ⟶ relativeSingularBasisPresheaf (paracompactOpens X)
        (trivialRealizationOver X K) ↦ ((τ.app (op W)).app (op n) a).val (u, t))
      (unit_comp_constantRealizationToProduct X K)
    rw [RelativeRealization.homEquiv_apply]
    have h1 : (constantRealizationToProduct X K).left (RelativeRealization.ι FX W n a (u, t)) =
        (constantRealizationToProduct X K).left
          ((((RelativeRealization.homEquiv FX (RelativeRealization.obj FX) (𝟙 _)).app
            (op W)).app (op n) a).val (u, t)) :=
      congrArg (constantRealizationToProduct X K).left
        (RelativeRealization.homEquiv_apply FX (RelativeRealization.obj FX) (𝟙 _) W n a (u, t)).symm
    exact h1.trans hunit
  rw [hR_val]
  refine Prod.ext ?_ ?_
  · have hw := ConcreteCategory.congr_hom (Over.w
        ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv ≫
          BaseChangeRealization.baseChangeComparison p Fpt ≫ eR.hom))
        (RelativeRealization.ι FX W n a (u, t))
    let sFX := (((RelativeRealization.homEquiv FX (RelativeRealization.obj FX) (𝟙 _)).app
        (op W)).app (op n)) a
    have hbase : (RelativeRealization.obj FX).hom (RelativeRealization.ι FX W n a (u, t)) = u.1 :=
      (congrArg (RelativeRealization.obj FX).hom
        (RelativeRealization.homEquiv_apply FX (RelativeRealization.obj FX) (𝟙 _) W n a (u, t)).symm).trans
        (sFX.property (u, t))
    exact hw.trans hbase
  have heL_ι : ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv).left
      (RelativeRealization.ι FX W n a (u, t)) =
      RelativeRealization.ι LF W n ((inv.app (op W)).app (op n) a) (u, t) := by
    have h := congrArg (fun τ : FX ⟶ relativeSingularBasisPresheaf (paracompactOpens X) _ ↦
        ((τ.app (op W)).app (op n) a).val (u, t))
      ((RelativeRealization.homEquiv _ _).apply_symm_apply
        (inv ≫ RelativeRealization.homEquiv _ _ (𝟙 _)))
    exact (RelativeRealization.homEquiv_apply _ _ _ W n a (u, t)).symm.trans
      (h.trans (RelativeRealization.homEquiv_apply _ _ (𝟙 _) W n _ (u, t)))
  have hι_top : RelativeRealization.ι LF W n ((inv.app (op W)).app (op n) a) (u, t) =
      RelativeRealization.ι LF P n (ι0.app (op n) a) (⟨u.1, hle W u.2⟩, t) :=
    RelativeRealization.ι_restrict LF (homOfLE (hle W)) n (ι0.app (op n) a) u t
  have hη := BaseChangeRealization.baseChangeComparison_ι_lanUnit p Fpt top n a
    ⟨u.1, hle W u.2⟩ t
  change homPt.left (BaseChangeRealization.pullbackOverFst p (RelativeRealization.obj Fpt)
      ((BaseChangeRealization.baseChangeComparison p Fpt).left
        (((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv).left
          (RelativeRealization.ι FX W n a (u, t))))) = realizationPoint a t
  rw [heL_ι, hι_top]
  erw [hη]
  exact hhomPt ⊤ n a ⟨PUnit.unit, trivial⟩ t

private theorem relativeSingularPostcomp_comp' {X : TopCat.{u}} {P Q R : Over X}
    (g : P ⟶ Q) (h : Q ⟶ R) (U : Opens X) :
    relativeSingularPostcomp (g ≫ h) U =
      relativeSingularPostcomp g U ≫ relativeSingularPostcomp h U := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
  apply Subtype.ext; ext z; rfl

private theorem relativeSingularPostcomp_isIso_of_iso {X : TopCat.{u}} {P Q : Over X}
    (e : P ≅ Q) (U : Opens X) :
    IsIso (relativeSingularPostcomp e.hom U) :=
  ⟨relativeSingularPostcomp e.inv U, by
    rw [← relativeSingularPostcomp_comp', e.hom_inv_id]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z; rfl, by
    rw [← relativeSingularPostcomp_comp', e.inv_hom_id]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z; rfl⟩

/-- **HTT Remark 7.1.5.4 (simplicial isomorphism for constant presheaves on a k-space).**
For any compactly generated space `X : TopCat.{u}`, any simplicial set `K : SSet.{u}`, and any
open subset `U : Opens X`, the comparison `constantRealizationToProduct X K : |K_X|_X ⟶ X × |K|`
induces an isomorphism on `relativeSingularSet _ U`, without paracompactness, Hausdorffness, or
projective cofibrancy hypotheses. -/
theorem isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated
    {X : TopCat.{u}} [UCompactlyGeneratedSpace.{u} X] (K : SSet.{u}) (U : Opens X) :
    IsIso (relativeSingularPostcomp (constantRealizationToProduct X K) U) := by
  let kX : CompactlyGenerated.{u, u} := CompactlyGenerated.of X
  let Fpt : (paracompactOpens (kPoint.{u}).toTop)ᵒᵖ ⥤ SSet.{u} :=
    constantBasisPresheaf (kPoint.{u}).toTop K
  obtain ⟨eL, eR, hcomm⟩ := constantRealizationToProduct_factorization X K
  rw [← hcomm, relativeSingularPostcomp_comp', relativeSingularPostcomp_comp']
  have h1 : IsIso (relativeSingularPostcomp
      ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv) U) :=
    relativeSingularPostcomp_isIso_of_iso
      ((relativeRealizationFunctor X (paracompactOpens X)).mapIso eL.symm) U
  have h2 : IsIso (relativeSingularPostcomp
      (BaseChangeRealization.baseChangeComparison (TopCat.ofHom (kMap (kToPoint kX))) Fpt) U) :=
    isIso_relativeSingularPostcomp_baseChangeComparison_of_compactlyGenerated
      isWeakHausdorff_kPoint (kToPoint kX) Fpt U
  have h3 : IsIso (relativeSingularPostcomp eR.hom U) :=
    relativeSingularPostcomp_isIso_of_iso eR U
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3)

/-- On the open `F_σ` basis of a k-space `X`, `constantRealizationToProduct X K` induces a natural
isomorphism of simplicial presheaves `Sing_X(|K_X|_X)|_B ⟶ Sing_X(X × |K|)|_B`. -/
theorem isIso_relativeSingularBasisPresheaf_constantRealizationToProduct_of_compactlyGenerated
    {X : TopCat.{u}} [UCompactlyGeneratedSpace.{u} X] (K : SSet.{u}) :
    IsIso (Functor.whiskerLeft (RelativeRealization.inclusion (paracompactOpens X)).op
      ((relativeSingularPresheafFunctor X).map (constantRealizationToProduct X K))) := by
  have hApp : ∀ U : (paracompactOpens X)ᵒᵖ,
      IsIso ((Functor.whiskerLeft (RelativeRealization.inclusion (paracompactOpens X)).op
        ((relativeSingularPresheafFunctor X).map (constantRealizationToProduct X K))).app U) :=
    fun U ↦ isIso_relativeSingularPostcomp_constantRealizationToProduct_of_compactlyGenerated
      K U.unop.1
  exact NatIso.isIso_of_isIso_app _

/-- **HTT Remark 7.1.5.4 (constant-presheaf base-change weak equivalence in k-spaces).**
For any compactly generated space `X : TopCat.{u}` and any simplicial set `K : SSet.{u}`,
`constantRealizationToProduct X K : |K_X|_X ⟶ X × |K|` is a weak equivalence in
`spacesOverBaseModelCategory X (paracompactOpens X)`, proved directly from k-space base change
(`isWeakEquivalence_baseChangeComparison_of_compactlyGenerated`) with no projective cofibrancy,
paracompactness, or Hausdorffness hypothesis. -/
theorem constantRealizationToProduct_weakEquivalence_of_compactlyGenerated {X : TopCat.{u}}
    [UCompactlyGeneratedSpace.{u} X] (K : SSet.{u}) :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    WeakEquivalence (constantRealizationToProduct X K) := by
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let kX : CompactlyGenerated.{u, u} := CompactlyGenerated.of X
  let Fpt : (paracompactOpens (kPoint.{u}).toTop)ᵒᵖ ⥤ SSet.{u} :=
    constantBasisPresheaf (kPoint.{u}).toTop K
  have h1 : WeakEquivalence (BaseChangeRealization.baseChangeComparison
      (TopCat.ofHom (ContinuousMap.const (↑X) PUnit.unit))
      (constantBasisPresheaf (TopCat.of PUnit.{u + 1}) K)) :=
    isWeakEquivalence_baseChangeComparison_of_compactlyGenerated
      isWeakHausdorff_kPoint (kToPoint kX) Fpt
  obtain ⟨eL, eR, hcomm⟩ := constantRealizationToProduct_factorization X K
  rw [← hcomm]
  have : IsIso ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv) :=
    ((relativeRealizationFunctor X (paracompactOpens X)).mapIso eL.symm).isIso_hom
  have : WeakEquivalence ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv) :=
    inferInstance
  have : WeakEquivalence eR.hom := inferInstance
  infer_instance

end ConstantPresheafKSpace

section KSpaceTheorem7101Connection

/-- For any compactly generated space `X` and simplicial set `K`, homotopy classes of continuous
maps `X → |K|` are canonically in bijection with `π₀(Sing([X, |K|]ₖ))`, using
`compactlyGenerated_realization K` and `globalSectionsProdRealizationIso`. -/
def homotopyClassesEquivPi0KFunction (X : Type u) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] (K : SSet.{u}) :
    ContinuousMapHomotopyClasses X |K| ≃
      π₀ (TopCat.toSSet.obj
        (kFunction (CompactlyGenerated.of X) (kSpaceRealization K)).toTop) :=
  (homotopyClassesEquivPi0RelativeSingular X K).trans
    (SSet.π₀Functor.mapIso
      (globalSectionsProdRealizationIso (CompactlyGenerated.of X) K)).toEquiv

/-- **HTT Remark 7.1.5.4 + Theorem 7.1.0.1 (compactly generated paracompact Hausdorff case).**
When `X` is compactly generated, paracompact, and Hausdorff and `K` is a Kan complex, combining
the k-space global-sections isomorphism `Sing_X(X × |K|)(⊤) ≅ Sing([X, |K|]ₖ)` (using
`compactlyGenerated_realization K`) with `paracompact_constantSheaf_equiv` yields a canonical
bijection between `π₀(Sing([X, |K|]ₖ))` and `π₀((p_* p^* K_*)(⊤))`. -/
def kFunction_pi0_equiv_paracompact_constantSheaf (X : Type u) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    π₀ (TopCat.toSSet.obj
        (kFunction (CompactlyGenerated.of X) (kSpaceRealization K)).toTop) ≃
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStar.app (Opposite.op ⦋0⦌) K_pt)) ⊤) :=
  (homotopyClassesEquivPi0KFunction X K).symm.trans
    (paracompact_constantSheaf_equiv X adj K K_pt i)

/-- Compatibility of `kFunction_pi0_equiv_paracompact_constantSheaf` with
`paracompact_constantSheaf_equiv` and `homotopyClassesEquivPi0KFunction`. -/
theorem kFunction_pi0_equiv_paracompact_constantSheaf_comp (X : Type u) [TopologicalSpace X]
    [UCompactlyGeneratedSpace.{u} X] [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    (f : ContinuousMapHomotopyClasses X |K|) :
    kFunction_pi0_equiv_paracompact_constantSheaf X adj K K_pt i
        (homotopyClassesEquivPi0KFunction X K f) =
      paracompact_constantSheaf_equiv X adj K K_pt i f := by
  simp [kFunction_pi0_equiv_paracompact_constantSheaf]

end KSpaceTheorem7101Connection

end

end HigherToposTheory
