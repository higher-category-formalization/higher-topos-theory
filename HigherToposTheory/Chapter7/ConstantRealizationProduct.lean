module

public import HigherToposTheory.Chapter7.BaseChangeRealization
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.SpacesOverBaseModel

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SingularKanComplex
import all HigherToposTheory.Chapter1.RealizedStandardProducts
import all HigherToposTheory.Chapter7.RealizedCoveringNerve
import all HigherToposTheory.Chapter7.SpacesOverBaseModel
import all HigherToposTheory.Chapter7.BaseChangeRealization

/-!
# Relative realization of constant presheaves (HTT §7.1.5, constant case)

The last paragraph of HTT §7.1.5 ([HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725),
April 9, 2017, printed p. 707) applies Proposition 7.1.5.1 to `Y = *`: for a paracompact Hausdorff
space `X` and a simplicial set `K`, the comparison `|K_X|_X ⟶ X × |K|` from the relative
realization of the constant presheaf with value `K` to the trivial bundle is a weak equivalence in
the model structure on `Top/X`. This is the comparison step in the proof of HTT Theorem 7.1.0.1.

The weak equivalence is derived from
`HigherToposTheory.BaseChangeRealization.isWeakEquivalence_baseChangeComparison`
(HTT Proposition 7.1.5.1) along `X ⟶ *`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
  TopologicalSpace Topology
open HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false


instance instOrderBotParacompactOpens {X : TopCat.{u}} : OrderBot (paracompactOpens X) where
  bot := ⟨⊥, ⟨isOpen_empty, fun _ ↦ ∅, fun _ ↦ isClosed_empty, by simp⟩⟩
  bot_le U := show (∅ : Set X) ⊆ U.1 from Set.empty_subset _

instance instOrderTopParacompactOpens {X : TopCat.{u}} : OrderTop (paracompactOpens X) where
  top := ⟨⊤, ⟨isOpen_univ, fun _ ↦ Set.univ, fun _ ↦ isClosed_univ, (Set.iUnion_const _).symm⟩⟩
  le_top U := show (U.1 : Set X) ⊆ Set.univ from Set.subset_univ _

/-! ### Constant presheaves and `X ⊗ K ⟶ X × |K|` -/

section ConstantPresheafBaseChange

/-- The constant simplicial presheaf on `paracompactOpens X` taking the value `K`. -/
abbrev constantBasisPresheaf (X : TopCat.{u}) (K : SSet.{u}) :
    (paracompactOpens X)ᵒᵖ ⥤ SSet.{u} :=
  (Functor.const (paracompactOpens X)ᵒᵖ).obj K

/-- The constant presheaf `constantBasisPresheaf X K` is isomorphic to `χ_⊤ ⊗ K`. -/
def constantBasisPresheafIsoTensor (X : TopCat.{u}) (K : SSet.{u}) :
    constantBasisPresheaf X K ≅
      presheafTensor (representableSimplicialPresheaf (⊤ : paracompactOpens X)) K where
  hom :=
    { app := fun V ↦
        { app := fun _ ↦ TypeCat.ofHom fun x ↦ (ULift.up (PLift.up (show V.unop ≤ ⊤ from le_top)), x)
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom Prod.snd
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨_⟩⟩, x⟩; rfl

/-- The constant simplicial presheaf `constantBasisPresheaf X K` is projectively cofibrant. -/
theorem isCofibrant_constantBasisPresheaf (X : TopCat.{u}) (K : SSet.{u}) :
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    IsCofibrant (constantBasisPresheaf X K) := by
  let B := paracompactOpens X
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro P Q q hq
  have hqTop : trivialFibrations SSet.{u} (q.app (op (⊤ : B))) := by
    rw [trivialFibrations, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
      projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hq
    exact ⟨(fibration_iff _).1 ((SSet.modelCategoryQuillen.fibration_iff _).2 (hq.1 (op ⊤))), hq.2 (op ⊤)⟩
  have hK_cof : Cofibration (initial.to K) := (cofibration_iff _).2 (by
    rw [SSet.modelCategoryQuillen.cofibrations_eq]; exact inferInstance)
  have hllp : HasLiftingProperty (initial.to K) (q.app (op (⊤ : B))) :=
    ((trivialFibrations_llp SSet.{u}).symm ▸ (cofibration_iff _).1 hK_cof) (q.app (op ⊤)) hqTop
  constructor
  intro t b sq
  have sq' : CommSq (initial.to (P.obj (op (⊤ : B)))) (initial.to K) (q.app (op (⊤ : B)))
      (b.app (op (⊤ : B))) := ⟨initial.hom_ext _ _⟩
  obtain ⟨l'⟩ := (hllp.sq_hasLift sq').exists_lift
  let l : constantBasisPresheaf X K ⟶ P :=
    { app := fun V ↦ l'.l ≫ P.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op
      naturality := fun {V₁ V₂} f ↦ by
        change l'.l ≫ P.map _ = (l'.l ≫ P.map _) ≫ P.map f
        rw [Category.assoc, ← P.map_comp]
        congr 2 }
  refine ⟨⟨⟨l, initial.hom_ext _ _, ?_⟩⟩⟩
  apply NatTrans.ext; funext V
  change (l'.l ≫ P.map (homOfLE _).op) ≫ q.app V = b.app V
  rw [Category.assoc, q.naturality, ← Category.assoc, l'.fac_right]
  exact (b.naturality (homOfLE (show V.unop ≤ ⊤ from le_top)).op).symm.trans (Category.id_comp _)

/-- The trivial bundle `X × |K| ⟶ X` in `Over X`. -/
abbrev trivialRealizationOver (X : TopCat.{u}) (K : SSet.{u}) : Over X :=
  Over.mk (TopCat.ofHom (X := TopCat.of (X × |K|)) (Y := X) ContinuousMap.fst)

/-- The map from `K` to the sections of `X × |K| ⟶ X` over `U`. A simplex `σ` goes to the family
`(x, t) ↦ (x, |σ|(t))`, which does not depend on `x`. -/
@[expose] def constantSections (X : TopCat.{u}) (K : SSet.{u}) (U : Opens X) :
    K ⟶ relativeSingularSet (trivialRealizationOver X K) U where
  app n := TypeCat.ofHom fun a ↦
    ⟨⟨fun q ↦ (q.1.1, realizationPoint a q.2),
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_realizationPoint a).comp continuous_snd)⟩, fun _ ↦ rfl⟩
  naturality {m₁ m₂} θ := by
    rcases m₁ with ⟨d₁⟩; rcases m₂ with ⟨d₂⟩
    apply ConcreteCategory.hom_ext; intro a; apply Subtype.ext; ext ⟨u, lam⟩
    refine Prod.ext rfl ?_
    change realizationPoint (K.map θ a) lam = realizationPoint a (lam.map θ.unop.toOrderHom)
    rw [← Quiver.Hom.op_unop θ, realizationPoint_map]; rfl

/-- The maps `constantSections X K U` as a morphism of presheaves on the basis. -/
@[expose] def constantSectionsHom (X : TopCat.{u}) (K : SSet.{u}) :
    constantBasisPresheaf X K ⟶
      relativeSingularBasisPresheaf (paracompactOpens X) (trivialRealizationOver X K) where
  app U := constantSections X K U.unop.1
  naturality := fun _ _ _ ↦ by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext; ext q; rfl

/-- The canonical comparison `|constantBasisPresheaf X K|_X ⟶ X × |K|` in `Over X`
(HTT §7.1.5, printed p. 703). -/
def constantRealizationToProduct (X : TopCat.{u}) (K : SSet.{u}) :
    RelativeRealization.obj (constantBasisPresheaf X K) ⟶ trivialRealizationOver X K :=
  (RelativeRealization.homEquiv (constantBasisPresheaf X K) (trivialRealizationOver X K)).symm
    (constantSectionsHom X K)

/-- The unit followed by the comparison `|K_X|_X ⟶ X × |K|` is `constantSectionsHom X K`. -/
theorem unit_comp_constantRealizationToProduct (X : TopCat.{u}) (K : SSet.{u}) :
    RelativeRealization.homEquiv (constantBasisPresheaf X K)
        (RelativeRealization.obj (constantBasisPresheaf X K)) (𝟙 _) ≫
      Functor.whiskerLeft (RelativeRealization.inclusion (paracompactOpens X)).op
        ((relativeSingularPresheafFunctor X).map (constantRealizationToProduct X K)) =
      constantSectionsHom X K := by
  have h := (relativeRealizationAdjunction X (paracompactOpens X)).homEquiv_naturality_right
    (𝟙 (RelativeRealization.obj (constantBasisPresheaf X K))) (constantRealizationToProduct X K)
  exact h.symm.trans ((congrArg (RelativeRealization.homEquiv _ _) (Category.id_comp _)).trans
    (Equiv.apply_symm_apply _ _))

/-- General factorization of `constantRealizationToProduct X K` through
`BaseChangeRealization.baseChangeComparison` along `X ⟶ *`, requiring no separation,
paracompactness, or cofibrancy assumptions. -/
theorem exists_constantRealizationToProduct_factorization (X : TopCat.{u}) (K : SSet.{u}) :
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
    rw [Adjunction.homEquiv_unit,
      show lanAdj.unit = L.lanUnit from L.lanAdjunction_unit SSet.{u}] at hh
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
      (u : V.1) (t : Convexity.StdSimplex ℝ (Fin (n.len + 1))),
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

/-- **Base change for constant presheaves (HTT §7.1.5, printed pp. 703 & 707)**:
For any paracompact Hausdorff space `X` and any simplicial set `K`, the comparison map
`constantRealizationToProduct X K : |constantBasisPresheaf X K|_X ⟶ X × |K|` is a weak equivalence
in `spacesOverBaseModelCategory X (paracompactOpens X)`. -/
theorem constantRealizationToProduct_weakEquivalence {X : TopCat.{u}}
    [T2Space X] [ParacompactSpace X] (K : SSet.{u}) :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    WeakEquivalence (constantRealizationToProduct X K) := by
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let pt : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let Fpt : (paracompactOpens pt)ᵒᵖ ⥤ SSet.{u} := constantBasisPresheaf pt K
  have hcof : letI := projectiveKanQuillenModelCategory (paracompactOpens pt)ᵒᵖ
      IsCofibrant Fpt := isCofibrant_constantBasisPresheaf pt K
  -- HTT Proposition 7.1.5.1 along `p : X ⟶ *`.
  have h1 := @BaseChangeRealization.isWeakEquivalence_baseChangeComparison X pt _ _ _ _ p Fpt hcof
  obtain ⟨eL, eR, hcomm⟩ := exists_constantRealizationToProduct_factorization X K
  rw [← hcomm]
  have : IsIso ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv) :=
    ((relativeRealizationFunctor X (paracompactOpens X)).mapIso eL.symm).isIso_hom
  have : WeakEquivalence ((relativeRealizationFunctor X (paracompactOpens X)).map eL.inv) :=
    inferInstance
  have : WeakEquivalence eR.hom := inferInstance
  have : WeakEquivalence (BaseChangeRealization.baseChangeComparison p Fpt) := h1
  infer_instance

end ConstantPresheafBaseChange

end

end HigherToposTheory
