module

public import HigherToposTheory.Chapter3.MarkedAnodyneOvercategories
public import HigherToposTheory.Chapter3.MarkedFinalFiberExtension
public import HigherToposTheory.Chapter3.MarkedPushoutProducts
public import HigherToposTheory.Chapter7.ToposShape.RTopUniversalFibration
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter7.SheafLimits
import LeanFormalizations.Quasicategories.CartesianEdges
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# The coherent shape functor of ∞-categories `RTop_{/𝒮} ⟶ Pro(𝒮)` and `RTop ⟶ Pro(𝒮)`

[HTT Remark 7.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732). Using the universal
bicartesian fibration `rTopUniversalProjection : rTopUniversalFibration ⟶ RTopᵒᵖ` and the canonical
cylinder `rTopOverSpacesOpCylinder : Δ¹ × (RTop_{/𝒮})ᵒᵖ ⟶ RTopᵒᵖ` from
`HigherToposTheory.Chapter7.ToposShape.RTopUniversalFibration`:

1. Starting from the fiber comparison `rTopSpacesFiberComparison : 𝒮↑ ⟶ rTopSpacesFiber` at `0 ∈ Δ¹`,
   marked-anodyne lifting against the opposite Cartesian fibration `(rTopUniversalProjection)ᵒᵖ`
   produces a coherent coCartesian lift `shapeCocartesianLift : Δ¹ × 𝒮↑ × (RTop_{/𝒮})ᵒᵖ ⟶ E`,
   encoding `(K, q) ↦ q^*(K)` coherently across all simplices of `(RTop_{/𝒮})ᵒᵖ`.
2. Starting from the `t = 1` face of `shapeCocartesianLift`, marked-anodyne lifting against the
   Cartesian fibration `rTopUniversalProjection` produces a coherent Cartesian lift
   `shapeCartesianLift : Δ¹ × 𝒮↑ × (RTop_{/𝒮})ᵒᵖ ⟶ E`, whose `t = 0` face lands strictly in
   `rTopSpacesFiber` and encodes `(K, q) ↦ q_*(q^*(K))`.
3. Composing with `rTopSpacesFiberInverse`, currying via `uliftIhomIso`, factoring strictly through
   the full subcategory `proSpaceFunctors` of accessible left exact functors, and taking opposites
   yields the coherent ∞-functor:
   * `shapeOverSpaces : rTopOverSpaces.{u} ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj proSpaces.{u}`.
4. Precomposing with the coherent section `rTopOverSpacesSection : rTop ⟶ rTopOverSpaces` from
   HTT Proposition 6.3.4.1 yields the **coherent shape functor of ∞-categories**:
   * `coherentShapeFunctor : (rTop.{u} : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj proSpaces.{u}`.
5. Uniqueness up to homotopy:
   * `areHomotopic_coherentShapeFunctor_of_section`: independent of the choice of section.
   * `areHomotopic_of_two_cartesianCylinderLifts` and `areHomotopic_shapeOverSpaces_of_lifts`:
     independent of the choices of coCartesian lift, Cartesian lift, and fiber homotopy inverse.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

local instance : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor

private def liftULiftSubcomplex {B : SSet.{u + 1}} {X : SSet.{u + 2}} (S : B.Subcomplex)
    (f : X ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj B)
    (hf : ∀ d σ, (f.app d σ).down ∈ S.obj d) :
    X ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj (S : SSet.{u + 1}) where
  app d := ↾fun σ ↦ ULift.up ⟨(f.app d σ).down, hf d σ⟩
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply congrArg ULift.up
    apply Subtype.ext
    exact congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality g) σ)

private theorem liftULiftSubcomplex_comp_ι {B : SSet.{u + 1}} {X : SSet.{u + 2}} (S : B.Subcomplex)
    (f : X ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj B)
    (hf : ∀ d σ, (f.app d σ).down ∈ S.obj d) :
    liftULiftSubcomplex S f hf ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map S.ι = f := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro σ
  rfl

private theorem coherentIso_vertex_eq_x₀_or_x₁ (x : SSet.coherentIso.{u} _⦋0⦌) :
    x = SSet.coherentIso.x₀ ∨ x = SSet.coherentIso.x₁ := by
  have hExt (y : SSet.coherentIso.{u} _⦋0⦌) (hxy : x.obj 0 = y.obj 0) : x = y := by
    apply SSet.yonedaEquiv.symm.injective
    apply (SSet.coherentIso.homEquivVertices (Δ[0] : SSet.{u})).injective
    funext v
    have hv : v = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
    subst hv
    have hApp (z : SSet.coherentIso.{u} _⦋0⦌) :
        (SSet.yonedaEquiv.symm z).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z := by
      have hid : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
      rw [hid]
      exact Equiv.apply_symm_apply SSet.yonedaEquiv z
    change ((SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0 =
      ((SSet.yonedaEquiv.symm y).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0
    rw [hApp x, hApp y, hxy]
  rcases h : x.obj 0 with ⟨⟨b⟩⟩
  cases b
  · left; exact hExt SSet.coherentIso.x₀ h
  · right; exact hExt SSet.coherentIso.x₁ h

private theorem areHomotopic_of_comp_ulift_fullSubcategory_ι
    {B : SSet.{u + 1}} [B.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    {X : SSet.{u + 2}}
    (f g : X ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj (fullSubcategory B P : SSet.{u + 1}))
    (h : AreHomotopic
      (f ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (fullSubcategory B P).ι)
      (g ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (fullSubcategory B P).ι)) :
    AreHomotopic f g := by
  have := coherentIso_kanComplex.{u + 2}
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj B).Quasicategory :=
    (quasicategory_ulift_iff B).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (fullSubcategory B P : SSet.{u + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨Hf, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  have hMem (d : SimplexCategoryᵒᵖ) (σ : (X ⊗ SSet.coherentIso.{u + 2}).obj d) :
      (Hf.app d σ).down ∈ (fullSubcategory B P).obj d := by
    intro k
    have hNat := ConcreteCategory.congr_hom (Hf.naturality k.op) σ
    have hDown := (congrArg ULift.down hNat).symm
    change B.map k.op (Hf.app d σ).down =
      (Hf.app (op ⦋0⦌) ((X ⊗ SSet.coherentIso.{u + 2}).map k.op σ)).down at hDown
    let pt := (X ⊗ SSet.coherentIso.{u + 2}).map k.op σ
    rcases coherentIso_vertex_eq_x₀_or_x₁ pt.2 with hx0 | hx1
    · have hApp := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) pt.1)
      have hEq : (Hf.app (op ⦋0⦌) pt).down = (f.app (op ⦋0⦌) pt.1).down.val := by
        have : pt = (lift (𝟙 X) (SSet.const SSet.coherentIso.x₀)).app (op ⦋0⦌) pt.1 :=
          Prod.ext rfl hx0
        rw [this]; exact hApp
      change P (HomotopyCategory.mk (B.map k.op (Hf.app d σ).down))
      rw [hDown, hEq]
      exact (mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) pt.1).down.property
    · have hApp := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) pt.1)
      have hEq : (Hf.app (op ⦋0⦌) pt).down = (g.app (op ⦋0⦌) pt.1).down.val := by
        have : pt = (lift (𝟙 X) (SSet.const SSet.coherentIso.x₁)).app (op ⦋0⦌) pt.1 :=
          Prod.ext rfl hx1
        rw [this]; exact hApp
      change P (HomotopyCategory.mk (B.map k.op (Hf.app d σ).down))
      rw [hDown, hEq]
      exact (mem_fullSubcategory_obj_zero P _).1 (g.app (op ⦋0⦌) pt.1).down.property
  let Hpro := liftULiftSubcomplex (fullSubcategory B P) Hf hMem
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨Hpro, ?_, ?_⟩
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
    apply congrArg ULift.up; apply Subtype.ext
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h0 d) σ)
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ
    apply congrArg ULift.up; apply Subtype.ext
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app h1 d) σ)

private theorem areHomotopic_curry {A B C : SSet.{u}} [C.Quasicategory]
    {f g : A ⊗ B ⟶ C} (h : AreHomotopic f g) : AreHomotopic (curry f) (curry g) := by
  have := coherentIso_kanComplex.{u}
  obtain ⟨H, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  let Hc : B ⊗ SSet.coherentIso.{u} ⟶ (ihom A).obj C :=
    curry ((α_ A B SSet.coherentIso.{u}).inv ≫ H)
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨Hc, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← h0, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp [SSet.comp_const]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_curry, ← h1, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp [SSet.comp_const]

private def coherentIsoOpIso : SSet.coherentIso.{u}.op ≅ SSet.coherentIso.{u} := by
  let lbl : SSet.coherentIso.{u}.op _⦋0⦌ → WalkingIso.{u} := fun v ↦ (SSet.opObjEquiv v).obj 0
  let homMap : SSet.coherentIso.{u}.op ⟶ SSet.coherentIso.{u} :=
    (SSet.coherentIso.homEquivVertices _).symm lbl
  let invMap : SSet.coherentIso.{u} ⟶ SSet.coherentIso.{u}.op :=
    SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u} ≫ SSet.opFunctor.map homMap
  have hhom_label : ∀ v : SSet.coherentIso.{u}.op _⦋0⦌,
      ((homMap.app (op ⦋0⦌)) v).obj 0 = lbl v := fun v ↦
    congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply lbl) v
  have hinv_hom : invMap ≫ homMap = 𝟙 SSet.coherentIso.{u} := by
    apply (SSet.coherentIso.homEquivVertices _).injective
    funext v
    rw [SSet.coherentIso.homEquivVertices_comp_apply]
    change (homMap.app (op ⦋0⦌) (invMap.app (op ⦋0⦌) v)).obj 0 = v.obj 0
    rw [hhom_label]
    have h1 : SSet.opObjEquiv ((SSet.opFunctor.map homMap).app (op ⦋0⦌)
        ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌) v)) =
        homMap.app (op ⦋0⦌) (SSet.opObjEquiv
          ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌) v)) := rfl
    change (SSet.opObjEquiv ((SSet.opFunctor.map homMap).app (op ⦋0⦌)
      ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌) v))).obj 0 =
      v.obj 0
    rw [h1, hhom_label]
    rfl
  have hhom_inv : homMap ≫ invMap = 𝟙 SSet.coherentIso.{u}.op := by
    apply SSet.opEquivalence.{u}.functor.map_injective
    apply (cancel_mono (SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u})).1
    apply (SSet.coherentIso.homEquivVertices _).injective
    funext v
    change ((SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u}).app (op ⦋0⦌)
      ((SSet.opFunctor.map (homMap ≫ invMap)).app (op ⦋0⦌) v)).obj 0 =
      ((SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u}).app (op ⦋0⦌)
        ((SSet.opFunctor.map (𝟙 SSet.coherentIso.{u}.op)).app (op ⦋0⦌) v)).obj 0
    have hL : ((SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u}).app (op ⦋0⦌)
        ((SSet.opFunctor.map (homMap ≫ invMap)).app (op ⦋0⦌) v)).obj 0 =
        ((homMap.app (op ⦋0⦌)) (SSet.opObjEquiv
          ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌)
            (homMap.app (op ⦋0⦌) (SSet.opObjEquiv v))))).obj 0 := rfl
    rw [hL, hhom_label]
    change (homMap.app (op ⦋0⦌) (SSet.opObjEquiv v)).obj 0 = _
    rw [hhom_label]
    rfl
  exact { hom := homMap, inv := invMap, hom_inv_id := hhom_inv, inv_hom_id := hinv_hom }

private theorem leftCylinderEndpoint_zero_whiskerLeft_fst (A J : SSet.{u}) :
    leftCylinderEndpoint 0 (A ⊗ J) ≫ ((Δ[1] : SSet.{u}) ◁ fst A J) =
      fst A J ≫ leftCylinderEndpoint 0 A := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [leftCylinderEndpoint, leftCylinderEndpoint, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_fst, lift_fst, lift_fst, SSet.comp_const]
  · simp [leftCylinderEndpoint]

private theorem lift_const_leftCylinderEndpoint_zero (A J : SSet.{u}) (x : J _⦋0⦌) :
    lift (𝟙 A) (SSet.const x) ≫ leftCylinderEndpoint 0 (A ⊗ J) =
      leftCylinderEndpoint 0 A ≫ ((Δ[1] : SSet.{u}) ◁ lift (𝟙 A) (SSet.const x)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [leftCylinderEndpoint, leftCylinderEndpoint, Category.assoc, Category.assoc,
      lift_fst, SSet.comp_const, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst]
  · simp [leftCylinderEndpoint]

private theorem areHomotopic_op_ulift_fullSubcategory
    {B : SSet.{u + 1}} [B.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    {X : SSet.{u + 2}}
    (f g : X ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj ((fullSubcategory B P : SSet.{u + 1}).op))
    (h : AreHomotopic
      (SSet.opFunctor.map (f ≫ (uliftOpIso.{u + 1, u + 2} (fullSubcategory B P : SSet.{u + 1})).inv) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (fullSubcategory B P : SSet.{u + 1})) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (fullSubcategory B P).ι)
      (SSet.opFunctor.map (g ≫ (uliftOpIso.{u + 1, u + 2} (fullSubcategory B P : SSet.{u + 1})).inv) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (fullSubcategory B P : SSet.{u + 1})) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (fullSubcategory B P).ι)) :
    AreHomotopic f g := by
  let S : SSet.{u + 1} := fullSubcategory B P
  let US : SSet.{u + 2} := (SSet.uliftFunctor.{u + 2, u + 1}).obj S
  have : S.Quasicategory := inferInstanceAs (fullSubcategory B P : SSet.{u + 1}).Quasicategory
  have : US.Quasicategory := (quasicategory_ulift_iff S).2 inferInstance
  have : US.op.Quasicategory := quasicategory_op
  have : US.op.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj S.op).Quasicategory :=
    (quasicategory_ulift_iff S.op).2 quasicategory_op
  let f_op : X.op ⟶ US :=
    SSet.opFunctor.map (f ≫ (uliftOpIso.{u + 1, u + 2} S).inv) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app US
  let g_op : X.op ⟶ US :=
    SSet.opFunctor.map (g ≫ (uliftOpIso.{u + 1, u + 2} S).inv) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app US
  have hOp : AreHomotopic f_op g_op :=
    areHomotopic_of_comp_ulift_fullSubcategory_ι P f_op g_op (by
      simpa only [f_op, g_op, Category.assoc] using h)
  have hOpMap : AreHomotopic (SSet.opFunctor.map (f ≫ (uliftOpIso.{u + 1, u + 2} S).inv))
      (SSet.opFunctor.map (g ≫ (uliftOpIso.{u + 1, u + 2} S).inv)) := by
    have h1 := hOp.comp_right (SSet.opFunctorCompOpFunctorIso.inv.app US)
    dsimp only [f_op, g_op] at h1
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_app] at h1
    change AreHomotopic
      (SSet.opFunctor.map (f ≫ (uliftOpIso.{u + 1, u + 2} S).inv) ≫ 𝟙 _)
      (SSet.opFunctor.map (g ≫ (uliftOpIso.{u + 1, u + 2} S).inv) ≫ 𝟙 _) at h1
    rwa [Category.comp_id, Category.comp_id] at h1
  have hInv : AreHomotopic (f ≫ (uliftOpIso.{u + 1, u + 2} S).inv)
      (g ≫ (uliftOpIso.{u + 1, u + 2} S).inv) :=
    AreHomotopic.of_opFunctor_map hOpMap
  have hEnd := hInv.comp_right (uliftOpIso.{u + 1, u + 2} S).hom
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hEnd

private theorem opFunctor_map_const_coherentIsoOpIso (x : SSet.coherentIso.{u} _⦋0⦌) :
    SSet.opFunctor.map (SSet.const (X := (Δ[0] : SSet.{u})) x) ≫ coherentIsoOpIso.{u}.hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ SSet.const x := by
  apply (SSet.coherentIso.homEquivVertices _).injective
  funext v
  change (coherentIsoOpIso.{u}.hom.app (op ⦋0⦌)
    ((SSet.opFunctor.map (SSet.const x)).app (op ⦋0⦌) v)).obj 0 = x.obj 0
  have hlbl := congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply
    (fun w : SSet.coherentIso.{u}.op _⦋0⦌ ↦ (SSet.opObjEquiv w).obj 0))
    ((SSet.opFunctor.map (SSet.const x)).app (op ⦋0⦌) v)
  exact hlbl

private theorem castDomCod_pushforward {X X' Y Y' : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (hX : X = X') (hY : Y = Y') :
    (hY ▸ (hX ▸ p) : GeometricMorphism.{u, u + 1} X' Y').pushforward =
      eqToHom hX.symm ≫ p.pushforward ≫ eqToHom hY := by
  subst hX; subst hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem eqToIso_pullback_fst {E B : SSet.{u}} (π : E ⟶ B)
    {p q : (Δ[0] : SSet.{u}) ⟶ B} (hpq : p = q) :
    (eqToIso (congrArg (fun r : (Δ[0] : SSet.{u}) ⟶ B ↦ pullback π r) hpq)).hom ≫
      pullback.fst π q = pullback.fst π p := by
  subst hpq
  simp

/-! ### Parameter space and base cylinder -/

/-- The lifted ∞-category of spaces in `SSet.{u + 2}`. -/
abbrev spacesLifted : SSet.{u + 2} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}

instance quasicategory_spacesLifted : spacesLifted.{u}.Quasicategory :=
  (quasicategory_ulift_iff spaces.{u}).2 (quasicategory_of_isInfinityTopos isInfinityTopos_spaces)

/-- The lifted ∞-category of pro-spaces in `SSet.{u + 2}`. -/
abbrev proSpacesLifted : SSet.{u + 2} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).obj proSpaces.{u}

instance quasicategory_proSpacesLifted : proSpacesLifted.{u}.Quasicategory :=
  (quasicategory_ulift_iff proSpaces.{u}).2 quasicategory_proSpaces

/-- The parameter simplicial set `𝒮↑ × (RTop_{/𝒮})ᵒᵖ`. -/
abbrev shapeParam : SSet.{u + 2} :=
  spacesLifted.{u} ⊗ (rTopOverSpaces.{u} : SSet.{u + 2}).op

/-- The base cylinder `Δ¹ × (𝒮↑ × (RTop_{/𝒮})ᵒᵖ) ⟶ RTopᵒᵖ` ignoring the `𝒮↑` factor. -/
@[expose] def shapeBaseCylinder :
    (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} ⟶ (rTop.{u} : SSet.{u + 2}).op :=
  ((Δ[1] : SSet.{u + 2}) ◁ snd spacesLifted.{u} rTopOverSpaces.{u}.op) ≫
    rTopOverSpacesOpCylinder.{u}

theorem leftCylinderEndpoint_zero_shapeBaseCylinder :
    leftCylinderEndpoint 0 shapeParam.{u} ≫ shapeBaseCylinder.{u} =
      SSet.const spacesRTopOpVertex.{u} := by
  unfold shapeBaseCylinder
  have h : leftCylinderEndpoint 0 shapeParam.{u} ≫
      ((Δ[1] : SSet.{u + 2}) ◁ snd spacesLifted.{u} rTopOverSpaces.{u}.op) =
      snd spacesLifted.{u} rTopOverSpaces.{u}.op ≫ leftCylinderEndpoint 0 rTopOverSpaces.{u}.op := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
  rw [← Category.assoc, h, Category.assoc, leftCylinderEndpoint_zero_rTopOverSpacesOpCylinder,
    SSet.comp_const]

theorem leftCylinderEndpoint_one_shapeBaseCylinder :
    leftCylinderEndpoint 1 shapeParam.{u} ≫ shapeBaseCylinder.{u} =
      snd spacesLifted.{u} rTopOverSpaces.{u}.op ≫ SSet.opFunctor.map rTopOverSpacesProjection.{u} := by
  unfold shapeBaseCylinder
  have h : leftCylinderEndpoint 1 shapeParam.{u} ≫
      ((Δ[1] : SSet.{u + 2}) ◁ snd spacesLifted.{u} rTopOverSpaces.{u}.op) =
      snd spacesLifted.{u} rTopOverSpaces.{u}.op ≫ leftCylinderEndpoint 1 rTopOverSpaces.{u}.op := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
  rw [← Category.assoc, h, Category.assoc, leftCylinderEndpoint_one_rTopOverSpacesOpCylinder]

/-! ### Marked-anodyne lifting and uniqueness for Cartesian and coCartesian cylinders -/

set_option backward.isDefEq.respectTransparency false in
/-- General Cartesian cylinder lift: given a Cartesian fibration `p : E ⟶ B`, a base cylinder
`h : Δ¹ × A ⟶ B`, and a map `s₁ : A ⟶ E` matching `h` at `1 ∈ Δ¹`, there exists a lift
`L : Δ¹ × A ⟶ E` over `h` matching `s₁` at `1` whose every `Δ¹`-edge is `p`-Cartesian. -/
theorem exists_cartesianCylinderLift {E B A : SSet.{u}} {p : E ⟶ B} (hp : IsCartesianFibration p)
    (h : (Δ[1] : SSet.{u}) ⊗ A ⟶ B) (s₁ : A ⟶ E)
    (hs₁ : s₁ ≫ p = leftCylinderEndpoint 1 A ≫ h) :
    ∃ L : (Δ[1] : SSet.{u}) ⊗ A ⟶ E,
      L ≫ p = h ∧
      leftCylinderEndpoint 1 A ≫ L = s₁ ∧
      ∀ a : A _⦋0⦌, IsCartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ L) := by
  let M := MarkedSSet.natural p hp
  let pM : M ⟶ MarkedSSet.sharp.obj B := (MarkedSSet.sharpHomEquiv M B).symm p
  have hr : MarkedSSet.markedAnodyne.rlp pM :=
    (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural M p).2 ⟨hp, rfl⟩
  let j : MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ⊗ MarkedSSet.flat.obj A ⟶
      MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj A :=
    MarkedSSet.markedFinalVertex.{u} 1 ▷ MarkedSSet.flat.obj A
  have hj : MarkedSSet.markedAnodyne j :=
    MarkedSSet.markedAnodyne_whiskerRight (MarkedSSet.markedAnodyne_markedFinalVertex 1) _
  have : HasLiftingProperty j pM := hr j hj
  let t : MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ⊗ MarkedSSet.flat.obj A ⟶ M :=
    (MarkedSSet.flatTensorIso Δ[0] A).inv ≫
      (MarkedSSet.flatHomEquiv _ _).symm (snd Δ[0] A ≫ s₁)
  let b : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj A ⟶
      MarkedSSet.sharp.obj B :=
    (MarkedSSet.sharpHomEquiv _ _).symm h
  have hEnd : (MarkedSSet.markedFinalVertex.{u} 1).hom ▷ A =
      snd (Δ[0] : SSet.{u}) A ≫ leftCylinderEndpoint 1 A := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, MarkedSSet.markedFinalVertex, SSet.comp_const]
      rfl
    · simp [leftCylinderEndpoint]
  have sq : CommSq t j pM b := ⟨by
    apply MarkedSSet.hom_ext
    change (snd Δ[0] A ≫ s₁) ≫ p = ((MarkedSSet.markedFinalVertex.{u} 1).hom ▷ A) ≫ h
    rw [Category.assoc, hs₁, ← Category.assoc, hEnd]⟩
  let L := sq.lift
  refine ⟨L.hom, congrArg MarkedSSet.Hom.hom sq.fac_right, ?_, ?_⟩
  · have hLeft := congrArg MarkedSSet.Hom.hom sq.fac_left
    change ((MarkedSSet.markedFinalVertex.{u} 1).hom ▷ A) ≫ L.hom = snd Δ[0] A ≫ s₁ at hLeft
    rw [hEnd, Category.assoc] at hLeft
    have hPre := congrArg (lift (stdSimplex.isTerminalObj₀.from A) (𝟙 A) ≫ ·) hLeft
    simpa only [← Category.assoc, lift_snd, Category.id_comp] using hPre
  · intro a
    let edgeMap : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⟶
        MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj A :=
      lift (𝟙 (MarkedSSet.sharp.obj Δ[1]))
        ⟨SSet.const a, fun {e} _ ↦ ⟨a, by simp [SSet.comp_const]⟩⟩
    have hMark : (edgeMap ≫ L).hom ∈ M.marked :=
      (edgeMap ≫ L).map_mem (show (𝟙 (Δ[1] : SSet.{u})) ∈ (MarkedSSet.sharp.obj Δ[1]).marked from
        trivial)
    simpa [M, MarkedSSet.natural, edgeMap] using hMark

set_option backward.isDefEq.respectTransparency false in
/-- **Uniqueness up to coherent homotopy of Cartesian cylinder lifts.** Given two Cartesian
cylinder lifts `L₁, L₂ : Δ¹ × A ⟶ E` over `h : Δ¹ × A ⟶ B` whose `t = 1` faces are connected by a
`coherentIso`-homotopy `K : A × J ⟶ E` over `leftCylinderEndpoint 1 A ≫ h`, there exists a
`coherentIso`-homotopy `H : Δ¹ × (A × J) ⟶ E` over `h` connecting `L₁` and `L₂` whose `t = 1` face
is `K`. -/
theorem exists_coherentHomotopy_of_two_cartesianCylinderLifts
    {E B A : SSet.{u}} {p : E ⟶ B} (hp : IsCartesianFibration p)
    (h : (Δ[1] : SSet.{u}) ⊗ A ⟶ B)
    (L₁ L₂ : (Δ[1] : SSet.{u}) ⊗ A ⟶ E)
    (hL₁ : L₁ ≫ p = h) (hL₂ : L₂ ≫ p = h)
    (hCart₁ : ∀ a : A _⦋0⦌, IsCartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ L₁))
    (hCart₂ : ∀ a : A _⦋0⦌, IsCartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ L₂))
    (K : A ⊗ SSet.coherentIso.{u} ⟶ E)
    (hK_proj : K ≫ p = fst A SSet.coherentIso.{u} ≫ leftCylinderEndpoint 1 A ≫ h)
    (hK₀ : lift (𝟙 A) (SSet.const SSet.coherentIso.x₀) ≫ K = leftCylinderEndpoint 1 A ≫ L₁)
    (hK₁ : lift (𝟙 A) (SSet.const SSet.coherentIso.x₁) ≫ K = leftCylinderEndpoint 1 A ≫ L₂) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ (A ⊗ SSet.coherentIso.{u}) ⟶ E,
      H ≫ p = ((Δ[1] : SSet.{u}) ◁ fst A SSet.coherentIso.{u}) ≫ h ∧
      ((Δ[1] : SSet.{u}) ◁ lift (𝟙 A) (SSet.const SSet.coherentIso.x₀)) ≫ H = L₁ ∧
      ((Δ[1] : SSet.{u}) ◁ lift (𝟙 A) (SSet.const SSet.coherentIso.x₁)) ≫ H = L₂ ∧
      leftCylinderEndpoint 1 (A ⊗ SSet.coherentIso.{u}) ≫ H = K := by
  let J := SSet.coherentIso.{u}
  let M := MarkedSSet.natural p hp
  let pM : M ⟶ MarkedSSet.sharp.obj B := (MarkedSSet.sharpHomEquiv M B).symm p
  have hr : MarkedSSet.markedAnodyne.rlp pM :=
    (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural M p).2 ⟨hp, rfl⟩
  let i₀ : A ⟶ A ⊗ J := lift (𝟙 A) (SSet.const SSet.coherentIso.x₀)
  let i₁ : A ⟶ A ⊗ J := lift (𝟙 A) (SSet.const SSet.coherentIso.x₁)
  let i : A ⨿ A ⟶ A ⊗ J := coprod.desc i₀ i₁
  have hi : Mono i := mono_coprod_desc_const_endpoints A J coherentIso_x₀_ne_x₁
  let f : MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ⟶ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) :=
    MarkedSSet.markedFinalVertex.{u} 1
  let g : MarkedSSet.flat.obj (A ⨿ A) ⟶ MarkedSSet.flat.obj (A ⊗ J) := MarkedSSet.flat.map i
  have hf : MarkedSSet.markedAnodyne f := MarkedSSet.markedAnodyne_markedFinalVertex 1
  have hg : MarkedSSet.cofibrations g := (MarkedSSet.cofibrations_iff g).2 hi
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) f g
  have hpo : MarkedSSet.markedAnodyne po.ι := MarkedSSet.markedAnodyne_pushoutObjObj_ι hf hg po
  have : HasLiftingProperty po.ι pM := hr po.ι hpo
  have hEnd (Z : SSet.{u}) : f.hom ▷ Z = snd (Δ[0] : SSet.{u}) Z ≫ leftCylinderEndpoint 1 Z := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [f, leftCylinderEndpoint, MarkedSSet.markedFinalVertex, SSet.comp_const]; rfl
    · simp [leftCylinderEndpoint]
  let mkMarkedLift (L : (Δ[1] : SSet.{u}) ⊗ A ⟶ E)
      (hC : ∀ a : A _⦋0⦌, IsCartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ L)) :
      MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj A ⟶ M :=
    ⟨L, fun {e} he ↦ by
      obtain ⟨-, a, ha⟩ := he
      have he_eq : e = (e ≫ fst Δ[1] A) ≫ lift (𝟙 Δ[1]) (SSet.const a) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [ha.symm, SSet.comp_const]
      rw [he_eq, Category.assoc]
      let e0 : (Δ[1] : SSet.{u}) ⟶ Δ[1] := e ≫ fst Δ[1] A
      have hCase : e0 = 𝟙 Δ[1] ∨ ∃ k : Fin 2, e0 = SSet.const (stdSimplex.obj₀Equiv.symm k) := by
        let α := stdSimplex.objEquiv (SSet.yonedaEquiv e0)
        have h01 : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
        have hFin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
          rcases x with ⟨n, hn⟩; rcases n with _ | _ | n
          · left; rfl
          · right; rfl
          · omega
        rcases hFin2 (α.toOrderHom 0) with h0 | h0 <;>
        rcases hFin2 (α.toOrderHom 1) with h1 | h1
        · right; refine ⟨0, ?_⟩
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext j; fin_cases j <;> simp [α, h0, h1] <;> rfl
        · left
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext j; fin_cases j <;> simp [α, h0, h1]
        · exact absurd (h0 ▸ h1 ▸ h01) (by decide)
        · right; refine ⟨1, ?_⟩
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          ext j; fin_cases j <;> simp [α, h0, h1] <;> rfl
      change e0 ≫ lift (𝟙 Δ[1]) (SSet.const a) ≫ L ∈ M.marked
      rcases hCase with hId | ⟨k, hk⟩
      · rw [hId, Category.id_comp]
        exact hC a
      · rw [hk, SSet.const_comp]
        exact M.const_mem _⟩
  let mL₁ := mkMarkedLift L₁ hCart₁
  let mL₂ := mkMarkedLift L₂ hCart₂
  let hColimCop : IsColimit (BinaryCofan.mk
      (MarkedSSet.flat.map (coprod.inl : A ⟶ A ⨿ A))
      (MarkedSSet.flat.map (coprod.inr : A ⟶ A ⨿ A))) :=
    (isColimitMapCoconeBinaryCofanEquiv MarkedSSet.flat _ _).1
      (isColimitOfPreserves MarkedSSet.flat (coprodIsCoprod A A))
  let hColimDist : IsColimit (BinaryCofan.mk
      (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ◁ MarkedSSet.flat.map (coprod.inl : A ⟶ A ⨿ A))
      (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ◁ MarkedSSet.flat.map (coprod.inr : A ⟶ A ⨿ A))) :=
    (isColimitMapCoconeBinaryCofanEquiv (tensorLeft (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}))) _ _).1
      (isColimitOfPreserves (tensorLeft (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}))) hColimCop)
  let leftColim : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj (A ⨿ A) ⟶ M :=
    hColimDist.desc (BinaryCofan.mk mL₁ mL₂)
  have hLeftColim_inl : (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ◁ MarkedSSet.flat.map coprod.inl) ≫
      leftColim = mL₁ :=
    hColimDist.fac (BinaryCofan.mk mL₁ mL₂) ⟨WalkingPair.left⟩
  have hLeftColim_inr : (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ◁ MarkedSSet.flat.map coprod.inr) ≫
      leftColim = mL₂ :=
    hColimDist.fac (BinaryCofan.mk mL₁ mL₂) ⟨WalkingPair.right⟩
  have hLeftColim_inl_hom : ((Δ[1] : SSet.{u}) ◁ (coprod.inl : A ⟶ A ⨿ A)) ≫ leftColim.hom = L₁ := by
    have h := congrArg MarkedSSet.forget.map hLeftColim_inl
    rw [MarkedSSet.forget.map_comp] at h
    have hW : MarkedSSet.forget.map
        (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ◁ MarkedSSet.flat.map (coprod.inl : A ⟶ A ⨿ A)) =
        (Δ[1] : SSet.{u}) ◁ (coprod.inl : A ⟶ A ⨿ A) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    have hF : MarkedSSet.forget.map leftColim = leftColim.hom := rfl
    have hM : MarkedSSet.forget.map mL₁ = mL₁.hom := rfl
    rw [hW, hF, hM] at h
    dsimp only [mL₁, mkMarkedLift] at h
    exact h
  have hLeftColim_inr_hom : ((Δ[1] : SSet.{u}) ◁ (coprod.inr : A ⟶ A ⨿ A)) ≫ leftColim.hom = L₂ := by
    have h := congrArg MarkedSSet.forget.map hLeftColim_inr
    rw [MarkedSSet.forget.map_comp] at h
    have hW : MarkedSSet.forget.map
        (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ◁ MarkedSSet.flat.map (coprod.inr : A ⟶ A ⨿ A)) =
        (Δ[1] : SSet.{u}) ◁ (coprod.inr : A ⟶ A ⨿ A) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    have hF : MarkedSSet.forget.map leftColim = leftColim.hom := rfl
    have hM : MarkedSSet.forget.map mL₂ = mL₂.hom := rfl
    rw [hW, hF, hM] at h
    dsimp only [mL₂, mkMarkedLift] at h
    exact h
  let topK : MarkedSSet.flat.obj (Δ[0] : SSet.{u}) ⊗ MarkedSSet.flat.obj (A ⊗ J) ⟶ M :=
    (MarkedSSet.flatTensorIso Δ[0] (A ⊗ J)).inv ≫
      (MarkedSSet.flatHomEquiv _ _).symm (snd Δ[0] (A ⊗ J) ≫ K)
  have hCompat : (f ▷ MarkedSSet.flat.obj (A ⨿ A)) ≫ leftColim =
      (MarkedSSet.flat.obj Δ[0] ◁ g) ≫ topK := by
    apply MarkedSSet.hom_ext
    have hDistSSet : IsColimit (BinaryCofan.mk
        ((Δ[0] : SSet.{u}) ◁ (coprod.inl : A ⟶ A ⨿ A))
        ((Δ[0] : SSet.{u}) ◁ (coprod.inr : A ⟶ A ⨿ A))) :=
      (isColimitMapCoconeBinaryCofanEquiv (tensorLeft (Δ[0] : SSet.{u})) _ _).1
        (isColimitOfPreserves (tensorLeft (Δ[0] : SSet.{u})) (coprodIsCoprod A A))
    apply BinaryCofan.IsColimit.hom_ext hDistSSet
    · have hcomm : ((Δ[0] : SSet.{u}) ◁ (coprod.inl : A ⟶ A ⨿ A)) ≫ (f.hom ▷ (A ⨿ A)) =
          (f.hom ▷ A) ≫ ((Δ[1] : SSet.{u}) ◁ coprod.inl) := by
        rw [← MonoidalCategory.whisker_exchange]
      change ((Δ[0] : SSet.{u}) ◁ coprod.inl) ≫ (f.hom ▷ (A ⨿ A)) ≫ leftColim.hom =
        ((Δ[0] : SSet.{u}) ◁ coprod.inl) ≫ ((Δ[0] : SSet.{u}) ◁ i) ≫ snd Δ[0] (A ⊗ J) ≫ K
      rw [← Category.assoc, hcomm, Category.assoc, hLeftColim_inl_hom, hEnd A, Category.assoc]
      change snd Δ[0] A ≫ leftCylinderEndpoint 1 A ≫ L₁ = _
      rw [← hK₀, ← Category.assoc ((Δ[0] : SSet.{u}) ◁ coprod.inl),
        ← MonoidalCategory.whiskerLeft_comp, coprod.inl_desc, whiskerLeft_snd_assoc]
    · have hcomm : ((Δ[0] : SSet.{u}) ◁ (coprod.inr : A ⟶ A ⨿ A)) ≫ (f.hom ▷ (A ⨿ A)) =
          (f.hom ▷ A) ≫ ((Δ[1] : SSet.{u}) ◁ coprod.inr) := by
        rw [← MonoidalCategory.whisker_exchange]
      change ((Δ[0] : SSet.{u}) ◁ coprod.inr) ≫ (f.hom ▷ (A ⨿ A)) ≫ leftColim.hom =
        ((Δ[0] : SSet.{u}) ◁ coprod.inr) ≫ ((Δ[0] : SSet.{u}) ◁ i) ≫ snd Δ[0] (A ⊗ J) ≫ K
      rw [← Category.assoc, hcomm, Category.assoc, hLeftColim_inr_hom, hEnd A, Category.assoc]
      change snd Δ[0] A ≫ leftCylinderEndpoint 1 A ≫ L₂ = _
      rw [← hK₁, ← Category.assoc ((Δ[0] : SSet.{u}) ◁ coprod.inr),
        ← MonoidalCategory.whiskerLeft_comp, coprod.inr_desc, whiskerLeft_snd_assoc]
  let topDesc : po.pt ⟶ M := po.isPushout.desc leftColim topK hCompat
  let baseH : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ MarkedSSet.flat.obj (A ⊗ J) ⟶
      MarkedSSet.sharp.obj B :=
    (MarkedSSet.sharpHomEquiv _ _).symm (((Δ[1] : SSet.{u}) ◁ fst A J) ≫ h)
  have sq : CommSq topDesc po.ι pM baseH := ⟨by
    apply po.isPushout.hom_ext
    · rw [po.isPushout.inl_desc_assoc, po.inl_ι_assoc]
      apply MarkedSSet.hom_ext
      have hDistSSet : IsColimit (BinaryCofan.mk
          ((Δ[1] : SSet.{u}) ◁ (coprod.inl : A ⟶ A ⨿ A))
          ((Δ[1] : SSet.{u}) ◁ (coprod.inr : A ⟶ A ⨿ A))) :=
        (isColimitMapCoconeBinaryCofanEquiv (tensorLeft (Δ[1] : SSet.{u})) _ _).1
          (isColimitOfPreserves (tensorLeft (Δ[1] : SSet.{u})) (coprodIsCoprod A A))
      apply BinaryCofan.IsColimit.hom_ext hDistSSet
      · change ((Δ[1] : SSet.{u}) ◁ coprod.inl) ≫ leftColim.hom ≫ p =
          ((Δ[1] : SSet.{u}) ◁ coprod.inl) ≫ ((Δ[1] : SSet.{u}) ◁ i) ≫
            ((Δ[1] : SSet.{u}) ◁ fst A J) ≫ h
        rw [← Category.assoc, hLeftColim_inl_hom, hL₁, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, coprod.inl_desc, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, lift_fst, whiskerLeft_id, Category.id_comp]
      · change ((Δ[1] : SSet.{u}) ◁ coprod.inr) ≫ leftColim.hom ≫ p =
          ((Δ[1] : SSet.{u}) ◁ coprod.inr) ≫ ((Δ[1] : SSet.{u}) ◁ i) ≫
            ((Δ[1] : SSet.{u}) ◁ fst A J) ≫ h
        rw [← Category.assoc, hLeftColim_inr_hom, hL₂, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, coprod.inr_desc, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, lift_fst, whiskerLeft_id, Category.id_comp]
    · rw [po.isPushout.inr_desc_assoc, po.inr_ι_assoc]
      apply MarkedSSet.hom_ext
      change (snd Δ[0] (A ⊗ J) ≫ K) ≫ p = (f.hom ▷ (A ⊗ J)) ≫ ((Δ[1] : SSet.{u}) ◁ fst A J) ≫ h
      rw [Category.assoc, hK_proj, hEnd (A ⊗ J), Category.assoc]
      have hEP : leftCylinderEndpoint 1 (A ⊗ J) ≫ ((Δ[1] : SSet.{u}) ◁ fst A J) =
          fst A J ≫ leftCylinderEndpoint 1 A := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
      refine congrArg (snd Δ[0] (A ⊗ J) ≫ ·) ?_
      rw [← Category.assoc (leftCylinderEndpoint 1 (A ⊗ J)), hEP, Category.assoc]⟩
  let H := sq.lift
  refine ⟨H.hom, congrArg MarkedSSet.Hom.hom sq.fac_right, ?_, ?_, ?_⟩
  · have hInlM : (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ◁ g) ≫ H = leftColim := by
      have h0 := congrArg (po.inl ≫ ·) sq.fac_left
      rwa [← Category.assoc, po.inl_ι, po.isPushout.inl_desc] at h0
    have hInl : ((Δ[1] : SSet.{u}) ◁ i) ≫ H.hom = leftColim.hom := by
      have h := congrArg MarkedSSet.forget.map hInlM
      rw [MarkedSSet.forget.map_comp] at h
      exact h
    have h0 := congrArg (((Δ[1] : SSet.{u}) ◁ (coprod.inl : A ⟶ A ⨿ A)) ≫ ·) hInl
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, coprod.inl_desc] at h0
    exact h0.trans hLeftColim_inl_hom
  · have hInlM : (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ◁ g) ≫ H = leftColim := by
      have h0 := congrArg (po.inl ≫ ·) sq.fac_left
      rwa [← Category.assoc, po.inl_ι, po.isPushout.inl_desc] at h0
    have hInl : ((Δ[1] : SSet.{u}) ◁ i) ≫ H.hom = leftColim.hom := by
      have h := congrArg MarkedSSet.forget.map hInlM
      rw [MarkedSSet.forget.map_comp] at h
      exact h
    have h1 := congrArg (((Δ[1] : SSet.{u}) ◁ (coprod.inr : A ⟶ A ⨿ A)) ≫ ·) hInl
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, coprod.inr_desc] at h1
    exact h1.trans hLeftColim_inr_hom
  · have hInrM : (f ▷ MarkedSSet.flat.obj (A ⊗ J)) ≫ H = topK := by
      have h0 := congrArg (po.inr ≫ ·) sq.fac_left
      rwa [← Category.assoc, po.inr_ι, po.isPushout.inr_desc] at h0
    have hInr : (f.hom ▷ (A ⊗ J)) ≫ H.hom = snd Δ[0] (A ⊗ J) ≫ K := by
      have h := congrArg MarkedSSet.forget.map hInrM
      rw [MarkedSSet.forget.map_comp] at h
      exact h
    rw [hEnd (A ⊗ J), Category.assoc] at hInr
    have hPre := congrArg (lift (stdSimplex.isTerminalObj₀.from (A ⊗ J)) (𝟙 (A ⊗ J)) ≫ ·) hInr
    simpa only [← Category.assoc, lift_snd, Category.id_comp] using hPre

private def opCylinderIso (A : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ A.op ≅ ((Δ[1] : SSet.{u}) ⊗ A).op :=
  tensorIso (stdSimplex.opIso ⦋1⦌).symm (Iso.refl A.op) ≪≫
    (prodComparisonIso SSet.opFunctor Δ[1] A).symm

private theorem opCylinderIso_hom_prodComparison (A : SSet.{u}) :
    (opCylinderIso A).hom ≫ (prodComparisonIso SSet.opFunctor Δ[1] A).hom =
      (stdSimplex.opIso ⦋1⦌).inv ⊗ₘ 𝟙 A.op := by
  dsimp only [opCylinderIso]
  rw [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id,
    tensorIso_hom, Iso.symm_hom, Iso.refl_hom]

private theorem leftCylinderEndpoint_one_opCylinderIso_hom (A : SSet.{u}) :
    leftCylinderEndpoint 1 A.op ≫ (opCylinderIso A).hom =
      SSet.opFunctor.map (leftCylinderEndpoint 0 A) := by
  apply (cancel_mono (prodComparisonIso SSet.opFunctor Δ[1] A).hom).1
  rw [Category.assoc, opCylinderIso_hom_prodComparison]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_fst]
    rw [← Category.assoc, leftCylinderEndpoint, lift_fst, ← SSet.opFunctor.map_comp,
      leftCylinderEndpoint, lift_fst]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply stdSimplex.ext
    intro i
    rfl
  · simp only [Category.assoc, tensorHom_snd, Category.comp_id, prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_snd]
    rw [← SSet.opFunctor.map_comp, leftCylinderEndpoint, leftCylinderEndpoint, lift_snd, lift_snd,
      SSet.opFunctor.map_id]

private theorem leftCylinderEndpoint_zero_opCylinderIso_hom (A : SSet.{u}) :
    leftCylinderEndpoint 0 A.op ≫ (opCylinderIso A).hom =
      SSet.opFunctor.map (leftCylinderEndpoint 1 A) := by
  apply (cancel_mono (prodComparisonIso SSet.opFunctor Δ[1] A).hom).1
  rw [Category.assoc, opCylinderIso_hom_prodComparison]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_fst]
    rw [← Category.assoc, leftCylinderEndpoint, lift_fst, ← SSet.opFunctor.map_comp,
      leftCylinderEndpoint, lift_fst]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply stdSimplex.ext
    intro i
    rfl
  · simp only [Category.assoc, tensorHom_snd, Category.comp_id, prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_snd]
    rw [← SSet.opFunctor.map_comp, leftCylinderEndpoint, leftCylinderEndpoint, lift_snd, lift_snd,
      SSet.opFunctor.map_id]

/-- General coCartesian cylinder lift, obtained by applying `exists_cartesianCylinderLift` to the
opposite Cartesian fibration. -/
theorem exists_cocartesianCylinderLift {E B A : SSet.{u}} {p : E ⟶ B}
    (hp : IsCocartesianFibration p) (h : (Δ[1] : SSet.{u}) ⊗ A ⟶ B) (s₀ : A ⟶ E)
    (hs₀ : s₀ ≫ p = leftCylinderEndpoint 0 A ≫ h) :
    ∃ L : (Δ[1] : SSet.{u}) ⊗ A ⟶ E,
      L ≫ p = h ∧
      leftCylinderEndpoint 0 A ≫ L = s₀ ∧
      ∀ a : A _⦋0⦌, IsCocartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ L) := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := hp
  let hOp : (Δ[1] : SSet.{u}) ⊗ A.op ⟶ B.op := (opCylinderIso A).hom ≫ SSet.opFunctor.map h
  have hsOp : SSet.opFunctor.map s₀ ≫ SSet.opFunctor.map p = leftCylinderEndpoint 1 A.op ≫ hOp := by
    rw [← SSet.opFunctor.map_comp, hs₀, SSet.opFunctor.map_comp, ← Category.assoc,
      leftCylinderEndpoint_one_opCylinderIso_hom]
  obtain ⟨LOp, hProj, hEnd1, hCart⟩ := exists_cartesianCylinderLift hpOp hOp (SSet.opFunctor.map s₀) hsOp
  let ff := SSet.opEquivalence.{u}.fullyFaithfulFunctor
  let L : (Δ[1] : SSet.{u}) ⊗ A ⟶ E := ff.preimage ((opCylinderIso A).inv ≫ LOp)
  have hLMap : SSet.opFunctor.map L = (opCylinderIso A).inv ≫ LOp := ff.map_preimage _
  refine ⟨L, ?_, ?_, ?_⟩
  · apply ff.map_injective
    change SSet.opFunctor.map (L ≫ p) = SSet.opFunctor.map h
    rw [SSet.opFunctor.map_comp, hLMap, Category.assoc, hProj]
    simp [hOp]
  · apply ff.map_injective
    change SSet.opFunctor.map (leftCylinderEndpoint 0 A ≫ L) = SSet.opFunctor.map s₀
    rw [SSet.opFunctor.map_comp, hLMap, ← leftCylinderEndpoint_one_opCylinderIso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, hEnd1]
  · intro a
    rw [isCocartesianEdge_iff_shared,
      LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op]
    have hEdge : opEdgeMap (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ L) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (opObjEquiv.symm a)) ≫ LOp := by
      unfold opEdgeMap
      rw [SSet.opFunctor.map_comp, hLMap, ← Category.assoc, ← Category.assoc]
      congr 1
      apply (cancel_mono (opCylinderIso A).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      apply (cancel_mono (prodComparisonIso SSet.opFunctor Δ[1] A).hom).1
      rw [Category.assoc (lift _ _), opCylinderIso_hom_prodComparison]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, prodComparisonIso_hom,
          CartesianMonoidalCategory.prodComparison_fst]
        rw [← SSet.opFunctor.map_comp, lift_fst, SSet.opFunctor.map_id, Category.comp_id,
          lift_fst_assoc, Category.id_comp]
      · simp only [Category.assoc, tensorHom_snd, Category.comp_id, prodComparisonIso_hom,
          CartesianMonoidalCategory.prodComparison_snd]
        rw [← SSet.opFunctor.map_comp, lift_snd, lift_snd]
        apply SSet.hom_ext
        rintro ⟨⟨n⟩⟩
        apply ConcreteCategory.hom_ext
        intro x
        rfl
    rw [hEdge]
    exact (isCartesianEdge_iff_shared _ _).1 (hCart (opObjEquiv.symm a))

/-! ### Step 1 & Step 2: Coherent coCartesian lift `q^*` and Cartesian lift `q_* q^*` -/

private theorem shapeCocartesianStart_over :
    (fst spacesLifted.{u} rTopOverSpaces.{u}.op ≫
        rTopSpacesFiberComparison.{u} ≫
        pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u}) ≫
      rTopUniversalProjection.{u} =
    leftCylinderEndpoint 0 shapeParam.{u} ≫ shapeBaseCylinder.{u} := by
  rw [leftCylinderEndpoint_zero_shapeBaseCylinder, Category.assoc, Category.assoc,
    pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]

private theorem exists_shapeCocartesianLift :
    ∃ L : (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} ⟶ rTopUniversalFibration.{u},
      L ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u} ∧
      leftCylinderEndpoint 0 shapeParam.{u} ≫ L =
        fst spacesLifted.{u} rTopOverSpaces.{u}.op ≫
          rTopSpacesFiberComparison.{u} ≫
          pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u} ∧
      ∀ a : shapeParam.{u} _⦋0⦌,
        IsCocartesianEdge rTopUniversalProjection.{u}
          (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ L) :=
  exists_cocartesianCylinderLift isCocartesianFibration_rTopUniversalProjection.{u}
    shapeBaseCylinder.{u} _ shapeCocartesianStart_over.{u}

/-- The coherent coCartesian lift `Δ¹ × 𝒮↑ × (RTop_{/𝒮})ᵒᵖ ⟶ rTopUniversalFibration` encoding
`(K, q) ↦ q^*(K)`. -/
def shapeCocartesianLift :
    (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} ⟶ rTopUniversalFibration.{u} :=
  exists_shapeCocartesianLift.choose

theorem shapeCocartesianLift_proj :
    shapeCocartesianLift.{u} ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u} :=
  exists_shapeCocartesianLift.choose_spec.1

theorem leftCylinderEndpoint_zero_shapeCocartesianLift :
    leftCylinderEndpoint 0 shapeParam.{u} ≫ shapeCocartesianLift.{u} =
      fst spacesLifted.{u} rTopOverSpaces.{u}.op ≫
        rTopSpacesFiberComparison.{u} ≫
        pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u} :=
  exists_shapeCocartesianLift.choose_spec.2.1

theorem isCocartesianEdge_shapeCocartesianLift (a : shapeParam.{u} _⦋0⦌) :
    IsCocartesianEdge rTopUniversalProjection.{u}
      (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ shapeCocartesianLift.{u}) :=
  exists_shapeCocartesianLift.choose_spec.2.2 a

private theorem exists_shapeCartesianLift :
    ∃ R : (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} ⟶ rTopUniversalFibration.{u},
      R ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u} ∧
      leftCylinderEndpoint 1 shapeParam.{u} ≫ R =
        leftCylinderEndpoint 1 shapeParam.{u} ≫ shapeCocartesianLift.{u} ∧
      ∀ a : shapeParam.{u} _⦋0⦌,
        IsCartesianEdge rTopUniversalProjection.{u}
          (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ R) :=
  exists_cartesianCylinderLift isCartesianFibration_rTopUniversalProjection.{u}
    shapeBaseCylinder.{u} (leftCylinderEndpoint 1 shapeParam.{u} ≫ shapeCocartesianLift.{u})
    (by rw [Category.assoc, shapeCocartesianLift_proj])

/-- The coherent Cartesian lift `Δ¹ × 𝒮↑ × (RTop_{/𝒮})ᵒᵖ ⟶ rTopUniversalFibration` pulling
`q^*(K)` back along `q_*` to `q_* q^*(K)`. -/
def shapeCartesianLift :
    (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} ⟶ rTopUniversalFibration.{u} :=
  exists_shapeCartesianLift.choose

theorem shapeCartesianLift_proj :
    shapeCartesianLift.{u} ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u} :=
  exists_shapeCartesianLift.choose_spec.1

theorem leftCylinderEndpoint_one_shapeCartesianLift :
    leftCylinderEndpoint 1 shapeParam.{u} ≫ shapeCartesianLift.{u} =
      leftCylinderEndpoint 1 shapeParam.{u} ≫ shapeCocartesianLift.{u} :=
  exists_shapeCartesianLift.choose_spec.2.1

theorem isCartesianEdge_shapeCartesianLift (a : shapeParam.{u} _⦋0⦌) :
    IsCartesianEdge rTopUniversalProjection.{u}
      (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ shapeCartesianLift.{u}) :=
  exists_shapeCartesianLift.choose_spec.2.2 a

/-! ### Step 3: Extraction of the functor `(RTop_{/𝒮})ᵒᵖ ⟶ Fun(𝒮, 𝒮)` -/

/-- The `t = 0` face of `shapeCartesianLift`, factoring strictly through `rTopSpacesFiber`. -/
def shapeOverSpacesFiberMap : shapeParam.{u} ⟶ rTopSpacesFiber.{u} :=
  pullback.lift (leftCylinderEndpoint 0 shapeParam.{u} ≫ shapeCartesianLift.{u})
    (stdSimplex.isTerminalObj₀.from shapeParam.{u}) (by
      rw [Category.assoc, shapeCartesianLift_proj, leftCylinderEndpoint_zero_shapeBaseCylinder,
        SSet.comp_const])

@[simp]
theorem shapeOverSpacesFiberMap_fst :
    shapeOverSpacesFiberMap.{u} ≫ pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u} =
      leftCylinderEndpoint 0 shapeParam.{u} ≫ shapeCartesianLift.{u} :=
  pullback.lift_fst _ _ _

/-- The coherent shape bifunctor `𝒮↑ × (RTop_{/𝒮})ᵒᵖ ⟶ 𝒮↑` sending `(K, q)` to `q_* q^* K`. -/
def shapeOverSpacesBifunctor : shapeParam.{u} ⟶ spacesLifted.{u} :=
  shapeOverSpacesFiberMap.{u} ≫ rTopSpacesFiberInverse.{u}

/-- The curried map `(RTop_{/𝒮})ᵒᵖ ⟶ (uliftFunctor).obj Fun(𝒮, 𝒮)`. -/
def shapeOverSpacesOpToFun :
    (rTopOverSpaces.{u} : SSet.{u + 2}).op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom spaces.{u}).obj spaces.{u}) :=
  curry shapeOverSpacesBifunctor.{u} ≫ (uliftIhomIso.{u + 1, u + 2} spaces.{u} spaces.{u}).hom

/-- The lifted endofunctor `𝒮↑ ⟶ 𝒮↑` at a vertex `v` of `RTop_{/𝒮}`. -/
def shapeOverSpacesLiftedFun (v : rTopOverSpaces.{u} _⦋0⦌) :
    spacesLifted.{u} ⟶ spacesLifted.{u} :=
  lift (𝟙 spacesLifted.{u}) (SSet.const (opObjEquiv.symm v)) ≫ shapeOverSpacesBifunctor.{u}

/-- The endofunctor `𝒮 ⟶ 𝒮` at a vertex `v` of `RTop_{/𝒮}`. -/
def shapeOverSpacesFun (v : rTopOverSpaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  fullyFaithfulSSetULift.{u + 1, u + 2}.preimage (shapeOverSpacesLiftedFun v)

theorem uliftFunctor_map_shapeOverSpacesFun (v : rTopOverSpaces.{u} _⦋0⦌) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map (shapeOverSpacesFun v) =
      shapeOverSpacesLiftedFun v :=
  fullyFaithfulSSetULift.{u + 1, u + 2}.map_preimage _

theorem shapeOverSpacesOpToFun_app_vertex (v : rTopOverSpaces.{u} _⦋0⦌) :
    shapeOverSpacesOpToFun.{u}.app (op ⦋0⦌) (opObjEquiv.symm v) =
      ULift.up (functionSpaceVertexEquiv spaces.{u} spaces.{u} (shapeOverSpacesFun v)) := by
  have hCurry : (curry shapeOverSpacesBifunctor.{u}).app (op ⦋0⦌) (opObjEquiv.symm v) =
      functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u} (shapeOverSpacesLiftedFun v) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    have h1 : SSet.yonedaEquiv.symm
        ((curry shapeOverSpacesBifunctor.{u}).app (op ⦋0⦌) (opObjEquiv.symm v)) =
        SSet.const (opObjEquiv.symm v) ≫ curry shapeOverSpacesBifunctor.{u} := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rw [h1, uncurry_natural_left, uncurry_curry]
    have h2 : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv spacesLifted.{u}
        spacesLifted.{u} (shapeOverSpacesLiftedFun v))) =
        fst spacesLifted.{u} (Δ[0] : SSet.{u + 2}) ≫ shapeOverSpacesLiftedFun v := by
      have h0 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv spacesLifted.{u} spacesLifted.{u}
          (shapeOverSpacesLiftedFun v)) =
          (isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀).inv ≫
            curry ((ρ_ spacesLifted.{u}).hom ≫ shapeOverSpacesLiftedFun v) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [h0, uncurry_natural_left, uncurry_curry, ← Category.assoc]
      refine congrArg (· ≫ shapeOverSpacesLiftedFun v) ?_
      apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h2]
    unfold shapeOverSpacesLiftedFun
    rw [← Category.assoc]
    refine congrArg (· ≫ shapeOverSpacesBifunctor.{u}) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  change (uliftIhomIso.{u + 1, u + 2} spaces.{u} spaces.{u}).hom.app (op ⦋0⦌)
    ((curry shapeOverSpacesBifunctor.{u}).app (op ⦋0⦌) (opObjEquiv.symm v)) = _
  rw [hCurry, uliftIhomIso_hom_app_vertex_preimage]
  rfl

/-! ### Step 4: Vertex identification (`shapeOverSpacesFun v ≃ q_* q^*`) and `IsProSpace` -/

/-- Every self-equivalence of `𝒮` is homotopic to `𝟙 𝒮`, by HTT Proposition 6.3.4.1 (uniqueness). -/
theorem areHomotopic_id_of_categoricalEquivalences_spaces {α : spaces.{u} ⟶ spaces.{u}}
    (hα : SSet.categoricalEquivalences α) : AreHomotopic α (𝟙 spaces.{u}) := by
  obtain ⟨φ, hφ, -, -⟩ :=
    exists_geometricMorphism_of_equivalence isInfinityTopos_spaces isInfinityTopos_spaces hα
  rw [← hφ]
  exact areHomotopic_pushforward φ (identityMorphism isInfinityTopos_spaces)

/-- Every self-equivalence of `𝒮↑` is homotopic to `𝟙 𝒮↑`. -/
theorem areHomotopic_id_of_categoricalEquivalences_spacesLifted
    {α : spacesLifted.{u} ⟶ spacesLifted.{u}} (hα : SSet.categoricalEquivalences α) :
    AreHomotopic α (𝟙 spacesLifted.{u}) := by
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  let α₀ := ff.preimage α
  have hα₀ : SSet.categoricalEquivalences α₀ := by
    have : spaces.{u}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
    obtain ⟨β, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse α).1 hα
    let β₀ := ff.preimage β
    have h₁' : AreHomotopic (α₀ ≫ β₀) (𝟙 spaces.{u}) :=
      areHomotopic_of_uliftFunctor_map (by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          ff.map_preimage, ff.map_preimage]
        exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁)
    have h₂' : AreHomotopic (β₀ ≫ α₀) (𝟙 spaces.{u}) :=
      areHomotopic_of_uliftFunctor_map (by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          ff.map_preimage, ff.map_preimage]
        exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂)
    exact (categoricalEquivalences_iff_exists_inverse α₀).2
      ⟨β₀, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁',
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂'⟩
  have hId := areHomotopic_uliftFunctor_map.{u + 1, u + 2}
    (areHomotopic_id_of_categoricalEquivalences_spaces hα₀)
  rw [ff.map_preimage, CategoryTheory.Functor.map_id] at hId
  exact hId

set_option backward.isDefEq.respectTransparency false in
private theorem overSpacesVertexEdge_src (v : rTopOverSpaces.{u} _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ overSpacesVertexEdge v =
      SSet.const (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v) := by
  unfold overSpacesVertexEdge
  have h1 : stdSimplex.δ (1 : Fin 2) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j; fin_cases j; rfl
  rw [← Category.assoc, h1]
  have h2 := simplicialOvercategoryProjection_homEquiv spacesRTopPoint.{u}
    (SSet.const (X := (Δ[0] : SSet.{u + 2})) v)
  rw [SSet.const_comp] at h2
  exact h2.symm

set_option backward.isDefEq.respectTransparency false in
private theorem overSpacesVertexEdge_tgt (v : rTopOverSpaces.{u} _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ overSpacesVertexEdge v = spacesRTopPoint.{u} := by
  unfold overSpacesVertexEdge
  have h1 : stdSimplex.δ (0 : Fin 2) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j; fin_cases j; rfl
  rw [← Category.assoc, h1]
  exact (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[0] (SSet.const v)).property

private theorem areHomotopic_of_two_cartesian_cylinders {C D K : SSet.{u}}
    [C.Quasicategory] {M : IntervalCorrespondence C D} (hp : IsCartesianFibration M.projection)
    [IsIso M.source] {a b : K ⟶ C} {c : K ⟶ D}
    (G₁ : M.Cylinder (a ≫ M.sourceInclusion) (c ≫ M.targetInclusion))
    (hG₁ : ∀ x : K _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ G₁.hom))
    (G₂ : M.Cylinder (b ≫ M.sourceInclusion) (c ≫ M.targetInclusion))
    (hG₂ : ∀ x : K _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ G₂.hom)) :
    AreHomotopic a b := by
  let L₁ : (Δ[1] : SSet.{u}) ⊗ K ⟶ M.total := (β_ (Δ[1] : SSet.{u}) K).hom ≫ G₁.hom
  let L₂ : (Δ[1] : SSet.{u}) ⊗ K ⟶ M.total := (β_ (Δ[1] : SSet.{u}) K).hom ≫ G₂.hom
  have hL₁ : L₁ ≫ M.projection = fst Δ[1] K := by
    rw [Category.assoc, G₁.over]; simp
  have hL₂ : L₂ ≫ M.projection = fst Δ[1] K := by
    rw [Category.assoc, G₂.over]; simp
  have hFace (i : Fin 2) :
      leftCylinderEndpoint i K ≫ (β_ (Δ[1] : SSet.{u}) K).hom =
        IntervalCorrespondence.intervalFace K i := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint, IntervalCorrespondence.intervalFace]
  have hEdge (x : K _⦋0⦌) :
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ (β_ (Δ[1] : SSet.{u}) K).hom =
        IntervalCorrespondence.intervalEdge x := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]
  have hCart₁ (x : K _⦋0⦌) :
      IsCartesianEdge M.projection (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ L₁) := by
    rw [← Category.assoc, hEdge x]; exact hG₁ x
  have hCart₂ (x : K _⦋0⦌) :
      IsCartesianEdge M.projection (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ L₂) := by
    rw [← Category.assoc, hEdge x]; exact hG₂ x
  let Kconst : K ⊗ SSet.coherentIso.{u} ⟶ M.total :=
    fst K SSet.coherentIso.{u} ≫ c ≫ M.targetInclusion
  have hEnd₁ : leftCylinderEndpoint 1 K ≫ L₁ = c ≫ M.targetInclusion := by
    rw [← Category.assoc, hFace 1]; exact G₁.atTarget
  have hEnd₂ : leftCylinderEndpoint 1 K ≫ L₂ = c ≫ M.targetInclusion := by
    rw [← Category.assoc, hFace 1]; exact G₂.atTarget
  have hK_proj : Kconst ≫ M.projection =
      fst K SSet.coherentIso.{u} ≫ leftCylinderEndpoint 1 K ≫ fst Δ[1] K := by
    dsimp only [Kconst]
    rw [Category.assoc, ← hEnd₁, Category.assoc, hL₁]
  obtain ⟨H, hH_proj, hH₀, hH₁, _⟩ := exists_coherentHomotopy_of_two_cartesianCylinderLifts hp
    (fst Δ[1] K) L₁ L₂ hL₁ hL₂ hCart₁ hCart₂ Kconst hK_proj
    (by simp [Kconst, hEnd₁]) (by simp [Kconst, hEnd₂])
  let H₀ : K ⊗ SSet.coherentIso.{u} ⟶ correspondenceFiber M.projection 0 :=
    pullback.lift (leftCylinderEndpoint 0 (K ⊗ SSet.coherentIso.{u}) ≫ H)
      (stdSimplex.isTerminalObj₀.from _) (by
        rw [Category.assoc, hH_proj, ← Category.assoc,
          show leftCylinderEndpoint 0 (K ⊗ SSet.coherentIso.{u}) ≫
            ((Δ[1] : SSet.{u}) ◁ fst K SSet.coherentIso.{u}) =
            fst K SSet.coherentIso.{u} ≫ leftCylinderEndpoint 0 K by
              apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const],
          Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const, SSet.comp_const])
  let HC : K ⊗ SSet.coherentIso.{u} ⟶ C := H₀ ≫ inv M.source
  have hMonoSrc : Mono M.sourceInclusion := by
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
      constructor; intro Z f₁ f₂ _; exact stdSimplex.isTerminalObj₀.hom_ext f₁ f₂
    exact mono_comp _ _
  have hHC₀ : lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ HC = a := by
    apply (cancel_mono M.sourceInclusion).1
    have hMsrc : inv M.source ≫ M.sourceInclusion = pullback.fst M.projection _ := by
      change inv M.source ≫ M.source ≫ pullback.fst _ _ = _
      rw [IsIso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, hMsrc, pullback.lift_fst]
    have hCom : lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫
        leftCylinderEndpoint 0 (K ⊗ SSet.coherentIso.{u}) =
        leftCylinderEndpoint 0 K ≫ ((Δ[1] : SSet.{u}) ◁ lift (𝟙 K) (SSet.const SSet.coherentIso.x₀)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hCom, Category.assoc, hH₀, ← Category.assoc, hFace 0]
    exact G₁.atSource
  have hHC₁ : lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫ HC = b := by
    apply (cancel_mono M.sourceInclusion).1
    have hMsrc : inv M.source ≫ M.sourceInclusion = pullback.fst M.projection _ := by
      change inv M.source ≫ M.source ≫ pullback.fst _ _ = _
      rw [IsIso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, hMsrc, pullback.lift_fst]
    have hCom : lift (𝟙 K) (SSet.const SSet.coherentIso.x₁) ≫
        leftCylinderEndpoint 0 (K ⊗ SSet.coherentIso.{u}) =
        leftCylinderEndpoint 0 K ≫ ((Δ[1] : SSet.{u}) ◁ lift (𝟙 K) (SSet.const SSet.coherentIso.x₁)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hCom, Category.assoc, hH₁, ← Category.assoc, hFace 0]
    exact G₂.atSource
  have := coherentIso_kanComplex.{u}
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ a b).2 ⟨HC, hHC₀, hHC₁⟩

private theorem areHomotopic_of_op {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g)) : AreHomotopic f g := by
  have : B.op.Quasicategory := quasicategory_op
  have : B.op.op.Quasicategory := quasicategory_op
  have h2 := h.opFunctor_map
  have hNat (k : A ⟶ B) :
      SSet.opFunctorCompOpFunctorIso.inv.app A ≫
        SSet.opFunctor.map (SSet.opFunctor.map k) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app B = k := by
    have hn := SSet.opFunctorCompOpFunctorIso.hom.naturality k
    change SSet.opFunctor.map (SSet.opFunctor.map k) ≫ SSet.opFunctorCompOpFunctorIso.hom.app B =
      SSet.opFunctorCompOpFunctorIso.hom.app A ≫ k at hn
    rw [hn, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rw [← hNat f, ← hNat g]
  exact (h2.comp_right _).comp_left _

private theorem areHomotopic_of_two_cocartesian_cylinders {C D K : SSet.{u}}
    [D.Quasicategory] {M : IntervalCorrespondence C D} (hp : IsCocartesianFibration M.projection)
    [IsIso M.target] {a b : K ⟶ D} {c : K ⟶ C}
    (F₁ : M.Cylinder (c ≫ M.sourceInclusion) (a ≫ M.targetInclusion))
    (hF₁ : ∀ x : K _⦋0⦌, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ F₁.hom))
    (F₂ : M.Cylinder (c ≫ M.sourceInclusion) (b ≫ M.targetInclusion))
    (hF₂ : ∀ x : K _⦋0⦌, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ F₂.hom)) :
    AreHomotopic a b := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map M.projection) := hp
  let L₁ : (Δ[1] : SSet.{u}) ⊗ K.op ⟶ M.total.op :=
    (opCylinderIso K).hom ≫ SSet.opFunctor.map ((β_ (Δ[1] : SSet.{u}) K).hom ≫ F₁.hom)
  let L₂ : (Δ[1] : SSet.{u}) ⊗ K.op ⟶ M.total.op :=
    (opCylinderIso K).hom ≫ SSet.opFunctor.map ((β_ (Δ[1] : SSet.{u}) K).hom ≫ F₂.hom)
  let baseOp : (Δ[1] : SSet.{u}) ⊗ K.op ⟶ (Δ[1] : SSet.{u}).op :=
    (opCylinderIso K).hom ≫ SSet.opFunctor.map (fst Δ[1] K)
  have hFace (i : Fin 2) :
      leftCylinderEndpoint i K ≫ (β_ (Δ[1] : SSet.{u}) K).hom =
        IntervalCorrespondence.intervalFace K i := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint, IntervalCorrespondence.intervalFace]
  have hEdge (x : K _⦋0⦌) :
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ (β_ (Δ[1] : SSet.{u}) K).hom =
        IntervalCorrespondence.intervalEdge x := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]
  have hL₁_proj : L₁ ≫ SSet.opFunctor.map M.projection = baseOp := by
    dsimp only [L₁, baseOp]
    rw [Category.assoc, ← SSet.opFunctor.map_comp, Category.assoc, F₁.over]
    simp
  have hL₂_proj : L₂ ≫ SSet.opFunctor.map M.projection = baseOp := by
    dsimp only [L₂, baseOp]
    rw [Category.assoc, ← SSet.opFunctor.map_comp, Category.assoc, F₂.over]
    simp
  have hEnd₁ : leftCylinderEndpoint 1 K.op ≫ L₁ =
      SSet.opFunctor.map (c ≫ M.sourceInclusion) := by
    dsimp only [L₁]
    rw [← Category.assoc, leftCylinderEndpoint_one_opCylinderIso_hom, ← SSet.opFunctor.map_comp,
      ← Category.assoc, hFace 0, F₁.atSource]
  have hEnd₂ : leftCylinderEndpoint 1 K.op ≫ L₂ =
      SSet.opFunctor.map (c ≫ M.sourceInclusion) := by
    dsimp only [L₂]
    rw [← Category.assoc, leftCylinderEndpoint_one_opCylinderIso_hom, ← SSet.opFunctor.map_comp,
      ← Category.assoc, hFace 0, F₂.atSource]
  have hEnd₀₁ : leftCylinderEndpoint 0 K.op ≫ L₁ =
      SSet.opFunctor.map (a ≫ M.targetInclusion) := by
    dsimp only [L₁]
    rw [← Category.assoc, leftCylinderEndpoint_zero_opCylinderIso_hom, ← SSet.opFunctor.map_comp,
      ← Category.assoc, hFace 1, F₁.atTarget]
  have hEnd₀₂ : leftCylinderEndpoint 0 K.op ≫ L₂ =
      SSet.opFunctor.map (b ≫ M.targetInclusion) := by
    dsimp only [L₂]
    rw [← Category.assoc, leftCylinderEndpoint_zero_opCylinderIso_hom, ← SSet.opFunctor.map_comp,
      ← Category.assoc, hFace 1, F₂.atTarget]
  have hEdgeOp (x : K.op _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⊗ K ⟶ M.total) :
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ (opCylinderIso K).hom ≫ SSet.opFunctor.map f =
        opEdgeMap (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (opObjEquiv x)) ≫ f) := by
    unfold opEdgeMap
    rw [SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono (prodComparisonIso SSet.opFunctor Δ[1] K).hom).1
    rw [Category.assoc, opCylinderIso_hom_prodComparison]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, prodComparisonIso_hom,
        CartesianMonoidalCategory.prodComparison_fst]
      rw [← SSet.opFunctor.map_comp, lift_fst, SSet.opFunctor.map_id, Category.comp_id,
        lift_fst_assoc, Category.id_comp]
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, prodComparisonIso_hom,
        CartesianMonoidalCategory.prodComparison_snd]
      rw [← SSet.opFunctor.map_comp, lift_snd, lift_snd]
      apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro y
      rfl
  have hCart₁ (x : K.op _⦋0⦌) :
      IsCartesianEdge (SSet.opFunctor.map M.projection)
        (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ L₁) := by
    dsimp only [L₁]
    rw [hEdgeOp x, ← Category.assoc, hEdge (opObjEquiv x)]
    exact (isCartesianEdge_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).1
        ((isCocartesianEdge_iff_shared _ _).1 (hF₁ (opObjEquiv x))))
  have hCart₂ (x : K.op _⦋0⦌) :
      IsCartesianEdge (SSet.opFunctor.map M.projection)
        (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ L₂) := by
    dsimp only [L₂]
    rw [hEdgeOp x, ← Category.assoc, hEdge (opObjEquiv x)]
    exact (isCartesianEdge_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).1
        ((isCocartesianEdge_iff_shared _ _).1 (hF₂ (opObjEquiv x))))
  let Kconst : K.op ⊗ SSet.coherentIso.{u} ⟶ M.total.op :=
    fst K.op SSet.coherentIso.{u} ≫ SSet.opFunctor.map (c ≫ M.sourceInclusion)
  have hK_proj : Kconst ≫ SSet.opFunctor.map M.projection =
      fst K.op SSet.coherentIso.{u} ≫ leftCylinderEndpoint 1 K.op ≫ baseOp := by
    dsimp only [Kconst]
    rw [Category.assoc, ← hEnd₁, Category.assoc, hL₁_proj]
  obtain ⟨H, hH_proj, hH₀, hH₁, _⟩ := exists_coherentHomotopy_of_two_cartesianCylinderLifts hpOp
    baseOp L₁ L₂ hL₁_proj hL₂_proj hCart₁ hCart₂ Kconst hK_proj
    (by simp [Kconst, hEnd₁]) (by simp [Kconst, hEnd₂])
  -- The `t = 0` face of `H` lands in the fiber of `M.projection.op` over `op (vertex 1)`, which is `(correspondenceFiber M.projection 1).op`
  let p1 : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  have hPbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst M.projection p1))
      (SSet.opFunctor.map (pullback.snd M.projection p1))
      (SSet.opFunctor.map M.projection)
      (SSet.opFunctor.map p1) :=
    SSet.opFunctor.{u}.map_isPullback (IsPullback.of_hasPullback M.projection p1)
  have hH0_base : (leftCylinderEndpoint 0 (K.op ⊗ SSet.coherentIso.{u}) ≫ H) ≫
      SSet.opFunctor.map M.projection =
      (stdSimplex.isTerminalObj₀.from _ ≫ (stdSimplex.opIso ⦋0⦌).inv) ≫
        SSet.opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) := by
    rw [Category.assoc, hH_proj, ← Category.assoc,
      show leftCylinderEndpoint 0 (K.op ⊗ SSet.coherentIso.{u}) ≫
        ((Δ[1] : SSet.{u}) ◁ fst K.op SSet.coherentIso.{u}) =
        fst K.op SSet.coherentIso.{u} ≫ leftCylinderEndpoint 0 K.op by
          apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const],
      Category.assoc]
    dsimp only [baseOp]
    rw [← Category.assoc (leftCylinderEndpoint 0 K.op),
      leftCylinderEndpoint_zero_opCylinderIso_hom, ← SSet.opFunctor.map_comp]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro y
    apply SSet.opObjEquiv.injective
    apply stdSimplex.ext
    intro i
    rfl
  let H₀ : K.op ⊗ SSet.coherentIso.{u} ⟶ (correspondenceFiber M.projection 1).op :=
    hPbOp.lift (leftCylinderEndpoint 0 (K.op ⊗ SSet.coherentIso.{u}) ≫ H)
      (stdSimplex.isTerminalObj₀.from _ ≫ (stdSimplex.opIso ⦋0⦌).inv) hH0_base
  let HD : K.op ⊗ SSet.coherentIso.{u} ⟶ D.op := H₀ ≫ SSet.opFunctor.map (inv M.target)
  have hMono : Mono (SSet.opFunctor.map M.targetInclusion) := by
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
      constructor; intro Z f₁ f₂ _; exact stdSimplex.isTerminalObj₀.hom_ext f₁ f₂
    have : Mono M.targetInclusion := mono_comp _ _
    infer_instance
  have hHD₀ : lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀) ≫ HD = SSet.opFunctor.map a := by
    apply (cancel_mono (SSet.opFunctor.map M.targetInclusion)).1
    rw [← SSet.opFunctor.map_comp, Category.assoc, Category.assoc, ← SSet.opFunctor.map_comp]
    change _ ≫ H₀ ≫ SSet.opFunctor.map ((inv M.target ≫ M.target) ≫ pullback.fst _ _) = _
    rw [IsIso.inv_hom_id, Category.id_comp, hPbOp.lift_fst]
    have hCom : lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀) ≫
        leftCylinderEndpoint 0 (K.op ⊗ SSet.coherentIso.{u}) =
        leftCylinderEndpoint 0 K.op ≫
          ((Δ[1] : SSet.{u}) ◁ lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₀)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hCom, Category.assoc, hH₀, hEnd₀₁]
  have hHD₁ : lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₁) ≫ HD = SSet.opFunctor.map b := by
    apply (cancel_mono (SSet.opFunctor.map M.targetInclusion)).1
    rw [← SSet.opFunctor.map_comp, Category.assoc, Category.assoc, ← SSet.opFunctor.map_comp]
    change _ ≫ H₀ ≫ SSet.opFunctor.map ((inv M.target ≫ M.target) ≫ pullback.fst _ _) = _
    rw [IsIso.inv_hom_id, Category.id_comp, hPbOp.lift_fst]
    have hCom : lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₁) ≫
        leftCylinderEndpoint 0 (K.op ⊗ SSet.coherentIso.{u}) =
        leftCylinderEndpoint 0 K.op ≫
          ((Δ[1] : SSet.{u}) ◁ lift (𝟙 K.op) (SSet.const SSet.coherentIso.x₁)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hCom, Category.assoc, hH₁, hEnd₀₂]
  have : D.op.Quasicategory := quasicategory_op
  have := coherentIso_kanComplex.{u}
  exact areHomotopic_of_op ((areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨HD, hHD₀, hHD₁⟩)

private theorem areHomotopic_leftAdjoint_unique {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f₁ f₂ : C ⟶ D} {g₁ g₂ : D ⟶ C}
    (h₁ : IsQuasicategoryLeftAdjoint f₁ g₁) (h₂ : IsQuasicategoryLeftAdjoint f₂ g₂)
    (hg : AreHomotopic g₁ g₂) : AreHomotopic f₁ f₂ := by
  have h₂' : IsQuasicategoryLeftAdjoint f₂ g₁ := h₂.of_areHomotopic_right hg.symm
  have hL₁ := isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint h₁
  have hL₂ := isAssociatedLeft_correspondence_of_isQuasicategoryLeftAdjoint h₂'
  have : InnerFibration (CartesianIntervalCorrespondence.correspondence g₁).projection :=
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g₁).innerFibration
  exact ColimitPreservingSubcategoryCriteria.areHomotopic_of_isAssociatedLeft
    (CartesianIntervalCorrespondence.correspondence g₁)
    ((CartesianIntervalCorrespondence.correspondence g₁).isCocartesianFibration_of_associatedLeft
      hL₁) hL₁ hL₂

set_option backward.isDefEq.respectTransparency false in
/-- **Vertex computation of the coherent shape functor.** At any vertex `v` of `RTop_{/𝒮}` over an
∞-topos `X` and any geometric morphism `q : X ⟶ 𝒮`, the endofunctor `shapeOverSpacesFun v : 𝒮 ⟶ 𝒮`
is homotopic to `q_* q^*`. -/
theorem areHomotopic_shapeOverSpacesFun (v : rTopOverSpaces.{u} _⦋0⦌)
    (q : GeometricMorphism.{u, u + 1}
      (vertexCarrier (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v).1) spaces.{u}) :
    AreHomotopic (shapeOverSpacesFun v) (q.inverseImage ≫ q.pushforward) := by
  let x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ := rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v
  let e_v : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := overSpacesVertexEdge v
  let eOp : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e_v
  have heOp : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (opObjEquiv.symm v)) ≫
      rTopOverSpacesOpCylinder.{u} = eOp :=
    vertex_rTopOverSpacesOpCylinder v
  let π := rTopUniversalProjection.{u}
  have hp : IsCartesianFibration π := isCartesianFibration_rTopUniversalProjection.{u}
  have hc : IsCocartesianFibration π := isCocartesianFibration_rTopUniversalProjection.{u}
  have : InnerFibration π := hp.innerFibration
  let M := IntervalCorrespondence.ofEdge π eOp
  have hM_cart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback π eOp) hp
  have hM_cocart : IsCocartesianFibration M.projection :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback π eOp)
        ((isCocartesianFibration_iff_shared π).1 hc))
  have heOp₀ : edgeEndpointPoint eOp 0 = spacesRTopOpPoint.{u} := by
    rw [edgeEndpointPoint_zero, ← heOp, ← Category.assoc]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (opObjEquiv.symm v)) =
        SSet.const (opObjEquiv.symm v) ≫ leftCylinderEndpoint 0 rTopOverSpaces.{u}.op := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
      · simp [leftCylinderEndpoint, SSet.comp_const]
    rw [h0, Category.assoc, leftCylinderEndpoint_zero_rTopOverSpacesOpCylinder, SSet.comp_const]
  have heOp₁ : edgeEndpointPoint eOp 1 = SSet.const (opObjEquiv.symm x) := by
    rw [edgeEndpointPoint_one, ← heOp, ← Category.assoc]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (opObjEquiv.symm v)) =
        SSet.const (opObjEquiv.symm v) ≫ leftCylinderEndpoint 1 rTopOverSpaces.{u}.op := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      · simp [leftCylinderEndpoint, SSet.comp_const]
    rw [h1, Category.assoc, leftCylinderEndpoint_one_rTopOverSpacesOpCylinder, SSet.const_comp]
    rfl
  let F₀ := pullback π (edgeEndpointPoint eOp 0)
  let F₁ := pullback π (edgeEndpointPoint eOp 1)
  have : F₀.Quasicategory := quasicategory_of_innerFibration (pullback.snd π _)
  have : F₁.Quasicategory := quasicategory_of_innerFibration (pullback.snd π _)
  let isoF₀ : rTopSpacesFiber.{u} ≅ F₀ :=
    eqToIso (congrArg (fun p : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op ↦ pullback π p)
      heOp₀.symm)
  let ι_v : spacesLifted.{u} ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} :=
    lift (snd spacesLifted.{u} Δ[1])
      (lift (fst spacesLifted.{u} Δ[1]) (SSet.const (opObjEquiv.symm v)))
  have hι_proj : ι_v ≫ shapeBaseCylinder.{u} = snd spacesLifted.{u} Δ[1] ≫ eOp := by
    unfold shapeBaseCylinder
    rw [← Category.assoc, ← heOp, ← Category.assoc]
    refine congrArg (· ≫ rTopOverSpacesOpCylinder.{u}) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι_v]
    · simp [ι_v, SSet.comp_const]
  let L_v : spacesLifted.{u} ⊗ (Δ[1] : SSet.{u + 2}) ⟶ M.total :=
    pullback.lift (ι_v ≫ shapeCocartesianLift.{u}) (snd spacesLifted.{u} Δ[1]) (by
      rw [Category.assoc, shapeCocartesianLift_proj, hι_proj])
  let R_v : spacesLifted.{u} ⊗ (Δ[1] : SSet.{u + 2}) ⟶ M.total :=
    pullback.lift (ι_v ≫ shapeCartesianLift.{u}) (snd spacesLifted.{u} Δ[1]) (by
      rw [Category.assoc, shapeCartesianLift_proj, hι_proj])
  let ℓ_v : spacesLifted.{u} ⟶ F₁ :=
    pullback.lift (lift (𝟙 spacesLifted.{u}) (SSet.const (opObjEquiv.symm v)) ≫
        leftCylinderEndpoint 1 shapeParam.{u} ≫ shapeCocartesianLift.{u})
      (stdSimplex.isTerminalObj₀.from _) (by
        rw [Category.assoc, Category.assoc, shapeCocartesianLift_proj,
          leftCylinderEndpoint_one_shapeBaseCylinder, ← Category.assoc, lift_snd,
          SSet.const_comp, heOp₁, SSet.comp_const]
        rfl)
  let r_v : spacesLifted.{u} ⟶ F₀ :=
    lift (𝟙 spacesLifted.{u}) (SSet.const (opObjEquiv.symm v)) ≫
      shapeOverSpacesFiberMap.{u} ≫ isoF₀.hom
  have hι_face0 : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫ ι_v =
      lift (𝟙 spacesLifted.{u}) (SSet.const (opObjEquiv.symm v)) ≫
        leftCylinderEndpoint 0 shapeParam.{u} := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι_v, IntervalCorrespondence.intervalFace, leftCylinderEndpoint, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [ι_v, IntervalCorrespondence.intervalFace, leftCylinderEndpoint, SSet.comp_const]
  have hι_face1 : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫ ι_v =
      lift (𝟙 spacesLifted.{u}) (SSet.const (opObjEquiv.symm v)) ≫
        leftCylinderEndpoint 1 shapeParam.{u} := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι_v, IntervalCorrespondence.intervalFace, leftCylinderEndpoint, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [ι_v, IntervalCorrespondence.intervalFace, leftCylinderEndpoint, SSet.comp_const]
  have hι_edge (k : spacesLifted.{u} _⦋0⦌) :
      IntervalCorrespondence.intervalEdge k ≫ ι_v =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (k, opObjEquiv.symm v)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι_v, IntervalCorrespondence.intervalEdge]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [ι_v, IntervalCorrespondence.intervalEdge]
        rfl
      · simp [ι_v, IntervalCorrespondence.intervalEdge, SSet.comp_const]
        rfl
  have hIsoF₀_fst : isoF₀.hom ≫ pullback.fst π (edgeEndpointPoint eOp 0) =
      pullback.fst π spacesRTopOpPoint.{u} :=
    eqToIso_pullback_fst π heOp₀.symm
  have hM_src_fst : M.sourceInclusion ≫ pullback.fst π eOp =
      pullback.fst π (edgeEndpointPoint eOp 0) := by
    change ((SimplicialCorrespondence.edgeEndpointFiberIso π eOp 0).inv ≫ pullback.fst _ _) ≫
      pullback.fst π eOp = _
    rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc]
  have hM_tgt_fst : M.targetInclusion ≫ pullback.fst π eOp =
      pullback.fst π (edgeEndpointPoint eOp 1) := by
    change ((SimplicialCorrespondence.edgeEndpointFiberIso π eOp 1).inv ≫ pullback.fst _ _) ≫
      pullback.fst π eOp = _
    rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc]
  have hM_src_proj : M.sourceInclusion ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    change (M.source ≫ pullback.fst M.projection _) ≫ M.projection = _
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  have hM_tgt_proj : M.targetInclusion ≫ M.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    change (M.target ≫ pullback.fst M.projection _) ≫ M.projection = _
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  let hL_cyl : M.Cylinder
      ((rTopSpacesFiberComparison.{u} ≫ isoF₀.hom) ≫ M.sourceInclusion)
      (ℓ_v ≫ M.targetInclusion) :=
    { hom := L_v
      over := pullback.lift_snd _ _ _
      atSource := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hι_face0, Category.assoc,
            leftCylinderEndpoint_zero_shapeCocartesianLift, ← Category.assoc, lift_fst,
            Category.id_comp, Category.assoc, Category.assoc, hM_src_fst, hIsoF₀_fst]
        · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
          change _ = ((rTopSpacesFiberComparison ≫ isoF₀.hom) ≫ M.sourceInclusion) ≫ M.projection
          rw [Category.assoc, hM_src_proj, SSet.comp_const]
      atTarget := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hι_face1, Category.assoc,
            Category.assoc, hM_tgt_fst, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
          change _ = (ℓ_v ≫ M.targetInclusion) ≫ M.projection
          rw [Category.assoc, hM_tgt_proj, SSet.comp_const] }
  let hR_cyl : M.Cylinder (r_v ≫ M.sourceInclusion) (ℓ_v ≫ M.targetInclusion) :=
    { hom := R_v
      over := pullback.lift_snd _ _ _
      atSource := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hι_face0, Category.assoc,
            Category.assoc, hM_src_fst]
          dsimp only [r_v]
          rw [Category.assoc, Category.assoc, hIsoF₀_fst, shapeOverSpacesFiberMap_fst]
        · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
          change _ = (r_v ≫ M.sourceInclusion) ≫ M.projection
          rw [Category.assoc, hM_src_proj, SSet.comp_const]
      atTarget := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hι_face1, Category.assoc,
            leftCylinderEndpoint_one_shapeCartesianLift, Category.assoc, hM_tgt_fst,
            pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, IntervalCorrespondence.intervalFace, lift_snd]
          change _ = (ℓ_v ≫ M.targetInclusion) ≫ M.projection
          rw [Category.assoc, hM_tgt_proj, SSet.comp_const] }
  have hL_cocart (k : spacesLifted.{u} _⦋0⦌) :
      IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ hL_cyl.hom) := by
    have hPb := IsPullback.of_hasPullback π eOp
    refine (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_isPullback hPb _ ?_)
    refine (isCocartesianEdge_iff_shared _ _).1 ?_
    dsimp only [hL_cyl]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hι_edge k]
    exact isCocartesianEdge_shapeCocartesianLift (k, opObjEquiv.symm v)
  have hR_cart (k : spacesLifted.{u} _⦋0⦌) :
      IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ hR_cyl.hom) := by
    have hPb := IsPullback.of_hasPullback π eOp
    refine isCartesianEdge_of_isPullback hPb _ ?_
    dsimp only [hR_cyl]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hι_edge k]
    exact isCartesianEdge_shapeCartesianLift (k, opObjEquiv.symm v)
  have : IsIso M.source := by dsimp [M, IntervalCorrespondence.ofEdge]; infer_instance
  have : IsIso M.target := by dsimp [M, IntervalCorrespondence.ofEdge]; infer_instance
  obtain ⟨gM, G_M, hG_M⟩ := M.exists_isAssociatedRight hM_cart
  obtain ⟨fM, F_M, hF_M⟩ := M.exists_isAssociatedLeft hM_cocart
  have hAdjM : IsQuasicategoryLeftAdjoint fM gM :=
    ⟨{ toIntervalCorrespondence := M
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hM_cart
       cocartesian := hM_cocart }, ⟨F_M, hF_M⟩, ⟨G_M, hG_M⟩⟩
  have hR_hom : AreHomotopic r_v (ℓ_v ≫ gM) := by
    let G₂ : M.Cylinder ((ℓ_v ≫ gM) ≫ M.sourceInclusion) (ℓ_v ≫ M.targetInclusion) :=
      { hom := (ℓ_v ▷ Δ[1]) ≫ G_M.hom
        over := by rw [Category.assoc, G_M.over, whiskerRight_snd]
        atSource := by
          have h0 : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫ ℓ_v ▷ Δ[1] =
              ℓ_v ≫ IntervalCorrespondence.intervalFace F₁ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h0, Category.assoc, G_M.atSource, Category.assoc]
        atTarget := by
          have h1 : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫ ℓ_v ▷ Δ[1] =
              ℓ_v ≫ IntervalCorrespondence.intervalFace F₁ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h1, Category.assoc, G_M.atTarget] }
    have hG₂ (k : spacesLifted.{u} _⦋0⦌) :
        IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ G₂.hom) := by
      have hk : IntervalCorrespondence.intervalEdge k ≫ ℓ_v ▷ Δ[1] =
          IntervalCorrespondence.intervalEdge (ℓ_v.app (op ⦋0⦌) k) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
          rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc, hk]
      exact hG_M _
    exact areHomotopic_of_two_cartesian_cylinders hM_cart hR_cyl hR_cart G₂ hG₂
  let u₀ : spacesLifted.{u} ⟶ F₀ := rTopSpacesFiberComparison.{u} ≫ isoF₀.hom
  let v₀ : F₀ ⟶ spacesLifted.{u} := isoF₀.inv ≫ rTopSpacesFiberInverse.{u}
  have hL_hom : AreHomotopic ℓ_v (u₀ ≫ fM) := by
    let F₂ : M.Cylinder (u₀ ≫ M.sourceInclusion) ((u₀ ≫ fM) ≫ M.targetInclusion) :=
      { hom := (u₀ ▷ Δ[1]) ≫ F_M.hom
        over := by rw [Category.assoc, F_M.over, whiskerRight_snd]
        atSource := by
          have h0 : IntervalCorrespondence.intervalFace spacesLifted.{u} 0 ≫ u₀ ▷ Δ[1] =
              u₀ ≫ IntervalCorrespondence.intervalFace F₀ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h0, Category.assoc, F_M.atSource]
        atTarget := by
          have h1 : IntervalCorrespondence.intervalFace spacesLifted.{u} 1 ≫ u₀ ▷ Δ[1] =
              u₀ ≫ IntervalCorrespondence.intervalFace F₀ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
          rw [← Category.assoc, h1, Category.assoc, F_M.atTarget, Category.assoc]
          rfl }
    have hF₂ (k : spacesLifted.{u} _⦋0⦌) :
        IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge k ≫ F₂.hom) := by
      have hk : IntervalCorrespondence.intervalEdge k ≫ u₀ ▷ Δ[1] =
          IntervalCorrespondence.intervalEdge (u₀.app (op ⦋0⦌) k) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
          rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
        · simp [IntervalCorrespondence.intervalEdge]
      rw [← Category.assoc, hk]
      exact hF_M _
    exact areHomotopic_of_two_cocartesian_cylinders hM_cocart hL_cyl hL_cocart F₂ hF₂
  -- Compare `gM` with `q.pushforward↑` via `areEquivalentFunctors_edgePullback_pushforward`
  let s1 : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv e_v
  have hSrc_eq : (largeCatInfinity.{u}).δ 1 s1.1 = x.1 := by
    have h1 := congrArg (fun f : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) ↦
      (SSet.yonedaEquiv f).1) (overSpacesVertexEdge_src v)
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h1
    exact h1
  have hTgt_eq : (largeCatInfinity.{u}).δ 0 s1.1 = spacesRTopVertex.{u}.1 := by
    have h0 := congrArg (fun f : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) ↦
      (SSet.yonedaEquiv f).1) (overSpacesVertexEdge_tgt v)
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const] at h0
    exact h0
  have hDom : vertexCarrier ((largeCatInfinity.{u}).δ 1 s1.1) = vertexCarrier x.1 :=
    congrArg vertexCarrier hSrc_eq
  have hCod : vertexCarrier ((largeCatInfinity.{u}).δ 0 s1.1) = spaces.{u} :=
    (congrArg vertexCarrier hTgt_eq).trans vertexCarrier_spacesRTopVertex
  obtain ⟨q_e, hq_e⟩ := isGeometricMorphismEdge_of_mem_rTop s1
  have hEqGm : AreEquivalentFunctors ((SSet.uliftFunctor.{u + 2, u + 1}).map q_e.pushforward) gM :=
    areEquivalentFunctors_edgePullback_pushforward e_v eOp rfl gM ⟨G_M, hG_M⟩ q_e (hq_e ▸ .refl _)
  have hq_hom : AreHomotopic (eqToHom hDom.symm ≫ q_e.pushforward ≫ eqToHom hCod) q.pushforward := by
    let q_e' : GeometricMorphism.{u, u + 1} (vertexCarrier x.1) spaces.{u} :=
      hCod ▸ (hDom ▸ q_e)
    have hPush : q_e'.pushforward = eqToHom hDom.symm ≫ q_e.pushforward ≫ eqToHom hCod :=
      castDomCod_pushforward q_e hDom hCod
    rw [← hPush]
    exact areHomotopic_pushforward q_e' q
  have hEqQ : AreEquivalentFunctors ((SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward) gM := by
    have h0 : AreEquivalentFunctors q.pushforward q_e.pushforward :=
      (AreEquivalentFunctors.of_areHomotopic hq_hom.symm).trans
        (AreEquivalentFunctors.eqToHom_conj hDom.symm hCod q_e.pushforward)
    obtain ⟨a, b, ha, hb, hab⟩ := h0
    have hLift : AreEquivalentFunctors ((SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map q_e.pushforward) :=
      ⟨(SSet.uliftFunctor.{u + 2, u + 1}).map a, (SSet.uliftFunctor.{u + 2, u + 1}).map b,
        categoricalEquivalences_uliftFunctor_map ha, categoricalEquivalences_uliftFunctor_map hb,
        by rw [← Functor.map_comp, ← Functor.map_comp]; exact areHomotopic_uliftFunctor_map hab⟩
    exact hLift.trans hEqGm
  obtain ⟨w₁, w₀, hw₁, hw₀, hSq⟩ := hEqQ
  have huv : AreHomotopic (u₀ ≫ v₀) (𝟙 spacesLifted.{u}) := by
    dsimp only [u₀, v₀]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using
      areHomotopic_rTopSpacesFiberComparison_comp_inverse.{u}
  have hvu : AreHomotopic (v₀ ≫ u₀) (𝟙 F₀) := by
    dsimp only [u₀, v₀]
    have h1 := (areHomotopic_rTopSpacesFiberInverse_comp_comparison.{u}.comp_left isoF₀.inv).comp_right isoF₀.hom
    simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id] using h1
  have hv₀_eq : SSet.categoricalEquivalences v₀ :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      categoricalEquivalences_rTopSpacesFiberInverse.{u}
  have hw₀v₀ : AreHomotopic (w₀ ≫ v₀) (𝟙 spacesLifted.{u}) :=
    areHomotopic_id_of_categoricalEquivalences_spacesLifted
      (SSet.categoricalEquivalences.comp_mem _ _ hw₀ hv₀_eq)
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (vertexCarrier x.1)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (vertexCarrier_quasicategory x.1)
  obtain ⟨w₁', hw₁_l, hw₁_r⟩ := (categoricalEquivalences_iff_exists_inverse w₁).1 hw₁
  have hw₁_l' : AreHomotopic (w₁ ≫ w₁') (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hw₁_l
  have hw₁_r' : AreHomotopic (w₁' ≫ w₁) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hw₁_r
  have hgMv₀ : AreHomotopic (gM ≫ v₀) (w₁' ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward) := by
    have h1 := ((hSq.comp_right v₀).comp_left w₁').symm
    have h2 : AreHomotopic (w₁' ≫ (w₁ ≫ gM) ≫ v₀) (gM ≫ v₀) := by
      simpa only [Category.assoc, Category.id_comp] using hw₁_r'.comp_right (gM ≫ v₀)
    have h3 : AreHomotopic (w₁' ≫ ((SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward ≫ w₀) ≫ v₀)
        (w₁' ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward) := by
      simpa only [Category.assoc, Category.comp_id] using
        hw₀v₀.comp_left (w₁' ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward)
    exact h2.symm.trans (h1.trans h3)
  have hAdjLift : IsQuasicategoryLeftAdjoint (u₀ ≫ fM) (gM ≫ v₀) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id huv hvu) hAdjM
  have hAdjQ : IsQuasicategoryLeftAdjoint
      ((SSet.uliftFunctor.{u + 2, u + 1}).map q.inverseImage ≫ w₁)
      (w₁' ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ q.adjunction.ulift
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id hw₁_l' hw₁_r')
  have hu₀fM : AreHomotopic (u₀ ≫ fM) ((SSet.uliftFunctor.{u + 2, u + 1}).map q.inverseImage ≫ w₁) :=
    areHomotopic_leftAdjoint_unique hAdjLift hAdjQ hgMv₀
  have hLifted : AreHomotopic (shapeOverSpacesLiftedFun v)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (q.inverseImage ≫ q.pushforward)) := by
    have hDef : shapeOverSpacesLiftedFun v = r_v ≫ v₀ := by
      dsimp only [shapeOverSpacesLiftedFun, shapeOverSpacesBifunctor, r_v, v₀]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hDef, Functor.map_comp]
    have h1 : AreHomotopic (r_v ≫ v₀) (ℓ_v ≫ gM ≫ v₀) := by
      simpa only [Category.assoc] using hR_hom.comp_right v₀
    have h2 : AreHomotopic (ℓ_v ≫ gM ≫ v₀) ((u₀ ≫ fM) ≫ gM ≫ v₀) :=
      hL_hom.comp_right (gM ≫ v₀)
    have h3 : AreHomotopic ((u₀ ≫ fM) ≫ gM ≫ v₀)
        (((SSet.uliftFunctor.{u + 2, u + 1}).map q.inverseImage ≫ w₁) ≫
          w₁' ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward) :=
      (hu₀fM.comp_right (gM ≫ v₀)).trans (hgMv₀.comp_left _)
    have h4 : AreHomotopic (((SSet.uliftFunctor.{u + 2, u + 1}).map q.inverseImage ≫ w₁) ≫
          w₁' ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map q.inverseImage ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward) := by
      have hm := (hw₁_l'.comp_left ((SSet.uliftFunctor.{u + 2, u + 1}).map q.inverseImage)).comp_right
        ((SSet.uliftFunctor.{u + 2, u + 1}).map q.pushforward)
      simpa only [Category.assoc, Category.comp_id, Category.id_comp] using hm
    exact h1.trans (h2.trans (h3.trans h4))
  have : spaces.{u}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  exact areHomotopic_of_uliftFunctor_map (by rwa [uliftFunctor_map_shapeOverSpacesFun])

/-- Every vertex of `shapeOverSpacesOpToFun` is an accessible left exact functor `𝒮 ⟶ 𝒮`. -/
theorem isProSpace_shapeOverSpacesFun (v : rTopOverSpaces.{u} _⦋0⦌) :
    IsProSpace (shapeOverSpacesFun v) := by
  let q := overSpacesMorphism (rTopOverSpacesProjection.{u}.app (op ⦋0⦌) v)
  have h := areHomotopic_shapeOverSpacesFun v q
  have hPro := isProSpace_shapeFunctor q
  have : spaces.{u}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  refine ⟨(LeftExactInfinityCategories.isLeftExact_iff_of_areHomotopic
    admitsFiniteColimits_op_spaces h).2 hPro.isLeftExact, ?_⟩
  obtain ⟨κ, hκ⟩ := hPro.isAccessible
  exact ⟨κ, FilteredToposCartesianSections.isKappaContinuousOfSize_of_areHomotopic hκ h.symm⟩

/-! ### Step 5: Strict factorization through `Pro(𝒮)` and `coherentShapeFunctor` -/

private theorem shapeOverSpacesOpToFun_mem_proSpaceFunctors (d : SimplexCategoryᵒᵖ)
    (σ : (rTopOverSpaces.{u} : SSet.{u + 2}).op.obj d) :
    (shapeOverSpacesOpToFun.{u}.app d σ).down ∈ proSpaceFunctors.{u}.obj d := by
  intro k
  have hNat := ConcreteCategory.congr_hom (shapeOverSpacesOpToFun.{u}.naturality k.op) σ
  have hDown := (congrArg ULift.down hNat).symm
  change ((ihom spaces.{u}).obj spaces.{u}).map k.op (shapeOverSpacesOpToFun.{u}.app d σ).down =
    (shapeOverSpacesOpToFun.{u}.app (op ⦋0⦌) (rTopOverSpaces.{u}.op.map k.op σ)).down at hDown
  let v : rTopOverSpaces.{u} _⦋0⦌ := opObjEquiv (rTopOverSpaces.{u}.op.map k.op σ)
  have hv : rTopOverSpaces.{u}.op.map k.op σ = opObjEquiv.symm v := (Equiv.symm_apply_apply _ _).symm
  rw [hv, shapeOverSpacesOpToFun_app_vertex v] at hDown
  change proSpaceObjects (HomotopyCategory.mk (((ihom spaces.{u}).obj spaces.{u}).map k.op
    (shapeOverSpacesOpToFun.{u}.app d σ).down))
  rw [hDown]
  change IsProSpace ((functionSpaceVertexEquiv spaces.{u} spaces.{u}).symm
    (functionSpaceVertexEquiv spaces.{u} spaces.{u} (shapeOverSpacesFun v)))
  rw [Equiv.symm_apply_apply]
  exact isProSpace_shapeOverSpacesFun v

/-- The coherent functor `(RTop_{/𝒮})ᵒᵖ ⟶ (uliftFunctor).obj proSpaceFunctors`. -/
def shapeOverSpacesOp :
    (rTopOverSpaces.{u} : SSet.{u + 2}).op ⟶
      (SSet.uliftFunctor.{u + 2, u + 1}).obj (proSpaceFunctors.{u} : SSet.{u + 1}) :=
  liftULiftSubcomplex proSpaceFunctors.{u} shapeOverSpacesOpToFun.{u}
    shapeOverSpacesOpToFun_mem_proSpaceFunctors

theorem shapeOverSpacesOp_comp_ι :
    shapeOverSpacesOp.{u} ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map proSpaceFunctors.{u}.ι =
      shapeOverSpacesOpToFun.{u} :=
  liftULiftSubcomplex_comp_ι _ _ _

/-- **HTT Remark 7.1.6.6 (over `𝒮`).** The coherent ∞-functor `RTop_{/𝒮} ⟶ Pro(𝒮)` sending a
geometric morphism `q : X ⟶ 𝒮` to its shape `q_* q^* ∈ Pro(𝒮)` coherently across all simplices. -/
def shapeOverSpaces : rTopOverSpaces.{u} ⟶ proSpacesLifted.{u} :=
  SSet.opFunctorCompOpFunctorIso.inv.app rTopOverSpaces.{u} ≫
    SSet.opFunctor.map shapeOverSpacesOp.{u} ≫
    (uliftOpIso.{u + 1, u + 2} (proSpaceFunctors.{u} : SSet.{u + 1})).hom

/-- **HTT Remark 7.1.6.6.** The coherent shape functor of ∞-categories `RTop ⟶ Pro(𝒮)`, obtained
by composing `shapeOverSpaces : RTop_{/𝒮} ⟶ Pro(𝒮)` with the coherent section
`rTopOverSpacesSection : RTop ⟶ RTop_{/𝒮}` of the trivial Kan fibration `RTop_{/𝒮} ⟶ RTop`
(HTT Proposition 6.3.4.1). -/
def coherentShapeFunctor : (rTop.{u} : SSet.{u + 2}) ⟶ proSpacesLifted.{u} :=
  rTopOverSpacesSection.{u} ≫ shapeOverSpaces.{u}

/-- On vertices, `shapeOverSpaces` sends `v` to `proVertex (shapeOverSpacesFun v)`. -/
theorem shapeOverSpaces_app_vertex (v : rTopOverSpaces.{u} _⦋0⦌) :
    shapeOverSpaces.{u}.app (op ⦋0⦌) v =
      ULift.up (proVertex (shapeOverSpacesFun v) (isProSpace_shapeOverSpacesFun v)) := by
  apply congrArg ULift.up
  apply Subtype.ext
  exact congrArg ULift.down (shapeOverSpacesOpToFun_app_vertex v)

/-- On vertices, `coherentShapeFunctor` sends `x` to `proVertex (shapeOverSpacesFun (s x))`. -/
theorem coherentShapeFunctor_app_vertex (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    coherentShapeFunctor.{u}.app (op ⦋0⦌) x =
      ULift.up (proVertex (shapeOverSpacesFun (rTopOverSpacesSection.{u}.app (op ⦋0⦌) x))
        (isProSpace_shapeOverSpacesFun _)) :=
  shapeOverSpaces_app_vertex (rTopOverSpacesSection.{u}.app (op ⦋0⦌) x)

/-! ### Uniqueness up to homotopy -/

/-- **Uniqueness with respect to the section.** Any section `s : RTop ⟶ RTop_{/𝒮}` of
`rTopOverSpacesProjection` yields a coherent shape functor `s ≫ shapeOverSpaces` homotopic to
`coherentShapeFunctor`. -/
theorem areHomotopic_coherentShapeFunctor_of_section
    {s : (rTop.{u} : SSet.{u + 2}) ⟶ rTopOverSpaces.{u}}
    (hs : s ≫ rTopOverSpacesProjection.{u} = 𝟙 _) :
    AreHomotopic (s ≫ shapeOverSpaces.{u}) coherentShapeFunctor.{u} :=
  (areHomotopic_of_sections_rTopOverSpaces hs rTopOverSpacesSection_projection).comp_right
    shapeOverSpaces.{u}

private theorem exists_coherentHomotopy_shapeCocartesianLift
    (L' : (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} ⟶ rTopUniversalFibration.{u})
    (hL'_proj : L' ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u})
    (hL'_zero : leftCylinderEndpoint 0 shapeParam.{u} ≫ L' =
      fst spacesLifted.{u} rTopOverSpaces.{u}.op ≫
        rTopSpacesFiberComparison.{u} ≫
        pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u})
    (hL'_cocart : ∀ a : shapeParam.{u} _⦋0⦌,
      IsCocartesianEdge rTopUniversalProjection.{u}
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ L')) :
    ∃ K : shapeParam.{u} ⊗ SSet.coherentIso.{u + 2} ⟶ rTopUniversalFibration.{u},
      K ≫ rTopUniversalProjection.{u} = fst shapeParam.{u} SSet.coherentIso.{u + 2} ≫
        leftCylinderEndpoint 1 shapeParam.{u} ≫ shapeBaseCylinder.{u} ∧
      lift (𝟙 shapeParam.{u}) (SSet.const SSet.coherentIso.x₀) ≫ K =
        leftCylinderEndpoint 1 shapeParam.{u} ≫ shapeCocartesianLift.{u} ∧
      lift (𝟙 shapeParam.{u}) (SSet.const SSet.coherentIso.x₁) ≫ K =
        leftCylinderEndpoint 1 shapeParam.{u} ≫ L' := by
  let π := rTopUniversalProjection.{u}
  let hpOp : IsCartesianFibration (SSet.opFunctor.map π) :=
    isCocartesianFibration_rTopUniversalProjection.{u}
  let A := shapeParam.{u}
  let baseOp : (Δ[1] : SSet.{u + 2}) ⊗ A.op ⟶ ((rTop.{u} : SSet.{u + 2}).op).op :=
    (opCylinderIso A).hom ≫ SSet.opFunctor.map shapeBaseCylinder.{u}
  let L₁Op := (opCylinderIso A).hom ≫ SSet.opFunctor.map shapeCocartesianLift.{u}
  let L₂Op := (opCylinderIso A).hom ≫ SSet.opFunctor.map L'
  have hL₁_p : L₁Op ≫ SSet.opFunctor.map π = baseOp := by
    dsimp only [L₁Op, baseOp]; rw [Category.assoc, ← SSet.opFunctor.map_comp, shapeCocartesianLift_proj]
  have hL₂_p : L₂Op ≫ SSet.opFunctor.map π = baseOp := by
    dsimp only [L₂Op, baseOp]; rw [Category.assoc, ← SSet.opFunctor.map_comp, hL'_proj]
  have hEdgeOp (a : A.op _⦋0⦌) (f : (Δ[1] : SSet.{u + 2}) ⊗ A ⟶ rTopUniversalFibration.{u}) :
      lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ (opCylinderIso A).hom ≫ SSet.opFunctor.map f =
        opEdgeMap (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (opObjEquiv a)) ≫ f) := by
    unfold opEdgeMap
    rw [SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono (prodComparisonIso SSet.opFunctor Δ[1] A).hom).1
    rw [Category.assoc, opCylinderIso_hom_prodComparison]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, prodComparisonIso_hom,
        CartesianMonoidalCategory.prodComparison_fst]
      rw [← SSet.opFunctor.map_comp, lift_fst, SSet.opFunctor.map_id, Category.comp_id,
        lift_fst_assoc, Category.id_comp]
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, prodComparisonIso_hom,
        CartesianMonoidalCategory.prodComparison_snd]
      rw [← SSet.opFunctor.map_comp, lift_snd, lift_snd]
      apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro y; rfl
  have hCart₁ (a : A.op _⦋0⦌) :
      IsCartesianEdge (SSet.opFunctor.map π) (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ L₁Op) := by
    dsimp only [L₁Op]; rw [hEdgeOp]
    exact (isCartesianEdge_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).1
        ((isCocartesianEdge_iff_shared _ _).1 (isCocartesianEdge_shapeCocartesianLift _)))
  have hCart₂ (a : A.op _⦋0⦌) :
      IsCartesianEdge (SSet.opFunctor.map π) (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ L₂Op) := by
    dsimp only [L₂Op]; rw [hEdgeOp]
    exact (isCartesianEdge_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).1
        ((isCocartesianEdge_iff_shared _ _).1 (hL'_cocart _)))
  let s₀ := fst spacesLifted.{u} rTopOverSpaces.{u}.op ≫
    rTopSpacesFiberComparison.{u} ≫ pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u}
  have hEnd₁ : leftCylinderEndpoint 1 A.op ≫ L₁Op = SSet.opFunctor.map s₀ := by
    dsimp only [L₁Op]
    rw [← Category.assoc, leftCylinderEndpoint_one_opCylinderIso_hom, ← SSet.opFunctor.map_comp,
      leftCylinderEndpoint_zero_shapeCocartesianLift]
  have hEnd₂ : leftCylinderEndpoint 1 A.op ≫ L₂Op = SSet.opFunctor.map s₀ := by
    dsimp only [L₂Op]
    rw [← Category.assoc, leftCylinderEndpoint_one_opCylinderIso_hom, ← SSet.opFunctor.map_comp,
      hL'_zero]
  let Kconst : A.op ⊗ SSet.coherentIso.{u + 2} ⟶ rTopUniversalFibration.{u}.op :=
    fst A.op SSet.coherentIso.{u + 2} ≫ SSet.opFunctor.map s₀
  have hK_p : Kconst ≫ SSet.opFunctor.map π =
      fst A.op SSet.coherentIso.{u + 2} ≫ leftCylinderEndpoint 1 A.op ≫ baseOp := by
    dsimp only [Kconst]; rw [Category.assoc, ← hEnd₁, Category.assoc, hL₁_p]
  obtain ⟨HOp, hHOp_p, hHOp₀, hHOp₁, _⟩ :=
    exists_coherentHomotopy_of_two_cartesianCylinderLifts hpOp baseOp L₁Op L₂Op
      hL₁_p hL₂_p hCart₁ hCart₂ Kconst hK_p (by simp [Kconst, hEnd₁]) (by simp [Kconst, hEnd₂])
  let J := SSet.coherentIso.{u + 2}
  let eJ : J.op ≅ J := coherentIsoOpIso.{u + 2}
  have heJ₀ := opFunctor_map_const_coherentIsoOpIso.{u + 2} SSet.coherentIso.x₀
  have heJ₁ := opFunctor_map_const_coherentIsoOpIso.{u + 2} SSet.coherentIso.x₁
  let ff := SSet.opEquivalence.{u + 2}.fullyFaithfulFunctor
  let eAJ : (A ⊗ J).op ≅ A.op ⊗ J :=
    prodComparisonIso SSet.opFunctor A J ≪≫ tensorIso (Iso.refl A.op) eJ
  let K : A ⊗ J ⟶ rTopUniversalFibration.{u} :=
    ff.preimage (eAJ.hom ≫ leftCylinderEndpoint 0 (A.op ⊗ J) ≫ HOp)
  have hKMap : SSet.opFunctor.map K = eAJ.hom ≫ leftCylinderEndpoint 0 (A.op ⊗ J) ≫ HOp :=
    ff.map_preimage _
  refine ⟨K, ?_, ?_, ?_⟩
  · apply ff.map_injective
    change SSet.opFunctor.map (K ≫ π) = SSet.opFunctor.map _
    rw [SSet.opFunctor.map_comp, hKMap, Category.assoc, Category.assoc, hHOp_p]
    rw [← Category.assoc (leftCylinderEndpoint 0 _),
      show leftCylinderEndpoint 0 (A.op ⊗ J) ≫ ((Δ[1] : SSet.{u + 2}) ◁ fst A.op J) =
        fst A.op J ≫ leftCylinderEndpoint 0 A.op by
          apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const],
      Category.assoc]
    dsimp only [baseOp]
    rw [← Category.assoc (leftCylinderEndpoint 0 A.op), leftCylinderEndpoint_zero_opCylinderIso_hom,
      ← SSet.opFunctor.map_comp, SSet.opFunctor.map_comp (fst A J)]
    rw [← Category.assoc]
    refine congrArg (· ≫ SSet.opFunctor.map (leftCylinderEndpoint 1 A ≫ shapeBaseCylinder.{u})) ?_
    change ((prodComparisonIso SSet.opFunctor A J).hom ≫ (𝟙 A.op ⊗ₘ eJ.hom)) ≫ fst A.op J = _
    rw [Category.assoc, tensorHom_fst, Category.comp_id, prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_fst]
  · apply ff.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    rw [SSet.opFunctor.map_comp, hKMap, ← Category.assoc]
    have h0 : SSet.opFunctor.map (lift (𝟙 A) (SSet.const SSet.coherentIso.x₀)) ≫ eAJ.hom =
        lift (𝟙 A.op) (SSet.const SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · change (SSet.opFunctor.map (lift (𝟙 A) (SSet.const SSet.coherentIso.x₀)) ≫
          (prodComparisonIso SSet.opFunctor A J).hom ≫ (𝟙 A.op ⊗ₘ eJ.hom)) ≫ fst A.op J = _
        rw [Category.assoc, Category.assoc, tensorHom_fst, Category.comp_id,
          prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst,
          ← SSet.opFunctor.map_comp, lift_fst, SSet.opFunctor.map_id, lift_fst]
      · change (SSet.opFunctor.map (lift (𝟙 A) (SSet.const SSet.coherentIso.x₀)) ≫
          (prodComparisonIso SSet.opFunctor A J).hom ≫ (𝟙 A.op ⊗ₘ eJ.hom)) ≫ snd A.op J = _
        rw [Category.assoc, Category.assoc, tensorHom_snd,
          prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd_assoc,
          ← SSet.opFunctor.map_comp_assoc, lift_snd, lift_snd]
        have hc : (SSet.const (X := A) SSet.coherentIso.x₀) =
            stdSimplex.isTerminalObj₀.from A ≫ SSet.const SSet.coherentIso.x₀ := by
          simp [SSet.comp_const]
        rw [hc, SSet.opFunctor.map_comp, Category.assoc, heJ₀, ← Category.assoc, SSet.comp_const]
    rw [h0, ← Category.assoc (lift (𝟙 A.op) _),
      show lift (𝟙 A.op) (SSet.const SSet.coherentIso.x₀) ≫ leftCylinderEndpoint 0 (A.op ⊗ J) =
        leftCylinderEndpoint 0 A.op ≫ ((Δ[1] : SSet.{u + 2}) ◁ lift (𝟙 A.op) (SSet.const SSet.coherentIso.x₀)) by
          apply CartesianMonoidalCategory.hom_ext
          · rw [leftCylinderEndpoint, leftCylinderEndpoint, Category.assoc, Category.assoc,
              lift_fst, SSet.comp_const, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst]
          · simp only [leftCylinderEndpoint, Category.assoc, whiskerLeft_snd, lift_snd,
              lift_snd_assoc, Category.id_comp]; exact Category.comp_id _,
      Category.assoc, hHOp₀]
    dsimp only [L₁Op]
    rw [← Category.assoc, leftCylinderEndpoint_zero_opCylinderIso_hom, ← SSet.opFunctor.map_comp]
  · apply ff.map_injective
    change SSet.opFunctor.map _ = SSet.opFunctor.map _
    rw [SSet.opFunctor.map_comp, hKMap, ← Category.assoc]
    have h1 : SSet.opFunctor.map (lift (𝟙 A) (SSet.const SSet.coherentIso.x₁)) ≫ eAJ.hom =
        lift (𝟙 A.op) (SSet.const SSet.coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · change (SSet.opFunctor.map (lift (𝟙 A) (SSet.const SSet.coherentIso.x₁)) ≫
          (prodComparisonIso SSet.opFunctor A J).hom ≫ (𝟙 A.op ⊗ₘ eJ.hom)) ≫ fst A.op J = _
        rw [Category.assoc, Category.assoc, tensorHom_fst, Category.comp_id,
          prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst,
          ← SSet.opFunctor.map_comp, lift_fst, SSet.opFunctor.map_id, lift_fst]
      · change (SSet.opFunctor.map (lift (𝟙 A) (SSet.const SSet.coherentIso.x₁)) ≫
          (prodComparisonIso SSet.opFunctor A J).hom ≫ (𝟙 A.op ⊗ₘ eJ.hom)) ≫ snd A.op J = _
        rw [Category.assoc, Category.assoc, tensorHom_snd,
          prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd_assoc,
          ← SSet.opFunctor.map_comp_assoc, lift_snd, lift_snd]
        have hc : (SSet.const (X := A) SSet.coherentIso.x₁) =
            stdSimplex.isTerminalObj₀.from A ≫ SSet.const SSet.coherentIso.x₁ := by
          simp [SSet.comp_const]
        rw [hc, SSet.opFunctor.map_comp, Category.assoc, heJ₁, ← Category.assoc, SSet.comp_const]
    rw [h1, ← Category.assoc (lift (𝟙 A.op) _),
      show lift (𝟙 A.op) (SSet.const SSet.coherentIso.x₁) ≫ leftCylinderEndpoint 0 (A.op ⊗ J) =
        leftCylinderEndpoint 0 A.op ≫ ((Δ[1] : SSet.{u + 2}) ◁ lift (𝟙 A.op) (SSet.const SSet.coherentIso.x₁)) by
          apply CartesianMonoidalCategory.hom_ext
          · rw [leftCylinderEndpoint, leftCylinderEndpoint, Category.assoc, Category.assoc,
              lift_fst, SSet.comp_const, CartesianMonoidalCategory.whiskerLeft_fst, lift_fst]
          · simp only [leftCylinderEndpoint, Category.assoc, whiskerLeft_snd, lift_snd,
              lift_snd_assoc, Category.id_comp]; exact Category.comp_id _,
      Category.assoc, hHOp₁]
    dsimp only [L₂Op]
    rw [← Category.assoc, leftCylinderEndpoint_zero_opCylinderIso_hom, ← SSet.opFunctor.map_comp]

private theorem areHomotopic_shapeOverSpacesFiberMap_of_lifts
    (L' R' : (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} ⟶ rTopUniversalFibration.{u})
    (hL'_proj : L' ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u})
    (hL'_zero : leftCylinderEndpoint 0 shapeParam.{u} ≫ L' =
      fst spacesLifted.{u} rTopOverSpaces.{u}.op ≫
        rTopSpacesFiberComparison.{u} ≫
        pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u})
    (hL'_cocart : ∀ a : shapeParam.{u} _⦋0⦌,
      IsCocartesianEdge rTopUniversalProjection.{u}
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ L'))
    (hR'_proj : R' ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u})
    (hR'_one : leftCylinderEndpoint 1 shapeParam.{u} ≫ R' =
      leftCylinderEndpoint 1 shapeParam.{u} ≫ L')
    (hR'_cart : ∀ a : shapeParam.{u} _⦋0⦌,
      IsCartesianEdge rTopUniversalProjection.{u}
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ R'))
    (R'_fib : shapeParam.{u} ⟶ rTopSpacesFiber.{u})
    (hR'_fib : R'_fib ≫ pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u} =
      leftCylinderEndpoint 0 shapeParam.{u} ≫ R') :
    AreHomotopic shapeOverSpacesFiberMap.{u} R'_fib := by
  obtain ⟨K, hK_proj, hK₀, hK₁⟩ :=
    exists_coherentHomotopy_shapeCocartesianLift L' hL'_proj hL'_zero hL'_cocart
  obtain ⟨HR, hHR_proj, hHR₀, hHR₁, _⟩ :=
    exists_coherentHomotopy_of_two_cartesianCylinderLifts
      isCartesianFibration_rTopUniversalProjection.{u} shapeBaseCylinder.{u}
      shapeCartesianLift.{u} R' shapeCartesianLift_proj hR'_proj
      isCartesianEdge_shapeCartesianLift hR'_cart K hK_proj
      (hK₀.trans leftCylinderEndpoint_one_shapeCartesianLift.symm)
      (hK₁.trans hR'_one.symm)
  let HR₀ : shapeParam.{u} ⊗ SSet.coherentIso.{u + 2} ⟶ rTopSpacesFiber.{u} :=
    pullback.lift (leftCylinderEndpoint 0 (shapeParam.{u} ⊗ SSet.coherentIso.{u + 2}) ≫ HR)
      (stdSimplex.isTerminalObj₀.from _) (by
        rw [Category.assoc, hHR_proj, ← Category.assoc,
          leftCylinderEndpoint_zero_whiskerLeft_fst shapeParam.{u} SSet.coherentIso.{u + 2},
          Category.assoc, leftCylinderEndpoint_zero_shapeBaseCylinder, SSet.comp_const,
          SSet.comp_const])
  have := coherentIso_kanComplex.{u + 2}
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨HR₀, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, shapeOverSpacesFiberMap_fst, ← Category.assoc,
        lift_const_leftCylinderEndpoint_zero shapeParam.{u} SSet.coherentIso.{u + 2} SSet.coherentIso.x₀,
        Category.assoc, hHR₀]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hR'_fib, ← Category.assoc,
        lift_const_leftCylinderEndpoint_zero shapeParam.{u} SSet.coherentIso.{u + 2} SSet.coherentIso.x₁,
        Category.assoc, hHR₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Uniqueness with respect to the internal lifts.** Any alternative choice of coCartesian lift
`L'`, Cartesian lift `R'`, and fiber homotopy inverse `v'` yields a coherent functor
`rTopOverSpaces ⟶ proSpacesLifted` homotopic to `shapeOverSpaces`. -/
theorem areHomotopic_shapeOverSpaces_of_lifts
    (L' R' : (Δ[1] : SSet.{u + 2}) ⊗ shapeParam.{u} ⟶ rTopUniversalFibration.{u})
    (hL'_proj : L' ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u})
    (hL'_zero : leftCylinderEndpoint 0 shapeParam.{u} ≫ L' =
      fst spacesLifted.{u} rTopOverSpaces.{u}.op ≫
        rTopSpacesFiberComparison.{u} ≫
        pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u})
    (hL'_cocart : ∀ a : shapeParam.{u} _⦋0⦌,
      IsCocartesianEdge rTopUniversalProjection.{u}
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ L'))
    (hR'_proj : R' ≫ rTopUniversalProjection.{u} = shapeBaseCylinder.{u})
    (hR'_one : leftCylinderEndpoint 1 shapeParam.{u} ≫ R' =
      leftCylinderEndpoint 1 shapeParam.{u} ≫ L')
    (hR'_cart : ∀ a : shapeParam.{u} _⦋0⦌,
      IsCartesianEdge rTopUniversalProjection.{u}
        (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const a) ≫ R'))
    (R'_fib : shapeParam.{u} ⟶ rTopSpacesFiber.{u})
    (hR'_fib : R'_fib ≫ pullback.fst rTopUniversalProjection.{u} spacesRTopOpPoint.{u} =
      leftCylinderEndpoint 0 shapeParam.{u} ≫ R')
    (v' : rTopSpacesFiber.{u} ⟶ spacesLifted.{u})
    (hv' : AreHomotopic (rTopSpacesFiberComparison.{u} ≫ v') (𝟙 spacesLifted.{u}))
    (G : rTopOverSpaces.{u} ⟶ proSpacesLifted.{u})
    (hG : SSet.opFunctor.map (G ≫ (uliftOpIso.{u + 1, u + 2} (proSpaceFunctors.{u} : SSet.{u + 1})).inv) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (proSpaceFunctors.{u} : SSet.{u + 1})) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map proSpaceFunctors.{u}.ι =
        curry (R'_fib ≫ v') ≫ (uliftIhomIso.{u + 1, u + 2} spaces.{u} spaces.{u}).hom) :
    AreHomotopic G shapeOverSpaces.{u} := by
  have hFibHom : AreHomotopic shapeOverSpacesFiberMap.{u} R'_fib :=
    areHomotopic_shapeOverSpacesFiberMap_of_lifts L' R' hL'_proj hL'_zero hL'_cocart
      hR'_proj hR'_one hR'_cart R'_fib hR'_fib
  -- Step 3: `v' ≃ rTopSpacesFiberInverse`, hence `R'_fib ≫ v' ≃ shapeOverSpacesBifunctor`
  have hvEq : AreHomotopic v' rTopSpacesFiberInverse.{u} := by
    have h1 := (areHomotopic_rTopSpacesFiberInverse_comp_comparison.{u}.comp_right v').symm
    have h2 : AreHomotopic (rTopSpacesFiberInverse.{u} ≫ rTopSpacesFiberComparison.{u} ≫ v')
        rTopSpacesFiberInverse.{u} := by
      simpa only [Category.comp_id] using hv'.comp_left rTopSpacesFiberInverse.{u}
    have h3 : AreHomotopic v' (rTopSpacesFiberInverse.{u} ≫ rTopSpacesFiberComparison.{u} ≫ v') := by
      simpa only [Category.id_comp, Category.assoc] using h1
    exact h3.trans h2
  have hBiHom : AreHomotopic (R'_fib ≫ v') shapeOverSpacesBifunctor.{u} :=
    (hvEq.comp_left R'_fib).trans (hFibHom.symm.comp_right rTopSpacesFiberInverse.{u})
  have hCurryHom : AreHomotopic (curry (R'_fib ≫ v')) (curry shapeOverSpacesBifunctor.{u}) :=
    areHomotopic_curry hBiHom
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom spaces.{u}).obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hShapeOp :
      SSet.opFunctor.map (shapeOverSpaces.{u} ≫
          (uliftOpIso.{u + 1, u + 2} (proSpaceFunctors.{u} : SSet.{u + 1})).inv) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (proSpaceFunctors.{u} : SSet.{u + 1})) =
      shapeOverSpacesOp.{u} := by
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro σ; rfl
  refine areHomotopic_op_ulift_fullSubcategory proSpaceObjects.{u} G shapeOverSpaces.{u} ?_
  rw [hG, ← Category.assoc (SSet.opFunctor.map _), hShapeOp, shapeOverSpacesOp_comp_ι]
  exact hCurryHom.comp_right (uliftIhomIso.{u + 1, u + 2} spaces.{u} spaces.{u}).hom

end

end HigherToposTheory.ToposShape
