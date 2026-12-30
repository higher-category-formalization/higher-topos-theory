module

public import HigherToposTheory.Chapter7.CellLikePullback.FunctorToposAlgebraicProduct
public import HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion

import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.ToposSectionProperties
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import all HigherToposTheory.Chapter6.FunctorFamilies
import all HigherToposTheory.Chapter6.GeometricMorphismDuality
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackCospans

/-!
# Pullback square for functor ∞-topoi in `RTop`

For any small ∞-category `C : SSet.{u}` admitting finite limits with final object `c₁`, let
`K = U(Cᵒᵖ) : SSet.{u + 1}` with initial vertex `k₀ = U(c₁ᵒᵖ)`. For any geometric morphism
`p : GeometricMorphism.{u, u + 1} X Y` of ∞-topoi, this module constructs the strict commutative
square in `ProperGeometricMorphisms.rTop.{u}`:
```
  Fun(K, X) ──evalAtVertex k₀ X──> X
      │                            │
  (ihom K).map p_*                p_*
      v                            v
  Fun(K, Y) ──evalAtVertex k₀ Y──> Y
```
and proves unconditionally that it is a pullback square in `rTop.{u}`
(`isPullbackSquare_functorToposPullbackSquare`).

The proof transports `categoricalEquivalences_functorToposAlgebraicComparison` via single-morphism
adjoint duality (`areHomotopic_algebraicToGeometric_postcomp`) to a categorical equivalence
`Fun_*(Z, Fun(K, W)) ──≃──> Fun_*(Z, P(C)) ⊗ Fun_*(Z, W)` for every ∞-topos `W, Z`, passes to
maximal Kan cores (`hasSimplicialHomotopyInverse_functorToposCoreComparison`), compares pullbacks
over `geometricMorphismCore Z Y` using `hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations`
(with `γX := p.comp γY` so the fiber triangle commutes strictly), and concludes via
`isPullbackSquare_rTopSquare` and `isPullbackSquare_swap`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.ClosedComplementSubtopos (IsGeometricMorphism geometricMorphisms)
open HigherToposTheory.ClosedSubtoposPullback (geometricMorphismsPostcomp
  geometricMorphismsPostcomp_ι)
open HigherToposTheory.FilteredDiagonalBaseChange (diagonalFunctor isLeftExact_diagonalFunctor
  isInfinityTopos_functorSimplicialSet isQuasicategoryLeftAdjoint_ihom_map isLeftExact_ihom_map)
open HigherToposTheory.ProperGeometricMorphisms (rTop geometricMorphismCore
  geometricMorphismEdge squareTopEdge squareBottomEdge squareLeftEdge squareRightEdge)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal KanHomotopyCategory
    kanComplex_equivalenceCore kanFibration_pullback_snd leftCylinderEndpoint
    hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    isIso_kanHomotopyClass_of_isIso quasicategory_ulift_iff)
open LeanFormalizations.Quasicategories.KanHomotopyCategory
  (isIso_classOf_iff_hasSimplicialHomotopyInverse)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.CellLikePullback

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: Single-morphism adjoint duality `Fun^*(M, Y) ≃ Fun_*(Y, M)ᵒᵖ` -/

/-- The opposite of a final object `c₁` of `C` is initial in `U(Cᵒᵖ)`. -/
theorem isInitial_ulift_op_of_isFinal' {C : SSet.{u}} [C.Quasicategory]
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁) :
    LeanFormalizations.Quasicategories.IsInitial
      ((SSet.uliftFunctor.{u + 1, u}).obj C.op) (ULift.up (opObjEquiv.symm c₁)) := by
  rw [isInitial_ulift_iff, isInitial_iff_isFinal_op]
  let eIso : C.op.op ≅ C := SSet.opEquivalence.counitIso.app C
  have htriv :=
    (LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection c₁).1 hc₁
  rw [LeanFormalizations.Quasicategories.isFinal_iff_rlp_leftJoinExtensionsProjection]
  let p₀ : (Δ[0] : SSet.{u}) ⟶ C.op.op := SSet.const (opObjEquiv.symm (opObjEquiv.symm c₁))
  let p₁ : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c₁
  have hIso : Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p₀) ≅
      Arrow.mk (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection p₁) :=
    (LeanFormalizations.Quasicategories.leftJoinExtensionsArrow (Δ[0] : SSet.{u})).mapIso
      (Under.isoMk (f := Under.mk p₀) (g := Under.mk p₁) eIso (by rfl))
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff hIso).2 htriv

private theorem lift_const_ihom_ev {A B : SSet.{u}} (v : (functorSimplicialSet A B) _⦋0⦌) :
    lift (𝟙 A) (SSet.const v) ≫ (ihom.ev A).app B = functorSimplicialSetVertexEquiv A B v := by
  have hv : SSet.const v = stdSimplex.isTerminalObj₀.from A ≫ SSet.yonedaEquiv.symm v := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
  have h1 : lift (𝟙 A) (SSet.const v) =
      ((Iso.refl A ⊗ᵢ stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit) ≪≫ ρ_ A).inv ≫
        (A ◁ SSet.yonedaEquiv.symm v) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
    · rw [lift_snd, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, hv, ← Category.assoc]
      congr 1
  rw [h1, Category.assoc, ← uncurry_eq]
  rfl

private theorem lift_const_internalComp_eq_pre {A B C : SSet.{u}} (f : A ⟶ B) :
    lift (SSet.const ((functorSimplicialSetVertexEquiv A B).symm f)) (𝟙 (functorSimplicialSet B C)) ≫
        internalComp A B C =
      (pre f).app C := by
  apply uncurry_injective
  rw [uncurry_natural_left, ← Category.id_comp ((pre f).app C), uncurry_pre_app, uncurry_id_eq_ev]
  dsimp only [internalComp]
  rw [uncurry_curry, ← Category.assoc]
  congr 1

private theorem lift_internalComp_const_eq_ihom_map {A B C : SSet.{u}} (g : B ⟶ C) :
    lift (𝟙 (functorSimplicialSet A B)) (SSet.const ((functorSimplicialSetVertexEquiv B C).symm g)) ≫
        internalComp A B C =
      (ihom A).map g := by
  apply uncurry_injective
  rw [uncurry_natural_left, ← Category.id_comp ((ihom A).map g), uncurry_natural_right,
    uncurry_id_eq_ev]
  dsimp only [internalComp]
  rw [uncurry_curry, ← Category.assoc]
  have h1 : (A ◁ lift (𝟙 (functorSimplicialSet A B))
        (SSet.const ((functorSimplicialSetVertexEquiv B C).symm g))) ≫
      lift (lift (fst A _) (snd A _ ≫ fst _ _) ≫ (ihom.ev A).app B) (snd A _ ≫ snd _ _) =
      (ihom.ev A).app B ≫
        lift (𝟙 B) (SSet.const ((functorSimplicialSetVertexEquiv B C).symm g)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc]
      dsimp only [Functor.id_obj]
      rw [lift_fst, Category.comp_id, ← Category.assoc]
      have h2 : (A ◁ lift (𝟙 (functorSimplicialSet A B))
          (SSet.const ((functorSimplicialSetVertexEquiv B C).symm g))) ≫
          lift (fst A _) (snd A _ ≫ fst _ _) = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h2, Category.id_comp]
    · simp [SSet.comp_const]
  rw [h1, Category.assoc]
  exact congrArg ((ihom.ev A).app B ≫ ·)
    ((lift_const_ihom_ev ((functorSimplicialSetVertexEquiv B C).symm g)).trans
      (Equiv.apply_symm_apply _ _))

/-- Cancel `opFunctor.map` of a full subcategory inclusion from `AreHomotopic`. -/
private theorem areHomotopic_of_comp_op_fullSubcategory_ι {A Z : SSet.{u}} [Z.Quasicategory]
    {S : Z.Subcomplex} (hS : ∃ P, S = fullSubcategory Z P)
    {u v : A ⟶ (S : SSet.{u}).op}
    (h : AreHomotopic (u ≫ SSet.opFunctor.map S.ι) (v ≫ SSet.opFunctor.map S.ι)) :
    AreHomotopic u v := by
  let : (S : SSet.{u}).Quasicategory := by obtain ⟨P, rfl⟩ := hS; exact fullSubcategory_quasicategory P
  let : (S : SSet.{u}).op.Quasicategory := quasicategory_op
  let : (opFunctor.obj (S : SSet.{u}).op).Quasicategory := quasicategory_op
  let : Z.op.Quasicategory := quasicategory_op
  let eS := SSet.opFunctorCompOpFunctorIso.app (S : SSet.{u})
  let eZ := SSet.opFunctorCompOpFunctorIso.app Z
  have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality S.ι
  change SSet.opFunctor.map (SSet.opFunctor.map S.ι) ≫ eZ.hom = eS.hom ≫ S.ι at hnat
  have hop : AreHomotopic ((SSet.opFunctor.map u ≫ eS.hom) ≫ S.ι)
      ((SSet.opFunctor.map v ≫ eS.hom) ≫ S.ι) := by
    have h1 := h.op.comp_right eZ.hom
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc, Category.assoc, hnat,
      ← Category.assoc, ← Category.assoc] at h1
    exact h1
  have h2 : AreHomotopic (SSet.opFunctor.map u ≫ eS.hom) (SSet.opFunctor.map v ≫ eS.hom) :=
    SliceClassification.areHomotopic_of_comp_fullSubcategory_ι hS hop
  have h3 : AreHomotopic (SSet.opFunctor.map u) (SSet.opFunctor.map v) := by
    have h' := h2.comp_right eS.inv
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  have h4 := h3.op
  let eA := SSet.opFunctorCompOpFunctorIso.app A
  let eSop := SSet.opFunctorCompOpFunctorIso.app (S : SSet.{u}).op
  have hu : u = eA.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map u) ≫ eSop.hom := by
    have hn := SSet.opFunctorCompOpFunctorIso.hom.naturality u
    change SSet.opFunctor.map (SSet.opFunctor.map u) ≫ eSop.hom = eA.hom ≫ u at hn
    rw [hn, Iso.inv_hom_id_assoc]
  have hv : v = eA.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map v) ≫ eSop.hom := by
    have hn := SSet.opFunctorCompOpFunctorIso.hom.naturality v
    change SSet.opFunctor.map (SSet.opFunctor.map v) ≫ eSop.hom = eA.hom ≫ v at hn
    rw [hn, Iso.inv_hom_id_assoc]
  rw [hu, hv]
  exact (h4.comp_right eSop.hom).comp_left eA.inv

/-- **Single-morphism adjoint duality.** Given a geometric pushforward `g : M ⟶ X` with left
adjoint `f : X ⟶ M`, any chosen duality equivalences `ΦMY : Fun^*(M, Y) ⟶ Fun_*(Y, M)ᵒᵖ` and
`ΦXY : Fun^*(X, Y) ⟶ Fun_*(Y, X)ᵒᵖ` intertwine `algebraicPrecomp f` with
`(geometricMorphismsPostcomp Y hg)ᵒᵖ` up to homotopy. -/
private theorem areHomotopic_algebraicToGeometric_postcomp
    {M X Y : SSet.{u}} [M.Quasicategory] [X.Quasicategory] [Y.Quasicategory]
    {g : M ⟶ X} (hg : IsGeometricMorphism g)
    {f : X ⟶ M} (hf : IsAlgebraicMorphismMap f) (hadj : IsQuasicategoryLeftAdjoint f g)
    {sMY : (FunLeft M Y : SSet.{u}) ⟶ Paired M Y}
    (hsMY : sMY ≫ leftEndpoint M Y = 𝟙 _)
    {ΦMY : (algebraicMorphisms M Y : SSet.{u}) ⟶ (geometricMorphisms Y M : SSet.{u}).op}
    (hΦMY : algebraicToFunLeft M Y ≫ sMY ≫ rightEndpoint M Y =
      ΦMY ≫ SSet.opFunctor.map (geometricToFunRight Y M))
    {sXY : (FunLeft X Y : SSet.{u}) ⟶ Paired X Y}
    (hsXY : sXY ≫ leftEndpoint X Y = 𝟙 _)
    {ΦXY : (algebraicMorphisms X Y : SSet.{u}) ⟶ (geometricMorphisms Y X : SSet.{u}).op}
    (hΦXY : algebraicToFunLeft X Y ≫ sXY ≫ rightEndpoint X Y =
      ΦXY ≫ SSet.opFunctor.map (geometricToFunRight Y X)) :
    AreHomotopic
      (ΦMY ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Y hg))
      (algebraicPrecomp (Z := Y) f hf ≫ ΦXY) := by
  let : (algebraicMorphisms M Y : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory M Y
  let : (algebraicMorphisms X Y : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory X Y
  let : (geometricMorphisms Y M : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory Y M
  let : (geometricMorphisms Y X : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory Y X
  let : (geometricMorphisms Y M : SSet.{u}).op.Quasicategory := quasicategory_op
  let : (geometricMorphisms Y X : SSet.{u}).op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet X Y).Quasicategory := functorSimplicialSet_quasicategory X Y
  let : (functorSimplicialSet Y X).Quasicategory := functorSimplicialSet_quasicategory Y X
  let vg : (geometricMorphisms M X : SSet.{u}) _⦋0⦌ :=
    ⟨(functorSimplicialSetVertexEquiv M X).symm g,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change IsGeometricMorphism (functorSimplicialSetVertexEquiv M X
          ((functorSimplicialSetVertexEquiv M X).symm g))
        rw [Equiv.apply_symm_apply]
        exact hg)⟩
  let e : (Δ[0] : SSet.{u}) ⟶ (geometricMorphisms M X : SSet.{u}) := SSet.yonedaEquiv.symm vg
  obtain ⟨eL, p, hpL, hpR⟩ := exists_paired_of_geometric e
  let pt0 : (Δ[0] : SSet.{u}).op _⦋0⦌ := SSet.opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)
  let vf' : (algebraicMorphisms X M : SSet.{u}) _⦋0⦌ := eL.app (op ⦋0⦌) pt0
  let f' : X ⟶ M := algebraicVertexFunctor vf'
  have hf' : IsAlgebraicMorphismMap f' := (mem_fullSubcategory_obj_zero _ _).1 vf'.property
  have hf'_adj : IsQuasicategoryLeftAdjoint f' g := by
    let q0 : (Paired X M) _⦋0⦌ := p.app (op ⦋0⦌) pt0
    have h0 := Families.adjoint_at q0.property (𝟙 (Δ[0] : SSet.{u}))
    have hql : q0.val.left = SSet.yonedaEquiv.symm ((eL ≫ algebraicToFunLeft X M).app (op ⦋0⦌) pt0) := by
      rw [← leftEndpoint_app_yoneda q0]
      change SSet.yonedaEquiv.symm ((p ≫ leftEndpoint X M).app (op ⦋0⦌) pt0) = _
      rw [hpL]
    have hqr : q0.val.right =
        SSet.yonedaEquiv.symm ((SSet.opFunctor.map (e ≫ geometricToFunRight M X)).app (op ⦋0⦌) pt0) := by
      rw [← rightEndpoint_app_yoneda q0]
      change SSet.yonedaEquiv.symm ((p ≫ rightEndpoint X M).app (op ⦋0⦌) pt0) = _
      rw [hpR]
    have hleft : leftAt q0.val.left (𝟙 (Δ[0] : SSet.{u})) = f' := by
      change δ₀ X ≫ leftFamily q0.val.left = _
      rw [leftFamily, ← vert_decode, hql, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      change functorSimplicialSetVertexEquiv X M
        ((eL ≫ algebraicToFunLeft X M ≫ (FunLeft X M).ι).app (op ⦋0⦌) pt0) = _
      rw [algebraicToFunLeft_ι]
      rfl
    have hright : rightAt q0.val.right (𝟙 (Δ[0] : SSet.{u})) = g := by
      let τ : (Δ[0] : SSet.{u}).op ⟶ functorSimplicialSet M X :=
        SSet.opFunctor.map q0.val.right ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom ≫
          (FunRight M X).ι
      have hr : rightAt q0.val.right (𝟙 (Δ[0] : SSet.{u})) = δ₀ M ≫ uncurry (opPoint ≫ τ) := by
        unfold rightAt
        rw [SSet.opFunctor.map_id, Category.comp_id, rightFamily, uncurry_natural_left,
          ← Category.assoc]
        have hat : atPoint M opPoint.{u} = δ₀ M ≫ (M ◁ opPoint.{u}) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [δ₀, atPoint_fst]
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
            have h1 : atPoint M opPoint.{u} ≫ snd M (Δ[0] : SSet.{u}).op =
                stdSimplex.isTerminalObj₀.from M ≫ opPoint.{u} :=
              CartesianMonoidalCategory.lift_snd _ _
            have h2 : δ₀ M ≫ snd M Pt = stdSimplex.isTerminalObj₀.from M :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [h1, ← Category.assoc, h2]
        rw [hat, Category.assoc, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left]
        rfl
      rw [hr, ← vert_decode (opPoint ≫ τ)]
      have hp0 : SSet.opObjEquiv (SSet.yonedaEquiv opPoint.{u}) =
          SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
        apply SSet.yonedaEquiv.symm.injective
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have h1 : SSet.yonedaEquiv (opPoint ≫ τ) =
          (SSet.opObjEquiv (SSet.yonedaEquiv q0.val.right)).val := by
        change (SSet.opObjEquiv (q0.val.right.app (op ⦋0⦌)
          (SSet.opObjEquiv (SSet.yonedaEquiv opPoint)))).val = _
        rw [hp0]; rfl
      rw [h1, hqr, Equiv.apply_symm_apply]
      have hv : (SSet.opObjEquiv ((SSet.opFunctor.map (e ≫ geometricToFunRight M X)).app
          (op ⦋0⦌) pt0)).val = (functorSimplicialSetVertexEquiv M X).symm g := by
        change (e ≫ geometricToFunRight M X ≫ (FunRight M X).ι).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = _
        rw [geometricToFunRight_ι]
        change (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val = _
        have he0 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = vg := by
          change SSet.yonedaEquiv e = vg
          exact Equiv.apply_symm_apply _ _
        rw [he0]
      rw [hv, Equiv.apply_symm_apply]
    rwa [hleft, hright] at h0
  have hf'_hom : AreHomotopic f' f := hf'_adj.areHomotopic_leftAdjoint_of_universe hadj
  obtain ⟨q, hqL, hqR⟩ := exists_composePaired p (algebraicToFunLeft M Y ≫ sMY)
  let A := (algebraicMorphisms M Y : SSet.{u})
  let i0 : A ⟶ (Δ[0] : SSet.{u}).op ⊗ A := lift (SSet.const pt0) (𝟙 A)
  let q₀ : A ⟶ Paired X Y := i0 ≫ q
  let q' : A ⟶ Paired X Y := algebraicPrecomp (Z := Y) f' hf' ≫ algebraicToFunLeft X Y ≫ sXY
  have hSameLeft : q₀ ≫ leftEndpoint X Y = q' ≫ leftEndpoint X Y := by
    apply (cancel_mono (FunLeft X Y).ι).1
    rw [Category.assoc, Category.assoc, hqL]
    have hq'L : q' ≫ leftEndpoint X Y ≫ (FunLeft X Y).ι =
        (algebraicMorphisms M Y).ι ≫ (pre f').app Y := by
      dsimp only [q']
      rw [Category.assoc, Category.assoc, ← Category.assoc sXY, hsXY, Category.id_comp,
        algebraicToFunLeft_ι, algebraicPrecomp_ι]
    rw [Category.assoc q', hq'L, ← Category.assoc i0, CartesianMonoidalCategory.comp_lift]
    have hL1 : i0 ≫ fst (Δ[0] : SSet.{u}).op A ≫ p ≫ leftEndpoint X M ≫ (FunLeft X M).ι =
        SSet.const ((functorSimplicialSetVertexEquiv X M).symm f') := by
      dsimp only [i0]
      rw [lift_fst_assoc, ← Category.assoc p, hpL, Category.assoc, algebraicToFunLeft_ι,
        SSet.const_comp]
      congr 1
      change vf'.val = (functorSimplicialSetVertexEquiv X M).symm
        (functorSimplicialSetVertexEquiv X M vf'.val)
      rw [Equiv.symm_apply_apply]
    have hL2 : i0 ≫ snd (Δ[0] : SSet.{u}).op A ≫ (algebraicToFunLeft M Y ≫ sMY) ≫
        leftEndpoint M Y ≫ (FunLeft M Y).ι = (algebraicMorphisms M Y).ι := by
      dsimp only [i0]
      rw [lift_snd_assoc, Category.id_comp, Category.assoc (algebraicToFunLeft M Y),
        ← Category.assoc sMY, hsMY, Category.id_comp, algebraicToFunLeft_ι]
    rw [hL1, hL2]
    have hfact : lift (SSet.const ((functorSimplicialSetVertexEquiv X M).symm f'))
        (algebraicMorphisms M Y).ι =
        (algebraicMorphisms M Y).ι ≫
          lift (SSet.const ((functorSimplicialSetVertexEquiv X M).symm f'))
            (𝟙 (functorSimplicialSet M Y)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [hfact, Category.assoc, lift_const_internalComp_eq_pre]
  have hHomRight : AreHomotopic (q₀ ≫ rightEndpoint X Y) (q' ≫ rightEndpoint X Y) :=
    two_maps_same_leftEndpoint_homotopic hSameLeft
  have hq'_right : q' ≫ rightEndpoint X Y =
      (algebraicPrecomp (Z := Y) f' hf' ≫ ΦXY) ≫ SSet.opFunctor.map (geometricToFunRight Y X) := by
    dsimp only [q']
    rw [Category.assoc, Category.assoc, hΦXY, Category.assoc]
  have hq₀_right : q₀ ≫ rightEndpoint X Y =
      (ΦMY ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Y hg)) ≫
        SSet.opFunctor.map (geometricToFunRight Y X) := by
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    apply (cancel_mono ((SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫
      (FunRight Y X).ι)).1
    have hNatFR := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricToFunRight Y X)
    change SSet.opFunctor.map (SSet.opFunctor.map (geometricToFunRight Y X)) ≫
      (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom =
      (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y X : SSet.{u})).hom ≫
        geometricToFunRight Y X at hNatFR
    have hNatPost := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricMorphismsPostcomp Y hg)
    change SSet.opFunctor.map (SSet.opFunctor.map (geometricMorphismsPostcomp Y hg)) ≫
      (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y X : SSet.{u})).hom =
      (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
        geometricMorphismsPostcomp Y hg at hNatPost
    have hRHS : SSet.opFunctor.map ((ΦMY ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Y hg)) ≫
        SSet.opFunctor.map (geometricToFunRight Y X)) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫ (FunRight Y X).ι =
        SSet.opFunctor.map ΦMY ≫
          (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
          (geometricMorphisms Y M).ι ≫ (ihom Y).map g := by
      rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
        ← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hNatFR,
        Category.assoc, geometricToFunRight_ι,
        ← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hNatPost,
        Category.assoc, geometricMorphismsPostcomp_ι]
    have hLHS : SSet.opFunctor.map (q₀ ≫ rightEndpoint X Y) ≫
        (SSet.opFunctorCompOpFunctorIso.app (FunRight Y X : SSet.{u})).hom ≫ (FunRight Y X).ι =
        SSet.opFunctor.map ΦMY ≫
          (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
          (geometricMorphisms Y M).ι ≫ (ihom Y).map g := by
      dsimp only [q₀]
      rw [Category.assoc, SSet.opFunctor.map_comp, Category.assoc, hqR, ← Category.assoc,
        ← Category.assoc]
      have hpair : SSet.opFunctor.map i0 ≫ (opTensorIso (Δ[0] : SSet.{u}).op A).hom ≫
          lift
            (snd (Δ[0] : SSet.{u}).op.op A.op ≫
              SSet.opFunctor.map ((algebraicToFunLeft M Y ≫ sMY) ≫ rightEndpoint M Y) ≫
              (SSet.opFunctorCompOpFunctorIso.app (FunRight Y M : SSet.{u})).hom ≫ (FunRight Y M).ι)
            (fst (Δ[0] : SSet.{u}).op.op A.op ≫
              SSet.opFunctor.map (p ≫ rightEndpoint X M) ≫
              (SSet.opFunctorCompOpFunctorIso.app (FunRight M X : SSet.{u})).hom ≫ (FunRight M X).ι) =
          (SSet.opFunctor.map ΦMY ≫
            (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
            (geometricMorphisms Y M).ι) ≫
          lift (𝟙 (functorSimplicialSet Y M))
            (SSet.const ((functorSimplicialSetVertexEquiv M X).symm g)) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, lift_fst, Category.assoc, Category.assoc, lift_fst]
          have hcompId : (SSet.opFunctor.map ΦMY ≫
              (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
              (geometricMorphisms Y M).ι) ≫ 𝟙 (functorSimplicialSet Y M) =
              SSet.opFunctor.map ΦMY ≫
              (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
              (geometricMorphisms Y M).ι := Category.comp_id _
          rw [hcompId]
          have hsnd : (SSet.opFunctor.map i0 ≫ (opTensorIso (Δ[0] : SSet.{u}).op A).hom) ≫
              snd (Δ[0] : SSet.{u}).op.op A.op = 𝟙 A.op := by
            rw [Category.assoc]
            dsimp only [opTensorIso]
            rw [lift_snd, ← SSet.opFunctor.map_comp]
            dsimp only [i0]
            rw [lift_snd, SSet.opFunctor.map_id]
          rw [← Category.assoc (SSet.opFunctor.map i0), ← Category.assoc (SSet.opFunctor.map i0 ≫ _),
            hsnd, Category.id_comp, hΦMY, SSet.opFunctor.map_comp, Category.assoc]
          have hnatM := SSet.opFunctorCompOpFunctorIso.hom.naturality (geometricToFunRight Y M)
          change SSet.opFunctor.map (SSet.opFunctor.map (geometricToFunRight Y M)) ≫
            (SSet.opFunctorCompOpFunctorIso.app (FunRight Y M : SSet.{u})).hom =
            (SSet.opFunctorCompOpFunctorIso.app (geometricMorphisms Y M : SSet.{u})).hom ≫
              geometricToFunRight Y M at hnatM
          rw [← Category.assoc _ (SSet.opFunctorCompOpFunctorIso.app _).hom, hnatM,
            Category.assoc, geometricToFunRight_ι]
        · rw [Category.assoc, Category.assoc, lift_snd, Category.assoc, Category.assoc, lift_snd,
            SSet.comp_const, SSet.comp_const]
          have hfst : (SSet.opFunctor.map i0 ≫ (opTensorIso (Δ[0] : SSet.{u}).op A).hom) ≫
              fst (Δ[0] : SSet.{u}).op.op A.op = SSet.const (SSet.opObjEquiv.symm pt0) := by
            rw [Category.assoc]
            dsimp only [opTensorIso]
            rw [lift_fst, ← SSet.opFunctor.map_comp]
            dsimp only [i0]
            rw [lift_fst]
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
          rw [← Category.assoc (SSet.opFunctor.map i0), ← Category.assoc (SSet.opFunctor.map i0 ≫ _),
            hfst, hpR]
          have hnatMX := SSet.opFunctorCompOpFunctorIso.hom.naturality (e ≫ geometricToFunRight M X)
          change SSet.opFunctor.map (SSet.opFunctor.map (e ≫ geometricToFunRight M X)) ≫
            (SSet.opFunctorCompOpFunctorIso.app (FunRight M X : SSet.{u})).hom =
            (SSet.opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).hom ≫
              e ≫ geometricToFunRight M X at hnatMX
          have hmid : SSet.opFunctor.map (SSet.opFunctor.map (e ≫ geometricToFunRight M X)) ≫
              (SSet.opFunctorCompOpFunctorIso.app (FunRight M X : SSet.{u})).hom ≫
              (FunRight M X).ι =
              (SSet.opFunctorCompOpFunctorIso.app (Δ[0] : SSet.{u})).hom ≫
                e ≫ (geometricMorphisms M X).ι := by
            rw [← Category.assoc, hnatMX, Category.assoc, Category.assoc, geometricToFunRight_ι]
          rw [hmid, SSet.const_comp]
          congr 1
      rw [Category.assoc (SSet.opFunctor.map i0), hpair, Category.assoc, Category.assoc,
        Category.assoc, lift_internalComp_const_eq_ihom_map]
    change SSet.opFunctor.map (q₀ ≫ rightEndpoint X Y) ≫ _ =
      SSet.opFunctor.map ((ΦMY ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Y hg)) ≫
        SSet.opFunctor.map (geometricToFunRight Y X)) ≫ _
    rw [hLHS, hRHS]
  rw [hq₀_right, hq'_right] at hHomRight
  have hOnBase : AreHomotopic
      ((ΦMY ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Y hg)) ≫
        SSet.opFunctor.map (geometricMorphisms Y X).ι)
      ((algebraicPrecomp (Z := Y) f' hf' ≫ ΦXY) ≫
        SSet.opFunctor.map (geometricMorphisms Y X).ι) := by
    have h := hHomRight.comp_right (SSet.opFunctor.map (FunRight Y X).ι)
    simpa only [Category.assoc, ← SSet.opFunctor.map_comp, geometricToFunRight_ι] using h
  have h1 : AreHomotopic (ΦMY ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Y hg))
      (algebraicPrecomp (Z := Y) f' hf' ≫ ΦXY) :=
    areHomotopic_of_comp_op_fullSubcategory_ι ⟨_, rfl⟩ hOnBase
  have h2 : AreHomotopic (algebraicPrecomp (Z := Y) f' hf') (algebraicPrecomp (Z := Y) f hf) := by
    apply SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
    rw [algebraicPrecomp_ι, algebraicPrecomp_ι]
    let : (functorSimplicialSet X Y).Quasicategory := functorSimplicialSet_quasicategory X Y
    let : (functorSimplicialSet M Y).Quasicategory := functorSimplicialSet_quasicategory M Y
    -- Transport `AreHomotopic f' f` along `pre _ .app Y` via a coherentIso cylinder
    let J := SSet.coherentIso.{u}
    let : J.KanComplex := coherentIso_kanComplex
    obtain ⟨H, hH₀, hH₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hf'_hom
    let H' : (algebraicMorphisms M Y : SSet.{u}) ⊗ J ⟶ functorSimplicialSet X Y :=
      curry (lift (lift (fst X _) (snd X _ ≫ snd _ _) ≫ H)
        (snd X _ ≫ fst _ _ ≫ (algebraicMorphisms M Y).ι) ≫ (ihom.ev M).app Y)
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨H', ?_, ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, uncurry_eq, ← Category.assoc,
        ← Category.assoc, ← Category.assoc (f' ▷ _)]
      refine congrArg (· ≫ (ihom.ev M).app Y) ?_
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, F⟩
        exact ConcreteCategory.congr_hom (congr_app hH₀ d) x
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, F⟩; rfl
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, uncurry_eq, ← Category.assoc,
        ← Category.assoc, ← Category.assoc (f ▷ _)]
      refine congrArg (· ≫ (ihom.ev M).app Y) ?_
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, F⟩
        exact ConcreteCategory.congr_hom (congr_app hH₁ d) x
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, F⟩; rfl
  exact h1.trans (h2.comp_right ΦXY)

/-! ### Part 2: Geometric and Kan-core product equivalence for `Fun(K, W)` -/

private theorem fibration_snd_of_kanComplex (A B : SSet.{u}) [A.KanComplex] :
    Fibration (snd A B) := by
  have hPb : IsPullback (fst A B) (snd A B) (terminal.from A) (terminal.from B) := by
    have w : fst A B ≫ terminal.from A = snd A B ≫ terminal.from B := terminal.hom_ext _ _
    apply IsPullback.of_isLimit' ⟨w⟩
    refine PullbackCone.IsLimit.mk w (fun s ↦ lift s.fst s.snd)
      (fun _ ↦ lift_fst _ _) (fun _ ↦ lift_snd _ _) fun s m h₁ h₂ ↦ ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [h₁, lift_fst]
    · rw [h₂, lift_snd]
  exact (SSet.modelCategoryQuillen.fibration_iff (snd A B)).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback hPb
      ((SSet.modelCategoryQuillen.fibration_iff (terminal.from A)).1 inferInstance))

private theorem kanComplex_prod (A B : SSet.{u}) [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex := by
  let : Fibration (snd A B) := fibration_snd_of_kanComplex A B
  exact isFibrant_of_fibration (snd A B)

/-- The maximal Kan subcomplex of a product of quasicategories is strictly isomorphic to the
product of their maximal Kan subcomplexes. -/
private def equivalenceCoreProdIso (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (equivalenceCore (A ⊗ B) : SSet.{u}) ≅
      (equivalenceCore A : SSet.{u}) ⊗ (equivalenceCore B : SSet.{u}) :=
  let : (A ⊗ B).Quasicategory := quasicategory_of_innerFibration (snd A B)
  let : (equivalenceCore A : SSet.{u}).KanComplex := kanComplex_equivalenceCore A
  let : (equivalenceCore B : SSet.{u}).KanComplex := kanComplex_equivalenceCore B
  let : ((equivalenceCore A : SSet.{u}) ⊗ (equivalenceCore B : SSet.{u})).KanComplex :=
    kanComplex_prod _ _
  have hinv : ((equivalenceCoreLiftEquiv ((equivalenceCore A : SSet.{u}) ⊗
      (equivalenceCore B : SSet.{u})) (A ⊗ B)).symm
      ((equivalenceCore A).ι ⊗ₘ (equivalenceCore B).ι)) ≫ (equivalenceCore (A ⊗ B)).ι =
      (equivalenceCore A).ι ⊗ₘ (equivalenceCore B).ι :=
    (equivalenceCoreLiftEquiv _ (A ⊗ B)).apply_symm_apply _
  { hom := lift (equivalenceCoreMap (fst A B)) (equivalenceCoreMap (snd A B))
    inv := (equivalenceCoreLiftEquiv _ (A ⊗ B)).symm
      ((equivalenceCore A).ι ⊗ₘ (equivalenceCore B).ι)
    hom_inv_id := by
      apply (cancel_mono (equivalenceCore (A ⊗ B)).ι).1
      rw [Category.assoc, hinv, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, equivalenceCoreMap_ι]
      · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, equivalenceCoreMap_ι]
    inv_hom_id := by
      apply CartesianMonoidalCategory.hom_ext
      · apply (cancel_mono (equivalenceCore A).ι).1
        rw [Category.assoc, Category.assoc, lift_fst_assoc, equivalenceCoreMap_ι,
          ← Category.assoc, hinv, tensorHom_fst, Category.id_comp]
      · apply (cancel_mono (equivalenceCore B).ι).1
        rw [Category.assoc, Category.assoc, lift_snd_assoc, equivalenceCoreMap_ι,
          ← Category.assoc, hinv, tensorHom_snd, Category.id_comp] }

/-- Geometric product equivalence: for any small finitely complete `C` with final object `c₁`,
`K = U(Cᵒᵖ)`, `k₀ = U(c₁ᵒᵖ)`, any ∞-topoi `W, Z`, and `γW : W ⟶ 𝒮`, postcomposition with
`(ihom K).map γW.pushforward : Fun(K, W) ⟶ P(C)` and `evalAtVertex k₀ W : Fun(K, W) ⟶ W`
induces a categorical equivalence `Fun_*(Z, Fun(K, W)) ──≃──> Fun_*(Z, P(C)) ⊗ Fun_*(Z, W)`. -/
theorem categoricalEquivalences_functorToposGeometricComparison
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {W Z : SSet.{u + 1}} (γW : GeometricMorphism.{u, u + 1} W spaces.{u})
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (hπ₁ : IsGeometricMorphism ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map γW.pushforward))
    (hπ₂ : IsGeometricMorphism (evalAtVertex (ULift.up (opObjEquiv.symm c₁) :
      ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌) W)) :
    SSet.categoricalEquivalences
      (lift (geometricMorphismsPostcomp Z hπ₁) (geometricMorphismsPostcomp Z hπ₂)) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let k₀ : K _⦋0⦌ := ULift.up (opObjEquiv.symm c₁)
  let : W.Quasicategory := γW.sourceTopos.quasicategory
  let : Z.Quasicategory := hZ.quasicategory
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj W).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (algebraicMorphisms ((ihom K).obj W) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (algebraicMorphisms (printedPresheaves C) Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (algebraicMorphisms W Z : SSet.{u + 1}).Quasicategory :=
    algebraicMorphisms_quasicategory _ _
  let : (geometricMorphisms Z ((ihom K).obj W) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Z W : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}).op.Quasicategory :=
    quasicategory_op
  let : (geometricMorphisms Z W : SSet.{u + 1}).op.Quasicategory := quasicategory_op
  let : ((geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}).op ⊗
      (geometricMorphisms Z W : SSet.{u + 1}).op).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  -- Choose duality sections for `Fun(K, W)`, `P(C)`, and `W`
  obtain ⟨sKW, hsKW, -⟩ := TwistedAttachment.relativeComparison
    (⊥ : (FunLeft ((ihom K).obj W) Z : SSet.{u + 1}).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨ΦKW, hΦKW, hEqKW, _⟩ := exists_algebraicToGeometricEquivalence_of_section sKW hsKW
  obtain ⟨sPC, hsPC, -⟩ := TwistedAttachment.relativeComparison
    (⊥ : (FunLeft (printedPresheaves C) Z : SSet.{u + 1}).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨ΦPC, hΦPC, hEqPC, _⟩ := exists_algebraicToGeometricEquivalence_of_section sPC hsPC
  obtain ⟨sW, hsW, -⟩ := TwistedAttachment.relativeComparison
    (⊥ : (FunLeft W Z : SSet.{u + 1}).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨ΦW, hΦW, hEqW, _⟩ := exists_algebraicToGeometricEquivalence_of_section sW hsW
  have hk₀ := isInitial_ulift_op_of_isFinal' hc₁
  have hf₁ : IsAlgebraicMorphismMap ((ihom K).map γW.inverseImage) :=
    ⟨⟨(ihom K).map γW.pushforward, isQuasicategoryLeftAdjoint_ihom_map γW.adjunction K⟩,
      isLeftExact_ihom_map γW.targetTopos.admitsFiniteColimits_op γW.leftExact⟩
  have hf₂ : IsAlgebraicMorphismMap (diagonalFunctor K W) :=
    IsAlgebraicMorphismMap.of_geometricMorphism
      (evalAtInitialGeometricMorphism γW.sourceTopos hk₀)
  have hD1 := areHomotopic_algebraicToGeometric_postcomp hπ₁ hf₁
    (isQuasicategoryLeftAdjoint_ihom_map γW.adjunction K) hsKW hΦKW.symm hsPC hΦPC.symm
  have hD2 := areHomotopic_algebraicToGeometric_postcomp hπ₂ hf₂
    (isQuasicategoryLeftAdjoint_diagonalFunctor_evalAtVertex γW.sourceTopos hk₀)
    hsKW hΦKW.symm hsW hΦW.symm
  let G := lift (geometricMorphismsPostcomp Z hπ₁) (geometricMorphismsPostcomp Z hπ₂)
  have hPair : AreHomotopic
      (lift (ΦKW ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Z hπ₁))
        (ΦKW ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Z hπ₂)))
      (lift (algebraicPrecomp (Z := Z) ((ihom K).map γW.inverseImage) hf₁ ≫ ΦPC)
        (algebraicPrecomp (Z := Z) (diagonalFunctor K W) hf₂ ≫ ΦW)) := by
    let : (SSet.coherentIso.{u + 1}).KanComplex := coherentIso_kanComplex
    obtain ⟨H₁, h₁₀, h₁₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hD1
    obtain ⟨H₂, h₂₀, h₂₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hD2
    refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨lift H₁ H₂, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, h₁₀, lift_fst]
      · rw [Category.assoc, lift_snd, h₂₀, lift_snd]
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, h₁₁, lift_fst]
      · rw [Category.assoc, lift_snd, h₂₁, lift_snd]
  have hL : lift (ΦKW ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Z hπ₁))
      (ΦKW ≫ SSet.opFunctor.map (geometricMorphismsPostcomp Z hπ₂)) =
      ΦKW ≫ SSet.opFunctor.map G ≫ (opTensorIso _ _).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, Category.assoc]
      dsimp only [opTensorIso, G]
      rw [lift_fst, ← SSet.opFunctor.map_comp, lift_fst]
    · rw [lift_snd, Category.assoc, Category.assoc]
      dsimp only [opTensorIso, G]
      rw [lift_snd, ← SSet.opFunctor.map_comp, lift_snd]
  have hR : lift (algebraicPrecomp (Z := Z) ((ihom K).map γW.inverseImage) hf₁ ≫ ΦPC)
      (algebraicPrecomp (Z := Z) (diagonalFunctor K W) hf₂ ≫ ΦW) =
      functorToposAlgebraicComparison hc₁ γW Z ≫ (ΦPC ⊗ₘ ΦW) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, tensorHom_fst, functorToposAlgebraicComparison_fst_assoc hc₁ γW Z hf₁]
    · rw [lift_snd, Category.assoc, tensorHom_snd, functorToposAlgebraicComparison_snd_assoc hc₁ γW Z hf₂]
  rw [hL, hR] at hPair
  have hAlgEq : SSet.categoricalEquivalences (functorToposAlgebraicComparison hc₁ γW Z) :=
    categoricalEquivalences_functorToposAlgebraicComparison hC hc₁ γW hZ
  have hCompEq : SSet.categoricalEquivalences
      (ΦKW ≫ SSet.opFunctor.map G ≫ (opTensorIso _ _).hom) :=
    (categoricalEquivalences_iff_of_areHomotopic hPair).2
      (categoricalEquivalences.comp_mem _ _ hAlgEq (hEqPC.tensorHom hEqW))
  have hOpG_iso : SSet.categoricalEquivalences (SSet.opFunctor.map G ≫ (opTensorIso _ _).hom) :=
    categoricalEquivalences.of_precomp ΦKW _ hEqKW hCompEq
  have hOpG : SSet.categoricalEquivalences (SSet.opFunctor.map G) :=
    categoricalEquivalences.of_postcomp _ (opTensorIso _ _).hom
      (categoricalEquivalences.of_isIso _) hOpG_iso
  exact (SSet.categoricalEquivalences_op_iff G).1 hOpG

/-- Kan-core version of `categoricalEquivalences_functorToposGeometricComparison`: the pair map
`geometricMorphismCore Z (Fun(K, W)) ⟶ geometricMorphismCore Z (P(C)) ⊗ geometricMorphismCore Z W`
admits a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_functorToposCoreComparison
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {W Z : SSet.{u + 1}} (γW : GeometricMorphism.{u, u + 1} W spaces.{u})
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    (hπ₁ : IsGeometricMorphism ((ihom ((SSet.uliftFunctor.{u + 1, u}).obj C.op)).map γW.pushforward))
    (hπ₂ : IsGeometricMorphism (evalAtVertex (ULift.up (opObjEquiv.symm c₁) :
      ((SSet.uliftFunctor.{u + 1, u}).obj C.op) _⦋0⦌) W)) :
    HasSimplicialHomotopyInverse
      (lift (geometricMorphismCorePostcomp Z hπ₁) (geometricMorphismCorePostcomp Z hπ₂)) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : W.Quasicategory := γW.sourceTopos.quasicategory
  let : Z.Quasicategory := hZ.quasicategory
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj W).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (geometricMorphisms Z ((ihom K).obj W) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : (geometricMorphisms Z W : SSet.{u + 1}).Quasicategory :=
    geometricMorphisms_quasicategory _ _
  let : ((geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}) ⊗
      (geometricMorphisms Z W : SSet.{u + 1})).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  let G := lift (geometricMorphismsPostcomp Z hπ₁) (geometricMorphismsPostcomp Z hπ₂)
  have hG : SSet.categoricalEquivalences G :=
    categoricalEquivalences_functorToposGeometricComparison hC hc₁ γW hZ hπ₁ hπ₂
  have hCoreG : HasSimplicialHomotopyInverse (equivalenceCoreMap G) :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hG
  let eProd := equivalenceCoreProdIso (geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1})
    (geometricMorphisms Z W : SSet.{u + 1})
  have hEq : lift (geometricMorphismCorePostcomp Z hπ₁) (geometricMorphismCorePostcomp Z hπ₂) =
      equivalenceCoreMap G ≫ eProd.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono (equivalenceCore (geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1})).ι).1
      dsimp only [eProd, equivalenceCoreProdIso, geometricMorphismCorePostcomp,
        geometricMorphismCore]
      rw [lift_fst, Category.assoc, Category.assoc, lift_fst_assoc, equivalenceCoreMap_ι,
        equivalenceCoreMap_ι, ← Category.assoc, equivalenceCoreMap_ι, Category.assoc]
      dsimp only [G]
      rw [lift_fst]
    · apply (cancel_mono (equivalenceCore (geometricMorphisms Z W : SSet.{u + 1})).ι).1
      dsimp only [eProd, equivalenceCoreProdIso, geometricMorphismCorePostcomp,
        geometricMorphismCore]
      rw [lift_snd, Category.assoc, Category.assoc, lift_snd_assoc, equivalenceCoreMap_ι,
        equivalenceCoreMap_ι, ← Category.assoc, equivalenceCoreMap_ι, Category.assoc]
      dsimp only [G]
      rw [lift_snd]
  rw [hEq]
  let A₀ : KanHomotopyCategory.{u + 1} :=
    ⟨geometricMorphismCore Z ((ihom K).obj W),
      kanComplex_equivalenceCore (geometricMorphisms Z ((ihom K).obj W) : SSet.{u + 1})⟩
  let B₀ : KanHomotopyCategory.{u + 1} :=
    ⟨(equivalenceCore ((geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}) ⊗
        (geometricMorphisms Z W : SSet.{u + 1})) : SSet.{u + 1}),
      kanComplex_equivalenceCore ((geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}) ⊗
        (geometricMorphisms Z W : SSet.{u + 1}))⟩
  let C₀ : KanHomotopyCategory.{u + 1} :=
    ⟨geometricMorphismCore Z (printedPresheaves C) ⊗ geometricMorphismCore Z W,
      @kanComplex_prod _ _
        (kanComplex_equivalenceCore (geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}))
        (kanComplex_equivalenceCore (geometricMorphisms Z W : SSet.{u + 1}))⟩
  let : IsIso eProd.hom := Iso.isIso_hom eProd
  let : IsIso (KanHomotopyCategory.classOf (X := A₀) (Y := B₀) (equivalenceCoreMap G)) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hCoreG
  let : IsIso (KanHomotopyCategory.classOf (X := B₀) (Y := C₀) eProd.hom) :=
    isIso_kanHomotopyClass_of_isIso (X := B₀) (Y := C₀) eProd.hom
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A₀) (Y := C₀) _).1 (by
    rw [KanHomotopyCategory.classOf_comp (X := A₀) (Y := B₀) (Z := C₀)]
    infer_instance)

/-! ### Part 3: Strict pullback square `Fun(K, X) ⟶ X` over `Fun(K, Y) ⟶ Y` in `rTop.{u}` -/

/-- Induced geometric morphism `Fun(K, X) ⟶ Fun(K, Y)` for any small `K` and geometric morphism
`p : X ⟶ Y`. -/
def functorToposGeometricMorphism {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    GeometricMorphism.{u, u + 1} ((ihom K).obj X) ((ihom K).obj Y) :=
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  { sourceTopos := isInfinityTopos_functorSimplicialSet_of_small (K := K) p.sourceTopos
    targetTopos := isInfinityTopos_functorSimplicialSet_of_small (K := K) p.targetTopos
    pushforward := (ihom K).map p.pushforward
    inverseImage := (ihom K).map p.inverseImage
    adjunction := isQuasicategoryLeftAdjoint_ihom_map p.adjunction K
    leftExact := isLeftExact_ihom_map p.targetTopos.admitsFiniteColimits_op p.leftExact }

@[simp]
theorem functorToposGeometricMorphism_pushforward {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    (functorToposGeometricMorphism p K).pushforward = (ihom K).map p.pushforward := by rfl

@[simp]
theorem functorToposGeometricMorphism_inverseImage {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    (functorToposGeometricMorphism p K).inverseImage = (ihom K).map p.inverseImage := by rfl

/-- The strict commutative square in `rTop.{u}`:
```
  Fun(K, X) ──evalAtVertex k₀ X──> X
      │                            │
  (ihom K).map p_*                p_*
      v                            v
  Fun(K, Y) ──evalAtVertex k₀ Y──> Y
```
constructed by swapping the `rTopSquare` whose right leg is the Kan fibration `evalAtVertex k₀ Y`. -/
def functorToposPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let k₀ : K _⦋0⦌ := ULift.up (opObjEquiv.symm c₁)
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  have hk₀ := isInitial_ulift_op_of_isFinal' hc₁
  let A : RTopStrict.{u} :=
    ⟨⟨((ihom K).obj X), (isInfinityTopos_functorSimplicialSet_of_small p.sourceTopos).quasicategory⟩,
      isInfinityTopos_functorSimplicialSet_of_small p.sourceTopos⟩
  let B : RTopStrict.{u} :=
    ⟨⟨((ihom K).obj Y), (isInfinityTopos_functorSimplicialSet_of_small p.targetTopos).quasicategory⟩,
      isInfinityTopos_functorSimplicialSet_of_small p.targetTopos⟩
  let C₀ : RTopStrict.{u} := ⟨⟨X, p.sourceTopos.quasicategory⟩, p.sourceTopos⟩
  let D₀ : RTopStrict.{u} := ⟨⟨Y, p.targetTopos.quasicategory⟩, p.targetTopos⟩
  have htop : IsGeometricMorphism ((ihom K).map p.pushforward) :=
    isGeometricMorphism_of_geometricMorphism (functorToposGeometricMorphism p K)
  have hleft : IsGeometricMorphism (evalAtVertex k₀ X) :=
    isGeometricMorphism_of_geometricMorphism (evalAtInitialGeometricMorphism p.sourceTopos hk₀)
  have hright : IsGeometricMorphism (evalAtVertex k₀ Y) :=
    isGeometricMorphism_of_geometricMorphism (evalAtInitialGeometricMorphism p.targetTopos hk₀)
  have hbot : IsGeometricMorphism p.pushforward :=
    isGeometricMorphism_of_geometricMorphism p
  (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
    rTopSquare (A := A) (B := B) (C := C₀) (D := D₀) htop hleft hright hbot
      (ihom_map_comp_evalAtVertex k₀ p.pushforward)

/-- The four boundary edges of `functorToposPullbackSquare`. -/
theorem functorToposPullbackSquare_edges {C : SSet.{u}} [C.Quasicategory]
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
    let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
    let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
    squareTopEdge (functorToposPullbackSquare hc₁ p) =
        geometricMorphismEdge (evalAtInitialGeometricMorphism p.sourceTopos
          (isInitial_ulift_op_of_isFinal' hc₁)) ∧
      squareBottomEdge (functorToposPullbackSquare hc₁ p) =
        geometricMorphismEdge (evalAtInitialGeometricMorphism p.targetTopos
          (isInitial_ulift_op_of_isFinal' hc₁)) ∧
      squareLeftEdge (functorToposPullbackSquare hc₁ p) =
        geometricMorphismEdge (functorToposGeometricMorphism p K) ∧
      squareRightEdge (functorToposPullbackSquare hc₁ p) =
        geometricMorphismEdge p := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let k₀ : K _⦋0⦌ := ULift.up (opObjEquiv.symm c₁)
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  have hk₀ := isInitial_ulift_op_of_isFinal' hc₁
  let qX := evalAtInitialGeometricMorphism p.sourceTopos hk₀
  let qY := evalAtInitialGeometricMorphism p.targetTopos hk₀
  let pK := functorToposGeometricMorphism p K
  have hRaw := rTopSquare_edges pK qX qY p (ihom_map_comp_evalAtVertex k₀ p.pushforward)
  have hSwapTop : ∀ (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      squareTopEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) = squareLeftEdge σ := by
    intro σ; dsimp only [squareTopEdge, squareLeftEdge]; rw [← Category.assoc]
    exact congrArg (· ≫ σ) (by apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint])
  have hSwapBot : ∀ (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      squareBottomEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) = squareRightEdge σ := by
    intro σ; dsimp only [squareBottomEdge, squareRightEdge]; rw [← Category.assoc]
    exact congrArg (· ≫ σ) (by apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint])
  have hSwapLeft : ∀ (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      squareLeftEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) = squareTopEdge σ := by
    intro σ; dsimp only [squareLeftEdge, squareTopEdge]; rw [← Category.assoc]
    exact congrArg (· ≫ σ) (by apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint])
  have hSwapRight : ∀ (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      squareRightEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) = squareBottomEdge σ := by
    intro σ; dsimp only [squareRightEdge, squareBottomEdge]; rw [← Category.assoc]
    exact congrArg (· ≫ σ) (by apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint])
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hSwapTop _).trans hRaw.2.2.1
  · exact (hSwapBot _).trans hRaw.2.2.2
  · exact (hSwapLeft _).trans hRaw.1
  · exact (hSwapRight _).trans hRaw.2.1

/-- **Main theorem of this module:** `functorToposPullbackSquare hc₁ p` is unconditionally a
pullback square in `ProperGeometricMorphisms.rTop.{u}`. -/
theorem isPullbackSquare_functorToposPullbackSquare
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {c₁ : C _⦋0⦌} (hc₁ : IsFinal C c₁)
    {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    IsPullbackSquare (functorToposPullbackSquare hc₁ p) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let k₀ : K _⦋0⦌ := ULift.up (opObjEquiv.symm c₁)
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 quasicategory_op
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_of_injective ULift.down_injective
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hk₀ := isInitial_ulift_op_of_isFinal' hc₁
  let A : RTopStrict.{u} :=
    ⟨⟨((ihom K).obj X), (isInfinityTopos_functorSimplicialSet_of_small p.sourceTopos).quasicategory⟩,
      isInfinityTopos_functorSimplicialSet_of_small p.sourceTopos⟩
  let B : RTopStrict.{u} :=
    ⟨⟨((ihom K).obj Y), (isInfinityTopos_functorSimplicialSet_of_small p.targetTopos).quasicategory⟩,
      isInfinityTopos_functorSimplicialSet_of_small p.targetTopos⟩
  let C₀ : RTopStrict.{u} := ⟨⟨X, p.sourceTopos.quasicategory⟩, p.sourceTopos⟩
  let D₀ : RTopStrict.{u} := ⟨⟨Y, p.targetTopos.quasicategory⟩, p.targetTopos⟩
  have htop : IsGeometricMorphism ((ihom K).map p.pushforward) :=
    isGeometricMorphism_of_geometricMorphism (functorToposGeometricMorphism p K)
  have hleft : IsGeometricMorphism (evalAtVertex k₀ X) :=
    isGeometricMorphism_of_geometricMorphism (evalAtInitialGeometricMorphism p.sourceTopos hk₀)
  have hright : IsGeometricMorphism (evalAtVertex k₀ Y) :=
    isGeometricMorphism_of_geometricMorphism (evalAtInitialGeometricMorphism p.targetTopos hk₀)
  have hbot : IsGeometricMorphism p.pushforward :=
    isGeometricMorphism_of_geometricMorphism p
  unfold functorToposPullbackSquare
  rw [isPullbackSquare_swap]
  refine isPullbackSquare_rTopSquare (A := A) (B := B) (C := C₀) (D := D₀)
    htop hleft hright hbot (ihom_map_comp_evalAtVertex k₀ p.pushforward) ?_ ?_
  · intro Z hZ
    let : Z.Quasicategory := hZ.quasicategory
    exact fibration_geometricMorphismCorePostcomp_evalAtVertex k₀ hright
  · intro Z hZ
    let : Z.Quasicategory := hZ.quasicategory
    obtain ⟨γY⟩ := exists_geometricMorphism_spaces p.targetTopos
    let γX : GeometricMorphism.{u, u + 1} X spaces.{u} := p.comp γY
    have hπ₁Y : IsGeometricMorphism ((ihom K).map γY.pushforward) :=
      isGeometricMorphism_of_geometricMorphism (functorToposGeometricMorphism γY K)
    have hπ₁X : IsGeometricMorphism ((ihom K).map γX.pushforward) :=
      isGeometricMorphism_of_geometricMorphism (functorToposGeometricMorphism γX K)
    let EX := geometricMorphismCore Z ((ihom K).obj X)
    let EY := geometricMorphismCore Z ((ihom K).obj Y)
    let BX := geometricMorphismCore Z X
    let BY := geometricMorphismCore Z Y
    let PC := geometricMorphismCore Z (printedPresheaves C)
    let : (geometricMorphisms Z ((ihom K).obj X) : SSet.{u + 1}).Quasicategory :=
      geometricMorphisms_quasicategory _ _
    let : (geometricMorphisms Z ((ihom K).obj Y) : SSet.{u + 1}).Quasicategory :=
      geometricMorphisms_quasicategory _ _
    let : (geometricMorphisms Z X : SSet.{u + 1}).Quasicategory :=
      geometricMorphisms_quasicategory _ _
    let : (geometricMorphisms Z Y : SSet.{u + 1}).Quasicategory :=
      geometricMorphisms_quasicategory _ _
    let : (geometricMorphisms Z (printedPresheaves C) : SSet.{u + 1}).Quasicategory :=
      geometricMorphisms_quasicategory _ _
    let : EX.KanComplex := kanComplex_equivalenceCore _
    let : EY.KanComplex := kanComplex_equivalenceCore _
    let : BX.KanComplex := kanComplex_equivalenceCore _
    let : BY.KanComplex := kanComplex_equivalenceCore _
    let : PC.KanComplex := kanComplex_equivalenceCore _
    let : (PC ⊗ BX).KanComplex := kanComplex_prod _ _
    let : (PC ⊗ BY).KanComplex := kanComplex_prod _ _
    let fX : EX ⟶ BX := geometricMorphismCorePostcomp Z hleft
    let fY : EY ⟶ BY := geometricMorphismCorePostcomp Z hright
    let pTop : EX ⟶ EY := geometricMorphismCorePostcomp Z htop
    let pBot : BX ⟶ BY := geometricMorphismCorePostcomp Z hbot
    let : Fibration fY := fibration_geometricMorphismCorePostcomp_evalAtVertex k₀ hright
    let : Fibration (snd PC BY) := fibration_snd_of_kanComplex PC BY
    let : Fibration (pullback.snd fY pBot) := kanFibration_pullback_snd fY pBot
    let : Fibration (pullback.snd (snd PC BY) pBot) := kanFibration_pullback_snd (snd PC BY) pBot
    let : (pullback fY pBot).KanComplex := isFibrant_of_fibration (pullback.snd fY pBot)
    let : (pullback (snd PC BY) pBot).KanComplex :=
      isFibrant_of_fibration (pullback.snd (snd PC BY) pBot)
    have hCoreComp : ∀ {U V W : SSet.{u + 1}} {u : U ⟶ V} {v : V ⟶ W}
        (hu : IsGeometricMorphism u) (hv : IsGeometricMorphism v),
        geometricMorphismCorePostcomp Z hu ≫ geometricMorphismCorePostcomp Z hv =
          geometricMorphismCorePostcomp Z (isGeometricMorphism_comp hu hv) := by
      intro U V W u v hu hv
      apply (cancel_mono ((equivalenceCore (geometricMorphisms Z W : SSet.{u + 1})).ι ≫
        (geometricMorphisms Z W).ι)).1
      rw [Category.assoc, geometricMorphismCorePostcomp_ι, geometricMorphismCorePostcomp_ι,
        ← Category.assoc, geometricMorphismCorePostcomp_ι, Category.assoc, ← Functor.map_comp]
    have hSqCore : pTop ≫ fY = fX ≫ pBot := by
      dsimp only [pTop, fY, fX, pBot]
      rw [hCoreComp, hCoreComp]
    let c : EX ⟶ pullback fY pBot := pullback.lift pTop fX hSqCore
    refine ⟨c, ?_, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
    let qX : EX ⟶ PC ⊗ BX := lift (geometricMorphismCorePostcomp Z hπ₁X) fX
    let qY : EY ⟶ PC ⊗ BY := lift (geometricMorphismCorePostcomp Z hπ₁Y) fY
    have hqX : HasSimplicialHomotopyInverse qX :=
      hasSimplicialHomotopyInverse_functorToposCoreComparison hC hc₁ γX hZ hπ₁X hleft
    have hqY : HasSimplicialHomotopyInverse qY :=
      hasSimplicialHomotopyInverse_functorToposCoreComparison hC hc₁ γY hZ hπ₁Y hright
    have hqY_over : qY ≫ snd PC BY = fY := lift_snd _ _
    let m : pullback fY pBot ⟶ pullback (snd PC BY) pBot :=
      pullback.lift (pullback.fst fY pBot ≫ qY) (pullback.snd fY pBot)
        (by rw [Category.assoc, hqY_over, pullback.condition])
    have hm : HasSimplicialHomotopyInverse m :=
      hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations qY hqY_over pBot hqY
    let isoPB : pullback (snd PC BY) pBot ≅ PC ⊗ BX :=
      { hom := lift (pullback.fst (snd PC BY) pBot ≫ fst PC BY) (pullback.snd (snd PC BY) pBot)
        inv := pullback.lift (lift (fst PC BX) (snd PC BX ≫ pBot)) (snd PC BX) (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp
            · simp [← pullback.condition]
          · simp
        inv_hom_id := by
          apply CartesianMonoidalCategory.hom_ext <;> simp }
    have hTri : c ≫ m ≫ isoPB.hom = qX := by
      apply CartesianMonoidalCategory.hom_ext
      · calc
          (c ≫ m ≫ isoPB.hom) ≫ fst PC BX
            = c ≫ m ≫ pullback.fst (snd PC BY) pBot ≫ fst PC BY := by
              simp only [Category.assoc, isoPB, lift_fst]
          _ = c ≫ pullback.fst fY pBot ≫ qY ≫ fst PC BY := by
              simp only [m, pullback.lift_fst_assoc, Category.assoc]
          _ = pTop ≫ geometricMorphismCorePostcomp Z hπ₁Y := by
              simp only [c, qY, pullback.lift_fst_assoc, lift_fst]
          _ = qX ≫ fst PC BX := by
              dsimp only [qX, pTop]
              rw [lift_fst, hCoreComp]
      · calc
          (c ≫ m ≫ isoPB.hom) ≫ snd PC BX
            = c ≫ m ≫ pullback.snd (snd PC BY) pBot := by
              simp only [Category.assoc, isoPB, lift_snd]
          _ = c ≫ pullback.snd fY pBot := by
              simp only [m, pullback.lift_snd]
          _ = qX ≫ snd PC BX := by
              simp only [c, qX, pullback.lift_snd, lift_snd]
    let K_EX : KanHomotopyCategory.{u + 1} := ⟨EX, inferInstance⟩
    let K_PB : KanHomotopyCategory.{u + 1} := ⟨pullback fY pBot, inferInstance⟩
    let K_PB2 : KanHomotopyCategory.{u + 1} := ⟨pullback (snd PC BY) pBot, inferInstance⟩
    let K_Prod : KanHomotopyCategory.{u + 1} := ⟨PC ⊗ BX, inferInstance⟩
    let : IsIso isoPB.hom := Iso.isIso_hom isoPB
    let : IsIso (KanHomotopyCategory.classOf (X := K_EX) (Y := K_Prod) qX) :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hqX
    let : IsIso (KanHomotopyCategory.classOf (X := K_PB) (Y := K_PB2) m) :=
      (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hm
    let : IsIso (KanHomotopyCategory.classOf (X := K_PB2) (Y := K_Prod) isoPB.hom) :=
      isIso_kanHomotopyClass_of_isIso (X := K_PB2) (Y := K_Prod) isoPB.hom
    have hIsoRight : IsIso (KanHomotopyCategory.classOf (X := K_PB) (Y := K_Prod) (m ≫ isoPB.hom)) := by
      rw [KanHomotopyCategory.classOf_comp (X := K_PB) (Y := K_PB2) (Z := K_Prod)]
      infer_instance
    have hIsoComp : IsIso (KanHomotopyCategory.classOf (X := K_EX) (Y := K_PB) c ≫
        KanHomotopyCategory.classOf (X := K_PB) (Y := K_Prod) (m ≫ isoPB.hom)) := by
      rw [← KanHomotopyCategory.classOf_comp (X := K_EX) (Y := K_PB) (Z := K_Prod), hTri]
      infer_instance
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := K_EX) (Y := K_PB) c).1
      (@IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hIsoRight hIsoComp)

end

end HigherToposTheory.CellLikePullback
