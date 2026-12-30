module

public import HigherToposTheory.Chapter2.SubcategoryMappingSpaces
public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
public import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
public import HigherToposTheory.Chapter6.FinalInfinityTopos
public import HigherToposTheory.Chapter6.LTopRTopDuality
public import HigherToposTheory.Chapter7.ToposShape.CoefficientRightFibrations
public import HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor

import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.ToposSectionProperties
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-!
# Inverse-image coefficient right fibrations over `LTopᵒᵖ`

This module analyzes the universal marked Cartesian fibration
`lTopMarkedFibration : MarkedSSetOver (LTop.{u} : SSet.{u + 2}).op` (whose opposite is the
universal topos fibration `lTopClassifiedProjection (𝟙 LTop.{u}) ⟶ LTop.{u}`), and identifies the
point overcategory `(LTop.{u}.op)_{/ v_X^op}` of any ∞-topos `X` with the inverse-image
subcomplex `lTopInverseImageCoeffSub X` of `MarkedSSet.coefficientProjection (U(X.op)) lTopMarkedFibration`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

private local instance instOpFunctorIsEquivLTopCoeff : SSet.opFunctor.{u + 2}.IsEquivalence :=
  SSet.opEquivalence.isEquivalence_functor

private theorem hasSimplicialHomotopyInverse_comp_u2 {X Y Z : SSet.{u + 2}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  let U : KanHomotopyCategory.{u + 2} := ⟨X, inferInstance⟩
  let V : KanHomotopyCategory.{u + 2} := ⟨Y, inferInstance⟩
  let W : KanHomotopyCategory.{u + 2} := ⟨Z, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := U) (Y := V) f) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hf
  have : IsIso (KanHomotopyCategory.classOf (X := V) (Y := W) g) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hg
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := W),
    KanHomotopyCategory.classOf_comp (Y := V)]
  infer_instance

/-! ### Cartesian edge transport in `MarkedSSet.coefficientProjection` -/

/-- The functor `C ⟶ pullback Z.hom.hom s` corresponding to a vertex `x` of
`MarkedSSet.coefficientProjection C Z` over `s = Z_proj(x)`. -/
def coefficientVertexFunctor {B : SSet.{v}} {C : SSet.{v}} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}) _⦋0⦌) :
    C ⟶ pullback Z.hom.hom
      (SSet.const ((MarkedSSet.coefficientProjection C Z).app (op ⦋0⦌) x) : (Δ[0] : SSet.{v}) ⟶ B) :=
  let s : (Δ[0] : SSet.{v}) ⟶ B := SSet.const ((MarkedSSet.coefficientProjection C Z).app (op ⦋0⦌) x)
  let xFib : (pullback (MarkedSSet.coefficientProjection C Z) s) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const x) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
  (functionSpaceVertexEquiv C (pullback Z.hom.hom s)).symm
    (((coefficientFiberCoreIso C Z hZ s).hom.app (op ⦋0⦌) xFib).val)

theorem functionSpaceVertexEquiv_coefficientVertexFunctor {B C : SSet.{v}} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (x : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}) _⦋0⦌) :
    let s : (Δ[0] : SSet.{v}) ⟶ B := SSet.const ((MarkedSSet.coefficientProjection C Z).app (op ⦋0⦌) x)
    let xFib : (pullback (MarkedSSet.coefficientProjection C Z) s) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const x) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
    functionSpaceVertexEquiv C (pullback Z.hom.hom s) (coefficientVertexFunctor hZ x) =
      ((coefficientFiberCoreIso C Z hZ s).hom.app (op ⦋0⦌) xFib).val := by
  unfold coefficientVertexFunctor
  exact Equiv.apply_symm_apply _ _

private theorem areHomotopic_of_two_cartesian_cylinders_local {C D K : SSet.{v}}
    [C.Quasicategory] {M : IntervalCorrespondence C D} (hp : IsCartesianFibration M.projection)
    [IsIso M.source] {a b : K ⟶ C} {c : K ⟶ D}
    (G₁ : M.Cylinder (a ≫ M.sourceInclusion) (c ≫ M.targetInclusion))
    (hG₁ : ∀ x : K _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ G₁.hom))
    (G₂ : M.Cylinder (b ≫ M.sourceInclusion) (c ≫ M.targetInclusion))
    (hG₂ : ∀ x : K _⦋0⦌, IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ G₂.hom)) :
    AreHomotopic a b := by
  let L₁ : (Δ[1] : SSet.{v}) ⊗ K ⟶ M.total := (β_ (Δ[1] : SSet.{v}) K).hom ≫ G₁.hom
  let L₂ : (Δ[1] : SSet.{v}) ⊗ K ⟶ M.total := (β_ (Δ[1] : SSet.{v}) K).hom ≫ G₂.hom
  have hL₁ : L₁ ≫ M.projection = fst Δ[1] K := by rw [Category.assoc, G₁.over]; simp
  have hL₂ : L₂ ≫ M.projection = fst Δ[1] K := by rw [Category.assoc, G₂.over]; simp
  have hFace (i : Fin 2) :
      leftCylinderEndpoint i K ≫ (β_ (Δ[1] : SSet.{v}) K).hom =
        IntervalCorrespondence.intervalFace K i := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint, IntervalCorrespondence.intervalFace]
  have hEdge (x : K _⦋0⦌) :
      lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const x) ≫ (β_ (Δ[1] : SSet.{v}) K).hom =
        IntervalCorrespondence.intervalEdge x := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge]
  have hCart₁ (x : K _⦋0⦌) :
      IsCartesianEdge M.projection (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const x) ≫ L₁) := by
    rw [← Category.assoc, hEdge x]; exact hG₁ x
  have hCart₂ (x : K _⦋0⦌) :
      IsCartesianEdge M.projection (lift (𝟙 (Δ[1] : SSet.{v})) (SSet.const x) ≫ L₂) := by
    rw [← Category.assoc, hEdge x]; exact hG₂ x
  let Kconst : K ⊗ SSet.coherentIso.{v} ⟶ M.total :=
    fst K SSet.coherentIso.{v} ≫ c ≫ M.targetInclusion
  have hEnd₁ : leftCylinderEndpoint 1 K ≫ L₁ = c ≫ M.targetInclusion := by
    rw [← Category.assoc, hFace 1]; exact G₁.atTarget
  have hEnd₂ : leftCylinderEndpoint 1 K ≫ L₂ = c ≫ M.targetInclusion := by
    rw [← Category.assoc, hFace 1]; exact G₂.atTarget
  have hK_proj : Kconst ≫ M.projection =
      fst K SSet.coherentIso.{v} ≫ leftCylinderEndpoint 1 K ≫ fst Δ[1] K := by
    dsimp only [Kconst]; rw [Category.assoc, ← hEnd₁, Category.assoc, hL₁]
  obtain ⟨H, hH_proj, hH₀, hH₁, _⟩ := exists_coherentHomotopy_of_two_cartesianCylinderLifts hp
    (fst Δ[1] K) L₁ L₂ hL₁ hL₂ hCart₁ hCart₂ Kconst hK_proj
    (by simp [Kconst, hEnd₁]) (by simp [Kconst, hEnd₂])
  let H₀ : K ⊗ SSet.coherentIso.{v} ⟶ correspondenceFiber M.projection 0 :=
    pullback.lift (leftCylinderEndpoint 0 (K ⊗ SSet.coherentIso.{v}) ≫ H)
      (stdSimplex.isTerminalObj₀.from _) (by
        rw [Category.assoc, hH_proj, ← Category.assoc,
          show leftCylinderEndpoint 0 (K ⊗ SSet.coherentIso.{v}) ≫
            ((Δ[1] : SSet.{v}) ◁ fst K SSet.coherentIso.{v}) =
            fst K SSet.coherentIso.{v} ≫ leftCylinderEndpoint 0 K by
              apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const],
          Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const, SSet.comp_const])
  let HC : K ⊗ SSet.coherentIso.{v} ⟶ C := H₀ ≫ inv M.source
  have hMonoSrc : Mono M.sourceInclusion := by
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
      constructor; intro Z f₁ f₂ _; exact stdSimplex.isTerminalObj₀.hom_ext f₁ f₂
    exact mono_comp _ _
  have hHC₀ : lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫ HC = a := by
    apply (cancel_mono M.sourceInclusion).1
    have hMsrc : inv M.source ≫ M.sourceInclusion = pullback.fst M.projection _ := by
      change inv M.source ≫ M.source ≫ pullback.fst _ _ = _
      rw [IsIso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, hMsrc, pullback.lift_fst]
    have hCom : lift (𝟙 K) (SSet.const SSet.coherentIso.x₀) ≫
        leftCylinderEndpoint 0 (K ⊗ SSet.coherentIso.{v}) =
        leftCylinderEndpoint 0 K ≫ ((Δ[1] : SSet.{v}) ◁ lift (𝟙 K) (SSet.const SSet.coherentIso.x₀)) := by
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
        leftCylinderEndpoint 0 (K ⊗ SSet.coherentIso.{v}) =
        leftCylinderEndpoint 0 K ≫ ((Δ[1] : SSet.{v}) ◁ lift (𝟙 K) (SSet.const SSet.coherentIso.x₁)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hCom, Category.assoc, hH₁, ← Category.assoc, hFace 0]
    exact G₂.atSource
  have := coherentIso_kanComplex.{v}
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ a b).2 ⟨HC, hHC₀, hHC₁⟩

theorem edgeEndpointPoint_eq_const_δ {X B : SSet.{v}} (p : X ⟶ B) (e : X _⦋1⦌) (i : Fin 2) :
    SSet.const (p.app (op ⦋0⦌) (X.δ i e)) =
      edgeEndpointPoint (SSet.yonedaEquiv.symm e ≫ p) i.rev := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, edgeEndpointPoint, SSet.yonedaEquiv_const]
  have hδ : stdSimplex.obj₀Equiv.symm i.rev =
      (Δ[1] : SSet.{v}).δ i (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    apply stdSimplex.objEquiv.injective
    ext t; fin_cases t; fin_cases i <;> rfl
  rw [hδ]
  change p.app (op ⦋0⦌) (X.δ i e) =
    p.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm e).app (op ⦋0⦌)
      ((Δ[1] : SSet.{v}).δ i (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))
  congr 1

private theorem ofEdge_sourceInclusion_fst {E B : SSet.{v}} (q : E ⟶ B)
    (g : (Δ[1] : SSet.{v}) ⟶ B) :
    (IntervalCorrespondence.ofEdge q g).sourceInclusion ≫ pullback.fst q g =
      pullback.fst q (edgeEndpointPoint g 0) := by
  change (SimplicialCorrespondence.edgeEndpointFiberIso q g 0).inv ≫
    pullback.fst (pullback.snd q g) _ ≫ pullback.fst q g = _
  rw [Iso.inv_comp_eq]
  exact (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst q g 0).symm

private theorem ofEdge_targetInclusion_fst {E B : SSet.{v}} (q : E ⟶ B)
    (g : (Δ[1] : SSet.{v}) ⟶ B) :
    (IntervalCorrespondence.ofEdge q g).targetInclusion ≫ pullback.fst q g =
      pullback.fst q (edgeEndpointPoint g 1) := by
  change (SimplicialCorrespondence.edgeEndpointFiberIso q g 1).inv ≫
    pullback.fst (pullback.snd q g) _ ≫ pullback.fst q g = _
  rw [Iso.inv_comp_eq]
  exact (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst q g 1).symm

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- An edge `e` in `MarkedSSet.coefficientProjection C Z` over an edge `g : Δ[1] ⟶ B` witnesses
that the source functor `f₀` is homotopic to `f₁ ≫ g^*`, where `g^*` is an associated right
functor of `IntervalCorrespondence.ofEdge Z.hom.hom g`. -/
theorem areHomotopic_of_coefficientEdge {B C : SSet.{v}} {Z : MarkedSSetOver B}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (e : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}) _⦋1⦌)
    {gStar :
      pullback Z.hom.hom (edgeEndpointPoint (SSet.yonedaEquiv.symm e ≫ MarkedSSet.coefficientProjection C Z) 1) ⟶
      pullback Z.hom.hom (edgeEndpointPoint (SSet.yonedaEquiv.symm e ≫ MarkedSSet.coefficientProjection C Z) 0)}
    (hg : (IntervalCorrespondence.ofEdge Z.hom.hom
      (SSet.yonedaEquiv.symm e ≫ MarkedSSet.coefficientProjection C Z)).IsAssociatedRight gStar) :
    let p := MarkedSSet.coefficientProjection C Z
    AreHomotopic
      (coefficientVertexFunctor hZ ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}).δ 1 e) ≫
        (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) (edgeEndpointPoint_eq_const_δ p e 1))).hom)
      (coefficientVertexFunctor hZ ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}).δ 0 e) ≫
        (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) (edgeEndpointPoint_eq_const_δ p e 0))).hom ≫ gStar) := by
  intro p
  let eHom : (Δ[1] : SSet.{v}) ⟶ (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}) :=
    SSet.yonedaEquiv.symm e
  let g : (Δ[1] : SSet.{v}) ⟶ B := eHom ≫ p
  have h0 : SSet.const (X := (Δ[0] : SSet.{v})) (p.app (op ⦋0⦌) ((MarkedSSet.markedCore _).toSSet.δ 1 e)) =
      edgeEndpointPoint g 0 := edgeEndpointPoint_eq_const_δ p e 1
  have h1 : SSet.const (X := (Δ[0] : SSet.{v})) (p.app (op ⦋0⦌) ((MarkedSSet.markedCore _).toSSet.δ 0 e)) =
      edgeEndpointPoint g 1 := edgeEndpointPoint_eq_const_δ p e 0
  obtain ⟨hpZ, hMarkZ⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff Z.left Z.hom.hom).1 hZ
  have : InnerFibration Z.hom.hom := hpZ.innerFibration
  have : (pullback Z.hom.hom (edgeEndpointPoint g 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  have : (pullback Z.hom.hom (edgeEndpointPoint g 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  let M := IntervalCorrespondence.ofEdge Z.hom.hom g
  have hMcart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom g) hpZ
  let eMarked : MarkedSSet.sharp.obj (Δ[1] : SSet.{v}) ⟶ (MarkedSSet.coefficientCotensor C Z).left :=
    (MarkedSSet.sharpHomEquivMarkedCore Δ[1] (MarkedSSet.coefficientCotensor C Z).left).symm eHom
  let eExp : MarkedSSet.sharp.obj (Δ[1] : SSet.{v}) ⟶ (ihom (MarkedSSet.flat.obj C)).obj Z.left :=
    eMarked ≫ pullback.fst _ _
  let cylMarked : MarkedSSet.flat.obj C ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{v}) ⟶ Z.left :=
    MonoidalClosed.uncurry eExp
  have hCylProj : cylMarked.hom ≫ Z.hom.hom = snd C Δ[1] ≫ g := by
    have h1' : cylMarked ≫ Z.hom = snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj Δ[1]) ≫
        MarkedSSet.sharp.map g := by
      dsimp only [cylMarked, eExp]
      rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
        ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_snd]
      rfl
    exact congrArg MarkedSSet.Hom.hom h1'
  let cylM : C ⊗ (Δ[1] : SSet.{v}) ⟶ M.total :=
    pullback.lift cylMarked.hom (snd C Δ[1]) hCylProj
  have hCylOver : cylM ≫ M.projection = snd C Δ[1] := pullback.lift_snd _ _ _
  have hCylFace (x : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}) _⦋0⦌)
      (i : Fin 2) (hi : stdSimplex.δ i ≫ eHom = SSet.const x) :
      IntervalCorrespondence.intervalFace C i.rev ≫ cylMarked.hom =
        coefficientVertexFunctor hZ x ≫
          pullback.fst Z.hom.hom (SSet.const (p.app (op ⦋0⦌) x)) := by
    have hFaceDef : IntervalCorrespondence.intervalFace C i.rev =
        lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) := rfl
    have hδ : stdSimplex.δ i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      ext t; fin_cases t; fin_cases i <;> rfl
    let s : (Δ[0] : SSet.{v}) ⟶ B := SSet.const (p.app (op ⦋0⦌) x)
    let xFib : (pullback p s) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const x) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
    have hFun : SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv C (pullback Z.hom.hom s)
          (coefficientVertexFunctor hZ x)) =
        SSet.const (X := (Δ[0] : SSet.{v})) xFib ≫ (coefficientFiberCoreIso C Z hZ s).hom ≫
          (equivalenceCore ((ihom C).obj (pullback Z.hom.hom s))).ι := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      unfold coefficientVertexFunctor
      rw [Equiv.apply_symm_apply]
      rfl
    have hPost : SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv C Z.left.obj
          (coefficientVertexFunctor hZ x ≫ pullback.fst Z.hom.hom s)) =
        SSet.const (X := (Δ[0] : SSet.{v})) x ≫ (MarkedSSet.markedCore _).ι ≫
          (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
            (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj B)))).hom ≫
          (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι := by
      have h1' : SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv C Z.left.obj
            (coefficientVertexFunctor hZ x ≫ pullback.fst Z.hom.hom s)) =
          SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv C (pullback Z.hom.hom s)
            (coefficientVertexFunctor hZ x)) ≫ (ihom C).map (pullback.fst Z.hom.hom s) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        exact (functionSpaceVertexEquiv_post _ _).symm
      rw [h1', hFun, Category.assoc, Category.assoc, coefficientFiberCoreIso_hom_comp_fst C Z hZ s]
      have hxFst : SSet.const (X := (Δ[0] : SSet.{v})) xFib ≫ pullback.fst p s =
          SSet.const (X := (Δ[0] : SSet.{v})) x := by
        have hxDef : SSet.const (X := (Δ[0] : SSet.{v})) xFib =
            pullback.lift (SSet.const x) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        rw [hxDef, pullback.lift_fst]
      rw [← Category.assoc (SSet.const (X := (Δ[0] : SSet.{v})) xFib), hxFst]
    have hUnc := congrArg MonoidalClosed.uncurry hPost
    have hU_LHS : lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C) ≫
        MonoidalClosed.uncurry (SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv C Z.left.obj
          (coefficientVertexFunctor hZ x ≫ pullback.fst Z.hom.hom s))) =
        coefficientVertexFunctor hZ x ≫ pullback.fst Z.hom.hom s := by
      have h0' : SSet.const (X := (Δ[0] : SSet.{v})) (functionSpaceVertexEquiv C Z.left.obj
          (coefficientVertexFunctor hZ x ≫ pullback.fst Z.hom.hom s)) =
          curry (fst C (Δ[0] : SSet.{v}) ≫ coefficientVertexFunctor hZ x ≫ pullback.fst Z.hom.hom s) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
      rw [h0', MonoidalClosed.uncurry_curry, lift_fst_assoc, Category.id_comp]
    rw [← hU_LHS, hUnc]
    have hEv : MonoidalClosed.uncurry (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι =
        ((ihom.ev (MarkedSSet.flat.obj C)).app Z.left).hom := by
      change _ = MarkedSSet.tensorHomUnderlying (MarkedSSet.uncurryHom (𝟙 _))
      rw [MarkedSSet.tensorHomUnderlying_uncurryHom, MarkedSSet.id_hom, Category.id_comp]
    have hCyl_eq : cylMarked.hom = (C ◁ eExp.hom) ≫ ((ihom.ev (MarkedSSet.flat.obj C)).app Z.left).hom := rfl
    have hEExp_x : stdSimplex.δ i ≫ eExp.hom =
        SSet.const (X := (Δ[0] : SSet.{v})) x ≫ (MarkedSSet.markedCore _).ι ≫
          (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
            (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj B)))).hom := by
      change stdSimplex.δ i ≫ (eHom ≫ (MarkedSSet.markedCore _).ι) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, hi, Category.assoc]
    have hUncR : MonoidalClosed.uncurry
        (SSet.const (X := (Δ[0] : SSet.{v})) x ≫ (MarkedSSet.markedCore _).ι ≫
          (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
            (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj B)))).hom ≫
          (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj C) Z.left).ι) =
        (C ◁ (SSet.const (X := (Δ[0] : SSet.{v})) x ≫ (MarkedSSet.markedCore _).ι ≫
          (pullback.fst ((ihom (MarkedSSet.flat.obj C)).map Z.hom)
            (curry (snd (MarkedSSet.flat.obj C) (MarkedSSet.sharp.obj B)))).hom)) ≫
          ((ihom.ev (MarkedSSet.flat.obj C)).app Z.left).hom := by
      rw [← Category.assoc ((MarkedSSet.markedCore _).ι), ← Category.assoc (SSet.const (X := (Δ[0] : SSet.{v})) x),
        MonoidalClosed.uncurry_natural_left, hEv]
    rw [hCyl_eq, hUncR, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [hFaceDef]
    · rw [hFaceDef, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
        Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      have hConstδ : (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : C ⟶ Δ[1]) =
          stdSimplex.isTerminalObj₀.from C ≫ stdSimplex.δ i := by
        rw [hδ, SSet.comp_const]
      rw [hConstδ, Category.assoc, hEExp_x]
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ eHom =
      SSet.const ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}).δ 1 e) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) eHom).symm.trans
      (congrArg ((MarkedSSet.markedCore _).toSSet.δ 1) (Equiv.apply_symm_apply _ _))
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ eHom =
      SSet.const ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor C Z).left : SSet.{v}).δ 0 e) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) eHom).symm.trans
      (congrArg ((MarkedSSet.markedCore _).toSSet.δ 0) (Equiv.apply_symm_apply _ _))
  let f₀ := coefficientVertexFunctor hZ ((MarkedSSet.markedCore _).toSSet.δ 1 e) ≫
    (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) h0)).hom
  let f₁ := coefficientVertexFunctor hZ ((MarkedSSet.markedCore _).toSSet.δ 0 e) ≫
    (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) h1)).hom
  have hAtSrc : IntervalCorrespondence.intervalFace C 0 ≫ cylM = f₀ ≫ M.sourceInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ofEdge_sourceInclusion_fst]
      have hcf := hCylFace _ 1 hδ1
      change IntervalCorrespondence.intervalFace C 0 ≫ cylMarked.hom = _ at hcf
      rw [hcf, Category.assoc]
      congr 1
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{v}) ⟶ B} (ht : t₁ = t₂),
          (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) ht)).hom ≫ pullback.fst Z.hom.hom t₂ =
            pullback.fst Z.hom.hom t₁ := by rintro _ _ rfl; simp
      exact (hEq h0).symm
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      have hS : M.sourceInclusion ≫ pullback.snd Z.hom.hom g =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        change M.source ≫ pullback.fst M.projection _ ≫ M.projection = _
        rw [pullback.condition, SSet.comp_const, SSet.comp_const]
      rw [hS, SSet.comp_const]
      simp [IntervalCorrespondence.intervalFace]
  have hAtTgt : IntervalCorrespondence.intervalFace C 1 ≫ cylM = f₁ ≫ M.targetInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ofEdge_targetInclusion_fst]
      have hcf := hCylFace _ 0 hδ0
      change IntervalCorrespondence.intervalFace C 1 ≫ cylMarked.hom = _ at hcf
      rw [hcf, Category.assoc]
      congr 1
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{v}) ⟶ B} (ht : t₁ = t₂),
          (eqToIso (congrArg (fun t ↦ pullback Z.hom.hom t) ht)).hom ≫ pullback.fst Z.hom.hom t₂ =
            pullback.fst Z.hom.hom t₁ := by rintro _ _ rfl; simp
      exact (hEq h1).symm
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      have hT : M.targetInclusion ≫ pullback.snd Z.hom.hom g =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        change M.target ≫ pullback.fst M.projection _ ≫ M.projection = _
        rw [pullback.condition, SSet.comp_const, SSet.comp_const]
      rw [hT, SSet.comp_const]
      simp [IntervalCorrespondence.intervalFace]
  let G₁ : M.Cylinder (f₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion) :=
    { hom := cylM, over := hCylOver, atSource := hAtSrc, atTarget := hAtTgt }
  have hG₁_cart (c : C _⦋0⦌) :
      IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge c ≫ G₁.hom) := by
    have hEdgeZ : (IntervalCorrespondence.intervalEdge c ≫ G₁.hom) ≫ pullback.fst Z.hom.hom g ∈
        Z.left.marked := by
      rw [Category.assoc, pullback.lift_fst]
      let cEdge : MarkedSSet.sharp.obj (Δ[1] : SSet.{v}) ⟶
          MarkedSSet.flat.obj C ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{v}) :=
        ⟨IntervalCorrespondence.intervalEdge c, fun _ ↦
          ⟨⟨c, by simp [IntervalCorrespondence.intervalEdge, SSet.comp_const]⟩, trivial⟩⟩
      have hcEq : IntervalCorrespondence.intervalEdge c ≫ cylMarked.hom =
          𝟙 (Δ[1] : SSet.{v}) ≫ (cEdge ≫ cylMarked).hom :=
        (Category.id_comp _).symm
      rw [hcEq]
      exact (cEdge ≫ cylMarked).map_mem (show 𝟙 (Δ[1] : SSet.{v}) ∈ (MarkedSSet.sharp.obj Δ[1]).marked from trivial)
    rw [hMarkZ] at hEdgeZ
    exact isCartesianEdge_of_isPullback (IsPullback.of_hasPullback Z.hom.hom g)
      (IntervalCorrespondence.intervalEdge c ≫ G₁.hom) hEdgeZ
  obtain ⟨H_g, hH_cart⟩ := hg
  let G₂ : M.Cylinder ((f₁ ≫ gStar) ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion) :=
    { hom := (f₁ ▷ Δ[1]) ≫ H_g.hom
      over := by rw [Category.assoc, H_g.over, CartesianMonoidalCategory.whiskerRight_snd]
      atSource := by
        rw [← Category.assoc,
          show IntervalCorrespondence.intervalFace C 0 ≫ (f₁ ▷ Δ[1]) =
            f₁ ≫ IntervalCorrespondence.intervalFace _ 0 by
              apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.comp_const],
          Category.assoc, H_g.atSource]
        rfl
      atTarget := by
        rw [← Category.assoc,
          show IntervalCorrespondence.intervalFace C 1 ≫ (f₁ ▷ Δ[1]) =
            f₁ ≫ IntervalCorrespondence.intervalFace _ 1 by
              apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.comp_const],
          Category.assoc, H_g.atTarget] }
  have hG₂_cart (c : C _⦋0⦌) :
      IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge c ≫ G₂.hom) := by
    have hCom : IntervalCorrespondence.intervalEdge c ≫ (f₁ ▷ Δ[1]) =
        IntervalCorrespondence.intervalEdge (f₁.app (op ⦋0⦌) c) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [← Category.assoc, hCom]
    exact hH_cart (f₁.app (op ⦋0⦌) c)
  have : IsIso M.source :=
    inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom g 0).inv)
  exact areHomotopic_of_two_cartesian_cylinders_local hMcart G₁ hG₁_cart G₂ hG₂_cart

/-! ### The universal marked Cartesian fibration over `LTopᵒᵖ` and its inverse-image subcomplexes -/

/-- The classifier `LTopᵒᵖ ⟶ Cat∞ᵒᵖ` whose pullback of `ambientUniversalProjection` is the opposite
of the universal topos fibration `lTopClassifiedProjection (𝟙 LTop.{u})`. -/
abbrev lTopOppositeClassifier :
    (LTop.{u} : SSet.{u + 2}).op ⟶ catInfinity.{u + 1}.op :=
  SSet.opFunctor.map (LTop.{u}.ι ≫ catInfinityOpposite.{u + 1})

/-- The universal marked Cartesian fibration over `LTopᵒᵖ`. -/
abbrev lTopMarkedFibration :
    MarkedSSetOver (LTop.{u} : SSet.{u + 2}).op :=
  cartesianClassifierPullback lTopOppositeClassifier.{u}

theorem rlp_lTopMarkedFibration :
    MarkedSSet.markedAnodyne.rlp lTopMarkedFibration.{u}.hom :=
  cartesianClassifierPullback_rlp lTopOppositeClassifier.{u}

/-- Canonical isomorphism identifying `lTopMarkedFibration.left.obj` with the literal `SSet`
pullback `pullback ambientUniversalProjection.{u + 1}.hom (largeOppositeClassifier LTop.{u}.ι)`. -/
def lTopMarkedFibrationForgetIso :
    lTopMarkedFibration.{u}.left.obj ≅
      pullback ambientUniversalProjection.{u + 1}.hom (largeOppositeClassifier LTop.{u}.ι) :=
  ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
    (MarkedSSet.sharp.map (largeOppositeClassifier LTop.{u}.ι))).map MarkedSSet.forget).isoPullback

theorem lTopMarkedFibrationForgetIso_hom_snd :
    lTopMarkedFibrationForgetIso.{u}.hom ≫
        pullback.snd ambientUniversalProjection.{u + 1}.hom (largeOppositeClassifier LTop.{u}.ι) =
      lTopMarkedFibration.{u}.hom.hom :=
  IsPullback.isoPullback_hom_snd _

theorem isCartesianFibration_lTopMarkedFibration :
    IsCartesianFibration lTopMarkedFibration.{u}.hom.hom :=
  ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 rlp_lTopMarkedFibration.{u}).1

/-- Predicate on vertices of `MarkedSSet.coefficientProjection (U(X.op)) lTopMarkedFibration`
selecting those functors whose opposite is an inverse image functor (preserves `u`-small colimits
and is left exact). -/
@[expose] def isInverseImageCoeffVertex (X : SSet.{u + 1})
    (x : (MarkedSSet.markedCore
      (MarkedSSet.coefficientCotensor ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
        lTopMarkedFibration.{u}).left : SSet.{u + 2}) _⦋0⦌) : Prop :=
  let F := SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} x)
  PresheafAmbient.PreservesSmallColimits.{u} F ∧ IsLeftExact F

/-- The full subcomplex of `MarkedSSet.coefficientProjection (U(X.op)) lTopMarkedFibration` spanned
by inverse-image functors `U(X) ⟶ Z`. -/
abbrev lTopInverseImageCoeffSub (X : SSet.{u + 1}) :
    (MarkedSSet.markedCore
      (MarkedSSet.coefficientCotensor ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
        lTopMarkedFibration.{u}).left : SSet.{u + 2}).Subcomplex :=
  vertexSubcomplex _ (isInverseImageCoeffVertex X)

/-- The projection of the inverse-image coefficient subcomplex to `(LTop.{u}).op`. -/
abbrev lTopInverseImageCoeffProj (X : SSet.{u + 1}) :
    (lTopInverseImageCoeffSub X : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  (lTopInverseImageCoeffSub X).ι ≫
    MarkedSSet.coefficientProjection ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
      lTopMarkedFibration.{u}

private theorem opFunctorCompOpFunctorIso_inv_op_comp (X : SSet.{v}) :
    SSet.opFunctorCompOpFunctorIso.inv.app X.op ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app X) =
      𝟙 X.op := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl

private theorem areEquivalentFunctors_op_of_edge_ulift
    {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    {gStar : A ⟶ B} {C D C' D' : SmallQuasicategory.{u + 1}}
    {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}
    (hEq1 : AreEquivalentFunctors gStar ((SSet.uliftFunctor.{u + 2, u + 1}).map F'))
    (hF'op : AreEquivalentFunctors F' (SSet.opFunctor.map F)) :
    AreEquivalentFunctors (SSet.opFunctor.map gStar)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F) := by
  have : C.1.Quasicategory := C.2
  have : D.1.Quasicategory := D.2
  have : D'.1.Quasicategory := D'.2
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D'.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 D'.2
  have : D.1.op.Quasicategory := quasicategory_op
  have : C.1.op.Quasicategory := quasicategory_op
  have : D.1.op.op.Quasicategory := quasicategory_op
  have h1 := hEq1.op
  have h2 : AreEquivalentFunctors
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map F'))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map F')) :=
    AreEquivalentFunctors.of_iso (uliftOpIso C'.1) (uliftOpIso D'.1)
      (by apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl)
  have h3 : AreEquivalentFunctors
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map F'))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map (SSet.opFunctor.map F))) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hF'op.op
    refine ⟨(SSet.uliftFunctor.{u + 2, u + 1}).map a, (SSet.uliftFunctor.{u + 2, u + 1}).map b,
      categoricalEquivalences_uliftFunctor_map ha, categoricalEquivalences_uliftFunctor_map hb, ?_⟩
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact areHomotopic_uliftFunctor_map hab
  have h4 : AreEquivalentFunctors
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map (SSet.opFunctor.map F)))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F) :=
    AreEquivalentFunctors.of_iso
      ((SSet.uliftFunctor.{u + 2, u + 1}).mapIso (SSet.opFunctorCompOpFunctorIso.app C.1))
      ((SSet.uliftFunctor.{u + 2, u + 1}).mapIso (SSet.opFunctorCompOpFunctorIso.app D.1))
      (by
        simp only [Functor.mapIso_hom, ← Functor.map_comp]
        exact congrArg (SSet.uliftFunctor.{u + 2, u + 1}).map
          (SSet.opFunctorCompOpFunctorIso.hom.naturality F))
  exact h1.trans (h2.trans (h3.trans h4))

/-- `lTopMarkedFibration` is classified by `oppositeOfClassifier (opOpIso ≫ LTop.ι ≫ catInfinityOpposite)`. -/
theorem classifiesLargeCartesianFibration_lTopMarkedFibration :
    ClassifiesLargeCartesianFibration lTopMarkedFibration.{u}.hom.hom
      (oppositeOfClassifier (SSet.opFunctorCompOpFunctorIso.hom.app (LTop.{u} : SSet.{u + 2}) ≫
        LTop.{u}.ι ≫ catInfinityOpposite.{u + 1})) := by
  have hEqCl : oppositeOfClassifier (SSet.opFunctorCompOpFunctorIso.hom.app (LTop.{u} : SSet.{u + 2}) ≫
      LTop.{u}.ι ≫ catInfinityOpposite.{u + 1}) = largeOppositeClassifier LTop.{u}.ι := by
    unfold oppositeOfClassifier largeOppositeClassifier
    rw [SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc,
      opFunctorCompOpFunctorIso_inv_op_comp, Category.id_comp]
  refine ⟨isCartesianFibration_lTopMarkedFibration.{u}, ?_⟩
  rw [hEqCl]
  exact .of_iso lTopMarkedFibrationForgetIso.{u} lTopMarkedFibrationForgetIso_hom_snd.{u}

private theorem isInverseImage_of_areEquivalentFunctors_ulift
    {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    {G : A ⟶ B} {C D : SmallQuasicategory.{u + 1}} {F : C.1 ⟶ D.1}
    (hC : IsInfinityTopos.{u, u + 1} C.1) (hFLTop : IsLTopMorphism.{u} F)
    (hEq : AreEquivalentFunctors G ((SSet.uliftFunctor.{u + 2, u + 1}).map F)) :
    PresheafAmbient.PreservesSmallColimits.{u} G ∧ IsLeftExact G := by
  have : C.1.Quasicategory := C.2
  have : D.1.Quasicategory := D.2
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 C.2
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 D.2
  have hLexF : IsLeftExact F :=
    (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).2
      (fun K hK c hc ↦ hFLTop.2 K c hc)
  have hColU : PresheafAmbient.PreservesSmallColimits.{u} ((SSet.uliftFunctor.{u + 2, u + 1}).map F) :=
    (preservesSmallColimits_ulift_iff.{u, u + 1} F).2 hFLTop.1
  have hLexU : IsLeftExact ((SSet.uliftFunctor.{u + 2, u + 1}).map F) :=
    (isLeftExact_ulift_iff F).2 hLexF
  exact ⟨hEq.preservesSmallColimits_iff.2 hColU, hEq.isLeftExact_iff.2 hLexU⟩

theorem areEquivalentFunctors_op_associatedRight_lTopMarkedFibration
    (g : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
    {gStar : pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 1) ⟶
      pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 0)}
    (hg : (IntervalCorrespondence.ofEdge lTopMarkedFibration.{u}.hom.hom g).IsAssociatedRight gStar) :
    ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      IsInfinityTopos.{u, u + 1} C.1 ∧ IsInfinityTopos.{u, u + 1} D.1 ∧
      IsLTopMorphism.{u} F ∧
      AreEquivalentFunctors (SSet.opFunctor.map gStar) ((SSet.uliftFunctor.{u + 2, u + 1}).map F) := by
  have : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom _)
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom _)
  let eL : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
    opEdgeMap g ≫ SSet.opFunctorCompOpFunctorIso.hom.app (LTop.{u} : SSet.{u + 2})
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      eL ≫ LTop.{u}.ι = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hMem : SSet.yonedaEquiv (eL ≫ LTop.{u}.ι) ∈ LTop.{u}.obj (op ⦋1⦌) := by
    rw [SSet.yonedaEquiv_comp]; exact Subtype.property _
  rw [hF, mem_LTop_catInfinityEdgeOf_iff] at hMem
  obtain ⟨hC, hD, hFLTop⟩ := hMem
  obtain ⟨C', D', F', hF'⟩ : ∃ (C' D' : SmallQuasicategory.{u + 1}) (F' : C'.1 ⟶ D'.1),
      opEdgeMap g ≫ SSet.opFunctorCompOpFunctorIso.hom.app (LTop.{u} : SSet.{u + 2}) ≫
        LTop.{u}.ι ≫ catInfinityOpposite.{u + 1} = catInfinityEdgeOf F' :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hEq1 : AreEquivalentFunctors gStar ((SSet.uliftFunctor.{u + 2, u + 1}).map F') :=
    classifiesLargeCartesianFibration_lTopMarkedFibration.{u}.areEquivalentFunctors_edge g hg hF'
  have hF'op : AreEquivalentFunctors F' (SSet.opFunctor.map F) := by
    apply AreEquivalentFunctors.of_opposite
    have hF'2 : (eL ≫ LTop.{u}.ι) ≫ catInfinityOpposite.{u + 1} = catInfinityEdgeOf F' := by
      simpa only [eL, Category.assoc] using hF'
    rw [hF] at hF'2
    exact hF'2
  exact ⟨C, D, F, hC, hD, hFLTop, areEquivalentFunctors_op_of_edge_ulift hEq1 hF'op⟩

/-- For every edge `g` in `(LTop.{u}).op`, the associated right functor `g^*` of
`lTopMarkedFibration` along `g` has opposite preserving `u`-small colimits and left exact. -/
theorem isInverseImage_op_associatedRight_lTopMarkedFibration
    (g : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)
    {gStar : pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 1) ⟶
      pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 0)}
    (hg : (IntervalCorrespondence.ofEdge lTopMarkedFibration.{u}.hom.hom g).IsAssociatedRight gStar) :
    PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map gStar) ∧
      IsLeftExact (SSet.opFunctor.map gStar) := by
  have : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom _)
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom _)
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 0)).op.Quasicategory :=
    quasicategory_op
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 1)).op.Quasicategory :=
    quasicategory_op
  obtain ⟨_, _, _, hC, _, hFLTop, hEq⟩ :=
    areEquivalentFunctors_op_associatedRight_lTopMarkedFibration g hg
  exact isInverseImage_of_areEquivalentFunctors_ulift hC hFLTop hEq

/-- `lTopInverseImageCoeffProj X : lTopInverseImageCoeffSub X ⟶ LTopᵒᵖ` is a right fibration. -/
theorem rightFibrations_lTopInverseImageCoeffProj (X : SSet.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X) :
    rightFibrations (lTopInverseImageCoeffProj X) := by
  have : X.Quasicategory := hX.quasicategory
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op).op.Quasicategory := quasicategory_op
  refine rightFibrations_vertexSubcomplex_comp
    (MarkedSSet.rightFibrations_coefficientProjection _ _ rlp_lTopMarkedFibration.{u})
    fun e he ↦ ?_
  let p := MarkedSSet.coefficientProjection ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    lTopMarkedFibration.{u}
  let g := SSet.yonedaEquiv.symm e ≫ p
  have hpZ : IsCartesianFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration lTopMarkedFibration.{u}.hom.hom := hpZ.innerFibration
  have hQuasi (t : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
      (pullback lTopMarkedFibration.{u}.hom.hom t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom t)
  have := hQuasi (edgeEndpointPoint g 0)
  have := hQuasi (edgeEndpointPoint g 1)
  have := hQuasi (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) ((MarkedSSet.markedCore _).toSSet.δ 1 e)))
  have := hQuasi (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) ((MarkedSSet.markedCore _).toSSet.δ 0 e)))
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 0)).op.Quasicategory :=
    quasicategory_op
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 1)).op.Quasicategory :=
    quasicategory_op
  have : (pullback lTopMarkedFibration.{u}.hom.hom
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) ((MarkedSSet.markedCore _).toSSet.δ 1 e)))).op.Quasicategory :=
    quasicategory_op
  have : (pullback lTopMarkedFibration.{u}.hom.hom
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) ((MarkedSSet.markedCore _).toSSet.δ 0 e)))).op.Quasicategory :=
    quasicategory_op
  have hEdgeCart : IsCartesianFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom g) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ g) hpZ
  obtain ⟨gStar, hgStar⟩ := (IntervalCorrespondence.ofEdge lTopMarkedFibration.{u}.hom.hom g).exists_isAssociatedRight hEdgeCart
  have hHom := areHomotopic_of_coefficientEdge rlp_lTopMarkedFibration.{u} e hgStar
  have ⟨hColG, hLexG⟩ := isInverseImage_op_associatedRight_lTopMarkedFibration g hgStar
  let eIso0 := SSet.opFunctor.mapIso (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t)
    (edgeEndpointPoint_eq_const_δ p e 0)))
  let eIso1 := SSet.opFunctor.mapIso (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t)
    (edgeEndpointPoint_eq_const_δ p e 1)))
  have hEq : AreEquivalentFunctors
      (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
        ((MarkedSSet.markedCore _).toSSet.δ 1 e)))
      (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
        ((MarkedSSet.markedCore _).toSSet.δ 0 e)) ≫
        (eIso0.hom ≫ SSet.opFunctor.map gStar)) := by
    have hOp := hHom.op
    have hIso1 : AreEquivalentFunctors
        (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
          ((MarkedSSet.markedCore _).toSSet.δ 1 e)))
        (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
          ((MarkedSSet.markedCore _).toSSet.δ 1 e) ≫
          (eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t)
            (edgeEndpointPoint_eq_const_δ p e 1))).hom)) :=
      AreEquivalentFunctors.of_iso (Iso.refl _) eIso1 (by simp [eIso1, Functor.map_comp])
    exact hIso1.trans (AreEquivalentFunctors.of_areHomotopic (by
      simpa only [eIso0, Functor.mapIso_hom, Functor.map_comp, Category.assoc] using hOp))
  have hEqG : AreEquivalentFunctors (eIso0.hom ≫ SSet.opFunctor.map gStar) (SSet.opFunctor.map gStar) :=
    AreEquivalentFunctors.of_iso eIso0 (Iso.refl _) (by simp)
  have hCol1 : PresheafAmbient.PreservesSmallColimits.{u} (eIso0.hom ≫ SSet.opFunctor.map gStar) :=
    hEqG.preservesSmallColimits_iff.2 hColG
  have hLex1 : IsLeftExact (eIso0.hom ≫ SSet.opFunctor.map gStar) :=
    hEqG.isLeftExact_iff.2 hLexG
  exact ⟨hEq.preservesSmallColimits_iff.2 (preservesSmallColimits_comp he.1 hCol1),
    hEq.isLeftExact_iff.2 (he.2.comp hLex1)⟩

end

end HigherToposTheory.ToposShape
