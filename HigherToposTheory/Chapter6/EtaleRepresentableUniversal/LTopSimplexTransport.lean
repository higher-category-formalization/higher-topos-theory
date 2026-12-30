module

public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoSimplexTransport
public import HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.CoherentNerveTriangles
import all HigherToposTheory.Chapter5.UndercategoryNerveMappingSpaces
import all HigherToposTheory.Chapter6.LTopCoherentNerve
import all HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import all HigherToposTheory.Chapter6.SectionPairEdges

/-!
# Undercategory 2-simplex transport in `LTop`

This module specializes `TwoSimplexTransport.ambientUniversal_twoSimplex_square` to 2-simplices in
the ambient universal fibration `ambientUniversalProjection.{u + 1}` lying over the opposite of an
undercategory triangle `leftMappingSpaceTriangle σ : Δ[2] ⟶ LTop.{u}` (`σ : LTopUnderPoint hp hφ`).

The main results are:
- `triangleHomotopy_revForward_op`: `NativeCoherentOpposite.revForward ⦋2⦌` preserves
  `triangleHomotopy` on the nose.
- `ambientMarkedEvaluation_action_lTopUnderPoint`: the action of `ambientMarkedEvaluation.{u + 1}`
  along `σ.homotopy` at an object `U : X` equals `U₂(inverseImageEdgeAt (σ.comparison h) U)`.
- `lTopUnderPoint_matchesSections_of_twoSimplex`: any 2-simplex `τ` in
  `ambientUniversalProjection.{u + 1}.left` over the opposite of `leftMappingSpaceTriangle σ`
  whose straightened faces are `(e₀₁, α, β)` and whose vertex 2 straightens to `U` yields
  `σ.MatchesSections h α β`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SimplicialThickening
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The opposite 2-simplex in `ambientOppositeCatInfinity.{u + 1}` associated to a point
`σ : LTopUnderPoint hp hφ` in an undercategory of `LTop.{u}`. -/
@[expose] def lTopUnderPointAmbientSimplex {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
  (stdSimplex.opIso ⦋2⦌).inv ≫
    SSet.opFunctor.map (leftMappingSpaceTriangle σ ≫ LTop.{u}.ι) ≫
    catInfinity.oppositeIso.hom

/-- Local helper: `SSet.yonedaEquiv (stdSimplex.map u ≫ f) = cosimplicialThickening.map u ≫ SSet.yonedaEquiv f`. -/
private theorem yonedaEquiv_stdSimplex_map_comp {B : SmallSimplicialCategory.{u}} {m n : ℕ}
    (u : ⦋m⦌ ⟶ ⦋n⦌) (f : (Δ[n] : SSet.{u}) ⟶ simplicialNerveFunctor.obj B) :
    SSet.yonedaEquiv (stdSimplex.map u ≫ f) =
      cosimplicialThickening.map u ≫ SSet.yonedaEquiv f := by
  have hNat := ConcreteCategory.congr_hom (f.naturality u.op) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
  have hLHS : SSet.yonedaEquiv (stdSimplex.map u ≫ f) =
      f.app (op ⦋m⦌) ((stdSimplex.obj ⦋n⦌).map u.op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) := by
    rw [SSet.yonedaEquiv_comp]
    congr 1
  exact hLHS.trans hNat

/-- Local helper: evaluating `simplicialULiftExpComparison` at `ULift.up U` equals `U(evalAtVertex U)`. -/
private theorem simplicialULiftExpComparison_evalAtVertex {X Y : SSet.{u}} (U : X _⦋0⦌) :
    simplicialULiftExpComparison.{u, u + 1} X Y ≫
        evalAtVertex (ULift.up U) ((SSet.uliftFunctor.{u + 1, u}).obj Y) =
      (SSet.uliftFunctor.{u + 1, u}).map (evalAtVertex U Y) := by
  let F := SSet.uliftFunctor.{u + 1, u}
  have hL : simplicialULiftExpComparison.{u, u + 1} X Y ≫
      evalAtVertex (ULift.up U) (F.obj Y) =
      lift (SSet.const (ULift.up U)) (𝟙 (F.obj ((ihom X).obj Y))) ≫
        uncurry (simplicialULiftExpComparison.{u, u + 1} X Y) := by
    change simplicialULiftExpComparison.{u, u + 1} X Y ≫
      lift (SSet.const (ULift.up U)) (𝟙 _) ≫ (ihom.ev (F.obj X)).app (F.obj Y) = _
    rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
    congr 1
  rw [hL]
  dsimp only [simplicialULiftExpComparison]
  rw [uncurry_curry, ← Category.assoc]
  have hLiftμ : lift (SSet.const (ULift.up U)) (𝟙 (F.obj ((ihom X).obj Y))) ≫
      Functor.LaxMonoidal.μ F X ((ihom X).obj Y) =
      F.map (lift (SSet.const U) (𝟙 ((ihom X).obj Y))) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext; apply Prod.ext
    · exact congrArg ULift.down (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst F _ _) d) _)
    · exact congrArg ULift.down (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd F _ _) d) _)
  rw [hLiftμ, ← Functor.map_comp]
  rfl

private theorem yonedaEquiv_fromUnit_comp {Y : SSet.{u}} (g : 𝟙_ SSet.{u} ⟶ Y) :
    SSet.yonedaEquiv (CartesianMonoidalCategory.isTerminalTensorUnit.from (Δ[0] : SSet.{u}) ≫ g) =
      SSet.unitHomEquiv Y g := by
  rw [SSet.yonedaEquiv_comp]
  rfl

private theorem unitHomEquiv_comp {X Y : SSet.{u}} (g : 𝟙_ SSet.{u} ⟶ X) (f : X ⟶ Y) :
    f.app (op ⦋0⦌) (SSet.unitHomEquiv X g) = SSet.unitHomEquiv Y (g ≫ f) := rfl

/-- Local definition of the enriched opposite functor (definitionally identical to
`enrichedOppositeFunctor` in `PointedSpacesClassifier`). -/
private def enrichedOpFunctor {A B : SmallSimplicialCategory.{u}}
    (F : A ⟶ B) : NativeCoherentOpposite.O A ⟶ NativeCoherentOpposite.O B where
  obj x := op (F.obj x.unop)
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ F.map z.unop x.unop =
      (F.map y.unop x.unop ⊗ₘ F.map z.unop y.unop) ≫
        eComp SSet.{u} (op (F.obj x.unop)) (op (F.obj y.unop)) (op (F.obj z.unop))
    rw [eComp_op_eq, eComp_op_eq, Category.assoc, F.map_comp]
    exact (BraidedCategory.braiding_naturality_assoc _ _ _).symm

/-- `NativeCoherentOpposite.revForward ⦋2⦌` preserves `middleEdge` on the nose. -/
private theorem middleEdge_revForward :
    middleEdge ≫ homMap (NativeCoherentOpposite.revForward.{u} ⦋2⦌)
      (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := op ⟨⟨2⟩⟩) (d := op ⟨⟨0⟩⟩) rfl rfl =
    (middleEdge : (Δ[1] : SSet.{u}) ⟶ ((⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶[SSet.{u}] ⟨⟨2⟩⟩)) := by
  have : Quiver.IsThin ((⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩) :=
    fun _ _ ↦ ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  apply nerve.ext_of_isThin (C := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩) (n := op ⦋1⦌)
  funext i
  apply SimplicialThickening.Path.ext
  ext ⟨t⟩
  have hmem (P : SimplicialThickening.Path (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩) (s : Fin 3) :
      ULift.up s ∈ (NativeCoherentOpposite.revPath P).I ↔ ULift.up s.rev ∈ P.I := by
    constructor
    · rintro ⟨⟨a⟩, ha, heq⟩
      have hs : a.rev = s := congrArg ULift.down heq
      subst hs
      simpa using ha
    · intro h
      exact ⟨ULift.up s.rev, h, congrArg ULift.up (Fin.rev_rev s)⟩
  change ULift.up t ∈ (NativeCoherentOpposite.revPath ((SSet.yonedaEquiv middleEdge).obj i)).I ↔
    ULift.up t ∈ ((SSet.yonedaEquiv middleEdge).obj i).I
  rw [hmem]
  let p₀₂ : (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩ :=
    thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide)
  let p₀₁₂ : (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩ :=
    (thickeningEndpointPath (⟨0⟩ : ULift.{u} (Fin 3)) ⟨1⟩ (by decide) :
      (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
    (thickeningEndpointPath (⟨1⟩ : ULift.{u} (Fin 3)) ⟨2⟩ (by decide) :
      (⟨⟨1⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨2⟩⟩)
  have hle : p₀₂.I ⊆ p₀₁₂.I := by
    intro ⟨x⟩ hx
    change ULift.up x ∈ ({ULift.up (0 : Fin 3), ULift.up (2 : Fin 3)} : Set _) at hx
    change ULift.up x ∈ ({ULift.up (0 : Fin 3), ULift.up (1 : Fin 3)} : Set _) ∪
      {ULift.up (1 : Fin 3), ULift.up (2 : Fin 3)}
    fin_cases x <;> simp_all
  have hYonMid : SSet.yonedaEquiv (middleEdge.{u}) =
      ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE hle) : p₀₂ ⟶ p₀₁₂) :=
    Equiv.apply_symm_apply SSet.yonedaEquiv _
  have h0 : ((SSet.yonedaEquiv (middleEdge.{u})).obj 0).I = {ULift.up (0 : Fin 3), ULift.up (2 : Fin 3)} := by
    exact congrArg (fun f : ComposableArrows _ 1 ↦ (f.obj 0).I) hYonMid
  have h1 : ((SSet.yonedaEquiv (middleEdge.{u})).obj 1).I =
      {ULift.up (0 : Fin 3), ULift.up (1 : Fin 3), ULift.up (2 : Fin 3)} := by
    have h1' := congrArg (fun f : ComposableArrows _ 1 ↦ (f.obj 1).I) hYonMid
    refine h1'.trans ?_
    ext ⟨s⟩
    change ULift.up s ∈ ({ULift.up (0 : Fin 3), ULift.up (1 : Fin 3)} : Set _) ∪
        {ULift.up (1 : Fin 3), ULift.up (2 : Fin 3)} ↔ _
    fin_cases s <;> simp
  fin_cases i
  · change ULift.up t.rev ∈ ((SSet.yonedaEquiv middleEdge.{u}).obj 0).I ↔
      ULift.up t ∈ ((SSet.yonedaEquiv middleEdge.{u}).obj 0).I
    rw [h0]; fin_cases t <;> decide
  · change ULift.up t.rev ∈ ((SSet.yonedaEquiv middleEdge.{u}).obj 1).I ↔
      ULift.up t ∈ ((SSet.yonedaEquiv middleEdge.{u}).obj 1).I
    rw [h1]; fin_cases t <;> decide

/-- `triangleHomotopy` is strictly preserved by `NativeCoherentOpposite.revForward ⦋2⦌` composed
with `enrichedOpFunctor`. -/
private theorem triangleHomotopy_revForward_op {B : SmallSimplicialCategory.{u}}
    (F : cosimplicialThickening.obj ⦋2⦌ ⟶ B) {a c : B}
    (ha : F.obj ⟨⟨0⟩⟩ = a) (hc : F.obj ⟨⟨2⟩⟩ = c) :
    triangleHomotopy ((NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u}
        (enrichedOpFunctor F))
      (a := op c) (c := op a) (congrArg op hc) (congrArg op ha) =
    triangleHomotopy F ha hc := by
  subst ha hc
  unfold triangleHomotopy
  change middleEdge ≫ homMap (NativeCoherentOpposite.revForward ⦋2⦌)
      (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := op ⟨⟨2⟩⟩) (d := op ⟨⟨0⟩⟩) rfl rfl ≫
    F.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ = middleEdge ≫ F.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩
  rw [← Category.assoc, middleEdge_revForward]

/-- Exact identification of `SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ)` with the
opposite-reversed functor of `undercategoryTriangle lTopNerveIso σ ≫ lTopSubcategory.inclusion`. -/
private theorem yonedaEquiv_lTopUnderPointAmbientSimplex {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) :
    SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ) =
      (NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u + 2}
        (enrichedOpFunctor
          (undercategoryTriangle lTopNerveIso.{u} σ ≫ lTopSubcategory.{u}.inclusion)) := by
  unfold lTopUnderPointAmbientSimplex
  have hTri : leftMappingSpaceTriangle σ ≫ LTop.{u}.ι =
      (leftMappingSpaceTriangle σ ≫ lTopNerveIso.{u}.inv) ≫
        simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion := by
    rw [Category.assoc, ← lTopNerveIso_hom_ι, Iso.inv_hom_id_assoc]
  rw [hTri, SSet.opFunctor.map_comp, Category.assoc]
  have hNat : SSet.opFunctor.map (simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion) ≫
      catInfinity.oppositeIso.hom =
      (coherentNerveOpIso lTopSimplicial.{u}).hom ≫
        simplicialNerveFunctor.map (enrichedOpFunctor lTopSubcategory.{u}.inclusion) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    rfl
  rw [hNat, ← Category.assoc (SSet.opFunctor.map _)]
  have hComp : ((stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (leftMappingSpaceTriangle σ ≫ lTopNerveIso.{u}.inv) ≫
      (coherentNerveOpIso lTopSimplicial.{u}).hom) =
      (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (leftMappingSpaceTriangle σ) ≫
        (nerveIsoOp lTopNerveIso.{u}).hom := by
    simp only [nerveIsoOp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      SSet.opFunctor.map_comp, Category.assoc]
  rw [← Category.assoc, hComp, SSet.yonedaEquiv_comp]
  have hOpp := yonedaEquiv_opposite_iso lTopNerveIso.{u} σ
  change (SSet.yonedaEquiv ((stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map (leftMappingSpaceTriangle σ) ≫
      (nerveIsoOp lTopNerveIso.{u}).hom)).comp SSet.{u + 2}
      (enrichedOpFunctor lTopSubcategory.{u}.inclusion) = _
  rw [hOpp]
  rfl

theorem lTopUnderPointAmbientSimplex_obj_zero {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) :
    (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ)).obj ⟨⟨0⟩⟩ = op Z.val := by
  rw [yonedaEquiv_lTopUnderPointAmbientSimplex]
  exact congrArg (fun w : LTopStrict.{u} ↦ op w.val) (undercategoryTriangle_two lTopNerveIso.{u} σ)

theorem lTopUnderPointAmbientSimplex_obj_two {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) :
    (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ)).obj ⟨⟨2⟩⟩ = op X.val := by
  rw [yonedaEquiv_lTopUnderPointAmbientSimplex]
  exact congrArg (fun w : LTopStrict.{u} ↦ op w.val) (undercategoryTriangle_zero lTopNerveIso.{u} σ)

theorem lTopUnderPointAmbientSimplex_obj_one {X A Z : LTopStrict.{u}} {p : X.val.1 ⟶ A.val.1}
    {hp : IsInverseImageFunctor p} {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) :
    (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ)).obj ⟨⟨1⟩⟩ = op A.val := by
  rw [yonedaEquiv_lTopUnderPointAmbientSimplex]
  have h1 : (undercategoryTriangle lTopNerveIso.{u} σ).obj ⟨⟨1⟩⟩ = A := by
    have h := stdSimplex_δ_one_leftMappingSpaceEdge σ
    have hV : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫
        leftMappingSpaceTriangle σ = SSet.const (lTopVertex A) := by
      have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 =
          SimplexCategory.δ (1 : Fin 2) ≫ AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ := by
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl
      rw [hc, Functor.map_comp, Category.assoc]
      change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) ≫
          leftMappingSpaceTriangle σ = SSet.const (lTopVertex A)
      rw [map_inr_leftMappingSpaceTriangle, ← Category.assoc, h, SSet.const_comp,
        simplicialUndercategoryProjection_undercategoryVertex]
    have hInv : (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫
        leftMappingSpaceTriangle σ) ≫ lTopNerveIso.{u}.inv =
        SSet.const (simplicialNerveVertex (C := ForgetEnrichment SSet.{u + 2} lTopSimplicial.{u}) A) := by
      rw [hV, SSet.const_comp]
      exact congrArg SSet.const
        (ConcreteCategory.congr_hom (NatTrans.congr_app lTopNerveIso.{u}.hom_inv_id (op ⦋0⦌)) _)
    have hObj := congrArg (fun F : cosimplicialThickening.obj ⦋0⦌ ⟶ lTopSimplicial.{u} ↦ F.obj ⟨⟨0⟩⟩)
      (congrArg SSet.yonedaEquiv hInv)
    rw [Category.assoc, SSet.yonedaEquiv_const] at hObj
    have hPre : (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫
        (leftMappingSpaceTriangle σ ≫ lTopNerveIso.{u}.inv))).obj ⟨⟨0⟩⟩ =
        (undercategoryTriangle lTopNerveIso.{u} σ).obj ⟨⟨1⟩⟩ := by
      rw [yonedaEquiv_stdSimplex_map_comp]; rfl
    exact hPre.symm.trans hObj
  exact congrArg (fun w : LTopStrict.{u} ↦ op w.val) h1

/-- The triangle homotopy of `lTopUnderPointAmbientSimplex σ` is `σ.homotopy` composed with
`lTopSubcategory.inclusion.map X Z`. -/
theorem triangleHomotopy_lTopUnderPointAmbientSimplex {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) :
    triangleHomotopy (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ))
      (lTopUnderPointAmbientSimplex_obj_zero σ) (lTopUnderPointAmbientSimplex_obj_two σ) =
    σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z := by
  have hEq := yonedaEquiv_lTopUnderPointAmbientSimplex σ
  have h1 : ∀ (G : cosimplicialThickening.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1})
      (hG : G = (NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u + 2}
        (enrichedOpFunctor
          (undercategoryTriangle lTopNerveIso.{u} σ ≫ lTopSubcategory.{u}.inclusion)))
      (h0 : G.obj ⟨⟨0⟩⟩ = op Z.val) (h2 : G.obj ⟨⟨2⟩⟩ = op X.val),
      triangleHomotopy G h0 h2 = σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z := by
    rintro _ rfl h0 h2
    rw [triangleHomotopy_revForward_op (undercategoryTriangle lTopNerveIso.{u} σ ≫
        lTopSubcategory.{u}.inclusion)
      (congrArg (fun w : LTopStrict.{u} ↦ w.val) (undercategoryTriangle_zero lTopNerveIso.{u} σ))
      (congrArg (fun w : LTopStrict.{u} ↦ w.val) (undercategoryTriangle_two lTopNerveIso.{u} σ))]
    unfold triangleHomotopy LTopUnderPoint.homotopy undercategoryHomotopy
    have hComp := RightMappingComparison.homMap_comp
      (rfl : undercategoryTriangle lTopNerveIso.{u} σ ≫ lTopSubcategory.{u}.inclusion = _)
      (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := X) (d := Z)
      (undercategoryTriangle_zero lTopNerveIso.{u} σ) (undercategoryTriangle_two lTopNerveIso.{u} σ)
      rfl rfl
      (congrArg (fun w : LTopStrict.{u} ↦ w.val) (undercategoryTriangle_zero lTopNerveIso.{u} σ))
      (congrArg (fun w : LTopStrict.{u} ↦ w.val) (undercategoryTriangle_two lTopNerveIso.{u} σ))
    rw [← hComp, ← Category.assoc]
    change triangleHomotopy (undercategoryTriangle lTopNerveIso.{u} σ) _ _ ≫
        homMap lTopSubcategory.{u}.inclusion rfl rfl = _
    simp only [homMap, eqToHom_refl, Category.comp_id]
  exact h1 _ hEq _ _

/-- The 0→1 edge vertex of `lTopUnderPointAmbientSimplex σ` is `(catInfinity.homVertexEquiv A.val Z.val).symm ψ`
whenever `σ.HasFunctor hψ`. -/
theorem lTopUnderPointAmbientSimplex_edge01_vertex {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ) :
    SSet.yonedaEquiv
      (thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
        homMap (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ))
          (lTopUnderPointAmbientSimplex_obj_zero σ) (lTopUnderPointAmbientSimplex_obj_one σ)) =
      (catInfinity.homVertexEquiv A.val Z.val).symm ψ := by
  have hEdge : stdSimplex.δ (2 : Fin 3) ≫ lTopUnderPointAmbientSimplex σ =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hψ).edge ≫ LTop.{u}.ι) ≫
        catInfinity.oppositeIso.hom := by
    unfold lTopUnderPointAmbientSimplex
    have hRev : stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.opIso ⦋2⦌).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 3)) := by
      apply SSet.yonedaEquiv.injective
      apply SSet.opObjEquiv.injective
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      fin_cases i <;> rfl
    rw [← Category.assoc, hRev, Category.assoc, ← SSet.opFunctor.map_comp_assoc,
      ← Category.assoc (stdSimplex.δ (0 : Fin 3))]
    have hFace0 : stdSimplex.δ (0 : Fin 3) ≫ leftMappingSpaceTriangle σ =
        SSet.yonedaEquiv.symm (lTopEdge hψ).edge := by
      have hInr : stdSimplex.δ (0 : Fin 3) =
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      rw [hInr, map_inr_leftMappingSpaceTriangle]
      exact h
    rw [hFace0]
  have h1 : SSet.yonedaEquiv
      (thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
        homMap (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ))
          (lTopUnderPointAmbientSimplex_obj_zero σ) (lTopUnderPointAmbientSimplex_obj_one σ)) =
      (catInfinity.homVertexEquiv A.val Z.val).symm ψ := by
    have hComp : (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ lTopUnderPointAmbientSimplex σ) :
        cosimplicialThickening.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u + 1}) =
        cosimplicialThickening.map (SimplexCategory.δ (2 : Fin 3)) ≫
          SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ) :=
      yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ (2 : Fin 3))
        (lTopUnderPointAmbientSimplex σ)
    have hEdge' : stdSimplex.δ (2 : Fin 3) ≫ lTopUnderPointAmbientSimplex σ =
        ((arrowNerveEdge (LTopStrict.hom hψ)).op.val ≫
          simplicialNerveFunctor.map (enrichedOpFunctor lTopSubcategory.{u}.inclusion)) := by
      rw [hEdge]
      have hNat : SSet.opFunctor.map (simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion) ≫
          catInfinity.oppositeIso.hom =
          (coherentNerveOpIso lTopSimplicial.{u}).hom ≫
            simplicialNerveFunctor.map (enrichedOpFunctor lTopSubcategory.{u}.inclusion) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      have hL : SSet.yonedaEquiv.symm (lTopEdge hψ).edge ≫ LTop.{u}.ι =
          (SSet.yonedaEquiv.symm (lTopEdge hψ).edge ≫ lTopNerveIso.{u}.inv) ≫
            simplicialNerveFunctor.map lTopSubcategory.{u}.inclusion := by
        rw [Category.assoc, ← lTopNerveIso_hom_ι, Iso.inv_hom_id_assoc]
      rw [hL, SSet.opFunctor.map_comp, Category.assoc, hNat]
      have hOp := opEdgeMap_nerveIsoEdge lTopNerveIso.{u} (LTopStrict.hom hψ)
      have hOp' : (stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hψ).edge ≫ lTopNerveIso.{u}.inv) ≫
          (coherentNerveOpIso lTopSimplicial.{u}).hom =
          (arrowNerveEdge (LTopStrict.hom hψ)).op.val := by
        have hEdgeEq : (lTopEdge hψ).edge = (nerveIsoEdge lTopNerveIso.{u} (LTopStrict.hom hψ)).edge :=
          rfl
        rw [hEdgeEq]
        simpa only [opEdgeMap, nerveIsoOp, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
          SSet.opFunctor.map_comp, Category.assoc] using hOp
      simpa only [Category.assoc] using congrArg (· ≫ simplicialNerveFunctor.map
        (enrichedOpFunctor lTopSubcategory.{u}.inclusion)) hOp'
    have hCE := coherentNerveEdgeEquiv_op (arrowNerveEdge (LTopStrict.hom hψ))
    have hArr := coherentNerveEdgeEquiv_arrowNerveEdge (LTopStrict.hom hψ)
    have hPt : SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 2} (LTopStrict.hom hψ) ≫
        lTopSubcategory.{u}.inclusion.map A Z) = (catInfinity.homVertexEquiv A.val Z.val).symm ψ := by
      have := lTopArrow_ι hψ
      change SSet.unitHomEquiv _ (lTopArrow hψ ≫ lTopSubcategory.{u}.inclusion.map A Z) = _
      rw [this]
      rfl
    rw [← hPt]
    have hE1 : thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
        homMap (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ))
          (lTopUnderPointAmbientSimplex_obj_zero σ) (lTopUnderPointAmbientSimplex_obj_one σ) =
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
        homMap (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ lTopUnderPointAmbientSimplex σ))
          (by rw [hComp]; exact lTopUnderPointAmbientSimplex_obj_zero σ)
          (by rw [hComp]; exact lTopUnderPointAmbientSimplex_obj_one σ) := by
      have hMap := RightMappingComparison.homMap_comp hComp.symm
        (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := ⟨⟨0⟩⟩) (d := ⟨⟨1⟩⟩) rfl rfl
        (lTopUnderPointAmbientSimplex_obj_zero σ) (lTopUnderPointAmbientSimplex_obj_one σ)
        (by rw [hComp]; exact lTopUnderPointAmbientSimplex_obj_zero σ)
        (by rw [hComp]; exact lTopUnderPointAmbientSimplex_obj_one σ)
      rw [← hMap, ← Category.assoc]
      congr 1
      have : Quiver.IsThin ((⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) :=
        fun _ _ ↦ ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
      have hSub : Subsingleton ((Δ[0] : SSet.{u + 2}) ⟶
          ((⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶[SSet.{u + 2}] ⟨⟨1⟩⟩)) :=
        ⟨fun a b ↦ by
          apply SSet.yonedaEquiv.injective
          apply nerve.ext_of_isThin (C := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩)
            (n := op ⦋0⦌)
          funext i; fin_cases i; apply SimplicialThickening.Path.ext; ext ⟨t⟩
          fin_cases t
          · exact iff_of_true (SimplicialThickening.Path.left _) (SimplicialThickening.Path.left _)
          · exact iff_of_true (SimplicialThickening.Path.right _) (SimplicialThickening.Path.right _)
          · exact iff_of_false
              (fun h ↦ by
                have := SimplicialThickening.Path.le_right _ _ h
                exact absurd this (by decide))
              (fun h ↦ by
                have := SimplicialThickening.Path.le_right _ _ h
                exact absurd this (by decide))⟩
      exact hSub.elim _ _
    rw [hE1]
    have hE2 : ∀ (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
        (he : e = (arrowNerveEdge (LTopStrict.hom hψ)).op.val ≫
          simplicialNerveFunctor.map (enrichedOpFunctor lTopSubcategory.{u}.inclusion))
        (h0 : (SSet.yonedaEquiv e).obj ⟨⟨0⟩⟩ = op Z.val)
        (h1 : (SSet.yonedaEquiv e).obj ⟨⟨1⟩⟩ = op A.val),
        SSet.yonedaEquiv (thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
          homMap (SSet.yonedaEquiv e) h0 h1) =
        SSet.unitHomEquiv (A.val ⟶[SSet.{u + 2}] Z.val)
          (eHomEquiv SSet.{u + 2} (LTopStrict.hom hψ) ≫ lTopSubcategory.{u}.inclusion.map A Z) := by
      rintro _ rfl h0 h1
      have hYon : SSet.yonedaEquiv ((arrowNerveEdge (LTopStrict.hom hψ)).op.val ≫
          simplicialNerveFunctor.map (enrichedOpFunctor lTopSubcategory.{u}.inclusion)) =
          (SSet.yonedaEquiv (arrowNerveEdge (LTopStrict.hom hψ)).op.val).comp SSet.{u + 2}
            (enrichedOpFunctor lTopSubcategory.{u}.inclusion) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      have hS0 : (SSet.yonedaEquiv (arrowNerveEdge (LTopStrict.hom hψ)).op.val).obj ⟨⟨0⟩⟩ = op Z :=
        (coherentNerveEdge_source _).symm.trans (arrowNerveEdge (LTopStrict.hom hψ)).op.property.1
      have hS1 : (SSet.yonedaEquiv (arrowNerveEdge (LTopStrict.hom hψ)).op.val).obj ⟨⟨1⟩⟩ = op A :=
        (coherentNerveEdge_target _).symm.trans (arrowNerveEdge (LTopStrict.hom hψ)).op.property.2
      have hEqCE : SSet.yonedaEquiv (thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
          homMap (SSet.yonedaEquiv (arrowNerveEdge (LTopStrict.hom hψ)).op.val) hS0 hS1) =
          SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 2} (LTopStrict.hom hψ)) := by
        rw [← hArr, ← hCE]
        rw [coherentNerveEdgeEquiv_vertex (x := op Z) (y := op A) _ _
          (SSet.yonedaEquiv (arrowNerveEdge (LTopStrict.hom hψ)).op.val) rfl hS0 hS1]
        have h0Sub : Subsingleton ((Δ[0] : SSet.{u + 2}) ⟶
            ((⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶[SSet.{u + 2}] ⟨⟨1⟩⟩)) :=
          ⟨fun x y ↦ by
            have : Quiver.IsThin ((⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) :=
              fun _ _ ↦ ⟨fun f g ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
            apply SSet.yonedaEquiv.injective
            apply nerve.ext_of_isThin (C := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩)
              (n := op ⦋0⦌)
            funext i; fin_cases i; apply SimplicialThickening.Path.ext; ext ⟨t⟩
            fin_cases t
            · exact iff_of_true (SimplicialThickening.Path.left _)
                (SimplicialThickening.Path.left _)
            · exact iff_of_true (SimplicialThickening.Path.right _)
                (SimplicialThickening.Path.right _)⟩
        let u₀ : (Δ[0] : SSet.{u + 2}) ⟶ 𝟙_ SSet.{u + 2} :=
          CartesianMonoidalCategory.isTerminalTensorUnit.from _
        have hEqPt : thickeningVertexOfPath (thickeningEndpointPath
              (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
              (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) =
            u₀ ≫ eHomEquiv SSet.{u + 2} thickenedIntervalPath := h0Sub.elim _ _
        rw [hEqPt, Category.assoc]
        exact yonedaEquiv_fromUnit_comp _
      have hMap2 := RightMappingComparison.homMap_comp hYon.symm
        (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) (c := op Z) (d := op A) hS0 hS1 rfl rfl h0 h1
      have hStep := congrArg (fun m ↦ SSet.yonedaEquiv (thickeningVertexOfPath
          (thickeningEndpointPath (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫ m)) hMap2.symm
      refine hStep.trans ?_
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (congrArg ((lTopSubcategory.{u}.inclusion.map A Z).app (op ⦋0⦌)) hEqCE).trans
        (unitHomEquiv_comp _ _)
    exact hE2 _ hEdge' _ _
  exact h1

/-- Evaluation of `ambientMarkedEvaluation.{u + 1}.action` along `σ.homotopy` at an object
`U : X.val.1 _⦋0⦌` equals `U₂(inverseImageEdgeAt (σ.comparison h) U)`. -/
theorem ambientMarkedEvaluation_action_lTopUnderPoint {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ) (U : X.val.1 _⦋0⦌) :
    lift (σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z)
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ (ambientMarkedValue (op X.val)).obj) ≫
          eqToHom (ambientMarkedEvaluation_value_eq (op X.val)).symm) ≫
      ambientMarkedEvaluation.{u + 1}.diagram.presheaf.action (op Z.val) (op X.val) ≫
      eqToHom (ambientMarkedEvaluation_value_eq (op Z.val)) =
    SSet.yonedaEquiv.symm
      (edgeULiftUp (inverseImageEdgeAt (σ.comparison h) U)).edge := by
  have hAct : ambientMarkedEvaluation.{u + 1}.diagram.presheaf.action (op Z.val) (op X.val) =
      (β_ (op Z.val ⟶[SSet.{u + 2}] op X.val) (ambientMarkedValue (op X.val)).obj).hom ≫
        uncurry (MarkedSSet.sharpHomInclusion (ambientMarkedValue (op X.val))
          (ambientMarkedValue (op Z.val))) := by
    dsimp only [ambientMarkedEvaluation]
    rw [SimplicialPresheaf.ofAction_action]
    exact MarkedSSet.sharpEvaluation_hom _ _
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, hAct, ← Category.assoc]
  have hBraid : lift (σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z)
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          (SSet.const (ULift.up U) : (Δ[0] : SSet.{u + 2}) ⟶ (ambientMarkedValue (op X.val)).obj)) ≫
      (β_ (op Z.val ⟶[SSet.{u + 2}] op X.val) (ambientMarkedValue (op X.val)).obj).hom =
      lift (SSet.const (ULift.up U)) (σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [hBraid]
  have hIsoSpec : (lTopHomIso X Z).hom ≫ coreLift X.val Z.val = homLift X.val Z.val :=
    (exists_homIso X.val Z.val X.property).choose_spec
  have hHomLift : σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z ≫
      catInfinity.homInclusion X.val Z.val =
      (σ.homotopy ≫ (lTopHomIso X Z).hom) ≫ coreLift X.val Z.val := by
    change σ.homotopy ≫ homLift X.val Z.val = _
    rw [← hIsoSpec, Category.assoc]
  have hEval : lift (SSet.const (ULift.up U) : (Δ[1] : SSet.{u + 2}) ⟶ (ambientMarkedValue (op X.val)).obj)
        (σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z) ≫
      uncurry (MarkedSSet.sharpHomInclusion (ambientMarkedValue (op X.val))
        (ambientMarkedValue (op Z.val))) =
      ((σ.homotopy ≫ (lTopHomIso X Z).hom) ≫ coreLift X.val Z.val) ≫
        evalAtVertex (ULift.up U) (catInfinity.lift Z.val) := by
    rw [← hHomLift, ← Category.assoc (σ.homotopy)]
    change lift (SSet.const (ULift.up U)) (σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z) ≫
      uncurry (catInfinity.homInclusion X.val Z.val) = _
    rw [MonoidalClosed.uncurry_eq, ← Category.assoc, lift_whiskerLeft, Category.assoc]
    rfl
  rw [hEval]
  have hCoreEdge : σ.homotopy ≫ (lTopHomIso X Z).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        ((equivalenceCore (inverseImageFunctors X.val.1 Z.val.1 : SSet.{u + 1})).ι ≫
          (inverseImageFunctors X.val.1 Z.val.1).ι) =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
        (SSet.yonedaEquiv.symm (σ.comparison h).edge ≫ (inverseImageFunctors X.val.1 Z.val.1).ι) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    apply ULift.ext
    change ((lTopHomIso X Z).hom.app (op ⦋1⦌) (SSet.yonedaEquiv σ.homotopy)).down.val =
      (SSet.yonedaEquiv.symm (σ.comparison h).edge ≫ (inverseImageFunctors X.val.1 Z.val.1).ι).app
        (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    change (σ.comparison h).edge =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (σ.comparison h).edge ≫
        (inverseImageFunctors X.val.1 Z.val.1).ι)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [coreLift_eq, ← Category.assoc (σ.homotopy ≫ _), Category.assoc σ.homotopy, hCoreEdge]
  rw [Category.assoc, Category.assoc,
    simplicialULiftExpComparison_evalAtVertex (X := X.val.1) (Y := Z.val.1) U,
    ← Functor.map_comp]
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  rw [SSet.yonedaEquiv_comp]
  apply ULift.ext
  change (SSet.yonedaEquiv ((SSet.yonedaEquiv.symm (σ.comparison h).edge ≫
      (inverseImageFunctors X.val.1 Z.val.1).ι) ≫ evalAtVertex U Z.val.1)) =
    (inverseImageEdgeAt (σ.comparison h) U).edge
  rw [Category.assoc, inverseImageEdgeAt_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- **Main undercategory transport theorem for `LTop`.**
Given `σ : LTopUnderPoint hp hφ` with `h : σ.HasFunctor hψ` and a 2-simplex
`τ : Δ[2] ⟶ ambientUniversalProjection.{u + 1}.left` over `lTopUnderPointAmbientSimplex σ`,
if vertex 2 of `τ` straightens to `ULift.up U` and the three faces `(δ₂ τ, δ₀ τ, δ₁ τ)` straighten
to the ULifts of edges `(e₀₁, α, β)`, then in `Ho(Z.val.1)`:
`homMk β ≫ homMk (inverseImageEdgeAt (σ.comparison h) U) = homMk e₀₁ ≫ homMk (α.map ψ)`,
hence `σ.MatchesSections h α β`! -/
theorem lTopUnderPoint_matchesSections_of_twoSimplex {X A Z : LTopStrict.{u}}
    {p : X.val.1 ⟶ A.val.1} {hp : IsInverseImageFunctor p}
    {φ : X.val.1 ⟶ Z.val.1} {hφ : IsInverseImageFunctor φ}
    (σ : LTopUnderPoint hp hφ) {ψ : A.val.1 ⟶ Z.val.1} {hψ : IsInverseImageFunctor ψ}
    (h : σ.HasFunctor hψ)
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left)
    (hτ : τ ≫ ambientUniversalProjection.{u + 1}.hom = lTopUnderPointAmbientSimplex σ)
    {U : X.val.1 _⦋0⦌} {o : A.val.1 _⦋0⦌} (α : A.val.1.Edge o (p.app (op ⦋0⦌) U))
    {t : Z.val.1 _⦋0⦌} (β : Z.val.1.Edge t (φ.app (op ⦋0⦌) U))
    (e₀₁ : Z.val.1.Edge t (ψ.app (op ⦋0⦌) o))
    (hU : straightenedVertex (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (show _ = op X.val from by
            rw [Category.assoc, hτ]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
              (lTopUnderPointAmbientSimplex σ) 0).trans (lTopUnderPointAmbientSimplex_obj_two σ))) =
        SSet.const (ULift.up U))
    (h₀₁ : straightenedEdge (stdSimplex.δ (2 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (show _ = op Z.val from by
            rw [Category.assoc, hτ]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (2 : Fin 3))
              (lTopUnderPointAmbientSimplex σ) 0).trans (lTopUnderPointAmbientSimplex_obj_zero σ))) =
        SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} e₀₁).edge)
    (h₁₂ : straightenedEdge (stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (show _ = op A.val from by
            rw [Category.assoc, hτ]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (0 : Fin 3))
              (lTopUnderPointAmbientSimplex σ) 0).trans (lTopUnderPointAmbientSimplex_obj_one σ))) =
        SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} α).edge)
    (h₀₂ : straightenedEdge (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (show _ = op Z.val from by
            rw [Category.assoc, hτ]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (1 : Fin 3))
              (lTopUnderPointAmbientSimplex σ) 0).trans (lTopUnderPointAmbientSimplex_obj_zero σ))) =
        SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} β).edge) :
    σ.MatchesSections h α β := by
  have hQZ : Z.val.1.Quasicategory := Z.val.2
  have hQZU : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z.val.1).Quasicategory :=
    (quasicategory_ulift_iff Z.val.1).2 hQZ
  have : (ambientMarkedValue (op Z.val)).obj.Quasicategory := hQZU
  obtain ⟨a, b, c, d, E₀₂, Eα, E₀₁, E₁₂, hE₀₂, hEα, hE₀₁, hE₁₂, hSq⟩ :=
    ambientUniversal_twoSimplex_square τ
  let G := SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom)
  have hb₀ : G.obj ⟨⟨0⟩⟩ = op Z.val := by
    dsimp only [G]; rw [hτ]; exact lTopUnderPointAmbientSimplex_obj_zero σ
  have hb₁ : G.obj ⟨⟨1⟩⟩ = op A.val := by
    dsimp only [G]; rw [hτ]; exact lTopUnderPointAmbientSimplex_obj_one σ
  have hb₂ : G.obj ⟨⟨2⟩⟩ = op X.val := by
    dsimp only [G]; rw [hτ]; exact lTopUnderPointAmbientSimplex_obj_two σ
  let tr : (ambientMarkedValue (G.obj ⟨⟨0⟩⟩)).obj ⟶ (ambientMarkedValue (op Z.val)).obj :=
    eqToHom (congrArg (fun x ↦ (ambientMarkedValue x).obj) hb₀)
  have hSq' := congrArg (SSet.mapHomotopyCategory tr).map hSq
  rw [Functor.map_comp, Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk] at hSq'
  have hTransEdge : ∀ {K : SSet.{u + 2}} [K.Quasicategory] {x y z w : K _⦋0⦌}
      (f₁ : K.Edge x y) (f₂ : K.Edge y w) (g₁ : K.Edge x z) (g₂ : K.Edge z w)
      {x' y' z' w' : K _⦋0⦌}
      (f₁' : K.Edge x' y') (f₂' : K.Edge y' w') (g₁' : K.Edge x' z') (g₂' : K.Edge z' w'),
      f₁.edge = f₁'.edge → f₂.edge = f₂'.edge → g₁.edge = g₁'.edge → g₂.edge = g₂'.edge →
      SSet.HomotopyCategory.homMk f₁ ≫ SSet.HomotopyCategory.homMk f₂ =
        SSet.HomotopyCategory.homMk g₁ ≫ SSet.HomotopyCategory.homMk g₂ →
      SSet.HomotopyCategory.homMk f₁' ≫ SSet.HomotopyCategory.homMk f₂' =
        SSet.HomotopyCategory.homMk g₁' ≫ SSet.HomotopyCategory.homMk g₂' := by
    intro K _ x y z w f₁ f₂ g₁ g₂ x' y' z' w' f₁' f₂' g₁' g₂' hf₁ hf₂ hg₁ hg₂ hComm
    obtain rfl : x = x' := f₁.src_eq.symm.trans ((congrArg (K.δ 1) hf₁).trans f₁'.src_eq)
    obtain rfl : y = y' := f₁.tgt_eq.symm.trans ((congrArg (K.δ 0) hf₁).trans f₁'.tgt_eq)
    obtain rfl : z = z' := g₁.tgt_eq.symm.trans ((congrArg (K.δ 0) hg₁).trans g₁'.tgt_eq)
    obtain rfl : w = w' := f₂.tgt_eq.symm.trans ((congrArg (K.δ 0) hf₂).trans f₂'.tgt_eq)
    rw [← SSet.Edge.ext hf₁, ← SSet.Edge.ext hf₂, ← SSet.Edge.ext hg₁, ← SSet.Edge.ext hg₂]
    exact hComm
  have hMap_tr (e : (ambientMarkedValue (G.obj ⟨⟨0⟩⟩)).obj _⦋1⦌)
      (m : (Δ[1] : SSet.{u + 2}) ⟶ (ambientMarkedValue (G.obj ⟨⟨0⟩⟩)).obj)
      (hm : e = SSet.yonedaEquiv m) :
      tr.app (op ⦋1⦌) e = SSet.yonedaEquiv (m ≫ tr) := by
    rw [hm, SSet.yonedaEquiv_comp]
  have hM02 : (E₀₂.map tr).edge =
      (edgeULiftUp.{u + 2} β).edge := by
    rw [Edge.map_edge, hMap_tr _ _ hE₀₂]
    have hComp : (straightenedEdge (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (by
            rw [Category.assoc]
            exact yonedaEquiv_precomp_obj (SimplexCategory.δ (1 : Fin 3))
              (τ ≫ ambientUniversalProjection.{u + 1}.hom) 0))) ≫ tr =
        SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} β).edge := by
      rw [Category.assoc, eqToHom_trans]
      exact h₀₂
    exact (congrArg SSet.yonedaEquiv hComp).trans (Equiv.apply_symm_apply _ _)
  have hM01 : (E₀₁.map tr).edge =
      (edgeULiftUp.{u + 2} e₀₁).edge := by
    rw [Edge.map_edge, hMap_tr _ _ hE₀₁]
    have hComp : (straightenedEdge (stdSimplex.δ (2 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (by
            rw [Category.assoc]
            exact yonedaEquiv_precomp_obj (SimplexCategory.δ (2 : Fin 3))
              (τ ≫ ambientUniversalProjection.{u + 1}.hom) 0))) ≫ tr =
        SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} e₀₁).edge := by
      rw [Category.assoc, eqToHom_trans]
      exact h₀₁
    exact (congrArg SSet.yonedaEquiv hComp).trans (Equiv.apply_symm_apply _ _)
  have hMα : (Eα.map tr).edge =
      (edgeULiftUp.{u + 2} (inverseImageEdgeAt (σ.comparison h) U)).edge := by
    rw [Edge.map_edge, hMap_tr _ _ hEα]
    have hEqα : ∀ (s : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
        (hs : s = lTopUnderPointAmbientSimplex σ)
        (hb0 : (SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩ = op Z.val)
        (hb2 : (SSet.yonedaEquiv s).obj ⟨⟨2⟩⟩ = op X.val)
        (x : (Δ[0] : SSet.{u + 2}) ⟶ (ambientMarkedValue ((SSet.yonedaEquiv s).obj ⟨⟨2⟩⟩)).obj)
        (hx : x ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hb2) = SSet.const (ULift.up U)),
        (lift (triangleHomotopy (SSet.yonedaEquiv s) rfl rfl)
          (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ x ≫
            eqToHom (ambientMarkedEvaluation_value_eq _).symm) ≫
          ambientMarkedEvaluation.{u + 1}.diagram.presheaf.action _ _ ≫
          eqToHom (ambientMarkedEvaluation_value_eq _)) ≫
          eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hb0) =
        SSet.yonedaEquiv.symm
          (edgeULiftUp.{u + 2} (inverseImageEdgeAt (σ.comparison h) U)).edge := by
      rintro _ rfl hb0 hb2 x hx
      have h0 : (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ)).obj ⟨⟨0⟩⟩ = op Z.val := hb0
      have h2 : (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ)).obj ⟨⟨2⟩⟩ = op X.val := hb2
      have hTH := triangleHomotopy_lTopUnderPointAmbientSimplex σ
      have hGen : ∀ (b0 b2 : ambientOppositeQuasicategories.{u + 1})
          (eb0 : b0 = op Z.val) (eb2 : b2 = op X.val)
          (m : (Δ[1] : SSet.{u + 2}) ⟶ (b0 ⟶[SSet.{u + 2}] b2))
          (hm : m ≫ eqToHom (by rw [eb0, eb2]; rfl) = σ.homotopy ≫ lTopSubcategory.{u}.inclusion.map X Z)
          (y : (Δ[0] : SSet.{u + 2}) ⟶ (ambientMarkedValue b2).obj)
          (hy : y ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) eb2) = SSet.const (ULift.up U)),
          (lift m (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ y ≫
            eqToHom (ambientMarkedEvaluation_value_eq b2).symm) ≫
            ambientMarkedEvaluation.{u + 1}.diagram.presheaf.action b0 b2 ≫
            eqToHom (ambientMarkedEvaluation_value_eq b0)) ≫
            eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) eb0) =
          SSet.yonedaEquiv.symm
            (edgeULiftUp.{u + 2} (inverseImageEdgeAt (σ.comparison h) U)).edge := by
        rintro _ _ rfl rfl m hm y hy
        rw [eqToHom_refl, Category.comp_id] at hm hy ⊢
        rw [hm, hy]
        exact ambientMarkedEvaluation_action_lTopUnderPoint σ h U
      refine hGen _ _ h0 h2 _ ?_ x hx
      simpa only [triangleHomotopy, homMap, eqToHom_refl, Category.comp_id, Category.id_comp,
        Category.assoc] using hTH
    exact (congrArg SSet.yonedaEquiv (hEqα _ hτ hb₀ hb₂ _
      (by rw [Category.assoc, eqToHom_trans]; exact hU))).trans (Equiv.apply_symm_apply _ _)
  have hM12 : (E₁₂.map tr).edge =
      (edgeULiftUp.{u + 2} (α.map ψ)).edge := by
    rw [Edge.map_edge, hMap_tr _ _ hE₁₂]
    have hEq12 : ∀ (s : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
        (hs : s = lTopUnderPointAmbientSimplex σ)
        (hb0 : (SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩ = op Z.val)
        (hb1 : (SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩ = op A.val)
        (e : (Δ[1] : SSet.{u + 2}) ⟶ (ambientMarkedValue ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩)).obj)
        (he : e ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hb1) =
          SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} α).edge),
        (e ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homVertexEquiv
            ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩).unop ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩).unop
            (SSet.yonedaEquiv (thickeningVertexOfPath (thickeningEndpointPath
                (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
                (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
              (SSet.yonedaEquiv s).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)))) ≫
          eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hb0) =
        SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} (α.map ψ)).edge := by
      rintro _ rfl hb0 hb1 e he
      have hFun := lTopUnderPointAmbientSimplex_edge01_vertex σ h
      have hGen : ∀ (b0 b1 : ambientOppositeQuasicategories.{u + 1})
          (eb0 : b0 = op Z.val) (eb1 : b1 = op A.val)
          (v : (b0 ⟶[SSet.{u + 2}] b1) _⦋0⦌)
          (hv : (eqToHom (by rw [eb0, eb1]) : (b0 ⟶[SSet.{u + 2}] b1) ⟶ (op Z.val ⟶[SSet.{u + 2}] op A.val)).app (op ⦋0⦌) v =
            (catInfinity.homVertexEquiv A.val Z.val).symm ψ)
          (e' : (Δ[1] : SSet.{u + 2}) ⟶ (ambientMarkedValue b1).obj)
          (he' : e' ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) eb1) =
            SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} α).edge),
          (e' ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homVertexEquiv b1.unop b0.unop v)) ≫
            eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) eb0) =
          SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} (α.map ψ)).edge := by
        rintro _ _ rfl rfl v hv e' he'
        rw [eqToHom_refl, Category.comp_id] at he' ⊢
        change v = (catInfinity.homVertexEquiv A.val Z.val).symm ψ at hv
        rw [hv, Equiv.apply_symm_apply, he']
        exact SSet.yonedaEquiv_symm_comp (edgeULiftUp.{u + 2} α).edge
          ((SSet.uliftFunctor.{u + 2, u + 1}).map ψ)
      refine hGen _ _ hb0 hb1 _ ?_ e he
      refine Eq.trans ?_ hFun
      exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (by
        simp only [homMap, Category.assoc]))
    exact (congrArg SSet.yonedaEquiv (hEq12 _ hτ hb₀ hb₁ _
      (by rw [Category.assoc, eqToHom_trans]; exact h₁₂))).trans (Equiv.apply_symm_apply _ _)
  have hULiftSq : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} β) ≫
        SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} (inverseImageEdgeAt (σ.comparison h) U)) =
      SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₀₁) ≫
        SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} (α.map ψ)) :=
    hTransEdge (E₀₂.map tr) (Eα.map tr) (E₀₁.map tr) (E₁₂.map tr)
      (edgeULiftUp β) (edgeULiftUp (inverseImageEdgeAt (σ.comparison h) U))
      (edgeULiftUp e₀₁) (edgeULiftUp (α.map ψ))
      hM02 hMα hM01 hM12 hSq'
  refine ⟨e₀₁,
    (homotopyCategoryULiftEquivalence.{u + 2} Z.val.1).symm.fullyFaithfulFunctor.map_injective ?_⟩
  change (homotopyCategoryULiftUp.{u + 2} Z.val.1).map _ =
    (homotopyCategoryULiftUp.{u + 2} Z.val.1).map _
  simpa only [Functor.map_comp, homotopyCategoryULiftUp_map] using hULiftSq

end

end HigherToposTheory.EtaleRepresentableUniversal
