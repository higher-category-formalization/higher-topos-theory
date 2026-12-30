module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalFamily
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroFace
import HigherToposTheory.Chapter3.CartesianCylinderEndpoint
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import all LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
HTT 6.3.5.13 (b″), pp. 625–626. Fiberwise equivalence and total categorical
equivalence for the actual endpoint `F` of `VerticalFamily.verticalFamily`
over `Base`.

The terminal shift follows Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open ShiftSlice BicartesianDualClassification ProperGeometricMorphisms

noncomputable section

set_option backward.isDefEq.respectTransparency false

section FiberIdentification

variable {Z : SSet.{u}} (q : Z ⟶ Base) (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀)

private theorem const_comp_ι₀ (j : Base.{u} _⦋0⦌) :
    (SSet.const j : Δ[0] ⟶ Base) ≫ SSet.ι₀ = edgeEndpointPoint (verticalEdge j) 0 := by
  dsimp only [edgeEndpointPoint, verticalEdge]
  rw [← SSet.const_comp]
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀, SSet.comp_const]
  · simp [SSet.ι₀, SSet.comp_const]

private theorem const_comp_ι₁ (j : Base.{u} _⦋0⦌) :
    (SSet.const j : Δ[0] ⟶ Base) ≫ SSet.ι₁ = edgeEndpointPoint (verticalEdge j) 1 := by
  dsimp only [edgeEndpointPoint, verticalEdge]
  rw [← SSet.const_comp]
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₁, SSet.comp_const]
  · simp [SSet.ι₁, SSet.comp_const]

private def zeroFiberIso (j : Base.{u} _⦋0⦌) :
    pullback (pullback.snd (sliceMap q β h) SSet.ι₀) (SSet.const j : Δ[0] ⟶ Base) ≅
      fibre q β h j 0 :=
  pullbackLeftPullbackSndIso (sliceMap q β h) SSet.ι₀ (SSet.const j : Δ[0] ⟶ Base) ≪≫
    pullback.congrHom rfl (const_comp_ι₀ j)

private def oneFiberIso (j : Base.{u} _⦋0⦌) :
    pullback (pullback.snd (sliceMap q β h) SSet.ι₁) (SSet.const j : Δ[0] ⟶ Base) ≅
      fibre q β h j 1 :=
  pullbackLeftPullbackSndIso (sliceMap q β h) SSet.ι₁ (SSet.const j : Δ[0] ⟶ Base) ≪≫
    pullback.congrHom rfl (const_comp_ι₁ j)

private theorem zeroFiberIso_hom_fst (j : Base.{u} _⦋0⦌) :
    (zeroFiberIso q β h j).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst (sliceMap q β h) SSet.ι₀ := by
  simp [zeroFiberIso]

private theorem oneFiberIso_hom_fst (j : Base.{u} _⦋0⦌) :
    (oneFiberIso q β h j).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.fst (sliceMap q β h) SSet.ι₁ := by
  simp [oneFiberIso]

private theorem zeroFiberIso_inv_fst_fst (j : Base.{u} _⦋0⦌) :
    (zeroFiberIso q β h j).inv ≫ pullback.fst _ _ ≫ pullback.fst (sliceMap q β h) SSet.ι₀ =
      pullback.fst _ _ := by
  rw [← zeroFiberIso_hom_fst, Iso.inv_hom_id_assoc]

/-- Specialize the vertical cylinder `H` of `VerticalFamily.verticalFamily` to each
vertex `j` of `Base`: the induced fiber map of `F` is an associated left functor
for `IntervalCorrespondence.ofEdge (sliceMap q β h) (verticalEdge j)`. -/
private theorem inducedFiber_isAssociatedLeft
    {H : pullback (sliceMap q β h) SSet.ι₀ ⊗ Δ[1] ⟶ total q baseCylinder (lifted q β h)}
    {F : pullback (sliceMap q β h) SSet.ι₀ ⟶ pullback (sliceMap q β h) SSet.ι₁}
    (h₀ : SSet.ι₀ ≫ H = pullback.fst (sliceMap q β h) SSet.ι₀)
    (hH : H ≫ sliceMap q β h = pullback.snd (sliceMap q β h) SSet.ι₀ ▷ Δ[1])
    (hV : ∀ x : (pullback (sliceMap q β h) SSet.ι₀) _⦋0⦌,
      IsCocartesianEdge (sliceMap q β h) (lift (SSet.const x) (𝟙 _) ≫ H))
    (hF₁ : F ≫ pullback.fst (sliceMap q β h) SSet.ι₁ = SSet.ι₁ ≫ H)
    (hF₂ : F ≫ pullback.snd (sliceMap q β h) SSet.ι₁ = pullback.snd (sliceMap q β h) SSet.ι₀)
    (j : Base.{u} _⦋0⦌) :
    (IntervalCorrespondence.ofEdge (sliceMap q β h) (verticalEdge j)).IsAssociatedLeft
      ((zeroFiberIso q β h j).inv ≫ baseChangeMap hF₂ (SSet.const j : Δ[0] ⟶ Base) ≫
        (oneFiberIso q β h j).hom) := by
  let p := sliceMap q β h
  let a := pullback.snd p SSet.ι₀
  let b := pullback.snd p SSet.ι₁
  let e₀ := zeroFiberIso q β h j
  let e₁ := oneFiberIso q β h j
  let incl : fibre q β h j 0 ⟶ pullback p SSet.ι₀ :=
    e₀.inv ≫ pullback.fst a (SSet.const j : Δ[0] ⟶ Base)
  have hincl_base : incl ≫ a = SSet.const j := by
    dsimp only [incl, a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hcyl_w : (incl ▷ Δ[1]) ≫ H ≫ p = snd (fibre q β h j 0) Δ[1] ≫ verticalEdge j := by
    rw [hH, ← comp_whiskerRight, hincl_base]
    apply CartesianMonoidalCategory.hom_ext
    · simp [verticalEdge, SSet.comp_const]
    · simp [verticalEdge]
  let cyl : fibre q β h j 0 ⊗ Δ[1] ⟶ pullback p (verticalEdge j) :=
    pullback.lift ((incl ▷ Δ[1]) ≫ H) (snd _ Δ[1]) (by simpa only [Category.assoc] using hcyl_w)
  have hsrc : IntervalCorrespondence.intervalFace (fibre q β h j 0) 0 ≫ cyl =
      (IntervalCorrespondence.ofEdge p (verticalEdge j)).sourceInclusion := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hface : IntervalCorrespondence.intervalFace (fibre q β h j 0) 0 = SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalFace, SSet.ι₀]
        · simp [IntervalCorrespondence.intervalFace, SSet.ι₀]
      rw [hface, SSet.ι₀_comp, Category.assoc, h₀]
      have hLHS : incl ≫ pullback.fst p SSet.ι₀ = pullback.fst p (edgeEndpointPoint (verticalEdge j) 0) :=
        zeroFiberIso_inv_fst_fst q β h j
      rw [hLHS]
      dsimp only [IntervalCorrespondence.sourceInclusion, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, pullback.lift_snd]
      dsimp only [IntervalCorrespondence.sourceInclusion, IntervalCorrespondence.ofEdge]
      rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      simp [IntervalCorrespondence.intervalFace]
  have htgt : IntervalCorrespondence.intervalFace (fibre q β h j 0) 1 ≫ cyl =
      ((e₀.inv ≫ baseChangeMap hF₂ (SSet.const j : Δ[0] ⟶ Base) ≫ e₁.hom) ≫
        (IntervalCorrespondence.ofEdge p (verticalEdge j)).targetInclusion) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hface : IntervalCorrespondence.intervalFace (fibre q β h j 0) 1 = SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [IntervalCorrespondence.intervalFace, SSet.ι₁]
        · simp [IntervalCorrespondence.intervalFace, SSet.ι₁]
      rw [hface, SSet.ι₁_comp, Category.assoc, ← hF₁]
      dsimp only [incl]
      rw [Category.assoc e₀.inv, ← Category.assoc (pullback.fst a (SSet.const j : Δ[0] ⟶ Base)),
        ← baseChangeMap_fst hF₂ (SSet.const j : Δ[0] ⟶ Base),
        Category.assoc (baseChangeMap hF₂ (SSet.const j : Δ[0] ⟶ Base)),
        ← oneFiberIso_hom_fst q β h j]
      dsimp only [IntervalCorrespondence.targetInclusion, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
        Iso.inv_hom_id_assoc, e₁]
      rfl
    · rw [Category.assoc, pullback.lift_snd]
      dsimp only [IntervalCorrespondence.targetInclusion, IntervalCorrespondence.ofEdge]
      simp only [Category.assoc, pullback.condition, SSet.comp_const]
      simp [IntervalCorrespondence.intervalFace]
  refine ⟨⟨cyl, pullback.lift_snd _ _ _, hsrc, htgt⟩, fun x ↦ ?_⟩
  apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback p (verticalEdge j))
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
    IntervalCorrespondence.intervalEdge, lift_whiskerRight, SSet.const_comp]
  exact hV (incl.app (op ⦋0⦌) x)

end FiberIdentification

section CocartesianPreservation

private def opProdHom (X Y : SSet.{u}) : X.op ⊗ Y.op ⟶ (X ⊗ Y).op where
  app _ := ↾fun z => SSet.opObjEquiv.symm (SSet.opObjEquiv z.1, SSet.opObjEquiv z.2)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    apply SSet.opObjEquiv.injective
    simp only [types_comp_apply, SSet.op_map]
    rfl

private def opHomotopy {X Y : SSet.{u}} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) :
    X.op ⊗ (Δ[1] : SSet.{u}) ⟶ Y.op :=
  (X.op ◁ (SSet.stdSimplex.opIso ⦋1⦌).inv) ≫ opProdHom X Δ[1] ≫ SSet.opFunctor.map h

private theorem ι₀_opHomotopy {X Y : SSet.{u}} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) :
    SSet.ι₀ ≫ opHomotopy h = SSet.opFunctor.map (SSet.ι₁ ≫ h) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.opObjEquiv.injective
  refine congrArg (h.app (op ⦋n⦌)) (Prod.ext rfl ?_)
  apply SSet.stdSimplex.ext
  intro i
  change ((0 : Fin 2).rev) = 1
  rfl

private theorem ι₁_opHomotopy {X Y : SSet.{u}} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) :
    SSet.ι₁ ≫ opHomotopy h = SSet.opFunctor.map (SSet.ι₀ ≫ h) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.opObjEquiv.injective
  refine congrArg (h.app (op ⦋n⦌)) (Prod.ext rfl ?_)
  apply SSet.stdSimplex.ext
  intro i
  change ((1 : Fin 2).rev) = 0
  rfl

private theorem vertical_opHomotopy {X Y : SSet.{u}} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (x : X.op _⦋0⦌) :
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ opHomotopy h =
      opEdgeMap (lift (SSet.const (SSet.opObjEquiv x)) (𝟙 (Δ[1] : SSet.{u})) ≫ h) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro t
  apply SSet.opObjEquiv.injective
  refine congrArg (h.app (op ⦋n⦌)) (Prod.ext ?_ rfl)
  change SSet.opObjEquiv (X.op.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) =
    X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (SSet.opObjEquiv x)
  rw [SSet.op_map]
  rfl

/-- If a cylinder `H : A ⊗ Δ[1] ⟶ E` into a coCartesian fibration `p : E ⟶ S` has
coCartesian vertical edges, then a horizontal edge that is `p`-coCartesian at time 0
remains `p`-coCartesian at time 1. Dual of `SimplicialSliceCylinder.isCartesianEdge_timeZero_of_timeOne`. -/
private theorem isCocartesianEdge_timeOne_of_timeZero {A E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsCocartesianFibration p) (H : A ⊗ Δ[1] ⟶ E)
    (hVertical : ∀ x : A _⦋0⦌,
      IsCocartesianEdge p (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H))
    (e : (Δ[1] : SSet.{u}) ⟶ A)
    (hZero : IsCocartesianEdge p (e ≫ SSet.ι₀ ≫ H)) :
    IsCocartesianEdge p (e ≫ SSet.ι₁ ≫ H) := by
  have hVert : ∀ x : A.op _⦋0⦌,
      IsCartesianEdge (opFunctor.map p) (lift (SSet.const x) (𝟙 _) ≫ opHomotopy H) := by
    intro x
    rw [vertical_opHomotopy]
    exact hVertical (SSet.opObjEquiv x)
  have hOne : IsCartesianEdge (opFunctor.map p) (opEdgeMap e ≫ SSet.ι₁ ≫ opHomotopy H) := by
    rw [ι₁_opHomotopy, ← opEdgeMap_comp]
    exact hZero
  have hRes := SimplicialSliceCylinder.isCartesianEdge_timeZero_of_timeOne hp (opHomotopy H)
    hVert (opEdgeMap e) hOne
  rw [ι₀_opHomotopy, ← opEdgeMap_comp] at hRes
  exact hRes

/-- The actual endpoint `F` of `VerticalFamily.verticalFamily` preserves coCartesian
edges over `Base`. -/
private theorem endpoint_preservesCocartesian {Z : SSet.{u}} (q : Z ⟶ Base)
    (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (hp : IsCocartesianFibration (sliceMap q β h))
    {H : pullback (sliceMap q β h) SSet.ι₀ ⊗ Δ[1] ⟶ total q baseCylinder (lifted q β h)}
    {F : pullback (sliceMap q β h) SSet.ι₀ ⟶ pullback (sliceMap q β h) SSet.ι₁}
    (h₀ : SSet.ι₀ ≫ H = pullback.fst (sliceMap q β h) SSet.ι₀)
    (hV : ∀ x : (pullback (sliceMap q β h) SSet.ι₀) _⦋0⦌,
      IsCocartesianEdge (sliceMap q β h) (lift (SSet.const x) (𝟙 _) ≫ H))
    (hF₁ : F ≫ pullback.fst (sliceMap q β h) SSet.ι₁ = SSet.ι₁ ≫ H)
    (e : (Δ[1] : SSet.{u}) ⟶ pullback (sliceMap q β h) SSet.ι₀)
    (he : IsCocartesianEdge (pullback.snd (sliceMap q β h) SSet.ι₀) e) :
    IsCocartesianEdge (pullback.snd (sliceMap q β h) SSet.ι₁) (e ≫ F) := by
  have he₀ : IsCocartesianEdge (sliceMap q β h) (e ≫ SSet.ι₀ ≫ H) := by
    rw [h₀]
    exact (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp
      (IsPullback.of_hasPullback (sliceMap q β h) SSet.ι₀) e).1 he
  have he₁ := isCocartesianEdge_timeOne_of_timeZero hp H hV e he₀
  rw [← hF₁, ← Category.assoc] at he₁
  exact (CocartesianSliceExponentials.isCocartesianEdge_iff_of_isPullback hp
    (IsPullback.of_hasPullback (sliceMap q β h) SSet.ι₁) (e ≫ F)).2 he₁

end CocartesianPreservation

section GlobalEquivalence

/-- On each vertex `j` of `Base`, the induced map on strict fibers of the actual
endpoint `F` is a categorical equivalence. -/
private theorem inducedFiber_categoricalEquivalence
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (label X))
    (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀) (hv : Vertical q β)
    {H : pullback (sliceMap q β h) SSet.ι₀ ⊗ Δ[1] ⟶ total q baseCylinder (lifted q β h)}
    {F : pullback (sliceMap q β h) SSet.ι₀ ⟶ pullback (sliceMap q β h) SSet.ι₁}
    (h₀ : SSet.ι₀ ≫ H = pullback.fst (sliceMap q β h) SSet.ι₀)
    (hH : H ≫ sliceMap q β h = pullback.snd (sliceMap q β h) SSet.ι₀ ▷ Δ[1])
    (hV : ∀ x : (pullback (sliceMap q β h) SSet.ι₀) _⦋0⦌,
      IsCocartesianEdge (sliceMap q β h) (lift (SSet.const x) (𝟙 _) ≫ H))
    (hF₁ : F ≫ pullback.fst (sliceMap q β h) SSet.ι₁ = SSet.ι₁ ≫ H)
    (hF₂ : F ≫ pullback.snd (sliceMap q β h) SSet.ι₁ = pullback.snd (sliceMap q β h) SSet.ι₀)
    (j : Base.{u + 2} _⦋0⦌) :
    categoricalEquivalences (baseChangeMap hF₂ (SSet.const j : Δ[0] ⟶ Base)) := by
  have hL := inducedFiber_isAssociatedLeft q β h h₀ hH hV hF₁ hF₂ j
  obtain ⟨g, hg, het⟩ := classifiedShift X q hclass j
  have hEq := everyVertical q β h j hq hv hg het _ hL
  have hPre := categoricalEquivalences.of_precomp _ _
    (categoricalEquivalences.of_isIso (zeroFiberIso q β h j).inv) hEq
  exact categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences.of_isIso (oneFiberIso q β h j).hom) hPre

/-- For the exact data of `FaceClass.faceHomotopy`, any endpoint `F` of a coCartesian
vertical cylinder `H` over `Base` (in particular, the actual endpoint `F` of
`VerticalFamily.verticalFamily`) is a categorical equivalence. -/
private theorem endpointEquivalence
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (label X))
    (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀) (hv : Vertical q β)
    {H : pullback (sliceMap q β h) SSet.ι₀ ⊗ Δ[1] ⟶ total q baseCylinder (lifted q β h)}
    {F : pullback (sliceMap q β h) SSet.ι₀ ⟶ pullback (sliceMap q β h) SSet.ι₁}
    (h₀ : SSet.ι₀ ≫ H = pullback.fst (sliceMap q β h) SSet.ι₀)
    (hH : H ≫ sliceMap q β h = pullback.snd (sliceMap q β h) SSet.ι₀ ▷ Δ[1])
    (hV : ∀ x : (pullback (sliceMap q β h) SSet.ι₀) _⦋0⦌,
      IsCocartesianEdge (sliceMap q β h) (lift (SSet.const x) (𝟙 _) ≫ H))
    (hF₁ : F ≫ pullback.fst (sliceMap q β h) SSet.ι₁ = SSet.ι₁ ≫ H)
    (hF₂ : F ≫ pullback.snd (sliceMap q β h) SSet.ι₁ = pullback.snd (sliceMap q β h) SSet.ι₀) :
    categoricalEquivalences F := by
  let p := sliceMap q β h
  let a := pullback.snd p SSet.ι₀
  let b := pullback.snd p SSet.ι₁
  have hp : IsCocartesianFibration p := ShiftSlice.cocartesian q baseCylinder (lifted q β h) hq.2
  have ha : IsCocartesianFibration a :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p SSet.ι₀) hp
  have hb : IsCocartesianFibration b :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p SSet.ι₁) hp
  have w : opFunctor.map F ≫ opFunctor.map b = opFunctor.map a := by
    rw [← Functor.map_comp, hF₂]
  have hedge : ∀ E, IsCartesianEdge (opFunctor.map a) E →
      IsCartesianEdge (opFunctor.map b) (E ≫ opFunctor.map F) := by
    intro E hE
    obtain ⟨e, rfl⟩ := (opStdSimplexMap_bijective ⦋1⦌ (pullback p SSet.ι₀)).2 E
    change IsCartesianEdge (opFunctor.map b) (opEdgeMap e ≫ opFunctor.map F)
    rw [← opEdgeMap_comp]
    exact endpoint_preservesCocartesian q β h hp h₀ hV hF₁ e hE
  have hOp : SimplicialMap.IsCategoricalEquivalence (opFunctor.map F) := by
    apply ((cartesianFibrationEquivalence_tfae ha hb (opFunctor.map F) w hedge).out 1 2).2
    intro j_op
    obtain ⟨i, rfl⟩ := (opStdSimplexMap_bijective ⦋0⦌ Base).2 j_op
    have sqA := ShiftSlice.opFiberSquare a i
    have sqB := ShiftSlice.opFiberSquare b i
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    refine (categoricalEquivalences.arrow_mk_iso_iff
      (Arrow.isoMk sqA.isoPullback sqB.isoPullback ?_)).1
      ((categoricalEquivalences_op_iff (baseChangeMap hF₂ i)).2 ?_)
    · change sqA.isoPullback.hom ≫ baseChangeMap w _ =
        opFunctor.map (baseChangeMap hF₂ i) ≫ sqB.isoPullback.hom
      apply pullback.hom_ext
      · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst,
          Category.assoc, IsPullback.isoPullback_hom_fst, ← Functor.map_comp, ← Functor.map_comp,
          baseChangeMap_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · clear sqA sqB
      let j : Base.{u + 2} _⦋0⦌ := SSet.yonedaEquiv i
      have hi : i = SSet.const j := by
        rw [← SSet.yonedaEquiv_symm_zero]
        exact (SSet.yonedaEquiv.symm_apply_apply i).symm
      rw [hi]
      exact inducedFiber_categoricalEquivalence X q hq hclass β h hv h₀ hH hV hF₁ hF₂ j
  exact (categoricalEquivalences_op_iff F).1 hOp.categoricalEquivalences

/-- The actual cylinder `H` and endpoint `F` of `VerticalFamily.verticalFamily`,
upgraded with the categorical equivalence `categoricalEquivalences F` and
coCartesian edge preservation over `Base`. -/
private theorem verticalFamilyEquivalence
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (label X))
    (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀) (hv : Vertical q β) :
    let s := lifted q β h
    let p := sliceMap q β h
    let A := pullback p SSet.ι₀
    let a := pullback.snd p SSet.ι₀
    ∃ (H : A ⊗ Δ[1] ⟶ total q baseCylinder s) (F : A ⟶ pullback p SSet.ι₁),
      let K := H ≫ ShiftSlice.forget q baseCylinder s ≫ pullback.fst q baseCylinder
      SSet.ι₀ ≫ H = pullback.fst p SSet.ι₀ ∧
      H ≫ p = a ▷ Δ[1] ∧
      (∀ x : A _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 _) ≫ H)) ∧
      F ≫ pullback.fst p SSet.ι₁ = SSet.ι₁ ≫ H ∧
      F ≫ pullback.snd p SSet.ι₁ = a ∧
      K ≫ q = a ▷ Δ[1] ≫ baseCylinder ∧
      SSet.ι₀ ≫ K = zeroForget q baseCylinder s shift zeroBase ≫ pullback.fst q shift ∧
      SSet.ι₁ ≫ K = F ≫ oneForget q baseCylinder s ∧
      (∀ x : A _⦋0⦌, IsCocartesianEdge q (lift (SSet.const x) (𝟙 _) ≫ K)) ∧
      (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ A,
        IsCocartesianEdge a e → IsCocartesianEdge (pullback.snd p SSet.ι₁) (e ≫ F)) ∧
      categoricalEquivalences F := by
  intro s p A a
  have hp : IsCocartesianFibration p := ShiftSlice.cocartesian q baseCylinder s hq.2
  obtain ⟨H, F, h₀, hH, hV, hF₁, hF₂, hKq, hK₀, hK₁, hKV⟩ :=
    verticalFamily q hq.2 β h hp
  exact ⟨H, F, h₀, hH, hV, hF₁, hF₂, hKq, hK₀, hK₁, hKV,
    endpoint_preservesCocartesian q β h hp h₀ hV hF₁,
    endpointEquivalence X q hq hclass β h hv h₀ hH hV hF₁ hF₂⟩

end GlobalEquivalence

-- Moving witness: for the actual endpoint F of verticalFamily, over every fixed vertex j,
-- the vertical edge is nonconstant and the induced fiber map is an associated left functor
-- and a categorical equivalence.
example
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (label X))
    (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀) (hv : Vertical q β)
    (j : Base.{u + 2} _⦋0⦌) :
    ∃ (F : pullback (sliceMap q β h) SSet.ι₀ ⟶ pullback (sliceMap q β h) SSet.ι₁)
      (hF₂ : F ≫ pullback.snd (sliceMap q β h) SSet.ι₁ = pullback.snd (sliceMap q β h) SSet.ι₀),
      edgeEndpointPoint (verticalEdge j) 0 ≠ edgeEndpointPoint (verticalEdge j) 1 ∧
      (IntervalCorrespondence.ofEdge (sliceMap q β h) (verticalEdge j)).IsAssociatedLeft
        ((zeroFiberIso q β h j).inv ≫ baseChangeMap hF₂ (SSet.const j : Δ[0] ⟶ Base) ≫
          (oneFiberIso q β h j).hom) ∧
      categoricalEquivalences (baseChangeMap hF₂ (SSet.const j : Δ[0] ⟶ Base)) ∧
      categoricalEquivalences F := by
  obtain ⟨H, F, h₀, hH, hV, hF₁, hF₂, _, _, _, _, _, hEq⟩ :=
    verticalFamilyEquivalence X q hq hclass β h hv
  exact ⟨F, hF₂, (movingParameter q β h j).1,
    inducedFiber_isAssociatedLeft q β h h₀ hH hV hF₁ hF₂ j,
    inducedFiber_categoricalEquivalence X q hq hclass β h hv h₀ hH hV hF₁ hF₂ j, hEq⟩

end
end HigherToposTheory.ShiftSection
