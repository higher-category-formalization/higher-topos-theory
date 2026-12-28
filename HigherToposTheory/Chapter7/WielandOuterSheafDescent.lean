module

public import HigherToposTheory.Chapter7.WielandOriginalOrbitCoverCone
import all HigherToposTheory.Chapter7.WielandOuterNativeProbeComparison

/-! # The outer right Kan comparison for an original Wieland cover

The original sheaf cone supplies the limit on total probes. Its comparison
with the outer counit uses the actual factorization and comma indices.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.PointwiseKanExtension (coLinkProjection)
open HigherToposTheory.SliceClassification (homEdge homotopyPrecomp)
open HigherToposTheory.WielandProfiniteSite.SieveComponents (orbitRestriction orbitRightExtension
  orbitRightExtensionCounit)
open HigherToposTheory.SieveFactorization
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.WielandProfiniteSite

noncomputable section

variable {p : ℕ} [Fact p.Prime] {x : WielandObj p} (S : Sieve x)

set_option quotPrecheck false
local notation "U₁" => SSet.uliftFunctor.{1,0}
local notation "I" => orbitInclusion p
local notation "D" => spaces.{0}
local notation "Rₛ" => S.functorPushforward I
local notation "A[" r "]" => (U₁).obj (nerve (Total I r)).op
local notation "B[" r "]" => (U₁).obj (nerve (r).arrows.category).op
local notation "L[" r "]" => (MonoidalClosed.pre (orbitOuterIndexMap r)).app D
local notation "liftOp[" f "]" => (U₁).map (opFunctor.map (CategoryTheory.nerveMap f))

set_option backward.isDefEq.respectTransparency false in
private theorem reindex_conePoint {K J C : SSet.{1}}
    (q : simplicialLeftCone J ⟶ C) (g : K ⟶ J) :
    simplicialLeftConePoint.app K ≫ simplicialLeftConeFunctor.map g ≫ q =
      simplicialLeftConePoint.app J ≫ q := by
  rw [← Category.assoc, ← simplicialLeftConePoint.naturality, Functor.const_obj_map]
  exact congrArg (· ≫ q) (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf's original covering cone gives the limit on the literal total
factorization diagram, with the original value at the covered orbit. -/
theorem orbitSheafCoverTotalCone_limit
    (F : (wielandInfinitySheaves p : SSet) _⦋0⦌) (hS : S ∈ wielandTopology p x) :
    let d := orbitCoverTotalCone S (orbitSheafCoverCone S F)
    simplicialLeftConeDiagram.app _ ≫ d = orbitFactorizationDiagram Rₛ (nativeOrbitDiagram F.val) ∧
      simplicialLeftConePoint.app _ ≫ d =
        SSet.const ((nativeOrbitDiagram F.val).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (nerveVertex x)))) ∧
      IsLimitDiagram d := by
  dsimp only
  obtain ⟨hb, hl⟩ := orbitCoverTotalCone_limit S (nativeOrbitDiagram F.val) (orbitSheafCoverCone S F)
    (orbitSheafCoverCone_base S F) (orbitSheafCoverCone_isLimit S F hS)
  refine ⟨hb, ?_, hl⟩
  let c := orbitSheafCoverCone S F
  let j := liftOp[orbitCoverTotalProjection S]
  let k := (U₁).map (nerveOpIso S.arrows.category).inv
  change simplicialLeftConePoint.app _ ≫
    simplicialLeftConeFunctor.map j ≫ simplicialLeftConeFunctor.map k ≫ c = _
  rw [← Functor.map_comp_assoc, reindex_conePoint]
  exact orbitSheafCoverCone_point S F

set_option backward.isDefEq.respectTransparency false in
private theorem reindex_limitConeLeg {K J C : SSet.{1}}
    (q : simplicialLeftCone J ⟶ C) (g : K ⟶ J) (z : K _⦋0⦌) :
    (limitConeLeg (simplicialLeftConeFunctor.map g ≫ q) z).edge =
      (limitConeLeg q (g.app (op ⦋0⦌) z)).edge := by
  change (limitConeLeg (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{1}) ×ₘ g) ≫ q) z).edge = _
  rw [limitConeLeg_edge, limitConeLeg_edge, ← Functor.map_comp_assoc]
  congr 3
  apply congrArg simplicialJoinBifunctor.map
  apply Prod.ext
  · exact Category.id_comp _
  · exact SSet.const_comp _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- Compare the outer counit cone to the actual limiting sheaf cover cone
on the total factorization diagram. The same chosen counit gives the
identity leg of the limiting cone on each ordinary comma, its fiber of
identity triangles, and the native simplicial comma. -/
theorem exists_orbitOuterSheafDescentComparison_of_covering
    (hNative : IsQuasicategoryLeftAdjoint (orbitRestriction p) (orbitRightExtension p))
    (F : (wielandInfinitySheaves p : SSet) _⦋0⦌)
    (hS : S ∈ wielandTopology p x) :
    let G := nativeOrbitDiagram F.val
    let N := nativeOuterDomainDiagram Rₛ F.val
    let d := orbitCoverTotalCone S (orbitSheafCoverCone S F)
    ∃ (E : (ihom A[Rₛ]).obj D ⟶ (ihom B[Rₛ]).obj D)
      (hE : CoveringSievePlus.IsPointwiseRightExtensionFunctor (orbitOuterIndexMap Rₛ) E)
      (θ : AdjunctionUnitTransformation (opFunctor.map E) (opFunctor.map L[Rₛ]))
      (hθ : letI : ((ihom A[Rₛ]).obj D).op.Quasicategory :=
        LeanFormalizations.Quasicategories.quasicategory_op; θ.IsUnit)
      (η : SSet.Homotopy (SieveComponents.chosenOrbitSheafRightExtension p ≫
        SieveComponents.finiteSheafOrbitRestriction p) (𝟙 (wielandInfinitySheaves p : SSet)))
      (h : SSet.Homotopy N (orbitOuterExtensionDiagram Rₛ G E)),
      η.h ≫ (wielandInfinitySheaves p).ι =
        ((wielandInfinitySheaves p).ι ▷ (Δ[1] : SSet.{1})) ≫ (orbitRightExtensionCounit hNative).h ∧
      (nativeOrbitCounitHomotopy F.val).h = uncurry (SSet.yonedaEquiv.symm
        ((homEdge η F).map (wielandInfinitySheaves p).ι).edge) ∧
      (∀ a, homMk (homEdge (homotopyPrecomp (orbitOuterIndexMap Rₛ) h) a) ≫
          homMk (homEdge (orbitOuterCounitHomotopy Rₛ G θ.opCounit) a) =
        homMk (homEdge (nativeFactorizationRestriction Rₛ F.val) a) ≫
          homMk (homEdge (homotopyPrecomp liftOp[totalProj I Rₛ] (nativeOrbitCounitHomotopy F.val)) a)) ∧
      (simplicialLeftConePoint.app _ ≫ d =
        SSet.const (G.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (nerveVertex x)))) ∧ IsLimitDiagram d) ∧
      (∃ (q : simplicialLeftCone B[Rₛ] ⟶ D) (k : OrbitOuterCounitCone Rₛ G θ.opCounit q)
          (hd : simplicialLeftConeDiagram.app _ ≫ d =
            orbitFactorizationDiagram Rₛ G),
        simplicialLeftConeDiagram.app _ ≫ q = orbitOuterExtensionDiagram Rₛ G E ∧
        IsLimitDiagram q ∧ IsLimitDiagram k.target ∧
        ∃ e : (simplicialOvercategory (orbitFactorizationDiagram Rₛ G)).Edge
            ((simplicialOvercategoryVertexEquiv _).symm ⟨k.target, k.target_base⟩)
            ((simplicialOvercategoryVertexEquiv _).symm ⟨d, hd⟩),
          IsIso (homMk (e.map (simplicialOvercategoryProjection (orbitFactorizationDiagram Rₛ G))))) ∧
      (∀ (a b : WielandObj p) (f : (I).obj a ⟶ (I).obj x) (g : (I).obj b ⟶ (I).obj x)
          (hf : Rₛ f) (hg : Rₛ g) (m : (Rₛ).arrows.categoryMk f hf ⟶ (Rₛ).arrows.categoryMk g hg),
        let e := SiteSheaves.uliftEdge (opEdge (nerve.edgeMk m))
        let O := orbitOuterExtensionDiagram Rₛ G E
        let vf := orbitOuterNativeIdentityValueIso Rₛ F.val hE θ hθ a f hf
        let vg := orbitOuterNativeIdentityValueIso Rₛ F.val hE θ hθ b g hg
        (e.map N).edge =
          ((SiteSheaves.uliftEdge (opEdge (nerve.edgeMk ((Rₛ).arrows.diagram.map m)))).map
            (presheaves.vertexEquiv (nerve (FiniteSite p))
              ((orbitRightExtension p).app (op ⦋0⦌) F.val))).edge ∧
        homMk (e.map N) ≫ vf.hom = vg.hom ≫ homMk (e.map O)) ∧
      (∀ (a : WielandObj p) (f : (I).obj a ⟶ (I).obj x) (hf : Rₛ f),
        let s := (Rₛ).arrows.categoryMk f hf
        let K := (U₁).obj (nerve (CostructuredArrow (outerProjection I Rₛ) s)).op
        let d := liftOp[CostructuredArrow.proj (outerProjection I Rₛ) s ⋙ totalProj I Rₛ] ≫ G
        let w := (orbitOuterExtensionDiagram Rₛ G E).app (op ⦋0⦌) (orbitOuterVertex Rₛ s)
        let e := orbitOuterCommaIso Rₛ s
        let z := orbitOuterIdentityCommaVertex Rₛ a f hf
        let v := ULift.up (opObjEquiv.symm (nerveVertex
          (CostructuredArrow.mk (𝟙 ((I).obj a)) : CostructuredArrow I ((I).obj a))))
        let leg := (homEdge (orbitOuterCounitHomotopy Rₛ G θ.opCounit)
          (orbitOuterIdentityProbe Rₛ a f hf)).edge
        homMk (homEdge h (orbitOuterVertex Rₛ s)) =
          (orbitOuterNativeIdentityValueIso Rₛ F.val hE θ hθ a f hf).hom ∧
        ∃ q : simplicialLeftCone K ⟶ D,
          simplicialLeftConeDiagram.app K ≫ q = d ∧
          simplicialLeftConePoint.app K ≫ q = SSet.const w ∧
          IsLimitDiagram q ∧ (limitConeLeg q z).edge = leg ∧
          (let qf := liftedConeMap (includeProbe I Rₛ s) ≫ q
           IsLimitDiagram qf ∧ (limitConeLeg qf v).edge = leg) ∧
          (let qn := simplicialLeftConeFunctor.map e.inv ≫ q
           simplicialLeftConeDiagram.app _ ≫ qn =
             coLinkProjection (orbitOuterIndexMap Rₛ)
               (SSet.const (X := Δ[0]) (orbitOuterVertex Rₛ s)) ≫ orbitFactorizationDiagram Rₛ G ∧
           simplicialLeftConePoint.app _ ≫ qn = SSet.const w ∧
           IsLimitDiagram qn ∧ (limitConeLeg qn (e.hom.app (op ⦋0⦌) z)).edge = leg)) := by
  dsimp only
  let G := nativeOrbitDiagram F.val
  let c := orbitSheafCoverCone S F
  obtain ⟨_, hPoint, hdLim⟩ := orbitSheafCoverTotalCone_limit S F hS
  obtain ⟨E, hE, θ, hθ, η, h, hη, hCylinder, hm, hComparison, hMoving, hIdentity⟩ :=
    exists_orbitOuterSheafDescentComparison S hNative F c
      (orbitSheafCoverCone_base S F) (orbitSheafCoverCone_isLimit S F hS)
  refine ⟨E, hE, θ, hθ, η, h, hη, hCylinder, hm, ⟨hPoint, hdLim⟩, hComparison, ?_, ?_⟩
  · intro a b f g hf hg m
    exact ⟨nativeOuterDomainDiagram_edge Rₛ F.val m, hMoving a b f g hf hg m⟩
  · intro a f hf
    let s := (Rₛ).arrows.categoryMk f hf
    let e := orbitOuterCommaIso Rₛ s
    let z := orbitOuterIdentityCommaVertex Rₛ a f hf
    let v := ULift.up (opObjEquiv.symm (nerveVertex
      (CostructuredArrow.mk (𝟙 ((I).obj a)) : CostructuredArrow I ((I).obj a))))
    obtain ⟨hValue, q', hBase, hApex, hq', hFiber, hLeg⟩ := hIdentity a f hf
    refine ⟨hValue, q', hBase, hApex, hq', hLeg, ⟨hFiber, ?_⟩, ?_⟩
    · have hv : liftOp[includeProbe I Rₛ s].app (op ⦋0⦌) v = z := by
        apply ULift.ext
        change opObjEquiv.symm ((CategoryTheory.nerveMap (includeProbe I Rₛ s)).app (op ⦋0⦌)
          (nerveVertex (CostructuredArrow.mk (𝟙 ((I).obj a))))) =
            opObjEquiv.symm (nerveVertex
              (CostructuredArrow.mk (Y := orbitOuterIdentityFactorization Rₛ a f hf) (𝟙 _)))
        apply congrArg opObjEquiv.symm
        exact ComposableArrows.ext₀ rfl
      exact (reindex_limitConeLeg q' liftOp[includeProbe I Rₛ s] v).trans
        ((congrArg (fun w ↦ (limitConeLeg q' w).edge) hv).trans hLeg)
    · have hProj : e.inv ≫ liftOp[CostructuredArrow.proj (outerProjection I Rₛ) s] =
          coLinkProjection (orbitOuterIndexMap Rₛ) (SSet.const (X := Δ[0]) (orbitOuterVertex Rₛ s)) := by
        rw [← orbitOuterCommaIso_projection Rₛ s]
        exact e.inv_hom_id_assoc _
      refine ⟨?_, (reindex_conePoint q' e.inv).trans hApex,
        (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (opFunctor.map e.inv)) q').1 hq',
        ?_⟩
      · change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map e.inv ≫ q' = _
        rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Functor.id_map, Category.assoc,
          hBase, liftOp_comp]
        change e.inv ≫ liftOp[CostructuredArrow.proj (outerProjection I Rₛ) s] ≫ liftOp[totalProj I Rₛ] ≫ G = _
        exact (Category.assoc e.inv _ _).symm.trans
          (congrArg (· ≫ (liftOp[totalProj I Rₛ] ≫ G)) hProj)
      · have hz : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) z) = z :=
          ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) z
        exact (reindex_limitConeLeg q' e.inv (e.hom.app (op ⦋0⦌) z)).trans
          ((congrArg (fun w ↦ (limitConeLeg q' w).edge) hz).trans hLeg)

end

end HigherToposTheory.WielandProfiniteSite
