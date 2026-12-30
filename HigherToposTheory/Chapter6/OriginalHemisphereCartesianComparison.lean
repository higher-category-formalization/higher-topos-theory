module

import all HigherToposTheory.Chapter6.OriginalHemisphereProjectedEvaluation
import all HigherToposTheory.Chapter6.OriginalHemisphereFirstEdgeCylinder
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopySliceProduct

/-!
# The Cartesian source of the original hemisphere comparison

The prescribed source mark uses the class of the Cartesian comparison
for the supplied product. The reflected unit triangles allow changes of
that class by automorphisms of the unreflected source.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

section ChangeOfComparison

variable {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z} {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice C y ⟶ pointSlice C x}

private abbrev sourceObject :=
  HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))

set_option maxHeartbeats 800000 in
theorem OriginalTriangleBoundary.originalSphereUnit_isLocalization
    (B : OriginalTriangleBoundary σ τ P υ F) :
    IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm (originalSphereUnit τ F).edge) := by
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (inv (HomotopyCategory.homMk B.comparison))
  have hcomp : HomotopyCategory.homMk k ≫ HomotopyCategory.homMk B.sourceUnit =
      HomotopyCategory.homMk (originalSphereUnit τ F) := by
    rw [hk, ← HomotopyCategory.homMk_comp_homMk B.sourceUnitTriangle, IsIso.inv_hom_id_assoc]
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  exact isLocalizationMorphism_of_equivalence_comp _ t (hk.symm ▸ inferInstance) B.sourceIsLocalization

set_option maxHeartbeats 800000 in
/-- Twisting the comparison at the original product preserves the two
supplied truncations and the literal native restriction in the record. -/
theorem OriginalTriangleBoundary.exists_with_sourceAutomorphism
    (B : OriginalTriangleBoundary σ τ P υ F)
    (d : sourceObject (σ := σ) (P := P) ≅ sourceObject (σ := σ) (P := P)) :
    ∃ B' : OriginalTriangleBoundary σ τ P υ F,
      HomotopyCategory.homMk B'.comparison = d.hom ≫ HomotopyCategory.homMk B.comparison := by
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  obtain ⟨c, hc⟩ := exists_edge_of_homotopyCategory_hom (d.hom ≫ HomotopyCategory.homMk B.comparison)
  obtain ⟨B', hB'⟩ := exists_originalTriangleBoundary_with_comparison σ (P := P) (υ := υ)
    B.originalSphereUnit_isLocalization c (hc.symm ▸ inferInstance)
  exact ⟨B', hB' ▸ hc⟩

end ChangeOfComparison

section TransportObstruction

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
  (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
  (hJ' : J' ≫ triangleBoundaryProjection σ = CX)
  (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
  (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
    HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)

/-- The precise sphere interval at the original source, with its last
vertex independent of the interval parameter. -/
def HasFixedSphereTransport
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ)
    (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i) : Prop :=
  ∃ H : SSet.coherentIso.{u+1} ⟶ fatOvercategory (SSet.const (overcategoryVertex g) : Sphere i ⟶ _),
    pointClass SSet.coherentIso.x₀ ≫ H =
      sphereCoordinate eσ i aσ (chartIdentity aσ ≫ product ≫ m ≫ nativeSourceLeg eσ i τ P) ∧
    pointClass SSet.coherentIso.x₁ ≫ H = sphereCoordinate eσ i aσ s ∧
    H ≫ fatSphereEvaluation i =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ pointClass aσ ≫ fatBoundaryBaseMap eσ ≫ fatEdgeTarget eσ

set_option maxHeartbeats 950000 in
private theorem fixedSphereTransport_class_unique
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (m n : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hm : HasFixedSphereTransport σ p q i J' product m s)
    (hn : HasFixedSphereTransport σ p q i J' product n s) :
    projectedRepresentedClass Qσ m = projectedRepresentedClass Qσ n := by
  obtain ⟨Hm, hm₀, hm₁, hmb⟩ := hm
  obtain ⟨Hn, hn₀, hn₁, hnb⟩ := hn
  obtain ⟨U⟩ := exists_fatSourcePrism_of_fixedSphere eσ i _ s Hm hm₀ hm₁ hmb
  obtain ⟨V⟩ := exists_fatSourcePrism_of_fixedSphere eσ i _ s Hn hn₀ hn₁ hnb
  obtain ⟨V'⟩ := V.nonempty_symm
  have hF : rightFibrations (fatHemisphereSourceInSlice eσ i).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (fatHemisphereSourceEvaluation_rightFibrations eσ i)
  obtain ⟨H⟩ := U.transAtPoint hF V'
  apply projectedProductClass_eq_of_sourcePrism eσ i Qσ product hp m n
  simpa only [Category.assoc] using H

set_option maxHeartbeats 1700000 in
/-- A nontrivial automorphism of the original product gives a choice of
boundary record whose selected product evaluation fails the fixed sphere
comparison with the prescribed transport. The proof fixes all the input
charts, cone choices, and the transported point before choosing the record. -/
theorem exists_boundaryComparison_without_fixedSphereTransport
    (B : OriginalTriangleBoundary σ τ P υ F)
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (d : sourceObject (σ := σ) (P := P) ≅ sourceObject (σ := σ) (P := P))
    (hd : d.hom ≠ 𝟙 _) :
    ∃ B' : OriginalTriangleBoundary σ τ P υ F,
      ∀ (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation)),
        projectedRepresentedClass Qσ m =
          (strictProductProjectionIso σ p q B' CX CY J' hJ' mate sphere).hom →
        ¬ HasFixedSphereTransport σ p q i J' product m s := by
  classical
  by_cases hB : ∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
      projectedRepresentedClass Qσ m =
        (strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere).hom ∧
      HasFixedSphereTransport σ p q i J' product m s
  · obtain ⟨m, hm, hms⟩ := hB
    obtain ⟨B', hB'⟩ := B.exists_with_sourceAutomorphism d
    refine ⟨B', fun n hn hns ↦ hd ?_⟩
    have hmn := fixedSphereTransport_class_unique σ p q i J' product hp m n s hms hns
    have hc := originalComparisonClass_eq_of_productEvaluationClass σ p q i CX CY B B' J' hJ' mate sphere
      (hm.symm.trans (hmn.trans hn))
    let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
    apply (cancel_mono (HomotopyCategory.homMk B.comparison)).1
    rw [Category.id_comp, ← hB', hc]
  · exact ⟨B, fun m hm hs ↦ hB ⟨m, hm, hs⟩⟩

end TransportObstruction

section CartesianSource

/-- The source edge of a Cartesian comparison is the first face of a
triangle over the degenerate base triangle. Both Cartesian lifts are
retained as literal faces. -/
structure CartesianLiftSourceTriangle {E S : SSet.{u}} (p : E ⟶ S)
    (u₀ u₁ : (Δ[1] : SSet.{u}) ⟶ E) (b : (Δ[1] : SSet.{u}) ⟶ S)
    {a : (Δ[0] : SSet.{u}) ⟶ S} (j k : (Δ[0] : SSet.{u}) ⟶ pullback p a) where
  triangle : (Δ[2] : SSet.{u}) ⟶ E
  long : stdSimplex.δ (1 : Fin 3) ≫ triangle = u₀
  last : stdSimplex.δ (0 : Fin 3) ≫ triangle = u₁
  base : triangle ≫ p = stdSimplex.σ (0 : Fin 2) ≫ b
  edge : Edge (SSet.yonedaEquiv j) (SSet.yonedaEquiv k)
  first : SSet.yonedaEquiv.symm edge.edge ≫ pullback.fst p a =
    stdSimplex.δ (2 : Fin 3) ≫ triangle
  isIso : IsIso (HomotopyCategory.homMk edge)

set_option maxHeartbeats 900000 in
/-- The Cartesian last outer horn gives a source comparison while keeping
the triangle that computes its class. -/
theorem exists_cartesianLiftSourceTriangle {E S : SSet.{u}} [S.Quasicategory]
    {p : E ⟶ S} (hp : IsCartesianFibration p) {u₀ u₁ : (Δ[1] : SSet.{u}) ⟶ E}
    (h₀ : IsCartesianEdge p u₀) (h₁ : IsCartesianEdge p u₁)
    (hTarget : stdSimplex.δ (0 : Fin 2) ≫ u₀ = stdSimplex.δ (0 : Fin 2) ≫ u₁)
    {b : (Δ[1] : SSet.{u}) ⟶ S} (hu₀ : u₀ ≫ p = b) (hu₁ : u₁ ≫ p = b)
    {a : (Δ[0] : SSet.{u}) ⟶ S} (ha : stdSimplex.δ (1 : Fin 2) ≫ b = a)
    (j k : (Δ[0] : SSet.{u}) ⟶ pullback p a)
    (hj : j ≫ pullback.fst p a = stdSimplex.δ (1 : Fin 2) ≫ u₀)
    (hk : k ≫ pullback.fst p a = stdSimplex.δ (1 : Fin 2) ≫ u₁) :
    Nonempty (CartesianLiftSourceTriangle p u₀ u₁ b j k) := by
  let c := stdSimplex.σ (0 : Fin 2) ≫ b
  let d : (Λ[2, 2] : SSet.{u}) ⟶ E := horn₂₂.isPushout.desc u₀ u₁ hTarget
  have hd₀ : horn₂₂.ι₀₂ ≫ d = u₀ := horn₂₂.isPushout.inl_desc _ _ _
  have hd₁ : horn₂₂.ι₁₂ ≫ d = u₁ := horn₂₂.isPushout.inr_desc _ _ _
  have hb (i : Fin 2) : stdSimplex.δ i.castSucc ≫ c = b := by
    rw [← Category.assoc, degenerate_cospanFace, Category.id_comp]
  let sq : CommSq d (horn 2 (2 : Fin 3)).ι p c := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, hd₀, hu₀, ← Category.assoc, hornFirst_face]
      exact (hb 1).symm
    · rw [← Category.assoc, hd₁, hu₁, ← Category.assoc, hornLast_face]
      exact (hb 0).symm⟩
  let : sq.HasLift := (HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn p u₁).1 h₁ 0 sq
    ((congrArg (· ≫ d) lastOuterHornFinalEdge_zero_eq).trans hd₁)
  have hlong : stdSimplex.δ (1 : Fin 3) ≫ sq.lift = u₀ := by
    rw [← hornFirst_face, Category.assoc, sq.fac_left, hd₀]
  have hlast : stdSimplex.δ (0 : Fin 3) ≫ sq.lift = u₁ := by
    rw [← hornLast_face, Category.assoc, sq.fac_left, hd₁]
  let w := stdSimplex.δ (2 : Fin 3) ≫ sq.lift
  have hw : w ≫ p = stdSimplex.σ (0 : Fin 1) ≫ a := by
    rw [Category.assoc, sq.fac_right, ← Category.assoc, degenerate_firstFace, Category.assoc, ha]
  let W := pullback.lift w (stdSimplex.σ (0 : Fin 1)) hw
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ W = j := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hj, ← hlong]
      dsimp only [w]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      decide
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ W = k := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hk, ← hlast]
      dsimp only [w]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      decide
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let t : Edge (SSet.yonedaEquiv j) (SSet.yonedaEquiv k) :=
    Edge.mk (SSet.yonedaEquiv W) (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hsrc])
      (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, htgt])
  have ht : SSet.yonedaEquiv.symm t.edge ≫ pullback.fst p a = w := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv W) ≫ pullback.fst p a = w
    rw [Equiv.symm_apply_apply, pullback.lift_fst]
  have hwCart := (hp.isCartesianEdge_first_iff_long sq.lift (hlast.symm ▸ h₁)).2 (hlong.symm ▸ h₀)
  let : InnerFibration p := hp.innerFibration
  let : (pullback p a).Quasicategory := quasicategory_of_innerFibration (pullback.snd p a)
  have htCart : IsCartesianEdge (pullback.snd p a) (SSet.yonedaEquiv.symm t.edge) := by
    apply HigherToposTheory.isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p a)
    rwa [ht]
  exact ⟨⟨sq.lift, hlong, hlast, sq.fac_right, t, ht,
    (HigherToposTheory.isCartesianEdge_iff_isIso_homMk_of_isTerminal
      (pullback.snd p a) SSet.stdSimplex.isTerminalObj₀ t).1 htCart⟩⟩

end CartesianSource

section OriginalCartesianSource

open CategoryTheory.MonoidalClosed

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)

private abbrev pullbackInterval := slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)

private abbrev pullbackRightFunctor :=
  simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
    simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)

private abbrev pullbackRightCylinder (F : pullbackRightFunctor f) :=
  (pullbackInterval f).Cylinder (F ≫ (pullbackInterval f).sourceInclusion)
    (pullbackInterval f).targetInclusion

private abbrev fixedTargetMap (x : C _⦋0⦌) :=
  overcategoryToFixedTargetArrowFiber (pointClass x)

private def pullbackCylinderComponent (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    (a : (pointSlice C y) _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv (pointClass a ≫
    eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm))) ≫
      H.hom ≫ pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge)

omit [C.Quasicategory] in
private theorem fixedTargetPoint (x : C _⦋0⦌) (a : (pointSlice C x) _⦋0⦌) :
    SSet.yonedaEquiv (pointClass a ≫ fixedTargetMap x) = (fixedTargetMap x).app _ a := by
  change SSet.yonedaEquiv (SSet.const a ≫ _) = _
  rw [SSet.const_comp, SSet.yonedaEquiv_const]

/-- An original source comparison with its defining Cartesian triangle.
The first face is read in the fixed-target arrow fiber and determines the
class of the represented comparison in the join-model source slice. -/
structure OriginalCartesianSourceClass (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    (a : (pointSlice C y) _⦋0⦌) (b : (pointSlice C x) _⦋0⦌)
    (U : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) where
  triangle : CartesianLiftSourceTriangle (arrowEndpoint C 1) U (pullbackCylinderComponent f F H a)
    (SSet.yonedaEquiv.symm f.edge) (pointClass b ≫ fixedTargetMap x)
    (pointClass ((typedSlicePullback f F).app _ a) ≫ fixedTargetMap x)
  edge : Edge b ((typedSlicePullback f F).app _ a)
  edge_class : (mapHomotopyCategory (fixedTargetMap x)).map (HomotopyCategory.homMk edge) =
    HomotopyCategory.homMk (triangle.edge.ofEq (fixedTargetPoint x b)
      (fixedTargetPoint x ((typedSlicePullback f F).app _ a)))
  isIso : IsIso (HomotopyCategory.homMk edge)

set_option maxHeartbeats 1800000 in
/-- Retain the last outer horn when reading an actual Cartesian square in
the slice. The right lift is the component of the specified cylinder. -/
theorem exists_typedSlicePullback_cartesianSourceClass
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x' y' : C _⦋0⦌} (a : Edge y' y) (b : Edge x' x)
    (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    (hH : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ H.hom))
    {U : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hU : IsCartesianEdge (arrowEndpoint C 1) U)
    (hu : U ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge)
    (hu₁ : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ U)) =
      SSet.yonedaEquiv.symm a.edge)
    (hu₀ : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ U)) =
      SSet.yonedaEquiv.symm b.edge) :
    Nonempty (OriginalCartesianSourceClass f F H (overcategoryVertex a) (overcategoryVertex b) U) := by
  let p := arrowEndpoint C 1
  let f₁ := SSet.yonedaEquiv.symm f.edge
  let q₀ := edgeEndpointPoint f₁ 0
  let q₁ := edgeEndpointPoint f₁ 1
  let M := slicePullbackCorrespondence f₁
  let t := pointClass (overcategoryVertex a) ≫ eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)
  let c := SSet.yonedaEquiv t
  let H₀ := IntervalCorrespondence.intervalEdge c ≫ H.hom
  let V := H₀ ≫ pullback.fst p f₁
  let j := pointClass (overcategoryVertex b) ≫ fixedTargetMap x
  let k := pointClass ((typedSlicePullback f F).app _ (overcategoryVertex a)) ≫ fixedTargetMap x
  have hproj : V ≫ p = f₁ := by
    dsimp only [V]
    rw [Category.assoc, pullback.condition]
    exact (congrArg (· ≫ f₁) (H.edge_over c)).trans (Category.id_comp _)
  have hCart : IsCartesianEdge p V :=
    (hC.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p f₁) H₀).1 (hH c)
  have hcast (i : Fin 2) :
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ i).inv ≫
          pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ pullback.fst p f₁ =
        pullback.fst p (edgeEndpointPoint f₁ i) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ i).inv ≫
      pullback.fst (pullback.snd p f₁) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ pullback.fst p f₁ = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have hc : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _) = t := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  have hEnd₁ : stdSimplex.δ (0 : Fin 2) ≫ H₀ = t ≫ M.targetInclusion := by
    dsimp only [H₀]
    rw [← Category.assoc, intervalEdge_last, Category.assoc, H.atTarget, hc]
  have hEnd₀ : stdSimplex.δ (1 : Fin 2) ≫ H₀ = t ≫ F ≫ M.sourceInclusion := by
    dsimp only [H₀]
    rw [← Category.assoc, intervalEdge_first, Category.assoc, H.atSource, hc]
  have hv₁ : stdSimplex.δ (0 : Fin 2) ≫ V =
      pointClass (overcategoryVertex a) ≫ fixedTargetMap y ≫ pullback.fst p (pointClass y) := by
    dsimp only [V]
    rw [← Category.assoc, hEnd₁]
    change t ≫ overcategoryToFixedTargetArrowFiber q₁ ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 1).inv ≫
        pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ pullback.fst p f₁ = _
    erw [hcast]
    have w : eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm) ≫
        overcategoryToFixedTargetArrowFiber q₁ ≫ pullback.fst p q₁ =
          fixedTargetMap y ≫ pullback.fst p (pointClass y) := by
      rw [← Category.assoc, fixedTarget_cast (endpoint_one f).symm, Category.assoc,
        fixedTarget_fst_cast (endpoint_one f).symm]
    exact (Category.assoc _ _ _).trans (congrArg (pointClass (overcategoryVertex a) ≫ ·) w)
  have hv₀ : stdSimplex.δ (1 : Fin 2) ≫ V = k ≫ pullback.fst p (pointClass x) := by
    dsimp only [V]
    rw [← Category.assoc, hEnd₀]
    change t ≫ (F ≫ overcategoryToFixedTargetArrowFiber q₀ ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 0).inv ≫
        pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ pullback.fst p f₁ = _
    simp only [Category.assoc]
    erw [hcast]
    have w : eqToHom (congrArg simplicialOvercategory (endpoint_zero f)) ≫
        fixedTargetMap x ≫ pullback.fst p (pointClass x) =
          overcategoryToFixedTargetArrowFiber q₀ ≫ pullback.fst p q₀ := by
      rw [← Category.assoc, fixedTarget_cast (endpoint_zero f), Category.assoc,
        fixedTarget_fst_cast (endpoint_zero f)]
    have hpoint : pointClass ((typedSlicePullback f F).app _ (overcategoryVertex a)) =
        pointClass (overcategoryVertex a) ≫ typedSlicePullback f F := (SSet.const_comp _ _).symm
    dsimp only [k]
    rw [hpoint]
    dsimp only [typedSlicePullback, t]
    simpa only [Category.assoc] using congrArg
      (fun a' ↦ pointClass (overcategoryVertex a) ≫
        eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm) ≫ F ≫ a') w.symm
  have hU₀ : j ≫ pullback.fst p (pointClass x) = stdSimplex.δ (1 : Fin 2) ≫ U := by
    apply SSet.yonedaEquiv.injective
    apply (arrowVertexEquiv C).injective
    exact (fixedTarget_arrow b).trans hu₀.symm
  have hTgt : stdSimplex.δ (0 : Fin 2) ≫ U = stdSimplex.δ (0 : Fin 2) ≫ V := by
    apply SSet.yonedaEquiv.injective
    apply (arrowVertexEquiv C).injective
    rw [hu₁, hv₁]
    exact (fixedTarget_arrow a).symm
  obtain ⟨T⟩ := exists_cartesianLiftSourceTriangle hC hU hCart hTgt hu hproj
    (by rw [f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]) j k hU₀ hv₀.symm
  let W := mapHomotopyCategory (fixedTargetMap x)
  let : W.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (pointClass x))).isEquivalence_mapHomotopyCategory
  let te := T.edge.ofEq (fixedTargetPoint x (overcategoryVertex b))
    (fixedTargetPoint x ((typedSlicePullback f F).app _ (overcategoryVertex a)))
  have hiso {a b a' b' : (fixedTargetArrowFiber (pointClass x)) _⦋0⦌}
      (e : Edge a b) (ha : a = a') (hb : b = b') (he : IsIso (HomotopyCategory.homMk e)) :
      IsIso (HomotopyCategory.homMk (e.ofEq ha hb)) := by
    subst a' b'
    have he' : e.ofEq rfl rfl = e := Edge.ext rfl
    rwa [he']
  let : IsIso (HomotopyCategory.homMk te) := hiso T.edge _ _ T.isIso
  let iso : HomotopyCategory.mk (overcategoryVertex b) ≅
      HomotopyCategory.mk ((typedSlicePullback f F).app _ (overcategoryVertex a)) :=
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful W).preimageIso
      (asIso (HomotopyCategory.homMk te))
  obtain ⟨l, hl⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  exact ⟨⟨T, l, by rw [hl]; exact W.map_preimage _, hl.symm ▸ inferInstance⟩⟩

end OriginalCartesianSource

section NativeCartesianSource

variable {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)

/-- The native evaluated product square, projected to the original category. -/
abbrev originalProductCartesianSquare (σ : Edge.CompStruct f g h)
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ) : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  evaluatedProductCartesianSquare P ≫
    (ihom (Δ[1] : SSet.{u})).map (simplicialOvercategoryProjection (pointClass z))

set_option maxHeartbeats 1900000 in
/-- The comparison of the actual native product with the specified
pullback cylinder component, read on the first face of their Cartesian
triangle over the first edge of the original simplex. -/
theorem exists_originalProductCartesianSourceClass
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    (hH : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ H.hom)) :
    Nonempty (OriginalCartesianSourceClass f F H
      ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
      ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (originalProductCartesianSquare σ P)) := by
  let D := pointSlice C z
  let B := pointSlice D (overcategoryVertex g)
  let πD : D ⟶ C := simplicialOvercategoryProjection (pointClass z)
  let πB : B ⟶ D := simplicialOvercategoryProjection (pointClass (overcategoryVertex g))
  let v := triangleEdgeInSlice σ
  let E := evaluatedProductCartesianSquare P
  let U := E ≫ (ihom (Δ[1] : SSet.{u})).map πD
  have hCart : IsCartesianEdge (arrowEndpoint C 1) U :=
    rightFibration_preserves_arrowCartesian (isRightFibration_simplicialOvercategoryProjection _)
      (evaluatedProductCartesianSquare_isCartesian P)
  let A := edgeRelabel (τ.evaluation.map πD) rfl (pointProjection_vertex g)
  have hEnd : (πB ≫ πD).app (_) (overcategoryVertex v) = x :=
    (congrArg (πD.app (_) ·) (pointProjection_vertex v)).trans (pointProjection_vertex h)
  let S := edgeRelabel (P.evaluation.map (πB ≫ πD)) rfl hEnd
  have hU : U ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge := by
    dsimp only [U]
    rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc,
      evaluatedProductCartesianSquare_cospan v τ.evaluation P |>.1]
    exact (SSet.yonedaEquiv_symm_comp v.edge πD).trans (triangleEdgeInSlice_projection σ)
  have hA : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ U)) =
      SSet.yonedaEquiv.symm A.edge := by
    dsimp only [U]
    rw [arrowVertexEquiv_postcomp, evaluatedProductCartesianSquare_target v τ.evaluation P]
    exact SSet.yonedaEquiv_symm_comp τ.evaluation.edge πD
  have hS : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ U)) =
      SSet.yonedaEquiv.symm S.edge := by
    dsimp only [U]
    rw [arrowVertexEquiv_postcomp, evaluatedProductCartesianSquare_source P]
    change SSet.yonedaEquiv.symm (P.evaluation.map πB).edge ≫ πD =
      SSet.yonedaEquiv.symm (P.evaluation.map (πB ≫ πD)).edge
    exact SSet.yonedaEquiv_symm_comp (P.evaluation.map πB).edge πD
  have hA' : (sphereSliceProjection g).app (_) (overcategoryVertex τ.evaluation) =
      overcategoryVertex A :=
    pointSliceMapTo_vertex πD (pointProjection_vertex g) rfl τ.evaluation
  have hS' : (triangleBoundaryProjection σ).app (_) (overcategoryVertex P.evaluation) =
      overcategoryVertex S := by
    have w : triangleBoundaryProjection σ = pointSliceMapTo (πB ≫ πD) hEnd := by
      rw [triangleBoundaryProjection, ← Category.assoc ((nativeBaseIso v).hom), nativeBaseIso_source]
      change pointSliceMapTo πB (pointProjection_vertex v) ≫
        pointSliceMapTo πD (pointProjection_vertex h) = _
      exact pointSliceMapTo_comp πB πD _ _
    rw [w]
    exact pointSliceMapTo_vertex (πB ≫ πD) hEnd rfl P.evaluation
  rw [hA', hS']
  exact exists_typedSlicePullback_cartesianSourceClass f hC A S F H hH hCart hU hA hS

set_option maxHeartbeats 850000 in
/-- Choose the comparison before constructing the reflected unit triangles.
This binds the field used for product evaluation to the native square and
to the actual pullback cylinder. -/
theorem exists_originalTriangleBoundary_with_cartesianSource
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    (hH : ∀ c, IsCartesianEdge (pullbackInterval f).projection
      (IntervalCorrespondence.intervalEdge c ≫ H.hom))
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice C x))
      (SSet.yonedaEquiv.symm (originalSphereUnit τ (typedSlicePullback f F)).edge)) :
    ∃ (T : OriginalCartesianSourceClass f F H
        ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
        ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
        (originalProductCartesianSquare σ P))
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)),
      B.comparison = T.edge := by
  obtain ⟨T⟩ := exists_originalProductCartesianSourceClass σ P hC F H hH
  obtain ⟨B, hB⟩ := exists_originalTriangleBoundary_with_comparison σ hθ T.edge T.isIso
  exact ⟨T, B, hB⟩

end NativeCartesianSource

end

end HigherToposTheory.RelativeHomotopyBoundary
