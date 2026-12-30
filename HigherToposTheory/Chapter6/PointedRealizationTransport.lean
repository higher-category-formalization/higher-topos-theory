module

public import HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
public import HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.LeftFibrationSmooth

/-!
# The action of an arrow of spaces on the pointed total of a colimit cone

For the arrow comparison of HTT 6.5.3.10 we need naturality, not just
the object isomorphisms of Corollary 3.3.4.6. We compute transport on
the strict apex fibre using the enriched composition triangle at the point.
-/

public section

noncomputable section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.RealizationConnectivity


private def preTriangle {B A S : SSet.{u}} {w x y : S _⦋0⦌}
    {s : B ⟶ cylinderMappingFiber w x} {t : B ⟶ cylinderMappingFiber x y}
    {r : B ⟶ cylinderMappingFiber w y} (F : CylinderFamilyTriangle s t r) (a : A ⟶ B) :
    CylinderFamilyTriangle (a ≫ s) (a ≫ t) (a ≫ r) := by
  refine ⟨(a ▷ Δ[2]) ≫ F.triangle, ?_, ?_, ?_⟩
  · rw [whisker_exchange_assoc, F.edge₀₁, cylinderFamilyPrism_precomp]
  · rw [whisker_exchange_assoc, F.edge₁₂, cylinderFamilyPrism_precomp]
  · rw [whisker_exchange_assoc, F.edge₀₂, cylinderFamilyPrism_precomp]

set_option backward.isDefEq.respectTransparency false in
private theorem pointTriangle {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    ∃ b : (SSet.uliftFunctor.{u+1,u}).obj X ⟶ cylinderMappingFiber (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)),
      cylinderFamilyPrism b = snd _ _ ≫ SSet.yonedaEquiv.symm (spacesEdge f).edge ∧
      Nonempty (CylinderFamilyTriangle (liftedSpaceToCylinder (KanCat.of X)) b
        ((SSet.uliftFunctor.{u+1,u}).map f ≫ liftedSpaceToCylinder (KanCat.of Y))) := by
  obtain ⟨F⟩ := spacesEdge_enrichedTriangle onePointSpace (KanCat.of X) (KanCat.of Y) f
  let a := (SSet.uliftFunctor.{u+1,u}).map (unitNatIso.app X).hom
  have T := preTriangle F a
  have he : a ≫ (SSet.uliftFunctor.{u+1,u}).map ((ihom onePointSpace.obj).map f) ≫ pointedRightCylinder onePointSpace (KanCat.of Y) =
      (SSet.uliftFunctor.{u+1,u}).map f ≫ liftedSpaceToCylinder (KanCat.of Y) := by
    have hn : (unitNatIso.app X).hom ≫ (ihom onePointSpace.obj).map f = f ≫ (unitNatIso.app Y).hom :=
      (unitNatIso.hom.naturality f).symm
    rw [← Category.assoc, show a = (SSet.uliftFunctor.{u+1,u}).map (unitNatIso.app X).hom from rfl,
      ← Functor.map_comp, hn, Functor.map_comp, Category.assoc]
    rfl
  erw [he] at T
  refine ⟨_, ?_, ⟨T⟩⟩
  simp only [pointedRightCylinder, rightMappingSpaceCylinderInclusion, ← Category.assoc,
    SSet.comp_const]
  rw [SSet.const_comp, SSet.const_comp, cylinderFamilyPrism_const_rightMapping]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every lift of a represented arrow starting at the pointed fibre unit
ends at the image of the actual map, in the localized target fibre. -/
theorem pointedTransport_endpoint {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)
    (l : (SSet.uliftFunctor.{u+1,u}).obj X ⊗ Δ[1] ⟶ simplicialUndercategory onePointSpaceVertex.{u})
    (hl : l ≫ pointedSpacesProjection = snd _ _ ≫ SSet.yonedaEquiv.symm (spacesEdge f).edge)
    (b : (SSet.uliftFunctor.{u+1,u}).obj X ⟶ pointedSpaceFiber (spaces.ofKan (KanCat.of Y)))
    (ha : SSet.ι₀ ≫ l = liftedSpaceToPointedFiber (KanCat.of X) ≫ pullback.snd _ _)
    (hb : SSet.ι₁ ≫ l = b ≫ pullback.snd _ _) :
    toKanHomotopyCategory.map b =
      toKanHomotopyCategory.map ((SSet.uliftFunctor.{u+1,u}).map f ≫ liftedSpaceToPointedFiber (KanCat.of Y)) := by
  obtain ⟨s, hs, ⟨T⟩⟩ := pointTriangle f
  obtain ⟨H⟩ := liftedSpaceToPointedFiber_cylinder (KanCat.of X)
  have ht : Nonempty (SSet.Homotopy (b ≫ pointedFiberToCylinder (KanCat.of Y))
      ((SSet.uliftFunctor.{u+1,u}).map f ≫ liftedSpaceToCylinder (KanCat.of Y))) := by
    apply T.homotopy_endpoint (l ≫ pointedSpacesToFixedSourceArrows) _ _ _ _ _ H
    · rw [Category.assoc, pointedSpacesToFixedSourceArrows_target, hl, hs]
    · rw [← Category.assoc, ha]
      simp only [Category.assoc, cylinderToFixedSource]
      rw [pointedFiberToCylinder_fixedSource]
    · rw [← Category.assoc, hb]
      simp only [Category.assoc, cylinderToFixedSource]
      rw [pointedFiberToCylinder_fixedSource]
  obtain ⟨Hy⟩ := liftedSpaceToPointedFiber_cylinder (KanCat.of Y)
  obtain ⟨Hy'⟩ := KanHomotopyCategory.homotopy_precomp ((SSet.uliftFunctor.{u+1,u}).map f) Hy
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse (pointedFiberToCylinder_inverse (KanCat.of Y)))
  let := cylinderMappingFiber_kanComplex (spaces.ofKan onePointSpace) (spaces.ofKan (KanCat.of Y))
  apply (cancel_mono (toKanHomotopyCategory.map (pointedFiberToCylinder (KanCat.of Y)))).1
  rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc]
  exact ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ht).trans
    ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨Hy'⟩).symm

local notation "P" => pointedSpacesProjection
local notation "L" => toKanHomotopyCategory

variable {A B : SSet.{u+1}}

/-- Change the index of a pointed total, retaining the actual point. -/
def pointedTotalMap (q : A ⟶ spaces.{u}) (r : B ⟶ spaces.{u}) (i : A ⟶ B) (hi : i ≫ r = q) :
    pullback P q ⟶ pullback P r :=
  pullback.lift (pullback.fst P q) (pullback.snd P q ≫ i)
    (by rw [Category.assoc, hi, pullback.condition])

private theorem terminalIso (r : A ⟶ spaces.{u}) (H : A ⊗ Δ[1] ⟶ spaces.{u})
    (h₁ : SSet.ι₁ ≫ H = r) : IsIso ((L).map (pointedTotalMap r H SSet.ι₁ h₁)) := by
  let k : Over.mk r ⟶ Over.mk H := Over.homMk SSet.ι₁ h₁
  let j := ((Over.pullback P).map k).left
  have hj : rightAnodyneExtensions j := smoothMaps_of_leftFibrations
    leftFibrations_pointedSpacesProjection k (rightAnodyneExtensions_terminalCylinderEndpoint A)
  have : IsIso ((L).map j) := isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (rightAnodyneExtensions_le_anodyneExtensions _ hj)
  have e : pointedTotalMap r H SSet.ι₁ h₁ =
      (pullbackSymmetry P r).hom ≫ j ≫ (pullbackSymmetry H P).hom := by
    apply pullback.hom_ext <;> simp [pointedTotalMap, j, k, Over.pullback_map_left]
  rw [e, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The action of a transformation on total spaces, defined by inverting
only the terminal inclusion in the pointed total over the prism. -/
def pointedPrismTransport (q r : A ⟶ spaces.{u}) (H : A ⊗ Δ[1] ⟶ spaces.{u})
    (h₀ : SSet.ι₀ ≫ H = q) (h₁ : SSet.ι₁ ≫ H = r) :
    (L).obj (pullback P q) ⟶ (L).obj (pullback P r) := by
  have := terminalIso r H h₁
  exact (L).map (pointedTotalMap q H SSet.ι₀ h₀) ≫ inv ((L).map (pointedTotalMap r H SSet.ι₁ h₁))

variable (q r : A ⟶ spaces.{u}) (H : A ⊗ Δ[1] ⟶ spaces.{u})
  (h₀ : SSet.ι₀ ≫ H = q) (h₁ : SSet.ι₁ ≫ H = r)

private theorem transport_fac : pointedPrismTransport q r H h₀ h₁ ≫
    (L).map (pointedTotalMap r H SSet.ι₁ h₁) = (L).map (pointedTotalMap q H SSet.ι₀ h₀) := by
  have := terminalIso r H h₁
  rw [pointedPrismTransport, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Restricting a natural transformation commutes with pointed transport. -/
theorem pointedPrismTransport_natural (i : B ⟶ A) :
    (L).map (pointedTotalMap (i ≫ q) q i rfl) ≫ pointedPrismTransport q r H h₀ h₁ =
      pointedPrismTransport (i ≫ q) (i ≫ r) ((i ▷ Δ[1]) ≫ H)
        (by rw [SSet.ι₀_comp_assoc, h₀]) (by rw [SSet.ι₁_comp_assoc, h₁]) ≫
          (L).map (pointedTotalMap (i ≫ r) r i rfl) := by
  let t := pointedTotalMap ((i ▷ Δ[1]) ≫ H) H (i ▷ Δ[1]) rfl
  have e (s : A ⟶ spaces.{u}) (a : A ⟶ A ⊗ Δ[1]) (ha : a ≫ H = s)
      (b : B ⟶ B ⊗ Δ[1]) (hb : b ≫ (i ▷ Δ[1]) ≫ H = i ≫ s) (he : b ≫ (i ▷ Δ[1]) = i ≫ a) :
      pointedTotalMap (i ≫ s) s i rfl ≫ pointedTotalMap s H a ha =
        pointedTotalMap (i ≫ s) ((i ▷ Δ[1]) ≫ H) b hb ≫ t := by
    apply pullback.hom_ext <;> simp [t, pointedTotalMap, he]
  have := terminalIso r H h₁
  apply (cancel_mono ((L).map (pointedTotalMap r H SSet.ι₁ h₁))).1
  rw [Category.assoc, transport_fac, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    e q _ h₀ SSet.ι₀ (by rw [SSet.ι₀_comp_assoc, h₀]) (SSet.ι₀_comp i),
    e r _ h₁ SSet.ι₁ (by rw [SSet.ι₁_comp_assoc, h₁]) (SSet.ι₁_comp i),
    Functor.map_comp, Functor.map_comp, ← Category.assoc (pointedPrismTransport ..), transport_fac]

/-- A lift over the transformation computes the localized transport, also
for a family of starting points indexed by another simplicial set. -/
theorem pointedPrismTransport_of_lift (a : B ⟶ pullback P q) (b : B ⟶ pullback P r)
    (d : B ⟶ A) (ha : a ≫ pullback.snd P q = d) (hb : b ≫ pullback.snd P r = d)
    (l : B ⊗ Δ[1] ⟶ simplicialUndercategory onePointSpaceVertex.{u})
    (hl : l ≫ P = (d ▷ Δ[1]) ≫ H)
    (h₀' : SSet.ι₀ ≫ l = a ≫ pullback.fst P q) (h₁' : SSet.ι₁ ≫ l = b ≫ pullback.fst P r) :
    (L).map a ≫ pointedPrismTransport q r H h₀ h₁ = (L).map b := by
  let m : B ⊗ Δ[1] ⟶ pullback P H := pullback.lift l (d ▷ Δ[1]) hl
  have e₀ : SSet.ι₀ ≫ m = a ≫ pointedTotalMap q H SSet.ι₀ h₀ := by
    apply pullback.hom_ext <;> simp [m, pointedTotalMap, h₀', ← ha]
  have e₁ : SSet.ι₁ ≫ m = b ≫ pointedTotalMap r H SSet.ι₁ h₁ := by
    apply pullback.hom_ext <;> simp [m, pointedTotalMap, h₁', ← hb]
  have := terminalIso r H h₁
  apply (cancel_mono ((L).map (pointedTotalMap r H SSet.ι₁ h₁))).1
  rw [Category.assoc, transport_fac, ← Functor.map_comp, ← Functor.map_comp]
  exact map_eq_of_homotopy_of_inverts_anodyneExtensions (L)
    (fun _ _ _ h ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions h)
    (simplicialHomotopyOfCylinder m e₀ e₁)

private def pointUnit (X : KanCat.{u}) (s : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})
    (hs : SSet.const (spaces.ofKan X) = s) :
    (SSet.uliftFunctor.{u+1,u}).obj X.obj ⟶ pullback P s :=
  liftedSpaceToPointedFiber X ≫ eqToHom (congrArg (fun t ↦ pullback t P) hs) ≫
    (pullbackSymmetry s P).hom

set_option backward.isDefEq.respectTransparency false in
private theorem point_transport (X Y : KanCat.{u}) (f : X.obj ⟶ Y.obj)
    (s t : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})
    (hs : SSet.const (spaces.ofKan X) = s) (ht : SSet.const (spaces.ofKan Y) = t)
    (G : (Δ[0] : SSet.{u+1}) ⊗ Δ[1] ⟶ spaces.{u})
    (hs' : SSet.ι₀ ≫ G = s) (ht' : SSet.ι₁ ≫ G = t)
    (he : G = snd _ _ ≫ SSet.yonedaEquiv.symm (@spacesEdge _ _ X.property Y.property f).edge) :
    (L).map (pointUnit X s hs) ≫ pointedPrismTransport s t G hs' ht' =
      (L).map ((SSet.uliftFunctor.{u+1,u}).map f) ≫ (L).map (pointUnit Y t ht) := by
  subst s t
  let := X.property
  let := Y.property
  let D := (SSet.uliftFunctor.{u+1,u}).obj X.obj
  let a := liftedSpaceToPointedFiber X
  let d := stdSimplex.isTerminalObj₀.from D
  let x := (SSet.const (spaces.ofKan X) : Δ[0] ⟶ spaces)
  let y := (SSet.const (spaces.ofKan Y) : Δ[0] ⟶ spaces)
  let m := a ≫ pullback.snd x P
  have sq : CommSq m SSet.ι₀ P ((d ▷ Δ[1]) ≫ G) := ⟨by
    rw [SSet.ι₀_comp_assoc, hs']
    dsimp only [m, x]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, SSet.comp_const, SSet.comp_const]⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint D P
    leftFibrations_pointedSpacesProjection).sq_hasLift sq).exists_lift
  let b : D ⟶ pointedSpaceFiber (spaces.ofKan Y) := pullback.lift d (SSet.ι₁ ≫ l.l)
    (by rw [Category.assoc, l.fac_right, SSet.ι₁_comp_assoc, ht'])
  have h := pointedTransport_endpoint f l.l (by
    rw [l.fac_right, he, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd])
    b l.fac_left (pullback.lift_snd _ _ _).symm
  have h' := pointedPrismTransport_of_lift x y G hs' ht'
    (pointUnit X x rfl) (b ≫ (pullbackSymmetry y P).hom) d
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    l.l l.fac_right (by simp [pointUnit, l.fac_left, m, a, x]) (by simp [b, y])
  rw [h', Functor.map_comp, h, Functor.map_comp]
  simp [pointUnit, y, Category.assoc]

private theorem pointedTotalMap_eq (i : B ⟶ A) : pointedTotalMap (i ≫ q) q i rfl =
    (pullbackLeftPullbackSndIso P q i).inv ≫ pullback.fst (pullback.snd P q) i := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackLeftPullbackSndIso_inv_fst, pointedTotalMap, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, pointedTotalMap, pullback.lift_snd]
    congr 1
    rw [Iso.eq_inv_comp, pullbackLeftPullbackSndIso_hom_snd]

variable {K : SSet.{u+1}} (c e : simplicialRightCone K ⟶ spaces.{u})

private abbrev apexSpace := spaces.vertexEquiv (colimitConeApex (K := K) c)

private theorem apex_const : SSet.const (spaces.ofKan (apexSpace c)) =
    simplicialRightConePoint.app K ≫ c := by
  rw [apexSpace, spaces.ofKan_vertexEquiv]
  exact colimitConeApex_const (K := K) c

private theorem pointUnit_comp :
    pointUnit (apexSpace c) _ (apex_const c) ≫
      pointedTotalMap (simplicialRightConePoint.app K ≫ c) c (simplicialRightConePoint.app K) rfl =
    liftedColimitApexToConeFiber c ≫ pullback.fst (pullback.snd P c) (simplicialRightConePoint.app K) := by
  rw [pointedTotalMap_eq, pointUnit, liftedColimitApexToConeFiber, pointedConeApexFiberIso]
  simp only [apexSpace, Iso.trans_inv, eqToIso.inv, ← Category.assoc, eqToHom_trans]
  rfl

variable (T : simplicialRightCone K ⊗ Δ[1] ⟶ spaces.{u})
  (h₀ : SSet.ι₀ ≫ T = c) (h₁ : SSet.ι₁ ≫ T = e)

/-- Transport on the *restricted* diagram along a transformation of cones. -/
@[expose] def pointedBaseTransport :=
  pointedPrismTransport (simplicialRightConeDiagram.app K ≫ c) (simplicialRightConeDiagram.app K ≫ e)
    ((simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ T)
    (by rw [SSet.ι₀_comp_assoc, h₀]) (by rw [SSet.ι₁_comp_assoc, h₁])

/-- Naturality of the actual apex-to-total isomorphisms. The only condition
on `f` specifies the restriction of the given prism to the apex. No
compatibility of the base action with the apex is assumed. -/
theorem pointedColimitApexTotalIso_transport [FunctorToTypes.Small.{u} K]
    (hc : IsColimitDiagram c) (he : IsColimitDiagram e)
    (f : (spaces.vertexEquiv (colimitConeApex (K := K) c)).obj ⟶
      (spaces.vertexEquiv (colimitConeApex (K := K) e)).obj)
    (hf : (simplicialRightConePoint.app K ▷ Δ[1]) ≫ T = snd _ _ ≫ SSet.yonedaEquiv.symm
      (@spacesEdge _ _ (spaces.vertexEquiv (colimitConeApex (K := K) c)).property
        (spaces.vertexEquiv (colimitConeApex (K := K) e)).property f).edge) :
    (pointedColimitApexTotalIso c hc).hom ≫ pointedBaseTransport c e T h₀ h₁ =
      (L).map ((SSet.uliftFunctor.{u+1,u}).map f) ≫ (pointedColimitApexTotalIso e he).hom := by
  let i := simplicialRightConeDiagram.app K
  let j := simplicialRightConePoint.app K
  have fac (s : simplicialRightCone K ⟶ spaces.{u}) (hs : IsColimitDiagram s) :
      (pointedColimitApexTotalIso s hs).hom ≫ (L).map (pointedTotalMap (i ≫ s) s i rfl) =
        (L).map (pointUnit (apexSpace s) _ (apex_const s)) ≫
          (L).map (pointedTotalMap (j ≫ s) s j rfl) := by
    rw [← Functor.map_comp, pointUnit_comp, pointedTotalMap_eq]
    exact pointedColimitApexTotalIso_hom_comp s hs
  have : IsIso ((L).map (pointedTotalMap (i ≫ e) e i rfl)) := by
    rw [pointedTotalMap_eq, Functor.map_comp]
    have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (geometric_pointedBaseInclusion_of_isColimitDiagram e he)
    dsimp only [i]
    infer_instance
  have hp := point_transport (apexSpace c) (apexSpace e) f _ _ (apex_const c) (apex_const e)
    ((j ▷ Δ[1]) ≫ T) (by rw [SSet.ι₀_comp_assoc, h₀]) (by rw [SSet.ι₁_comp_assoc, h₁]) hf
  apply (cancel_mono ((L).map (pointedTotalMap (i ≫ e) e i rfl))).1
  rw [Category.assoc, pointedBaseTransport, ← pointedPrismTransport_natural c e T h₀ h₁ i,
    ← Category.assoc, fac c hc, Category.assoc, pointedPrismTransport_natural c e T h₀ h₁ j,
    ← Category.assoc, hp, Category.assoc, Category.assoc, fac e he]

end HigherToposTheory.RealizationConnectivity
