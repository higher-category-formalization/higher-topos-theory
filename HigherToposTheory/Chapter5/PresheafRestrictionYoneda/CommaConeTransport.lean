module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTargetTransport
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedCommaCone
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
import all HigherToposTheory.Chapter4.FatOvercategory

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev J := (Δ[1] : SSet.{v})
private abbrev V := (Δ[0] : SSet.{v})
private abbrev pt {X : SSet.{v}} := stdSimplex.isTerminalObj₀.from X

private def constantBaseApexPrism {S C : SSet.{v}} {p : V ⟶ C}
    (r : S ⟶ fatOvercategory p) : S ⊗ J ⟶ C :=
  (lift (𝟙 S) pt ▷ J) ≫ fatJoinCylinder S V ≫ (fatOvercategoryHomEquiv p S r).val

set_option backward.isDefEq.respectTransparency false in
private theorem constantBaseApexPrism_naturality {S T C : SSet.{v}} {p : V ⟶ C}
    (r : S ⟶ fatOvercategory p) (k : T ⟶ S) :
    constantBaseApexPrism (k ≫ r) = (k ▷ J) ≫ constantBaseApexPrism r := by
  rw [constantBaseApexPrism, fatOvercategoryHomEquiv_naturality, fatJoin.cylinder_map_assoc]
  unfold constantBaseApexPrism
  simp only [← comp_whiskerRight_assoc]
  congr 2

private theorem constantBaseApexPrism_zero {S C : SSet.{v}} {p : V ⟶ C}
    (r : S ⟶ fatOvercategory p) :
    SSet.ι₀ ≫ constantBaseApexPrism r = r ≫ fatOvercategoryProjection p := by
  rw [constantBaseApexPrism, SSet.ι₀_comp_assoc, ι₀_fatJoinCylinder_assoc,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp, fatOvercategoryProjection_homEquiv]

private theorem constantBaseApexPrism_one {S C : SSet.{v}} {p : V ⟶ C}
    (r : S ⟶ fatOvercategory p) : SSet.ι₁ ≫ constantBaseApexPrism r = pt ≫ p := by
  rw [constantBaseApexPrism, SSet.ι₁_comp_assoc, ι₁_fatJoinCylinder_assoc,
    CartesianMonoidalCategory.lift_snd_assoc, (fatOvercategoryHomEquiv p S r).property]

private theorem map_homotopy {S T : SSet.{v}} {r s : S ⟶ T} (H : SSet.Homotopy r s) :
    toKanHomotopyCategory.map r = toKanHomotopyCategory.map s :=
  map_eq_of_homotopy_of_inverts_anodyneExtensions toKanHomotopyCategory
    (fun _ _ _ h ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions h) H

set_option backward.isDefEq.respectTransparency false in
private theorem apexFamilyEndpoint_eq {S C E : SSet.{v}} {q : E ⟶ C} (hq : leftFibrations q)
    {p : V ⟶ C} {g : S ⊗ J ⟶ C} {r s : S ⊗ J ⟶ E}
    (hr : r ≫ q = g) (hs : s ≫ q = g) (h₀ : SSet.ι₀ ≫ r = SSet.ι₀ ≫ s)
    {a b : S ⟶ pullback p q} (ha : SSet.ι₁ ≫ r = a ≫ pullback.snd p q)
    (hb : SSet.ι₁ ≫ s = b ≫ pullback.snd p q) (h₁ : SSet.ι₁ ≫ g = pt ≫ p) :
    toKanHomotopyCategory.map a = toKanHomotopyCategory.map b := by
  let _ := kanComplex_standardPoint.{v}
  let _ : (pullback q p).KanComplex := kanComplex_pullback_of_leftFibrations q hq p
  let _ : (pullback p q).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_of_iso (pullbackSymmetry p q).hom
  let k : pullback (SSet.ι₁ ≫ g) q ⟶ pullback p q :=
    pullback.lift (pullback.fst (SSet.ι₁ ≫ g) q ≫ pt) (pullback.snd (SSet.ι₁ ≫ g) q)
      (by rw [Category.assoc, ← h₁, pullback.condition])
  let H := simplicialHomotopyOfCylinder (fst S J ≫ SSet.ι₀ ≫ r)
    (by rw [SSet.ι₀_fst_assoc]) (by rw [SSet.ι₁_fst_assoc, h₀])
  have hH : H.h ≫ q = fst S J ≫ SSet.ι₀ ≫ g := by
    simp only [H, simplicialHomotopyOfCylinder, Category.assoc, hr]
  have he (l : S ⊗ J ⟶ E) (hl : l ≫ q = g) (m : S ⟶ pullback p q)
      (hm : SSet.ι₁ ≫ l = m ≫ pullback.snd p q) : endpointOfLift l hl SSet.ι₁ ≫ k = m := by
    apply pullback.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [k, endpointOfLift, Category.assoc, pullback.lift_snd, hm]
  obtain ⟨H'⟩ := endpointOfLift_homotopy hq hr hs H hH k
  exact map_homotopy ((he r hr a ha) ▸ (he s hs b hb) ▸ H')

set_option backward.isDefEq.respectTransparency false in
private theorem prismTransport_overHomotopicProbes {S E C : SSet.{v}} {q : E ⟶ C}
    (hq : leftFibrations q) {p : V ⟶ C} {r s : S ⟶ fatOvercategory p}
    (H : SSet.Homotopy r s) (hH : H.h ≫ fatOvercategoryProjection p = fst S J ≫ r ≫ fatOvercategoryProjection p)
    (m : S ⟶ E) (hm : m ≫ q = r ≫ fatOvercategoryProjection p)
    (l : S ⊗ J ⟶ E) (hl : l ≫ q = constantBaseApexPrism s) (hl₀ : SSet.ι₀ ≫ l = m)
    (a : S ⟶ pullback p q) (ha : SSet.ι₁ ≫ l = a ≫ pullback.snd p q) :
    ∃ (l' : S ⊗ J ⟶ E) (a' : S ⟶ pullback p q),
      l' ≫ q = constantBaseApexPrism r ∧ SSet.ι₀ ≫ l' = m ∧
        SSet.ι₁ ≫ l' = a' ≫ pullback.snd p q ∧
        toKanHomotopyCategory.map a' = toKanHomotopyCategory.map a := by
  let T := S ⊗ J
  let G := constantBaseApexPrism H.h
  have h₀ : (fst S J ≫ m) ≫ q = SSet.ι₀ ≫ G := by
    rw [constantBaseApexPrism_zero, hH, Category.assoc, hm]
  let sq : CommSq (fst S J ≫ m) (SSet.ι₀ : T ⟶ T ⊗ J) q G := ⟨h₀⟩
  obtain ⟨L⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint T q hq).sq_hasLift sq).exists_lift
  let aT : T ⟶ pullback p q :=
    pullback.lift pt (SSet.ι₁ ≫ L.l) (by rw [Category.assoc, L.fac_right, constantBaseApexPrism_one])
  let l₀ := ((SSet.ι₀ : S ⟶ T) ▷ J) ≫ L.l
  let l₁ := ((SSet.ι₁ : S ⟶ T) ▷ J) ≫ L.l
  have hlr : l₀ ≫ q = constantBaseApexPrism r := by
    dsimp only [l₀]
    rw [Category.assoc, L.fac_right, ← constantBaseApexPrism_naturality, H.h₀]
  have hls : l₁ ≫ q = constantBaseApexPrism s := by
    dsimp only [l₁]
    rw [Category.assoc, L.fac_right, ← constantBaseApexPrism_naturality, H.h₁]
  have hlr₀ : SSet.ι₀ ≫ l₀ = m := by
    dsimp only [l₀]
    rw [SSet.ι₀_comp_assoc, L.fac_left, SSet.ι₀_fst_assoc]
  have hls₀ : SSet.ι₀ ≫ l₁ = m := by
    dsimp only [l₁]
    rw [SSet.ι₀_comp_assoc, L.fac_left, SSet.ι₁_fst_assoc]
  have hlr₁ : SSet.ι₁ ≫ l₀ = (SSet.ι₀ ≫ aT) ≫ pullback.snd p q := by
    dsimp only [l₀]
    rw [SSet.ι₁_comp_assoc, Category.assoc]
    exact congrArg ((SSet.ι₀ : S ⟶ T) ≫ ·) (pullback.lift_snd _ _ _).symm
  have hls₁ : SSet.ι₁ ≫ l₁ = (SSet.ι₁ ≫ aT) ≫ pullback.snd p q := by
    dsimp only [l₁]
    rw [SSet.ι₁_comp_assoc, Category.assoc]
    exact congrArg ((SSet.ι₁ : S ⟶ T) ≫ ·) (pullback.lift_snd _ _ _).symm
  refine ⟨l₀, SSet.ι₀ ≫ aT, hlr, hlr₀, hlr₁, ?_⟩
  exact (map_homotopy (simplicialHomotopyOfCylinder aT rfl rfl)).trans
    (apexFamilyEndpoint_eq hq hls hl (hls₀.trans hl₀.symm) hls₁ ha (constantBaseApexPrism_one s))

variable {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌)

set_option backward.isDefEq.respectTransparency false in
private theorem fatConeProbe_prism (T : PrintedCommaTriangle f x d) :
    constantBaseApexPrism (fatConeProbe f x d T).left = commaLong f x d T := by
  unfold constantBaseApexPrism
  have hp : (fatOvercategoryHomEquiv (commaApex f x d) (originalComma f d)
      (fatConeProbe f x d T).left).val = printedCommaFatCone f x d T :=
    congrArg Subtype.val ((fatOvercategoryHomEquiv _ _).apply_symm_apply _)
  change (lift (𝟙 (originalComma f d)) pt ▷ I) ≫ fatJoinCylinder (originalComma f d) V ≫
    (fatOvercategoryHomEquiv (commaApex f x d) (originalComma f d) (fatConeProbe f x d T).left).val = _
  rw [hp, printedCommaFatCone, fatJoin.cylinder_desc, ← comp_whiskerRight_assoc,
    CartesianMonoidalCategory.lift_fst, id_whiskerRight, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem strictConeProbe_prism
    (b : Over.mk (commaBase f x d) ⟶ thinOverApex f x d) :
    constantBaseApexPrism (b ≫ compareOverApex f x d).left =
      (lift (𝟙 (originalComma f d)) pt ▷ I) ≫ fatJoinCylinderComparison (originalComma f d) V ≫
      (simplicialOvercategoryHomEquiv (commaApex f x d) (originalComma f d) b.left).val := by
  unfold constantBaseApexPrism
  change (lift (𝟙 (originalComma f d)) pt ▷ I) ≫ fatJoinCylinder (originalComma f d) V ≫
    (fatOvercategoryHomEquiv (commaApex f x d) (originalComma f d)
      (b.left ≫ fatOvercategoryComparison (commaApex f x d))).val = _
  rw [fatOvercategoryHomEquiv_comparison, ← Category.assoc (fatJoinCylinder _ _),
    fatJoinCylinder_comparison]

private theorem pullbackEqIso_inv_snd {U V S : SSet.{v}} (p : U ⟶ S)
    {g h : V ⟶ S} (e : g = h) :
    (eqToIso (congrArg (fun k : V ⟶ S ↦ pullback p k) e)).inv ≫ pullback.snd p g =
      pullback.snd p h := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem coneBaseIso_second (q : simplicialRightCone (originalComma f d) ⟶ spaces.{u})
    (hb : simplicialRightConeDiagram.app (originalComma f d) ≫ q = commaBase f x d) :
    (coneBaseIso f x d q hb).inv ≫
      pullback.snd (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app (originalComma f d)) =
      pullback.snd pointedSpacesProjection (commaBase f x d) := by
  simp only [coneBaseIso, Iso.trans_inv, Category.assoc, pullbackLeftPullbackSndIso_inv_snd_snd]
  exact pullbackEqIso_inv_snd _ hb

set_option backward.isDefEq.respectTransparency false in
private theorem conePointIso_pointed (q : simplicialRightCone (originalComma f d) ⟶ spaces.{u})
    (hv : simplicialRightConePoint.app (originalComma f d) ≫ q = commaApex f x d) :
    (conePointIso f x d q hv).inv ≫
      pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app (originalComma f d)) ≫
      pullback.fst pointedSpacesProjection q = apexProjection (imageVertex f x) d := by
  simp only [conePointIso, Iso.trans_inv, Category.assoc, pullbackLeftPullbackSndIso_inv_fst,
    pullbackSymmetry_inv_comp_fst]
  unfold apexProjection
  exact pullbackEqIso_comp_snd _ hv.symm

set_option backward.isDefEq.respectTransparency false in
/-- Apex transport agrees with the geometric comma comparison on the
prescribed strict cone once the first identity bridge lifts. -/
theorem radialComparison_printedCommaStrict_of_bridge [A.Quasicategory] [B.Quasicategory]
    (T : PrintedCommaTriangle f x d) (hbridge : PrintedCommaIdentityBridgeLift f x)
    (b : Over.mk (commaBase f x d) ⟶ thinOverApex f x d)
    (H : SimplicialHomotopicOver (b ≫ compareOverApex f x d) (fatConeProbe f x d T)) :
    let q := (simplicialOvercategoryHomEquiv (commaApex f x d) (originalComma f d) b.left).val
    ∃ (hb : simplicialRightConeDiagram.app (originalComma f d) ≫ q = commaBase f x d)
      (hv : simplicialRightConePoint.app (originalComma f d) ≫ q = commaApex f x d)
      (a : strictCommaFiber f x d ⟶ targetPointedFiber (imageVertex f x) d),
      simplicialGeometricWeakEquivalences a ∧ AgreesWithCommaGeometricFiber f x d a ∧
      toKanHomotopyCategory.map (commaIdentityInclusion f x d ≫ coneBaseMap f x d q hb ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app (originalComma f d))) =
      toKanHomotopyCategory.map (conePointMap f x d q hv a ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app (originalComma f d))) := by
  let S := strictCommaFiber f x d
  let K' := originalComma f d
  let k := inputToComma f x d
  let w : simplicialRightCone K' ⟶ spaces.{u} := (simplicialOvercategoryHomEquiv (commaApex f x d) K' b.left).val
  have hb : simplicialRightConeDiagram.app K' ≫ w = commaBase f x d :=
    (simplicialOvercategoryProjection_homEquiv (commaApex f x d) b.left).symm.trans (Over.w b)
  have hv : simplicialRightConePoint.app K' ≫ w = commaApex f x d :=
    (simplicialOvercategoryHomEquiv (commaApex f x d) K' b.left).property
  let r := k ≫ (b ≫ compareOverApex f x d).left
  let s := k ≫ (fatConeProbe f x d T).left
  let v := commaIdentityInclusion f x d ≫ coneBaseMap f x d w hb
  let P' := pullback.snd pointedSpacesProjection w
  let j := simplicialRightConeDiagram.app K'
  let i := simplicialRightConePoint.app K'
  let m := stdSimplex.isTerminalObj₀.from S ≫ targetClassifierPoint x
  have h₀ : v ≫ pullback.fst P' j ≫ pullback.fst pointedSpacesProjection w = m := by
    dsimp only [v, P', j]
    rw [Category.assoc, printedCommaCone_identity_pointed]
    change pullback.fst _ _ ≫ targetClassifierPoint x = _
    exact congrArg (· ≫ targetClassifierPoint x) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hk : v ≫ pullback.snd P' j = k := by
    change (commaIdentityInclusion f x d ≫ printedYonedaCommaBase f x d ≫
      (coneBaseIso f x d w hb).inv) ≫ _ = _
    simp only [Category.assoc]
    rw [coneBaseIso_second f x d w hb]
  have hBase : r ≫ fatOvercategoryProjection (commaApex f x d) = k ≫ commaBase f x d := by
    exact (Category.assoc _ _ _).trans (congrArg (k ≫ ·) (Over.w (b ≫ compareOverApex f x d)))
  have hmp : m ≫ pointedSpacesProjection = r ≫ fatOvercategoryProjection (commaApex f x d) := by
    rw [← h₀, hBase]
    change (v ≫ pullback.fst P' j ≫ pullback.fst pointedSpacesProjection w) ≫ pointedSpacesProjection = _
    simp only [Category.assoc]
    rw [pullback.condition, pullback.condition_assoc]
    calc
      _ = (v ≫ pullback.snd P' j) ≫ (j ≫ w) := by simp only [Category.assoc]
      _ = _ := by rw [hk, hb]
  obtain ⟨H', hH'⟩ := H.precomp (Over.homMk k rfl : Over.mk (k ≫ commaBase f x d) ⟶ Over.mk (commaBase f x d))
  obtain ⟨l, a, hl, hl₀, hl₁, ha, hag⟩ := exists_geometric_printedCommaLongLift f x d T hbridge
  have hlong : l ≫ pointedSpacesProjection = constantBaseApexPrism s := by
    rw [hl]
    change _ = constantBaseApexPrism (k ≫ (fatConeProbe f x d T).left)
    rw [constantBaseApexPrism_naturality, fatConeProbe_prism]
  obtain ⟨l', a', hl', hl'₀, hl'₁, ha'⟩ := prismTransport_overHomotopicProbes
    leftFibrations_pointedSpacesProjection (r := r) (s := s) H'
      (hH'.trans (congrArg (fst S I ≫ ·) hBase.symm)) m hmp l hlong hl₀ a hl₁
  let R := (lift k (stdSimplex.isTerminalObj₀.from S) ▷ I) ≫ fatJoinCylinderComparison K' V
  have hR : R ≫ w = constantBaseApexPrism r := by
    change _ = constantBaseApexPrism (k ≫ (b ≫ compareOverApex f x d).left)
    rw [constantBaseApexPrism_naturality, strictConeProbe_prism, ← comp_whiskerRight_assoc]
    dsimp only [R]
    have h : k ≫ lift (𝟙 K') (stdSimplex.isTerminalObj₀.from K') =
        lift k (stdSimplex.isTerminalObj₀.from S) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h, Category.assoc]
  let L := pullback.lift l' R (hl'.trans hR.symm)
  have hR₀ : SSet.ι₀ ≫ R = k ≫ j := by
    dsimp only [R]
    rw [SSet.ι₀_comp_assoc, ι₀_fatJoinCylinderComparison, CartesianMonoidalCategory.lift_fst_assoc]
    rfl
  have hR₁ : SSet.ι₁ ≫ R = stdSimplex.isTerminalObj₀.from S ≫ i := by
    dsimp only [R]
    rw [SSet.ι₁_comp_assoc, ι₁_fatJoinCylinderComparison, CartesianMonoidalCategory.lift_snd_assoc]
    rfl
  have hL₀ : SSet.ι₀ ≫ L = v ≫ pullback.fst P' j := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hl'₀, Category.assoc v]
      exact h₀.symm
    · have hComm : pullback.fst P' j ≫ P' = pullback.snd P' j ≫ j := pullback.condition
      change (SSet.ι₀ ≫ L) ≫ P' = (v ≫ pullback.fst P' j) ≫ P'
      rw [Category.assoc, pullback.lift_snd, hR₀, Category.assoc v, hComm, ← Category.assoc v, hk]
  have hL₁ : SSet.ι₁ ≫ L = conePointMap f x d w hv a' ≫ pullback.fst P' i := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hl'₁]
      change a' ≫ apexProjection (imageVertex f x) d =
        (a' ≫ (conePointIso f x d w hv).inv ≫ pullback.fst P' i) ≫ pullback.fst pointedSpacesProjection w
      simp only [Category.assoc]
      exact congrArg (a' ≫ ·) (conePointIso_pointed f x d w hv).symm
    · rw [Category.assoc, pullback.lift_snd, hR₁, Category.assoc, pullback.condition,
        ← Category.assoc]
      exact congrArg (· ≫ i) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨hb, hv, a, ha, hag, ?_⟩
  have hh := map_homotopy (simplicialHomotopyOfCylinder L hL₀ hL₁)
  refine hh.trans ?_
  simp only [conePointMap, Category.assoc, CategoryTheory.Functor.map_comp, ha']
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The strict cone with the prescribed fat comparison passes the original
comma colimit test as soon as the literal identity bridge lifts. -/
theorem isColimit_printedCommaStrict_of_bridge [A.Quasicategory] [B.Quasicategory]
    (T : PrintedCommaTriangle f x d) (hbridge : PrintedCommaIdentityBridgeLift f x)
    (b : Over.mk (commaBase f x d) ⟶ thinOverApex f x d)
    (H : SimplicialHomotopicOver (b ≫ compareOverApex f x d) (fatConeProbe f x d T)) :
    IsColimitDiagram ((simplicialOvercategoryHomEquiv (commaApex f x d) (originalComma f d) b.left).val) := by
  obtain ⟨hb, hv, a, ha, _, ht⟩ := radialComparison_printedCommaStrict_of_bridge f x d T hbridge b H
  exact isColimit_printedComma_of_identity f x d _ hb hv a ha ht

end
end HigherToposTheory.presheaves
