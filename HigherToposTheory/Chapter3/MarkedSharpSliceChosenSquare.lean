module

public import HigherToposTheory.Chapter3.MarkedSharpSlicePullbackChoice
public import HigherToposTheory.Chapter3.MarkedSharpSliceCovariantRestriction
public import HigherToposTheory.Chapter3.MarkedSliceSharpAttachment
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentSquareInvariance
public import HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherToposTheory.Chapter3.MarkedSharpSlicePullbackChoice
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A chosen actual marked pullback over a map of simplicial bases. -/
structure ChosenSlicePullback {S T : SSet.{u}} (X : MarkedSSetOver S) (g : T ⟶ S) where
  obj : MarkedSSetOver T
  projection : obj.left ⟶ X.left
  isPullback : IsPullback projection obj.hom X.hom (sharp.map g)

/-- Restriction of one chosen pullback to another, with its exact
composite total-space projection. -/
structure ChosenSlicePullback.Edge {A T S : SSet.{u}} {X : MarkedSSetOver S}
    {a : A ⟶ S} {g : T ⟶ S} (i : A ⟶ T) (L : ChosenSlicePullback X a)
    (R : ChosenSlicePullback X g) where
  map : L.obj.left ⟶ R.obj.left
  isPullback : IsPullback map L.obj.hom R.obj.hom (sharp.map i)
  projection_comp : map ≫ R.projection = L.projection

private theorem chosenPullbackEdge_cmp {A T S : SSet.{u}} {a : A ⟶ S} {g : T ⟶ S}
    (X : MarkedSSetOver S) (i : A ⟶ T) (hi : i ≫ g = a)
    {L : ChosenSlicePullback X a} {R : ChosenSlicePullback X g} (d : ChosenSlicePullback.Edge i L R) :
    (chosenPullbackComparison X L.isPullback).hom.left ≫ sharpMappingPullbackTo X g i hi =
      d.map ≫ (chosenPullbackComparison X R.isPullback).hom.left := by
  let eL := chosenPullbackComparison X L.isPullback
  let eR := chosenPullbackComparison X R.isPullback
  let v := sharpMappingPullbackTo X g i hi
  apply (sharpMappingPullback_isPullback X g).hom_ext
  · have hv : v ≫ sharpMappingPullbackToOriginal X g = sharpMappingPullbackToOriginal X a :=
      pullback.lift_snd _ _ _
    simp only [Category.assoc]
    rw [hv, chosenPullbackComparison_proj, chosenPullbackComparison_proj, d.projection_comp]
  · have hv := (sharpMappingPullbackTo_isPullback X g i hi).w
    simp only [Category.assoc]
    rw [hv, ← Category.assoc, Over.w, Over.w, d.isPullback.w]

private theorem chosenPullbackEdge_inv_cmp {A T S : SSet.{u}} {a : A ⟶ S} {g : T ⟶ S}
    (X : MarkedSSetOver S) (i : A ⟶ T) (hi : i ≫ g = a)
    {L : ChosenSlicePullback X a} {R : ChosenSlicePullback X g} (d : ChosenSlicePullback.Edge i L R) :
    (chosenPullbackComparison X L.isPullback).inv.left ≫ d.map =
      sharpMappingPullbackTo X g i hi ≫ (chosenPullbackComparison X R.isPullback).inv.left := by
  let eL := chosenPullbackComparison X L.isPullback
  let eR := chosenPullbackComparison X R.isPullback
  let v := sharpMappingPullbackTo X g i hi
  have h := chosenPullbackEdge_cmp X i hi d
  let : IsIso eR.hom.left := (Over.forget (sharp.obj T)).map_isIso eR.hom
  have hL : eL.inv.left ≫ eL.hom.left = 𝟙 _ :=
    congrArg (fun f : sharpMappingPullback X a ⟶ sharpMappingPullback X a ↦ f.left) eL.inv_hom_id
  have hR : eR.inv.left ≫ eR.hom.left = 𝟙 _ :=
    congrArg (fun f : sharpMappingPullback X g ⟶ sharpMappingPullback X g ↦ f.left) eR.inv_hom_id
  apply (cancel_mono eR.hom.left).1
  change (eL.inv.left ≫ d.map) ≫ eR.hom.left = (v ≫ eR.inv.left) ≫ eR.hom.left
  rw [Category.assoc, ← h, ← Category.assoc, hL, Category.id_comp, Category.assoc, hR, Category.comp_id]

private theorem chosenPullbackEdge_sharpNaturality {A T S : SSet.{u}} {a : A ⟶ S} {g : T ⟶ S}
    (X Y : MarkedSSetOver S) (i : A ⟶ T) (hi : i ≫ g = a)
    {XL : ChosenSlicePullback X a} {XR : ChosenSlicePullback X g}
    {YL : ChosenSlicePullback Y a} {YR : ChosenSlicePullback Y g}
    (dX : ChosenSlicePullback.Edge i XL XR) (dY : ChosenSlicePullback.Edge i YL YR) :
    sharpMapOverBaseRestrictionTo X Y g i hi ≫ (sharpMapOverChosenPullbackIso X Y XL.isPullback YL.isPullback).hom =
      (sharpMapOverChosenPullbackIso X Y XR.isPullback YR.isPullback).hom ≫
        sharpMapOverRestriction dX.isPullback dY.isPullback := by
  let e₁ := chosenPullbackComparison X XL.isPullback
  let e₂ := chosenPullbackComparison X XR.isPullback
  let e₃ := chosenPullbackComparison Y YL.isPullback
  let e₄ := chosenPullbackComparison Y YR.isPullback
  let hX := sharpMappingPullbackTo_isPullback X g i hi
  let hY := sharpMappingPullbackTo_isPullback Y g i hi
  have hp := sharpMapOverRestriction_precomp hX dX.isPullback hY
    e₂.hom e₁.hom (chosenPullbackEdge_cmp X i hi dX)
  have hq := sharpMapOverRestriction_postcomp dX.isPullback hY dY.isPullback
    e₄.inv e₃.inv (chosenPullbackEdge_inv_cmp Y i hi dY)
  change sharpMapOverRestriction hX hY ≫
      (sharpMapOverPrecomp e₁.hom _ ≫ sharpMapOverPostcomp _ e₃.inv) =
    (sharpMapOverPrecomp e₂.hom _ ≫ sharpMapOverPostcomp _ e₄.inv) ≫
      sharpMapOverRestriction dX.isPullback dY.isPullback
  rw [← Category.assoc, hp, Category.assoc, hq, ← Category.assoc]

/-- With any coherent choice of actual marked pullbacks, the sharp
slice mapping square over an attachment is homotopy Cartesian. -/
theorem isHomotopyCartesian_sharpMapOverChosenRestriction
    {A B T S : SSet.{u}} {i : A ⟶ T} {j : A ⟶ B} {l : T ⟶ S} {r : B ⟶ S}
    (s : IsPushout i j l r) [Mono i] (X Y : MarkedSSetOver S) (hY : markedAnodyne.rlp Y.hom)
    (XA : ChosenSlicePullback X (i ≫ l)) (YA : ChosenSlicePullback Y (i ≫ l))
    (XT : ChosenSlicePullback X l) (YT : ChosenSlicePullback Y l)
    (XB : ChosenSlicePullback X r) (YB : ChosenSlicePullback Y r)
    (fX : ChosenSlicePullback.Edge i XA XT) (fY : ChosenSlicePullback.Edge i YA YT)
    (gX : ChosenSlicePullback.Edge j XA XB) (gY : ChosenSlicePullback.Edge j YA YB) :
    IsHomotopyCartesian (sharpMapOverRestriction XT.isPullback YT.isPullback)
      (sharpMapOverRestriction XB.isPullback YB.isPullback)
      (sharpMapOverRestriction fX.isPullback fY.isPullback) (sharpMapOverRestriction gX.isPullback gY.isPullback) := by
  let eA := sharpMapOverChosenPullbackIso X Y XA.isPullback YA.isPullback
  let eT := sharpMapOverChosenPullbackIso X Y XT.isPullback YT.isPullback
  let eB := sharpMapOverChosenPullbackIso X Y XB.isPullback YB.isPullback
  let f := sharpMapOverBaseRestriction X Y l
  let g := sharpMapOverBaseRestriction X Y r
  let fl := sharpMapOverBaseRestrictionTo X Y l i rfl
  let gl := sharpMapOverBaseRestrictionTo X Y r j s.w.symm
  let f' := sharpMapOverRestriction XT.isPullback YT.isPullback
  let g' := sharpMapOverRestriction XB.isPullback YB.isPullback
  let fl' := sharpMapOverRestriction fX.isPullback fY.isPullback
  let gl' := sharpMapOverRestriction gX.isPullback gY.isPullback
  have hcart : IsHomotopyCartesian f g fl gl := isHomotopyCartesian_sharpMapOverBaseRestriction X Y hY s
  have hT₀ : f' = f ≫ eT.hom := sharpMapOverRestriction_eq_chosenPullbackIso X Y XT.isPullback YT.isPullback
  have hB₀ : g' = g ≫ eB.hom := sharpMapOverRestriction_eq_chosenPullbackIso X Y XB.isPullback YB.isPullback
  have hT₁ : fl ≫ eA.hom = eT.hom ≫ fl' := chosenPullbackEdge_sharpNaturality X Y i rfl fX fY
  have hB₁ : gl ≫ eA.hom = eB.hom ≫ gl' := chosenPullbackEdge_sharpNaturality X Y j s.w.symm gX gY
  have hs : CommSq f' g' fl' gl' := ⟨by
    rw [hT₀, hB₀, Category.assoc, Category.assoc, ← hT₁, ← hB₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ eA.hom) hcart.w⟩
  let : (sharpMapOver X Y : SSet.{u}).KanComplex := (isGreatest_kanSubcomplex_sharpMapOver X hY).1
  let : (sharpMapOver (sharpMappingPullback X l) (sharpMappingPullback Y l) : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ (markedAnodyne.rlp.of_isPullback
      (sharpMappingPullback_isPullback Y l) hY)).1
  let : (sharpMapOver (sharpMappingPullback X r) (sharpMappingPullback Y r) : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ (markedAnodyne.rlp.of_isPullback
      (sharpMappingPullback_isPullback Y r) hY)).1
  let : (sharpMapOver (sharpMappingPullback X (i ≫ l)) (sharpMappingPullback Y (i ≫ l)) : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ (markedAnodyne.rlp.of_isPullback
      (sharpMappingPullback_isPullback Y (i ≫ l)) hY)).1
  let : (sharpMapOver XT.obj YT.obj : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ (markedAnodyne.rlp.of_isPullback YT.isPullback hY)).1
  let : (sharpMapOver XB.obj YB.obj : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ (markedAnodyne.rlp.of_isPullback YB.isPullback hY)).1
  let : (sharpMapOver XA.obj YA.obj : SSet.{u}).KanComplex :=
    (isGreatest_kanSubcomplex_sharpMapOver _ (markedAnodyne.rlp.of_isPullback YA.isPullback hY)).1
  have h₁ : f ≫ eT.hom = 𝟙 _ ≫ f' := hT₀.symm.trans (Category.id_comp _).symm
  have h₂ : g ≫ eB.hom = 𝟙 _ ≫ g' := hB₀.symm.trans (Category.id_comp _).symm
  apply (isHomotopyCartesian_iff_of_geometricSquare hcart.toCommSq hs (𝟙 _) eT.hom eB.hom eA.hom
    h₁ h₂ hT₁.symm hB₁.symm _ _ _ _).1 hcart
  all_goals
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse (hasSimplicialHomotopyInverse_of_isIso _)

end
end HigherToposTheory.MarkedSSet
