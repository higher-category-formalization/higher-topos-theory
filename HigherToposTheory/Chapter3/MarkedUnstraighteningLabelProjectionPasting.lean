module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjection
public import HigherToposTheory.Chapter3.MarkedStraighteningBaseChangePasting
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalSourceChangeComposition
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjection
import all HigherToposTheory.Chapter3.MarkedStraighteningBaseChangePasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSourceChangeComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComposition
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnitNaturality
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {T S U : SSet.{u}} {B D E : SmallSimplicialCategory.{u}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)
  (q : S ⟶ U) (j : D ⟶ E) (θ : coherentRealization.obj U ⟶ E)
  (g : coherentRealization.map q ≫ θ = ψ ≫ j)

private abbrev labelPushPastingIso :
    markedPush (p ≫ q) ≅ markedPush p ⋙ markedPush q :=
  eqToIso (markedBasePushforward_comp p q)

private theorem labelPushPastingIso_st (X : MarkedSSetOver T) :
    (coherentMarkedStraighteningFunctor θ).map ((labelPushPastingIso p q).inv.app X) =
      markedStraighteningPushforwardLegCompare p q θ X := by
  let h := congrArg (fun L ↦ L.obj X) (markedBasePushforward_comp p q)
  change (coherentMarkedStraighteningFunctor θ).map (eqToHom h.symm) = _
  rw [eqToHom_map]
  rfl

variable (F : Dg E)

private abbrev nestedLabelLocal :=
  (restrict i).obj ((restrict j).obj F)

private abbrev nestedLabelSource := (coherentMarkedUnstraighteningFunctor φ).obj (nestedLabelLocal i j F)

private def nestedLabelProjection :
    (markedPush (p ≫ q)).obj (nestedLabelSource i φ j F) ⟶ unstraightenedLabelTarget θ F :=
  (labelPushPastingIso p q).hom.app (nestedLabelSource i φ j F) ≫
    (markedPush q).map (unstraighteningLabelProjection p i φ ψ h ((restrict j).obj F)) ≫
      unstraighteningLabelProjection q j ψ θ g F

private theorem nestedLabelProjection_test :
    unstraighteningLabelProjectionTest (p ≫ q) (i ≫ j) φ θ
      (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g) F (nestedLabelSource i φ j F)
      (nestedLabelProjection p i φ ψ h q j θ g F) =
      (coherentMarkedStraighteningAdjunction φ).counit.app (nestedLabelLocal i j F) ≫
        (markedRestrictionCompositionIso j i).inv.app F := by
  let X := nestedLabelSource i φ j F
  let Y := unstraightenedLabelSource j ψ F
  let V := coherentMarkedStraighteningFunctor θ
  let W := coherentMarkedStraighteningFunctor ψ
  let L := markedPush p
  let N := markedPush q
  let δ := (labelPushPastingIso p q).app X
  let K := restrict (i ≫ j)
  let I := restrict i
  let J := restrict j
  let e := (markedRestrictionCompositionIso j i).inv
  let v := unstraighteningLabelProjection p i φ ψ h (J.obj F)
  let w := unstraighteningLabelProjection q j ψ θ g F
  let c := (coherentMarkedStraighteningAdjunction θ).counit.app F
  let d := (coherentMarkedStraighteningAdjunction ψ).counit.app (J.obj F)
  let a := markedBaseChangeUnit p i φ ψ h X
  let b := markedBaseChangeUnit q j ψ θ g (L.obj X)
  let b' := markedBaseChangeUnit q j ψ θ g Y
  have hδ : V.map δ.inv ≫ V.map δ.hom = 𝟙 _ :=
    (V.map_comp _ _).symm.trans ((congrArg V.map δ.inv_hom_id).trans (V.map_id _))
  have hn := e.naturality (V.map (N.map v) ≫ V.map w ≫ c)
  change I.map (J.map (V.map (N.map v) ≫ V.map w ≫ c)) ≫ e.app F =
    e.app (V.obj (N.obj (L.obj X))) ≫ K.map (V.map (N.map v) ≫ V.map w ≫ c) at hn
  have hb : b ≫ J.map (V.map (N.map v)) = W.map v ≫ b' :=
    (markedBaseChangeUnit_natural q j ψ θ g v).symm
  have hq : b' ≫ J.map (V.map w ≫ c) = d :=
    unstraighteningLabelProjectionTest_projection q j ψ θ g F
  have hp : a ≫ I.map (W.map v ≫ d) = (coherentMarkedStraighteningAdjunction φ).counit.app (nestedLabelLocal i j F) :=
    unstraighteningLabelProjectionTest_projection p i φ ψ h (J.obj F)
  have ht := markedBaseChangeUnit_paste p i φ ψ h q j θ g X
  rw [← labelPushPastingIso_st p q θ X] at ht
  unfold unstraighteningLabelProjectionTest nestedLabelProjection
  rw [← ht]
  change (a ≫ I.map b ≫ e.app _ ≫ K.map (V.map δ.inv)) ≫
      K.map (V.map (δ.hom ≫ N.map v ≫ w) ≫ c) = _
  rw [V.map_comp, V.map_comp]
  simp only [Category.assoc]
  rw [← K.map_comp, ← Category.assoc (V.map δ.inv), hδ, Category.id_comp, ← hn]
  rw [← Category.assoc (I.map b), ← I.map_comp, J.map_comp, ← Category.assoc b, hb,
    Category.assoc (W.map v), hq]
  exact (Category.assoc a _ _).symm.trans (congrArg (· ≫ e.app F) hp)

/-- The actual original right projections paste over the composite
label morphism. This is the right mate of the checked left unit pasting. -/
private theorem unstraighteningLabelProjection_paste :
    unstraighteningLabelProjection (p ≫ q) (i ≫ j) φ θ
      (originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g) F =
      (markedPush (p ≫ q)).map ((coherentMarkedUnstraighteningFunctor φ).map
        ((markedRestrictionCompositionIso j i).hom.app F)) ≫ nestedLabelProjection p i φ ψ h q j θ g F := by
  let X := unstraightenedLabelSource (i ≫ j) φ F
  let X' := nestedLabelSource i φ j F
  let e := (markedRestrictionCompositionIso j i).app F
  let U := coherentMarkedUnstraighteningFunctor φ
  let T := coherentMarkedStraighteningFunctor φ
  let N := markedPush (p ≫ q)
  let f : X ⟶ X' := U.map e.hom
  let v := nestedLabelProjection p i φ ψ h q j θ g F
  let hg := originalBaseChangeConeMap_comp_label p i φ ψ h q j θ g
  let M := unstraighteningLabelProjectionTest (p ≫ q) (i ≫ j) φ θ hg F
  apply unstraighteningLabelProjectionTest_injective (p ≫ q) (i ≫ j) φ θ hg F X
  rw [unstraighteningLabelProjectionTest_projection]
  have hn := markedBaseChangeUnit_natural (p ≫ q) (i ≫ j) φ θ hg f
  let τ := markedBaseChangeUnit (p ≫ q) (i ≫ j) φ θ hg
  let R := restrict (i ≫ j)
  let V := coherentMarkedStraighteningFunctor θ
  let c := (coherentMarkedStraighteningAdjunction θ).counit.app F
  have ht : M X (N.map f ≫ v) = T.map f ≫ M X' v := by
    change τ X ≫ R.map (V.map (N.map f ≫ v) ≫ c) =
      T.map f ≫ τ X' ≫ R.map (V.map v ≫ c)
    rw [V.map_comp, Category.assoc, R.map_comp, ← Category.assoc, ← hn, Category.assoc]
  change _ = M X (N.map f ≫ v)
  rw [ht]
  change _ = T.map f ≫ unstraighteningLabelProjectionTest (p ≫ q) (i ≫ j) φ θ hg F
    (nestedLabelSource i φ j F) (nestedLabelProjection p i φ ψ h q j θ g F)
  rw [nestedLabelProjection_test]
  have hε := (coherentMarkedStraighteningAdjunction φ).counit.naturality e.hom
  change T.map f ≫ (coherentMarkedStraighteningAdjunction φ).counit.app (nestedLabelLocal i j F) =
    (coherentMarkedStraighteningAdjunction φ).counit.app ((restrict (i ≫ j)).obj F) ≫ e.hom at hε
  rw [← Category.assoc, hε, Category.assoc]
  change _ = (coherentMarkedStraighteningAdjunction φ).counit.app _ ≫ e.hom ≫ e.inv
  rw [e.hom_inv_id]
  exact (Category.comp_id _).symm

private abbrev restrictionLabelPastingIso {k : B ⟶ E} (e : k = i ≫ j) :
    restrict k ≅ restrict j ⋙ restrict i :=
  eqToIso (congrArg restrict e) ≪≫ markedRestrictionCompositionIso j i

private theorem unstraighteningLabelProjection_paste_of_eq
    {k : B ⟶ E} (e : k = i ≫ j) (hk : coherentRealization.map (p ≫ q) ≫ θ = φ ≫ k) :
    unstraighteningLabelProjection (p ≫ q) k φ θ hk F =
      (markedPush (p ≫ q)).map ((coherentMarkedUnstraighteningFunctor φ).map
        ((restrictionLabelPastingIso i j e).hom.app F)) ≫ nestedLabelProjection p i φ ψ h q j θ g F := by
  subst k
  let v := (markedRestrictionCompositionIso j i).hom.app F
  have hv : (restrictionLabelPastingIso i j rfl).hom.app F = v :=
    Category.id_comp v
  rw [hv]
  exact unstraighteningLabelProjection_paste p i φ ψ h q j θ g F

end
end HigherToposTheory
