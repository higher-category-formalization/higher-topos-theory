module

public import HigherToposTheory.Chapter3.MarkedMappingOverPoint
public import HigherToposTheory.Chapter3.SharpRightAnodyne
public import HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
public import Mathlib.CategoryTheory.Enriched.Opposite
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.SharpCoherentUnstraightening
import all HigherToposTheory.Chapter3.CoherentPointedSpacesClassifier
import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter3.UniversalRightFibrationFinality
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import LeanFormalizations.Quasicategories.FilteredUniverse
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# The marked evaluation diagram of small quasicategories

The ambient diagram in HTT §3.3.2 has the naturally marked quasicategories
as objects and the sharp marked function complexes as its simplicial Homs.
The evaluation diagram on its opposite assigns each object its naturally
marked value. The indexing quasicategories have universe `u`; their values
and the simplicial nerve are in universe `u + 1`.
-/

public section

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace MarkedSSet

noncomputable section

instance : PreservesFiniteProducts markedCoreFunctor.{u} :=
  have := (sharpCoreAdjunction.{u}).rightAdjoint_preservesLimits
  inferInstance

instance : markedCoreFunctor.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

private abbrev coreInclusion (X : MarkedSSet.{u}) : sharp.obj (markedCore X : SSet.{u}) ⟶ X :=
  (sharpHomEquivMarkedCore _ X).symm (𝟙 _)

private theorem coreInclusion_hom (X : MarkedSSet.{u}) :
    (coreInclusion X).hom = (markedCore X).ι :=
  Category.id_comp _

private theorem core_prod_ι (X Y : MarkedSSet.{u}) :
    Functor.LaxMonoidal.μ markedCoreFunctor X Y ≫ (markedCore (X ⊗ Y)).ι =
      (markedCore X).ι ⊗ₘ (markedCore Y).ι := by
  apply CartesianMonoidalCategory.hom_ext
  · have h := markedCoreMap_ι (fst X Y)
    change markedCoreFunctor.map (fst X Y) ≫ (markedCore X).ι =
      (markedCore (X ⊗ Y)).ι ≫ fst X.obj Y.obj at h
    refine (Category.assoc _ _ _).trans ((congrArg (Functor.LaxMonoidal.μ
      markedCoreFunctor X Y ≫ ·) h.symm).trans ?_)
    rw [Functor.Monoidal.μ_fst_assoc, tensorHom_fst]
  · have h := markedCoreMap_ι (snd X Y)
    change markedCoreFunctor.map (snd X Y) ≫ (markedCore Y).ι =
      (markedCore (X ⊗ Y)).ι ≫ snd X.obj Y.obj at h
    refine (Category.assoc _ _ _).trans ((congrArg (Functor.LaxMonoidal.μ
      markedCoreFunctor X Y ≫ ·) h.symm).trans ?_)
    rw [Functor.Monoidal.μ_snd_assoc, tensorHom_snd]

private theorem core_unit_ι :
    Functor.LaxMonoidal.ε markedCoreFunctor.{u} ≫ (markedCore (𝟙_ MarkedSSet.{u})).ι =
      𝟙 (𝟙_ SSet.{u}) :=
  (isTerminalTensorUnit (C := SSet.{u})).hom_ext _ _

open scoped CategoryTheory.MonoidalClosed

/-- The simplicial enrichment of marked sets by their sharp mapping spaces. -/
abbrev SharpEnrichment := TransportEnrichment markedCoreFunctor.{u} MarkedSSet.{u}

private abbrev sharpHom (X Y : MarkedSSet.{u}) : SSet.{u} :=
  (MarkedSSet.sharpMap X Y : SSet.{u})

private abbrev sharpHomInclusion (X Y : MarkedSSet.{u}) :
    sharpHom X Y ⟶ (ihom X.obj).obj Y.obj :=
  (MarkedSSet.sharpMap X Y).ι ≫ (ihomSubcomplex X Y).ι

private instance (X Y : MarkedSSet.{u}) : Mono (sharpHomInclusion X Y) := by
  unfold sharpHomInclusion
  infer_instance

private def sharpEvaluation (X Y : MarkedSSet.{u}) :
    sharp.obj (sharpHom X Y) ⊗ X ⟶ Y :=
  (β_ _ _).hom ≫ uncurryHom (coreInclusion (ihomObj X Y))

private theorem sharpEvaluation_hom (X Y : MarkedSSet.{u}) :
    (sharpEvaluation X Y).hom = (β_ _ _).hom ≫ uncurry (sharpHomInclusion X Y) := by
  change (β_ (sharp.obj (sharpHom X Y)) X).hom.hom ≫
    uncurry ((coreInclusion (ihomObj X Y)).hom ≫ _) = _
  rw [coreInclusion_hom]
  rfl

private theorem comp_hom_ι (X Y Z : MarkedSSet.{u}) :
    (MonoidalClosed.comp X Y Z).hom ≫ (ihomSubcomplex X Z).ι =
      curry ((MonoidalClosed.compTranspose X Y Z).hom) :=
  rfl

private theorem id_hom_ι (X : MarkedSSet.{u}) :
    (MonoidalClosed.id X).hom ≫ (ihomSubcomplex X X).ι = MonoidalClosed.id X.obj := by
  change (curryHom (ρ_ X).hom).hom ≫ _ = _
  rw [curryHom_hom_ι]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sharpEnrichment_id (X : MarkedSSet.{u}) :
    eId SSet.{u} (show SharpEnrichment from X) ≫ sharpHomInclusion X X =
      MonoidalClosed.id X.obj := by
  change (Functor.LaxMonoidal.ε markedCoreFunctor ≫ markedCoreMap (MonoidalClosed.id X)) ≫
    (markedCore ((ihom X).obj X)).ι ≫ (ihomSubcomplex X X).ι = _
  rw [Category.assoc]
  have h := markedCoreMap_ι_assoc (MonoidalClosed.id X) (ihomSubcomplex X X).ι
  with_unfolding_all rw [h, ← Category.assoc, core_unit_ι, Category.id_comp, id_hom_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem sharpEnrichment_comp (X Y Z : MarkedSSet.{u}) :
    eComp SSet.{u} (show SharpEnrichment from X) (show SharpEnrichment from Y)
      (show SharpEnrichment from Z) ≫ sharpHomInclusion X Z =
      (sharpHomInclusion X Y ⊗ₘ sharpHomInclusion Y Z) ≫ MonoidalClosed.comp X.obj Y.obj Z.obj := by
  change (Functor.LaxMonoidal.μ markedCoreFunctor ((ihom X).obj Y) ((ihom Y).obj Z) ≫
    markedCoreMap (MonoidalClosed.comp X Y Z)) ≫ (markedCore ((ihom X).obj Z)).ι ≫ _ = _
  rw [Category.assoc]
  have h := markedCoreMap_ι_assoc (MonoidalClosed.comp X Y Z) (ihomSubcomplex X Z).ι
  with_unfolding_all rw [h, ← Category.assoc, core_prod_ι]
  let c : (ihomObj X Y).obj ⊗ (ihomObj Y Z).obj ⟶ (ihomObj X Z).obj :=
    (MonoidalClosed.comp X Y Z).hom
  change ((markedCore (ihomObj X Y)).ι ⊗ₘ (markedCore (ihomObj Y Z)).ι) ≫
    c ≫ (ihomSubcomplex X Z).ι = _
  have hc : c ≫ (ihomSubcomplex X Z).ι = curry ((MonoidalClosed.compTranspose X Y Z).hom) :=
    comp_hom_ι X Y Z
  rw [hc]
  apply uncurry_injective
  simp only [MonoidalClosed.comp_eq, MonoidalClosed.compTranspose_eq, uncurry_eq]
  -- The two sides evaluate the same components of a product.
  rfl

private theorem sharpMap_kanComplex (X : MarkedSSet.{u}) (Y : SSet.{u}) [Y.Quasicategory] :
    (MarkedSSet.sharpMap X (naturalOverPoint Y).left : SSet.{u}).KanComplex := by
  let p := stdSimplex.isTerminalObj₀.from Y
  let q := naturalHom p (isCartesianFibration_toPoint Y)
  let G := (ihom X) ⋙ markedCoreFunctor
  have : G.IsRightAdjoint := (sharpCoreAdjunction.comp (ihom.adjunction X)).isRightAdjoint
  have t := (stdSimplex.isTerminalObj₀.isTerminalObj sharp).isTerminalObj G
  have hq := rightFibrations_markedCoreMap
    (rlp_markedAnodyne_ihom_map X (rlp_markedAnodyne_naturalHom (isCartesianFibration_toPoint Y)))
  have hp := (isRightFibration_iff_rightFibrations (G.map q)).2 hq
  apply (rightHornFilling_iff_kanComplex _).1
  intro n j hj a
  let sq : CommSq a (horn (n + 1) j).ι (G.map q) (t.from (Δ[n + 1] : SSet.{u})) :=
    ⟨t.hom_ext _ _⟩
  let : sq.HasLift := (hp n j hj).sq_hasLift sq
  exact ⟨sq.lift, sq.fac_left⟩

end

end MarkedSSet

noncomputable section

/-- The ambient indexing objects are all quasicategories in the input universe. -/
abbrev SmallQuasicategory := {X : SSet.{u} // X.Quasicategory}

private abbrev liftSSet := SSet.uliftFunctor.{u + 1, u}

/-- The naturally marked universe lift of a small quasicategory. -/
abbrev smallQuasicategoryMarkedValue (X : SmallQuasicategory.{u}) : MarkedSSet.{u + 1} :=
  let Y := (SSet.uliftFunctor.{u + 1, u}).obj X.1
  letI : Y.Quasicategory := (quasicategory_ulift_iff X.1).2 X.2
  (MarkedSSet.naturalOverPoint Y).left

instance : EnrichedCategory SSet.{u + 1} SmallQuasicategory.{u} where
  Hom x y := MarkedSSet.sharpMap (smallQuasicategoryMarkedValue x) (smallQuasicategoryMarkedValue y)
  id x := eId SSet.{u + 1} (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue x)
  comp x y z := eComp SSet.{u + 1}
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue x)
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue y)
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue z)
  id_comp x y := e_id_comp SSet.{u + 1}
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue x)
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue y)
  comp_id x y := e_comp_id SSet.{u + 1}
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue x)
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue y)
  assoc w x y z := e_assoc SSet.{u + 1}
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue w)
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue x)
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue y)
    (show MarkedSSet.SharpEnrichment from smallQuasicategoryMarkedValue z)

/-- The opposite simplicial category of small naturally marked quasicategories.
Its Homs are the sharp marked mapping spaces of the lifted objects. -/
abbrev ambientOppositeQuasicategories : SmallSimplicialCategory.{u + 1} :=
  EnrichedCat.of SSet.{u + 1} SmallQuasicategory.{u}ᵒᵖ

/-- The naturally marked value at an object of the opposite ambient category. -/
abbrev ambientMarkedValue (x : ambientOppositeQuasicategories.{u}) : MarkedSSet.{u + 1} :=
  smallQuasicategoryMarkedValue (show SmallQuasicategory.{u}ᵒᵖ from x).unop

/-- The ambient sharp mapping simplicial sets are Kan complexes. -/
instance ambientOppositeQuasicategories_kanComplex (x y : ambientOppositeQuasicategories.{u}) :
    (x ⟶[SSet.{u + 1}] y).KanComplex := by
  let X := (show SmallQuasicategory.{u}ᵒᵖ from x).unop
  let K := liftSSet.obj X.1
  have : K.Quasicategory := (quasicategory_ulift_iff X.1).2 X.2
  exact MarkedSSet.sharpMap_kanComplex (ambientMarkedValue y) K

private abbrev J (x y : ambientOppositeQuasicategories.{u}) :
    (x ⟶[SSet.{u + 1}] y) ⟶ (ihom (ambientMarkedValue y).obj).obj (ambientMarkedValue x).obj :=
  MarkedSSet.sharpHomInclusion (ambientMarkedValue y) (ambientMarkedValue x)

private abbrev eval (x y : ambientOppositeQuasicategories.{u}) :
    (x ⟶[SSet.{u + 1}] y) ⊗ (ambientMarkedValue y).obj ⟶ (ambientMarkedValue x).obj :=
  (MarkedSSet.sharpEvaluation (ambientMarkedValue y) (ambientMarkedValue x)).hom

private theorem eval_eq (x y : ambientOppositeQuasicategories.{u}) :
    eval x y = (β_ _ _).hom ≫ uncurry (J x y) :=
  MarkedSSet.sharpEvaluation_hom _ _

private theorem app_eval {X Y H : SSet.{u}} (m : H ⟶ (ihom X).obj Y)
    (d : SimplexCategoryᵒᵖ) (h : H.obj d) (v : X.obj d) :
    ((β_ H X).hom ≫ uncurry m).app d ⟨h, v⟩ =
      ((ihom.ev X).app Y).app d ⟨v, m.app d h⟩ := by
  rw [uncurry_eq]
  rfl

private theorem eval_id (x : ambientOppositeQuasicategories.{u}) :
    (λ_ (ambientMarkedValue x).obj).inv ≫ eId SSet.{u + 1} x ▷ (ambientMarkedValue x).obj ≫ eval x x = 𝟙 _ := by
  have h : eId SSet.{u + 1} x ≫ J x x = MonoidalClosed.id (ambientMarkedValue x).obj :=
    MarkedSSet.sharpEnrichment_id _
  rw [eval_eq, braiding_naturality_left_assoc, ← uncurry_natural_left, h]
  rw [MonoidalClosed.id_eq, uncurry_curry]
  rfl

set_option maxHeartbeats 650000 in
private theorem evaluation_comp_of_comp {X Y Z H K L : SSet.{u}}
    (f : H ⟶ (ihom Y).obj X) (g : K ⟶ (ihom Z).obj Y) (k : L ⟶ (ihom Z).obj X)
    (c : H ⊗ K ⟶ L)
    (h : c ≫ k = (β_ H K).hom ≫ (g ⊗ₘ f) ≫ MonoidalClosed.comp Z Y X) :
    (α_ H K Z).inv ≫ c ▷ Z ≫ (β_ L Z).hom ≫ uncurry k =
      H ◁ ((β_ K Z).hom ≫ uncurry g) ≫ (β_ H Y).hom ≫ uncurry f := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b, v⟩
  change ((β_ L Z).hom ≫ uncurry k).app d ⟨c.app d ⟨a, b⟩, v⟩ =
    ((β_ H Y).hom ≫ uncurry f).app d ⟨a, ((β_ K Z).hom ≫ uncurry g).app d ⟨b, v⟩⟩
  rw [app_eval, app_eval, app_eval]
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨a, b⟩
  change k.app d (c.app d ⟨a, b⟩) =
    (MonoidalClosed.comp Z Y X).app d ⟨g.app d b, f.app d a⟩ at hc
  rw [hc]
  have he : uncurry (MonoidalClosed.comp Z Y X) = MonoidalClosed.compTranspose Z Y X :=
    uncurry_curry _
  have h₁ := app_eval (MonoidalClosed.comp Z Y X) d ⟨g.app d b, f.app d a⟩ v
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app he d)
    ⟨v, g.app d b, f.app d a⟩
  exact h₁.symm.trans h₂

set_option backward.isDefEq.respectTransparency false in
private theorem eval_comp (x y z : ambientOppositeQuasicategories.{u}) :
    (α_ (x ⟶[SSet.{u + 1}] y) (y ⟶[SSet.{u + 1}] z) (ambientMarkedValue z).obj).inv ≫
      eComp SSet.{u + 1} x y z ▷ (ambientMarkedValue z).obj ≫ eval x z =
    (x ⟶[SSet.{u + 1}] y) ◁ eval y z ≫ eval x y := by
  simp only [eval_eq]
  apply evaluation_comp_of_comp
  exact (Category.assoc _ _ _).trans
    (congrArg ((β_ _ _).hom ≫ ·) (MarkedSSet.sharpEnrichment_comp _ _ _))

/-- The ambient inclusion diagram, with action by marked evaluation on the
entire sharp mapping simplicial set. -/
def ambientMarkedEvaluation : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u} where
  diagram := ⟨SimplicialPresheaf.ofAction (fun x ↦ (ambientMarkedValue x).obj) eval eval_id eval_comp⟩
  marked x := (ambientMarkedValue x).marked
  const_mem x := (ambientMarkedValue x).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq, SimplicialPresheaf.ofAction_action]
    let a := MarkedSSet.sharpEvaluation (ambientMarkedValue y) (ambientMarkedValue x)
    have ha : lift g e ∈ (MarkedSSet.sharp.obj (x ⟶[SSet.{u + 1}] y) ⊗ ambientMarkedValue y).marked := by
      change (lift g e ≫ fst _ _ ∈ Set.univ) ∧ (lift g e ≫ snd _ _ ∈ (ambientMarkedValue y).marked)
      exact ⟨trivial, by rwa [lift_snd]⟩
    exact a.map_mem ha

private abbrev kanImage (x : coherentOppositeSpaces.{u}) :
    ambientOppositeQuasicategories.{u} :=
  let K := (show KanCat.{u}ᵒᵖ from x).unop
  haveI : K.obj.KanComplex := K.property
  op (⟨K.obj, inferInstance⟩ : SmallQuasicategory.{u})

private theorem kanImage_marked (x : coherentOppositeSpaces.{u})
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ambientMarkedValue (kanImage x)).obj) :
    e ∈ (ambientMarkedValue (kanImage x)).marked := by
  let K := (show KanCat.{u}ᵒᵖ from x).unop
  have : K.obj.KanComplex := K.property
  let X := liftSSet.obj K.obj
  let p := stdSimplex.isTerminalObj₀.from X
  have hp : IsRightFibration p := by
    intro n j hj
    constructor
    intro a b sq
    obtain ⟨l, hl⟩ := (rightHornFilling_iff_kanComplex X).2 inferInstance n j hj a
    exact ⟨⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  exact (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp |>.2 e

private theorem isIso_sharpHomInclusion {X Y : MarkedSSet.{u}}
    (h : ∀ e, e ∈ Y.marked) : IsIso (MarkedSSet.sharpHomInclusion X Y) := by
  have h₁ : MarkedSSet.ihomSubcomplex X Y = ⊤ := by
    apply top_unique
    intro n a _
    exact fun _ _ _ ↦ h _
  have h₂ : MarkedSSet.sharpMap X Y = ⊤ := by
    apply top_unique
    intro n a _ θ
    exact fun _ _ _ ↦ h _
  let e₁ := Subcomplex.eqToIso h₁ ≪≫ Subcomplex.topIso _
  let e₂ := Subcomplex.eqToIso h₂ ≪≫ Subcomplex.topIso _
  have he : (e₂ ≪≫ e₁).hom = MarkedSSet.sharpHomInclusion X Y := by
    dsimp only [e₁, e₂]
    simp only [Iso.trans_hom, Subcomplex.eqToIso_hom, Subcomplex.topIso_hom,
      Subcomplex.homOfLE_ι]
  rw [← he]
  infer_instance

private abbrev kanValue (x : coherentOppositeSpaces.{u}) :=
  liftSSet.obj (show KanCat.{u}ᵒᵖ from x).unop.obj

/-- Evaluation on the full enriched Kan Hom, lifted to the universe of spaces. -/
abbrev kanEvaluationAction (x y : coherentOppositeSpaces.{u}) :
    (x ⟶[SSet.{u + 1}] y) ⊗
      (SSet.uliftFunctor.{u + 1, u}).obj (show KanCat.{u}ᵒᵖ from y).unop.obj ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (show KanCat.{u}ᵒᵖ from x).unop.obj :=
  Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} _ _ ≫ SSet.uliftFunctor.{u + 1, u}.map
    ((β_ _ _).hom ≫ (ihom.ev (show KanCat.{u}ᵒᵖ from y).unop.obj).app
      (show KanCat.{u}ᵒᵖ from x).unop.obj)

private abbrev points := coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}
private abbrev valueIso (x : coherentOppositeSpaces.{u}) := coherentPointedRepresentableValueIso x

private theorem kanEvaluation_conjugation (x y : coherentOppositeSpaces.{u}) :
    kanEvaluationAction x y = (x ⟶[SSet.{u + 1}] y) ◁ (valueIso y).inv ≫
      points.presheaf.action x y ≫ (valueIso x).hom := by
  rw [coherentPointedRepresentable_evaluation, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem kanEvaluation_id (x : coherentOppositeSpaces.{u}) :
    (λ_ (kanValue x)).inv ≫ eId SSet.{u + 1} x ▷ kanValue x ≫ kanEvaluationAction x x = 𝟙 _ := by
  rw [kanEvaluation_conjugation, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp, tensorHom_def'_assoc,
    ← leftUnitor_inv_naturality_assoc]
  have h := congrArg (fun f => (valueIso x).inv ≫ f ≫ (valueIso x).hom)
    (points.presheaf.action_id x)
  simpa only [Category.assoc, Category.id_comp, Iso.inv_hom_id] using h

set_option backward.isDefEq.respectTransparency false in
private theorem kanEvaluation_comp (x y z : coherentOppositeSpaces.{u}) :
    (α_ (x ⟶[SSet.{u + 1}] y) (y ⟶[SSet.{u + 1}] z) (kanValue z)).inv ≫
      eComp SSet.{u + 1} x y z ▷ kanValue z ≫ kanEvaluationAction x z =
    (x ⟶[SSet.{u + 1}] y) ◁ kanEvaluationAction y z ≫ kanEvaluationAction x y := by
  rw [kanEvaluation_conjugation x z, kanEvaluation_conjugation y z, kanEvaluation_conjugation x y]
  simp only [whiskerLeft_comp, Category.assoc, ← whiskerLeft_comp_assoc
    (x ⟶[SSet.{u + 1}] y) (valueIso y).hom (valueIso y).inv, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]
  rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
  have h := congrArg (fun f =>
    (x ⟶[SSet.{u + 1}] y) ◁ ((y ⟶[SSet.{u + 1}] z) ◁ (valueIso z).inv) ≫
      f ≫ (valueIso x).hom) (points.presheaf.action_comp x y z)
  simpa only [Category.assoc] using h

private abbrev kanHomToExp (x y : coherentOppositeSpaces.{u}) :
    (x ⟶[SSet.{u + 1}] y) ⟶ (ihom (kanValue y)).obj (kanValue x) :=
  simplicialULiftExpComparison.{u, u + 1} (show KanCat.{u}ᵒᵖ from y).unop.obj
    (show KanCat.{u}ᵒᵖ from x).unop.obj

private def kanHomIso (x y : coherentOppositeSpaces.{u}) :
    (x ⟶[SSet.{u + 1}] y) ≅ (kanImage x ⟶[SSet.{u + 1}] kanImage y) :=
  letI : IsIso (J (kanImage x) (kanImage y)) :=
    isIso_sharpHomInclusion (X := ambientMarkedValue (kanImage y))
      (Y := ambientMarkedValue (kanImage x)) (kanImage_marked x)
  letI : IsIso (kanHomToExp x y) := isIso_simplicialULiftExpComparison.{u, u + 1} (show KanCat.{u}ᵒᵖ from y).unop.obj
    (show KanCat.{u}ᵒᵖ from x).unop.obj
  asIso (kanHomToExp x y) ≪≫ (asIso (J (kanImage x) (kanImage y))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem kanHom_evaluation (x y : coherentOppositeSpaces.{u}) :
    (kanHomIso x y).hom ▷ (ambientMarkedValue (kanImage y)).obj ≫
      eval (kanImage x) (kanImage y) = kanEvaluationAction x y := by
  rw [eval_eq, braiding_naturality_left_assoc, ← uncurry_natural_left]
  have h : (kanHomIso x y).hom ≫ J (kanImage x) (kanImage y) = kanHomToExp x y := by
    unfold kanHomIso
    simp
  rw [h]
  unfold kanHomToExp simplicialULiftExpComparison
  rw [uncurry_curry]
  let F := SSet.uliftFunctor.{u + 1, u}
  have hμ (A B : SSet.{u}) :
      (β_ (F.obj A) (F.obj B)).hom ≫ Functor.LaxMonoidal.μ F B A =
        Functor.LaxMonoidal.μ F A B ≫ F.map (β_ A B).hom := by
    rw [← cancel_mono (Functor.Monoidal.μIso F B A).inv]
    apply CartesianMonoidalCategory.hom_ext <;> simp [← Functor.map_comp]
  let A := (show KanCat.{u}ᵒᵖ from y).unop.obj
  let B := (show KanCat.{u}ᵒᵖ from x).unop.obj
  let H := (ihom A).obj B
  let e := (ihom.ev A).app B
  exact (congrArg (· ≫ F.map e) (hμ H A)).trans
    ((Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.μ F H A ≫ ·)
      (F.map_comp (β_ H A).hom e).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem eval_faithful {x y : ambientOppositeQuasicategories.{u}} {T : SSet.{u + 1}}
    {f g : T ⟶ (x ⟶[SSet.{u + 1}] y)}
    (h : f ▷ (ambientMarkedValue y).obj ≫ eval x y = g ▷ (ambientMarkedValue y).obj ≫ eval x y) : f = g := by
  simp only [eval_eq, braiding_naturality_left_assoc, ← uncurry_natural_left] at h
  exact (cancel_mono (J x y)).1 (uncurry_injective ((cancel_epi (β_ T (ambientMarkedValue y).obj).hom).1 h))

set_option backward.isDefEq.respectTransparency false in
/-- The full simplicial inclusion of the opposites of Kan complexes with their
maximal markings into the ambient marked quasicategories. -/
def markedKanInclusion : coherentOppositeSpaces.{u} ⟶ ambientOppositeQuasicategories.{u} where
  obj := kanImage
  map x y := (kanHomIso x y).hom
  map_id x := by
    apply eval_faithful
    rw [comp_whiskerRight, Category.assoc, kanHom_evaluation]
    apply (cancel_epi (λ_ (kanValue x)).inv).1
    exact (kanEvaluation_id x).trans (eval_id (kanImage x)).symm
  map_comp x y z := by
    apply eval_faithful
    apply (cancel_epi (α_ (x ⟶[SSet.{u + 1}] y) (y ⟶[SSet.{u + 1}] z) (kanValue z)).inv).1
    simp only [comp_whiskerRight, Category.assoc, kanHom_evaluation]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g, v⟩
    let f' := (kanHomIso x y).hom.app d f
    let g' := (kanHomIso y z).hom.app d g
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (kanEvaluation_comp x y z) d)
      ⟨f, g, v⟩
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (eval_comp (kanImage x) (kanImage y) (kanImage z)) d) ⟨f', g', v⟩
    have hf (w : (kanValue y).obj d) := ConcreteCategory.congr_hom
      (NatTrans.congr_app (kanHom_evaluation x y) d) ⟨f, w⟩
    have hg := ConcreteCategory.congr_hom (NatTrans.congr_app (kanHom_evaluation y z) d) ⟨g, v⟩
    exact h₁.trans ((hf _).symm.trans ((congrArg
      (fun w ↦ (eval (kanImage x) (kanImage y)).app d ⟨f', w⟩) hg.symm).trans h₂.symm))

/-- The marked Kan inclusion is injective on indexing objects. -/
theorem markedKanInclusion_obj_injective : Function.Injective markedKanInclusion.{u}.obj := by
  intro x y h
  apply Opposite.unop_injective
  apply ObjectProperty.FullSubcategory.ext
  exact congrArg (fun z : ambientOppositeQuasicategories.{u} ↦
    (show SmallQuasicategory.{u}ᵒᵖ from z).unop.1) h

/-- The full enriched Hom map of the Kan inclusion is an isomorphism. -/
instance isIso_markedKanInclusion_map (x y : coherentOppositeSpaces.{u}) :
    IsIso (markedKanInclusion.map x y) := by
  change IsIso (kanHomIso x y).hom
  infer_instance

set_option maxHeartbeats 760000 in
private theorem restrict_ambientMarkedEvaluation_action (x y : coherentOppositeSpaces.{u}) :
    ((MarkedSimplicialPresheafDiagram.restrict markedKanInclusion).obj
      ambientMarkedEvaluation).diagram.presheaf.action x y = kanEvaluationAction x y := by
  change ((SimplicialPresheafDiagram.restrict markedKanInclusion).obj
    ambientMarkedEvaluation.diagram).presheaf.action x y = _
  have h := SimplicialPresheafDiagram.restrictValueIso_action
    markedKanInclusion ambientMarkedEvaluation.diagram x y
  change _ ≫ 𝟙 _ = (markedKanInclusion.map x y ⊗ₘ 𝟙 _) ≫
    ambientMarkedEvaluation.diagram.presheaf.action (kanImage x) (kanImage y) at h
  have ha : ambientMarkedEvaluation.diagram.presheaf.action (kanImage x) (kanImage y) =
      eval (kanImage x) (kanImage y) :=
    SimplicialPresheaf.ofAction_action (fun x ↦ (ambientMarkedValue x).obj) eval eval_id eval_comp
      (kanImage x) (kanImage y)
  refine (Category.comp_id _).symm.trans (h.trans ?_)
  rw [tensorHom_id]
  exact (congrArg (_ ≫ ·) ha).trans (kanHom_evaluation x y)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the ambient marked diagram agrees with the fully marked
one-point representable by the unit-Hom comparisons on all Kan values. -/
def restrictAmbientMarkedEvaluationIso :
    (MarkedSimplicialPresheafDiagram.restrict markedKanInclusion).obj ambientMarkedEvaluation.{u} ≅
      MarkedSimplicialPresheafDiagram.sharp.obj
        (coherentRepresentableDiagram coherentOppositeSpacesPoint.{u}) := by
  let P := (MarkedSimplicialPresheafDiagram.restrict markedKanInclusion).obj ambientMarkedEvaluation.{u}
  let Q := MarkedSimplicialPresheafDiagram.sharp.obj points.{u}
  let f : P.diagram ⟶ Q.diagram :=
    SimplicialPresheaf.Transformation.ofAction (fun x ↦ by
      change kanValue x ⟶ points.presheaf.value x
      exact (valueIso x).inv) (fun x y ↦ by
      change _ ≫ (valueIso x).inv =
        (x ⟶[SSet.{u + 1}] y) ◁ (valueIso y).inv ≫ points.presheaf.action x y
      rw [restrict_ambientMarkedEvaluation_action, kanEvaluation_conjugation]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])
  let g : Q.diagram ⟶ P.diagram :=
    SimplicialPresheaf.Transformation.ofAction (fun x ↦ by
      change points.presheaf.value x ⟶ kanValue x
      exact (valueIso x).hom) (fun x y ↦ by
      rw [restrict_ambientMarkedEvaluation_action]
      exact coherentPointedRepresentable_evaluation x y)
  have hf (x : coherentOppositeSpaces.{u}) :
      SimplicialPresheafDiagram.component f x = (valueIso x).inv :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  have hg (x : coherentOppositeSpaces.{u}) :
      SimplicialPresheafDiagram.component g x = (valueIso x).hom :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  have h₁ : f ≫ g = 𝟙 _ := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id, hf, hg,
      Iso.inv_hom_id]
  have h₂ : g ≫ f = 𝟙 _ := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id, hf, hg,
      Iso.hom_inv_id]
  exact ⟨⟨f, fun _ _ _ ↦ trivial⟩, ⟨g, fun x _ _ ↦ kanImage_marked x _⟩,
    MarkedSimplicialPresheafDiagram.Hom.ext h₁, MarkedSimplicialPresheafDiagram.Hom.ext h₂⟩

end

end HigherToposTheory
