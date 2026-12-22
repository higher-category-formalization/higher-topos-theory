module

public import HigherToposTheory.Chapter5.IndObjectsCharacterization
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CoherentCovariantEmbedding
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalentVertices
import all HigherToposTheory.Chapter4.PointwiseKanExtensionDegenerateLink
import all HigherToposTheory.Chapter4.RelativeColimitCocartesianHomotopy
import HigherToposTheory.Chapter2.CartesianFiberSequences
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageMappingSpan
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter2.RepresentableCoherentUnstraightening
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import all HigherToposTheory.Chapter2.TopologicalNerveCounit
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import LeanFormalizations.Quasicategories.EnrichedJoinExtension
import HigherToposTheory.Chapter4.CoherentNerveEdgeInvertibility
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import Mathlib.Logic.Small.Set

/-!
# The classifier of the original Yoneda density slice

The comparison for [HTT Corollary 5.3.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=422)
uses a single coherent correspondence with an apex for the given presheaf.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension (zeroFiberInclusion)
open HigherToposTheory.IntervalCorrespondence (intervalEdge intervalFace oppositePrismIso
  oppositePrismIso_face oppositePrismIso_edge)
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u v

namespace HigherToposTheory.IndDensityClassifierComparison

noncomputable section

private abbrev Lift := SSet.uliftFunctor.{u + 1, u}
private abbrev Nerve := simplicialNerveFunctor.{u}
private abbrev Real := coherentRealization.{u}
private abbrev Opp := NativeCoherentOpposite.O

section Restriction

variable {D E : SmallSimplicialCategory.{u}} (j : D ⟶ E) (x : D)
  (hd : ∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex)
  (he : ∀ a b : E, (a ⟶[SSet.{u}] b).KanComplex)

private abbrev liftedNerve {A B : SmallSimplicialCategory.{u}} (g : A ⟶ B) :=
  Lift.map (Nerve.map g)

private abbrev restriction {A B : SmallSimplicialCategory.{u}} (g : A ⟶ B) :=
  (pre (liftedNerve g)).app spaces.{u}

private theorem restriction_comp {A B C : SmallSimplicialCategory.{u}} (g : A ⟶ B) (h : B ⟶ C) :
    restriction (g ≫ h) = restriction h ≫ restriction g := by
  simp only [restriction, liftedNerve, Functor.map_comp, pre_map, NatTrans.comp_app]

set_option backward.isDefEq.respectTransparency false in
private def collageRestriction :
    simplicialCollage (pointLabel x) ⟶ simplicialCollage (pointLabel (j.obj x)) :=
  SimplicialEnrichedCollage.desc (pointLabel x)
    (collageSource (pointLabel (j.obj x)))
    (j ≫ collageTarget (pointLabel (j.obj x)))
    (by
      refine ⟨fun a ↦ SimplicialEnrichedCollage.mixedEdge (pointLabel (j.obj x)) a, ?_⟩
      intro a b
      let K := pointLabel (j.obj x)
      let z := SimplicialEnrichedCollage.target K (j.obj x)
      let a' := SimplicialEnrichedCollage.source K a
      let b' := SimplicialEnrichedCollage.source K b
      have hm : (pointLabel x).map a b ≫ j.map x x = K.map a b := by
        change (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x) ≫ j.map x x = _
        rw [Category.assoc, j.map_id]
        rfl
      change _ ≫ ((𝟙 _) ⊗ₘ SimplicialEnrichedCollage.mixedEdge K b) ≫
          eComp SSet.{u} a' b' z =
        (SimplicialEnrichedCollage.mixedEdge K a ⊗ₘ ((pointLabel x).map a b ≫
          (j.map x x ≫ 𝟙 _))) ≫ eComp SSet.{u} a' z z
      rw [Category.comp_id, hm]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨⟩, f⟩
      change (eComp SSet.{u} (j.obj x) (j.obj x) (j.obj x)).app d
          ⟨(K.map a b).app d f, (eId SSet.{u} (j.obj x)).app d PUnit.unit⟩ =
        (eComp SSet.{u} (j.obj x) (j.obj x) (j.obj x)).app d
          ⟨(eId SSet.{u} (j.obj x)).app d PUnit.unit, (K.map a b).app d f⟩
      exact (cmp_id ((K.map a b).app d f)).trans (id_cmp ((K.map a b).app d f)).symm)


private theorem collageRestriction_source :
    collageSource (pointLabel x) ≫ collageRestriction j x = collageSource (pointLabel (j.obj x)) :=
  SimplicialEnrichedCollage.sourceInclusion_comp_desc _ _ _ _

private theorem collageRestriction_target :
    collageTarget (pointLabel x) ≫ collageRestriction j x = j ≫ collageTarget (pointLabel (j.obj x)) :=
  SimplicialEnrichedCollage.targetInclusion_comp_desc _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem collageRestriction_mixed (a : S₀.{u}) (y : D) :
    (collageRestriction j x).map (.inl a) (.inr y) = j.map x y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  change (eComp SSet.{u} (j.obj x) (j.obj x) (j.obj y)).app d
      ⟨(eId SSet.{u} (j.obj x)).app d PUnit.unit, (j.map x y ≫ 𝟙 _).app d v⟩ =
    (j.map x y).app d v
  rw [Category.comp_id]
  exact id_cmp ((j.map x y).app d v)

set_option backward.isDefEq.respectTransparency false in
private theorem collageRestriction_retraction :
    collageRestriction j x ≫ collageRetraction (pointLabel (j.obj x)) =
      collageRetraction (pointLabel x) ≫ j := by
  refine EnrichedFunctor.ext SSet.{u} (fun a ↦ by cases a <;> rfl) ?_
  intro a b
  cases a <;> cases b
  all_goals
    change (_ ≫ _) ≫ eqToHom _ = _
    rw [eqToHom_refl, Category.comp_id]
  case inl.inl a b =>
    change 𝟙 _ ≫ (pointLabel (j.obj x)).map a b = (pointLabel x).map a b ≫ j.map x x
    rw [Category.id_comp]
    change _ = (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u} x) ≫ j.map x x
    rw [Category.assoc, j.map_id]
    rfl
  case inr.inl a b =>
    exact SimplicialEnrichedCollage.emptyIsInitial.hom_ext _ _
  case inr.inr a b =>
    change (j.map a b ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ j.map a b
    rw [Category.comp_id, Category.comp_id, Category.id_comp]
  case inl.inr a b =>
    have h (B : SmallSimplicialCategory.{u}) (c d : B) (a : S₀.{u}) :
        (collageRetraction (pointLabel c)).map (.inl a) (.inr d) = 𝟙 _ := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro v
      change (eComp SSet.{u} c c d).app n ⟨(eId SSet.{u} c).app n PUnit.unit, v⟩ = v
      exact id_cmp v
    change (collageRestriction j x).map (.inl a) (.inr b) ≫
      (collageRetraction (pointLabel (j.obj x))).map (.inl a) (.inr (j.obj b)) =
      (collageRetraction (pointLabel x)).map (.inl a) (.inr b) ≫ j.map x b
    rw [collageRestriction_mixed, h, h]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem collageRestriction_vertex :
    (liftedNerve (collageRestriction j x)).app (op ⦋0⦌) (collageSourceVertex x) =
      collageSourceVertex (j.obj x) := by
  change (liftedNerve (collageRestriction j x)).app (op ⦋0⦌)
      (yonedaEquiv ((liftedCollageZeroIso x).hom ≫ zeroFiberInclusion _)) =
    yonedaEquiv ((liftedCollageZeroIso (j.obj x)).hom ≫ zeroFiberInclusion _)
  rw [← yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  rw [liftedCollageZeroIso_inclusion, liftedCollageZeroIso_inclusion]
  simp only [Category.assoc, liftedNerve, ← Functor.map_comp, collageRestriction_source]

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_rightMap_restriction (G : Lift.obj (Nerve.obj E) ⟶ spaces.{u})
    (hcover : liftedNerve (collageRestriction j x) ≫ liftedCollageCover (j.obj x) he =
      liftedCollageCover x hd) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap (restriction j)
      (functionSpaceVertexEquiv _ _ (liftedSimplicialNerveMap (covariantHomLabel (j.obj x) he)))
      (functionSpaceVertexEquiv _ _ G)) := by
  let k := restriction (collageRestriction j x)
  let iD := restriction (collageTarget (pointLabel x))
  let iE := restriction (collageTarget (pointLabel (j.obj x)))
  let t := collageRetraction (pointLabel (j.obj x))
  let c := f (j.obj x) he
  let d := g (j.obj x) G
  let G' := liftedNerve j ≫ G
  have hc : k.app (op ⦋0⦌) c = f x hd := by
    rw [functionSpaceVertexEquiv_pre, hcover]
  have hd' : k.app (op ⦋0⦌) d = g x G' := by
    rw [functionSpaceVertexEquiv_pre]
    apply congrArg (functionSpaceVertexEquiv _ _)
    change liftedNerve (collageRestriction j x) ≫ liftedNerve t ≫ G =
      liftedNerve (collageRetraction (pointLabel x)) ≫ liftedNerve j ≫ G
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, ← Functor.map_comp,
      collageRestriction_retraction]
  have hE : simplicialGeometricWeakEquivalences (rightMappingSpaceMap iE c d) :=
    geometric_collageRightMapping_old (j.obj x) he G
  have hk : simplicialGeometricWeakEquivalences (rightMappingSpaceMap k c d) := by
    let e := evalAtVertex (collageSourceVertex x) spaces.{u}
    have heD : simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap e (k.app (op ⦋0⦌) c) (k.app (op ⦋0⦌) d)) := by
      rw [hc, hd']
      exact geometric_collageRightMapping_point x hd G'
    apply simplicialGeometricWeakEquivalences.of_postcomp _ _ heD
    rw [← rightMappingMap_comp]
    have heq : k ≫ e = evalAtVertex (collageSourceVertex (j.obj x)) spaces.{u} := by
      rw [ParametrizedFatOvercategory.pre_eval, collageRestriction_vertex]
    exact (congrArg (fun z ↦ simplicialGeometricWeakEquivalences (rightMappingSpaceMap z c d))
      heq).mpr (geometric_collageRightMapping_point (j.obj x) he G)
  have hD : simplicialGeometricWeakEquivalences (rightMappingSpaceMap iD
      (k.app (op ⦋0⦌) c) (k.app (op ⦋0⦌) d)) := by
    rw [hc, hd']
    exact geometric_collageRightMapping_old x hd G'
  have h := simplicialGeometricWeakEquivalences.comp_mem _ _ hk hD
  have hi : k ≫ iD = iE ≫ restriction j := by
    rw [← restriction_comp, collageRestriction_target, restriction_comp]
  have H := (congrArg (fun z ↦ simplicialGeometricWeakEquivalences (rightMappingSpaceMap z c d)) hi).mp
    (by simpa only [rightMappingMap_comp] using h)
  rw [rightMappingMap_comp] at H
  have H := simplicialGeometricWeakEquivalences.of_precomp _ _ hE H
  have hcE : iE.app (op ⦋0⦌) c =
      functionSpaceVertexEquiv _ _ (liftedSimplicialNerveMap (covariantHomLabel (j.obj x) he)) := by
    rw [functionSpaceVertexEquiv_pre]
    apply congrArg (functionSpaceVertexEquiv _ _)
    change liftedSimplicialNerveMap ((collageTarget (pointLabel (j.obj x))).comp SSet.{u}
      (covariantHomCollageLabel (j.obj x) he)) = _
    rw [covariantHomCollageLabel_target]
  have hdE : iE.app (op ⦋0⦌) d = functionSpaceVertexEquiv _ _ G := by
    rw [functionSpaceVertexEquiv_pre]
    apply congrArg (functionSpaceVertexEquiv _ _)
    change liftedNerve (collageTarget (pointLabel (j.obj x))) ≫ liftedNerve t ≫ G = G
    rw [← Functor.map_comp_assoc, ← Functor.map_comp, collageTarget_comp_retraction,
      Nerve.map_id, Lift.map_id, Category.id_comp]
  exact (congrArg₂ (fun a b ↦ simplicialGeometricWeakEquivalences
    (rightMappingSpaceMap (restriction j) a b)) hcE hdE).mp H


end Restriction

section SmallLabel

open SimplicialThickening

variable {X : SSet.{u}} (b : (SSet.uliftFunctor.{u + 1, u}).obj X ⟶ CategoryTheory.SimplicialNerve (KanCat.{u}ᵒᵖ))

private def diagramObject (x : X _⦋0⦌) : KanCat.{u}ᵒᵖ :=
  (HigherToposTheory.simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)) (b.app (op ⦋0⦌) (ULift.up x))

private abbrev LabelObjects := Shrink.{u} (Set.range (diagramObject b))

private abbrev labelObject (x : LabelObjects b) : KanCat.{u}ᵒᵖ :=
  ((equivShrink (Set.range (diagramObject b))).symm x).val

private instance : EnrichedCategory SSet.{u} (LabelObjects b) where
  Hom x y := labelObject b x ⟶[SSet.{u}] labelObject b y
  id x := eId SSet.{u} (labelObject b x)
  comp x y z := eComp SSet.{u} (labelObject b x) (labelObject b y) (labelObject b z)
  id_comp x y := e_id_comp SSet.{u} (labelObject b x) (labelObject b y)
  comp_id x y := e_comp_id SSet.{u} (labelObject b x) (labelObject b y)
  assoc w x y z := e_assoc SSet.{u} (labelObject b w) (labelObject b x)
    (labelObject b y) (labelObject b z)

private abbrev labelCategory := EnrichedCat.of SSet.{u} (LabelObjects b)

set_option backward.isDefEq.respectTransparency false in
private def labelInclusion : EnrichedFunctor SSet.{u} (labelCategory b) (KanCat.{u}ᵒᵖ) where
  obj := labelObject b
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} (labelObject b x) (labelObject b y) (labelObject b z) ≫ 𝟙 _ = _
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]

private def simplexVertex {d : SimplexCategory} (i : cosimplicialThickening.{u}.obj d) :
    ⦋0⦌ ⟶ d :=
  SimplexCategory.const _ _ i.as.down

private theorem labelAtVertex {d : SimplexCategoryᵒᵖ} (s : X.obj d)
    (i : cosimplicialThickening.{u}.obj d.unop) :
    (b.app d (ULift.up s)).obj i = diagramObject b (X.map (simplexVertex i).op s) := by
  let g := simplexVertex i
  have h := ConcreteCategory.congr_hom (b.naturality g.op)
    (show ((SSet.uliftFunctor.{u + 1,u}).obj X).obj (op d.unop) from ULift.up s)
  change b.app (op ⦋0⦌) (ULift.up (X.map g.op s)) =
    (cosimplicialThickening.map g).comp SSet.{u} (b.app d (ULift.up s)) at h
  change _ = (HigherToposTheory.simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)) _
  rw [h]
  rfl

private theorem exists_labelSimplex {d : SimplexCategoryᵒᵖ} (s : X.obj d) :
    ∃! a : cosimplicialThickening.{u}.obj d.unop ⟶ labelCategory b,
      a.comp SSet.{u} (labelInclusion b) = b.app d (ULift.up s) := by
  apply existsUnique_enrichedFactor (labelInclusion b)
  · exact Subtype.val_injective.comp (equivShrink _).symm.injective
  · intro i j
    change IsIso (𝟙 _)
    infer_instance
  · intro i
    refine ⟨equivShrink _ ⟨diagramObject b (X.map (simplexVertex i).op s), ⟨_, rfl⟩⟩, ?_⟩
    change Subtype.val ((equivShrink _).symm (equivShrink _ _)) = _
    rw [Equiv.symm_apply_apply]
    exact (labelAtVertex b s i).symm

private def labelSimplex {d : SimplexCategoryᵒᵖ} (s : X.obj d) :
    cosimplicialThickening.{u}.obj d.unop ⟶ labelCategory b :=
  (exists_labelSimplex b s).exists.choose

private theorem labelSimplex_comp {d : SimplexCategoryᵒᵖ} (s : X.obj d) :
    (labelSimplex b s).comp SSet.{u} (labelInclusion b) = b.app d (ULift.up s) :=
  (exists_labelSimplex b s).exists.choose_spec

private def labelNerve : X ⟶ Nerve.obj (labelCategory b) where
  app _ := ↾fun s ↦ labelSimplex b s
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply (exists_labelSimplex b (X.map g s)).unique
      (labelSimplex_comp b (X.map g s))
    change ((cosimplicialThickening.map g.unop ≫ labelSimplex b s)).comp SSet.{u} (labelInclusion b) = _
    rw [show cosimplicialThickening.map g.unop ≫ labelSimplex b s = (cosimplicialThickening.map g.unop).comp SSet.{u} (labelSimplex b s) from rfl,
      EnrichedFunctor.comp_assoc, labelSimplex_comp]
    exact (ConcreteCategory.congr_hom (b.naturality g)
      (show ((SSet.uliftFunctor.{u + 1,u}).obj X).obj d from ULift.up s)).symm

private def smallKanLabel : EnrichedFunctor SSet.{u} (Real.obj X) (KanCat.{u}ᵒᵖ) :=
  ((coherentRealizationAdjunction.homEquiv _ _).symm (labelNerve b)).comp SSet.{u} (labelInclusion b)

private theorem smallKanLabel_nerve :
    Lift.map (coherentRealizationAdjunction.unit.app X) ≫ liftedSimplicialNerveMap (smallKanLabel b) = b := by
  let g := (coherentRealizationAdjunction.homEquiv _ _).symm (labelNerve b)
  have hg : coherentRealizationAdjunction.unit.app X ≫ Nerve.map g = labelNerve b :=
    (coherentRealizationAdjunction.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  change _ = b.app d (ULift.up s)
  rw [show Lift.map (coherentRealizationAdjunction.unit.app X) ≫
      liftedSimplicialNerveMap (smallKanLabel b) =
        Lift.map (coherentRealizationAdjunction.unit.app X ≫ Nerve.map g) ≫
          liftedSimplicialNerveMap (labelInclusion b) from by
    rw [Functor.map_comp, Category.assoc]
    rfl, hg]
  exact labelSimplex_comp b s

end SmallLabel

section Correspondence

open SimplicialPresheaf.Correspondence (asSCat old apex)

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

set_option backward.isDefEq.respectTransparency false in
private def presheafOfLabel {B : SmallSimplicialCategory.{u}}
    (g : EnrichedFunctor SSet.{u} B (KanCat.{u}ᵒᵖ)) : SimplicialPresheaf B where
  obj x := (g.obj x.unop).unop.obj
  map x y := g.map y.unop x.unop
  map_id x := g.map_id x.unop
  map_comp x y z := by
    have h := g.map_comp z.unop y.unop x.unop
    rw [tensorHom_eComp_op_eq, RelativeNerve.kanComposition] at h
    rw [eComp_op_eq, Category.assoc, h, SymmetricCategory.symmetry_assoc]

private theorem presheafOfLabel_kan {B : SmallSimplicialCategory.{u}}
    (g : EnrichedFunctor SSet.{u} B (KanCat.{u}ᵒᵖ)) (x : B) :
    ((presheafOfLabel g).value x).KanComplex :=
  (g.obj x).unop.property

set_option backward.isDefEq.respectTransparency false in
private theorem coherentKanPresheafLabel_presheafOfLabel {B : SmallSimplicialCategory.{u}}
    (g : EnrichedFunctor SSet.{u} B (KanCat.{u}ᵒᵖ)) :
    coherentKanPresheafLabel (presheafOfLabel g) (presheafOfLabel_kan g) = g := by
  refine EnrichedFunctor.ext SSet.{u} (fun x ↦ ?_) (fun x y ↦ Category.comp_id _)
  apply unop_injective
  apply ObjectProperty.FullSubcategory.ext
  rfl

private abbrev oldInclusion {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :=
  SimplicialPresheaf.Correspondence.inclusion P

private abbrev singReal := cgRealizationEnrichmentFunctor.{u} ⋙ cgSingularEnrichmentFunctor.{u}
private abbrev singRealUnit (B : SmallSimplicialCategory.{u}) : B ⟶ singReal.obj B :=
  cgEnrichmentAdjunction.unit.app B

private abbrev enlargedDiagram {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :
    SimplicialPresheaf (singReal.obj B) :=
  enrichedHomPresheaf (singReal.map (oldInclusion P)) (apex P : singReal.obj (asSCat P))

private theorem enlargedDiagram_kan {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (x : singReal.obj B) : ((enlargedDiagram P).value x).KanComplex :=
  singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj (asSCat P)) (some x) none

private abbrev oppositeDiagram {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :
    Lift.obj A ⟶ spaces.{u}.op :=
  Lift.map (opFunctorCompOpFunctorIso.app A).inv ≫ opFunctor.map f

private abbrev originalLabel {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :=
  smallKanLabel (oppositeDiagram f ≫ (simplicialNerveOppositeIso KanCat.{u}).hom)

private abbrev originalDiagram {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :=
  presheafOfLabel (originalLabel f)

private theorem originalLabel_nerve {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :
    Lift.map (coherentRealizationAdjunction.unit.app A) ≫
      liftedSimplicialNerveMap (originalLabel f) =
      oppositeDiagram f ≫ (simplicialNerveOppositeIso KanCat.{u}).hom :=
  smallKanLabel_nerve _

set_option backward.isDefEq.respectTransparency false in
private theorem correspondence_presheaf {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :
    enrichedHomPresheaf (oldInclusion P) (apex P) = P := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  simp only [enrichedHomPresheaf, Category.comp_id, eqToHom_refl]
  apply uncurry_injective
  rw [uncurry_curry]
  change (β_ _ _).hom ≫ P.action y.unop x.unop = _
  rw [SimplicialPresheaf.action, SymmetricCategory.symmetry_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem originalDiagram_classifier {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :
    coherentKanOppositeSpacesDiagram (𝟙 (Real.obj A)) ⟨originalDiagram f⟩
      (presheafOfLabel_kan (originalLabel f)) = oppositeDiagram f := by
  let P := originalDiagram f
  let hKan : ∀ x : asSCat P, (x ⟶[SSet.{u}] apex P).KanComplex := fun x ↦ by
    change Option (Real.obj A) at x
    cases x with
    | none => exact (kanComplex_const _)
    | some x => exact presheafOfLabel_kan (originalLabel f) x
  change coherentRepresentableOppositeSpacesDiagram (liftLabel (𝟙 _ ≫ oldInclusion P)) (apex P) hKan = _
  rw [Category.id_comp]
  unfold coherentRepresentableOppositeSpacesDiagram
  rw [coherentRealizationAdjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  simp only [Category.assoc, Iso.trans_hom, liftedToOppositeSpaces]
  have hn := liftedRepresentableNerve (B := asSCat P) (apex P) hKan
  have hn' := reassoc_of% hn
  rw [hn']
  have h := originalLabel_nerve f
  rw [coherentRealizationAdjunction.homEquiv_unit]
  rw [Functor.map_comp]
  rw [Category.assoc, ← Category.assoc (Lift.map (Nerve.map (oldInclusion P)))]
  have hlabel : (oldInclusion P).comp SSet.{u}
      (coherentKanPresheafLabel (coherentRepresentableDiagram (B := asSCat P) (apex P)).presheaf hKan) =
      originalLabel f := by
    rw [← coherentKanPresheafLabel_presheafOfLabel (originalLabel f)]
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
    intro x y
    change (𝟙 _ ≫ (enrichedHomPresheaf (oldInclusion P) (apex P : asSCat P)).map (op y) (op x)) ≫ 𝟙 _ =
      P.map (op y) (op x)
    rw [Category.id_comp, Category.comp_id]
    apply uncurry_injective
    simp only [enrichedHomPresheaf, uncurry_curry]
    change (β_ _ _).hom ≫ (𝟙 (x ⟶[SSet.{u}] y) ▷ P.value y) ≫ P.action x y = _
    rw [id_whiskerRight, Category.id_comp, SimplicialPresheaf.action, SymmetricCategory.symmetry_assoc]

  rw [show Lift.map (Nerve.map (oldInclusion P)) ≫ liftedSimplicialNerveMap _ =
      liftedSimplicialNerveMap ((oldInclusion P).comp SSet.{u} _) from rfl, hlabel,
    ← Category.assoc, h]
  change oppositeDiagram f ≫ (simplicialNerveOppositeIso KanCat.{u}).hom ≫
    (simplicialNerveOppositeIso KanCat.{u}).inv = oppositeDiagram f
  rw [Iso.hom_inv_id, Category.comp_id]

private abbrev expandedDiagram {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :
    SimplicialPresheaf B :=
  enrichedHomPresheaf (singRealUnit B ≫ oldInclusion (enlargedDiagram P)) (apex (enlargedDiagram P))

set_option backward.isDefEq.respectTransparency false in
private theorem expandedDiagram_action {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) (x y : B) :
    (expandedDiagram P).action x y = P.pointwiseKanReplacement.action x y := by
  rw [enrichedHomPresheaf_action, SimplicialPresheaf.pointwiseKanReplacement_action]
  change ((cgGeometricRealizationAdjunction.unit.app (x ⟶[SSet.{u}] y) ≫ 𝟙 _) ▷ _) ≫
      (enlargedDiagram P).action x y = _
  rw [Category.comp_id, enrichedHomPresheaf_action]
  have hmap : (singReal.map (oldInclusion P)).map x y =
      𝟙 (kanReplacementFunctor.obj (x ⟶[SSet.{u}] y)) := by
    change kanReplacementFunctor.map (𝟙 (x ⟶[SSet.{u}] y)) = _
    exact kanReplacementFunctor.map_id _
  rw [hmap]
  change _ ≫ (𝟙 (kanReplacementFunctor.obj (x ⟶[SSet.{u}] y)) ▷
      kanReplacementFunctor.obj (P.value y)) ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]
  change _ ≫ (Functor.LaxMonoidal.μ cgSingular _ _ ≫ cgSingular.map
    (Functor.LaxMonoidal.μ cgGeometricRealization _ _ ≫ cgGeometricRealization.map (P.action x y))) = _
  rw [Functor.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ cgSingular _ _),
    ← Functor.LaxMonoidal.comp_μ]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def expandedDiagramUnit {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :
    (⟨P⟩ : SimplicialPresheafDiagram B) ⟶ ⟨expandedDiagram P⟩ :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ SimplicialPresheaf.Transformation.mapValue P.pointwiseKanReplacementUnit x)
    (fun x y ↦ by rw [expandedDiagram_action]; exact P.pointwiseKanReplacementUnit.action_naturality x y)

private theorem expandedDiagramUnit_weakEquivalence {B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf B) (x : B) :
    simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component (expandedDiagramUnit P) x) := by
  rw [show SimplicialPresheafDiagram.component (expandedDiagramUnit P) x =
    SimplicialPresheaf.Transformation.mapValue P.pointwiseKanReplacementUnit x from
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _]
  exact SimplicialPresheaf.pointwiseKanReplacementUnit_weakEquivalence P x

private theorem expandedDiagram_kan {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) (x : B) :
    ((expandedDiagram P).value x).KanComplex :=
  enlargedDiagram_kan P x

private abbrev modelInclusion {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :=
  NativeCoherentOpposite.opHom (oldInclusion P)

set_option backward.isDefEq.respectTransparency false in
private theorem coherentTwoVariableHom_restrict {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (hB : ∀ x y : Opp B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : Opp (asSCat P), (x ⟶[SSet.{u}] y).KanComplex) :
    (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom (modelInclusion P))
      (modelInclusion P)).comp SSet.{u} (coherentTwoVariableHom (Opp (asSCat P)) hE) =
    coherentTwoVariableHom (Opp B) hB := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  rw [eqToHom_refl, Category.comp_id]
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ MonoidalClosed.curry _ = MonoidalClosed.curry _
  rw [tensorHom_id, id_whiskerRight, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coherentCovariantEmbedding_restrict {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (hB : ∀ x y : Opp B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : Opp (asSCat P), (x ⟶[SSet.{u}] y).KanComplex) :
    liftedNerve (NativeCoherentOpposite.opHom (modelInclusion P)) ≫
      coherentCovariantEmbedding hE ≫ restriction (modelInclusion P) =
    coherentCovariantEmbedding hB := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left, coherentCovariantEmbedding,
    coherentCovariantEmbedding, uncurry_curry, uncurry_curry, ← MonoidalCategory.tensorHom_def_assoc,
    BraidedCategory.braiding_naturality_assoc, liftedProductNerveLabel_precomp,
    coherentTwoVariableHom_restrict P hB hE]

set_option backward.isDefEq.respectTransparency false in
private theorem covariantHomLabel_restrict {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (hB : ∀ x y : Opp B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : Opp (asSCat P), (x ⟶[SSet.{u}] y).KanComplex) (x : Opp B) :
    (modelInclusion P).comp SSet.{u} (covariantHomLabel ((modelInclusion P).obj x) hE) =
      covariantHomLabel x hB := by
  unfold covariantHomLabel
  rw [← EnrichedFunctor.comp_assoc, ← coherentTwoVariableHom_restrict P hB hE,
    ← EnrichedFunctor.comp_assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem collageCover_restrict {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (hB : ∀ x y : Opp B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : Opp (asSCat P), (x ⟶[SSet.{u}] y).KanComplex) (x : Opp B) :
    liftedNerve (collageRestriction (modelInclusion P) x) ≫ liftedCollageCover ((modelInclusion P).obj x) hE =
      liftedCollageCover x hB := by
  let j := modelInclusion P
  change liftedSimplicialNerveMap ((collageRestriction j x).comp SSet.{u}
    (covariantHomCollageLabel (j.obj x) hE)) = liftedSimplicialNerveMap (covariantHomCollageLabel x hB)
  congr 1
  refine EnrichedFunctor.ext SSet.{u} (fun a ↦ by cases a <;> rfl) ?_
  intro a b
  cases a <;> cases b
  all_goals
    change (_ ≫ _) ≫ eqToHom _ = _
    rw [eqToHom_refl, Category.comp_id]
  case inr.inl a b => exact SimplicialEnrichedCollage.emptyIsInitial.hom_ext _ _
  case inl.inl a b =>
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    rfl
  case inl.inr a b =>
    change (collageRestriction j x).map (.inl a) (.inr b) ≫
      (covariantHomCollageLabel (j.obj x) hE).map (.inl a) (.inr (j.obj b)) =
        (covariantHomCollageLabel x hB).map (.inl a) (.inr b)
    rw [collageRestriction_mixed]
    change j.map x b ≫
      (covariantHomCollageLabel (j.obj x) hE).map
        (SimplicialEnrichedCollage.source (pointLabel (j.obj x)) a)
        (SimplicialEnrichedCollage.target (pointLabel (j.obj x)) (j.obj b)) =
      (covariantHomCollageLabel x hB).map (SimplicialEnrichedCollage.source (pointLabel x) a)
        (SimplicialEnrichedCollage.target (pointLabel x) b)
    rw [covariantHomCollageLabel_mixed, covariantHomCollageLabel_mixed]
    change 𝟙 _ ≫ _ = _
    exact Category.id_comp _
  case inr.inr a b =>
    change (j.map a b ≫ 𝟙 _) ≫ (covariantHomLabel (j.obj x) hE).map _ _ =
      (covariantHomLabel x hB).map a b
    rw [Category.comp_id]
    have eq := covariantHomLabel_restrict P hB hE x
    have eq' := eq_of_heq (EnrichedFunctor.mk.inj eq).2
    exact congrFun (congrFun eq' a) b

private theorem correspondence_locallyKan {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (hP : ∀ x, (P.value x).KanComplex)
    (x y : asSCat P) : (x ⟶[SSet.{u}] y).KanComplex := by
  cases x <;> cases y
  · exact kanComplex_const _
  · exact emptyHom_kanComplex
  · exact hP _
  · exact hB _ _

private abbrev modelCategory {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :=
  asSCat (enlargedDiagram P)

private theorem singReal_kan (B : SmallSimplicialCategory.{u}) (x y : singReal.obj B) :
    (x ⟶[SSet.{u}] y).KanComplex :=
  singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.obj B) x y

private theorem model_locallyKan {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (x y : modelCategory P) : (x ⟶[SSet.{u}] y).KanComplex :=
  correspondence_locallyKan _ (singReal_kan _) (enlargedDiagram_kan _) x y

private abbrev modelOppKan {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (x y : Opp (modelCategory P)) : (x ⟶[SSet.{u}] y).KanComplex :=
  model_locallyKan P y.unop x.unop

private abbrev modelOverBase {A : SSet.{u}} (P : SimplicialPresheaf (Real.obj A)) :
    Lift.obj A ⟶ Lift.obj (Nerve.obj (modelCategory P)) :=
  Lift.map (topologicalCoherentRealizationAdjunction.unit.app A) ≫
    liftedNerve (oldInclusion (enlargedDiagram P))

private abbrev modelApex {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :
    (Lift.obj (Nerve.obj (modelCategory P))) _⦋0⦌ :=
  ULift.up ((coherentNerveVertexEquiv (modelCategory P)).symm (apex (enlargedDiagram P)))

private abbrev doubleOppLift (E : SmallSimplicialCategory.{u}) :=
  liftedNerve (NativeCoherentOpposite.toOpOpHom E)

private abbrev modelToPresheaves {A : SSet.{u}} (P : SimplicialPresheaf (Real.obj A)) :
    Lift.obj (Nerve.obj (modelCategory P)) ⟶ printedPresheaves A :=
  doubleOppLift (modelCategory P) ≫ coherentCovariantEmbedding (modelOppKan P) ≫
    restriction (modelInclusion (enlargedDiagram P)) ≫
    (pre (oldPresentation A)).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem modelToPresheaves_on_base {A : SSet.{u}} (P : SimplicialPresheaf (Real.obj A)) :
    modelOverBase P ≫ modelToPresheaves P = printedYonedaEmbedding A := by
  rw [printedYonedaEmbedding_factor]
  let j := oldInclusion (enlargedDiagram P)
  have h : liftedNerve j ≫ doubleOppLift (modelCategory P) =
      doubleOppLift (realizationSingularCategory A) ≫
        liftedNerve (NativeCoherentOpposite.opHom (modelInclusion (enlargedDiagram P))) := by
    change Lift.map (Nerve.map j) ≫ Lift.map (Nerve.map _) = Lift.map (Nerve.map _) ≫ Lift.map (Nerve.map _)
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun k ↦ Lift.map (Nerve.map k))
      ((NativeCoherentOpposite.involution.inv.naturality j).symm)
  change (_ ≫ liftedNerve j) ≫ doubleOppLift (modelCategory P) ≫ _ = _
  rw [Category.assoc, ← Category.assoc (liftedNerve j), h, Category.assoc,
    reassoc_of% coherentCovariantEmbedding_restrict (enlargedDiagram P) (RSop A) (modelOppKan P),
    ← Functor.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem modelToPresheaves_geometric {A : SSet.{u}} (P : SimplicialPresheaf (Real.obj A))
    (x : (Lift.obj A) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap (modelToPresheaves P)
      ((modelOverBase P).app (op ⦋0⦌) x) (modelApex P)) := by
  let E := modelCategory P
  let D := realizationSingularCategory A
  let j := modelInclusion (enlargedDiagram P)
  let a := (topologicalCoherentRealizationAdjunction.unit.app A).app (op ⦋0⦌) x.down
  let z : Opp D := op (coherentNerveVertexEquiv D a)
  let q := coherentCovariantEmbedding (modelOppKan P)
  let l := doubleOppLift E
  let b := (modelOverBase P).app (op ⦋0⦌) x
  let c := modelApex P
  let i := (pre (oldPresentation A)).app spaces.{u}
  let : (Lift.obj (Nerve.obj (Opp D))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (RSop A))
  let : (Lift.obj (Nerve.obj (Opp E))).Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (modelOppKan P))
  have hb : l.app (op ⦋0⦌) b =
      ULift.up ((coherentNerveVertexEquiv (Opp (Opp E))).symm (op (j.obj z))) := by
    apply congrArg ULift.up
    apply (coherentNerveVertexEquiv (Opp (Opp E))).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_naturality]
    change (NativeCoherentOpposite.toOpOpHom E).obj
      (coherentNerveVertexEquiv E ((Nerve.map (oldInclusion (enlargedDiagram P))).app _ a)) = _
    rw [coherentNerveVertexEquiv_naturality]
    rfl
  have hc : l.app (op ⦋0⦌) c =
      ULift.up ((coherentNerveVertexEquiv (Opp (Opp E))).symm
        (op (op (apex (enlargedDiagram P))))) := by
    apply congrArg ULift.up
    apply (coherentNerveVertexEquiv (Opp (Opp E))).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_naturality]
    change (NativeCoherentOpposite.toOpOpHom E).obj
      ((coherentNerveVertexEquiv E) ((coherentNerveVertexEquiv E).symm _)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have h₁ : simplicialGeometricWeakEquivalences (rightMappingSpaceMap l b c) := by
    let e := Lift.mapIso (Nerve.mapIso (NativeCoherentOpposite.involution.app E).symm)
    let : IsIso (rightMappingSpaceMap l b c) := isIso_rightMappingSpaceMap_of_iso e _ _
    exact MorphismProperty.of_isIso _ _
  have h₂ := coherentCovariantEmbedding_geometric (modelOppKan P) (l.app (op ⦋0⦌) b) (l.app (op ⦋0⦌) c)
  have h₃ : simplicialGeometricWeakEquivalences (rightMappingSpaceMap (restriction j)
      (q.app (op ⦋0⦌) (l.app (op ⦋0⦌) b)) (q.app (op ⦋0⦌) (l.app (op ⦋0⦌) c))) := by
    apply (congrArg₂ (fun x y ↦ simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap (restriction j) (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))) hb hc).mpr
    change simplicialGeometricWeakEquivalences (rightMappingSpaceMap (restriction j)
      (q.app _ (ULift.up ((coherentNerveVertexEquiv _).symm (op (j.obj z)))))
      (q.app _ (ULift.up ((coherentNerveVertexEquiv _).symm (op (op (apex (enlargedDiagram P))))))))
    have hh₀ := coherentCovariantEmbedding_vertex (modelOppKan P) (j.obj z)
    have hh₁ := coherentCovariantEmbedding_vertex (modelOppKan P) (op (apex (enlargedDiagram P)))
    exact (congrArg₂ (fun x y ↦ simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap (restriction j) x y)) hh₀ hh₁).mpr
      (geometric_rightMap_restriction j z (RSop A) (modelOppKan P) _
        (collageCover_restrict (enlargedDiagram P) (RSop A) (modelOppKan P) z))
  have hi := (SSet.categoricalEquivalences_iff_pre (oldPresentation A)).1
    (oldPresentation_isCategoricalEquivalence A) spaces.{u}
  have h₄ := geometric_rightMap_of_categorical i hi
    ((restriction j).app (op ⦋0⦌) (q.app (op ⦋0⦌) (l.app (op ⦋0⦌) b)))
    ((restriction j).app (op ⦋0⦌) (q.app (op ⦋0⦌) (l.app (op ⦋0⦌) c)))
  change simplicialGeometricWeakEquivalences (rightMappingSpaceMap (l ≫ q ≫ restriction j ≫ i) b c)
  rw [rightMappingMap_comp, rightMappingMap_comp, rightMappingMap_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h₁
    (simplicialGeometricWeakEquivalences.comp_mem _ _ h₂
      (simplicialGeometricWeakEquivalences.comp_mem _ _ h₃ h₄))

private abbrev modelApexLabel {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :=
  presheafLabel (B := modelCategory P) (apex (enlargedDiagram P))
    (fun x ↦ model_locallyKan P x (apex (enlargedDiagram P)))

private abbrev modelPresheaf {A : SSet.{u}} (P : SimplicialPresheaf (Real.obj A)) :
    (printedPresheaves A) _⦋0⦌ :=
  (modelToPresheaves P).app (op ⦋0⦌) (modelApex P)

set_option backward.isDefEq.respectTransparency false in
private theorem covariantHomLabel_op {B : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (a : B) :
    covariantHomLabel (op a : Opp B) (fun (x y : Opp B) ↦ hB y.unop x.unop) =
      reverseKanLabel (presheafLabel a (fun x ↦ hB x a)) := by
  have hh := hom_fixed hB a (𝟙 (Opp B))
  have h : (𝟙 (Opp B) : Opp B ⟶ Opp B).comp SSet.{u}
      (reverseKanLabel (presheafLabel a (fun x ↦ hB x a))) = reverseKanLabel (presheafLabel a (fun x ↦ hB x a)) := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
    let j := (reverseKanLabel (presheafLabel a (fun x ↦ hB x a))).map x y
    change (𝟙 _ : (x ⟶[SSet.{u}] y) ⟶ _) ≫ j = j
    exact Category.id_comp j
  rw [← h, ← hh]
  unfold covariantHomLabel
  rw [coherentTwoVariableHom_opSwap B hB, ← EnrichedFunctor.comp_assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem opposite_modelPresheaf {A : SSet.{u}} (P : SimplicialPresheaf (Real.obj A)) :
    oppositeDiagram (printedPresheafMap A (modelPresheaf P)) =
      modelOverBase P ≫ liftedSimplicialNerveMap (modelApexLabel P) ≫
        (simplicialNerveOppositeIso KanCat.{u}).inv := by
  let E := modelCategory P
  let a : E := apex (enlargedDiagram P)
  let d := doubleOppLift E
  let z := modelApex P
  have hz : d.app (op ⦋0⦌) z =
      ULift.up ((coherentNerveVertexEquiv (Opp (Opp E))).symm (op (op a))) := by
    apply congrArg ULift.up
    apply (coherentNerveVertexEquiv (Opp (Opp E))).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_naturality]
    change (NativeCoherentOpposite.toOpOpHom E).obj
      ((coherentNerveVertexEquiv E) ((coherentNerveVertexEquiv E).symm _)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hf : printedPresheafMap A (modelPresheaf P) =
      (oldPresentation A ≫ liftedNerve (modelInclusion (enlargedDiagram P))) ≫
        liftedSimplicialNerveMap (reverseKanLabel (modelApexLabel P)) := by
    unfold modelPresheaf modelToPresheaves printedPresheafMap
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hz, coherentCovariantEmbedding_vertex, covariantHomLabel_op (model_locallyKan P),
      functionSpaceVertexEquiv_pre]
    apply (SSet.functionSpaceVertexEquiv (Lift.obj A.op) spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    exact SSet.functionSpaceVertexEquiv_pre (oldPresentation A) _
      |>.trans (congrArg _ (Category.assoc _ _ _).symm)
  rw [hf]
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1
  have hi := (simplicialNerveOppositeIso KanCat.{u}).inv_hom_id
  have hcancel : (modelOverBase P ≫ liftedSimplicialNerveMap (modelApexLabel P) ≫
    (simplicialNerveOppositeIso KanCat.{u}).inv) ≫
      (simplicialNerveOppositeIso KanCat.{u}).hom =
    modelOverBase P ≫ liftedSimplicialNerveMap (modelApexLabel P) := by
    let g : Lift.obj A ⟶ Lift.obj (Nerve.obj E) := modelOverBase P
    let j := liftedSimplicialNerveMap (modelApexLabel P)
    let e := simplicialNerveOppositeIso KanCat.{u}
    change (g ≫ j ≫ e.inv) ≫ e.hom = g ≫ j
    exact (Category.assoc g _ _).trans
      (congrArg (g ≫ ·) ((Category.assoc j _ _).trans ((congrArg (j ≫ ·) e.inv_hom_id).trans (Category.comp_id j))))
  rw [hcancel]
  have hbase : oldPresentation A ≫ liftedNerve (modelInclusion (enlargedDiagram P)) =
      Lift.map (opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app A ≫
        Nerve.map (oldInclusion (enlargedDiagram P))) ≫ (reversedNerveIso E).hom) := by
    unfold oldPresentation liftedNerve
    rw [← Functor.map_comp]
    congr 1
  rw [hbase]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨s⟩
  -- Both diagrams evaluate the same enriched Hom on the lifted original simplex.
  change _ = (liftedSimplicialNerveMap (modelApexLabel P)).app n
    (ULift.up ((Nerve.map (oldInclusion (enlargedDiagram P))).app n
      ((topologicalCoherentRealizationAdjunction.unit.app A).app n s)))
  let t : EnrichedFunctor SSet.{u} _ E :=
    ((topologicalCoherentRealizationAdjunction.unit.app A ≫
      Nerve.map (oldInclusion (enlargedDiagram P))).app n) s
  have ht := inverseOppositeNerve_comp t (modelApexLabel P)
  change (simplicialNerveOppositeIso KanCat.{u}).hom.app n
      (opObjEquiv.symm ((liftedSimplicialNerveMap (reverseKanLabel (modelApexLabel P))).app
        (SimplexCategory.rev.op.obj n) (ULift.up
          ((reversedNerveIso E).hom.app (SimplexCategory.rev.op.obj n) (opObjEquiv.symm t))))) =
    t.comp SSet.{u} (modelApexLabel P)
  rw [liftedSimplicialNerveMap]
  exact ((simplicialNerveOppositeIso KanCat.{u}).app n).toEquiv.eq_symm_apply.mp
    (opObjEquiv.injective ht).symm


private abbrev diagramNerve {B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf B) (hP : ∀ x, (P.value x).KanComplex) :=
  liftedSimplicialNerveMap (coherentKanPresheafLabel P hP)

private theorem diagramNerve_precomp {B D : SmallSimplicialCategory.{u}}
    (g : B ⟶ D) (p : EnrichedFunctor SSet.{u} D (KanCat.{u}ᵒᵖ)) :
    liftedNerve g ≫ liftedSimplicialNerveMap p = liftedSimplicialNerveMap (g.comp SSet.{u} p) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x⟩
  exact EnrichedFunctor.comp_assoc x g p

set_option backward.isDefEq.respectTransparency false in
private theorem expandedDiagram_label {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :
    coherentKanPresheafLabel (expandedDiagram P) (expandedDiagram_kan P) =
      (singRealUnit B ≫ oldInclusion (enlargedDiagram P)).comp SSet.{u} (modelApexLabel P) := by
  let k : B ⟶ modelCategory P := singRealUnit B ≫ oldInclusion (enlargedDiagram P)
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change (expandedDiagram P).map (op y) (op x) ≫ 𝟙 _ =
    (k.map x y ≫ (modelApexLabel P).map (k.obj x) (k.obj y)) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  unfold expandedDiagram modelApexLabel presheafLabel coherentRepresentableDiagram
  change curry _ = _ ≫ curry _
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
  let V := k.obj y ⟶[SSet.{u}] apex (enlargedDiagram P)
  let c := eComp SSet.{u} (k.obj x) (k.obj y) (apex (enlargedDiagram P))
  change (β_ V (x ⟶[SSet.{u}] y)).hom ≫ k.map x y ▷ V ≫ c =
    (V ◁ k.map x y) ≫ (β_ V (k.obj x ⟶[SSet.{u}] k.obj y)).hom ≫
      (𝟙 (k.obj x ⟶[SSet.{u}] k.obj y)) ▷ V ≫ c
  rw [BraidedCategory.braiding_naturality_right_assoc, id_whiskerRight, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem unit_then_expandedDiagram_nerve {A : SSet.{u}}
    (P : SimplicialPresheaf (Real.obj A)) :
    Lift.map (coherentRealizationAdjunction.unit.app A) ≫ diagramNerve (expandedDiagram P) (expandedDiagram_kan P) =
      modelOverBase P ≫ liftedSimplicialNerveMap (modelApexLabel P) := by
  unfold diagramNerve
  rw [expandedDiagram_label, ← diagramNerve_precomp]
  have hn : liftedNerve (singRealUnit (Real.obj A) ≫ oldInclusion (enlargedDiagram P)) =
      liftedNerve (singRealUnit (Real.obj A)) ≫ liftedNerve (oldInclusion (enlargedDiagram P)) := by
    simp only [liftedNerve, Functor.map_comp]
  rw [hn, ← Category.assoc, ← Category.assoc]
  have he : Lift.map (coherentRealizationAdjunction.unit.app A) ≫
      liftedNerve (singRealUnit (Real.obj A)) =
      Lift.map (topologicalCoherentRealizationAdjunction.unit.app A) := by
    rw [liftedNerve, ← Functor.map_comp]
    rfl
  rw [he]

section LabelCylinder

open SimplicialPresheaf.Transformation (mapValue)

variable {B : SmallSimplicialCategory.{u}} {P Q : SimplicialPresheaf B}
  (hp : ∀ x, (P.value x).KanComplex) (hq : ∀ x, (Q.value x).KanComplex)
  (α : P.Transformation Q)

set_option backward.isDefEq.respectTransparency false in
private def oppositeLabelTransformation :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (coherentKanPresheafLabel Q hq)
      ((𝟙 B : B ⟶ B).comp SSet.{u} (coherentKanPresheafLabel P hp)) where
  app x := α.app (op x)
  naturality x y := by
    have h := α.naturality (op y) (op x)
    rw [eComp_op_eq, eComp_op_eq]
    rw [RelativeNerve.kanComposition, RelativeNerve.kanComposition]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, f⟩
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app h n) ⟨PUnit.unit, f⟩
    change (MonoidalClosed.comp (P.value y) (P.value x) (Q.value x)).app n
        ⟨(P.map (op y) (op x)).app n f, (α.app (op x)).app n PUnit.unit⟩ =
      (MonoidalClosed.comp (P.value y) (Q.value y) (Q.value x)).app n
        ⟨(α.app (op y)).app n PUnit.unit, (Q.map (op y) (op x)).app n f⟩ at hn
    change (MonoidalClosed.comp (P.value y) (Q.value y) (Q.value x)).app n
        ⟨(α.app (op y)).app n PUnit.unit, (Q.map (op y) (op x)).app n f⟩ =
      (MonoidalClosed.comp (P.value y) (P.value x) (Q.value x)).app n
        ⟨((𝟙 _ : (x ⟶[SSet.{u}] y) ⟶ _) ≫ P.map (op y) (op x)).app n f,
          (α.app (op x)).app n PUnit.unit⟩
    rw [Category.id_comp]
    exact hn.symm

private abbrev diagramCollageLabel :=
  SimplicialEnrichedCollage.desc (𝟙 B) (coherentKanPresheafLabel Q hq)
    (coherentKanPresheafLabel P hp) (oppositeLabelTransformation hp hq α)

private def diagramLabelCylinder :
    Lift.obj (Nerve.obj B) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ CategoryTheory.SimplicialNerve (KanCat.{u}ᵒᵖ) :=
  (liftCylinderIso.{u,u+1} (Nerve.obj B)).inv ≫ Lift.map (coherentIdentityCollageIso B).inv ≫
    liftedSimplicialNerveMap (diagramCollageLabel hp hq α)

private theorem coherentCylinderEndpoint_zero (X : SSet.{u}) :
    coherentCylinderEndpoint X 0 = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

private theorem coherentCylinderEndpoint_one (X : SSet.{u}) :
    coherentCylinderEndpoint X 1 = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem diagramLabelCylinder_zero :
    ι₀ ≫ diagramLabelCylinder hp hq α = diagramNerve Q hq := by
  rw [diagramLabelCylinder, ← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, ← coherentCylinderEndpoint_zero,
    ← coherentSourceInclusion_comp_product, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, diagramNerve_precomp, SimplicialEnrichedCollage.sourceInclusion_comp_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem diagramLabelCylinder_one :
    ι₁ ≫ diagramLabelCylinder hp hq α = diagramNerve P hp := by
  rw [diagramLabelCylinder, ← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, ← coherentCylinderEndpoint_one,
    ← coherentTargetInclusion_comp_product, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, diagramNerve_precomp, SimplicialEnrichedCollage.targetInclusion_comp_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem diagramLabelCylinder_vertical (x : B) :
    CartesianMonoidalCategory.lift
        (SSet.const (ULift.up ((coherentNerveVertexEquiv B).symm x))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      diagramLabelCylinder hp hq α =
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ Lift.map (coherentCollageBridge (𝟙 B) x).val ≫
      liftedSimplicialNerveMap (diagramCollageLabel hp hq α) := by
  let e := uliftStdIso.{u,u+1} ⦋1⦌
  let v : (Nerve.obj B) _⦋0⦌ := (coherentNerveVertexEquiv B).symm x
  let z : (Δ[1] : SSet.{u}) ⟶ Nerve.obj B ⊗ (Δ[1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _)
  have hz :
      CartesianMonoidalCategory.lift (SSet.const (ULift.up v)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        (liftCylinderIso.{u,u+1} (Nerve.obj B)).inv = e.inv ≫ Lift.map z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  let j := coherentIdentityCollageIso B
  have hm : z ≫ j.inv = (coherentCollageBridge (𝟙 B) x).val := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, j.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, coherentIdentityCollageIso_hom_fst, coherentIdentityBridge_fst]
      rfl
    · rw [Category.assoc, coherentIdentityCollageIso_hom_snd, coherentIdentityBridge_snd]
      rfl
  rw [diagramLabelCylinder, ← Category.assoc, ← Category.assoc, hz]
  let w := liftedSimplicialNerveMap (A := simplicialCollage (𝟙 B)) (diagramCollageLabel hp hq α)
  change (e.inv ≫ Lift.map z) ≫ Lift.map j.inv ≫ w =
    e.inv ≫ Lift.map (coherentCollageBridge (𝟙 B) x).val ≫ w
  exact (Category.assoc e.inv _ _).trans
    (congrArg (e.inv ≫ ·) ((Category.assoc (Lift.map z) _ _).symm.trans
      (congrArg (fun g ↦ g ≫ w) ((Lift.map_comp z j.inv).symm.trans (Lift.congr_map hm)))))

end LabelCylinder

private theorem diagramCylinder_inclusion_zero {X Y : SSet.{u}} (g : X ⟶ Y) :
    ι₀ ≫ (g ▷ (Δ[1] : SSet.{u})) = g ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

private theorem diagramCylinder_inclusion_one {X Y : SSet.{u}} (g : X ⟶ Y) :
    ι₁ ≫ (g ▷ (Δ[1] : SSet.{u})) = g ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> rfl

private def originalDiagramComparisonCylinder {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :
    Lift.obj A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}.op :=
  (Lift.map (coherentRealizationAdjunction.unit.app A) ▷ Δ[1]) ≫
    diagramLabelCylinder (presheafOfLabel_kan (originalLabel f))
      (expandedDiagram_kan (originalDiagram f)) (expandedDiagramUnit (originalDiagram f)) ≫
    (simplicialNerveOppositeIso KanCat.{u}).inv

set_option backward.isDefEq.respectTransparency false in
private theorem originalDiagramComparisonCylinder_zero {A : SSet.{u}}
    (f : Lift.obj A.op ⟶ spaces.{u}) :
    ι₀ ≫ originalDiagramComparisonCylinder f =
      oppositeDiagram (printedPresheafMap A (modelPresheaf (originalDiagram f))) := by
  rw [originalDiagramComparisonCylinder, reassoc_of% diagramCylinder_inclusion_zero _,
    reassoc_of% diagramLabelCylinder_zero _ _ _,
    ← Category.assoc, unit_then_expandedDiagram_nerve, opposite_modelPresheaf, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem originalDiagramComparisonCylinder_one {A : SSet.{u}}
    (f : Lift.obj A.op ⟶ spaces.{u}) :
    ι₁ ≫ originalDiagramComparisonCylinder f = oppositeDiagram f := by
  rw [originalDiagramComparisonCylinder, reassoc_of% diagramCylinder_inclusion_one _,
    reassoc_of% diagramLabelCylinder_one _ _ _,
    diagramNerve, coherentKanPresheafLabel_presheafOfLabel, ← Category.assoc, originalLabel_nerve,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Correspondence

section SliceComparison

private abbrev vertexOver {C : SSet.{u}} (a : C _⦋0⦌) : Over C :=
  Over.mk (simplicialOvercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C))

private def vertexOverMap {C D : SSet.{u}} (q : C ⟶ D) (a : C _⦋0⦌) :
    vertexOver a ⟶ (Over.pullback q).obj (vertexOver (q.app (op ⦋0⦌) a)) :=
  let z := simplicialOvercategoryChange
    (r := SSet.const (q.app (op ⦋0⦌) a)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
    (𝟙 _) q (by rw [Category.id_comp, SSet.const_comp])
  Over.homMk (pullback.lift z (vertexOver a).hom
    (simplicialOvercategoryChange_projection ..)) (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem vertexOverMap_geometric {C D : SSet.{u}} (q : C ⟶ D) (a x : C _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences (rightMappingSpaceMap q x a)) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).map (vertexOverMap q a)).left := by
  let v : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let S := vertexOver a
  let T := vertexOver (q.app (op ⦋0⦌) a)
  let e := pullbackLeftPullbackSndIso T.hom q v
  let k := simplicialOvercategoryFiberCongr
    (r := (SSet.const (q.app (op ⦋0⦌) a) : (Δ[0] : SSet.{u}) ⟶ D)) rfl (SSet.const_comp x q)
  let hA : (𝟙 (Δ[0] : SSet.{u})) ≫ SSet.const a ≫ q = SSet.const (q.app (op ⦋0⦌) a) := by
    rw [Category.id_comp, SSet.const_comp]
  have hm : ((Over.pullback v).map (vertexOverMap q a)).left ≫ e.hom =
      simplicialOvercategoryFiberChange (SSet.const a) (𝟙 _) q hA v := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst]
      change _ = simplicialOvercategoryFiberChange (SSet.const a) (𝟙 _) q hA v ≫
        pullback.fst (simplicialOvercategoryProjection
          (SSet.const (q.app (op ⦋0⦌) a) : (Δ[0] : SSet.{u}) ⟶ D)) (v ≫ q)
      rw [simplicialOvercategoryFiberChange_fst, ← Category.assoc]
      have h₁ : ((Over.pullback v).map (vertexOverMap q a)).left ≫
          pullback.fst (pullback.snd T.hom q) v =
          pullback.fst S.hom v ≫ (vertexOverMap q a).left := pullback.lift_fst _ _ _
      have h₂ : (vertexOverMap q a).left ≫ pullback.fst T.hom q =
          simplicialOvercategoryChange (SSet.const a) (𝟙 _) q hA := pullback.lift_fst _ _ _
      rw [h₁, Category.assoc, h₂]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ (e ≪≫ k).hom).1
  rw [Iso.trans_hom, ← Category.assoc, hm,
    simplicialOvercategoryFiberChange_congr_rightMappingSpaceMap q hA (x := x) (y := a) rfl rfl,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact h

private abbrev modelSliceMap {K C D : SSet.{u}} (q : C ⟶ D) (b : K ⟶ C) (a : C _⦋0⦌) :
    (Over.pullback b).obj (vertexOver a) ⟶
      (Over.pullback (b ≫ q)).obj (vertexOver (q.app (op ⦋0⦌) a)) :=
  (Over.pullback b).map (vertexOverMap q a) ≫
    ((Over.pullbackComp b q).app (vertexOver (q.app (op ⦋0⦌) a))).inv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem modelSliceMap_geometric {K C D : SSet.{u}} (q : C ⟶ D) (b : K ⟶ C) (a : C _⦋0⦌)
    (h : ∀ x : K _⦋0⦌, simplicialGeometricWeakEquivalences
      (rightMappingSpaceMap q (b.app (op ⦋0⦌) x) a)) (v : (Δ[0] : SSet.{u}) ⟶ K) :
    simplicialGeometricWeakEquivalences ((Over.pullback v).map (modelSliceMap q b a)).left := by
  let F := vertexOverMap q a
  let T := vertexOver (q.app (op ⦋0⦌) a)
  let d := pullbackLeftPullbackSndIso ((Over.pullback q).obj T).hom b v
  let e := pullbackLeftPullbackSndIso (vertexOver a).hom b v
  have hfac : ((Over.pullback v).map ((Over.pullback b).map F)).left ≫ d.hom =
      e.hom ≫ ((Over.pullback (v ≫ b)).map F).left :=
    baseChangeMap_comp_pullbackLeftPullbackSndIso F.w b v
  have hv : v ≫ b = SSet.const (b.app (op ⦋0⦌) (SSet.yonedaEquiv v)) := by
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have h0 : simplicialGeometricWeakEquivalences ((Over.pullback (v ≫ b)).map F).left :=
    (congrArg (fun w ↦ simplicialGeometricWeakEquivalences ((Over.pullback w).map F).left) hv).mpr
      (vertexOverMap_geometric q a _ (h (SSet.yonedaEquiv v)))
  have h1 : simplicialGeometricWeakEquivalences
      ((Over.pullback v).map ((Over.pullback b).map F)).left := by
    apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ d.hom).1
    rw [hfac, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact h0
  let j := (Over.pullback v).mapIso ((Over.pullbackComp b q).app T)
  have hm : ((Over.pullback v).map (modelSliceMap q b a)).left =
      ((Over.pullback v).map ((Over.pullback b).map F)).left ≫ ((Over.forget _).mapIso j).inv := by
    change ((Over.pullback v).map ((Over.pullback b).map F ≫ _)).left = _
    rw [(Over.pullback v).map_comp]
    rfl
  rw [hm, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact h1

set_option backward.isDefEq.respectTransparency false in
private theorem opOverMap_geometric {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left)
    (w : (Δ[0] : SSet.{u}) ⟶ S.op) :
    simplicialGeometricWeakEquivalences ((Over.pullback w).map ((Over.post opFunctor).map f)).left := by
  let O := opFunctor.{u}
  let : O.IsEquivalence := opEquivalence.isEquivalence_functor
  let e := (stdSimplex.opIso.{u} ⦋0⦌).symm
  let v : (Δ[0] : SSet.{u}) ⟶ S := O.preimage (e.inv ≫ w)
  have hv : e.hom ≫ O.map v = w := by
    rw [O.map_preimage, Iso.hom_inv_id_assoc]
  let L (T : Over S) := ((IsPullback.of_hasPullback T.hom v).map O).of_iso
    (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm (Category.comp_id _).symm
    (by change O.map v ≫ 𝟙 _ = e.inv ≫ w; rw [O.map_preimage, Category.comp_id])
  let m := ((Over.pullback v).map f).left
  let n := ((Over.pullback w).map ((Over.post O).map f)).left
  have hn : O.map m ≫ (L Q).isoPullback.hom = (L P).isoPullback.hom ≫ n := by
    apply pullback.hom_ext
    · simp only [Category.assoc, IsPullback.isoPullback_hom_fst, Iso.refl_hom, Category.comp_id]
      rw [← O.map_comp]
      have hm : m ≫ pullback.fst Q.hom v = pullback.fst P.hom v ≫ f.left :=
        pullback.lift_fst _ _ _
      change _ = (L P).isoPullback.hom ≫ pullback.lift _ _ _ ≫ _
      have hn' : n ≫ pullback.fst (O.map Q.hom) w = pullback.fst (O.map P.hom) w ≫ O.map f.left :=
        pullback.lift_fst _ _ _
      change O.map (m ≫ pullback.fst Q.hom v) =
        (L P).isoPullback.hom ≫ n ≫ pullback.fst (O.map Q.hom) w
      rw [hn', ← Category.assoc, (L P).isoPullback_hom_fst]
      simp only [Iso.refl_hom, Category.comp_id]
      exact (congrArg O.map hm).trans (O.map_comp _ _)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change simplicialGeometricWeakEquivalences n
  apply (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (L P).isoPullback.hom n).1
  rw [← hn, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso,
    simplicialGeometricWeakEquivalences_opFunctor_map_iff]
  exact h v

private abbrev overPointedRight {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :=
  Over.mk (pullback.snd (opFunctor.map pointedSpacesProjection) (oppositeDiagram f))

private theorem unop_oppositeDiagram {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :
    opFunctor.map (oppositeDiagram f) ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom = f := by
  let O := opFunctor.{u+1}
  let e := opFunctorCompOpFunctorIso.{u+1}
  let k : Lift.obj A ⟶ O.obj (Lift.obj A.op) := Lift.map (opFunctorCompOpFunctorIso.app A).inv
  change O.map (k ≫ O.map f) ≫ _ = _
  rw [O.map_comp k (O.map f), Category.assoc]
  have he := e.hom.naturality f
  change (e.app (Lift.obj A.op)).hom ≫ f = O.map (O.map f) ≫ (e.app spaces.{u}).hom at he
  rw [← he, ← Category.assoc]
  rfl

private def reversePointedIso {A : SSet.{u}} (f : Lift.obj A.op ⟶ spaces.{u}) :
    (Over.post opFunctor).obj (overPointedRight f) ≅
      Over.mk (pullback.snd pointedSpacesProjection f) := by
  let O := opFunctor.{u + 1}
  let : O.IsEquivalence := opEquivalence.isEquivalence_functor
  let e := opFunctorCompOpFunctorIso.{u + 1}
  have hb := unop_oppositeDiagram f
  let sq := ((IsPullback.of_hasPullback (O.map pointedSpacesProjection) (oppositeDiagram f)).map O).of_iso
    (Iso.refl _) (e.app _) (Iso.refl _) (e.app _)
    (Category.id_comp _).symm (Category.id_comp _).symm
    (e.hom.naturality pointedSpacesProjection) (hb.trans (Category.id_comp _).symm)
  exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
private theorem densityIndex_op_apex_equivalence {A : SSet.{u}}
    {F G : (printedPresheaves A) _⦋0⦌}
    (h : AreHomotopic (printedPresheafMap A F) (printedPresheafMap A G)) :
    LeftFibrationCovariantZigzag
      (Over.mk (opFunctor.map (printedYonedaDensityProjection A F)))
      (Over.mk (opFunctor.map (printedYonedaDensityProjection A G))) := by
  classical
  let K := Lift.obj A.op
  let Z := printedPresheaves A
  let : (functorSimplicialSet (Lift.obj A.op) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory K spaces.{u}
  obtain ⟨e, h₀, h₁, hi⟩ := (areHomotopic_iff_exists_equivalenceEdge _ _).1 h
  let e' := yonedaEquiv.symm e
  have he : Nonempty (SSet.Edge.mk' (yonedaEquiv e')).InvStruct := by
    rw [Equiv.apply_symm_apply]
    exact (isIso_homMk_iff_nonempty_invStruct _).1 hi
  let y := printedYonedaEmbedding A
  let M := PointwiseKanExtension.relativeLink y e'
  let p := PointwiseKanExtension.linkProjection y e'
  have hp : rightFibrations p :=
    rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _))
  have hEndpoint (b : Fin 2) (W : Z _⦋0⦌) (hW : stdSimplex.δ b ≫ e' = SSet.const W) :
      LeftFibrationCovariantZigzag (Over.mk (opFunctor.map p))
        (Over.mk (opFunctor.map (printedYonedaDensityProjection A W))) := by
    let l := PointwiseKanExtension.linkRestriction y (stdSimplex.δ b) hW
    have hl : trivialKanFibrations l := by
      have hl' (τ : (Δ[0] : SSet.{u + 1}) ⟶ Z) (hτ : stdSimplex.δ b ≫ e' = τ) :
          trivialKanFibrations (PointwiseKanExtension.linkRestriction y (stdSimplex.δ b) hτ) := by
        subst τ
        exact PointwiseKanExtension.trivialKanFibrations_linkRestrict_equivalenceEdge y e' he b
      exact hl' _ hW
    let r : Over.mk (opFunctor.map p) ⟶
        Over.mk (opFunctor.map (printedYonedaDensityProjection A W)) := Over.homMk (opFunctor.map l)
      (show opFunctor.map l ≫ opFunctor.map (printedYonedaDensityProjection A W) = opFunctor.map p by
        rw [← opFunctor.map_comp]
        exact opFunctor.congr_map (PointwiseKanExtension.linkRestriction_projection ..))
    refine Relation.EqvGen.rel _ _ ⟨(rightFibrations_iff_op_leftFibrations _).1 hp,
      (rightFibrations_iff_op_leftFibrations _).1 (rightFibrations.pullback_snd _ _
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))), r, ?_⟩
    apply covariantHEquivalences_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (trivialKanFibrations_op_iff l).2 hl
  have hF : stdSimplex.δ 1 ≫ e' = SSet.const F := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e') =
      (SSet.yonedaEquiv (X := functorSimplicialSet (Lift.obj A.op) spaces.{u})) (SSet.const F)
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact h₀.trans (by
      rw [SSet.yonedaEquiv_const, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact Equiv.apply_symm_apply _ _)
  have hG : stdSimplex.δ 0 ≫ e' = SSet.const G := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e') =
      (SSet.yonedaEquiv (X := functorSimplicialSet (Lift.obj A.op) spaces.{u})) (SSet.const G)
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact h₁.trans (by
      rw [SSet.yonedaEquiv_const, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact Equiv.apply_symm_apply _ _)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hEndpoint 1 F hF)) (hEndpoint 0 G hG)

set_option backward.isDefEq.respectTransparency false in
private def modelSlice_classifierIso {A : SSet.{u}} (P : SimplicialPresheaf (Real.obj A)) :
    (Over.pullback (modelOverBase P)).obj (vertexOver (modelApex P)) ≅
      overPointedRight (printedPresheafMap A (modelPresheaf P)) := by
  let E := modelCategory P
  let a : E := SimplicialPresheaf.Correspondence.apex (enlargedDiagram P)
  let b := modelOverBase P
  let e := coherentYonedaLiftNerveIso E
  let z := coherentUnstraighteningNervePoint (coherentYonedaLiftObject a)
  let r : (Δ[0] : SSet.{u + 1}) ⟶ Lift.obj (Nerve.obj E) := SSet.const (modelApex P)
  let φ := (coherentRealizationAdjunction.homEquiv _ _).symm (b ≫ e.hom)
  have hz : r ≫ e.hom = z := by
    rw [SSet.const_comp]
    apply congrArg SSet.const
    apply (coherentNerveVertexEquiv (coherentYonedaLift E)).injective
    change coherentNerveVertexEquiv (coherentYonedaLift E)
        (e.hom.app (op ⦋0⦌) (modelApex P)) =
      coherentNerveVertexEquiv (coherentYonedaLift E)
        ((coherentNerveVertexEquiv (coherentYonedaLift E)).symm (coherentYonedaLiftObject a))
    rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let j := simplicialOvercategoryIsoShared r ≪≫ ambientOvercategoryIso e r z hz ≪≫
    (simplicialOvercategoryIsoShared z).symm
  have hj : j.hom ≫ simplicialOvercategoryProjection z = simplicialOvercategoryProjection r ≫ e.hom := by
    have h := (simplicialOvercategoryIsoShared z).inv_comp_eq.2
      (simplicialOvercategoryIsoShared_projection z).symm
    dsimp only [j, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, h, ambientOvercategoryIso_hom _ _ _ hz,
      Category.assoc, leftJoinExtensions_transport_projection, leftJoinExtensionsPostcomp_projection,
      ← Category.assoc, simplicialOvercategoryIsoShared_projection]
    exact hz
  have hb := (Equiv.apply_symm_apply (coherentRealizationAdjunction.homEquiv (Lift.obj A)
    (coherentYonedaLift E)) (b ≫ e.hom)).symm
  let sq := (IsPullback.of_hasPullback (simplicialOvercategoryProjection r) b).of_iso
    (Iso.refl _) j (Iso.refl _) e (Category.id_comp _).symm (Category.comp_id _).symm hj.symm
    (hb.trans (Category.id_comp _).symm)
  let T : Over (Lift.obj A) := coherentUnstraightening φ (coherentYonedaLiftObject a)
  let L : (Over.pullback b).obj (vertexOver (modelApex P)) ≅ T :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  let hK (x : E) := model_locallyKan P x a
  have hf : coherentRepresentableOppositeSpacesDiagram φ a hK =
      oppositeDiagram (printedPresheafMap A (modelPresheaf P)) := by
    unfold coherentRepresentableOppositeSpacesDiagram
    rw [coherentRealizationAdjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    simp only [Category.assoc, liftedToOppositeSpaces, Iso.trans_hom]
    rw [reassoc_of% liftedRepresentableNerve a hK, opposite_modelPresheaf]
    rfl
  let U := fun g : Lift.obj A ⟶ spaces.{u}.op ↦
    Over.mk (pullback.snd (opFunctor.map pointedSpacesProjection) g)
  exact L ≪≫ coherentRepresentableOppositeSpacesDiagramIso φ a hK ≪≫ eqToIso (congrArg U hf)

set_option backward.isDefEq.respectTransparency false in
private def densityModelIso {A : SSet.{u}} (P : SimplicialPresheaf (Real.obj A)) :
    (Over.pullback (modelOverBase P ≫ modelToPresheaves P)).obj (vertexOver (modelPresheaf P)) ≅
      Over.mk (printedYonedaDensityProjection A (modelPresheaf P)) := by
  let L : ∀ b : Lift.obj A ⟶ printedPresheaves A, Over (Lift.obj A) :=
    fun b ↦ (Over.pullback b).obj (vertexOver (modelPresheaf P))
  suffices h : L (printedYonedaEmbedding A) ≅ Over.mk (printedYonedaDensityProjection A (modelPresheaf P)) by
    exact (eqToIso (congrArg L (modelToPresheaves_on_base P))) ≪≫ h
  exact Iso.refl _

set_option backward.isDefEq.respectTransparency false in
private theorem model_density_classifier_zigzag {A : SSet.{u}}
    (P : SimplicialPresheaf (Real.obj A)) :
    LeftFibrationCovariantZigzag (Over.mk (opFunctor.map (printedYonedaDensityProjection A (modelPresheaf P))))
      (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap A (modelPresheaf P)))) := by
  let f := printedPresheafMap A (modelPresheaf P)
  let H : Over (Lift.obj A) ⥤ Over (Lift.obj A.op) := Over.post (opFunctor.{u + 1})
  let e := H.mapIso (modelSlice_classifierIso P) ≪≫ reversePointedIso f
  let j := H.mapIso (densityModelIso P)
  let m := modelSliceMap (modelToPresheaves P) (modelOverBase P) (modelApex P)
  have hM : ∀ v : (Δ[0] : SSet.{u + 1}) ⟶ Lift.obj A,
      simplicialGeometricWeakEquivalences ((Over.pullback v).map m).left :=
    modelSliceMap_geometric _ _ _ (modelToPresheaves_geometric P)
  have hd : leftFibrations (opFunctor.map (printedYonedaDensityProjection A (modelPresheaf P))) :=
    (rightFibrations_iff_op_leftFibrations _).1
      (rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryProjection _)))
  have hf := leftFibrations.pullback_snd pointedSpacesProjection f leftFibrations_pointedSpacesProjection
  have transfer {S : SSet.{u + 1}} {P Q : Over S} (e : P ≅ Q) (hq : leftFibrations Q.hom) :
      leftFibrations P.hom :=
    (leftFibrations.arrow_mk_iso_iff (Arrow.isoMk ((Over.forget S).mapIso e) (Iso.refl _) (by simp))).2 hq
  have hz := LeftFibrationCovariantZigzag.of_vertexFibres (H.map m) (transfer e hf) (transfer j hd)
    (opOverMap_geometric m hM)
  exact Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso j.symm (transfer j hd))
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz) (LeftFibrationCovariantZigzag.of_iso e hf))

private theorem areHomotopic_of_pointwise_invertible_cylinder {K Z : SSet.{u}}
    [Z.Quasicategory] {f g : K ⟶ Z} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ Z)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (h : ∀ x : K _⦋0⦌, Nonempty (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫ H))).InvStruct) :
    AreHomotopic f g := by
  let e := SSet.yonedaEquiv (curry H)
  apply (areHomotopic_iff_exists_equivalenceEdge f g).2
  refine ⟨e, ?_, ?_, (PointwiseIsomorphisms.isIso_homMk_iff (Edge.mk' e)).2 fun x ↦ ?_⟩
  · rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    change ((ihom K).obj Z).δ 1 e = _
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry H) =
      SSet.yonedaEquiv (functionSpaceDiagramPoint f)
    apply congrArg SSet.yonedaEquiv
    rw [← curry_natural_left, whiskerLeft_δ_source, Category.assoc, h₀, curry_fst]
  · rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    change ((ihom K).obj Z).δ 0 e = _
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry H) =
      SSet.yonedaEquiv (functionSpaceDiagramPoint g)
    apply congrArg SSet.yonedaEquiv
    rw [← curry_natural_left, whiskerLeft_δ_target, Category.assoc, h₁, curry_fst]
  · apply (isIso_homMk_iff_nonempty_invStruct _).2
    obtain ⟨i⟩ := h x
    refine ⟨i.ofEq ?_⟩
    have he : curry H ≫ PointwiseIsomorphisms.evaluation K Z x = intervalEdge x ≫ H := by
      rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
        SSet.comp_const, Category.comp_id]
      have he' : lift (SSet.const x) (curry H) = intervalEdge x ≫ (K ◁ curry H) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge]
      rw [he', Category.assoc, whiskerLeft_curry_ihom_ev_app]
    change (PointwiseIsomorphisms.evaluation K Z x).app _ e =
      SSet.yonedaEquiv (intervalEdge x ≫ H)
    rw [← he, SSet.yonedaEquiv_comp]

private theorem areHomotopic_opposite_of_pointwise_invertible_cylinder {K Z : SSet.{u}}
    [Z.op.Quasicategory] {f g : K ⟶ Z} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ Z)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (h : ∀ x : K _⦋0⦌, Nonempty (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫ H))).InvStruct) :
    AreHomotopic (opFunctor.map g) (opFunctor.map f) := by
  let H' := (oppositePrismIso K).hom ≫ opFunctor.map H
  apply areHomotopic_of_pointwise_invertible_cylinder H'
  · change intervalFace K.op 0 ≫ ((oppositePrismIso K).hom ≫ opFunctor.map H) = _
    rw [← Category.assoc, oppositePrismIso_face, ← Functor.map_comp]
    exact opFunctor.congr_map h₁
  · change intervalFace K.op 1 ≫ ((oppositePrismIso K).hom ≫ opFunctor.map H) = _
    rw [← Category.assoc, oppositePrismIso_face, ← Functor.map_comp]
    exact opFunctor.congr_map h₀
  · intro x
    change Nonempty (Edge.mk' (SSet.yonedaEquiv
      (intervalEdge x ≫ (oppositePrismIso K).hom ≫ opFunctor.map H))).InvStruct
    rw [← Category.assoc, oppositePrismIso_edge, ← opEdgeMap_comp, opEdgeMap, yonedaEquiv_opEdgeMap]
    exact nonempty_invStruct_op _ (h (SSet.opObjEquiv x))

open SimplicialPresheaf.Transformation (mapValue)

private theorem label_map_transport {B : SmallSimplicialCategory.{u}}
    (L : EnrichedFunctor SSet.{u} B (KanCat.{u}ᵒᵖ)) {a b x y : B}
    (hx : a = x) (hy : b = y) :
    L.map a b ≫ eqToHom (by rw [hx, hy]) =
      eqToHom (by rw [hx, hy]) ≫ L.map x y := by
  subst x
  subst y
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem diagramLabelCylinder_vertical_invertible {B : SmallSimplicialCategory.{u}}
    {P Q : SimplicialPresheaf B}
    (hp : ∀ x, (P.value x).KanComplex) (hq : ∀ x, (Q.value x).KanComplex)
    (α : P.Transformation Q) (x : B) (hα : simplicialGeometricWeakEquivalences (mapValue α x)) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv (intervalEdge
      (ULift.up ((coherentNerveVertexEquiv B).symm x)) ≫ diagramLabelCylinder hp hq α))).InvStruct := by
  let b := coherentCollageBridge (𝟙 B) x
  let L := diagramCollageLabel hp hq α
  let F := SSet.yonedaEquiv b.val
  let σ := F.comp SSet.{u} L
  have hσ : SSet.yonedaEquiv
      (intervalEdge (ULift.up ((coherentNerveVertexEquiv B).symm x)) ≫ diagramLabelCylinder hp hq α) = σ := by
    rw [diagramLabelCylinder_vertical]
    rfl
  let s := SimplicialEnrichedCollage.source (𝟙 B) x
  let t := SimplicialEnrichedCollage.target (𝟙 B) x
  have hs : F.obj coherentIntervalSource.{u} = s :=
    (coherentNerveEdge_source b.val).symm.trans b.property.1
  have ht : F.obj coherentIntervalTarget.{u} = t :=
    (coherentNerveEdge_target b.val).symm.trans b.property.2
  let X : KanCat.{u} := ⟨P.value x, hp x⟩
  let Y : KanCat.{u} := ⟨Q.value x, hq x⟩
  have hs' : σ.obj coherentIntervalSource.{u} = op Y := congrArg L.obj hs
  have ht' : σ.obj coherentIntervalTarget.{u} = op X := congrArg L.obj ht
  have hPoint : coherentIntervalPathIso.{u}.hom ≫ RightMappingComparison.homMap F hs ht =
      SimplicialEnrichedCollage.mixedEdge (𝟙 B) x := by
    apply (SSet.unitHomEquiv _).injective
    exact (coherentNerveEdgeEquiv_apply b).symm.trans
      (coherentNerveEdgeEquiv_coherentCollageBridge (𝟙 B) x)
  have hcomp : coherentIntervalPathIso.{u}.hom ≫ (σ.map _ _ ≫ eqToHom (show
      (σ.obj coherentIntervalSource.{u} ⟶[SSet.{u}] σ.obj coherentIntervalTarget.{u}) =
      (op Y ⟶[SSet.{u}] op X) by rw [hs', ht'])) = curry' (mapValue α x) := by
    change coherentIntervalPathIso.{u}.hom ≫ (F.map _ _ ≫ L.map _ _) ≫ eqToHom _ = _
    rw [Category.assoc, label_map_transport L hs ht, ← Category.assoc (F.map _ _),
      ← Category.assoc, show (F.map _ _ ≫ eqToHom _) = RightMappingComparison.homMap F hs ht from rfl,
      hPoint]
    exact (SimplicialEnrichedCollage.mixedEdge_desc (𝟙 B) (coherentKanPresheafLabel Q hq)
      (coherentKanPresheafLabel P hp) (oppositeLabelTransformation hp hq α) x).trans
      (curry'_uncurry' _).symm
  rw [hσ]
  apply invStruct_oppositeKanNerveEdge_of_geometricWeakEquivalence σ hs' ht' (mapValue α x) hα
  exact congrArg (SSet.unitHomEquiv _) hcomp

set_option backward.isDefEq.respectTransparency false in
private theorem originalDiagramComparisonCylinder_vertical_invertible {A : SSet.{u}}
    (f : Lift.obj A.op ⟶ spaces.{u}) (x : (Lift.obj A) _⦋0⦌) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫
      originalDiagramComparisonCylinder f))).InvStruct := by
  let g := Lift.map (coherentRealizationAdjunction.unit.app A)
  have hl : intervalEdge x ≫ (g ▷ (Δ[1] : SSet.{u+1})) =
      intervalEdge (g.app (op ⦋0⦌) x) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [intervalEdge, SSet.const_comp]
  rw [originalDiagramComparisonCylinder, ← Category.assoc, ← Category.assoc, hl, Category.assoc,
    SSet.yonedaEquiv_comp]
  let P := originalDiagram f
  let z := (g.app (op ⦋0⦌) x).down
  let a := coherentNerveVertexEquiv (Real.obj A) z
  have hz : ULift.up ((coherentNerveVertexEquiv (Real.obj A)).symm a) = g.app (op ⦋0⦌) x := by
    exact congrArg ULift.up ((coherentNerveVertexEquiv (Real.obj A)).symm_apply_apply z)
  rw [← hz]
  obtain ⟨i⟩ := diagramLabelCylinder_vertical_invertible (presheafOfLabel_kan (originalLabel f))
    (expandedDiagram_kan P) (expandedDiagramUnit P) a (expandedDiagramUnit_weakEquivalence P a)
  exact ⟨(i.map (simplicialNerveOppositeIso KanCat.{u}).inv).ofEq rfl⟩

private theorem originalDiagramComparison_areHomotopic {A : SSet.{u}}
    (f : Lift.obj A.op ⟶ spaces.{u}) :
    AreHomotopic (printedPresheafMap A (modelPresheaf (originalDiagram f))) f := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : spaces.{u}.op.op.Quasicategory := quasicategory_op
  have h := areHomotopic_opposite_of_pointwise_invertible_cylinder
    (originalDiagramComparisonCylinder f) (originalDiagramComparisonCylinder_zero f)
    (originalDiagramComparisonCylinder_one f) (originalDiagramComparisonCylinder_vertical_invertible f)
  have h' := h.symm.comp_right (opFunctorCompOpFunctorIso.app spaces.{u}).hom
  rwa [unop_oppositeDiagram, unop_oppositeDiagram] at h'

/-- The opposite of the literal Yoneda density projection is related over the
lifted original opposite base to the pointed-space classifier of the given
presheaf. -/
theorem printedYonedaDensity_classifierComparison {A : SSet.{u}}
    (F : (printedPresheaves A) _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (opFunctor.map (printedYonedaDensityProjection A F)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap A F))) := by
  let h := originalDiagramComparison_areHomotopic (printedPresheafMap A F)
  exact Relation.EqvGen.trans _ _ _ (densityIndex_op_apex_equivalence h.symm)
    (Relation.EqvGen.trans _ _ _
      (model_density_classifier_zigzag (originalDiagram (printedPresheafMap A F)))
      (pointedSpacesPullback_zigzag_of_areHomotopic h))

end SliceComparison

end

end HigherToposTheory.IndDensityClassifierComparison

namespace HigherToposTheory

/-- The literal Yoneda density index is κ-filtered exactly for the Ind-objects
of the original presheaf quasicategory. -/
theorem isKappaFiltered_printedYonedaDensityIndex_iff_isIndObject
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    {F : (printedPresheaves C) _⦋0⦌} :
    IsKappaFiltered (printedYonedaDensityIndex C F) κ ↔ IsIndObject C κ F :=
  isKappaFiltered_densityIndex_iff_of_classifierComparison
    (IndDensityClassifierComparison.printedYonedaDensity_classifierComparison F)

/-- An Ind-object has a filtered literal Yoneda density index. -/
theorem IsIndObject.isKappaFiltered_printedYonedaDensityIndex
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    {F : (printedPresheaves C) _⦋0⦌} (h : IsIndObject C κ F) :
    IsKappaFiltered (printedYonedaDensityIndex C F) κ :=
  isKappaFiltered_printedYonedaDensityIndex_iff_isIndObject.2 h

/-- HTT Corollary 5.3.5.4, (2) ↔ (1). An Ind-object is a small κ-filtered
colimit of literal Yoneda representables. Its own Yoneda density cone gives
the presentation. -/
theorem isIndObject_iff_hasFilteredYonedaPresentation
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    {F : (printedPresheaves C) _⦋0⦌} :
    IsIndObject C κ F ↔ HasFilteredYonedaPresentation C κ F :=
  ⟨fun h ↦ hasFilteredYonedaPresentation_of_densityIndex
    h.isKappaFiltered_printedYonedaDensityIndex, HasFilteredYonedaPresentation.isIndObject⟩

/-- HTT Corollary 5.3.5.4, (2) ↔ (3). If the original source admits κ-small
colimits, Ind membership is equivalent to preservation of κ-small limits
by the original presheaf. -/
theorem isIndObject_iff_preservesPrintedPresheafKappaSmallLimits
    {C : SSet.{u}} {κ : Cardinal.{v}} {F : (printedPresheaves C) _⦋0⦌}
    (hC : IsKappaClosed C κ) :
    IsIndObject C κ F ↔ PreservesPrintedPresheafKappaSmallLimits C κ F :=
  isIndObject_iff_preservesPrintedPresheafKappaSmallLimits_of_classifierComparison
    hC (IndDensityClassifierComparison.printedYonedaDensity_classifierComparison F)

end HigherToposTheory
