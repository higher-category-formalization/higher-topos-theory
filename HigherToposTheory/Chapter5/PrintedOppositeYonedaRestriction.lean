module

public import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
public import HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter1.EnrichedExponentialComparison
import HigherToposTheory.Chapter2.CoherentPresheafCorrespondence
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.RepresentableCollage
import HigherToposTheory.Chapter2.HFinalContractibility
import HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter2.TopologicalNerveCounit
import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import LeanFormalizations.Quasicategories.PointJoinFaceIndices
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.TwoVariableOpposite
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CoherentCovariantEmbedding
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.AbsolutePointKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CollageMappingSpan
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FullSubcategoryComma
import HigherToposTheory.Chapter4.GeneralLeftKanExtension
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertex
import all HigherToposTheory.Chapter4.RelativeColimits
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.Quasicategories.RightExactInitialVertices
import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda

/-!
# Representable restriction along the opposite Yoneda embedding

[HTT Lemma 5.5.2.1, printed pp. 462–463](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=480),
with the [variance correction](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3181).

The coherent label of the given presheaf is transported along the
realization–singular presentation. Adjoining a presheaf apex produces the
represented mapping family with the prescribed action on its full base.
Restriction to the old block compares the maps out of the original
representables. The pointwise Kan-replacement unit then compares the apex
with the original presheaf, and lifting to the common value universe
identifies both pointed-classifier pullbacks.
-/

open CategoryTheory BraidedCategory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+1,u}
private abbrev N := simplicialNerveFunctor.{u}

section StrictLabel

set_option maxHeartbeats 600000

private abbrev UL (A : SSet.{u}) : SSet.{u+1} := (SSet.uliftFunctor.{u+1,u}).obj A

variable {A : SSet.{u}} {D : Type (u+1)} [Category.{u} D] [SimplicialCategory D]
  (b : UL A ⟶ SimplicialNerve.{u,u+1} D)

private def diagramObject (b : UL A ⟶ SimplicialNerve.{u,u+1} D) (x : A _⦋0⦌) : D :=
  simplicialNerveVertexEquiv.{u,u+1} D (b.app (op ⦋0⦌) (ULift.up x))

@[reducible] private def relabeledDiagramObjects (_ : UL A ⟶ SimplicialNerve.{u,u+1} D) := A _⦋0⦌

set_option backward.isDefEq.respectTransparency false in
private instance diagramEnrichment : EnrichedCategory SSet.{u} (relabeledDiagramObjects (D := D) b) where
  Hom x y := diagramObject b x ⟶[SSet.{u}] diagramObject b y
  id x := eId SSet.{u} (diagramObject b x)
  comp x y z := eComp SSet.{u} (diagramObject b x) (diagramObject b y) (diagramObject b z)
  id_comp x y := by
    simpa only using e_id_comp SSet.{u} (diagramObject b x) (diagramObject b y)
  comp_id x y := by
    simpa only using e_comp_id SSet.{u} (diagramObject b x) (diagramObject b y)
  assoc w x y z := by
    simpa only using e_assoc SSet.{u} (diagramObject b w) (diagramObject b x)
      (diagramObject b y) (diagramObject b z)

private abbrev diagramTarget (b : UL A ⟶ SimplicialNerve.{u,u+1} D) : SmallSimplicialCategory.{u} :=
  @EnrichedCat.of SSet.{u} _ _ (relabeledDiagramObjects (D := D) b) (diagramEnrichment b)

private def diagramInclusion : EnrichedFunctor SSet.{u} (diagramTarget (D := D) b) D where
  obj := diagramObject b
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} (diagramObject b x) (diagramObject b y) (diagramObject b z) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} (diagramObject b x) (diagramObject b y) (diagramObject b z)
    rw [tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]

private abbrev simplexOperator {d : SimplexCategory} (i : SimplicialThickening (ULift.{u} (Fin (d.len + 1)))) :
    ⦋0⦌ ⟶ d := SimplexCategory.const _ _ i.as.down

private abbrev simplexVertex {d : SimplexCategory} (a : A.obj (op d))
    (i : SimplicialThickening (ULift.{u} (Fin (d.len + 1)))) : A _⦋0⦌ :=
  A.map (simplexOperator i).op a

private theorem simplexVertex_naturality {d e : SimplexCategory} (θ : e ⟶ d)
    (a : A.obj (op d)) (i : SimplicialThickening (ULift.{u} (Fin (e.len + 1)))) :
    simplexVertex (A.map θ.op a) i =
      simplexVertex a ⟨⟨θ.toOrderHom i.as.down⟩⟩ := by
  change (A.map (simplexOperator i).op) ((A.map θ.op) a) = _
  rw [← types_comp_apply, ← A.map_comp, ← op_comp]
  rfl

private abbrev originalSimplex (b : UL A ⟶ SimplicialNerve.{u,u+1} D)
    {d : SimplexCategory} (a : A.obj (op d)) :
    EnrichedFunctor SSet.{u} (cosimplicialThickening.{u}.obj d) D :=
  b.app (op d) (ULift.up a)

set_option backward.isDefEq.respectTransparency false in
private theorem originalSimplex_obj {d : SimplexCategory} (a : A.obj (op d))
    (i : SimplicialThickening (ULift.{u} (Fin (d.len + 1)))) :
    diagramObject b (simplexVertex a i) = (originalSimplex b a).obj i := by
  have h := congrArg (fun k : (UL A).obj (op d) ⟶ _ ↦ k (ULift.up a))
    (b.naturality (simplexOperator i).op)
  change b.app (op ⦋0⦌) (ULift.up (simplexVertex a i)) =
    (cosimplicialThickening.map (simplexOperator i)).comp SSet.{u} (originalSimplex b a) at h
  exact congrArg (simplicialNerveVertexEquiv.{u,u+1} D) h

private theorem transport_id {x y : D} (h : x = y) :
    eId SSet.{u} x ≫ eqToHom (congrArg (fun t : D ↦ (t ⟶[SSet.{u}] t)) h) =
      eId SSet.{u} y := by
  subst y
  simp

private theorem transport_comp {x y z x' y' z' : D}
    (hx : x = x') (hy : y = y') (hz : z = z') :
    eComp SSet.{u} x y z ≫ eqToHom (by rw [hx, hz]) =
      (eqToHom (by rw [hx, hy]) ⊗ₘ eqToHom (by rw [hy, hz])) ≫
        eComp SSet.{u} x' y' z' := by
  subst x'
  subst y'
  subst z'
  simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]

private def diagramSimplex {d : SimplexCategory} (a : A.obj (op d)) :
    cosimplicialThickening.obj d ⟶ diagramTarget (D := D) b where
  obj := simplexVertex a
  map i j := (originalSimplex b a).map i j ≫
    eqToHom (by
      change ((originalSimplex b a).obj i ⟶[SSet.{u}] (originalSimplex b a).obj j) =
        (diagramObject b (simplexVertex a i) ⟶[SSet.{u}] diagramObject b (simplexVertex a j))
      exact congrArg₂ (fun x y : D ↦ x ⟶[SSet.{u}] y)
        (originalSimplex_obj b a i).symm (originalSimplex_obj b a j).symm)
  map_id i := by
    rw [← Category.assoc, (originalSimplex b a).map_id]
    obtain h := originalSimplex_obj b a i
    exact transport_id h.symm
  map_comp i j k := by
    have hi := originalSimplex_obj b a i
    have hj := originalSimplex_obj b a j
    have hk := originalSimplex_obj b a k
    let F := originalSimplex b a
    change eComp SSet.{u} i j k ≫ F.map i k ≫ eqToHom _ =
      ((F.map i j ≫ eqToHom _) ⊗ₘ (F.map j k ≫ eqToHom _)) ≫
        eComp SSet.{u} (diagramObject b (simplexVertex a i)) (diagramObject b (simplexVertex a j))
          (diagramObject b (simplexVertex a k))
    rw [← Category.assoc, F.map_comp, ← tensorHom_comp_tensorHom_assoc]
    exact congrArg ((F.map i j ⊗ₘ F.map j k) ≫ ·) (transport_comp hi.symm hj.symm hk.symm)

private theorem cancel_eqToHom {X Y Z : SSet.{u}} (g : X ⟶ Y) (e : Y = Z) (e' : Z = Y) :
    (g ≫ eqToHom e) ≫ eqToHom e' = g := by
  subst Z
  simp

private theorem diagramSimplex_inclusion {d : SimplexCategory} (a : A.obj (op d)) :
    (diagramSimplex b a).comp SSet.{u} (diagramInclusion b) = originalSimplex b a := by
  refine EnrichedFunctor.ext SSet.{u} (originalSimplex_obj b a) (fun i j ↦ ?_)
  change (((originalSimplex b a).map i j ≫ eqToHom _) ≫ 𝟙 _) ≫ eqToHom _ = _
  rw [Category.comp_id]
  exact cancel_eqToHom _ _ _

private theorem diagramInclusion_cancel {T : SmallSimplicialCategory.{u}}
    {F G : T ⟶ diagramTarget (D := D) b} (h : ∀ x, F.obj x = G.obj x)
    (he : F.comp SSet.{u} (diagramInclusion b) = G.comp SSet.{u} (diagramInclusion b)) :
    F = G := by
  obtain ⟨f, m, hi, hc⟩ := F
  obtain ⟨g, n, hi', hc'⟩ := G
  change ∀ x, f x = g x at h
  obtain rfl := funext h
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change m x y ≫ eqToHom (by rfl) = n x y
  rw [eqToHom_refl, Category.comp_id]
  have hm := eq_of_heq (EnrichedFunctor.mk.inj he).2
  have hxy := congrFun (congrFun hm x) y
  change m x y ≫ 𝟙 _ = n x y ≫ 𝟙 _ at hxy
  simpa only [Category.comp_id] using hxy

set_option backward.isDefEq.respectTransparency false in
private def diagramRelabeling : A ⟶ N.{u}.obj (diagramTarget (D := D) b) where
  app _ := ↾fun a ↦ diagramSimplex b a
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro a
    change diagramSimplex b (A.map θ a) =
      cosimplicialThickening.map θ.unop ≫ diagramSimplex b a
    apply diagramInclusion_cancel
    · exact simplexVertex_naturality θ.unop a
    · change (diagramSimplex b (A.map θ a)).comp SSet.{u} (diagramInclusion b) =
        ((cosimplicialThickening.map θ.unop).comp SSet.{u} (diagramSimplex b a)).comp SSet.{u} (diagramInclusion b)
      rw [HigherToposTheory.EnrichedFunctor.comp_assoc, diagramSimplex_inclusion, diagramSimplex_inclusion]
      exact congrArg (fun k : (UL A).obj d ⟶ _ ↦ k (ULift.up a)) (b.naturality θ)

private theorem diagramRelabeling_inclusion :
    U.{u}.map (diagramRelabeling b) ≫ liftedSimplicialNerveMap (diagramInclusion b) = b := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  exact diagramSimplex_inclusion b a.down

private def initialDiagramLabel :
    EnrichedFunctor SSet.{u} (coherentRealization.obj A) D :=
  (((coherentRealizationAdjunction.homEquiv A (diagramTarget b)).symm
      (diagramRelabeling b)) : coherentRealization.obj A ⟶ diagramTarget b).comp SSet.{u}
    (diagramInclusion b)

private theorem initialDiagramLabel_nerve :
    (SSet.uliftFunctor.{u+1,u}).map (coherentRealizationAdjunction.unit.app A) ≫
      liftedSimplicialNerveMap (initialDiagramLabel b) = b := by
  let t : coherentRealization.obj A ⟶ diagramTarget b :=
    (coherentRealizationAdjunction.homEquiv A (diagramTarget b)).symm (diagramRelabeling b)
  have ht : coherentRealizationAdjunction.unit.app A ≫ simplicialNerveFunctor.map t =
      diagramRelabeling b := by
    exact (coherentRealizationAdjunction.homEquiv_unit A (diagramTarget b) t).symm.trans
      (Equiv.apply_symm_apply _ _)
  have hComp : (SSet.uliftFunctor.{u+1,u}).map (simplicialNerveFunctor.map t) ≫
      liftedSimplicialNerveMap (diagramInclusion b) = liftedSimplicialNerveMap (initialDiagramLabel b) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    exact HigherToposTheory.EnrichedFunctor.comp_assoc a.down t (diagramInclusion b)
  rw [← hComp, ← Category.assoc, ← Functor.map_comp, ht, diagramRelabeling_inclusion]

end StrictLabel

private abbrev V := SSet.uliftFunctor.{u+2,u+1}

private def liftedOpposite (A : SSet.{u}) : (SSet.uliftFunctor.{u+1,u}).obj A.op ≅ ((SSet.uliftFunctor.{u+1,u}).obj A).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

private def reversedPresheaf {A : SSet.{u}}
    (f : U.{u}.obj A.op ⟶ spaces.{u}) :
    U.{u}.obj A ⟶ SimplicialNerve (KanCat.{u}ᵒᵖ) :=
  U.{u}.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ (liftedOpposite A.op).hom ≫
    SSet.opFunctor.map f ≫ (simplicialNerveOppositeIso KanCat.{u}).hom

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private def underlyingPresheaf {B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} B KanCat.{u}ᵒᵖ) : SimplicialPresheaf B where
  obj x := (F.obj x.unop).unop.obj
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    change eComp SSet.{u} (C := Bᵒᵖ) x y z ≫ F.map z.unop x.unop =
      (F.map y.unop x.unop ⊗ₘ F.map z.unop y.unop) ≫
        eComp SSet.{u} (F.obj x.unop).unop.obj (F.obj y.unop).unop.obj (F.obj z.unop).unop.obj
    rw [← RelativeNerve.kanComposition, eComp_op_eq, Category.assoc, F.map_comp, eComp_op_eq,
      ← braiding_naturality_assoc]
    exact congrArg ((F.map y.unop x.unop ⊗ₘ F.map z.unop y.unop) ≫ ·)
      (SymmetricCategory.symmetry_assoc _ _ _)

private theorem underlyingPresheaf_kan {B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} B KanCat.{u}ᵒᵖ) (x : B) :
    ((underlyingPresheaf F).value x).KanComplex :=
  ((F.obj x).unop).property

private theorem underlyingPresheaf_label {B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} B KanCat.{u}ᵒᵖ) :
    coherentKanPresheafLabel (underlyingPresheaf F) (underlyingPresheaf_kan F) = F := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ by with_unfolding_all rfl) (fun x y ↦ ?_)
  exact Category.comp_id _

private def strictOriginalPresheaf {A : SSet.{u}} (f : U.{u}.obj A.op ⟶ spaces.{u}) :
    SimplicialPresheaf (coherentRealization.obj A) :=
  underlyingPresheaf (initialDiagramLabel (reversedPresheaf f))

private theorem strictOriginalPresheaf_nerve {A : SSet.{u}} (f : U.{u}.obj A.op ⟶ spaces.{u}) :
    U.{u}.map (coherentRealizationAdjunction.unit.app A) ≫ liftedSimplicialNerveMap
      (coherentKanPresheafLabel (strictOriginalPresheaf f)
        (underlyingPresheaf_kan (initialDiagramLabel (reversedPresheaf f)))) =
      reversedPresheaf f := by
  change _ ≫ liftedSimplicialNerveMap (coherentKanPresheafLabel
    (underlyingPresheaf (initialDiagramLabel (reversedPresheaf f))) _) = _
  rw [underlyingPresheaf_label, initialDiagramLabel_nerve]

section SingularDiagram

open Functor.LaxMonoidal (ε μ)

private abbrev K := cgGeometricRealization.{u} ⋙ cgSingular.{u}
private abbrev RS (B : SmallSimplicialCategory.{u}) :=
  (cgRealizationEnrichmentFunctor.{u} ⋙ cgSingularEnrichmentFunctor.{u}).obj B

@[reassoc]
private theorem replacement_braiding (X Y : SSet.{u}) :
    μ K.{u} X Y ≫ K.{u}.map (β_ X Y).hom =
      (β_ (K.{u}.obj X) (K.{u}.obj Y)).hom ≫ μ K.{u} Y X := by
  rw [← cancel_mono (Functor.Monoidal.μIso K.{u} Y X).inv]
  ext <;> simp [← Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private def oppositeSingularComparison (B : SmallSimplicialCategory.{u}) :
    EnrichedFunctor SSet.{u} (RS B)ᵒᵖ (TransportEnrichment K.{u} Bᵒᵖ) where
  obj x := x
  map _ _ := 𝟙 _
  map_id x := by
    let a : B := x.unop
    change (ε cgSingular ≫ cgSingular.map (ε cgGeometricRealization ≫
      cgGeometricRealization.map (eId SSet.{u} a))) ≫ 𝟙 _ =
      (ε K.{u}) ≫ K.{u}.map (eId SSet.{u} a)
    rw [Category.comp_id, Functor.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.comp_ε]
    rfl
  map_comp x y z := by
    change eComp SSet.{u} (C := (RS B)ᵒᵖ) x y z ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} (C := TransportEnrichment K.{u} Bᵒᵖ) x y z
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp, eComp_op_eq]
    let a : B := x.unop
    let b : B := y.unop
    let c : B := z.unop
    let H := (b ⟶[SSet.{u}] a)
    let J := (c ⟶[SSet.{u}] b)
    change (β_ (K.{u}.obj H) (K.{u}.obj J)).hom ≫ μ cgSingular _ _ ≫
      cgSingular.map (μ cgGeometricRealization J H ≫
        cgGeometricRealization.map (eComp SSet.{u} c b a)) =
      μ K.{u} H J ≫ K.{u}.map (eComp SSet.{u} (C := Bᵒᵖ) (op a) (op b) (op c))
    rw [Functor.map_comp, ← Category.assoc (μ cgSingular _ _), ← Functor.LaxMonoidal.comp_μ]
    rw [eComp_op_eq, Functor.map_comp]
    exact (replacement_braiding_assoc H J
      (K.{u}.map (eComp SSet.{u} c b a))).symm

private def singularPresheaf {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B) :
    SimplicialPresheaf (RS B) :=
  ((oppositeSingularComparison B).comp SSet.{u} (enrichedFunctorTransport K.{u} P)).comp SSet.{u}
    (enrichedFunctorOfExpComparison K.{u})

private theorem singularPresheaf_kan {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)
    (x : RS B) : ((singularPresheaf P).value x).KanComplex :=
  P.pointwiseKanReplacement_kanComplex x

set_option backward.isDefEq.respectTransparency false in
private theorem singularPresheaf_along_unit {B : SmallSimplicialCategory.{u}}
    (P : SimplicialPresheaf B) :
    ((NativeCoherentOpposite.opHom (cgEnrichmentAdjunction.unit.app B)).comp SSet.{u}
      (singularPresheaf P)) = P.pointwiseKanReplacement := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (cgGeometricRealizationAdjunction.unit.app (x ⟶[SSet.{u}] y) ≫
    ((𝟙 _ ≫ K.{u}.map (P.map x y)) ≫ enrichedExpComparison K.{u} (P.obj x) (P.obj y))) ≫ 𝟙 _ =
    P.pointwiseKanReplacement.map x y
  rw [Category.id_comp, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_map_enrichedExpComparison K.{u}
    (X := P.obj x) (Y := P.obj y) (P.map x y)]
  let v := P.pointwiseKanReplacement
  have hv : uncurry (v.map x y) = (β_ (v.value x.unop) (x ⟶[SSet.{u}] y)).hom ≫
      v.action y.unop x.unop := by
    unfold SimplicialPresheaf.action
    exact (SymmetricCategory.symmetry_assoc _ _ _).symm
  rw [hv, SimplicialPresheaf.pointwiseKanReplacement_action]
  rw [SimplicialPresheaf.action, Functor.map_comp]
  let X := P.obj x
  let H := (x ⟶[SSet.{u}] y)
  let e := cgGeometricRealizationAdjunction.unit.app H
  let v' := uncurry (P.map x y)
  change K.{u}.obj X ◁ e ≫ μ K.{u} X H ≫ K.{u}.map v' =
    (β_ (K.{u}.obj X) H).hom ≫ e ▷ K.{u}.obj X ≫ μ K.{u} H X ≫
      K.{u}.map (β_ H X).hom ≫ K.{u}.map v'
  rw [← braiding_naturality_right_assoc]
  apply congrArg (K.{u}.obj X ◁ e ≫ ·)
  calc
    μ K.{u} X H ≫ K.{u}.map v' =
        μ K.{u} X H ≫ K.{u}.map (β_ X H).hom ≫ K.{u}.map (β_ H X).hom ≫ K.{u}.map v' := by
      rw [← Functor.map_comp_assoc, SymmetricCategory.symmetry, K.{u}.map_id, Category.id_comp]
    _ = _ := replacement_braiding_assoc X H (K.{u}.map (β_ H X).hom ≫ K.{u}.map v')

end SingularDiagram

section InitialValue

private theorem spaces_initial_of_empty (X : KanCat.{u}) (hX : Limits.IsInitial X.obj) :
    LeanFormalizations.Quasicategories.IsInitial spaces.{u} (spaces.ofKan X) := by
  apply (LeanFormalizations.Quasicategories.isInitial_iff_rlp_monomorphisms_rightMappingSpace _).2
  intro y
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let T := (ihom X.obj).obj Y.obj
  have hTerm : IsTerminal T := by
    refine IsTerminal.ofUniqueHom
      (fun M ↦ curry ((hX.isInitialObj (tensorRight M) _).to Y.obj)) (fun M f ↦ ?_)
    apply uncurry_injective
    rw [uncurry_curry]
    exact (hX.isInitialObj (tensorRight M) _).hom_ext _ _
  let k := spacesInternalHomToRightMapping X Y
  have hk := simplicialGeometricWeakEquivalences_of_homotopyInverse
    (spacesInternalHomToRightMapping_homotopyInverse X Y)
  have hTerm' : IsTerminal (U.{u}.obj T) := hTerm.isTerminalObj U.{u} _
  let e := rightMappingSpaceIso (spaces.ofKan X) (spaces.ofKan Y)
  let S := LeanFormalizations.Quasicategories.rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y)
  let : S.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have h := simplicialGeometricWeakEquivalences.comp_mem k e.hom hk
    (MorphismProperty.of_isIso _ _)
  have hSource : IsWeaklyContractible (U.{u}.obj T) := by
    change simplicialGeometricWeakEquivalences (SSet.stdSimplex.isTerminalObj₀.from _)
    let : IsIso (SSet.stdSimplex.isTerminalObj₀.from (U.{u}.obj T)) :=
      isIso_of_isTerminal hTerm' SSet.stdSimplex.isTerminalObj₀ _
    exact MorphismProperty.of_isIso _ _
  exact rlp_monomorphisms_terminal_from_of_isWeaklyContractible S
    ((isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences h).1 hSource)

open PointwiseKanExtension in
private theorem pointwiseLeftKan_of_initial_outside
    {Q D : SSet.{u}} [Q.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty Q.HomotopyCategory) (G : Q ⟶ D)
    (hClosed : ∀ e : (Δ[1] : SSet.{u}) ⟶ Q,
      P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ e))) →
      P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e))))
    (hInitial : ∀ x : Q _⦋0⦌, ¬ P (SSet.HomotopyCategory.mk x) →
      LeanFormalizations.Quasicategories.IsInitial D (G.app (op ⦋0⦌) x)) :
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory Q P).ι ≫ G)
      (terminal.from D) (terminal.from Q) G := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  refine ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ ?_⟩
  by_cases hx : P (SSet.HomotopyCategory.mk x)
  · apply isRelativeColimitDiagram_inducedCommaCone_of_included
    change P (SSet.HomotopyCategory.mk
      (Q.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x))
    rw [SimplexCategory.const_eq_id, op_id, Q.map_id]
    exact hx
  · let q := SSet.yonedaEquiv.symm x
    have hEmpty : IsEmpty ((overcategoryFullSubcategory P q : SSet.{u}) _⦋0⦌) := by
      refine ⟨fun a ↦ hx ?_⟩
      have ha := hClosed (overcategoryPointEdge x a.val)
        ((mem_overcategoryFullSubcategory_obj_zero_iff_source P x a.val).1 a.property)
      rwa [overcategoryPointEdge_target, Equiv.apply_symm_apply] at ha
    obtain ⟨hEmpty'⟩ := (HigherToposTheory.nonempty_isInitial_iff_isEmpty (C := (overcategoryFullSubcategory P q :
      SSet.{u}))).2 hEmpty
    have hLink := hEmpty'.ofIso (overcategoryFullSubcategoryIso P q)
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ←
      HigherToposTheory.isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    apply (isColimitDiagram_iff_isInitial_of_isInitial hLink _).2
    rw [inducedCommaCone, ← Category.assoc, linkEvaluation_inr,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hInitial x hx

end InitialValue

set_option backward.isDefEq.respectTransparency false in
private theorem rightMappingSpaceMap_op_geometric {X Y : SSet.{u+1}} [X.Quasicategory]
    [Y.Quasicategory] (g : X ⟶ Y) (x y : X.op _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap g (SSet.opObjEquiv y) (SSet.opObjEquiv x))) :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap (SSet.opFunctor.map g) x y) := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  apply geometric_rightMappingSpaceMap_of_op (SSet.opFunctor.map g) x y
  let e := SSet.opFunctorCompOpFunctorIso
  have he : SSet.opFunctor.map (SSet.opFunctor.map g) ≫ (e.app Y).hom =
      (e.app X).hom ≫ g := e.hom.naturality g
  apply (geometric_rightMappingSpaceMap_iff_iso_square _ g (e.app X) (e.app Y) he _ _).2
  exact h

section Correspondence

open SimplicialPresheaf.Correspondence (asSCat inclusion old apex apexHomIsTerminal reverseHomIsInitial)
open NativeCoherentOpposite (opHom)

variable {B : SmallSimplicialCategory.{u}} (P : SimplicialPresheaf B)

private abbrev E := asSCat P
private abbrev Eop := NativeCoherentOpposite.O (E P)
private abbrev Bold : NativeCoherentOpposite.O B ⟶ Eop P := opHom (SimplicialPresheaf.Correspondence.inclusion P)

private theorem correspondence_kan
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) (hP : ∀ x, (P.value x).KanComplex) :
    ∀ x y : E P, (x ⟶[SSet.{u}] y).KanComplex := by
  rintro (x | x) (y | y)
  · change (𝟙_ SSet.{u}).KanComplex
    exact (rightFibrations_terminal_iff_kanComplex _).1 (by
      let : IsIso (terminal.from (𝟙_ SSet.{u})) :=
        isIso_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit terminalIsTerminal _
      exact rightFibrations.of_isIso _)
  · change (SimplicialEnrichedCollage.empty.{u}).KanComplex
    exact empty_kanComplex
  · exact hP x
  · exact hb x y

private def oldObjects : ObjectProperty (N.{u}.obj (Eop P)).HomotopyCategory :=
  fun x ↦ ∃ y : NativeCoherentOpposite.O B, coherentNerveVertexEquiv (Eop P) (SSet.HomotopyCategory.objEquiv x) =
    (Bold P).obj y

private abbrev oldBlock :=
  fullSubcategory (N.{u}.obj (Eop P)) (oldObjects P)

private def intoOldBlock : N.{u}.obj (NativeCoherentOpposite.O B) ⟶ (oldBlock P : SSet.{u}) :=
  (oldBlock P).lift (N.{u}.map (Bold P))
    (range_le_fullSubcategory_of_vertices _ _ (fun x ↦
      ⟨coherentNerveVertexEquiv (NativeCoherentOpposite.O B) x, coherentNerveVertexEquiv_naturality (Bold P) x⟩))

private theorem intoOldBlock_ι :
    intoOldBlock P ≫ (oldBlock P).ι = N.{u}.map (Bold P) :=
  Subcomplex.lift_ι _ _

private theorem intoOldBlock_isIso : IsIso (intoOldBlock P) := by
  have hinj : Function.Injective (Bold P).obj := fun a b h ↦ by
    have h' : (old P a.unop) = (old P b.unop) := congrArg Opposite.unop h
    exact Opposite.unop_injective (Option.some.inj h')
  have hh (x y : NativeCoherentOpposite.O B) : IsIso ((Bold P).map x y) :=
    inferInstanceAs (IsIso (𝟙 (y.unop ⟶[SSet.{u}] x.unop)))
  let : Mono (N.{u}.map (Bold P)) := nerve_mono_of_enrichedFullyFaithful_injective (Bold P) hinj hh
  obtain ⟨r, hr⟩ := nerve_factor_of_vertices (Bold P) hinj hh (oldBlock P).ι (fun v ↦ by
    obtain ⟨y, hy⟩ := (mem_fullSubcategory_obj_zero (oldObjects P) v.val).1 v.property
    exact ⟨y, hy.symm⟩)
  refine ⟨r, ?_, ?_⟩
  · apply (cancel_mono (N.{u}.map (Bold P))).1
    rw [Category.assoc, hr, intoOldBlock_ι, Category.id_comp]
  · apply (cancel_mono (oldBlock P).ι).1
    rw [Category.assoc, intoOldBlock_ι, hr, Category.id_comp]

private def oldBlockLiftIso :
    U.{u}.obj (N.{u}.obj (NativeCoherentOpposite.O B)) ≅
      (fullSubcategory (U.{u}.obj (N.{u}.obj (Eop P))) (liftedProperty (oldObjects P)) : SSet.{u+1}) :=
  let : IsIso (intoOldBlock P) := intoOldBlock_isIso P
  U.{u}.mapIso (asIso (intoOldBlock P)) ≪≫ liftedFullSubcategoryIso (oldObjects P)

private theorem oldBlockLiftIso_ι :
    (oldBlockLiftIso P).hom ≫ (fullSubcategory _ (liftedProperty (oldObjects P))).ι =
      U.{u}.map (N.{u}.map (Bold P)) := by
  rw [oldBlockLiftIso, Iso.trans_hom, Category.assoc, liftedFullSubcategoryIso_ι]
  change U.{u}.map (intoOldBlock P) ≫ U.{u}.map (oldBlock P).ι = _
  rw [← Functor.map_comp, intoOldBlock_ι]

private theorem oldBlock_closed_under_edges
    (e : (Δ[1] : SSet.{u+1}) ⟶ U.{u}.obj (N.{u}.obj (Eop P)))
    (he : liftedProperty (oldObjects P)
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ e)))) :
    liftedProperty (oldObjects P)
      (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e))) := by
  let e₀ : (Δ[1] : SSet.{u}) ⟶ N.{u}.obj (Eop P) := SSet.yonedaEquiv.symm (SSet.yonedaEquiv e).down
  have hl (i : Fin 2) :
      (SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ e)).down =
        SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ e₀) := by
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
      show SSet.yonedaEquiv e₀ = (SSet.yonedaEquiv e).down from Equiv.apply_symm_apply _ _]
    rfl
  change ∃ x : NativeCoherentOpposite.O B, coherentNerveVertexEquiv (Eop P)
    (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ e)).down = (Bold P).obj x at he
  change ∃ x : NativeCoherentOpposite.O B, coherentNerveVertexEquiv (Eop P)
    (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e)).down = (Bold P).obj x
  rw [hl 1] at he
  rw [hl 0]
  obtain ⟨x, hx⟩ := he
  let y := coherentNerveVertexEquiv (Eop P) (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e₀))
  change ∃ z : NativeCoherentOpposite.O B, y = (Bold P).obj z
  cases h : y.unop with
  | none =>
    have hy : y = Opposite.op (apex P) := Opposite.unop_injective h
    let a : CoherentNerveEdge ((Bold P).obj x) (Opposite.op (apex P) : Eop P) := ⟨e₀, hx, hy⟩
    let t := coherentNerveEdgeEquiv _ _ a
    exact t.property.elim
  | some z => exact ⟨Opposite.op z, Opposite.unop_injective h⟩

private def oldRepresentable
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) (x : B) :
    U.{u}.obj (N.{u}.obj (Eop P)) ⟶ spaces.{u} :=
  liftedSimplicialNerveMap (covariantHomLabel
    (Opposite.op (old P x) : Eop P) (fun a b ↦ correspondence_kan P hb hP b.unop a.unop))

set_option backward.isDefEq.respectTransparency false in
private theorem oldRepresentable_initial_at_apex
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) (x : B)
    (v : (U.{u}.obj (N.{u}.obj (Eop P))) _⦋0⦌)
    (hv : ¬ liftedProperty (oldObjects P) (SSet.HomotopyCategory.mk v)) :
    LeanFormalizations.Quasicategories.IsInitial spaces.{u}
      ((oldRepresentable P hb hP x).app (op ⦋0⦌) v) := by
  let y := coherentNerveVertexEquiv (Eop P) v.down
  have hy : y = Opposite.op (apex P) := by
    cases h : y.unop with
    | none => exact Opposite.unop_injective h
    | some z => exact (hv ⟨Opposite.op z, Opposite.unop_injective h⟩).elim
  let F := covariantHomLabel
    (Opposite.op (old P x) : Eop P)
    (fun (a b : Eop P) ↦ correspondence_kan P hb hP b.unop a.unop)
  have he : (oldRepresentable P hb hP x).app (op ⦋0⦌) v = spaces.ofKan (F.obj y) := by
    apply spaces.vertexEquiv.injective
    change F.obj (v.down.obj ⟨⟨0⟩⟩) = spaces.vertexEquiv (spaces.ofKan (F.obj y))
    rw [spaces.vertexEquiv_ofKan]
    exact congrArg F.obj (coherentNerveVertexEquiv_eval v.down).symm
  rw [he, hy]
  exact spaces_initial_of_empty _ (reverseHomIsInitial P x)


private abbrev oldRestrictionMap :
    (ihom (U.{u}.obj (N.{u}.obj (Eop P)))).obj spaces.{u} ⟶
      (ihom (U.{u}.obj (N.{u}.obj (NativeCoherentOpposite.O B)))).obj spaces.{u} :=
  (pre (U.{u}.map (N.{u}.map (Bold P)))).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem oldRestrictionMap_trivialKanFibrations
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) (x : B)
    (G : U.{u}.obj (N.{u}.obj (Eop P)) ⟶ spaces.{u}) :
    trivialKanFibrations (HigherToposTheory.rightMappingSpaceMap (oldRestrictionMap P)
      (functionSpaceVertexEquiv _ _ (oldRepresentable P hb hP x)) (functionSpaceVertexEquiv _ _ G)) := by
  let Q := U.{u}.obj (N.{u}.obj (Eop P))
  let : Q.Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan (Eop P)
      (fun (a b : Eop P) ↦ correspondence_kan P hb hP b.unop a.unop))
  let I := liftedProperty (oldObjects P)
  let i := (fullSubcategory Q I).ι
  let f := oldRepresentable P hb hP x
  let e := preIso (Z := spaces.{u}) (oldBlockLiftIso P)
  have hi : oldRestrictionMap P = (pre i).app spaces.{u} ≫ e.hom := by
    change _ = (pre i).app spaces.{u} ≫ (pre (oldBlockLiftIso P).hom).app spaces.{u}
    rw [← NatTrans.comp_app, ← pre_map, oldBlockLiftIso_ι]
  have hf := pointwiseLeftKan_of_initial_outside I f (oldBlock_closed_under_edges P)
    (oldRepresentable_initial_at_apex P hb hP x)
  have h := trivialKanFibrations_rightMappingSpace_pre_of_pointwise I f G hf
  rw [hi, rightMappingMap_comp]
  refine trivialKanFibrations.comp_mem _ _ h ?_
  let : IsIso (HigherToposTheory.rightMappingSpaceMap e.hom
      (((pre i).app spaces.{u}).app (op ⦋0⦌) (functionSpaceVertexEquiv Q spaces.{u} f))
      (((pre i).app spaces.{u}).app (op ⦋0⦌) (functionSpaceVertexEquiv Q spaces.{u} G))) :=
    isIso_rightMappingSpaceMap_of_iso e _ _
  exact MorphismProperty.of_isIso _ _


private abbrev oldKan (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (x y : NativeCoherentOpposite.O B) := hb y.unop x.unop

private abbrev correspondenceOpKan (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) (x y : Eop P) :=
  correspondence_kan P hb hP y.unop x.unop

set_option backward.isDefEq.respectTransparency false in
private theorem oldTwoVariableHom
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) :
    (SimplicialCategoryProduct.map (opHom (Bold P)) (Bold P)).comp SSet.{u}
      (coherentTwoVariableHom (Eop P) (correspondenceOpKan P hb hP)) =
      coherentTwoVariableHom (NativeCoherentOpposite.O B) (oldKan hb) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun a b ↦ ?_)
  rw [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, SimplicialCategoryProduct.map_hom]
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ = _
  simp only [tensorHom_id, id_whiskerRight, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem oldCovariantEmbedding
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) :
    U.{u}.map (N.{u}.map (opHom (Bold P))) ≫
      coherentCovariantEmbedding (correspondenceOpKan P hb hP) ≫ oldRestrictionMap P =
      coherentCovariantEmbedding (oldKan hb) := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_pre_app, uncurry_natural_left,
    coherentCovariantEmbedding, coherentCovariantEmbedding, uncurry_curry, uncurry_curry]
  rw [← MonoidalCategory.tensorHom_def_assoc, BraidedCategory.braiding_naturality_assoc,
    liftedProductNerveLabel_precomp, oldTwoVariableHom P hb hP]

private def modelYoneda
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) :
    U.{u}.obj (N.{u}.obj (E P)) ⟶ (ihom (U.{u}.obj (N.{u}.obj (Eop P)))).obj spaces.{u} :=
  U.{u}.map (N.{u}.map (NativeCoherentOpposite.toOpOpHom (E P))) ≫
    coherentCovariantEmbedding (correspondenceOpKan P hb hP)

private theorem modelYoneda_geometric
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) (x y : (U.{u}.obj (N.{u}.obj (E P))) _⦋0⦌) :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap (modelYoneda P hb hP) x y) := by
  let e := U.{u}.mapIso (N.{u}.mapIso (NativeCoherentOpposite.involution.app (E P)).symm)
  let l := coherentCovariantEmbedding (correspondenceOpKan P hb hP)
  change simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap (e.hom ≫ l) x y)
  let : IsIso (HigherToposTheory.rightMappingSpaceMap e.hom x y) :=
    isIso_rightMappingSpaceMap_of_iso e _ _
  have h : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap e.hom x y ≫
      HigherToposTheory.rightMappingSpaceMap l (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y)) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (coherentCovariantEmbedding_geometric (correspondenceOpKan P hb hP) _ _)
  exact (rightMappingMap_comp e.hom l x y).symm ▸ h

private abbrev modelVertex (x : E P) : (U.{u}.obj (N.{u}.obj (E P))) _⦋0⦌ :=
  ULift.up ((coherentNerveVertexEquiv (E P)).symm x)

set_option backward.isDefEq.respectTransparency false in
private theorem modelYoneda_vertex
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) (x : E P) :
    (modelYoneda P hb hP).app (op ⦋0⦌) (modelVertex P x) =
      functionSpaceVertexEquiv _ _
        (liftedSimplicialNerveMap (covariantHomLabel (op x : Eop P)
          (correspondenceOpKan P hb hP))) := by
  have hx : (U.{u}.map (N.{u}.map (NativeCoherentOpposite.toOpOpHom (E P)))).app
      (op ⦋0⦌) (modelVertex P x) =
      ULift.up ((coherentNerveVertexEquiv (NativeCoherentOpposite.O (Eop P))).symm
        (op (op x))) := by
    apply ULift.ext
    apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O (Eop P))).injective
    rw [Equiv.apply_symm_apply]
    change coherentNerveVertexEquiv _
      ((N.{u}.map (NativeCoherentOpposite.toOpOpHom (E P))).app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (E P)).symm x)) = _
    rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
    rfl
  change (coherentCovariantEmbedding (correspondenceOpKan P hb hP)).app (op ⦋0⦌)
    ((U.{u}.map (N.{u}.map (NativeCoherentOpposite.toOpOpHom (E P)))).app
      (op ⦋0⦌) (modelVertex P x)) = _
  rw [hx]
  exact coherentCovariantEmbedding_vertex (correspondenceOpKan P hb hP) (op x)


private abbrev enrichedOldInclusion : B ⟶ E P := SimplicialPresheaf.Correspondence.inclusion P

private abbrev nerveOldInclusion : U.{u}.obj (N.{u}.obj B) ⟶ U.{u}.obj (N.{u}.obj (E P)) :=
  U.{u}.map (N.{u}.map (enrichedOldInclusion P))

private abbrev pointUnderFamily {C : SSet.{u}} (a : C _⦋0⦌) : Over C :=
  Over.mk (simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ C))

set_option backward.isDefEq.respectTransparency false in
private theorem modelYoneda_op_old_geometric
    (hb : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hP : ∀ x, (P.value x).KanComplex) (s : (U.{u}.obj (N.{u}.obj B)).op _⦋0⦌) :
    simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap
      (SSet.opFunctor.map (modelYoneda P hb hP) ≫ SSet.opFunctor.map (oldRestrictionMap P))
      (SSet.opObjEquiv.symm (modelVertex P (apex P)))
      ((SSet.opFunctor.map (nerveOldInclusion P)).app (op ⦋0⦌) s)) := by
  let M := U.{u}.obj (N.{u}.obj (E P))
  let : M.Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (correspondence_kan P hb hP))
  let : M.op.Quasicategory := quasicategory_op
  let q := modelYoneda P hb hP
  let r := oldRestrictionMap P
  rw [rightMappingMap_comp]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ ?_ ?_
  · exact rightMappingSpaceMap_op_geometric q _ _ (modelYoneda_geometric P hb hP _ _)
  · apply rightMappingSpaceMap_op_geometric r
    obtain ⟨s₀, rfl⟩ := SSet.opObjEquiv.symm.surjective s
    obtain ⟨t, rfl⟩ := ULift.up_surjective s₀
    obtain ⟨x, rfl⟩ := (coherentNerveVertexEquiv B).symm.surjective t
    have hx : (nerveOldInclusion P).app (op ⦋0⦌) (ULift.up ((coherentNerveVertexEquiv B).symm x)) =
        modelVertex P (old P x) := by
      apply ULift.ext
      apply (coherentNerveVertexEquiv (E P)).injective
      change coherentNerveVertexEquiv (E P)
        ((N.{u}.map (enrichedOldInclusion P)).app (op ⦋0⦌) ((coherentNerveVertexEquiv B).symm x)) = _
      rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    change simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap r
      (q.app (op ⦋0⦌) ((nerveOldInclusion P).app (op ⦋0⦌)
        (ULift.up ((coherentNerveVertexEquiv B).symm x))))
      (q.app (op ⦋0⦌) (modelVertex P (apex P))))
    rw [hx, modelYoneda_vertex, modelYoneda_vertex]
    apply simplicialGeometricWeakEquivalences_of_homotopyInverse
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact oldRestrictionMap_trivialKanFibrations P hb hP x _


end Correspondence

section OriginalBase

open NativeCoherentOpposite (opHom)
open SimplicialPresheaf.Correspondence (apex)

variable (A : SSet.{u}) (P : SimplicialPresheaf (realizationSingularCategory A))

private abbrev modelKan :
    ∀ x y : realizationSingularCategory A, (x ⟶[SSet.{u}] y).KanComplex :=
  fun x y ↦ rsKan A x y

private abbrev actualBaseInModel :
    U.{u}.obj A ⟶ U.{u}.obj (N.{u}.obj (E P)) :=
  U.{u}.map (spaceUnit A) ≫ nerveOldInclusion P

private abbrev modelPresheafRestriction :
    (ihom (U.{u}.obj (N.{u}.obj (NativeCoherentOpposite.O (realizationSingularCategory A))))).obj spaces.{u} ⟶
      printedPresheaves A :=
  (pre (oldPresentation A)).app spaces.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem actualModelYoneda (hP : ∀ x, (P.value x).KanComplex) :
    actualBaseInModel A P ≫ modelYoneda P (modelKan A) hP ≫
      oldRestrictionMap P ≫ modelPresheafRestriction A = printedYonedaEmbedding A := by
  let J := enrichedOldInclusion P
  have hJ : J ≫ NativeCoherentOpposite.toOpOpHom (E P) =
      NativeCoherentOpposite.toOpOpHom (realizationSingularCategory A) ≫ opHom (opHom J) :=
    NativeCoherentOpposite.involution.inv.naturality J
  have hi : actualBaseInModel A P ≫ U.{u}.map (N.{u}.map (NativeCoherentOpposite.toOpOpHom (E P))) =
      representingPresentation A ≫ U.{u}.map (N.{u}.map (opHom (Bold P))) := by
    change (U.{u}.map (spaceUnit A) ≫ U.{u}.map (N.{u}.map J)) ≫
        U.{u}.map (N.{u}.map (NativeCoherentOpposite.toOpOpHom (E P))) =
      U.{u}.map (spaceUnit A ≫ N.{u}.map
        (NativeCoherentOpposite.toOpOpHom (realizationSingularCategory A))) ≫
        U.{u}.map (N.{u}.map (opHom (opHom J)))
    simp only [Category.assoc, ← Functor.map_comp]
    rw [hJ]
  calc
    _ = representingPresentation A ≫ (U.{u}.map (N.{u}.map (opHom (Bold P))) ≫
        coherentCovariantEmbedding (correspondenceOpKan P (modelKan A) hP) ≫ oldRestrictionMap P) ≫
        modelPresheafRestriction A := by
          simp only [modelYoneda, Category.assoc, reassoc_of% hi]
    _ = _ := by
      rw [oldCovariantEmbedding P (modelKan A) hP]
      exact (printedYonedaEmbedding_factor A).symm

private def presheafInModel (hP : ∀ x, (P.value x).KanComplex) : U.{u}.obj A.op ⟶ spaces.{u} :=
  oldPresentation A ≫ U.{u}.map (N.{u}.map (Bold P)) ≫
    liftedSimplicialNerveMap (covariantHomLabel (op (apex P) : Eop P)
      (correspondenceOpKan P (modelKan A) hP))

set_option backward.isDefEq.respectTransparency false in
private theorem actualModelYoneda_at_apex (hP : ∀ x, (P.value x).KanComplex) :
    (modelYoneda P (modelKan A) hP ≫ oldRestrictionMap P ≫ modelPresheafRestriction A).app
      (op ⦋0⦌) (modelVertex P (apex P)) =
      functionSpaceVertexEquiv _ _ (presheafInModel A P hP) := by
  change ((modelPresheafRestriction A).app _)
    (((oldRestrictionMap P).app _) ((modelYoneda P (modelKan A) hP).app _ _)) = _
  rw [modelYoneda_vertex]
  rw [oldRestrictionMap, functionSpaceVertexEquiv_pre, modelPresheafRestriction,
    functionSpaceVertexEquiv_pre]
  rfl

end OriginalBase

public section

/-- The opposite of the literal Book Yoneda embedding on the original opposite index. -/
def printedOppositeYonedaEmbedding (A : SSet.{u}) :
    (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ (printedPresheaves A).op :=
  (liftedOpposite A).hom ≫ SSet.opFunctor.map (printedYonedaEmbedding A)

/-- The original represented left fibration restricted along the actual opposite Yoneda map. -/
def printedOppositeYonedaRepresentedFamily (A : SSet.{u}) (f : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u}) :
    Over ((SSet.uliftFunctor.{u+1,u}).obj A.op) :=
  (Over.pullback (printedOppositeYonedaEmbedding A)).obj
    (Over.mk (simplicialUndercategoryProjection
      (SSet.const (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ f)) :
        (Δ[0] : SSet.{u+1}) ⟶ (printedPresheaves A).op)))

/-- The corrected composite, taking the covariant Yoneda diagram on the opposite
of the presheaf category at the vertex corresponding to the original presheaf. -/
def printedOppositeYonedaRepresentedDiagram (A : SSet.{u}) (f : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u}) :
    (SSet.uliftFunctor.{u+2,u+1}).obj ((SSet.uliftFunctor.{u+1,u}).obj A.op) ⟶ spaces.{u+1} :=
  V.map (printedOppositeYonedaEmbedding A) ≫
    printedCovariantYonedaRestriction (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ f))


end


section OriginalFamily

open SimplicialPresheaf.Correspondence (apex)

variable (A : SSet.{u}) (P : SimplicialPresheaf (realizationSingularCategory A))

private abbrev oppositeBaseInModel :
    U.{u}.obj A.op ⟶ (U.{u}.obj (N.{u}.obj (E P))).op :=
  (liftedOpposite A).hom ≫ SSet.opFunctor.map (actualBaseInModel A P)

set_option backward.isDefEq.respectTransparency false in
private theorem originalFamilyComparison (hP : ∀ x, (P.value x).KanComplex) :
    LeftFibrationCovariantZigzag
      ((Over.pullback (oppositeBaseInModel A P)).obj
        (pointUnderFamily (SSet.opObjEquiv.symm (modelVertex P (apex P)))))
      (printedOppositeYonedaRepresentedFamily A (presheafInModel A P hP)) := by
  let Q := U.{u}.obj (N.{u}.obj (E P))
  let : Q.Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (correspondence_kan P (modelKan A) hP))
  let : Q.op.Quasicategory := quasicategory_op
  let : (printedPresheaves A).op.Quasicategory := quasicategory_op
  let M := U.{u}.obj (N.{u}.obj (NativeCoherentOpposite.O (realizationSingularCategory A)))
  let : M.Quasicategory := (quasicategory_ulift_iff _).2
    (nerve_quasicategory_of_locallyKan _ (oldKan (modelKan A)))
  let : ((ihom M).obj spaces.{u}).op.Quasicategory := quasicategory_op
  let q := modelYoneda P (modelKan A) hP
  let i := oldRestrictionMap P
  let r := modelPresheafRestriction A
  let t := oppositeBaseInModel A P
  let a : Q.op _⦋0⦌ := SSet.opObjEquiv.symm (modelVertex P (apex P))
  have ht : t ≫ SSet.opFunctor.map (q ≫ i ≫ r) = printedOppositeYonedaEmbedding A := by
    change (liftedOpposite A).hom ≫ SSet.opFunctor.map (actualBaseInModel A P) ≫
        SSet.opFunctor.map (q ≫ i ≫ r) = (liftedOpposite A).hom ≫
          SSet.opFunctor.map (printedYonedaEmbedding A)
    rw [← Functor.map_comp, actualModelYoneda]
  have ha : (SSet.opFunctor.map (q ≫ i ≫ r)).app (op ⦋0⦌) a =
      SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ (presheafInModel A P hP)) := by
    change SSet.opObjEquiv.symm ((q ≫ i ≫ r).app (op ⦋0⦌) (modelVertex P (apex P))) = _
    exact congrArg SSet.opObjEquiv.symm (actualModelYoneda_at_apex A P hP)
  unfold printedOppositeYonedaRepresentedFamily
  change LeftFibrationCovariantZigzag ((Over.pullback t).obj (pointUnderFamily a))
    ((Over.pullback (printedOppositeYonedaEmbedding A)).obj
      (pointUnderFamily (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ (presheafInModel A P hP)))))
  apply castZigzagPullbackTarget ht
  rw [← ha]
  apply pointUnderComparison_pullback_zigzag (SSet.opFunctor.map (q ≫ i ≫ r)) a t
  intro s
  rw [← Category.assoc, Functor.map_comp, Functor.map_comp, rightMappingMap_comp]
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ ?_ ?_
  · let t₀ := (liftedOpposite A).hom ≫ SSet.opFunctor.map (U.{u}.map (spaceUnit A))
    have ht₀ : t = t₀ ≫ SSet.opFunctor.map (nerveOldInclusion P) := by
      simp [t, t₀, oppositeBaseInModel, actualBaseInModel, Category.assoc, Functor.map_comp]
    rw [ht₀]
    exact modelYoneda_op_old_geometric P (modelKan A) hP (t₀.app (op ⦋0⦌) s)
  · have hr : SSet.categoricalEquivalences r :=
      (SSet.categoricalEquivalences_iff_pre (oldPresentation A)).1
        (oldPresentation_isCategoricalEquivalence A) spaces.{u}
    exact geometric_rightMap_of_categorical _ ((SSet.categoricalEquivalences_op_iff r).2 hr) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem correspondencePresheafLabel {B : SmallSimplicialCategory.{u}}
    (F : SimplicialPresheaf B) (hF : ∀ x, (F.value x).KanComplex)
    (h : ∀ x : E F, (x ⟶[SSet.{u}] apex F).KanComplex) :
    (enrichedOldInclusion F).comp SSet.{u} (presheafLabel (apex F) h) =
      coherentKanPresheafLabel F hF := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (𝟙 _ ≫ (presheafLabel (apex F) h).map
    ((enrichedOldInclusion F).obj x) ((enrichedOldInclusion F).obj y)) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  change MonoidalClosed.curry ((β_ _ _).hom ≫ (𝟙 _) ▷ _ ≫ F.action x y) = F.map (op y) (op x)
  rw [id_whiskerRight, Category.id_comp, SimplicialPresheaf.action,
    SymmetricCategory.symmetry_assoc, curry_uncurry]

set_option backward.isDefEq.respectTransparency false in
private theorem covariantHomLabel_eq_reverse {C : SmallSimplicialCategory.{u}}
    (h : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) (a : C) :
    covariantHomLabel (Opposite.op a : NativeCoherentOpposite.O C)
      (fun (x y : NativeCoherentOpposite.O C) ↦ h y.unop x.unop) =
      reverseKanLabel (presheafLabel a (fun x ↦ h x a)) := by
  let C' := NativeCoherentOpposite.O C
  let p := SimplicialCategoryProduct.pair
    (constantLabel C' (NativeCoherentOpposite.O C') (op (op a))) (𝟙 C')
  let q := SimplicialCategoryProduct.pair
    (SimplicialCategoryProduct.π₂ (NativeCoherentOpposite.O C') C')
    (SimplicialCategoryProduct.π₁ (NativeCoherentOpposite.O C') C' ≫ NativeCoherentOpposite.opOpHom C)
  have hq : p ≫ q = SimplicialCategoryProduct.pair (𝟙 C') (constantLabel C' C a) := by
    apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit C' C)
    · simp [p, q, Category.assoc]
    · simp [p, q, Category.assoc]
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
      change (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u}
        (Opposite.op (Opposite.op a) : NativeCoherentOpposite.O C')) ≫ 𝟙 _ = _
      exact Category.comp_id _
  change p.comp SSet.{u} (coherentTwoVariableHom C' _) = _
  rw [coherentTwoVariableHom_opSwap C h, ← HigherToposTheory.EnrichedFunctor.comp_assoc]
  change (p ≫ q).comp SSet.{u} (coherentTwoVariableHom C h) = _
  rw [hq, hom_fixed]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change ((𝟙 (x ⟶[SSet.{u}] y)) ≫ (reverseKanLabel (presheafLabel a (fun z ↦ h z a))).map x y) ≫
    𝟙 _ = (reverseKanLabel (presheafLabel a (fun z ↦ h z a))).map x y
  rw [Category.id_comp, Category.comp_id]

private theorem reverseKanLabel_comp {B C : SmallSimplicialCategory.{u}} (i : B ⟶ C)
    (G : EnrichedFunctor SSet.{u} C KanCat.{u}ᵒᵖ) :
    (NativeCoherentOpposite.opHom i).comp SSet.{u} (reverseKanLabel G) =
      reverseKanLabel (i.comp SSet.{u} G) :=
  EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private theorem presheafInModel_on_every_simplex (hP : ∀ x, (P.value x).KanComplex) :
    presheafInModel A P hP = oldPresentation A ≫
      liftedSimplicialNerveMap (reverseKanLabel (coherentKanPresheafLabel P hP)) := by
  have h := covariantHomLabel_eq_reverse (correspondence_kan P (modelKan A) hP) (apex P)
  rw [presheafInModel, h]
  congr 1
  rw [← correspondencePresheafLabel P hP (fun x ↦ correspondence_kan P (modelKan A) hP x (apex P)),
    ← reverseKanLabel_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change (s.down.comp SSet.{u} (Bold P)).comp SSet.{u} _ =
    s.down.comp SSet.{u} ((Bold P).comp SSet.{u} _)
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem reversedPresheaf_injective {A : SSet.{u}} :
    Function.Injective (reversedPresheaf (A := A)) := by
  let : SSet.opFunctor.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  intro f g h
  apply SSet.opFunctor.map_injective
  exact (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1
    ((cancel_epi (liftedOpposite A.op).hom).1
      ((cancel_epi (U.{u}.map (SSet.opFunctorCompOpFunctorIso.app A).inv)).1 h))

set_option backward.isDefEq.respectTransparency false in
private theorem reversedPresheaf_from_label {A : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (ρ : A ⟶ N.{u}.obj B) (F : EnrichedFunctor SSet.{u} B KanCat.{u}ᵒᵖ) :
    reversedPresheaf (U.{u}.map (SSet.opFunctor.map ρ ≫ (reversedNerveIso B).hom) ≫
      liftedSimplicialNerveMap (reverseKanLabel F)) =
      U.{u}.map ρ ≫ liftedSimplicialNerveMap F := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  let v := ρ.app d a.down
  let E := simplicialNerveOppositeIso KanCat.{u}
  apply (E.app d).toEquiv.symm.injective
  apply SSet.opObjEquiv.injective
  change SSet.opObjEquiv (E.inv.app d
    (E.hom.app d (SSet.opObjEquiv.symm (((reversedNerveIso B).hom.app d
      (SSet.opObjEquiv.symm v)).comp SSet.{u} (reverseKanLabel F))))) =
    SSet.opObjEquiv (E.inv.app d (v.comp SSet.{u} F))
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, E.hom_inv_id]
  exact (inverseOppositeNerve_comp v F).symm


private abbrev modelClassifierBase :
    U.{u}.obj A.op ⟶ (N.{u+1}.obj (coherentYonedaLift (E P))).op :=
  oppositeBaseInModel A P ≫ SSet.opFunctor.map (coherentYonedaLiftNerveIso (E P)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem modelAction_reversed (hP : ∀ x, (P.value x).KanComplex) :
    reversedPresheaf (coherentCovariantYonedaDiagram (modelClassifierBase A P) (apex P)
      (fun x ↦ correspondence_kan P (modelKan A) hP x (apex P))) =
      actualBaseInModel A P ≫ liftedSimplicialNerveMap
        (presheafLabel (apex P) (fun x ↦ correspondence_kan P (modelKan A) hP x (apex P))) := by
  let q := modelClassifierBase A P
  let h := fun x ↦ correspondence_kan P (modelKan A) hP x (apex P)
  let e := coherentYonedaLiftNerveIso (E P)
  let V := coherentYonedaLift (E P)
  let az := coherentCovariantYonedaDiagram q (apex P) h
  have hOp : U.{u}.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ (liftedOpposite A.op).hom ≫
      SSet.opFunctor.map q ≫ (SSet.opFunctorCompOpFunctorIso.app (N.{u+1}.obj V)).hom =
      actualBaseInModel A P ≫ e.hom := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  change (U.{u}.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ (liftedOpposite A.op).hom) ≫
    (SSet.opFunctor.map az ≫ (simplicialNerveOppositeIso KanCat.{u}).hom) = _
  rw [coherentCovariantYonedaDiagram_op q (apex P) h]
  calc
    _ = (U.{u}.map (SSet.opFunctorCompOpFunctorIso.app A).inv ≫ (liftedOpposite A.op).hom ≫
        SSet.opFunctor.map q ≫ (SSet.opFunctorCompOpFunctorIso.app (N.{u+1}.obj V)).hom) ≫
        (N.{u+1}.map (coherentRepresentableKanLabel (apex P) h) ≫
          (simplicialNerveEnrichmentULiftIso.{u,u+1} (KanCat.{u}ᵒᵖ)).hom) := by
      simp only [Category.assoc]
      rfl
    _ = _ := by
      rw [hOp, Category.assoc, liftedRepresentableNerve]


private theorem modelAction_eq (hP : ∀ x, (P.value x).KanComplex) :
    coherentCovariantYonedaDiagram (modelClassifierBase A P) (apex P)
      (fun x ↦ correspondence_kan P (modelKan A) hP x (apex P)) = presheafInModel A P hP := by
  apply reversedPresheaf_injective
  rw [modelAction_reversed A P hP, presheafInModel_on_every_simplex A P hP, oldPresentation,
    reversedPresheaf_from_label]
  rw [actualBaseInModel, Category.assoc]
  congr 1
  rw [← correspondencePresheafLabel P hP (fun x ↦ correspondence_kan P (modelKan A) hP x (apex P))]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem modelClassifiesPresheaf (hP : ∀ x, (P.value x).KanComplex) :
    LeftFibrationCovariantZigzag
      ((Over.pullback (oppositeBaseInModel A P)).obj
        (pointUnderFamily (SSet.opObjEquiv.symm (modelVertex P (apex P)))))
      (Over.mk (pullback.snd pointedSpacesProjection (presheafInModel A P hP))) := by
  let M := U.{u}.obj (N.{u}.obj (E P))
  let V := coherentYonedaLift (E P)
  let hE := correspondence_kan P (modelKan A) hP
  let e := SSet.opFunctor.mapIso (coherentYonedaLiftNerveIso (E P))
  let a : M.op _⦋0⦌ := SSet.opObjEquiv.symm (modelVertex P (apex P))
  let : M.Quasicategory := (quasicategory_ulift_iff _).2 (nerve_quasicategory_of_locallyKan _ hE)
  let : M.op.Quasicategory := quasicategory_op
  let : (N.{u+1}.obj V).Quasicategory := nerve_quasicategory_of_locallyKan V
    (fun x y ↦ (kanComplex_ulift_iff _).2 (hE x.down y.down))
  let : (N.{u+1}.obj V).op.Quasicategory := quasicategory_op
  have ha : e.hom.app (op ⦋0⦌) a = coherentCovariantYonedaVertex (apex P) := by
    apply SSet.opObjEquiv.injective
    apply (coherentNerveVertexEquiv V).injective
    change coherentNerveVertexEquiv V ((coherentYonedaLiftNerveIso (E P)).hom.app (op ⦋0⦌)
      (modelVertex P (apex P))) = coherentNerveVertexEquiv V (_ : (N.{u+1}.obj V) _⦋0⦌)
    rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply (coherentNerveVertexEquiv V) _).symm
  have hap := pointUnderComparison_pullback_zigzag e.hom a (oppositeBaseInModel A P) (fun x ↦ by
    let : IsIso (HigherToposTheory.rightMappingSpaceMap e.hom a
        ((oppositeBaseInModel A P).app (op ⦋0⦌) x)) := isIso_rightMappingSpaceMap_of_iso e _ _
    exact MorphismProperty.of_isIso _ _)
  change LeftFibrationCovariantZigzag _ ((Over.pullback (modelClassifierBase A P)).obj
    (pointUnderFamily (e.hom.app (op ⦋0⦌) a))) at hap
  rw [ha] at hap
  refine Relation.EqvGen.trans _ _ _ hap ?_
  let p := pointedSpacesProjection.{u}
  let f := coherentCovariantYonedaDiagram (modelClassifierBase A P) (apex P) (fun x ↦ hE x (apex P))
  have hIso := coherentCovariantYonedaDiagramIso (modelClassifierBase A P) (apex P)
    (fun x ↦ hE x (apex P))
  have hF : f = presheafInModel A P hP := modelAction_eq A P hP
  have hPointed : leftFibrations (pullback.snd p f) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  rw [← hF]
  exact LeftFibrationCovariantZigzag.of_iso hIso hPointed


end OriginalFamily


section OrdinaryKanEdge

private def kanOrdinaryEdge {X Y : KanCat.{u}} (g : X ⟶ Y) : spaces.{u}.Edge (spaces.ofKan X) (spaces.ofKan Y) where
  edge := (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
  src_eq := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    rfl
  tgt_eq := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    rfl

private theorem kanOrdinaryEdge_comp {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.HomotopyCategory.homMk (kanOrdinaryEdge f) ≫ SSet.HomotopyCategory.homMk (kanOrdinaryEdge g) =
      SSet.HomotopyCategory.homMk (kanOrdinaryEdge (f ≫ g)) := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl
  let d := c.map (ordinaryToSimplicialNerve KanCat.{u})
  exact SSet.HomotopyCategory.homMk_comp_homMk ⟨d.simplex, d.d₂, d.d₀, d.d₁⟩

private theorem kanOrdinaryEdge_id (X : KanCat.{u}) :
    SSet.HomotopyCategory.homMk (kanOrdinaryEdge (𝟙 X)) =
      𝟙 (SSet.HomotopyCategory.mk (spaces.ofKan X)) := by
  rw [← SSet.HomotopyCategory.homMk_id]
  congr 1
  apply SSet.Edge.ext
  have h := congrArg (fun e => (e.map (ordinaryToSimplicialNerve KanCat.{u})).edge) (nerve.edgeMk_id X)
  have hv : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌) (nerveEquiv.symm X) =
      spaces.ofKan X := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    rfl
  apply h.trans
  let map := ordinaryToSimplicialNerve KanCat.{u}
  have hid : (SSet.Edge.id (nerveEquiv.symm X : (nerve KanCat.{u}) _⦋0⦌)).map map =
      SSet.Edge.id (map.app (op ⦋0⦌) (nerveEquiv.symm X)) := SSet.Edge.map_id _ _
  exact (congrArg SSet.Edge.edge hid).trans (congrArg (fun v => (SSet.Edge.id v).edge) hv)

private abbrev liftedSpaceMapPoint {X Y : KanCat.{u}} (f : X ⟶ Y) :
    (Δ[0] : SSet.{u+1}) ⟶ U.{u}.obj ((ihom X.obj).obj Y.obj) :=
  SSet.const (ULift.up (SSet.unitHomEquiv _ (MonoidalClosed.curry' f.hom)))

set_option backward.isDefEq.respectTransparency false in
private theorem spaceMapPoint_edge {X Y : KanCat.{u}} (f : X ⟶ Y) :
    edgeOfRightPoint (liftedSpaceMapPoint f ≫ spacesInternalHomToRightMapping X Y) =
      ordinaryIntervalEdge f := by
  let D := simplicialEnrichmentULift.{u, u+1} KanCat.{u}
  let t := (simplicialNerveEnrichmentULiftIso.{u, u+1} KanCat.{u}).hom
  let x := (coherentNerveVertexEquiv D).symm X
  let y := (coherentNerveVertexEquiv D).symm Y
  have hx : t.app (op ⦋0⦌) x = spaces.ofKan X :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat X
  have hy : t.app (op ⦋0⦌) y = spaces.ofKan Y :=
    simplicialNerveEnrichmentULiftIso_ofObjects KanCat Y
  have h :
      coherentHomToRightMapping (C := D) X Y ≫ rightMappingSpaceMap t x y ≫
        eqToHom (by rw [hx, hy]) = spacesInternalHomToRightMapping X Y := by
    apply (cancel_mono (spacesRightMappingIso X Y).hom).1
    have hm := simplicialNerveRightMappingULiftIso_comp.{u, u + 1} KanCat X Y
    change rightMappingSpaceMap t x y ≫ eqToHom (by rw [hx, hy]) ≫
      (spacesRightMappingIso X Y).hom =
        (coherentNerveRightMappingIsoOfObjects (C := D) X Y).hom at hm
    rw [coherentHomToRightMapping, spacesInternalHomToRightMapping]
    simp only [Category.assoc, hm, Iso.inv_hom_id, Category.comp_id]
    with_unfolding_all rfl
  rw [← h, ← Category.assoc, ← Category.assoc, edgeOfRightPoint_transport hx hy, edgeOfRightPoint_map]
  exact edgeOfLiftedOrdinaryRightPoint f

private theorem curryHorizontal {X Y : SSet.{u}} (h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y) (i : Fin 2) :
    SSet.unitHomEquiv _ (curry' (CartesianMonoidalCategory.lift (𝟙 X)
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h)) =
        (curry h).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) := by
  let e := (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (stdSimplex.obj₀Equiv.symm i)
  have he : (ρ_ X).hom ≫ CartesianMonoidalCategory.lift (𝟙 X)
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) = X ◁ e := by
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  rw [curry', ← Category.assoc, he, curry_natural_left]
  change (curry h).app _ (SSet.unitHomEquiv _ e) = _
  rw [show SSet.unitHomEquiv _ e = stdSimplex.obj₀Equiv.symm i from Equiv.apply_symm_apply _ _]

set_option backward.isDefEq.respectTransparency false in
private theorem kanOrdinaryEdge_homotopy {X Y : KanCat.{u}} {f g : X ⟶ Y}
    (h : SSet.Homotopy f.hom g.hom) :
    SSet.HomotopyCategory.homMk (kanOrdinaryEdge f) = SSet.HomotopyCategory.homMk (kanOrdinaryEdge g) := by
  let L := (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.{u}.map (curry h.h)
  let R := spacesInternalHomToRightMapping X Y
  let H := L ≫ R
  let x := spaces.ofKan X
  let y := spaces.ofKan Y
  have hEndpoint (i : Fin 2) :
      (SSet.stdSimplex.δ i ≫ L) =
        SSet.const (ULift.up (SSet.unitHomEquiv _ (curry'
          (CartesianMonoidalCategory.lift (𝟙 X.obj) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ h.h)))) := by
    have hδ : stdSimplex.δ.{u} i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    change SSet.stdSimplex.map (SimplexCategory.δ i) ≫
      uliftStdMapEquiv.{u,u+1} _ _ (curry h.h) = _
    rw [← uliftStdMapEquiv_pre, ← CosimplicialObject.δ, hδ, SSet.const_comp,
      uliftStdMapEquiv_apply, lift_const_zero, curryHorizontal]
  have h₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ H = liftedSpaceMapPoint f ≫ R := by
    rw [← Category.assoc, hEndpoint]
    change SSet.const (ULift.up (SSet.unitHomEquiv _ (curry' (SSet.ι₀ ≫ h.h)))) ≫ R = _
    rw [h.h₀]
  have h₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ H = liftedSpaceMapPoint g ≫ R := by
    rw [← Category.assoc, hEndpoint]
    change SSet.const (ULift.up (SSet.unitHomEquiv _ (curry' (SSet.ι₁ ≫ h.h)))) ≫ R = _
    rw [h.h₁]
  let t := rightMappingSpaceStdSimplexEquiv x y 1 H
  have ht₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ t.val = SSet.const x := by
    have hi : SimplexCategory.δ (2 : Fin 3) = AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ := by
      ext i : 3
      fin_cases i <;> rfl
    change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ t.val = _
    exact congrArg (fun i => SSet.stdSimplex.map i ≫ t.val) hi |>.trans t.property.1
  have ht (i : Fin 2) : SSet.stdSimplex.δ i.castSucc ≫ t.val =
      edgeOfRightPoint (SSet.stdSimplex.δ i ≫ H) := by
    have hh := rightMappingSpaceStdSimplexEquiv_naturality x y (SimplexCategory.δ i) H
    rw [tensorHomOf_delta_point] at hh
    refine hh.symm.trans ?_
    rw [rightMappingSpaceStdSimplexEquiv_val, edgeOfRightPoint, rightMappingSpaceHomEquiv_val]
    simp only [CosimplicialObject.δ, HigherToposTheory.simplicialJoinStdIso]
    with_unfolding_all rfl
  have hd₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ t.val = ordinaryIntervalEdge f :=
    (ht (1 : Fin 2)).trans ((congrArg edgeOfRightPoint h₀).trans (spaceMapPoint_edge f))
  have hd₀ : SSet.stdSimplex.δ (0 : Fin 3) ≫ t.val = ordinaryIntervalEdge g :=
    (ht (0 : Fin 2)).trans ((congrArg edgeOfRightPoint h₁).trans (spaceMapPoint_edge g))
  let c : SSet.Edge.CompStruct (SSet.Edge.id x) (kanOrdinaryEdge g) (kanOrdinaryEdge f) :=
    ⟨SSet.yonedaEquiv t.val,
      by
        change (spaces.{u}).δ (2 : Fin 3) (SSet.yonedaEquiv t.val) = _
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ht₂, ← idEdge_yoneda, Equiv.apply_symm_apply]
        rfl,
      by
        change (spaces.{u}).δ (0 : Fin 3) (SSet.yonedaEquiv t.val) = _
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd₀]
        exact Equiv.apply_symm_apply _ _,
      by
        change (spaces.{u}).δ (1 : Fin 3) (SSet.yonedaEquiv t.val) = _
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hd₁]
        exact Equiv.apply_symm_apply _ _⟩
  simpa only [SSet.HomotopyCategory.homMk_id, Category.id_comp] using
    (SSet.HomotopyCategory.homMk_comp_homMk c).symm

private theorem kanOrdinaryEdge_isIso {X Y : KanCat.{u}} (f : X ⟶ Y)
    (h : simplicialGeometricWeakEquivalences f.hom) :
    IsIso (SSet.HomotopyCategory.homMk (kanOrdinaryEdge f)) := by
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  have hIso := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h
  obtain ⟨g, ⟨h₀⟩, ⟨h₁⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan f.hom).1 hIso
  let g' : Y ⟶ X := ObjectProperty.homMk g
  refine ⟨⟨SSet.HomotopyCategory.homMk (kanOrdinaryEdge g'), ?_, ?_⟩⟩
  · rw [kanOrdinaryEdge_comp]
    exact (kanOrdinaryEdge_homotopy (f := f ≫ g') (g := 𝟙 X) h₀).trans (kanOrdinaryEdge_id X)
  · rw [kanOrdinaryEdge_comp]
    exact (kanOrdinaryEdge_homotopy (f := g' ≫ f) (g := 𝟙 Y) h₁).trans (kanOrdinaryEdge_id Y)

end OrdinaryKanEdge


section ReplacementComparison

open NativeCoherentOpposite (opHom)

variable {B : SmallSimplicialCategory.{u}}
variable {F G : SimplicialPresheaf B}

private abbrev kanLabel (F : SimplicialPresheaf B) (h : ∀ x, (F.value x).KanComplex) :=
  reverseKanLabel (coherentKanPresheafLabel F h)

private def kanLabelTransformation
    (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex)
    (α : F.Transformation G) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (kanLabel F hF)
      ((show NativeCoherentOpposite.O B ⟶ NativeCoherentOpposite.O B from 𝟙 _).comp SSet.{u} (kanLabel G hG)) where
  app x := α.app x
  naturality x y := by
    let FX : KanCat.{u} := ⟨F.obj x, hF x.unop⟩
    let FY : KanCat.{u} := ⟨F.obj y, hF y.unop⟩
    let GX : KanCat.{u} := ⟨G.obj x, hG x.unop⟩
    let GY : KanCat.{u} := ⟨G.obj y, hG y.unop⟩
    rw [Center.tensorUnit_β]
    have h := α.naturality x y
    change (β_ (𝟙_ SSet.{u}) (x ⟶[SSet.{u}] y)).hom ≫
      (F.map x y ⊗ₘ α.app y) ≫ eComp SSet.{u} (F.obj x) (F.obj y) (G.obj y) =
      (α.app x ⊗ₘ G.map x y) ≫ eComp SSet.{u} (F.obj x) (G.obj x) (G.obj y) at h
    rw [braiding_tensorUnit_left] at h
    change _ ≫ (F.map x y ⊗ₘ α.app y) ≫ eComp SSet.{u}
      FX FY GY = (α.app x ⊗ₘ (𝟙 _ ≫ G.map x y)) ≫ eComp SSet.{u} FX GX GY
    rw [Category.id_comp, RelativeNerve.kanComposition, RelativeNerve.kanComposition]
    exact h

private def kanLabelPrism
    (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex)
    (α : F.Transformation G) :
    U.{u}.obj (N.{u}.obj (NativeCoherentOpposite.O B)) ⊗ (Δ[1] : SSet.{u+1}) ⟶ spaces.{u} :=
  (liftCylinderIso.{u,u+1} _).inv ≫ U.{u}.map (coherentCollageCylinder (𝟙 _)) ≫
    liftedSimplicialNerveMap (SimplicialEnrichedCollage.desc (𝟙 (NativeCoherentOpposite.O B))
      (kanLabel F hF) (kanLabel G hG) (kanLabelTransformation hF hG α))

set_option backward.isDefEq.respectTransparency false in
private theorem kanLabelPrism_source
    (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex)
    (α : F.Transformation G) :
    SSet.ι₀ ≫ kanLabelPrism hF hG α = liftedSimplicialNerveMap (kanLabel F hF) := by
  rw [kanLabelPrism, ← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
  change U.{u}.map (coherentCylinderEndpoint _ 0 ≫ coherentCollageCylinder (𝟙 _)) ≫ _ = _
  rw [coherentCollageCylinder_source]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change ((s.down.map x y ≫ 𝟙 _) ≫ (kanLabel F hF).map _ _) ≫ 𝟙 _ =
    s.down.map x y ≫ (kanLabel F hF).map _ _
  rw [Category.comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem kanLabelPrism_target
    (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex)
    (α : F.Transformation G) :
    SSet.ι₁ ≫ kanLabelPrism hF hG α = liftedSimplicialNerveMap (kanLabel G hG) := by
  rw [kanLabelPrism, ← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
  change U.{u}.map (coherentCylinderEndpoint _ 1 ≫ coherentCollageCylinder (𝟙 _)) ≫ _ = _
  rw [coherentCollageCylinder_target, (N.{u}).map_id, Category.id_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change ((s.down.map x y ≫ 𝟙 _) ≫ (kanLabel G hG).map _ _) ≫ 𝟙 _ =
    s.down.map x y ≫ (kanLabel G hG).map _ _
  rw [Category.comp_id, Category.comp_id]

open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)

private abbrev markedHomMap {C D : Type*}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) {a b : C} {c d : D}
    (ha : F.obj a = c) (hb : F.obj b = d) :
    (a ⟶[SSet.{u}] b) ⟶ (c ⟶[SSet.{u}] d) :=
  F.map a b ≫ eqToHom (by rw [ha, hb])

private theorem markedHomMap_comp {C D E : Type*}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D] [EnrichedCategory SSet.{u} E]
    (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D E)
    {a b : C} {c d : D} (ha : F.obj a = c) (hb : F.obj b = d) :
    markedHomMap (F.comp SSet.{u} G) (congrArg G.obj ha) (congrArg G.obj hb) =
      markedHomMap F ha hb ≫ G.map c d := by
  cases ha
  cases hb
  change ((F.map a b ≫ G.map _ _) ≫ 𝟙 _) = (F.map a b ≫ 𝟙 _) ≫ G.map _ _
  rw [Category.comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem intervalLabel_ext {D : Type*} [EnrichedCategory SSet.{u} D]
    {F G : EnrichedFunctor SSet.{u} (cosimplicialThickening.{u}.obj ⦋1⦌) D}
    (h₀ : F.obj coherentIntervalSource = G.obj coherentIntervalSource)
    (h₁ : F.obj coherentIntervalTarget = G.obj coherentIntervalTarget)
    (h : markedHomMap F h₀ h₁ = G.map coherentIntervalSource coherentIntervalTarget) : F = G := by
  let shape := intervalMarkedShape.{u}
  have ho (x : cosimplicialThickening.{u}.obj ⦋1⦌) : F.obj x = G.obj x := by
    rcases shape.cover x with rfl | rfl
    · exact h₀
    · exact h₁
  have diag (x : cosimplicialThickening.{u}.obj ⦋1⦌) :
      markedHomMap F (ho x) (ho x) = G.map x x := by
    have transportId {a b : D} (e : a = b) : eId SSet.{u} a ≫
        (eqToHom (by rw [e]) : (a ⟶[SSet.{u}] a) ⟶ (b ⟶[SSet.{u}] b)) = eId SSet.{u} b := by
      subst b
      exact Category.comp_id _
    have hh : eId SSet.{u} x ≫ markedHomMap F (ho x) (ho x) = eId SSet.{u} x ≫ G.map x x := by
      rw [markedHomMap, ← Category.assoc, F.map_id, G.map_id]
      exact transportId (ho x)
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rw [shape.endo_eq x (d := d.unop.len) a]
    exact ConcreteCategory.congr_hom (congr_app hh d) PUnit.unit
  refine EnrichedFunctor.ext SSet.{u} ho fun x y ↦ ?_
  rcases shape.cover x with rfl | rfl <;> rcases shape.cover y with rfl | rfl
  · exact diag _
  · exact h
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    exact fun a ↦ ((shape.back d.unop.len).false a).elim
  · exact diag _

private def kanLabelComponent (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex)
    (α : F.Transformation G) (x : NativeCoherentOpposite.O B) :
    (kanLabel F hF).obj x ⟶ (kanLabel G hG).obj x :=
  ObjectProperty.homMk (SimplicialPresheaf.Transformation.mapValue α x.unop)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedBridge_eq_component
    (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex)
    (α : F.Transformation G) (x : NativeCoherentOpposite.O B) :
    (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.{u}.map
      (coherentCollageBridge (𝟙 (NativeCoherentOpposite.O B)) x).val ≫
      liftedSimplicialNerveMap (SimplicialEnrichedCollage.desc (𝟙 (NativeCoherentOpposite.O B))
        (kanLabel F hF) (kanLabel G hG) (kanLabelTransformation hF hG α)) =
      ordinaryIntervalEdge (kanLabelComponent hF hG α x) := by
  let I := 𝟙 (NativeCoherentOpposite.O B)
  let a := SimplicialEnrichedCollage.source I x
  let b := SimplicialEnrichedCollage.target I x
  let e := coherentCollageBridge I x
  let D := SimplicialEnrichedCollage.desc I (kanLabel F hF) (kanLabel G hG)
    (kanLabelTransformation hF hG α)
  let k := kanLabelComponent hF hG α x
  let s := SSet.yonedaEquiv e.val
  let t := ordinaryChainSimplex (ComposableArrows.mk₁ k)
  have ha : s.obj coherentIntervalSource = a := (coherentNerveEdge_source _).symm.trans e.property.1
  have hb : s.obj coherentIntervalTarget = b := (coherentNerveEdge_target _).symm.trans e.property.2
  have he : coherentIntervalPathIso.hom ≫ homMap s ha hb = SimplicialEnrichedCollage.mixedEdge I x := by
    apply (SSet.unitHomEquiv _).injective
    exact (coherentNerveEdgeEquiv_apply e).symm.trans (coherentNerveEdgeEquiv_coherentCollageBridge I x)
  have hmap : coherentIntervalPathIso.hom ≫ markedHomMap (s.comp SSet.{u} D)
      (congrArg D.obj ha) (congrArg D.obj hb) = α.app x := by
    rw [markedHomMap_comp s D ha hb, ← Category.assoc]
    change (coherentIntervalPathIso.hom ≫ homMap s ha hb) ≫ D.map a b = _
    rw [he]
    exact SimplicialEnrichedCollage.mixedEdge_desc I _ _ _ x
  have hEq : s.comp SSet.{u} D = t := by
    have h₀ : (s.comp SSet.{u} D).obj coherentIntervalSource = t.obj coherentIntervalSource :=
      congrArg D.obj ha
    have h₁ : (s.comp SSet.{u} D).obj coherentIntervalTarget = t.obj coherentIntervalTarget :=
      congrArg D.obj hb
    apply intervalLabel_ext h₀ h₁
    apply (cancel_epi coherentIntervalPathIso.hom).1
    rw [show coherentIntervalPathIso.hom ≫ markedHomMap (s.comp SSet.{u} D) h₀ h₁ =
      α.app x from hmap]
    rw [ordinaryChainSimplex_map _ _ _ (by decide)]
    have hk : eHomEquiv SSet.{u} k = α.app x := by
      change curry' (uncurry' (α.app x)) = α.app x
      exact curry'_uncurry' _
    change α.app x = coherentIntervalPathIso.hom ≫
      CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} k
    rw [← Category.assoc]
    have hUnit : coherentIntervalPathIso.hom ≫ CartesianMonoidalCategory.toUnit _ = 𝟙 _ :=
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    rw [hUnit, Category.id_comp]
    exact hk.symm
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, ordinaryIntervalEdge, Equiv.apply_symm_apply]
  exact hEq

set_option backward.isDefEq.respectTransparency false in
private theorem kanLabelPrism_vertical
    (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex)
    (α : F.Transformation G) (x : NativeCoherentOpposite.O B) :
    CartesianMonoidalCategory.lift
      (SSet.const (ULift.up ((coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm x)))
      (𝟙 (Δ[1] : SSet.{u+1})) ≫ kanLabelPrism hF hG α =
      ordinaryIntervalEdge (kanLabelComponent hF hG α x) := by
  let T := N.{u}.obj (NativeCoherentOpposite.O B)
  let v := (coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm x
  have h : CartesianMonoidalCategory.lift (SSet.const (ULift.up v)) (𝟙 (Δ[1] : SSet.{u+1})) ≫
      (liftCylinderIso.{u,u+1} T).inv =
      (uliftStdIso.{u,u+1} ⦋1⦌).inv ≫ U.{u}.map
        (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  rw [kanLabelPrism, ← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, coherentCollageCylinder_vertical]
  exact liftedBridge_eq_component hF hG α x

set_option backward.isDefEq.respectTransparency false in
private theorem kanLabelPrism_homotopic
    (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex)
    (α : F.Transformation G)
    (hα : ∀ x, simplicialGeometricWeakEquivalences (SimplicialPresheaf.Transformation.mapValue α x)) :
    AreHomotopic (liftedSimplicialNerveMap (kanLabel F hF)) (liftedSimplicialNerveMap (kanLabel G hG)) := by
  let Q := U.{u}.obj (N.{u}.obj (NativeCoherentOpposite.O B))
  let P := kanLabelPrism hF hG α
  have he : IsEquivalenceEdge (curry P) := by
    rw [isEquivalenceEdge_iff_pointwise]
    simp only [uncurry_curry]
    rintro ⟨v⟩
    obtain ⟨x, rfl⟩ := (coherentNerveVertexEquiv (NativeCoherentOpposite.O B)).symm.surjective v
    rw [kanLabelPrism_vertical]
    let k := kanLabelComponent hF hG α x
    exact isIso_homMk_of_edge_eq (kanOrdinaryEdge k) _
      (by apply (Equiv.symm_apply_eq SSet.yonedaEquiv).mp; rfl) (kanOrdinaryEdge_isIso k (hα x.unop))
  have endpoint (i : Fin 2) :
      (functorSimplicialSet Q spaces.{u}).δ i (SSet.yonedaEquiv (curry P)) =
        (functorSimplicialSetVertexEquiv Q spaces.{u}).symm
          (CartesianMonoidalCategory.lift (𝟙 Q) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ P) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functionSpaceVertexEquiv_eq_yoneda_curry_fst]
    have hδ : SSet.stdSimplex.δ.{u+1} i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    apply congrArg SSet.yonedaEquiv
    rw [hδ, ← curry_natural_left, ← Category.assoc]
    apply congrArg curry
    apply congrArg (· ≫ P)
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  refine (areHomotopic_iff_exists_equivalenceEdge _ _).2
    ⟨SSet.yonedaEquiv (curry P), ?_, ?_, he⟩
  · have h := endpoint (1 : Fin 2)
    change _ = (functorSimplicialSetVertexEquiv Q spaces.{u}).symm (SSet.ι₀ ≫ P) at h
    exact h.trans (congrArg (functorSimplicialSetVertexEquiv Q spaces.{u}).symm
      (kanLabelPrism_source hF hG α))
  · have h := endpoint (0 : Fin 2)
    change _ = (functorSimplicialSetVertexEquiv Q spaces.{u}).symm (SSet.ι₁ ≫ P) at h
    exact h.trans (congrArg (functorSimplicialSetVertexEquiv Q spaces.{u}).symm
      (kanLabelPrism_target hF hG α))

private abbrev strictOriginalKan {A : SSet.{u}} (f : U.{u}.obj A.op ⟶ spaces.{u}) :
    ∀ x, ((strictOriginalPresheaf f).value x).KanComplex :=
  underlyingPresheaf_kan (initialDiagramLabel (reversedPresheaf f))

private abbrev originalLabelIndex (A : SSet.{u}) :=
  U.{u}.map (SSet.opFunctor.map (coherentRealizationAdjunction.unit.app A) ≫
    (reversedNerveIso (coherentRealization.obj A)).hom)

private theorem originalLabelIndex_comp {A : SSet.{u}} (f : U.{u}.obj A.op ⟶ spaces.{u}) :
    originalLabelIndex A ≫ liftedSimplicialNerveMap (kanLabel (strictOriginalPresheaf f)
      (strictOriginalKan f)) = f := by
  apply reversedPresheaf_injective
  rw [reversedPresheaf_from_label, strictOriginalPresheaf_nerve]

set_option backward.isDefEq.respectTransparency false in
private theorem kanLabel_precomp {C D : SmallSimplicialCategory.{u}} (i : C ⟶ D)
    (F : SimplicialPresheaf D) (hF : ∀ x, (F.value x).KanComplex) :
    (opHom i).comp SSet.{u} (kanLabel F hF) =
      kanLabel ((opHom i).comp SSet.{u} F) (fun x ↦ hF (i.obj x)) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftedNerve_precomp {C D : SmallSimplicialCategory.{u}} (i : C ⟶ D)
    {K : Type (u + 1)} [Category.{u} K] [SimplicialCategory K]
    (F : EnrichedFunctor SSet.{u} D K) :
    U.{u}.map (N.{u}.map i) ≫ liftedSimplicialNerveMap F =
      liftedSimplicialNerveMap (i.comp SSet.{u} F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem presheafInModel_eq_replacement {A : SSet.{u}} (f : U.{u}.obj A.op ⟶ spaces.{u}) :
    presheafInModel A (singularPresheaf (strictOriginalPresheaf f))
      (singularPresheaf_kan (strictOriginalPresheaf f)) =
      originalLabelIndex A ≫ liftedSimplicialNerveMap
        (kanLabel (strictOriginalPresheaf f).pointwiseKanReplacement
          (strictOriginalPresheaf f).pointwiseKanReplacement_kanComplex) := by
  rw [presheafInModel_on_every_simplex]
  have hUnit : spaceUnit A = coherentRealizationAdjunction.unit.app A ≫
      N.{u}.map (cgEnrichmentAdjunction.unit.app (coherentRealization.obj A)) := topologicalUnit_eq A
  have hIndex : oldPresentation A = originalLabelIndex A ≫ U.{u}.map
      (N.{u}.map (opHom (cgEnrichmentAdjunction.unit.app (coherentRealization.obj A)))) := by
    let i := cgEnrichmentAdjunction.unit.app (coherentRealization.obj A)
    let q := SSet.opFunctor.map (coherentRealizationAdjunction.unit.app A)
    rw [oldPresentation, hUnit, SSet.opFunctor.map_comp, Category.assoc]
    have h := reverseNerve_naturality i
    change U.{u}.map (q ≫ _) = _
    calc
      U.{u}.map (q ≫ (SSet.opFunctor.map (N.{u}.map i) ≫
          (reversedNerveIso (realizationSingularCategory A)).hom)) =
        U.{u}.map (q ≫ ((reversedNerveIso (coherentRealization.obj A)).hom ≫
          N.{u}.map (opHom i))) := congrArg (fun m ↦ U.{u}.map (q ≫ m)) h
      _ = _ := by rw [← Category.assoc, Functor.map_comp]
  rw [hIndex, Category.assoc, liftedNerve_precomp, kanLabel_precomp]
  have hCongr {F G : SimplicialPresheaf (coherentRealization.obj A)} (h : F = G)
      (hF : ∀ x, (F.value x).KanComplex) (hG : ∀ x, (G.value x).KanComplex) :
      kanLabel F hF = kanLabel G hG := by
    subst G
    rfl
  rw [hCongr (singularPresheaf_along_unit (strictOriginalPresheaf f)) _
    (strictOriginalPresheaf f).pointwiseKanReplacement_kanComplex]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem originalModel_homotopic {A : SSet.{u}} (f : U.{u}.obj A.op ⟶ spaces.{u}) :
    AreHomotopic f (presheafInModel A (singularPresheaf (strictOriginalPresheaf f))
      (singularPresheaf_kan (strictOriginalPresheaf f))) := by
  let F := strictOriginalPresheaf f
  have h := AreHomotopic.comp_left (originalLabelIndex A)
    (kanLabelPrism_homotopic (strictOriginalKan f) F.pointwiseKanReplacement_kanComplex
      F.pointwiseKanReplacementUnit F.pointwiseKanReplacementUnit_weakEquivalence)
  exact Eq.mp (congrArg₂ (fun a b ↦ AreHomotopic a b) (originalLabelIndex_comp f)
    (presheafInModel_eq_replacement f).symm) h

end ReplacementComparison


section ChangeRepresentingPoint

set_option backward.isDefEq.respectTransparency false in
private theorem oppositePointUnder_zigzag {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    LeftFibrationCovariantZigzag (pointUnderFamily (SSet.opObjEquiv.symm x))
      (pointUnderFamily (SSet.opObjEquiv.symm y)) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨H, hx, hy⟩ := exists_coherentIso_of_isomorphic_vertices e
  let d := SSet.opFunctor.map H
  let P := Over.mk (simplicialUndercategoryProjection d)
  have hP : leftFibrations P.hom := by
    exact (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection d)
  have step (t : SSet.coherentIso.{u} _⦋0⦌) :
      LeftFibrationCovariantZigzag P
        (pointUnderFamily (SSet.opObjEquiv.symm (H.app (op ⦋0⦌) t))) := by
    let i := reversePoint (SSet.const t : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)
    have hi : IsRightAnodyne i :=
      isRightAnodyne_comp_of_isIso ((isLeftAnodyne_iff_op_isRightAnodyne _).1
        (isLeftAnodyne_const_coherentIso t))
    let r := i ≫ d
    have hr : r = SSet.const (SSet.opObjEquiv.symm (H.app (op ⦋0⦌) t)) := by
      change reversePoint (SSet.const t) ≫ SSet.opFunctor.map H = _
      rw [← reversePoint_comp, SSet.const_comp]
      apply SSet.yonedaEquiv.injective
      rfl
    let g := simplicialUndercategoryChange (r := r) d i (𝟙 _) (by rw [Category.comp_id])
    have hg : trivialKanFibrations g :=
      trivialKanFibrations_simplicialUndercategoryRestrict i hi d
    have hgOver : g ≫ simplicialUndercategoryProjection r = P.hom := by
      exact (simplicialUndercategoryChange_projection d i (𝟙 _) _).trans (Category.comp_id _)
    let a : P ⟶ Over.mk (simplicialUndercategoryProjection r) := Over.homMk g hgOver
    have hQ := (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection r)
    have hZ : LeftFibrationCovariantZigzag P (Over.mk (simplicialUndercategoryProjection r)) :=
      Relation.EqvGen.rel _ _ ⟨hP, hQ, a,
        covariantHEquivalences_of_rlp_monomorphisms a (trivialKanFibrations_eq_rlp_monomorphisms ▸ hg)⟩
    change LeftFibrationCovariantZigzag P (Over.mk (simplicialUndercategoryProjection _))
    rw [← hr]
    exact hZ
  have a := step SSet.coherentIso.x₀
  have b := step SSet.coherentIso.x₁
  rw [hx] at a
  rw [hy] at b
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ a) b

set_option backward.isDefEq.respectTransparency false in
private theorem printedOppositeYonedaRepresentedFamily_zigzag {A : SSet.{u}}
    {f g : U.{u}.obj A.op ⟶ spaces.{u}} (h : AreHomotopic f g) :
    LeftFibrationCovariantZigzag (printedOppositeYonedaRepresentedFamily A f)
      (printedOppositeYonedaRepresentedFamily A g) := by
  obtain ⟨e⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)
  exact zigzag_pullback (printedOppositeYonedaEmbedding A) (oppositePointUnder_zigzag e)

end ChangeRepresentingPoint

public section

/-- Corrected HTT Lemma 5.5.2.1, in its left-fibration form. For the actual
presheaf vertex, the actual represented left fibration on the opposite
presheaf category is restricted along the opposite of the original Yoneda
embedding. That restriction is classified by the given diagram itself. -/
theorem printedOppositeYonedaRepresentedFamily_zigzag_of_original
    (A : SSet.{u}) (f : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u}) :
    LeftFibrationCovariantZigzag (printedOppositeYonedaRepresentedFamily A f)
      (Over.mk (pullback.snd pointedSpacesProjection f)) := by
  let P := singularPresheaf (strictOriginalPresheaf f)
  let hP := singularPresheaf_kan (strictOriginalPresheaf f)
  have h := originalModel_homotopic f
  exact Relation.EqvGen.trans _ _ _ (printedOppositeYonedaRepresentedFamily_zigzag h)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (originalFamilyComparison A P hP))
      (Relation.EqvGen.trans _ _ _ (modelClassifiesPresheaf A P hP)
        (pointedSpacesPullback_zigzag_of_areHomotopic h.symm)))

end


section LiftClassifier

open MorphismProperty

set_option backward.isDefEq.respectTransparency false in
private theorem leftFibrations_liftClassifier {K E : SSet.{u+1}} {p : E ⟶ K}
    (hp : leftFibrations p) : leftFibrations (V.{u}.map p) := by
  apply (leftFibrations_iff_op_rightFibrations _).2
  change rightFibrations (V.{u}.map (SSet.opFunctor.map p))
  exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)

private abbrev liftedClassifierPoint {K : SSet.{u+1}} (v : (Δ[0] : SSet.{u+1}) ⟶ K) :=
  (uliftStdIso.{u+1,u+2} ⦋0⦌).inv ≫ V.{u}.map v

set_option backward.isDefEq.respectTransparency false in
private theorem classifierFiber_lift {K : SSet.{u+1}} (P : Over K)
    (v : (Δ[0] : SSet.{u+1}) ⟶ K) :
    IsPullback (V.{u}.map (pullback.fst P.hom v))
      (V.{u}.map (pullback.snd P.hom v) ≫ (uliftStdIso.{u+1,u+2} ⦋0⦌).hom)
      ((Over.post V.{u}).obj P).hom (liftedClassifierPoint v) := by
  let e := uliftStdIso.{u+1,u+2} ⦋0⦌
  let : PreservesLimitsOfShape WalkingCospan V.{u} := by
    unfold V SSet.uliftFunctor
    infer_instance
  refine ((IsPullback.of_hasPullback P.hom v).map V.{u}).of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp only [Iso.refl_hom, Category.id_comp]; rfl) (by simp) ?_
  exact (Iso.hom_inv_id_assoc e _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem classifierZigzag_lift {K : SSet.{u+1}} {P Q : Over K}
    (h : LeftFibrationCovariantZigzag P Q) :
    LeftFibrationCovariantZigzag ((Over.post V.{u}).obj P) ((Over.post V.{u}).obj Q) := by
  exact LeftFibrationCovariantZigzag.ulift h

private def liftedPointUnderIso {K : SSet.{u+1}} (x : K _⦋0⦌) :
    V.{u}.obj (pointUnderFamily x).left ≅ (pointUnderFamily (C := V.{u}.obj K) (ULift.up x)).left :=
  let p := (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ K)
  let h := lift_const_zero.{u+1,u+2} x
  V.{u}.mapIso (simplicialUndercategoryIsoShared p) ≪≫ uliftJoinExtensionsIso.{u+1,u+2} p ≪≫
    reindexJoinIso (uliftStdIso.{u+1,u+2} ⦋0⦌).symm (V.{u}.map p) ≪≫
    eqToIso (congrArg joinExtensions h) ≪≫ (simplicialUndercategoryIsoShared _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointUnderIso_projection {K : SSet.{u+1}} (x : K _⦋0⦌) :
    (liftedPointUnderIso x).hom ≫ (pointUnderFamily (C := V.{u}.obj K) (ULift.up x)).hom =
      V.{u}.map (pointUnderFamily x).hom := by
  simp only [liftedPointUnderIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom]
  change _ ≫ _ ≫ _ ≫ _ ≫ (simplicialUndercategoryIsoShared _).inv ≫
    simplicialUndercategoryProjection _ = _
  have h := simplicialUndercategoryIsoShared_projection
    (SSet.const (ULift.up x) : (Δ[0] : SSet.{u+2}) ⟶ V.{u}.obj K)
  rw [← h, Iso.inv_hom_id_assoc, eqToIso_joinExtensions_projection]
  change V.{u}.map (simplicialUndercategoryIsoShared _).hom ≫ _ ≫
    joinExtensionsRestrict _ _ ≫ joinExtensionsProjection _ = _
  rw [joinExtensionsRestrict_projection, uliftJoinExtensionsIso_projection,
    ← Functor.map_comp, simplicialUndercategoryIsoShared_projection]
  · rfl
  · exact lift_const_zero.{u+1,u+2} x

set_option backward.isDefEq.respectTransparency false in
private def liftedPointUnderPullbackIso {K X : SSet.{u+1}} (x : K _⦋0⦌) (g : X ⟶ K) :
    (Over.post V.{u}).obj ((Over.pullback g).obj (pointUnderFamily x)) ≅
      (Over.pullback (V.{u}.map g)).obj (pointUnderFamily (C := V.{u}.obj K) (ULift.up x)) := by
  let p := (pointUnderFamily x).hom
  let q := (pointUnderFamily (C := V.{u}.obj K) (ULift.up x)).hom
  let i := liftedPointUnderIso x
  let : PreservesLimitsOfShape WalkingCospan V.{u} := by
    unfold V SSet.uliftFunctor
    infer_instance
  have hs : IsPullback (V.{u}.map (pullback.fst p g) ≫ i.hom) (V.{u}.map (pullback.snd p g))
      q (V.{u}.map g) :=
    ((IsPullback.of_hasPullback p g).map V.{u}).of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm (by simp) (by simpa [i, p, q] using (liftedPointUnderIso_projection x).symm)
      (by simp)
  exact Over.isoMk hs.isoPullback hs.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
private theorem printedOppositeYonedaRepresentedDiagram_classifies
    (A : SSet.{u}) (f : U.{u}.obj A.op ⟶ spaces.{u}) :
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (printedOppositeYonedaRepresentedDiagram A f)))
      ((Over.post V.{u}).obj (printedOppositeYonedaRepresentedFamily A f)) := by
  let P := (printedPresheaves A).op
  let a : P _⦋0⦌ := SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _ f)
  let b := V.{u}.map (printedOppositeYonedaEmbedding A)
  let q := realizationSingularCovariantPresentation P
  let F := printedCovariantYonedaRestriction a
  have hq := (realizationSingularCovariantPresentation_isCategoricalEquivalence P).categoricalEquivalences
  let : (V.{u}.obj P).Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let B := realizationSingularCategory P.op
  let hKan (x y : coherentYonedaLift.{u+1} B) : (x ⟶[SSet.{u+2}] y).KanComplex :=
    (kanComplex_ulift_iff _).2 (rsKan P.op x.down y.down)
  let : (N.{u+2}.obj (coherentYonedaLift.{u+1} B)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ hKan
  let : (N.{u+2}.obj (coherentYonedaLift.{u+1} B)).op.Quasicategory := quasicategory_op
  let Y := pointUnderFamily (q.app (op ⦋0⦌) (ULift.up a))
  have hY : leftFibrations Y.hom := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  let liftedFamily := (Over.pullback b).obj (pointUnderFamily (ULift.up a))
  have hLift : leftFibrations liftedFamily.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
  have hIso : LeftFibrationCovariantZigzag
      ((Over.post V.{u}).obj (printedOppositeYonedaRepresentedFamily A f)) liftedFamily :=
    LeftFibrationCovariantZigzag.of_iso (liftedPointUnderPullbackIso a (printedOppositeYonedaEmbedding A)) hLift
  have h₀ : LeftFibrationCovariantZigzag liftedFamily ((Over.pullback (b ≫ q)).obj Y) :=
    pointUnderComparison_pullback_zigzag q (ULift.up a) b
      (fun x ↦ geometric_rightMap_of_categorical q hq _ _)
  have h₁ : LeftFibrationCovariantZigzag
      ((Over.pullback b).obj (Over.mk (pullback.snd pointedSpacesProjection F)))
      ((Over.pullback b).obj ((Over.pullback q).obj Y)) :=
    zigzag_pullback b (printedCovariantYonedaRestriction_zigzag a (AreHomotopic.refl F))
  have h₂ : LeftFibrationCovariantZigzag ((Over.pullback b).obj ((Over.pullback q).obj Y))
      ((Over.pullback (b ≫ q)).obj Y) :=
    LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp b q).app Y).symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hY)
  let S := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection F) b).paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection F)
  have h₃ : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (b ≫ F)))
      ((Over.pullback b).obj (Over.mk (pullback.snd pointedSpacesProjection F))) :=
    LeftFibrationCovariantZigzag.of_iso (Over.isoMk S.isoPullback S.isoPullback_hom_snd).symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))
  exact Relation.EqvGen.trans _ _ _ h₃ (Relation.EqvGen.trans _ _ _ h₁
    (Relation.EqvGen.trans _ _ _ h₂ (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ hIso h₀))))

end LiftClassifier

public section

/-- The same represented family after enlarging the value universe to the
universe of the mapping spaces of the presheaf category. -/
theorem printedOppositeYonedaRepresentedFamily_lift_zigzag
    (A : SSet.{u}) (f : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u}) :
    LeftFibrationCovariantZigzag
      ((Over.post (SSet.uliftFunctor.{u+2,u+1})).obj (printedOppositeYonedaRepresentedFamily A f))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{u+2,u+1}).map f ≫ spacesValueUniverseLift))) :=
  Relation.EqvGen.trans _ _ _
    (classifierZigzag_lift (printedOppositeYonedaRepresentedFamily_zigzag_of_original A f))
    (LeftFibrationCovariantZigzag.of_iso (pointedSpacesValueUniverseLiftPullbackIso f)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))


private abbrev emptyYonedaValue : KanCat.{u} :=
  ⟨(SimplicialObject.const (Type u)).obj PEmpty, kanComplex_const PEmpty⟩

/-- The printed variance fails on a point. The original empty presheaf has no
points, whereas its mapping space to the actual Yoneda image has a point. -/
theorem printedOppositeYoneda_corepresented_counterexample :
    IsEmpty (((SimplicialObject.const (Type u)).obj PEmpty) _⦋0⦌) ∧
      Nonempty ((HigherToposTheory.rightMappingSpace
        (presheaves.const (Δ[0] : SSet.{u})
          ⟨(SimplicialObject.const (Type u)).obj PEmpty, kanComplex_const PEmpty⟩)
        ((printedYonedaEmbedding (Δ[0] : SSet.{u})).app
          (op ⦋0⦌) (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0)))) _⦋0⦌) := by
  refine ⟨⟨fun z ↦ PEmpty.elim z⟩, ?_⟩
  let e := presheaves.pointIso.{u}
  let x := presheaves.const (Δ[0] : SSet.{u}) emptyYonedaValue
  let y := (printedYonedaEmbedding (Δ[0] : SSet.{u})).app (op ⦋0⦌)
    (ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0))
  let E := emptyYonedaValue.{u}
  let Y := spaces.vertexEquiv (e.hom.app (op ⦋0⦌) y)
  have hx : e.hom.app (op ⦋0⦌) x = spaces.ofKan E :=
    (presheaves.pointIso_hom_app x).trans (presheaves.pointVertexEquiv_const E)
  have hy : e.hom.app (op ⦋0⦌) y = spaces.ofKan Y := (spaces.vertexEquiv.symm_apply_apply _).symm
  let k : E ⟶ Y := ObjectProperty.homMk ((SSet.isInitialOfNotNonempty
    (show ¬ E.obj.Nonempty from fun ⟨z⟩ ↦ PEmpty.elim z)).to Y.obj)
  let v := SSet.yonedaEquiv (liftedSpaceMapPoint k ≫ spacesInternalHomToRightMapping E Y)
  let d := HigherToposTheory.rightMappingSpaceMap e.hom x y
  let : IsIso d := isIso_rightMappingSpaceMap_of_iso e x y
  have hv : Nonempty ((HigherToposTheory.rightMappingSpace (e.hom.app (op ⦋0⦌) x)
      (e.hom.app (op ⦋0⦌) y)) _⦋0⦌) := by
    rw [hx, hy]
    exact ⟨v⟩
  exact hv.map ((inv d).app (op ⦋0⦌))


/-- In the common value universe, the original represented composite and the
original presheaf classify equivalent left fibrations over the lifted index. -/
theorem printedOppositeYonedaRepresentedDiagram_zigzag
    (A : SSet.{u}) (f : (SSet.uliftFunctor.{u+1,u}).obj A.op ⟶ spaces.{u}) :
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (printedOppositeYonedaRepresentedDiagram A f)))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{u+2,u+1}).map f ≫ spacesValueUniverseLift))) :=
  Relation.EqvGen.trans _ _ _ (printedOppositeYonedaRepresentedDiagram_classifies A f)
    (printedOppositeYonedaRepresentedFamily_lift_zigzag A f)


/-- The corrected represented composite on the original index S, using the
literal Yoneda embedding for Sᵒᵖ and the canonical double-opposite identification. -/
def printedRepresentedDiagramOnOppositePresheaves
    (S : SSet.{u}) (f : (SSet.uliftFunctor.{u+1,u}).obj S ⟶ spaces.{u}) :
    (SSet.uliftFunctor.{u+2,u+1}).obj ((SSet.uliftFunctor.{u+1,u}).obj S) ⟶ spaces.{u+1} :=
  (SSet.uliftFunctor.{u+2,u+1}).map
    ((SSet.uliftFunctor.{u+1,u}).map (SSet.opFunctorCompOpFunctorIso.app S).inv) ≫
      printedOppositeYonedaRepresentedDiagram S.op
        ((SSet.uliftFunctor.{u+1,u}).map (SSet.opFunctorCompOpFunctorIso.app S).hom ≫ f)

set_option backward.isDefEq.respectTransparency false in
/-- Corrected HTT Lemma 5.5.2.1 on the original simplicial set S. The composite
and the value lift of the given f give equivalent classifiers over S. -/
theorem printedRepresentedDiagramOnOppositePresheaves_zigzag
    (S : SSet.{u}) (f : (SSet.uliftFunctor.{u+1,u}).obj S ⟶ spaces.{u}) :
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (printedRepresentedDiagramOnOppositePresheaves S f)))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{u+2,u+1}).map f ≫ spacesValueUniverseLift))) := by
  let e := U.{u}.mapIso (SSet.opFunctorCompOpFunctorIso.app S)
  let b := V.{u}.map e.inv
  let F := printedOppositeYonedaRepresentedDiagram S.op (e.hom ≫ f)
  let G := V.{u}.map (e.hom ≫ f) ≫ spacesValueUniverseLift
  have h := zigzag_pullback b (printedOppositeYonedaRepresentedDiagram_zigzag S.op (e.hom ≫ f))
  have hnorm : b ≫ G = V.{u}.map f ≫ spacesValueUniverseLift := by
    change V.{u}.map e.inv ≫ (V.{u}.map (e.hom ≫ f) ≫ spacesValueUniverseLift) = _
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]
  have comparison (p : _ ⟶ spaces.{u+1}) :
      LeftFibrationCovariantZigzag
        ((Over.pullback b).obj (Over.mk (pullback.snd pointedSpacesProjection p)))
        (Over.mk (pullback.snd pointedSpacesProjection (b ≫ p))) := by
    let sq := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection p) b).paste_horiz
      (IsPullback.of_hasPullback pointedSpacesProjection p)
    exact LeftFibrationCovariantZigzag.of_iso (Over.isoMk sq.isoPullback sq.isoPullback_hom_snd)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have hG := Eq.mp (congrArg (fun p =>
    LeftFibrationCovariantZigzag
      ((Over.pullback b).obj (Over.mk (pullback.snd pointedSpacesProjection G)))
      (Over.mk (pullback.snd pointedSpacesProjection p))) hnorm) (comparison G)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (comparison F))
    (Relation.EqvGen.trans _ _ _ h hG)

end



end

end HigherToposTheory
