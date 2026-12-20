module

public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
public import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
public import HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability

import all HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import LeanFormalizations.Quasicategories.RightMappingSpaceStdSimplex

/-!
# Detecting right adjoints in the enriched homotopy category

[HTT Proposition 5.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=363)
uses the coCartesian interval associated to the original functor. Composition with its
coCartesian lifts identifies the mixed homs with the homs of the target. The enriched adjunction
then represents these mixed homs, with naturality in both variables. The image of the representing
identity is realized by an actual forward edge. The enriched Cartesian-edge criterion and the
Cartesian cylinder of the same interval give a simplicial right adjoint.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
  (opEdgeMap op_const quasicategory_op isPullback_rightMappingSpaceMap
    isTerminal_rightMappingSpace_stdSimplex rightMappingSpaceMap_comp rightMappingSpacePostcompose
    toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}}

local notation "I" => Δ[1]
local notation "revI" => (stdSimplex.opIso ⦋1⦌)
local notation "doubleOp" => SSet.opFunctorCompOpFunctorIso

/-- The coCartesian interval of a functor is the opposite of the canonical
Cartesian interval of its opposite, with the endpoints reversed. -/
def cocartesianIntervalCorrespondence (f : C ⟶ D) : IntervalCorrespondence C D := by
  let N := CartesianIntervalCorrespondence.correspondence (SSet.opFunctor.map f)
  let s : C ⟶ correspondenceFiber (oppositeIntervalProjection N.projection) 0 :=
    ((doubleOp).app C).inv ≫ SSet.opFunctor.map N.target ≫
      (oppositeCorrespondenceFiberIso N.projection 1).hom
  let t : D ⟶ correspondenceFiber (oppositeIntervalProjection N.projection) 1 :=
    ((doubleOp).app D).inv ≫ SSet.opFunctor.map N.source ≫
      (oppositeCorrespondenceFiberIso N.projection 0).hom
  let : IsIso s := by dsimp [s, N]; infer_instance
  let : IsIso t := by dsimp [t, N]; infer_instance
  exact ⟨N.total.op, oppositeIntervalProjection N.projection, s, t,
    SSet.categoricalEquivalences.of_isIso s, SSet.categoricalEquivalences.of_isIso t⟩

instance cocartesianIntervalCorrespondence_source_isIso (f : C ⟶ D) :
    IsIso (cocartesianIntervalCorrespondence f).source := by
  unfold cocartesianIntervalCorrespondence
  dsimp only
  infer_instance

instance cocartesianIntervalCorrespondence_target_isIso (f : C ⟶ D) :
    IsIso (cocartesianIntervalCorrespondence f).target := by
  unfold cocartesianIntervalCorrespondence
  dsimp only
  infer_instance

private theorem cocartesianIntervalCorrespondence_sourceInclusion (f : C ⟶ D) :
    (cocartesianIntervalCorrespondence f).sourceInclusion = ((doubleOp).app C).inv ≫
      SSet.opFunctor.map (CartesianIntervalCorrespondence.correspondence (SSet.opFunctor.map f)).targetInclusion := by
  unfold IntervalCorrespondence.sourceInclusion cocartesianIntervalCorrespondence
  dsimp only
  rw [Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun q ↦ _ ≫ _ ≫ q) (oppositeCorrespondenceFiberIso_hom_fst _ (1 : Fin 2))

private theorem cocartesianIntervalCorrespondence_targetInclusion (f : C ⟶ D) :
    (cocartesianIntervalCorrespondence f).targetInclusion = ((doubleOp).app D).inv ≫
      SSet.opFunctor.map (CartesianIntervalCorrespondence.correspondence (SSet.opFunctor.map f)).sourceInclusion := by
  unfold IntervalCorrespondence.targetInclusion cocartesianIntervalCorrespondence
  dsimp only
  rw [Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun q ↦ _ ≫ _ ≫ q) (oppositeCorrespondenceFiberIso_hom_fst _ (0 : Fin 2))

private def oppositePrism (K : SSet.{u}) : K.op ⊗ I ⟶ (K ⊗ I).op :=
  K.op ◁ (revI).inv

private theorem oppositePrism_face (K : SSet.{u}) (i : Fin 2) :
    IntervalCorrespondence.intervalFace K.op i ≫ oppositePrism K =
      SSet.opFunctor.map (IntervalCorrespondence.intervalFace K i.rev) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  apply Prod.ext
  · rfl
  · change (revI).inv.app n ((SSet.const (stdSimplex.obj₀Equiv.symm i) : K.op ⟶ I).app n a) =
      (SSet.opFunctor.map (SSet.const (stdSimplex.obj₀Equiv.symm i.rev) : K ⟶ I)).app n a
    apply SSet.opObjEquiv.injective
    apply SSet.stdSimplex.ext
    intro j
    rfl

private theorem oppositePrism_edge {K : SSet.{u}} (x : K.op _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ oppositePrism K =
      opEdgeMap (IntervalCorrespondence.intervalEdge (SSet.opObjEquiv x)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  apply Prod.ext
  · change (SSet.const x : I ⟶ K.op).app n a =
      ((revI).inv ≫ SSet.opFunctor.map (SSet.const (SSet.opObjEquiv x) : I ⟶ K)).app n a
    rw [op_const, Equiv.symm_apply_apply, SSet.comp_const]
  · rfl

private theorem intervalFace_whiskerRight {K L : SSet.{u}} (f : K ⟶ L) (i : Fin 2) :
    IntervalCorrespondence.intervalFace K i ≫ (f ▷ I) =
      f ≫ IntervalCorrespondence.intervalFace L i := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd, SSet.comp_const, Category.comp_id, Category.id_comp]

private theorem intervalEdge_whiskerRight {K L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ (f ▷ I) =
      IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.lift_snd, SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The cylinder of the coCartesian interval has the original functor as its
target diagram and the original source inclusion as its source diagram. -/
def cocartesianIntervalCylinder (f : C ⟶ D) : (cocartesianIntervalCorrespondence f).Cylinder
    (cocartesianIntervalCorrespondence f).sourceInclusion
    (f ≫ (cocartesianIntervalCorrespondence f).targetInclusion) := by
  let U := CartesianIntervalCorrespondence.associatedRightCylinder (SSet.opFunctor.map f)
  let j := ((doubleOp).app C).inv
  refine ⟨(j ▷ I) ≫ oppositePrism C.op ≫ SSet.opFunctor.map U.hom, ?_, ?_, ?_⟩
  · change (j ▷ I) ≫ oppositePrism C.op ≫ SSet.opFunctor.map U.hom ≫
      SSet.opFunctor.map _ ≫ (revI).hom = _
    rw [← Functor.map_comp_assoc, U.over]
    change (j ▷ I) ≫ (C.op.op ◁ (revI).inv) ≫ snd C.op.op (I).op ≫ (revI).hom = _
    simp only [CartesianMonoidalCategory.whiskerLeft_snd_assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact CartesianMonoidalCategory.whiskerRight_snd j I
  · rw [cocartesianIntervalCorrespondence_sourceInclusion]
    change IntervalCorrespondence.intervalFace C 0 ≫ (j ▷ I) ≫ oppositePrism C.op ≫
      SSet.opFunctor.map U.hom = _
    rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
    change j ≫ IntervalCorrespondence.intervalFace C.op.op 0 ≫
      oppositePrism C.op ≫ SSet.opFunctor.map U.hom = _
    rw [← Category.assoc (IntervalCorrespondence.intervalFace C.op.op 0),
      oppositePrism_face, ← Functor.map_comp]
    exact congrArg (fun h ↦ j ≫ SSet.opFunctor.map h) U.atTarget
  · rw [cocartesianIntervalCorrespondence_targetInclusion]
    change IntervalCorrespondence.intervalFace C 1 ≫ (j ▷ I) ≫ oppositePrism C.op ≫
      SSet.opFunctor.map U.hom = _
    rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
    change j ≫ IntervalCorrespondence.intervalFace C.op.op 1 ≫
      oppositePrism C.op ≫ SSet.opFunctor.map U.hom = _
    rw [← Category.assoc (IntervalCorrespondence.intervalFace C.op.op 1),
      oppositePrism_face, ← Functor.map_comp]
    change j ≫ SSet.opFunctor.map (IntervalCorrespondence.intervalFace C.op 0 ≫ U.hom) = _
    rw [U.atSource, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun v ↦ v ≫ SSet.opFunctor.map _) ((doubleOp).inv.naturality f).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual component of the coCartesian cylinder is a coCartesian edge. -/
theorem cocartesianIntervalCylinder_edge_isCocartesian [D.Quasicategory]
    (f : C ⟶ D) (x : C _⦋0⦌) :
    IsCocartesianEdge (cocartesianIntervalCorrespondence f).projection
      (IntervalCorrespondence.intervalEdge x ≫ (cocartesianIntervalCylinder f).hom) := by
  let g := SSet.opFunctor.map f
  let U := CartesianIntervalCorrespondence.associatedRightCylinder g
  let x' := SSet.opObjEquiv (((doubleOp).app C).inv.app (op ⦋0⦌) x)
  change IsCocartesianEdge (oppositeIntervalProjection (CartesianIntervalCorrespondence.correspondence g).projection)
    (IntervalCorrespondence.intervalEdge x ≫
      (((doubleOp).app C).inv ▷ I) ≫ oppositePrism C.op ≫ SSet.opFunctor.map U.hom)
  rw [← Category.assoc, intervalEdge_whiskerRight, ← Category.assoc, oppositePrism_edge,
    ← LeanFormalizations.Quasicategories.opEdgeMap_comp]
  let p := (CartesianIntervalCorrespondence.correspondence g).projection
  let e := IntervalCorrespondence.intervalEdge x' ≫ U.hom
  change IsCocartesianEdge (SSet.opFunctor.map p ≫ (revI).hom) (opEdgeMap e)
  let : D.op.Quasicategory := quasicategory_op
  have he := (isCartesianEdge_iff_isCocartesianEdge_op p e).1
    (CartesianIntervalCorrespondence.associatedRightCylinder_edge_isCartesian g x')
  apply (isCocartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCocartesianEdge_comp _ _ _
    ((isCocartesianEdge_iff_shared _ _).1 he)
  apply (isCocartesianEdge_iff_shared _ _).1
  exact isCartesianEdge_of_isIso _ _

/-- The coCartesian interval is associated to the given simplicial functor. -/
theorem cocartesianIntervalCorrespondence_isAssociatedLeft [D.Quasicategory] (f : C ⟶ D) :
    (cocartesianIntervalCorrespondence f).IsAssociatedLeft f :=
  ⟨cocartesianIntervalCylinder f, cocartesianIntervalCylinder_edge_isCocartesian f⟩

private abbrev P : SSet.{u} := Δ[0]

local notation "RM" => LeanFormalizations.Quasicategories.rightMappingSpace
local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap
local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "hC" => SimplicialMap.homotopyEnrichment
local notation "hF" => SimplicialMap.homotopyEnrichedFunctor
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

variable {X Y : SSet.{u}}

instance cocartesianIntervalCorrespondence_innerFibration [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) : InnerFibration (cocartesianIntervalCorrespondence f).projection := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let g := SSet.opFunctor.map f
  exact (innerFibration_oppositeIntervalProjection_iff
    (CartesianIntervalCorrespondence.correspondence g).projection).2
    (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration

/-- The associated interval of the original functor is coCartesian. -/
theorem isCocartesianFibration_cocartesianIntervalCorrespondence [C.Quasicategory] [D.Quasicategory]
    (f : C ⟶ D) : IsCocartesianFibration (cocartesianIntervalCorrespondence f).projection :=
  (cocartesianIntervalCorrespondence f).isCocartesianFibration_of_associatedLeft
    (cocartesianIntervalCorrespondence_isAssociatedLeft f)

private theorem fiberInclusion_over (p : X ⟶ I) (i : Fin 2) :
    (pullback.fst p (SSet.const (X := P) (stdSimplex.obj₀Equiv.symm i))) ≫ p =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  rw [pullback.condition, SSet.comp_const]

private theorem fiberInclusion_vertex (p : X ⟶ I) (i : Fin 2) (x : (correspondenceFiber p i) _⦋0⦌) :
    p.app (op ⦋0⦌) ((pullback.fst p (SSet.const (X := P) (stdSimplex.obj₀Equiv.symm i))).app
      (op ⦋0⦌) x) = stdSimplex.obj₀Equiv.symm i := by
  have h := congrArg (fun f : correspondenceFiber p i ⟶ I ↦ f.app (op ⦋0⦌) x)
    (fiberInclusion_over p i)
  change _ = (SSet.const (X := correspondenceFiber p i) (stdSimplex.obj₀Equiv.symm i)).app
    (op ⦋0⦌) x
  exact h

set_option maxHeartbeats 400000 in
private theorem isIso_rightMappingSpaceMap_fiber (p : X ⟶ I) (i : Fin 2)
    (x y : (correspondenceFiber p i) _⦋0⦌) :
    IsIso (RMMap (pullback.fst p (SSet.const (X := P) (stdSimplex.obj₀Equiv.symm i))) x y) := by
  let f : P ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let a := pullback.fst p f
  let b := pullback.snd p f
  let pb := IsPullback.of_hasPullback p f
  let pbr := isPullback_rightMappingSpaceMap pb x y
  have h0 (z : (correspondenceFiber p i) _⦋0⦌) :
      b.app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  have ht : IsTerminal (RM (b.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) y)) := by
    rw [h0 x, h0 y]
    exact isTerminal_rightMappingSpace_stdSimplex (le_refl (0 : Fin 1))
  have hs : IsTerminal (RM (p.app (op ⦋0⦌) (a.app (op ⦋0⦌) x))
      (p.app (op ⦋0⦌) (a.app (op ⦋0⦌) y))) := by
    have hx : p.app (op ⦋0⦌) (a.app (op ⦋0⦌) x) = stdSimplex.obj₀Equiv.symm i :=
      fiberInclusion_vertex p i x
    have hy : p.app (op ⦋0⦌) (a.app (op ⦋0⦌) y) = stdSimplex.obj₀Equiv.symm i :=
      fiberInclusion_vertex p i y
    rw [hx, hy]
    exact isTerminal_rightMappingSpace_stdSimplex (le_refl i)
  exact pbr.isIso_fst_of_isIso (isIso_of_isTerminal ht hs _)

private theorem isIso_rightMappingSpaceMap_initialFiber (p : X ⟶ I)
    (x y : (correspondenceSourceFiber p) _⦋0⦌) :
    IsIso (RMMap (correspondenceSourceInclusion p) x y) := by
  have h (a : P ⟶ I) (ha : a = SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (x y : (pullback p a) _⦋0⦌) : IsIso (RMMap (pullback.fst p a) x y) := by
    subst a
    exact isIso_rightMappingSpaceMap_fiber p 0 x y
  exact h _ stdSimplex.δ_one_eq_const x y

private theorem isIso_homotopyHomMap_of_isIso_mappingSpace [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) (x y : X _⦋0⦌) [IsIso ((Q).map (RMMap f x y))] :
    IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := by
  rw [← isIso_comp_left_iff (rightMappingSpaceHomotopyIso x y).hom,
    ← rightMappingSpaceHomotopyIso_naturality]
  infer_instance

private theorem isIso_homotopyHomMap_of_isIso_mappingSpaceTo [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    [IsIso ((Q).map (RMMap f x y))]
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    IsIso (homotopyHomMap f hx hy) := by
  subst x' y'
  exact isIso_homotopyHomMap_of_isIso_mappingSpace f x y

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with a coCartesian edge is invertible on the actual
enriched Homs into the final fiber. -/
theorem isIso_enrichedHomPrecompose_of_cocartesianEdge (p : X ⟶ I) [InnerFibration p]
    {x y z : X _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv.symm e.edge ≫ p = 𝟙 _)
    (h : IsCocartesianEdge p (SSet.yonedaEquiv.symm e.edge))
    (hz : p.app (op ⦋0⦌) z = stdSimplex.obj₀Equiv.symm 1) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e) (vtx X z)) := by
  let p' := oppositeIntervalProjection p
  let z' := SSet.opObjEquiv.symm z
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let : X.op.Quasicategory := quasicategory_op
  have hcart := (isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose p'
    (oppositeIntervalEdge e) (oppositeIntervalEdge_over_forward p e he)).1
      ((isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalEdge p e).1 h) z'
      ((oppositeIntervalProjection_vertex_eq_iff p z 1).2 hz)
  rw [oppositeIntervalEdge_eq_opEdge] at hcart
  let m := rightMappingSpacePostcompose z' (opEdge e)
  have : IsIso ((Q).map m) := Localization.inverts Q simplicialGeometricWeakEquivalences m
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).2 hcart)
  have : IsIso (homotopyHomPostcompose (vtx X.op z') (homotopyEnrichmentEdge (opEdge e))) := by
    rw [← isIso_comp_left_iff (rightMappingSpaceHomotopyIso z' _).hom,
      ← rightMappingSpaceHomotopyIso_postcompose z' (opEdge e)]
    infer_instance
  have k := geometricHomOppositeIso_postcompose (c := z) (homotopyEnrichmentEdge (opEdge e))
  rw [geometricHomOppositeIso_edge] at k
  rw [← isIso_comp_left_iff (geometricHomOppositeIso y z).hom, ← k]
  infer_instance

private theorem enrichedPrecomp_eComp {E : Type u} [EnrichedCategory H E] {a b c d : E}
    (η : 𝟙_ H ⟶ (a ⟶[H] b)) :
    eComp H b c d ≫ homotopyHomPrecompose η d =
      homotopyHomPrecompose η c ▷ (c ⟶[H] d) ≫ eComp H a c d :=
  eComp_pre a b c d η

private theorem eComp_middle {E : Type u} [EnrichedCategory H E] (a b c d : E)
    (η : 𝟙_ H ⟶ (b ⟶[H] c)) :
    homotopyHomPostcompose a η ▷ (c ⟶[H] d) ≫ eComp H a c d =
      (a ⟶[H] b) ◁ homotopyHomPrecompose η d ≫ eComp H a b d :=
  middle_post_pre a b c d η

section Enriched

variable {A B E : Type u} [EnrichedCategory H A] [EnrichedCategory H B] [EnrichedCategory H E]
  {T : EnrichedFunctor H A B} {J : EnrichedFunctor H B E} {L : EnrichedFunctor H A E}

private abbrev cylinderComparison (η : ∀ a, 𝟙_ H ⟶ (L.obj a ⟶[H] J.obj (T.obj a))) (a : A) (b : B) :
    (T.obj a ⟶[H] b) ⟶ (L.obj a ⟶[H] J.obj b) :=
  J.map (T.obj a) b ≫ homotopyHomPrecompose (η a) (J.obj b)

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderComparison_source
    (η : ∀ a, 𝟙_ H ⟶ (L.obj a ⟶[H] J.obj (T.obj a)))
    (hη : ∀ a a', L.map a a' ≫ homotopyHomPostcompose (L.obj a) (η a') =
      (T.map a a' ≫ J.map (T.obj a) (T.obj a')) ≫ homotopyHomPrecompose (η a) (J.obj (T.obj a')))
    (a a' : A) (b : B) :
    (T.map a a' ⊗ₘ 𝟙 (T.obj a' ⟶[H] b)) ≫ eComp H (T.obj a) (T.obj a') b ≫ cylinderComparison η a b =
      (L.map a a' ⊗ₘ cylinderComparison η a' b) ≫ eComp H (L.obj a) (L.obj a') (J.obj b) := by
  unfold cylinderComparison
  rw [← Category.assoc (eComp H (T.obj a) (T.obj a') b), J.map_comp, Category.assoc,
    enrichedPrecomp_eComp, ← tensorHom_id (homotopyHomPrecompose (η a) (J.obj (T.obj a')))]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (T.map a a'), ← hη]
  rw [← Category.comp_id (J.map (T.obj a') b), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
    eComp_middle, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.comp_id]

private theorem cylinderComparison_target
    (η : ∀ a, 𝟙_ H ⟶ (L.obj a ⟶[H] J.obj (T.obj a))) (a : A) (b b' : B) :
    eComp H (T.obj a) b b' ≫ cylinderComparison η a b' =
      (cylinderComparison η a b ⊗ₘ J.map b b') ≫ eComp H (L.obj a) (J.obj b) (J.obj b') := by
  unfold cylinderComparison
  rw [← Category.assoc, J.map_comp, Category.assoc, enrichedPrecomp_eComp,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

private theorem homotopyAdjunction_inv_source {F : EnrichedFunctor H A B} {G : EnrichedFunctor H B A}
    (adj : HomotopyEnrichedAdjunction F G) (a a' : A) (b : B) :
    eComp H a a' (G.obj b) ≫ (adj.homIso a b).inv =
      (F.map a a' ⊗ₘ (adj.homIso a' b).inv) ≫ eComp H (F.obj a) (F.obj a') b := by
  apply (cancel_mono (adj.homIso a b).hom).1
  have h := adj.homIso_naturality_source a a' b
  rw [← tensorHom_id, ← id_tensorHom] at h
  have eq := congrArg (((𝟙 (a ⟶[H] a') ⊗ₘ (adj.homIso a' b).inv)) ≫ ·)
    h
  have eq' := eq.symm
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
    Iso.inv_hom_id, tensorHom_id, id_whiskerRight] at eq'
  rw [← tensorHom_id (F.map a a'), tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id] at eq'
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  exact eq'

private theorem homotopyAdjunction_inv_target {F : EnrichedFunctor H A B} {G : EnrichedFunctor H B A}
    (adj : HomotopyEnrichedAdjunction F G) (a : A) (b b' : B) :
    (𝟙 (a ⟶[H] G.obj b) ⊗ₘ G.map b b') ≫ eComp H a (G.obj b) (G.obj b') ≫ (adj.homIso a b').inv =
      ((adj.homIso a b).inv ⊗ₘ 𝟙 (b ⟶[H] b')) ≫ eComp H (F.obj a) b b' := by
  apply (cancel_mono (adj.homIso a b').hom).1
  have w := congrArg (((adj.homIso a b).inv ⊗ₘ 𝟙 (b ⟶[H] b')) ≫ ·)
    (adj.homIso_naturality_target a b b')
  simp only [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.id_comp] at w
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact w.symm

private theorem mixedHom_inv_target {F : EnrichedFunctor H A B} {G : EnrichedFunctor H B A}
    {L : EnrichedFunctor H A E} {J : EnrichedFunctor H B E}
    (adj : HomotopyEnrichedAdjunction F G) (η : ∀ a, 𝟙_ H ⟶ (L.obj a ⟶[H] J.obj (F.obj a)))
    (a : A) (b b' : B) :
    (𝟙 (a ⟶[H] G.obj b) ⊗ₘ G.map b b') ≫ eComp H a (G.obj b) (G.obj b') ≫
        (adj.homIso a b').inv ≫ cylinderComparison η a b' =
      (((adj.homIso a b).inv ≫ cylinderComparison η a b) ⊗ₘ J.map b b') ≫
        eComp H (L.obj a) (J.obj b) (J.obj b') := by
  have h := congrArg (· ≫ cylinderComparison η a b') (homotopyAdjunction_inv_target adj a b b')
  simp only [Category.assoc] at h
  rw [h, cylinderComparison_target, tensorHom_comp_tensorHom_assoc, Category.id_comp]

private theorem mixedHom_inv_source {F : EnrichedFunctor H A B} {G : EnrichedFunctor H B A}
    {L : EnrichedFunctor H A E} {J : EnrichedFunctor H B E}
    (adj : HomotopyEnrichedAdjunction F G) (η : ∀ a, 𝟙_ H ⟶ (L.obj a ⟶[H] J.obj (F.obj a)))
    (hη : ∀ a a', L.map a a' ≫ homotopyHomPostcompose (L.obj a) (η a') =
      (F.map a a' ≫ J.map (F.obj a) (F.obj a')) ≫ homotopyHomPrecompose (η a) (J.obj (F.obj a')))
    (a a' : A) (b : B) :
    eComp H a a' (G.obj b) ≫ (adj.homIso a b).inv ≫ cylinderComparison η a b =
      (L.map a a' ⊗ₘ ((adj.homIso a' b).inv ≫ cylinderComparison η a' b)) ≫
        eComp H (L.obj a) (L.obj a') (J.obj b) := by
  rw [← Category.assoc, homotopyAdjunction_inv_source, Category.assoc]
  have w : (F.map a a' ⊗ₘ (adj.homIso a' b).inv) =
      (𝟙 _ ⊗ₘ (adj.homIso a' b).inv) ≫ (F.map a a' ⊗ₘ 𝟙 _) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [w, Category.assoc, cylinderComparison_source η hη, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]


end Enriched

private theorem isIso_hFunctor_map_fiber [X.Quasicategory] [Y.Quasicategory]
    (p : Y ⟶ I) (i : Fin 2) (f : X ⟶ correspondenceFiber p i) [IsIso f]
    (a b : hC X) :
    IsIso ((hF (f ≫ (pullback.fst p (SSet.const (X := P) (stdSimplex.obj₀Equiv.symm i))))).map a b) := by
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective X a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective X b
  let j := pullback.fst p (SSet.const (X := P) (stdSimplex.obj₀Equiv.symm i))
  have : IsIso (RMMap f x y) := isIso_rightMappingSpaceMap_of_iso f x y
  have : IsIso (RMMap j (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) :=
    isIso_rightMappingSpaceMap_fiber p i _ _
  have : IsIso (RMMap (f ≫ j) x y) := by
    rw [rightMappingSpaceMap_comp]
    infer_instance
  have w := isIso_homotopyHomMap_of_isIso_mappingSpace (f ≫ j) x y
  rw [homotopyHomMap_normalize, isIso_comp_right_iff] at w
  exact w

section CoCartesianHoms

variable (f : C ⟶ D)

local notation "M" => cocartesianIntervalCorrespondence f
local notation "i" => IntervalCorrespondence.sourceInclusion (cocartesianIntervalCorrespondence f)
local notation "j" => IntervalCorrespondence.targetInclusion (cocartesianIntervalCorrespondence f)
local notation "W" => cocartesianIntervalCylinder f

/-- The edge of the original coCartesian cylinder at a source vertex. -/
def cocartesianIntervalEdge (x : C _⦋0⦌) :
    Edge ((i).app (op ⦋0⦌) x) ((f ≫ j).app (op ⦋0⦌) x) :=
  cylinderComponent W x

/-- The component edge represents the actual restriction of the cylinder to the vertex. -/
theorem cocartesianIntervalEdge_yoneda (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (cocartesianIntervalEdge f x).edge =
      IntervalCorrespondence.intervalEdge x ≫ (W).hom := by
  exact cylinderComponent_yoneda W x

private theorem cylinderRightVertex (x : C _⦋0⦌) :
    (hF j).obj ((hF f).obj (vtx C x)) = vtx (M).total ((f ≫ j).app (op ⦋0⦌) x) :=
  (congrArg (hF j).obj (hFunctor_vertex f x)).trans (hFunctor_vertex j (f.app (op ⦋0⦌) x))

private def cocartesianPointAt (x : C _⦋0⦌) (a : hC C) (ha : vtx C x = a) :
    𝟙_ H ⟶ ((hF i).obj a ⟶[H] (hF j).obj ((hF f).obj a)) :=
  homotopyEnrichmentEdge (cylinderComponent W x) ≫ eqToHom (congrArg₂
    (fun l r : hC (M).total ↦ l ⟶[H] r)
    ((hFunctor_vertex i x).symm.trans (congrArg (hF i).obj ha))
    ((cylinderRightVertex f x).symm.trans (congrArg (fun a ↦ (hF j).obj ((hF f).obj a)) ha)))

private def cocartesianPoint (a : hC C) :
    𝟙_ H ⟶ ((hF i).obj a ⟶[H] (hF j).obj ((hF f).obj a)) :=
  cocartesianPointAt f (coherentRealizationObjectsIso.hom.app C a) a
    (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app C) a)

private theorem cocartesianPoint_vertex (x : C _⦋0⦌) :
    cocartesianPoint f (vtx C x) = cocartesianPointAt f x (vtx C x) rfl := by
  unfold cocartesianPoint
  have h := ConcreteCategory.congr_hom (coherentRealizationObjectsIso.inv_hom_id_app C) x
  change coherentRealizationObjectsIso.hom.app C (vtx C x) = x at h
  generalize_proofs q
  revert q
  rw [h]
  intro
  rfl

private theorem cylinderNaturality_transport {A B : Type u} [EnrichedCategory H A] [EnrichedCategory H B]
    (U V : EnrichedFunctor H A B) {a b : A} {x x' y y' : B}
    (h₁ : U.obj a = x) (h₂ : U.obj b = x') (k₁ : V.obj a = y) (k₂ : V.obj b = y')
    (e : 𝟙_ H ⟶ (x ⟶[H] y)) (e' : 𝟙_ H ⟶ (x' ⟶[H] y'))
    (w : (U.map a b ≫ eqToHom (congrArg₂ (fun x y ↦ x ⟶[H] y) h₁ h₂)) ≫ homotopyHomPostcompose x e' =
      (V.map a b ≫ eqToHom (congrArg₂ (fun x y ↦ x ⟶[H] y) k₁ k₂)) ≫ homotopyHomPrecompose e y') :
    U.map a b ≫ homotopyHomPostcompose (U.obj a)
        (e' ≫ eqToHom (congrArg₂ (fun x y ↦ x ⟶[H] y) h₂.symm k₂.symm)) =
      V.map a b ≫ homotopyHomPrecompose
        (e ≫ eqToHom (congrArg₂ (fun x y ↦ x ⟶[H] y) h₁.symm k₁.symm)) (V.obj b) := by
  subst x x' y y'
  simpa only [eqToHom_refl, Category.comp_id] using w

set_option backward.isDefEq.respectTransparency false in
private theorem cocartesianPoint_naturality (a b : hC C) :
    (hF i).map a b ≫ homotopyHomPostcompose ((hF i).obj a) (cocartesianPoint f b) =
      ((hF f).map a b ≫ (hF j).map ((hF f).obj a) ((hF f).obj b)) ≫
        homotopyHomPrecompose (cocartesianPoint f a) ((hF j).obj ((hF f).obj b)) := by
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective C a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective C b
  have h := homotopyEnrichment_cylinder_naturality (W).hom i (f ≫ j) x y (W).atSource (W).atTarget
    (cylinderComponent W x) (cylinderComponent W y)
    (cylinderComponent_yoneda W x).symm (cylinderComponent_yoneda W y).symm
  change homotopyHomMap i (x := x) (y := y) rfl rfl ≫
      homotopyHomPostcompose (vtx (M).total ((i).app (op ⦋0⦌) x)) (homotopyEnrichmentEdge (cylinderComponent W y)) =
    homotopyHomMap (f ≫ j) (x := x) (y := y) rfl rfl ≫
      homotopyHomPrecompose (homotopyEnrichmentEdge (cylinderComponent W x))
        (vtx (M).total ((f ≫ j).app (op ⦋0⦌) y)) at h
  rw [homotopyHomMap_normalize, homotopyHomMap_normalize,
    enrichedMapTransport_congr (hFunctor_comp f j) (hFunctor_vertex (f ≫ j) x) (hFunctor_vertex (f ≫ j) y)
      (cylinderRightVertex f x) (cylinderRightVertex f y)] at h
  rw [cocartesianPoint_vertex, cocartesianPoint_vertex]
  exact cylinderNaturality_transport (hF i) ((hF f).comp H (hF j))
    (hFunctor_vertex i x) (hFunctor_vertex i y) (cylinderRightVertex f x) (cylinderRightVertex f y)
    (homotopyEnrichmentEdge (cylinderComponent W x)) (homotopyEnrichmentEdge (cylinderComponent W y)) h

private theorem isIso_precompose_transport {B : Type u} [EnrichedCategory H B] {a b c a' b' c' : B}
    (ha : a = a') (hb : b = b') (hc : c = c') (e : 𝟙_ H ⟶ (a' ⟶[H] b'))
    (h : IsIso (homotopyHomPrecompose e c')) :
    IsIso (homotopyHomPrecompose
      (e ≫ eqToHom (congrArg₂ (fun l r : B ↦ l ⟶[H] r) ha.symm hb.symm)) c) := by
  subst a' b' c'
  simpa only [eqToHom_refl, Category.comp_id] using h

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_cocartesianIntervalHomComparison [C.Quasicategory] [D.Quasicategory]
    (a : hC C) (b : hC D) : IsIso (cylinderComparison (cocartesianPoint f) a b) := by
  let : (M).total.Quasicategory := quasicategory_of_innerFibration (M).projection
  let : IsIso ((hF j).map ((hF f).obj a) b) := isIso_hFunctor_map_fiber (M).projection 1 (M).target _ _
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective C a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective D b
  let e := cylinderComponent W x
  have hz : (M).projection.app (op ⦋0⦌) ((j).app (op ⦋0⦌) y) = stdSimplex.obj₀Equiv.symm 1 :=
    fiberInclusion_vertex (M).projection 1 ((M).target.app (op ⦋0⦌) y)
  have he : SSet.yonedaEquiv.symm e.edge ≫ (M).projection = 𝟙 _ :=
    (congrArg (fun k ↦ k ≫ (M).projection) (cylinderComponent_yoneda W x)).trans
      (Category.assoc _ _ _ |>.trans ((W).edge_over x))
  have hc : IsCocartesianEdge (M).projection (SSet.yonedaEquiv.symm e.edge) := by
    change IsCocartesianEdge _ (SSet.yonedaEquiv.symm (cylinderComponent W x).edge)
    rw [cylinderComponent_yoneda]
    exact cocartesianIntervalCylinder_edge_isCocartesian f x
  have w := isIso_enrichedHomPrecompose_of_cocartesianEdge (M).projection e he hc hz
  have hh : IsIso (homotopyHomPrecompose (cocartesianPoint f (vtx C x)) ((hF j).obj (vtx D y))) := by
    rw [cocartesianPoint_vertex]
    exact isIso_precompose_transport (hFunctor_vertex i x) (cylinderRightVertex f x)
      (hFunctor_vertex j y) (homotopyEnrichmentEdge e) w
  exact IsIso.comp_isIso

/-- Applying the final-fiber inclusion and composing with the actual
coCartesian component identifies the target Hom with the mixed Hom. -/
def cocartesianIntervalHomIso [C.Quasicategory] [D.Quasicategory] (a : hC C) (b : hC D) :
    ((hF f).obj a ⟶[H] b) ≅ ((hF i).obj a ⟶[H] (hF j).obj b) := by
  letI := isIso_cocartesianIntervalHomComparison f a b
  exact asIso (cylinderComparison (cocartesianPoint f) a b)

/-- At an original source vertex, the comparison applies the target inclusion
and precomposes with the edge of the specified coCartesian cylinder. -/
theorem cocartesianIntervalHomIso_hom_vertex [C.Quasicategory] [D.Quasicategory]
    (x : C _⦋0⦌) (b : hC D)
    (hs : vtx (M).total ((i).app (op ⦋0⦌) x) = (hF i).obj (vtx C x))
    (ht : vtx (M).total ((f ≫ j).app (op ⦋0⦌) x) = (hF j).obj ((hF f).obj (vtx C x))) :
    (cocartesianIntervalHomIso f (vtx C x) b).hom =
      (hF j).map ((hF f).obj (vtx C x)) b ≫ homotopyHomPrecompose
        (homotopyEnrichmentEdge (cocartesianIntervalEdge f x) ≫
          eqToHom (congrArg₂ (fun l r : hC (M).total ↦ l ⟶[H] r) hs ht))
        ((hF j).obj b) := by
  unfold cocartesianIntervalHomIso
  rw [asIso_hom]
  change (hF j).map ((hF f).obj (vtx C x)) b ≫
    homotopyHomPrecompose (cocartesianPoint f (vtx C x)) ((hF j).obj b) = _
  rw [cocartesianPoint_vertex]
  rw [cocartesianPointAt, cocartesianIntervalEdge]

/-- The right enriched adjoint represents the actual mixed Homs of the
coCartesian interval. -/
def cocartesianIntervalRepresentingIso [C.Quasicategory] [D.Quasicategory]
    {G : EnrichedFunctor H (hC D) (hC C)} (adj : HomotopyEnrichedAdjunction (hF f) G)
    (a : hC C) (b : hC D) : (a ⟶[H] G.obj b) ≅ ((hF i).obj a ⟶[H] (hF j).obj b) :=
  (adj.homIso a b).symm ≪≫ cocartesianIntervalHomIso f a b

/-- The representing map first applies the inverse enriched adjunction isomorphism,
then the coCartesian cylinder comparison. -/
theorem cocartesianIntervalRepresentingIso_hom [C.Quasicategory] [D.Quasicategory]
    {G : EnrichedFunctor H (hC D) (hC C)} (adj : HomotopyEnrichedAdjunction (hF f) G)
    (a : hC C) (b : hC D) :
    (cocartesianIntervalRepresentingIso f adj a b).hom =
      (adj.homIso a b).inv ≫ (cocartesianIntervalHomIso f a b).hom := by
  rw [cocartesianIntervalRepresentingIso, Iso.trans_hom, Iso.symm_hom]

/-- The enriched right adjoint represents mixed Homs with naturality in both
original endpoint quasicategories. -/
def cocartesianIntervalMixedHomRepresentation [C.Quasicategory] [D.Quasicategory]
    {G : EnrichedFunctor H (hC D) (hC C)} (adj : HomotopyEnrichedAdjunction (hF f) G) :
    MixedHomRepresentation (hF i) (hF j) where
  functor := G
  homIso := cocartesianIntervalRepresentingIso f adj
  naturality_source :=
    mixedHom_inv_source adj (cocartesianPoint f) (cocartesianPoint_naturality f)
  naturality_target :=
    mixedHom_inv_target adj (cocartesianPoint f)

/-- The representing functor is the original enriched right adjoint. -/
theorem cocartesianIntervalMixedHomRepresentation_functor [C.Quasicategory] [D.Quasicategory]
    {G : EnrichedFunctor H (hC D) (hC C)} (adj : HomotopyEnrichedAdjunction (hF f) G) :
    (cocartesianIntervalMixedHomRepresentation f adj).functor = G := by
  rw [cocartesianIntervalMixedHomRepresentation]

/-- The representation is given by the adjunction and the actual coCartesian cylinder. -/
theorem cocartesianIntervalMixedHomRepresentation_homIso_hom [C.Quasicategory] [D.Quasicategory]
    {G : EnrichedFunctor H (hC D) (hC C)} (adj : HomotopyEnrichedAdjunction (hF f) G)
    (a : hC C) (b : hC D) :
    ((cocartesianIntervalMixedHomRepresentation f adj).homIso a b).hom =
      eqToHom (congrArg (fun T : EnrichedFunctor H (hC D) (hC C) ↦ a ⟶[H] T.obj b)
        (cocartesianIntervalMixedHomRepresentation_functor f adj)) ≫
        (cocartesianIntervalRepresentingIso f adj a b).hom := by
  unfold cocartesianIntervalMixedHomRepresentation
  exact (Category.id_comp _).symm

private def sourceFiberComparison :
    C ≅ correspondenceSourceFiber (M).projection :=
  asIso (M).source ≪≫ pullback.congrHom rfl stdSimplex.δ_one_eq_const.symm

private def targetFiberComparison :
    D ≅ correspondenceTargetFiber (M).projection :=
  asIso (M).target ≪≫ pullback.congrHom rfl stdSimplex.δ_zero_eq_const.symm

@[reassoc]
private theorem sourceFiberComparison_inclusion :
    (sourceFiberComparison f).hom ≫ correspondenceSourceInclusion (M).projection = i := by
  simp [sourceFiberComparison, IntervalCorrespondence.sourceInclusion]

@[reassoc]
private theorem targetFiberComparison_inclusion :
    (targetFiberComparison f).hom ≫ correspondenceTargetInclusion (M).projection = j := by
  simp [targetFiberComparison, IntervalCorrespondence.targetInclusion]

private theorem isIso_enrichedPostcompose_transport {T : Type u} [EnrichedCategory H T]
    {a b c a' b' c' : T} (ha : a = a') (hb : b = b') (hc : c = c')
    (e : 𝟙_ H ⟶ (b ⟶[H] c)) (h : IsIso (homotopyHomPostcompose a e)) :
    IsIso (homotopyHomPostcompose a'
      (e ≫ eqToHom (congrArg₂ (fun x y : T ↦ x ⟶[H] y) hb hc))) := by
  subst a' b' c'
  simpa only [eqToHom_refl, Category.comp_id] using h

private theorem isIso_enrichedPostcompose_of_transportedPoint {T : Type u} [EnrichedCategory H T]
    {a a' b b' c c' : T} (ha : a = a') (hb : b = b') (hc : c = c')
    {e : 𝟙_ H ⟶ (b ⟶[H] c)} {q : 𝟙_ H ⟶ (b' ⟶[H] c')}
    (w : e ≫ eqToHom (congrArg₂ (fun x y : T ↦ x ⟶[H] y) hb hc) = q)
    (h : IsIso (homotopyHomPostcompose a q)) : IsIso (homotopyHomPostcompose a' e) := by
  subst a' b' c'
  rw [eqToHom_refl, Category.comp_id] at w
  rwa [w]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- An enriched right adjoint makes the original coCartesian correspondence
Cartesian over the same interval. -/
theorem isCartesianFibration_cocartesianIntervalCorrespondence_of_homotopyEnrichedAdjunction
    [C.Quasicategory] [D.Quasicategory]
    {G : EnrichedFunctor H (hC D) (hC C)} (adj : HomotopyEnrichedAdjunction (hF f) G) :
    IsCartesianFibration (M).projection := by
  let p := (M).projection
  let S := correspondenceSourceFiber p
  let s := (sourceFiberComparison f).hom
  let t := (targetFiberComparison f).hom
  let k := correspondenceSourceInclusion p
  let l := correspondenceTargetInclusion p
  let : (M).total.Quasicategory := quasicategory_of_innerFibration p
  let : S.Quasicategory := quasicategory_of_innerFibration (pullback.snd p (stdSimplex.δ (1 : Fin 2)))
  have hs (x : C _⦋0⦌) : k.app (op ⦋0⦌) (s.app (op ⦋0⦌) x) = (i).app (op ⦋0⦌) x :=
    ConcreteCategory.congr_hom (congr_app (sourceFiberComparison_inclusion f) (op ⦋0⦌)) x
  have ht (y : D _⦋0⦌) : l.app (op ⦋0⦌) (t.app (op ⦋0⦌) y) = (j).app (op ⦋0⦌) y :=
    ConcreteCategory.congr_hom (congr_app (targetFiberComparison_inclusion f) (op ⦋0⦌)) y
  refine isCartesianFibration_of_exists_cartesianCorrespondencePostcompose p fun d ↦ ?_
  obtain ⟨y, rfl⟩ := ((isIso_iff_bijective (t.app (op ⦋0⦌))).1 inferInstance).2 d
  let b := vtx D y
  let g := G.obj b
  obtain ⟨x, hx⟩ := coherentRealization_vertex_surjective C g
  let rep := cocartesianIntervalMixedHomRepresentation f adj
  let η := eId H g ≫ (rep.homIso g b).hom
  have hη (a : hC C) : IsIso (homotopyHomPostcompose ((hF i).obj a) η) := by
    have : IsIso ((hF i).map a g) := isIso_hFunctor_map_fiber p 0 (M).source a g
    have iso : IsIso ((rep.homIso a b).hom) := inferInstance
    have eq := comparison_eq_postIdentity rep a b
    change (rep.homIso a b).hom =
      (hF i).map a g ≫ homotopyHomPostcompose ((hF i).obj a) η at eq
    rw [eq, isIso_comp_left_iff] at iso
    exact iso
  let ηx := ((congrArg (hF i).obj hx.symm).trans (hFunctor_vertex i x)).trans
    (congrArg (vtx (M).total) (hs x).symm)
  let ηy := (hFunctor_vertex j y).trans (congrArg (vtx (M).total) (ht y).symm)
  let point := η ≫ eqToHom (congrArg₂ (fun a b : hC (M).total ↦ a ⟶[H] b) ηx ηy)
  obtain ⟨e, he₀, he₁, he⟩ := exists_homotopyEnrichmentEdge
    (k.app (op ⦋0⦌) (s.app (op ⦋0⦌) x)) (l.app (op ⦋0⦌) (t.app (op ⦋0⦌) y)) point
  have hbase := edge_over_id_of_endpoints p e (s.app (op ⦋0⦌) x) (t.app (op ⦋0⦌) y) he₀ he₁
  refine ⟨e, hbase, he₁, fun c ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ((isIso_iff_bijective (s.app (op ⦋0⦌))).1 inferInstance).2 c
  let u := correspondenceSourceVertex p e hbase
  have hu : IsIso (homotopyHomMap k (x := s.app (op ⦋0⦌) a) (y := u)
      rfl (correspondenceSourceVertex_inclusion p e hbase)) := by
    have : IsIso (RMMap k (s.app (op ⦋0⦌) a) u) :=
      isIso_rightMappingSpaceMap_initialFiber p _ _
    exact isIso_homotopyHomMap_of_isIso_mappingSpaceTo k rfl
      (correspondenceSourceVertex_inclusion p e hbase)
  have hv : IsIso (homotopyHomPostcompose (vtx (M).total (k.app (op ⦋0⦌) (s.app (op ⦋0⦌) a)))
      (SimplicialMap.homotopyEnrichmentEdge e)) := by
    exact isIso_enrichedPostcompose_of_transportedPoint
      ((hFunctor_vertex i a).trans (congrArg (vtx (M).total) (hs a).symm))
      (congrArg (vtx (M).total) he₀) (congrArg (vtx (M).total) he₁) he
      (isIso_enrichedPostcompose_transport rfl ηx ηy η (hη (vtx C a)))
  rw [cartesianCorrespondencePostcompose_eq]
  change IsIso (homotopyHomMap k rfl (correspondenceSourceVertex_inclusion p e hbase) ≫
    homotopyHomPostcompose _ (SimplicialMap.homotopyEnrichmentEdge e))
  let := hu
  let := hv
  infer_instance

/-- **HTT Proposition 5.2.2.12.** If the actual H-enriched homotopy functor
of a simplicial map has an enriched right adjoint, the original simplicial
map is left adjoint to a simplicial map of the original quasicategories. -/
theorem exists_quasicategoryRightAdjoint_of_homotopyEnrichedAdjunction [C.Quasicategory] [D.Quasicategory]
    {G : EnrichedFunctor H (hC D) (hC C)} (adj : HomotopyEnrichedAdjunction (hF f) G) :
    ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint f g := by
  have hcart := isCartesianFibration_cocartesianIntervalCorrespondence_of_homotopyEnrichedAdjunction f adj
  obtain ⟨g, hg⟩ := (cocartesianIntervalCorrespondence f).exists_isAssociatedRight_of_isIso_source hcart
  exact ⟨g, ⟨(M), inferInstance, inferInstance, hcart, isCocartesianFibration_cocartesianIntervalCorrespondence f⟩,
    cocartesianIntervalCorrespondence_isAssociatedLeft f, hg⟩

end CoCartesianHoms

end

end HigherToposTheory
