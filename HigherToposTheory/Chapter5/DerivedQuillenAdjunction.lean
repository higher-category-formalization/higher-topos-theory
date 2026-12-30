module

public import HigherToposTheory.Chapter5.EnrichedNerveAdjunction
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.FibrantSimplicialCorrespondence
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import all LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn
import HigherToposTheory.Chapter1.ModelCategoryHomotopyExtension
import HigherToposTheory.Chapter1.GeometricKanComparison
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The derived adjunction of a simplicial Quillen adjunction

HTT Proposition 5.2.4.6, April 2017, printed p. 353.
The total simplicial set is the coherent nerve of the full subcategory of
the original enriched collage on the cofibrant-fibrant objects.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits HomotopicalAlgebra MonoidalCategory
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment SSet.{u}
local notation "N" => simplicialNerveFunctor

section Model

variable {C : SmallSimplicialCategory.{u}} [ModelCategory (U C)]

/-- The enriched Hom comparison square of HTT Remark A.3.1.6 (2′). -/
def simplicialModelHomGap {A B X Y : U C} (i : A ⟶ B) (p : X ⟶ Y) :
    (B ⟶[V] X) ⟶ pullback (eHomWhiskerLeft V A p) (eHomWhiskerRight V i Y) :=
  pullback.lift (eHomWhiskerRight V i X) (eHomWhiskerLeft V B p)
    (eHom_whisker_exchange V i p).symm

/-- The consequences of the printed simplicial model axioms used here.
The first two are preservation of terminal objects by the Hom right adjoints
of the cotensor and tensor. The remaining field is the printed mapping-space
form of the pushout-product axiom, with trivial Kan fibrations tested by
lifting against monomorphisms. -/
structure SimplicialModelHomAxiom (C : SmallSimplicialCategory.{u}) [ModelCategory (U C)] where
  /-- The Hom into a terminal object is terminal. -/
  homTerminal (a : U C) : IsTerminal (a ⟶[V] (⊤_ (U C)))
  /-- The Hom out of an initial object is terminal. -/
  initialHom (b : U C) : IsTerminal ((⊥_ (U C)) ⟶[V] b)
  /-- The Leibniz Hom map is a Kan fibration and is trivial if either input is trivial. -/
  homGap {A B X Y : U C} (i : A ⟶ B) (p : X ⟶ Y) [Cofibration i] [Fibration p] :
    Fibration (simplicialModelHomGap i p) ∧
      ((WeakEquivalence i ∨ WeakEquivalence p) →
        (monomorphisms V).rlp (simplicialModelHomGap i p))

/-- Tensor and cotensor representability supply the terminal Hom conditions.
Together with the printed equivalent form (2′), these give the needed
simplicial model axioms. -/
def SimplicialModelHomAxiom.ofTensorCotensor
    (tensor : ∀ a : U C, ((eHomFunctor V (U C)).obj (op a)).IsRightAdjoint)
    (cotensor : ∀ b : U C, ((eHomFunctor V (U C)).flip.obj b).IsRightAdjoint)
    (homGap : ∀ {A B X Y : U C} (i : A ⟶ B) (p : X ⟶ Y) [Cofibration i] [Fibration p],
      Fibration (simplicialModelHomGap i p) ∧
        ((WeakEquivalence i ∨ WeakEquivalence p) →
          (monomorphisms V).rlp (simplicialModelHomGap i p))) :
    SimplicialModelHomAxiom C where
  homTerminal a := by
    let := tensor a
    exact IsTerminal.isTerminalObj ((eHomFunctor V (U C)).obj (op a)) _ terminalIsTerminal
  initialHom b := by
    let := cotensor b
    exact IsTerminal.isTerminalObj ((eHomFunctor V (U C)).flip.obj b) _ (initialIsInitial (C := U C)).op
  homGap := @homGap

namespace SimplicialModelHomAxiom

variable (h : SimplicialModelHomAxiom C)
include h

private theorem postcompose_comparison (a : U C) [IsCofibrant a] {x y : U C}
    (p : x ⟶ y) [Fibration p] :
    Fibration (eHomWhiskerLeft V a p) ∧
      (WeakEquivalence p → (monomorphisms V).rlp (eHomWhiskerLeft V a p)) := by
  let i := initial.to a
  let : IsIso (eHomWhiskerLeft V (⊥_ (U C)) p) :=
    isIso_of_isTerminal (h.initialHom x) (h.initialHom y) _
  let π := pullback.snd (eHomWhiskerLeft V (⊥_ (U C)) p) (eHomWhiskerRight V i y)
  let : IsIso π := inferInstanceAs (IsIso (pullback.snd _ _))
  have he : simplicialModelHomGap i p ≫ π = eHomWhiskerLeft V a p :=
    pullback.lift_snd _ _ _
  have hc := h.homGap i p
  refine ⟨?_, fun hp ↦ ?_⟩
  · rw [← he]
    let := hc.1
    infer_instance
  · rw [← he]
    exact ((monomorphisms V).rlp).comp_mem _ _ (hc.2 (.inr hp))
      (fun _ _ j _ ↦ inferInstanceAs (HasLiftingProperty j π))

/-- Mapping out of a cofibrant object takes a trivial fibration to a trivial
Kan fibration on the original Hom simplicial sets. -/
theorem postcompose_trivialFibration (a : U C) [IsCofibrant a] {x y : U C}
    (p : x ⟶ y) [Fibration p] [WeakEquivalence p] :
    (monomorphisms V).rlp (eHomWhiskerLeft V a p) :=
  (h.postcompose_comparison a p).2 inferInstance

/-- Mapping into a fibrant object takes a trivial cofibration to a trivial
Kan fibration on the original Hom simplicial sets. -/
theorem precompose_trivialCofibration {a b : U C} (i : a ⟶ b)
    [Cofibration i] [WeakEquivalence i] (x : U C) [IsFibrant x] :
    (monomorphisms V).rlp (eHomWhiskerRight V i x) := by
  let p := terminal.from x
  let : IsIso (eHomWhiskerRight V i (⊤_ (U C))) :=
    isIso_of_isTerminal (h.homTerminal b) (h.homTerminal a) _
  let π := pullback.fst (eHomWhiskerLeft V a p) (eHomWhiskerRight V i (⊤_ (U C)))
  let : IsIso π := inferInstanceAs (IsIso (pullback.fst _ _))
  have he : simplicialModelHomGap i p ≫ π = eHomWhiskerRight V i x :=
    pullback.lift_fst _ _ _
  rw [← he]
  exact ((monomorphisms V).rlp).comp_mem _ _ ((h.homGap i p).2 (.inl inferInstance))
    (fun _ _ j _ ↦ inferInstanceAs (HasLiftingProperty j π))

/-- The actual enriched Hom from a cofibrant object to a fibrant object is Kan. -/
theorem kanComplex (a b : U C) [IsCofibrant a] [IsFibrant b] :
    (a ⟶[V] b).KanComplex := by
  let p := eHomWhiskerLeft V a (terminal.from b)
  have : Fibration p := (h.postcompose_comparison a (terminal.from b)).1
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  let sq : CommSq f (SSet.horn (n + 1) i).ι p ((h.homTerminal a).from _) :=
    ⟨(h.homTerminal a).hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

end SimplicialModelHomAxiom

end Model

namespace DerivedQuillenAdjunction

variable {C D : SmallSimplicialCategory.{u}} [ModelCategory (U C)] [ModelCategory (U D)]
  {F : C ⟶ D} {G : D ⟶ C}

/-- Membership in the enriched subcategory of cofibrant-fibrant objects. -/
def IsBifibrant (C : SmallSimplicialCategory.{u}) [ModelCategory (U C)] (x : C) : Prop :=
  IsCofibrant (ForgetEnrichment.of V x) ∧ IsFibrant (ForgetEnrichment.of V x)

/-- The full enriched subcategory on the cofibrant-fibrant objects. -/
def bifibrant (C : SmallSimplicialCategory.{u}) [ModelCategory (U C)] :
    SmallSimplicialCategory.{u} :=
  fullSimplicialSubcategory C (IsBifibrant C)

instance (x : bifibrant C) : IsCofibrant (ForgetEnrichment.of V x.val) := x.property.1
instance (x : bifibrant C) : IsFibrant (ForgetEnrichment.of V x.val) := x.property.2

/-- The full enriched inclusion of the cofibrant-fibrant objects. -/
def bifibrantInclusion (C : SmallSimplicialCategory.{u}) [ModelCategory (U C)] :
    bifibrant C ⟶ C :=
  fullSimplicialInclusion C (IsBifibrant C)

variable (F)

/-- The actual enriched collage restricted to cofibrant-fibrant endpoints. -/
def collage : SmallSimplicialCategory.{u} :=
  fullSimplicialSubcategory (simplicialCollage F)
    (Sum.elim (IsBifibrant C) (IsBifibrant D))

/-- The full enriched inclusion into the original collage. -/
def collageInclusion : collage F ⟶ simplicialCollage F :=
  fullSimplicialInclusion _ _

/-- A source object of the restricted collage. -/
def source (x : bifibrant C) : collage F := ⟨Sum.inl x.val, x.property⟩

/-- A target object of the restricted collage. -/
def target (y : bifibrant D) : collage F := ⟨Sum.inr y.val, y.property⟩

/-- The source inclusion is literally the enriched inclusion on the source Homs. -/
def sourceInclusion : bifibrant C ⟶ collage F where
  obj := source F
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp a b c := (EnrichedFunctor.id V C).map_comp a.val b.val c.val

/-- The target inclusion is literally the enriched inclusion on the target Homs. -/
def targetInclusion : bifibrant D ⟶ collage F where
  obj := target F
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp a b c := (EnrichedFunctor.id V D).map_comp a.val b.val c.val

/-- The original interval projection restricted along the enriched inclusion. -/
def projection : collage F ⟶ discreteSimplicialInterval.{u} :=
  collageInclusion F ≫ enrichedCollageProjection F

/-- On objects, the projection is the block label of the original collage. -/
theorem projection_endpoint (a : collage F) :
    discreteSimplicialIntervalEndpoint ((projection F).obj a) =
      Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) a.val := by
  rcases a with ⟨x | y, h⟩ <;> rfl

/-- The map of the coherent nerve of the restricted collage to the original interval. -/
abbrev nerveProjection := simplicialCorrespondenceProjection (projection F)

private theorem endpoint_over {B : SmallSimplicialCategory.{u}} (j : B ⟶ collage F) (i : Fin 2)
    (hj : ∀ b, discreteSimplicialIntervalEndpoint ((projection F).obj (j.obj b)) = i) :
    (N).map j ≫ nerveProjection F = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  intro x
  change (nerveProjection F).app _ (((N).map j).app _ x) = _
  rw [simplicialCorrespondenceProjection_vertex, coherentNerveVertexEquiv_naturality]
  exact congrArg stdSimplex.obj₀Equiv.symm (hj _)

/-- The canonical map from an enriched endpoint into the corresponding strict nerve fiber. -/
def endpointMap {B : SmallSimplicialCategory.{u}} (j : B ⟶ collage F) (i : Fin 2)
    (hj : ∀ b, discreteSimplicialIntervalEndpoint ((projection F).obj (j.obj b)) = i) :
    (N).obj B ⟶ correspondenceFiber (nerveProjection F) i :=
  pullback.lift ((N).map j) (stdSimplex.isTerminalObj₀.from _)
    (by exact (endpoint_over F j i hj).trans (SSet.comp_const _ _).symm)

private instance sourceEndpointIso : IsIso (endpointMap F (sourceInclusion F) 0 (fun _ ↦ rfl)) :=
  strict_endpoint_isIso (projection F) (sourceInclusion F) 0
    (endpoint_over F (sourceInclusion F) 0 (fun _ ↦ rfl))
    (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
    (fun a b h ↦ Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) (by
      rintro ⟨x | y, h⟩ hy
      · exact ⟨⟨x, h⟩, rfl⟩
      · exact ((by decide : (1 : Fin 2) ≠ 0) hy).elim)

private instance targetEndpointIso : IsIso (endpointMap F (targetInclusion F) 1 (fun _ ↦ rfl)) :=
  strict_endpoint_isIso (projection F) (targetInclusion F) 1
    (endpoint_over F (targetInclusion F) 1 (fun _ ↦ rfl))
    (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))
    (fun a b h ↦ Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))) (by
      rintro ⟨x | y, h⟩ hy
      · exact (Fin.zero_ne_one hy).elim
      · exact ⟨⟨y, h⟩, rfl⟩)

/-- The coherent nerve of the actual restricted collage, with strict endpoint identifications. -/
def correspondence : IntervalCorrespondence ((N).obj (bifibrant C)) ((N).obj (bifibrant D)) where
  total := (N).obj (collage F)
  projection := nerveProjection F
  source := endpointMap F (sourceInclusion F) 0 (by intro; rfl)
  target := endpointMap F (targetInclusion F) 1 (by intro; rfl)
  sourceEquivalence := by
    let := sourceEndpointIso F
    exact SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := by
    let := targetEndpointIso F
    exact SSet.categoricalEquivalences.of_isIso _

instance : IsIso (correspondence F).source := sourceEndpointIso F
instance : IsIso (correspondence F).target := targetEndpointIso F

@[simp]
theorem correspondence_sourceInclusion :
    (correspondence F).sourceInclusion = (N).map (sourceInclusion F) :=
  pullback.lift_fst _ _ _

@[simp]
theorem correspondence_targetInclusion :
    (correspondence F).targetInclusion = (N).map (targetInclusion F) :=
  pullback.lift_fst _ _ _

variable {F}
variable {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)

/-- A left Quillen functor takes cofibrant objects to cofibrant objects. -/
theorem quillenLeft_isCofibrant {A B : Type*} [Category* A] [Category* B]
    [ModelCategory A] [ModelCategory B] {f : A ⥤ B} {g : B ⥤ A}
    {adj : f ⊣ g} (q : IsQuillenAdjunction adj) (x : A) [IsCofibrant x] :
    IsCofibrant (f.obj x) := by
  let : f.IsLeftAdjoint := adj.isLeftAdjoint
  apply (isCofibrant_iff_of_isInitial (f.map (initial.to x))
    (IsInitial.isInitialObj f _ initialIsInitial)).2
  exact (cofibration_iff _).2 (q.map_cofibration _ (mem_cofibrations _))

/-- A right Quillen functor takes fibrant objects to fibrant objects. -/
theorem quillenRight_isFibrant {A B : Type*} [Category* A] [Category* B]
    [ModelCategory A] [ModelCategory B] {f : A ⥤ B} {g : B ⥤ A}
    {adj : f ⊣ g} (q : IsQuillenAdjunction adj) (y : B) [IsFibrant y] :
    IsFibrant (g.obj y) := by
  let : g.IsRightAdjoint := adj.isRightAdjoint
  let p := terminal.from y
  apply (isFibrant_iff_of_isTerminal (g.map p)
    (IsTerminal.isTerminalObj g _ terminalIsTerminal)).2
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro a b i hi
  apply (adj.hasLiftingProperty_iff i p).mp
  let hp := (fibration_iff p).1 (show Fibration p from inferInstance)
  rw [← trivialCofibrations_rlp] at hp
  exact hp _ (q.map_trivialCofibration i hi)

include q in
private theorem leftCofibrant (x : bifibrant C) :
    IsCofibrant (ForgetEnrichment.of V (F.obj x.val)) :=
  quillenLeft_isCofibrant q (ForgetEnrichment.of V x.val)

include q in
private theorem rightFibrant (y : bifibrant D) :
    IsFibrant (ForgetEnrichment.of V (G.obj y.val)) :=
  quillenRight_isFibrant q (ForgetEnrichment.of V y.val)

/-- The chosen fibrant replacement of the left adjoint at a cofibrant-fibrant object. -/
def leftObj (x : bifibrant C) : bifibrant D :=
  ⟨ForgetEnrichment.to V (FibrantObject.HoCat.resolutionObj (F.forget.obj (ForgetEnrichment.of V x.val))),
    by
      let : IsCofibrant (F.forget.obj (ForgetEnrichment.of V x.val)) := leftCofibrant q x
      exact ⟨inferInstanceAs (IsCofibrant (FibrantObject.HoCat.resolutionObj _)),
        inferInstanceAs (IsFibrant (FibrantObject.HoCat.resolutionObj _))⟩⟩

/-- The chosen cofibrant replacement of the right adjoint at a cofibrant-fibrant object. -/
def rightObj (y : bifibrant D) : bifibrant C :=
  ⟨ForgetEnrichment.to V (CofibrantObject.HoCat.resolutionObj (G.forget.obj (ForgetEnrichment.of V y.val))),
    by
      let : IsFibrant (G.forget.obj (ForgetEnrichment.of V y.val)) := rightFibrant q y
      exact ⟨inferInstanceAs (IsCofibrant (CofibrantObject.HoCat.resolutionObj _)),
        inferInstanceAs (IsFibrant (CofibrantObject.HoCat.resolutionObj _))⟩⟩

/-- The original trivial cofibration into the chosen fibrant replacement. -/
abbrev leftReplacement (x : bifibrant C) :
    F.forget.obj (ForgetEnrichment.of V x.val) ⟶ ForgetEnrichment.of V (leftObj q x).val :=
  FibrantObject.HoCat.iResolutionObj _

/-- The original trivial fibration from the chosen cofibrant replacement. -/
abbrev rightReplacement (y : bifibrant D) :
    ForgetEnrichment.of V (rightObj q y).val ⟶ G.forget.obj (ForgetEnrichment.of V y.val) :=
  CofibrantObject.HoCat.pResolutionObj _

instance (x : bifibrant C) : Cofibration (leftReplacement q x) :=
  inferInstanceAs (Cofibration (FibrantObject.HoCat.iResolutionObj
    (F.forget.obj (ForgetEnrichment.of V x.val))))

instance (x : bifibrant C) : WeakEquivalence (leftReplacement q x) :=
  inferInstanceAs (WeakEquivalence (FibrantObject.HoCat.iResolutionObj
    (F.forget.obj (ForgetEnrichment.of V x.val))))

instance (x : bifibrant C) :
    IsIso ((weakEquivalences (U D)).Q.map (leftReplacement q x)) :=
  Localization.inverts (weakEquivalences (U D)).Q (weakEquivalences (U D))
    (leftReplacement q x) (mem_weakEquivalences (leftReplacement q x))

instance (y : bifibrant D) : Fibration (rightReplacement q y) :=
  inferInstanceAs (Fibration (CofibrantObject.HoCat.pResolutionObj
    (G.forget.obj (ForgetEnrichment.of V y.val))))

instance (y : bifibrant D) : WeakEquivalence (rightReplacement q y) :=
  inferInstanceAs (WeakEquivalence (CofibrantObject.HoCat.pResolutionObj
    (G.forget.obj (ForgetEnrichment.of V y.val))))

/-- The forward edge represented by the original trivial cofibration. -/
def leftPoint (x : bifibrant C) :
    𝟙_ V ⟶ (source F x ⟶[V] target F (leftObj q x)) :=
  ForgetEnrichment.homTo V (leftReplacement q x)

/-- The forward edge represented by the mate of the original trivial fibration. -/
def rightPoint (A : SimplicialEnrichedAdjunction F G) (y : bifibrant D) :
    𝟙_ V ⟶ (source F (rightObj q y) ⟶[V] target F y) :=
  ForgetEnrichment.homTo V (rightReplacement q y) ≫
    simplicialCounitMate F G (rightObj q y).val (A.counit.app y.val)


variable (hC : SimplicialModelHomAxiom C) (hD : SimplicialModelHomAxiom D)

private theorem endpointKan {B : SmallSimplicialCategory.{u}} [ModelCategory (U B)]
    (hB : SimplicialModelHomAxiom B) (a b : bifibrant B) : (a ⟶[V] b).KanComplex :=
  hB.kanComplex (ForgetEnrichment.of V a.val) (ForgetEnrichment.of V b.val)

include q hC hD in
/-- Every Hom of the restricted collage is Kan, including the empty backward Hom. -/
theorem collageKan (a b : collage F) : (a ⟶[V] b).KanComplex := by
  rcases a with ⟨x | y, ha⟩ <;> rcases b with ⟨x' | y', hb⟩
  · exact endpointKan hC ⟨x, ha⟩ ⟨x', hb⟩
  · let : IsCofibrant (ForgetEnrichment.of V (F.obj x)) := leftCofibrant q ⟨x, ha⟩
    let : IsFibrant (ForgetEnrichment.of V y') := hb.2
    exact hD.kanComplex (ForgetEnrichment.of V (F.obj x)) (ForgetEnrichment.of V y')
  · exact empty_kanComplex
  · exact endpointKan hD ⟨y, ha⟩ ⟨y', hb⟩

open NativeCoherentOpposite (opHom)
local notation "SCatOp" => NativeCoherentOpposite.O

/-- Bifibrant replacements of the left and right values, with the specified
ordinary maps used to construct the mixed edges. -/
structure ReplacementMaps (F : C ⟶ D) (G : D ⟶ C) where
  /-- The fibrant replacement of each left value. -/
  leftObj : bifibrant C → bifibrant D
  /-- The cofibrant replacement of each right value. -/
  rightObj : bifibrant D → bifibrant C
  /-- The trivial cofibration from the left value to its replacement. -/
  leftReplacement (x : bifibrant C) :
    F.forget.obj (ForgetEnrichment.of V x.val) ⟶ ForgetEnrichment.of V (leftObj x).val
  /-- The trivial fibration from the right replacement to the right value. -/
  rightReplacement (y : bifibrant D) :
    ForgetEnrichment.of V (rightObj y).val ⟶ G.forget.obj (ForgetEnrichment.of V y.val)
  leftCofibration (x : bifibrant C) : Cofibration (leftReplacement x)
  leftWeakEquivalence (x : bifibrant C) : WeakEquivalence (leftReplacement x)
  rightFibration (y : bifibrant D) : Fibration (rightReplacement y)
  rightWeakEquivalence (y : bifibrant D) : WeakEquivalence (rightReplacement y)

/-- The replacements chosen by the two ordinary model categories. -/
def chosenReplacementMaps : ReplacementMaps F G where
  leftObj := leftObj q
  rightObj := rightObj q
  leftReplacement := leftReplacement q
  rightReplacement := rightReplacement q
  leftCofibration _ := inferInstance
  leftWeakEquivalence _ := inferInstance
  rightFibration _ := inferInstance
  rightWeakEquivalence _ := inferInstance

namespace ReplacementMaps

variable (r : ReplacementMaps F G)

/-- The mixed point of the specified left replacement. -/
def leftPoint (x : bifibrant C) :
    𝟙_ V ⟶ (source F x ⟶[V] target F (r.leftObj x)) :=
  ForgetEnrichment.homTo V (r.leftReplacement x)

/-- The mixed point of the specified right replacement, via the enriched mate. -/
def rightPoint (A : SimplicialEnrichedAdjunction F G) (y : bifibrant D) :
    𝟙_ V ⟶ (source F (r.rightObj y) ⟶[V] target F y) :=
  ForgetEnrichment.homTo V (r.rightReplacement y) ≫
    simplicialCounitMate F G (r.rightObj y).val (A.counit.app y.val)

set_option backward.isDefEq.respectTransparency false in
/-- In every degree, precomposition by the left cross edge is precomposition
by the original trivial cofibration in the target model category. -/
theorem leftPoint_precompose (x : bifibrant C) (z : bifibrant D) :
    simplicialCorrespondencePostcompose (M := SCatOp (collage F)) (op (target F z))
      (y := op (target F (r.leftObj x))) (z := op (source F x)) (leftPoint r x) =
        eHomWhiskerRight V (r.leftReplacement x) (ForgetEnrichment.of V z.val) := by
  rw [simplicialCorrespondencePostcompose_formula, eHomWhiskerRight]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro f
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In every degree, postcomposition by the right cross edge is postcomposition
by the original trivial fibration followed by the original enriched mate. -/
theorem rightPoint_postcompose (A : SimplicialEnrichedAdjunction F G)
    (z : bifibrant C) (y : bifibrant D) :
    simplicialCorrespondencePostcompose (M := collage F) (source F z) (rightPoint r A y) =
      eHomWhiskerLeft V (ForgetEnrichment.of V z.val) (r.rightReplacement y) ≫
        simplicialCounitMate F G z.val (A.counit.app y.val) := by
  let p := r.rightReplacement y
  let c := z.val
  let b := (r.rightObj y).val
  let d := y.val
  let ε := A.counit.app d
  let v := ForgetEnrichment.homTo V p
  have he : rightPoint r A y = ForgetEnrichment.homTo V
      (F.forget.map p ≫ ForgetEnrichment.homOf V ε) := by
    simp only [rightPoint, simplicialCounitMate, enrichedHomPostcompose_formula,
      ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, EnrichedFunctor.forget_map]
    change _ = (λ_ _).inv ≫ ((v ≫ F.map b (G.obj d)) ⊗ₘ ε) ≫ _
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    rfl
  have hw := (enrichedHomPostcompose_commSq F c v).w
  have ham : simplicialCorrespondencePostcompose (M := collage F) (source F z)
      (rightPoint r A y) =
      F.map c b ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj c))
        (F.forget.map p ≫ ForgetEnrichment.homOf V ε) := by
    rw [he, simplicialCorrespondencePostcompose_formula, eHomWhiskerLeft]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    rfl
  rw [ham, eHomWhiskerLeft_comp, ← Category.assoc]
  have hw' :
      F.map c b ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj c)) (F.forget.map p) =
        eHomWhiskerLeft V (ForgetEnrichment.of V c) p ≫ F.map c (G.obj d) := by
    change F.map c b ≫ enrichedHomPostcompose (F.obj c) (v ≫ F.map b (G.obj d)) =
      enrichedHomPostcompose c v ≫ F.map c (G.obj d)
    exact hw.symm
  rw [hw', Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
include hD in
/-- The original coCartesian Hom comparison is a trivial Kan fibration. -/
theorem leftPoint_trivialKanFibration (x : bifibrant C) (z : bifibrant D) :
    (monomorphisms V).rlp
      (simplicialCorrespondencePostcompose (M := SCatOp (collage F)) (op (target F z))
        (y := op (target F (r.leftObj x))) (z := op (source F x)) (leftPoint r x)) := by
  rw [leftPoint_precompose r x z]
  let := r.leftCofibration x
  let := r.leftWeakEquivalence x
  exact hD.precompose_trivialCofibration (r.leftReplacement x) (ForgetEnrichment.of V z.val)

set_option backward.isDefEq.respectTransparency false in
include hC in
/-- The original Cartesian Hom comparison is a trivial Kan fibration. -/
theorem rightPoint_trivialKanFibration (A : SimplicialEnrichedAdjunction F G)
    (z : bifibrant C) (y : bifibrant D) :
    (monomorphisms V).rlp
      (simplicialCorrespondencePostcompose (M := collage F) (source F z) (rightPoint r A y)) := by
  rw [rightPoint_postcompose r A z y]
  let := r.rightFibration y
  let := r.rightWeakEquivalence y
  let : IsIso (simplicialCounitMate F G z.val (A.counit.app y.val)) := A.isIso_mate z.val y.val
  exact ((monomorphisms V).rlp).comp_mem _ _
    (hC.postcompose_trivialFibration (ForgetEnrichment.of V z.val) (r.rightReplacement y))
    (fun _ _ _ _ ↦ inferInstance)

private abbrev oppositeEnrichedProjection (F : C ⟶ D) :
    SCatOp (collage F) ⟶ discreteSimplicialInterval.{u} :=
  opHom (projection F) ≫ flipInterval

set_option backward.isDefEq.respectTransparency false in
private theorem cocartesian_of_opposite_point {b c : collage F}
    (m : 𝟙_ V ⟶ (b ⟶[V] c))
    (h : IsCartesianEdge (simplicialCorrespondenceProjection (oppositeEnrichedProjection F))
      (coherentNerveEdgeOfPoint (C := SCatOp (collage F)) (b := op c) (c := op b) m).val) :
    IsCocartesianEdge (nerveProjection F) (coherentNerveEdgeOfPoint m).val := by
  let e := (coherentNerveEdgeOfPoint m).val
  let i := nerveOpComparison (collage F)
  let j := SSet.opFunctor.map discreteSimplicialIntervalNerveIso.inv ≫
    nerveOpComparison discreteSimplicialInterval.{u} ≫ (N).map flipInterval.{u} ≫
      discreteSimplicialIntervalNerveIso.hom
  have hj : IsIso j := by dsimp [j]; infer_instance
  have comm : i ≫ simplicialCorrespondenceProjection (oppositeEnrichedProjection F) =
      SSet.opFunctor.map (nerveProjection F) ≫ j := by
    dsimp only [i, oppositeEnrichedProjection, j, nerveProjection, simplicialCorrespondenceProjection]
    simp only [(N).map_comp, Category.assoc, SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp_assoc,
      Iso.hom_inv_id, SSet.opFunctor.map_id, Category.id_comp, ← nerveOpComparison_naturality_assoc]
  have hend := nerveOpComparison_point (B := collage F) (b := b) (c := c) m
  have hp : IsCartesianEdge (SSet.opFunctor.map (nerveProjection F)) (opEdgeMap e) :=
    isCartesianEdge_of_isPullback (IsPullback.of_horiz_isIso ⟨comm⟩) _ (hend.symm ▸ h)
  exact (isCocartesianEdge_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).2
      ((isCartesianEdge_iff_shared _ _).1 hp))

set_option backward.isDefEq.respectTransparency false in
include q hC hD in
/-- The specified fibrant replacement gives a coCartesian edge in the original nerve. -/
theorem leftEdge_isCocartesian (x : bifibrant C) :
    IsCocartesianEdge (nerveProjection F) (coherentNerveEdgeOfPoint (leftPoint r x)).val := by
  apply cocartesian_of_opposite_point (leftPoint r x)
  apply (nativeEdge_cartesian_iff (oppositeEnrichedProjection F)
    (fun a b ↦ collageKan q hC hD b.unop a.unop)
    (b := op (target F (r.leftObj x))) (c := op (source F x)) rfl rfl _).2
  rintro ⟨⟨z | z, hz⟩⟩ h0
  · exact ((by decide : (1 : Fin 2) ≠ 0) h0).elim
  · change HasSimplicialHomotopyInverse
      (simplicialCorrespondencePostcompose (M := SCatOp (collage F))
        (op (target F ⟨z, hz⟩)) (leftPoint r x))
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (leftPoint_trivialKanFibration (r := r) hD x ⟨z, hz⟩)

include q hC hD in
/-- The specified cofibrant replacement gives a Cartesian edge in the original nerve. -/
theorem rightEdge_isCartesian (A : SimplicialEnrichedAdjunction F G) (y : bifibrant D) :
    IsCartesianEdge (nerveProjection F) (coherentNerveEdgeOfPoint (rightPoint r A y)).val := by
  apply (nativeEdge_cartesian_iff (projection F) (collageKan q hC hD)
    (b := source F (r.rightObj y)) (c := target F y) rfl rfl _).2
  rintro ⟨z | z, hz⟩ h0
  · change HasSimplicialHomotopyInverse
      (simplicialCorrespondencePostcompose (source F ⟨z, hz⟩) (rightPoint r A y))
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rightPoint_trivialKanFibration (r := r) hC A ⟨z, hz⟩ y)
  · exact ((by decide : (1 : Fin 2) ≠ 0) h0).elim


include q r hC hD in
private theorem cartesianProjection (A : SimplicialEnrichedAdjunction F G) :
    IsCartesianFibration (nerveProjection F) := by
  apply (isCartesianFibration_simplicialCorrespondenceProjection_iff
    (projection F) (collageKan q hC hD)).2
  rintro ⟨x | y, h⟩ hy
  · exact (Fin.zero_ne_one hy).elim
  · exact ⟨source F (r.rightObj ⟨y, h⟩), rfl, rightPoint r A ⟨y, h⟩,
      (nativeEdge_cartesian_iff (projection F) (collageKan q hC hD) rfl rfl _).1
        (rightEdge_isCartesian q (r := r) hC hD A ⟨y, h⟩)⟩

include q r hC hD in
private theorem cocartesianProjection :
    IsCocartesianFibration (nerveProjection F) := by
  let p := projection F
  let E := coherentNerveVertexEquiv (collage F)
  let : InnerFibration (nerveProjection F) :=
    simplicialCorrespondenceProjection_innerFibration p (collageKan q hC hD)
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2
    ⟨simplicialCorrespondenceProjection_innerFibration p (collageKan q hC hD), ?_⟩
  intro g v hv
  rcases stdSimplex_one_edge_eq_id_or_const g with rfl | ⟨i, rfl⟩
  · have he := (vertex_projects_iff p v 0).1 (by
      simpa only [Category.comp_id, stdSimplex.δ_one_eq_const] using hv)
    cases hx : E (SSet.yonedaEquiv v) with
    | mk xy h =>
      cases xy with
      | inl x =>
        let a : bifibrant C := ⟨x, h⟩
        let m := leftPoint r a
        let e := coherentNerveEdgeOfPoint m
        refine ⟨e.val, ?_, nativeEdge_projects_forward p rfl rfl m,
          leftEdge_isCocartesian q (r := r) hC hD a⟩
        apply SSet.yonedaEquiv.injective
        apply E.injective
        exact e.property.1.trans hx.symm
      | inr y =>
        rw [show coherentNerveVertexEquiv (collage F) (SSet.yonedaEquiv v) = ⟨Sum.inr y, h⟩ from hx] at he
        exact ((by decide : (1 : Fin 2) ≠ 0) he).elim
  · let x := SSet.yonedaEquiv v
    have hx : SSet.const x = v := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine ⟨SSet.const x, ?_, ?_, (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const _ x)⟩
    · rwa [SSet.comp_const]
    · rw [SSet.const_comp]
      have hv' := hv.trans (SSet.comp_const _ _)
      have h := congrArg SSet.yonedaEquiv hv'
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Δ[1])) h

include r in
/-- The relative adjunction with specified left and right replacement maps. -/
def adjunction (A : SimplicialEnrichedAdjunction F G) :
    QuasicategoryAdjunction ((N).obj (bifibrant C)) ((N).obj (bifibrant D)) where
  toIntervalCorrespondence := correspondence F
  sourceQuasicategory := by exact nerve_quasicategory_of_locallyKan _ (endpointKan hC)
  targetQuasicategory := by exact nerve_quasicategory_of_locallyKan _ (endpointKan hD)
  cartesian := by exact cartesianProjection q (r := r) hC hD A
  cocartesian := by exact cocartesianProjection q (r := r) hC hD

private theorem exists_rightCylinder_of_components {X Y : SSet.{u}}
    (M : IntervalCorrespondence X Y) [IsIso M.source] (hp : IsCartesianFibration M.projection)
    (e : Y _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ M.total))
    (he : ∀ y, IsCartesianEdge M.projection (e y))
    (hover : ∀ y, e y ≫ M.projection = 𝟙 _)
    (ht : ∀ y, stdSimplex.δ (0 : Fin 2) ≫ e y = SSet.const y ≫ M.targetInclusion) :
    ∃ (g : Y ⟶ X) (K : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion),
      ∀ y, IntervalCorrespondence.intervalEdge y ≫ K.hom = e y := by
  open AssociatedRelativeOvercategory in
  open LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn in
  let B := LeanFormalizations.Quasicategories.PointwiseFirstOuterHorn.vertices Y
  let j := verticesInclusion Y
  let k : B ⊗ (Δ[1] : SSet.{u}) ⟶ M.total :=
    { app := fun d ↦ ↾fun x ↦ (e x.1).app d x.2
      naturality := fun _ _ a ↦ by
        ext x
        exact NatTrans.naturality_apply (e x.1) a x.2 }
  have hk (y : Y _⦋0⦌) : IntervalCorrespondence.intervalEdge (K := B) y ≫ k = e y := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro t
    rfl
  have ho : k ≫ M.projection = CartesianMonoidalCategory.snd B Δ[1] := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨y, t⟩
    exact congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ Δ[1] ↦ f.app d t) (hover y)
  let a := sectionsOfFamily hp k ho (fun y ↦ by rw [hk]; exact he y)
  have ha : a ≫ sectionEvaluation hp 1 = j ≫ M.target := by
    apply fiberHom_ext
    rw [Category.assoc, Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro y
    exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ M.total ↦
      f.app d (stdSimplex.const 0 0 d)) (ht y)
  let : Mono j := verticesInclusion_mono Y
  let sq : CommSq a j (sectionEvaluation hp 1) M.target := ⟨ha⟩
  let : HasLiftingProperty j (sectionEvaluation hp 1) :=
    sectionEvaluation_final_rlp hp j (monomorphisms.infer_property j)
  let b := sq.lift
  let g := b ≫ sectionEvaluation hp 0 ≫ inv M.source
  have h0 : g ≫ M.source = b ≫ sectionEvaluation hp 0 := by
    simp only [g, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h1 : b ≫ sectionEvaluation hp 1 = M.target := sq.fac_right
  refine ⟨g, ⟨sectionFamily hp b, sectionFamily_over hp b, ?_, ?_⟩, fun y ↦ ?_⟩
  · rw [← sectionEvaluation_fst, ← Category.assoc, ← h0, Category.assoc]
  · rw [← sectionEvaluation_fst, ← Category.assoc, h1]
  · change IntervalCorrespondence.intervalEdge y ≫ sectionFamily hp b = e y
    have hka : sectionFamily hp a = k := family_sectionsOfFamily hp k ho _
    rw [← hk y, ← hka, ← sq.fac_left, family_precomp, ← Category.assoc]
    apply congrArg (· ≫ sectionFamily hp b)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_fst, SSet.const_comp]
      congr 1
      symm
      exact congrArg (fun f ↦ f y) (show j.app (op ⦋0⦌) = 𝟙 _ by
        apply ConcreteCategory.hom_ext
        intro x
        change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
        rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
        rfl)
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem leftEdge_source (x : bifibrant C) :
    stdSimplex.δ (1 : Fin 2) ≫ (coherentNerveEdgeOfPoint (leftPoint r x)).val =
      SSet.const ((coherentNerveVertexEquiv (bifibrant C)).symm x) ≫
        (correspondence F).sourceInclusion := by
  apply SSet.yonedaEquiv.injective
  apply (coherentNerveVertexEquiv (collage F)).injective
  refine (coherentNerveEdgeOfPoint (leftPoint r x)).property.1.trans ?_
  rw [correspondence_sourceInclusion, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rightEdge_target (A : SimplicialEnrichedAdjunction F G) (y : bifibrant D) :
    stdSimplex.δ (0 : Fin 2) ≫ (coherentNerveEdgeOfPoint (rightPoint r A y)).val =
      SSet.const ((coherentNerveVertexEquiv (bifibrant D)).symm y) ≫
        (correspondence F).targetInclusion := by
  apply SSet.yonedaEquiv.injective
  apply (coherentNerveVertexEquiv (collage F)).injective
  refine (coherentNerveEdgeOfPoint (rightPoint r A y)).property.2.trans ?_
  rw [correspondence_targetInclusion, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
include q hC hD in
/-- The coherent derived transitions admit cylinders whose components are
exactly the chosen replacement edges. -/
theorem exists_derivedTransitionCylinders (A : SimplicialEnrichedAdjunction F G) :
    let M := correspondence F
    ∃ (f : (N).obj (bifibrant C) ⟶ (N).obj (bifibrant D))
        (g : (N).obj (bifibrant D) ⟶ (N).obj (bifibrant C))
        (K : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
        (J : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion),
      (∀ x : bifibrant C,
        IntervalCorrespondence.intervalEdge ((coherentNerveVertexEquiv (bifibrant C)).symm x) ≫ K.hom =
          (coherentNerveEdgeOfPoint (leftPoint r x)).val) ∧
      (∀ y : bifibrant D,
        IntervalCorrespondence.intervalEdge ((coherentNerveVertexEquiv (bifibrant D)).symm y) ≫ J.hom =
          (coherentNerveEdgeOfPoint (rightPoint r A y)).val) := by
  let M := correspondence F
  let H := adjunction q (r := r) hC hD A
  let EC := coherentNerveVertexEquiv (bifibrant C)
  let ED := coherentNerveVertexEquiv (bifibrant D)
  let R y := (coherentNerveEdgeOfPoint (rightPoint r A (ED y))).val
  let L x := (coherentNerveEdgeOfPoint (leftPoint r (EC x))).val
  obtain ⟨g, J, hJ⟩ := exists_rightCylinder_of_components M H.cartesian R
    (fun y ↦ rightEdge_isCartesian q (r := r) hC hD A (ED y))
    (fun _ ↦ nativeEdge_projects_forward (projection F) rfl rfl _)
    (fun y ↦ by
      have h := rightEdge_target r A (ED y)
      change _ = SSet.const (ED.symm (ED y)) ≫ M.targetInclusion at h
      rw [ED.symm_apply_apply y] at h
      exact h)
  let : SSet.opFunctor.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let : IsIso M.opposite.source := by
    change IsIso (SSet.opFunctor.map M.target ≫ (IntervalCorrespondence.oppositeFiberIso M.projection 1).hom)
    infer_instance
  let L' x := opEdgeMap (L (SSet.opObjEquiv x))
  obtain ⟨f', K', hK⟩ := exists_rightCylinder_of_components M.opposite
    ((M.isCartesianFibration_opposite_iff).2 H.cocartesian) L'
    (fun x ↦ (isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection _ _).1
      (leftEdge_isCocartesian q (r := r) hC hD (EC (SSet.opObjEquiv x))))
    (fun x ↦ opEdgeMap_comp_oppositeIntervalProjection M.projection _
      (nativeEdge_projects_forward (projection F) rfl rfl _))
    (fun x ↦ by
      change stdSimplex.δ (0 : Fin 2) ≫ opEdgeMap (L (SSet.opObjEquiv x)) =
        SSet.const x ≫ M.opposite.targetInclusion
      rw [opEdgeMap_endpoint, show (0 : Fin 2).rev = 1 from rfl]
      have hs := leftEdge_source r (EC (SSet.opObjEquiv x))
      change stdSimplex.δ (1 : Fin 2) ≫ L (SSet.opObjEquiv x) = _ at hs
      change stdSimplex.δ (1 : Fin 2) ≫ L (SSet.opObjEquiv x) =
        SSet.const (EC.symm (EC (SSet.opObjEquiv x))) ≫ M.sourceInclusion at hs
      rw [EC.symm_apply_apply] at hs
      rw [hs]
      unfold opVertexMap
      rw [Functor.map_comp, ← Category.assoc, IntervalCorrespondence.opposite_targetInclusion]
      apply congrArg (· ≫ SSet.opFunctor.map M.sourceInclusion)
      apply SSet.yonedaEquiv.injective
      rw [show (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const (SSet.opObjEquiv x)) =
        opVertexMap (SSet.const (SSet.opObjEquiv x)) from rfl,
        yonedaEquiv_opVertexMap, SSet.yonedaEquiv_const, Equiv.symm_apply_apply,
        SSet.yonedaEquiv_const])
  obtain ⟨f, rfl⟩ := (Functor.Full.map_surjective (F := SSet.opFunctor)) f'
  let Kₒ : M.opposite.Cylinder (SSet.opFunctor.map (f ≫ M.targetInclusion))
      (SSet.opFunctor.map M.sourceInclusion) :=
    ⟨K'.hom, K'.over,
      by
        rw [Functor.map_comp, ← IntervalCorrespondence.opposite_sourceInclusion]
        exact K'.atSource,
      by rw [← IntervalCorrespondence.opposite_targetInclusion]; exact K'.atTarget⟩
  let K := Kₒ.ofOpposite
  refine ⟨f, g, K, J, fun x ↦ ?_, fun y ↦ ?_⟩
  · apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    apply (cancel_epi (stdSimplex.opIso ⦋1⦌).inv).1
    change opEdgeMap (IntervalCorrespondence.intervalEdge (EC.symm x) ≫ K.hom) =
      opEdgeMap (coherentNerveEdgeOfPoint (leftPoint r x)).val
    have h := K.opposite_edge (SSet.opObjEquiv.symm (EC.symm x))
    rw [Equiv.apply_symm_apply] at h
    rw [← h, IntervalCorrespondence.Cylinder.opposite_ofOpposite]
    change IntervalCorrespondence.intervalEdge (SSet.opObjEquiv.symm (EC.symm x)) ≫ K'.hom = _
    rw [hK]
    change opEdgeMap (coherentNerveEdgeOfPoint
      (leftPoint r (EC (SSet.opObjEquiv (SSet.opObjEquiv.symm (EC.symm x)))))).val = _
    rw [SSet.opObjEquiv.apply_symm_apply, EC.apply_symm_apply]
  · have h := hJ (ED.symm y)
    change _ = (coherentNerveEdgeOfPoint (rightPoint r A (ED (ED.symm y)))).val at h
    rw [ED.apply_symm_apply] at h
    exact h

include q r hC hD in
/-- The left and right derived transitions are associated to the same
restricted nerve correspondence. -/
theorem exists_derivedTransitions (A : SimplicialEnrichedAdjunction F G) :
    ∃ f g, (correspondence F).IsAssociatedLeft f ∧ (correspondence F).IsAssociatedRight g := by
  obtain ⟨f, g, K, J, hK, hJ⟩ := exists_derivedTransitionCylinders q (r := r) hC hD A
  refine ⟨f, g, ⟨K, ?_⟩, ⟨J, ?_⟩⟩
  · intro x
    obtain ⟨a, rfl⟩ := (coherentNerveVertexEquiv (bifibrant C)).symm.surjective x
    rw [hK]
    exact leftEdge_isCocartesian q (r := r) hC hD a
  · intro y
    obtain ⟨b, rfl⟩ := (coherentNerveVertexEquiv (bifibrant D)).symm.surjective y
    rw [hJ]
    exact rightEdge_isCartesian q (r := r) hC hD A b

end ReplacementMaps

set_option backward.isDefEq.respectTransparency false in
/-- In every degree, precomposition by the left cross edge is precomposition
by the original trivial cofibration in the target model category. -/
theorem leftPoint_precompose (x : bifibrant C) (z : bifibrant D) :
    simplicialCorrespondencePostcompose (M := SCatOp (collage F)) (op (target F z))
      (y := op (target F (leftObj q x))) (z := op (source F x)) (leftPoint q x) =
        eHomWhiskerRight V (leftReplacement q x) (ForgetEnrichment.of V z.val) :=
  ReplacementMaps.leftPoint_precompose (r := chosenReplacementMaps q) x z

set_option backward.isDefEq.respectTransparency false in
/-- In every degree, postcomposition by the right cross edge is postcomposition
by the original trivial fibration followed by the original enriched mate. -/
theorem rightPoint_postcompose (A : SimplicialEnrichedAdjunction F G)
    (z : bifibrant C) (y : bifibrant D) :
    simplicialCorrespondencePostcompose (M := collage F) (source F z) (rightPoint q A y) =
      eHomWhiskerLeft V (ForgetEnrichment.of V z.val) (rightReplacement q y) ≫
        simplicialCounitMate F G z.val (A.counit.app y.val) :=
  ReplacementMaps.rightPoint_postcompose (r := chosenReplacementMaps q) A z y

set_option backward.isDefEq.respectTransparency false in
include hD in
/-- The original coCartesian Hom comparison is a trivial Kan fibration. -/
theorem leftPoint_trivialKanFibration (x : bifibrant C) (z : bifibrant D) :
    (monomorphisms V).rlp
      (simplicialCorrespondencePostcompose (M := SCatOp (collage F)) (op (target F z))
        (y := op (target F (leftObj q x))) (z := op (source F x)) (leftPoint q x)) :=
  ReplacementMaps.leftPoint_trivialKanFibration (r := chosenReplacementMaps q) hD x z

set_option backward.isDefEq.respectTransparency false in
include hC in
/-- The original Cartesian Hom comparison is a trivial Kan fibration. -/
theorem rightPoint_trivialKanFibration (A : SimplicialEnrichedAdjunction F G)
    (z : bifibrant C) (y : bifibrant D) :
    (monomorphisms V).rlp
      (simplicialCorrespondencePostcompose (M := collage F) (source F z) (rightPoint q A y)) :=
  ReplacementMaps.rightPoint_trivialKanFibration (r := chosenReplacementMaps q) hC A z y

set_option backward.isDefEq.respectTransparency false in
include q hC hD in
/-- The chosen fibrant replacement gives a coCartesian edge in the original nerve. -/
theorem leftEdge_isCocartesian (x : bifibrant C) :
    IsCocartesianEdge (nerveProjection F) (coherentNerveEdgeOfPoint (leftPoint q x)).val :=
  ReplacementMaps.leftEdge_isCocartesian q (r := chosenReplacementMaps q) hC hD x

include q hC hD in
/-- The chosen cofibrant replacement gives a Cartesian edge in the original nerve. -/
theorem rightEdge_isCartesian (A : SimplicialEnrichedAdjunction F G) (y : bifibrant D) :
    IsCartesianEdge (nerveProjection F) (coherentNerveEdgeOfPoint (rightPoint q A y)).val :=
  ReplacementMaps.rightEdge_isCartesian q (r := chosenReplacementMaps q) hC hD A y

/-- HTT Proposition 5.2.4.6. The actual coherent nerve of the restricted
collage is an adjunction, with the original endpoint inclusions. -/
def adjunction (A : SimplicialEnrichedAdjunction F G) :
    QuasicategoryAdjunction ((N).obj (bifibrant C)) ((N).obj (bifibrant D)) :=
  ReplacementMaps.adjunction q (r := chosenReplacementMaps q) hC hD A

set_option backward.isDefEq.respectTransparency false in
include q hC hD in
/-- The coherent derived transitions admit cylinders whose components are
exactly the chosen replacement edges. -/
theorem exists_derivedTransitionCylinders (A : SimplicialEnrichedAdjunction F G) :
    let M := correspondence F
    ∃ (f : (N).obj (bifibrant C) ⟶ (N).obj (bifibrant D))
        (g : (N).obj (bifibrant D) ⟶ (N).obj (bifibrant C))
        (K : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
        (J : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion),
      (∀ x : bifibrant C,
        IntervalCorrespondence.intervalEdge ((coherentNerveVertexEquiv (bifibrant C)).symm x) ≫ K.hom =
          (coherentNerveEdgeOfPoint (leftPoint q x)).val) ∧
      (∀ y : bifibrant D,
        IntervalCorrespondence.intervalEdge ((coherentNerveVertexEquiv (bifibrant D)).symm y) ≫ J.hom =
          (coherentNerveEdgeOfPoint (rightPoint q A y)).val) :=
  ReplacementMaps.exists_derivedTransitionCylinders q (r := chosenReplacementMaps q) hC hD A

include q hC hD in
/-- The left and right derived transitions are associated to the same
restricted nerve correspondence. -/
theorem exists_derivedTransitions (A : SimplicialEnrichedAdjunction F G) :
    ∃ f g, (correspondence F).IsAssociatedLeft f ∧ (correspondence F).IsAssociatedRight g :=
  ReplacementMaps.exists_derivedTransitions q (r := chosenReplacementMaps q) hC hD A

/-- A map between original left adjoint values has a strict representative
between their chosen replacements. Its localization class is the conjugate
of the original map by the two replacement isomorphisms. -/
theorem exists_leftReplacementMap {x x' : bifibrant C}
    (f : ForgetEnrichment.of V x.val ⟶ ForgetEnrichment.of V x'.val) :
    let L := (weakEquivalences (U D)).Q
    ∃ g : ForgetEnrichment.of V (leftObj q x).val ⟶ ForgetEnrichment.of V (leftObj q x').val,
      leftReplacement q x ≫ g = F.forget.map f ≫ leftReplacement q x' ∧
      L.map g = inv (L.map (leftReplacement q x)) ≫ L.map (F.forget.map f ≫ leftReplacement q x') := by
  let L := (weakEquivalences (U D)).Q
  let i := leftReplacement q x
  let j := leftReplacement q x'
  let : IsCofibrant (F.forget.obj (ForgetEnrichment.of V x.val)) := leftCofibrant q x
  let : IsIso (L.map i) := inferInstanceAs (IsIso ((weakEquivalences (U D)).Q.map (leftReplacement q x)))
  let : Cofibration i := inferInstanceAs (Cofibration (leftReplacement q x))
  exact exists_strict_extension_of_localization L i (F.forget.map f ≫ j)
    (inv (L.map i) ≫ L.map (F.forget.map f ≫ j)) (IsIso.hom_inv_id_assoc _ _)

/-- A map between original right adjoint values lifts through their chosen
cofibrant replacements, with the prescribed comparison square. -/
theorem exists_rightReplacementMap {y y' : bifibrant D}
    (f : ForgetEnrichment.of V y.val ⟶ ForgetEnrichment.of V y'.val) :
    ∃ g : ForgetEnrichment.of V (rightObj q y).val ⟶ ForgetEnrichment.of V (rightObj q y').val,
      g ≫ rightReplacement q y' = rightReplacement q y ≫ G.forget.map f :=
  CofibrantObject.HoCat.exists_resolution_map (G.forget.map f)

end DerivedQuillenAdjunction
end
end HigherToposTheory
