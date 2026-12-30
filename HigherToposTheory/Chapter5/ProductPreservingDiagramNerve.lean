module

public import HigherToposTheory.Chapter5.ProductPreservingDerivedHoms
public import HigherToposTheory.Chapter5.StrictProductDiagrams
import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.StrictKanRectification
import all HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping

/-!
# The nerve of the model category of strictly product-preserving diagrams

[HTT Corollary 5.5.9.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=535),
April 2017, printed p. 517.

Let `C` be a small category with finite products and let `A` be the simplicial model category of
functors from `C` to simplicial sets that strictly preserve finite products. Let `A°` be the full
simplicial subcategory of fibrant and cofibrant objects. The evaluation map `N(C) × N(A°) ⟶ 𝒮` is
adjoint to a functor from the coherent nerve of `A°` to functors from `N(C)` to spaces
(`bifibrantEvaluation`). It is an equivalence onto the full subcategory of the functors that
preserve finite products (`categoricalEquivalences_bifibrantComparison`). That subcategory is
`𝒫_Σ(N(C)ᵒᵖ)`.

Full faithfulness is `StrictDiagram.isFullyFaithful_eval`, applied to pairs of objects of `A°`. For
essential surjectivity, a functor from `N(C)` to spaces is given by a strict diagram of Kan
complexes. If it preserves finite products up to weak equivalence, then it is weakly equivalent to
the reflection of a cofibrant replacement, and a fibrant replacement of the latter lies in `A°`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite EnrichedCategory EnrichedOrdinaryCategory SSet
open HomotopicalAlgebra
open scoped Simplicial

universe u

namespace HigherToposTheory.ProductPreservingDiagramModel

noncomputable section

open ProductPreservingDiagramSimplicial StrictDiagram

attribute [local instance 3000] kanEnrichment kanEnriched

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (J : Type u) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J

variable (C : Type u) [SmallCategory C] [HasFiniteProducts C]

/-- The fibrant and cofibrant objects of the model category of strictly product-preserving
diagrams. -/
@[expose]
def bifibrantDiagrams : ObjectProperty (Diagram C) :=
  letI := modelCategory (C := C)
  bifibrantObjects (Diagram C)

/-- The simplicial category `A°` of the fibrant and cofibrant objects of the simplicial model
category `A` of strictly product-preserving diagrams. It is a full simplicial subcategory. -/
abbrev BifibrantDiagram : Type (u + 1) := (bifibrantDiagrams C).FullSubcategory

variable {C}

/-- The objects of `A°` are cofibrant. -/
theorem BifibrantDiagram.isCofibrant (D : BifibrantDiagram C) :
    letI := modelCategory (C := C)
    IsCofibrant D.obj := D.property.1

/-- The objects of `A°` are fibrant. -/
theorem BifibrantDiagram.isFibrant (D : BifibrantDiagram C) :
    letI := modelCategory (C := C)
    IsFibrant D.obj := D.property.2

/-- The values of an object of `A°` are Kan complexes. -/
theorem BifibrantDiagram.kanComplex (D : BifibrantDiagram C) (c : C) :
    (D.obj.obj.obj c).KanComplex :=
  kanComplex_obj_of_isFibrant D.obj D.isFibrant c

variable (C)

/-- The inclusion of `A°` in the simplicial category of strict diagrams of Kan complexes. -/
@[expose]
def bifibrantInclusion : EnrichedFunctor SSet.{u} (BifibrantDiagram C) (KanDiagram C) where
  obj D := ⟨D.obj.obj, D.kanComplex⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp D E F := by
    change eComp SSet.{u} D.obj.obj E.obj.obj F.obj.obj ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} D.obj.obj E.obj.obj F.obj.obj
    rw [tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]

/-- The nerve of `bifibrantInclusion`. -/
@[expose]
def bifibrantInclusionNerve :
    SimplicialNerve (BifibrantDiagram C) ⟶ SimplicialNerve (KanDiagram C) where
  app _ := ↾fun s ↦ EnrichedFunctor.comp SSet.{u} s (bifibrantInclusion C)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

/-- The natural map from the coherent nerve of `A°` to functors from the nerve of `C` to spaces.
It is adjoint to the evaluation `N(C) × N(A°) ⟶ 𝒮`. -/
@[expose]
def bifibrantEvaluation : SimplicialNerve (BifibrantDiagram C) ⟶
    functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u} :=
  bifibrantInclusionNerve C ≫ evalMap C

/-- The functor `bifibrantEvaluation` is adjoint to the restriction of the evaluation map of strict
diagrams of Kan complexes. -/
theorem uncurry_bifibrantEvaluation : MonoidalClosed.uncurry (bifibrantEvaluation C) =
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ◁ bifibrantInclusionNerve C ≫ evalNerve C := by
  exact (MonoidalClosed.uncurry_natural_left (bifibrantInclusionNerve C) (evalMap C)).trans
    (congrArg (_ ◁ bifibrantInclusionNerve C ≫ ·) (MonoidalClosed.uncurry_curry (evalNerve C)))

/-- The full subcategory of functors from the nerve of `C` to spaces that preserve finite
products. -/
abbrev productPreservingSpaceFunctors :
    (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u}).Subcomplex :=
  fullSubcategory _ fun F ↦
    IsFiniteProductPreserving
      (functorSimplicialSetVertexEquiv _ _ (HomotopyCategory.objEquiv F))

variable {C}

section Vertices

omit [HasFiniteProducts C]

private theorem pairing_constant {A : Type*} [EnrichedCategory SSet.{u} A]
    (φ : EnrichedFunctor SSet.{u} A (discreteSimplicialCategory (Cat.of C)))
    (F : KanDiagram C) (G : EnrichedFunctor SSet.{u} A (KanDiagram C)) (hG : ∀ x, G.obj x = F)
    (hG' : G = LeanFormalizations.Quasicategories.EnrichedOver.constant SSet.{u} A F) :
    pairing φ G = EnrichedFunctor.comp SSet.{u} φ (strictKanDiagramEnriched F.obj F.property) := by
  subst hG'
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro f
  change smul (((act F.obj).map _ _).app d ((φ.map x y).app d f))
    (comp (one F.obj d) (φ.obj y)) = _
  exact (congrArg (smul _) (comp_one F.obj d _)).trans (smul_one _)

/-- On vertices the evaluation functor sends a strict diagram of Kan complexes to its nerve. -/
theorem evalMap_vertex (F : KanDiagram C) :
    (evalMap C).app (op ⦋0⦌) ((simplicialNerveVertexEquiv (KanDiagram C)).symm F) =
      (functorSimplicialSetVertexEquiv _ _).symm (strictKanDiagramNerve F.obj F.property) := by
  rw [Equiv.eq_symm_apply, ← strictKanDiagramEnriched_nerve]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨c⟩
  refine pairing_constant (discreteNerveChain c) F _ (fun _ ↦ rfl) ?_
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact CartesianMonoidalCategory.toUnit_unique _ _

/-- Pointwise weakly equivalent strict diagrams of Kan complexes have homotopic nerves. -/
theorem areHomotopic_strictKanDiagramNerve_of_isPointwise {F G : C ⥤ SSet.{u}} (w : F ⟶ G)
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) (hw : IsPointwise w) :
    AreHomotopic (strictKanDiagramNerve F hF) (strictKanDiagramNerve G hG) := by
  let B := discreteSimplicialCategory (Cat.of C)
  let X (H : C ⥤ SSet.{u}) : CovDiagram B := .ofFunctor (act H)
  have key (H : C ⥤ SSet.{u}) (hH : ∀ c, (H.obj c).KanComplex) :
      (X H).classify (nerveToDiscreteSimplicialNerve C) hH = strictKanDiagramNerve H hH := by
    rw [← strictKanDiagramEnriched_nerve]
    refine congrArg (fun k : EnrichedFunctor SSet.{u} B KanCat.{u} ↦
      (SSet.uliftFunctor.{u + 1, u}).map (nerveToDiscreteSimplicialNerve C) ≫
        liftedSimplicialNerveMap k) ?_
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
    refine (Category.comp_id _).trans ?_
    rfl
  have hact (H : C ⥤ SSet.{u}) {x y : C} {d : SimplexCategoryᵒᵖ} (f : x ⟶ y)
      (v : (H.obj x).obj d) : (X H).act (x := (show B from x)) (y := (show B from y)) f v =
        (H.map f).app d v := by
    refine (CovDiagram.act_eq (X H) (x := (show B from x)) (y := (show B from y)) f v).trans ?_
    exact ap_curry ((ρ_ _).hom ≫ H.map f) PUnit.unit v
  let α : X F ⟶ X G := CovDiagram.ofComp (F := X F) (G := X G) (fun x ↦ w.app x)
    (fun x y d f v ↦ (congrArg ((w.app y).app d) (hact F f v)).trans
      ((congr($(w.naturality f).app d v)).trans (hact G f _).symm))
  rw [← key F hF, ← key G hG]
  refine CovDiagram.classify_homotopic _ _ _ α fun x ↦ ?_
  have h : SimplicialPresheafDiagram.component α x = w.app x.unop :=
    CovDiagram.comp_ofComp (F := X F) (G := X G) _ _ x.unop
  rw [h]
  exact hw _

end Vertices

/-- On vertices the evaluation functor sends an object of `A°` to its nerve. -/
theorem bifibrantEvaluation_vertex (D : BifibrantDiagram C) :
    (bifibrantEvaluation C).app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv (BifibrantDiagram C)).symm D) =
      (functorSimplicialSetVertexEquiv _ _).symm
        (strictKanDiagramNerve D.obj.obj D.kanComplex) := by
  refine Eq.trans ?_ (evalMap_vertex ((bifibrantInclusion C).obj D))
  refine congrArg ((evalMap C).app (op ⦋0⦌)) ?_
  apply (simplicialNerveVertexEquiv (KanDiagram C)).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The mapping spaces of `A°` are Kan complexes. -/
instance BifibrantDiagram.kanComplex_eHom (D E : BifibrantDiagram C) :
    (D ⟶[SSet.{u}] E).KanComplex := by
  let := modelCategory (C := C)
  have := D.isCofibrant
  have := E.isFibrant
  exact (isSimplicialModelCategory (C := C)).kanComplex_eHom D.obj E.obj

variable (C) in
/-- The evaluation functor on `A°` is fully faithful. -/
theorem isFullyFaithful_bifibrantEvaluation :
    SimplicialMap.IsFullyFaithful (bifibrantEvaluation C) := by
  apply isFullyFaithful_of_cover
  intro x y
  obtain ⟨D, rfl⟩ := (simplicialNerveVertexEquiv (BifibrantDiagram C)).symm.surjective x
  obtain ⟨E, rfl⟩ := (simplicialNerveVertexEquiv (BifibrantDiagram C)).symm.surjective y
  let f : ULift.{u} Bool → BifibrantDiagram C := fun b ↦ bif b.down then D else E
  let ι : EnrichedFunctor SSet.{u} (family f) (BifibrantDiagram C) := familyInclusion f
  have hK (a b : family f) : (a ⟶[SSet.{u}] b).KanComplex :=
    inferInstanceAs (f a ⟶[SSet.{u}] f b).KanComplex
  let v (b : ULift.{u} Bool) : ((SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialNerveFunctor.obj (family f))) _⦋0⦌ :=
    ULift.up ((coherentNerveVertexEquiv (family f)).symm b)
  let j := liftedSimplicialNerveMap ι
  have hv (b : ULift.{u} Bool) :
      j.app (op ⦋0⦌) (v b) = (simplicialNerveVertexEquiv (BifibrantDiagram C)).symm (f b) := by
    apply (simplicialNerveVertexEquiv (BifibrantDiagram C)).injective
    rw [Equiv.apply_symm_apply]
    have h := coherentNerveVertexEquiv_eval ((coherentNerveVertexEquiv (family f)).symm b)
    exact congrArg f (((coherentNerveVertexEquiv (family f)).apply_symm_apply b).symm.trans h).symm
  have hq : (simplicialNerveFunctor.obj (family f)).Quasicategory := nerveQuasicategory _
  have : ((SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialNerveFunctor.obj (family f))).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 hq
  have : (SimplicialNerve (BifibrantDiagram C)).Quasicategory := SimplicialNerve.quasicategory _
  have hj : SimplicialMap.IsFullyFaithful j := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
    intro a b
    have := isIso_rightMappingSpaceMap_liftedSimplicialNerveMap (F := ι) a b
      (inferInstanceAs (IsIso (𝟙 _)))
    exact hasSimplicialHomotopyInverse_of_isIso _
  refine ⟨_, j, v ⟨true⟩, v ⟨false⟩, hv _, hv _, hj, ?_⟩
  let σ : EnrichedFunctor SSet.{u} (family f) (KanDiagram C) :=
    EnrichedFunctor.comp SSet.{u} ι (bifibrantInclusion C)
  have hσ : j ≫ bifibrantEvaluation C = liftedSimplicialNerveMap σ ≫ evalMap C := by
    rw [bifibrantEvaluation, ← Category.assoc]
    refine congrArg (· ≫ evalMap C) ?_
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _
  rw [hσ]
  refine isFullyFaithful_eval σ (fun a b ↦ ?_) (fun a b ↦ ?_)
  · have : IsIso (σ.map a b) := inferInstanceAs (IsIso (𝟙 _ ≫ 𝟙 _))
    exact MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _
  · exact isDerivedHom_of_isCofibrant (f a).obj (f b).obj (f a).isCofibrant (f b).isFibrant

section Strictification

attribute [local instance] projectiveKanQuillenModelCategory

/-- Every strict diagram of Kan complexes that preserves finite products up to weak equivalence is
homotopic to a fibrant and cofibrant strictly product-preserving diagram. -/
theorem exists_bifibrantDiagram (G : C ⥤ SSet.{u}) (hG : ∀ c, (G.obj c).KanComplex)
    (h : WeaklyPreservesFiniteProducts G) : ∃ D : BifibrantDiagram C,
      AreHomotopic (strictKanDiagramNerve G hG) (strictKanDiagramNerve D.obj.obj D.kanComplex) := by
  let := kanQuillenModelCategory.{u}
  let strict := modelCategory (C := C)
  let : CategoryWithWeakEquivalences (Diagram C) := strict.categoryWithWeakEquivalences
  have : IsFibrant G := (isFibrant_iff_kanComplex G).2 hG
  let Q := CofibrantObject.HoCat.resolutionObj G
  let p : Q ⟶ G := CofibrantObject.HoCat.pResolutionObj G
  have hQ : ∀ c, (Q.obj c).KanComplex := (isFibrant_iff_kanComplex Q).1 inferInstance
  have hp : IsPointwise p := (weakEquivalence_iff_isPointwise p).1 inferInstance
  have hη : WeakEquivalence ((reflectionAdjunction (C := C)).unit.app Q) :=
    unit_weakEquivalence Q ((weaklyPreservesFiniteProducts_iff_of_weakEquivalence p hp).2 h)
  have : IsCofibrant (reflection.obj Q) :=
    (reflection_isQuillenAdjunction (C := C)).isCofibrant_obj Q
  let X := FibrantObject.HoCat.resolutionObj (reflection.obj Q)
  let i : reflection.obj Q ⟶ X := FibrantObject.HoCat.iResolutionObj _
  have hi : IsPointwise i.hom :=
    (weakEquivalences_iff i).1 ((weakEquivalence_iff i).1 inferInstance)
  let D : BifibrantDiagram C :=
    ⟨X, (inferInstance : IsCofibrant X), (inferInstance : IsFibrant X)⟩
  refine ⟨D, (areHomotopic_strictKanDiagramNerve_of_isPointwise p hQ hG hp).symm.trans
    (areHomotopic_strictKanDiagramNerve_of_isPointwise
      ((reflectionAdjunction (C := C)).unit.app Q ≫ i.hom) hQ D.kanComplex fun c ↦ ?_)⟩
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((weakEquivalence_iff_isPointwise _).1 hη c) (hi c)

end Strictification

/-- The coherent nerve of `A°` maps to the functors that preserve finite products. -/
theorem range_bifibrantEvaluation_le :
    Subcomplex.range (bifibrantEvaluation C) ≤ productPreservingSpaceFunctors C := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  obtain ⟨D, rfl⟩ := (simplicialNerveVertexEquiv (BifibrantDiagram C)).symm.surjective x
  rw [bifibrantEvaluation_vertex]
  change IsFiniteProductPreserving (functorSimplicialSetVertexEquiv _ _
    ((functorSimplicialSetVertexEquiv _ _).symm _))
  rw [Equiv.apply_symm_apply, isFiniteProductPreserving_strictKanDiagramNerve_iff]
  have := D.obj.property
  exact weaklyPreservesFiniteProducts_of_preserves D.obj.obj

variable (C) in
/-- The natural map `N(A°) ⟶ P_Σ(N(C)ᵒᵖ)`. -/
@[expose]
def bifibrantComparison : SimplicialNerve (BifibrantDiagram C) ⟶
    (productPreservingSpaceFunctors C : SSet.{u + 1}) :=
  Subcomplex.lift (bifibrantEvaluation C) range_bifibrantEvaluation_le

variable (C) in
/-- Followed by the inclusion of the full subcategory, the comparison map is the evaluation
functor. -/
@[reassoc]
theorem bifibrantComparison_ι : bifibrantComparison C ≫ (productPreservingSpaceFunctors C).ι =
    bifibrantEvaluation C := Subcomplex.lift_ι _ _

variable (C) in
/-- **HTT Corollary 5.5.9.3** (April 9, 2017, printed p. 517, PDF p. 535).
Let `C` be a small category with finite products. Evaluation gives an equivalence from the coherent
nerve of the fibrant and cofibrant strictly product-preserving diagrams on `C` to the ∞-category of
functors from the nerve of `C` to spaces that preserve finite products. -/
theorem categoricalEquivalences_bifibrantComparison :
    categoricalEquivalences (bifibrantComparison C) := by
  have hT := functorSimplicialSet_quasicategory
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u}
  have : (productPreservingSpaceFunctors C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (SimplicialNerve (BifibrantDiagram C)).Quasicategory := SimplicialNerve.quasicategory _
  have hι := isFullyFaithful_fullSubcategory_ι (C := functorSimplicialSet
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u}) fun F ↦
    IsFiniteProductPreserving
      (functorSimplicialSetVertexEquiv _ _ (HomotopyCategory.objEquiv F))
  have hf : SimplicialMap.IsFullyFaithful (bifibrantComparison C) := by
    refine isFullyFaithful_of_comp_isFullyFaithful hι ?_
    exact (bifibrantComparison_ι C).symm ▸ isFullyFaithful_bifibrantEvaluation C
  refine categoricalEquivalences_of_isFullyFaithful hf ⟨fun y ↦ ?_⟩
  let z := HomotopyCategory.objEquiv y
  let F := functorSimplicialSetVertexEquiv _ _ z.val
  have hF : IsFiniteProductPreserving F := (mem_fullSubcategory_obj_zero _ _).1 z.property
  obtain ⟨G, hG, e⟩ := exists_strictKanDiagramNerve_areHomotopic F
  obtain ⟨D, e'⟩ := exists_bifibrantDiagram G hG
    ((isFiniteProductPreserving_strictKanDiagramNerve_iff G hG).1
      ((isFiniteProductPreserving_iff_of_areHomotopic e).1 hF))
  obtain ⟨i⟩ := (e.trans e').symm
  obtain ⟨hι'⟩ := hι.ordinary
  rw [Equiv.symm_apply_apply, ← bifibrantEvaluation_vertex] at i
  let x := (simplicialNerveVertexEquiv (BifibrantDiagram C)).symm D
  exact ⟨HomotopyCategory.mk x, ⟨hι'.preimageIso i⟩⟩

end

end HigherToposTheory.ProductPreservingDiagramModel
