module

public import HigherToposTheory.Chapter4.SimplicialArrowFactorization
public import HigherToposTheory.Chapter1.TensoredEnrichedRepresentable

/-! A generator can be tensored by the actual simplicial set of its
commutative squares against the input arrow. -/

@[expose] public section

open CategoryTheory CategoryTheory.Category Limits MorphismProperty HomotopicalAlgebra MonoidalCategory BraidedCategory
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory

universe s a h

noncomputable section

namespace HigherToposTheory.SimplicialArrowFactorization

variable {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D]

/-- The weight is the canonical simplicial hom from the generator to the input arrow. -/
abbrev squareWeight {A B : D} (i : A ⟶ B) (f : Arrows D) : SSet.{s} :=
  diagramEnrichedHom (arrowDiagram i).toEnrichedFunctor f.toEnrichedFunctor

/-- The universal top edge of the tensor square. -/
def cellTop (T : EnrichedTensors SSet.{s} D) {A B : D} (i : A ⟶ B) (f : Arrows D) :
    T.tensor A (squareWeight i f) ⟶ f.toEnrichedFunctor.obj .source :=
  (T.homEquiv A _ _).symm (diagramEnrichedHomProjection (arrowDiagram i).toEnrichedFunctor
      f.toEnrichedFunctor .source)

/-- The universal bottom edge of the tensor square. -/
def cellBottom (T : EnrichedTensors SSet.{s} D) {A B : D} (i : A ⟶ B) (f : Arrows D) :
    T.tensor B (squareWeight i f) ⟶ f.toEnrichedFunctor.obj .target :=
  (T.homEquiv B _ _).symm (diagramEnrichedHomProjection (arrowDiagram i).toEnrichedFunctor
      f.toEnrichedFunctor .target)

set_option backward.isDefEq.respectTransparency false in
/-- Tensor the two boundaries of the universal simplicial square. -/
theorem weightedCellSquare (T : EnrichedTensors SSet.{s} D)
    {A B : D} (i : A ⟶ B) (f : Arrows D) :
    CommSq (cellTop T i f) (T.coefficientMap i (squareWeight i f))
      (originalArrow f) (cellBottom T i f) := by
  constructor
  apply (T.homEquiv A (squareWeight i f) _).injective
  simp only [T.homEquiv_apply, eHomWhiskerLeft_comp,
    T.unit_coefficientMap_assoc, ← eHom_whisker_exchange]
  simp only [← Category.assoc, ← T.homEquiv_apply]
  unfold cellTop cellBottom
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h := squareCondition (arrowDiagram i) f
  rwa [originalArrow_arrowDiagram] at h

/-- A vertex of a tensor parameter gives the inclusion of the coefficient. -/
def tensorVertex (T : EnrichedTensors SSet.{s} D) (A : D) {K : SSet.{s}}
    (v : 𝟙_ SSet.{s} ⟶ K) : A ⟶ T.tensor A K :=
  (eHomEquiv SSet.{s}).symm (v ≫ T.unit A K)

private theorem equiv_comp_right {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{s} (f ≫ g) =
      eHomEquiv SSet.{s} f ≫ eHomWhiskerLeft SSet.{s} X g := by
  rw [eHomEquiv_comp, tensorHom_def_assoc, unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc, eHomWhiskerLeft]

private theorem equiv_comp_left {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{s} (f ≫ g) =
      eHomEquiv SSet.{s} g ≫ eHomWhiskerRight SSet.{s} f Z := by
  rw [eHomEquiv_comp, tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc,
    eHomWhiskerRight]

@[reassoc]
theorem tensorVertex_comp (T : EnrichedTensors SSet.{s} D) {A B : D} {K : SSet.{s}}
    (v : 𝟙_ SSet.{s} ⟶ K) (b : T.tensor A K ⟶ B) :
    eHomEquiv SSet.{s} (tensorVertex T A v ≫ b) = v ≫ T.homEquiv A K B b := by
  rw [equiv_comp_right, tensorVertex, Equiv.apply_symm_apply, assoc, T.homEquiv_apply]

@[reassoc]
theorem tensorVertex_coefficientMap (T : EnrichedTensors SSet.{s} D) {A B : D}
    {K : SSet.{s}} (v : 𝟙_ SSet.{s} ⟶ K) (i : A ⟶ B) :
    tensorVertex T A v ≫ T.coefficientMap i K = i ≫ tensorVertex T B v := by
  apply (eHomEquiv SSet.{s}).injective
  rw [tensorVertex_comp, equiv_comp_left, tensorVertex, Equiv.apply_symm_apply, assoc,
    T.homEquiv_apply, T.unit_coefficientMap]

set_option backward.isDefEq.respectTransparency false in
/-- Every ordinary lifting square is a vertex of the original simplicial weight.
Its tensor inclusions recover the two ordinary edges. -/
theorem exists_vertex_of_square (T : EnrichedTensors SSet.{s} D) {A B : D}
    {i : A ⟶ B} {f : Arrows D}
    {u : A ⟶ f.toEnrichedFunctor.obj .source} {v : B ⟶ f.toEnrichedFunctor.obj .target}
    (sq : CommSq u i (originalArrow f) v) :
    ∃ z : 𝟙_ SSet.{s} ⟶ squareWeight i f,
      tensorVertex T A z ≫ cellTop T i f = u ∧ tensorVertex T B z ≫ cellBottom T i f = v := by
  have w : eHomEquiv SSet.{s} u ≫ eHomWhiskerLeft SSet.{s} A (originalArrow f) =
      eHomEquiv SSet.{s} v ≫ eHomWhiskerRight SSet.{s} (originalArrow (arrowDiagram i)) _ := by
    rw [originalArrow_arrowDiagram, ← equiv_comp_right, ← equiv_comp_left, sq.w]
    rfl
  refine ⟨squareLift (eHomEquiv SSet.{s} u) (eHomEquiv SSet.{s} v) w, ?_, ?_⟩
  · apply (eHomEquiv SSet.{s}).injective
    rw [tensorVertex_comp, cellTop, Equiv.apply_symm_apply, squareLift_source]
    rfl
  · apply (eHomEquiv SSet.{s}).injective
    rw [tensorVertex_comp, cellBottom, Equiv.apply_symm_apply, squareLift_target]
    rfl

attribute [local instance] kanQuillenModelCategory

/-- The weighted generating map retains the required left class. -/
theorem weightedCell_cofibration [ModelCategory D] (T : EnrichedTensors SSet.{s} D)
    (hT : T.IsModelCompatible) {A B : D} (i : A ⟶ B) (f : Arrows D)
    (hi : cofibrations D i) :
    cofibrations D (T.coefficientMap i (squareWeight i f)) ∧
      (weakEquivalences D i → weakEquivalences D (T.coefficientMap i (squareWeight i f))) := by
  let K := squareWeight i f
  let (Z : D) : (T.tensorBifunctor.obj Z).IsLeftAdjoint :=
    (T.tensorParameterAdjunction Z).isLeftAdjoint
  let j := initial.to K
  let P := Functor.PushoutObjObj.ofIsInitialRight T.tensorBifunctor i j initialIsInitial
  let : Cofibration j := (SSet.modelCategoryQuillen.cofibration_iff j).2 (by infer_instance)
  have h := hT i j P hi (mem_cofibrations j)
  exact ⟨h.1, fun hw ↦ h.2 (Or.inl hw)⟩

/-- The map of enriched functors induced by a weighted generating map. -/
def weightedCoefficient (T : EnrichedTensors SSet.{s} D) {A B : D} (i : A ⟶ B) :
    of (T.tensorRepresentable (arrowDiagram i) A) ⟶
      of (T.tensorRepresentable (arrowDiagram i) B) :=
  homOfOrdinaryComponents (fun f ↦ T.coefficientMap i (squareWeight i f))
    (T.tensorRepresentable_coefficient_naturality (arrowDiagram i) i)

/-- The universal top edges form an enriched natural transformation. -/
def weightedTop (T : EnrichedTensors SSet.{s} D) {A B : D} (i : A ⟶ B) :
    of (T.tensorRepresentable (arrowDiagram i) A) ⟶ of (endpoint .source) :=
  homOfOrdinaryComponents (cellTop T i)
    (T.tensorRepresentable_evaluation_naturality (arrowDiagram i) (endpoint .source))

/-- The universal bottom edges form an enriched natural transformation. -/
def weightedBottom (T : EnrichedTensors SSet.{s} D) {A B : D} (i : A ⟶ B) :
    of (T.tensorRepresentable (arrowDiagram i) B) ⟶ of (endpoint .target) :=
  homOfOrdinaryComponents (cellBottom T i)
    (T.tensorRepresentable_evaluation_naturality (arrowDiagram i) (endpoint .target))

/-- The universal arrow is enriched natural between the two endpoint functors. -/
def universalArrow : of (endpoint (D := D) .source) ⟶ of (endpoint .target) :=
  homOfOrdinaryComponents originalArrow squareCondition

set_option backward.isDefEq.respectTransparency false in
/-- The tensor square commutes in the category of enriched functors. -/
theorem weightedUniversalSquare (T : EnrichedTensors SSet.{s} D) {A B : D} (i : A ⟶ B) :
    CommSq (weightedTop T i) (weightedCoefficient T i) universalArrow (weightedBottom T i) := by
  constructor
  apply ordinaryComponent_ext
  intro f
  rw [component_comp, component_comp]
  unfold weightedTop weightedCoefficient weightedBottom universalArrow
  erw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents,
    component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
  exact (weightedCellSquare T i f).w

end HigherToposTheory.SimplicialArrowFactorization
