module

public import HigherToposTheory.Chapter1.EnrichedDiagramTensors
public import HigherToposTheory.Chapter1.TensoredEnrichedRepresentable
public import HigherToposTheory.Chapter1.EnrichedTensorConicalLimits
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow
public import HigherToposTheory.Chapter1.EnrichedDiagramModels

/-!
# Enriched arrows and weighted cells

The input of the enriched small object argument behind
[HTT Example A.3.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903),
April 9, 2017, printed p. 885, for a general enriching category `V`.

* `Arrows D`: the arrows of `D`, as enriched functors from the walking arrow with unit hom
  (`WalkingArrow.Obj (𝟙_ V)`), with the enrichment of `D`-valued diagrams. Its hom objects
  are the objects of commutative squares (`squareIsLimit`).
* `arrowFamily`: an enriched natural transformation of `V`-enriched diagrams gives an
  enriched functor to `Arrows D`.
* `EnrichedArrowFactorization`: a factorization of all arrows, functorial in the enriched
  sense, with its two legs enriched natural.
* `squareWeight`, `cellTop`, `cellBottom`: a map `i : A ⟶ B` tensored by the hom object of
  squares from `i` to an arrow `f`, with the universal square on `f`.
* `attached`: the enriched functor on `Arrows D` obtained by attaching all these cells at
  once, as a pushout in the category of enriched functors `Arrows D → D`.

The construction follows the simplicial one of Book #1345 (`SimplicialWeightedCells`,
`SimplicialCellAttachment`), with `V` in place of simplicial sets. A tensored generator is a
cofibration as soon as the weight is cofibrant (`weightedCell_cofibration`), which holds for
every weight when every object of `V` is cofibrant, as for an excellent model category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category Limits MonoidalCategory BraidedCategory
open MorphismProperty HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel.WalkingArrow

universe u v a h w

noncomputable section

namespace HigherToposTheory.EnrichedSmallObject

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- The objects of the walking arrow with unit hom object. -/
abbrev ArrowIndex := Obj.{0} (𝟙_ V)

variable {V} [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

variable (V) in
/-- The arrows of `D`, as enriched functors from the walking arrow, with enriched natural
transformations as morphisms and the enrichment of diagrams. -/
abbrev Arrows (D : Type a) [Category.{h} D] [EnrichedOrdinaryCategory V D] :=
  EnrichedFunctorCategory V (ArrowIndex V) D

variable {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory V D]

/-- The underlying arrow of an enriched arrow. -/
def originalArrow (f : Arrows V D) :
    f.toEnrichedFunctor.obj .source ⟶ f.toEnrichedFunctor.obj .target :=
  (eHomEquiv V).symm (f.toEnrichedFunctor.map .source .target)

/-- An arrow of `D`, as an enriched arrow. -/
def arrowDiagram {X Y : D} (f : X ⟶ Y) : Arrows V D :=
  EnrichedFunctorCategory.of (desc (𝟙_ V) X Y (eHomEquiv V f))

theorem originalArrow_arrowDiagram {X Y : D} (f : X ⟶ Y) :
    originalArrow (arrowDiagram (V := V) f) = f :=
  Equiv.symm_apply_apply _ _

variable [BraidedCategory V]

variable [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V]

variable (V) in
/-- Evaluation at either endpoint of an enriched arrow, with its canonical hom map. -/
def endpoint (j : ArrowIndex V) : EnrichedFunctor V (Arrows V D) D where
  obj f := f.toEnrichedFunctor.obj j
  map f g := diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor j
  map_id f := diagram_eId_π f j
  map_comp f g k := diagram_eComp_π f g k j

omit [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] in
set_option backward.isDefEq.respectTransparency false in
private theorem forwardCondition {f g : Arrows V D} {K : V}
    (p : K ⟶ (f.toEnrichedFunctor.obj .source ⟶[V] g.toEnrichedFunctor.obj .source))
    (q : K ⟶ (f.toEnrichedFunctor.obj .target ⟶[V] g.toEnrichedFunctor.obj .target)) :
    (β_ K (𝟙_ V)).hom ≫
        (f.toEnrichedFunctor.map .source .target ⊗ₘ q) ≫ eComp V _ _ _ =
        (p ⊗ₘ g.toEnrichedFunctor.map .source .target) ≫ eComp V _ _ _ ↔
    p ≫ eHomWhiskerLeft V _ (originalArrow g) =
      q ≫ eHomWhiskerRight V (originalArrow f) _ := by
  have hl :
      (f.toEnrichedFunctor.map .source .target ⊗ₘ q) ≫ eComp V _ _ _ =
        (λ_ K).hom ≫ q ≫ eHomWhiskerRight V (originalArrow f) _ := by
    rw [tensorHom_def'_assoc, eHomWhiskerRight, ← assoc (λ_ K).hom q,
      ← leftUnitor_naturality, assoc, Iso.hom_inv_id_assoc, originalArrow,
      Equiv.apply_symm_apply]
    rfl
  have hr :
      (p ⊗ₘ g.toEnrichedFunctor.map .source .target) ≫ eComp V _ _ _ =
        (ρ_ K).hom ≫ p ≫ eHomWhiskerLeft V _ (originalArrow g) := by
    rw [tensorHom_def_assoc, eHomWhiskerLeft, ← assoc (ρ_ K).hom p,
      ← rightUnitor_naturality, assoc, Iso.hom_inv_id_assoc, originalArrow,
      Equiv.apply_symm_apply]
    rfl
  rw [hl, hr, braiding_tensorUnit_right, assoc, Iso.inv_hom_id_assoc, cancel_epi, eq_comm]

/-- The two projections out of the hom object of enriched arrows form a commutative
square. -/
@[reassoc]
theorem squareCondition (f g : Arrows V D) :
    diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source ≫
        eHomWhiskerLeft V _ (originalArrow g) =
      diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target ≫
        eHomWhiskerRight V (originalArrow f) _ := by
  apply (forwardCondition _ _).mp
  have hn := (diagramEnrichedHomEquiv f.toEnrichedFunctor g.toEnrichedFunctor _
    (𝟙 _)).naturality .source .target
  rw [diagramEnrichedHomEquiv_app, diagramEnrichedHomEquiv_app, id_comp, id_comp] at hn
  change (β_ (diagramEnrichedHom f.toEnrichedFunctor g.toEnrichedFunctor) (𝟙_ V)).hom ≫
      (f.toEnrichedFunctor.map .source .target ⊗ₘ
        diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target) ≫
        eComp V _ _ _ =
    (diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source ⊗ₘ
        g.toEnrichedFunctor.map .source .target) ≫
        eComp V _ _ _ at hn
  exact hn

set_option backward.isDefEq.respectTransparency false in
/-- A pair of generalized elements of the endpoint homs forming a commutative square is a
generalized element of the hom object of enriched arrows. -/
def squareLift {f g : Arrows V D} {K : V}
    (p : K ⟶ (f.toEnrichedFunctor.obj .source ⟶[V] g.toEnrichedFunctor.obj .source))
    (q : K ⟶ (f.toEnrichedFunctor.obj .target ⟶[V] g.toEnrichedFunctor.obj .target))
    (w : p ≫ eHomWhiskerLeft V _ (originalArrow g) =
      q ≫ eHomWhiskerRight V (originalArrow f) _) :
    K ⟶ diagramEnrichedHom f.toEnrichedFunctor g.toEnrichedFunctor :=
  (diagramEnrichedHomEquiv _ _ _).symm {
    app j := match j with
      | .source => p
      | .target => q
    naturality x y := by
      rcases x with (_ | _) <;> rcases y with (_ | _)
      · have hf := f.toEnrichedFunctor.map_id .source
        have hg := g.toEnrichedFunctor.map_id .source
        change (𝟙 (𝟙_ V)) ≫ _ = _ at hf hg
        simp only [id_comp] at hf hg
        change (β_ K (𝟙_ V)).hom ≫
          (f.toEnrichedFunctor.map .source .source ⊗ₘ p) ≫ eComp V _ _ _ =
          (p ⊗ₘ g.toEnrichedFunctor.map .source .source) ≫ eComp V _ _ _
        rw [hf, hg, braiding_tensorUnit_right, assoc, tensorHom_def'_assoc,
          ← leftUnitor_inv_naturality_assoc, e_id_comp, comp_id,
          ← cancel_epi (ρ_ K).inv, Iso.inv_hom_id_assoc,
          tensorHom_def_assoc]
        erw [← rightUnitor_inv_naturality_assoc, e_comp_id, comp_id]
      · exact (forwardCondition p q).mpr w
      · exact (tensorInitial K).hom_ext _ _
      · have hf := f.toEnrichedFunctor.map_id .target
        have hg := g.toEnrichedFunctor.map_id .target
        change (𝟙 (𝟙_ V)) ≫ _ = _ at hf hg
        simp only [id_comp] at hf hg
        change (β_ K (𝟙_ V)).hom ≫
          (f.toEnrichedFunctor.map .target .target ⊗ₘ q) ≫ eComp V _ _ _ =
          (q ⊗ₘ g.toEnrichedFunctor.map .target .target) ≫ eComp V _ _ _
        rw [hf, hg, braiding_tensorUnit_right, assoc, tensorHom_def'_assoc,
          ← leftUnitor_inv_naturality_assoc, e_id_comp, comp_id,
          ← cancel_epi (ρ_ K).inv, Iso.inv_hom_id_assoc,
          tensorHom_def_assoc]
        erw [← rightUnitor_inv_naturality_assoc, e_comp_id, comp_id] }

@[reassoc (attr := simp)]
theorem squareLift_source {f g : Arrows V D} {K : V} (p q) (w) :
    squareLift (f := f) (g := g) (K := K) p q w ≫
      diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source = p :=
  diagramEnrichedHomEquiv_symm_projection _ _

@[reassoc (attr := simp)]
theorem squareLift_target {f g : Arrows V D} {K : V} (p q) (w) :
    squareLift (f := f) (g := g) (K := K) p q w ≫
      diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target = q :=
  diagramEnrichedHomEquiv_symm_projection _ _

/-- The hom object of enriched arrows is the pullback of the two enriched composites, the
object of commutative squares. -/
def squareIsLimit (f g : Arrows V D) :
    IsLimit (PullbackCone.mk
      (diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source)
      (diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target)
      (squareCondition f g)) :=
  PullbackCone.IsLimit.mk (squareCondition f g)
    (fun c ↦ squareLift c.fst c.snd c.condition)
    (fun c ↦ squareLift_source c.fst c.snd c.condition)
    (fun c ↦ squareLift_target c.fst c.snd c.condition)
    (fun c m h₁ h₂ ↦ diagramEnrichedHom_ext fun j ↦ by
      cases j
      · rw [squareLift_source, h₁]
      · rw [squareLift_target, h₂])

section Families

variable {C : Type*} [EnrichedCategory V C] {F G : EnrichedFunctorCategory V C D}

set_option backward.isDefEq.respectTransparency false in
/-- An enriched natural transformation determines an enriched functor to the enriched
arrows. -/
def arrowFamily (α : F ⟶ G) : EnrichedFunctor V C (Arrows V D) where
  obj x := arrowDiagram (component α x)
  map x y := squareLift (F.toEnrichedFunctor.map x y) (G.toEnrichedFunctor.map x y) (by
    rw [originalArrow_arrowDiagram, originalArrow_arrowDiagram]
    exact component_naturality α x y)
  map_id x := by
    apply diagramEnrichedHom_ext
    intro j
    cases j
    · rw [assoc, squareLift_source, diagram_eId_π]
      exact F.toEnrichedFunctor.map_id x
    · rw [assoc, squareLift_target, diagram_eId_π]
      exact G.toEnrichedFunctor.map_id x
  map_comp x y z := by
    apply diagramEnrichedHom_ext
    intro j
    cases j
    · rw [assoc, squareLift_source, assoc, diagram_eComp_π,
        tensorHom_comp_tensorHom_assoc, squareLift_source, squareLift_source]
      exact F.toEnrichedFunctor.map_comp x y z
    · rw [assoc, squareLift_target, assoc, diagram_eComp_π,
        tensorHom_comp_tensorHom_assoc, squareLift_target, squareLift_target]
      exact G.toEnrichedFunctor.map_comp x y z

@[reassoc (attr := simp)]
theorem arrowFamily_map_source (α : F ⟶ G) (x y : C) :
    (arrowFamily α).map x y ≫ diagramEnrichedHomProjection
        ((arrowFamily α).obj x).toEnrichedFunctor ((arrowFamily α).obj y).toEnrichedFunctor
        .source =
      F.toEnrichedFunctor.map x y := by
  unfold arrowFamily
  erw [squareLift_source]
  rw [originalArrow_arrowDiagram, originalArrow_arrowDiagram]
  exact component_naturality α x y

@[reassoc (attr := simp)]
theorem arrowFamily_map_target (α : F ⟶ G) (x y : C) :
    (arrowFamily α).map x y ≫ diagramEnrichedHomProjection
        ((arrowFamily α).obj x).toEnrichedFunctor ((arrowFamily α).obj y).toEnrichedFunctor
        .target =
      G.toEnrichedFunctor.map x y := by
  unfold arrowFamily
  erw [squareLift_target]
  rw [originalArrow_arrowDiagram, originalArrow_arrowDiagram]
  exact component_naturality α x y

end Families

variable (V D) in
/-- A factorization of the arrows of `D` with legs in `P` and `Q`, functorial in the enriched
sense: the middle object is an enriched functor on `Arrows D` and both legs are enriched
natural. -/
structure EnrichedArrowFactorization (P Q : MorphismProperty D) where
  middle : EnrichedFunctor V (Arrows V D) D
  left (f : Arrows V D) : f.toEnrichedFunctor.obj .source ⟶ middle.obj f
  right (f : Arrows V D) : middle.obj f ⟶ f.toEnrichedFunctor.obj .target
  factors (f : Arrows V D) : left f ≫ right f = originalArrow f
  left_mem (f : Arrows V D) : P (left f)
  right_mem (f : Arrows V D) : Q (right f)
  left_natural (f g : Arrows V D) :
    diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source ≫
        eHomWhiskerLeft V _ (left g) =
      middle.map f g ≫ eHomWhiskerRight V (left f) _
  right_natural (f g : Arrows V D) :
    middle.map f g ≫ eHomWhiskerLeft V _ (right g) =
      diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target ≫
        eHomWhiskerRight V (right f) _

/-! ### Weighted cells -/

section Cells

/-- The weight of a cell: the hom object of squares from `i` to `f`. -/
abbrev squareWeight {A B : D} (i : A ⟶ B) (f : Arrows V D) : V :=
  diagramEnrichedHom (arrowDiagram (V := V) i).toEnrichedFunctor f.toEnrichedFunctor

variable (T : EnrichedTensors V D)

/-- The universal top edge of the tensored square. -/
def cellTop {A B : D} (i : A ⟶ B) (f : Arrows V D) :
    T.tensor A (squareWeight i f) ⟶ f.toEnrichedFunctor.obj .source :=
  (T.homEquiv A _ _).symm (diagramEnrichedHomProjection (arrowDiagram i).toEnrichedFunctor
      f.toEnrichedFunctor .source)

/-- The universal bottom edge of the tensored square. -/
def cellBottom {A B : D} (i : A ⟶ B) (f : Arrows V D) :
    T.tensor B (squareWeight i f) ⟶ f.toEnrichedFunctor.obj .target :=
  (T.homEquiv B _ _).symm (diagramEnrichedHomProjection (arrowDiagram i).toEnrichedFunctor
      f.toEnrichedFunctor .target)

set_option backward.isDefEq.respectTransparency false in
/-- The tensored universal square commutes. -/
theorem weightedCellSquare {A B : D} (i : A ⟶ B) (f : Arrows V D) :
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

/-- A global element of a weight gives the inclusion of the coefficient into the tensor. -/
def tensorVertex (A : D) {K : V} (z : 𝟙_ V ⟶ K) : A ⟶ T.tensor A K :=
  (eHomEquiv V).symm (z ≫ T.unit A K)

omit [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem equiv_comp_right {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V f ≫ eHomWhiskerLeft V X g := by
  rw [eHomEquiv_comp, tensorHom_def_assoc, unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc, eHomWhiskerLeft]

omit [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem equiv_comp_left {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f Z := by
  rw [eHomEquiv_comp, tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc,
    eHomWhiskerRight]

omit [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
@[reassoc]
theorem tensorVertex_comp {A B : D} {K : V} (z : 𝟙_ V ⟶ K) (b : T.tensor A K ⟶ B) :
    eHomEquiv V (tensorVertex T A z ≫ b) = z ≫ T.homEquiv A K B b := by
  rw [equiv_comp_right, tensorVertex, Equiv.apply_symm_apply, assoc, T.homEquiv_apply]

omit [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
@[reassoc]
theorem tensorVertex_coefficientMap {A B : D} {K : V} (z : 𝟙_ V ⟶ K) (i : A ⟶ B) :
    tensorVertex T A z ≫ T.coefficientMap i K = i ≫ tensorVertex T B z := by
  apply (eHomEquiv V).injective
  rw [tensorVertex_comp, equiv_comp_left, tensorVertex, Equiv.apply_symm_apply, assoc,
    T.homEquiv_apply, T.unit_coefficientMap]

set_option backward.isDefEq.respectTransparency false in
/-- Every ordinary commutative square from `i` to `f` is a global element of the weight, whose
tensor inclusions recover the two edges of the square. -/
theorem exists_vertex_of_square {A B : D} {i : A ⟶ B} {f : Arrows V D}
    {t : A ⟶ f.toEnrichedFunctor.obj .source} {b : B ⟶ f.toEnrichedFunctor.obj .target}
    (sq : CommSq t i (originalArrow f) b) :
    ∃ z : 𝟙_ V ⟶ squareWeight i f,
      tensorVertex T A z ≫ cellTop T i f = t ∧ tensorVertex T B z ≫ cellBottom T i f = b := by
  have w : eHomEquiv V t ≫ eHomWhiskerLeft V A (originalArrow f) =
      eHomEquiv V b ≫ eHomWhiskerRight V (originalArrow (arrowDiagram (V := V) i)) _ := by
    rw [originalArrow_arrowDiagram, ← equiv_comp_right, ← equiv_comp_left, sq.w]
    rfl
  refine ⟨squareLift (eHomEquiv V t) (eHomEquiv V b) w, ?_, ?_⟩
  · apply (eHomEquiv V).injective
    rw [tensorVertex_comp, cellTop, Equiv.apply_symm_apply, squareLift_source]
    rfl
  · apply (eHomEquiv V).injective
    rw [tensorVertex_comp, cellBottom, Equiv.apply_symm_apply, squareLift_target]
    rfl

/-- A cofibration tensored by a cofibrant weight is a cofibration, and it is trivial if the
cofibration is, for a model-compatible tensor. -/
theorem weightedCell_cofibration [ModelCategory V] [ModelCategory D] (hT : T.IsModelCompatible)
    {A B : D} (i : A ⟶ B) (f : Arrows V D) [IsCofibrant (squareWeight i f)]
    (hi : cofibrations D i) :
    cofibrations D (T.coefficientMap i (squareWeight i f)) ∧
      (weakEquivalences D i → weakEquivalences D (T.coefficientMap i (squareWeight i f))) :=
  T.tensorCoefficient_model hT _ i hi

/-- The tensored generators, as a map of enriched functors on `Arrows D`. -/
def weightedCoefficient {A B : D} (i : A ⟶ B) :
    of (T.tensorRepresentable (arrowDiagram (V := V) i) A) ⟶
      of (T.tensorRepresentable (arrowDiagram (V := V) i) B) :=
  homOfOrdinaryComponents (fun f ↦ T.coefficientMap i (squareWeight i f))
    (T.tensorRepresentable_coefficient_naturality (arrowDiagram i) i)

/-- The universal top edges form an enriched natural transformation. -/
def weightedTop {A B : D} (i : A ⟶ B) :
    of (T.tensorRepresentable (arrowDiagram (V := V) i) A) ⟶ of (endpoint V .source) :=
  homOfOrdinaryComponents (cellTop T i)
    (T.tensorRepresentable_evaluation_naturality (arrowDiagram i) (endpoint V .source))

/-- The universal bottom edges form an enriched natural transformation. -/
def weightedBottom {A B : D} (i : A ⟶ B) :
    of (T.tensorRepresentable (arrowDiagram (V := V) i) B) ⟶ of (endpoint V .target) :=
  homOfOrdinaryComponents (cellBottom T i)
    (T.tensorRepresentable_evaluation_naturality (arrowDiagram i) (endpoint V .target))

variable (V D) in
/-- The universal arrow, an enriched natural transformation between the two endpoint
functors. -/
def universalArrow : of (endpoint (D := D) V .source) ⟶ of (endpoint V .target) :=
  homOfOrdinaryComponents originalArrow squareCondition

set_option backward.isDefEq.respectTransparency false in
/-- The tensored universal square commutes in the category of enriched functors. -/
theorem weightedUniversalSquare {A B : D} (i : A ⟶ B) :
    CommSq (weightedTop T i) (weightedCoefficient T i) (universalArrow V D)
      (weightedBottom T i) := by
  constructor
  apply ordinaryComponent_ext
  intro f
  rw [component_comp, component_comp]
  unfold weightedTop weightedCoefficient weightedBottom universalArrow
  erw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents,
    component_homOfOrdinaryComponents, component_homOfOrdinaryComponents]
  exact (weightedCellSquare T i f).w

end Cells

/-! ### Attaching a family of cells -/

variable (V D) in
/-- The enriched functors on `Arrows D` with values in `D`. -/
abbrev ArrowFamilies := EnrichedFunctorCategory V (Arrows V D) D

variable (V D) in
/-- The source functor. -/
abbrev sourceFamily : ArrowFamilies V D := of (endpoint V .source)

variable (V D) in
/-- The target functor. -/
abbrev targetFamily : ArrowFamilies V D := of (endpoint V .target)

section Attachment

variable (T : EnrichedTensors V D)
  {ι : Type w} {A B : ι → D} (i : ∀ j, A j ⟶ B j)
  [HasCoproducts.{w} (ArrowFamilies V D)]

/-- The domain of the `j`-th tensored cell. -/
abbrev cellSourceFamily (j : ι) : ArrowFamilies V D :=
  of (T.tensorRepresentable (arrowDiagram (V := V) (i j)) (A j))

/-- The codomain of the `j`-th tensored cell. -/
abbrev cellTargetFamily (j : ι) : ArrowFamilies V D :=
  of (T.tensorRepresentable (arrowDiagram (V := V) (i j)) (B j))

/-- The top edges of all cells. -/
abbrev attachTop : ∐ cellSourceFamily T i ⟶ sourceFamily V D :=
  Sigma.desc fun j ↦ weightedTop T (i j)

/-- The bottom edges of all cells. -/
abbrev attachBottom : ∐ cellTargetFamily T i ⟶ targetFamily V D :=
  Sigma.desc fun j ↦ weightedBottom T (i j)

/-- The coproduct of all tensored cells. -/
abbrev attachCoefficient : ∐ cellSourceFamily T i ⟶ ∐ cellTargetFamily T i :=
  Limits.Sigma.map fun j ↦ weightedCoefficient T (i j)

theorem attach_commutes :
    attachTop T i ≫ universalArrow V D = attachCoefficient T i ≫ attachBottom T i := by
  apply Sigma.hom_ext
  intro j
  simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
  exact (weightedUniversalSquare T (i j)).w

variable [HasPushouts (ArrowFamilies V D)]

/-- The enriched functor obtained by attaching all the tensored cells at once. -/
abbrev attached : ArrowFamilies V D := pushout (attachTop T i) (attachCoefficient T i)

/-- The enriched natural inclusion of the sources. -/
abbrev attachLeft : sourceFamily V D ⟶ attached T i := pushout.inl _ _

/-- The enriched natural map to the targets. -/
def attachRight : attached T i ⟶ targetFamily V D :=
  pushout.desc (universalArrow V D) (attachBottom T i) (attach_commutes T i)

@[reassoc (attr := simp)]
theorem attachLeft_right : attachLeft T i ≫ attachRight T i = universalArrow V D :=
  pushout.inl_desc _ _ _

/-- The inclusion of one tensored cell. -/
abbrev attachCell (j : ι) : cellTargetFamily T i j ⟶ attached T i :=
  Sigma.ι _ j ≫ pushout.inr _ _

@[reassoc (attr := simp)]
theorem attachCell_right (j : ι) :
    attachCell T i j ≫ attachRight T i = weightedBottom T (i j) := by
  simp [attachRight]

@[reassoc]
theorem coefficient_attachCell (j : ι) :
    weightedCoefficient T (i j) ≫ attachCell T i j = weightedTop T (i j) ≫ attachLeft T i := by
  change weightedCoefficient T (i j) ≫ Sigma.ι (cellTargetFamily T i) j ≫
      pushout.inr (attachTop T i) (attachCoefficient T i) = _
  rw [← Sigma.ι_map_assoc (fun k ↦ weightedCoefficient T (i k)) j,
    ← pushout.condition, Sigma.ι_comp_desc_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluated at an arrow, the attachment is the pushout of the coproduct of tensored
cells. -/
theorem evaluation_isPushout (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f)] :
    IsPushout (component (attachTop T i) f) (component (attachCoefficient T i) f)
      (component (attachLeft T i) f)
      (component (pushout.inr (attachTop T i) (attachCoefficient T i)) f) :=
  (IsPushout.of_hasPushout (attachTop T i) (attachCoefficient T i)).map (evaluation f)

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated inclusion lies in any class stable under coproducts and cobase change which
contains the tensored cells. -/
theorem attachLeft_mem (P : MorphismProperty D) [P.IsStableUnderCobaseChange]
    [P.IsStableUnderCoproductsOfShape ι] (f : Arrows V D)
    [PreservesColimitsOfShape WalkingSpan (evaluation (V := V) (A := D) f)]
    [PreservesColimitsOfShape (Discrete ι) (evaluation (V := V) (A := D) f)]
    (hi : ∀ j, P (T.coefficientMap (i j) (squareWeight (i j) f))) :
    P (component (attachLeft T i) f) := by
  apply P.of_isPushout (evaluation_isPushout T i f)
  let E : ArrowFamilies V D ⥤ D := evaluation f
  let S := Discrete.functor (cellSourceFamily T i)
  let U := Discrete.functor (cellTargetFamily T i)
  let m : S ⟶ U := Discrete.natTrans fun j ↦ weightedCoefficient T (i j.as)
  apply (isStableUnderColimitsOfShape_iff_colimitsOfShape_le P (Discrete ι)).1 inferInstance
  apply colimitsOfShape.mk' (S ⋙ E) (U ⋙ E)
    (E.mapCocone (colimit.cocone S)) (E.mapCocone (colimit.cocone U))
    (isColimitOfPreserves E (colimit.isColimit S)) (isColimitOfPreserves E (colimit.isColimit U))
    (Functor.whiskerRight m E)
  · rintro ⟨j⟩
    change P (component (weightedCoefficient T (i j)) f)
    simpa only [weightedCoefficient, component_homOfOrdinaryComponents] using hi j
  · rintro ⟨j⟩
    change E.map (Sigma.ι (cellSourceFamily T i) j) ≫ E.map (attachCoefficient T i) =
      E.map (weightedCoefficient T (i j)) ≫ E.map (Sigma.ι (cellTargetFamily T i) j)
    rw [← E.map_comp, ← E.map_comp]
    apply congrArg E.map
    exact Sigma.ι_map _ j

set_option backward.isDefEq.respectTransparency false in
/-- A commutative square from a generator to an arrow extends over the attachment. -/
theorem attach_lifts (j : ι) {f : Arrows V D}
    {t : A j ⟶ f.toEnrichedFunctor.obj .source}
    {b : B j ⟶ f.toEnrichedFunctor.obj .target}
    (sq : CommSq t (i j) (originalArrow f) b) :
    ∃ l : B j ⟶ (attached T i).toEnrichedFunctor.obj f,
      i j ≫ l = t ≫ component (attachLeft T i) f ∧ l ≫ component (attachRight T i) f = b := by
  obtain ⟨z, ht, hb⟩ := exists_vertex_of_square T sq
  refine ⟨tensorVertex T (B j) z ≫ component (attachCell T i j) f, ?_, ?_⟩
  · have h := congrArg (fun m ↦ component m f) (coefficient_attachCell T i j)
    simp only [component_comp, weightedTop, weightedCoefficient,
      component_homOfOrdinaryComponents] at h
    simp only [attachCell, component_comp]
    rw [← assoc, ← tensorVertex_coefficientMap, assoc, h, ← assoc, ht]
  · have h := congrArg (fun m ↦ component m f) (attachCell_right T i j)
    simp only [component_comp, weightedBottom, component_homOfOrdinaryComponents] at h
    simp only [attachCell, component_comp]
    rw [assoc, h, hb]

end Attachment

end HigherToposTheory.EnrichedSmallObject
