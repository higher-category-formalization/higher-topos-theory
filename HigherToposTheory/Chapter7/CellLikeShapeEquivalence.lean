module

public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.CellLikeSheafMaps
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.InverseImageSheaves

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LeftAdjointSpaces
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import Mathlib.CategoryTheory.Adjunction.Unique
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# Cell-like geometric morphisms induce equivalences of shapes

This module formalizes the general-∞-topos half of
[HTT Remark 7.3.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=799)
(April 9, 2017, printed p. 781, PDF p. 799), together with the shape functor and induced shape
comparison transformation of
[HTT Definition 7.1.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732),
[HTT Remark 7.1.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732), and
[HTT Definition 7.1.6.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733).

For an arbitrary ∞-topos `X` in `SSet.{u + 1}` equipped with a geometric morphism
`q : GeometricMorphism.{u, u + 1} X spaces.{u}`:

* `shape q`: the endofunctor `q^* ≫ q_* : spaces.{u} ⟶ spaces.{u}` (HTT Definition 7.1.6.3),
  proved left exact (`isLeftExact_shape`) and well-defined up to homotopy
  (`areHomotopic_shape_of_areHomotopic`).
* `HasTrivialShape q`: `AreHomotopic (shape q) (𝟙 spaces.{u})` (HTT Definition 7.1.6.11),
  equivalent to full faithfulness of `q.inverseImage`
  (`hasTrivialShape_iff_isFullyFaithful_inverseImage`).
* `shapeComparison p q η` and `shapeComparisonEdge p q η`: for a geometric morphism `p : X ⟶ Y`,
  `q : Y ⟶ spaces`, and a unit transformation `η : 𝟙 Y ⟶ p^* ≫ p_*`, the whiskered natural
  transformation `q^* ≫ q_* ⟶ (p ≫ q)^* ≫ (p ≫ q)_*` in `Fun(𝒮, 𝒮)` whose opposite is the
  induced map of shapes `Sh(X) ⟶ Sh(Y)` in `Fun(𝒮, 𝒮)ᵒᵖ` (HTT Remark 7.1.6.5).
* `IsShapeEquivalence p q`: the induced shape comparison is an equivalence in `Fun(𝒮, 𝒮)`,
  shown independent of the choice of unit transformation `η`
  (`isShapeEquivalence_iff_forall_isUnit`).
* **HTT Remark 7.3.6.3**: whenever a geometric morphism `p : X ⟶ Y` between arbitrary ∞-topoi has
  fully faithful inverse image `p^*` (in particular, whenever `p` is cell-like; properness is not
  used), every unit transformation `η : 𝟙 Y ⟶ p^* ≫ p_*` is an equivalence in `Fun(Y, Y)`
  (`isEquivalenceCylinder_unit_of_isFullyFaithful_inverseImage`,
  `areHomotopic_unit_id_of_isFullyFaithful_inverseImage`), the induced shape comparison
  `shapeComparison p q η` is an equivalence in `Fun(𝒮, 𝒮)` and its opposite is an equivalence in
  `Fun(𝒮, 𝒮)ᵒᵖ` (`isEquivalenceCylinder_shapeComparison_of_isFullyFaithful_inverseImage`,
  `isIso_homMk_shapeComparisonEdge_of_isFullyFaithful_inverseImage`,
  `isIso_homMk_shapeComparisonEdge_op_of_isFullyFaithful_inverseImage`,
  `isShapeEquivalence_of_isFullyFaithful_inverseImage`), the shapes of `X` and `Y` are homotopic
  (`areHomotopic_shape_comp_of_isFullyFaithful_inverseImage`,
  `areHomotopic_shape_of_isFullyFaithful_inverseImage`), and triviality of shape is preserved in
  both directions (`hasTrivialShape_comp_iff_of_isFullyFaithful_inverseImage`,
  `hasTrivialShape_iff_of_isFullyFaithful_inverseImage`).
* Compatibility with `CellLikeSheafMaps` for topological-space geometric morphisms
  (`sheafGlobalSectionsGeometricMorphism`,
  `hasTrivialShape_sheafGlobalSectionsGeometricMorphism_iff`,
  `isShapeEquivalence_sheafGeometricMorphism_of_isFullyFaithful`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open CartesianMonoidalCategory (lift)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
  (IsEquivalenceCylinder isEquivalenceCylinder_iff)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace CellLikeShapeEquivalence

noncomputable section

private theorem isIso_homMk_mk'_iff {D : SSet.{u + 1}} {x y : D _⦋0⦌} (e : D.Edge x y) :
    IsIso (homMk (Edge.mk' e.edge)) ↔ IsIso (homMk e) := by
  have h (s : D _⦋1⦌) {a b : D _⦋0⦌} (ha : D.δ 1 s = a) (hb : D.δ 0 s = b) :
      IsIso (homMk (Edge.mk' s)) ↔ IsIso (homMk (Edge.mk s ha hb)) := by
    subst a
    subst b
    rfl
  exact (h e.edge e.src_eq e.tgt_eq).trans
    (Iff.of_eq (congrArg (fun q ↦ IsIso (homMk q))
      (Edge.ext rfl : Edge.mk e.edge e.src_eq e.tgt_eq = e)))

/-- The identity morphism on `spaces.{u}` is left exact. -/
theorem isLeftExact_idSpaces : IsLeftExact (𝟙 spaces.{u}) := by
  have : spaces.{u}.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op (𝟙 spaces.{u}) _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map (𝟙 spaces.{u})))

/-! ### Shape of an ∞-topos (HTT Definitions 7.1.6.3 and 7.1.6.11) -/

section Shape

variable {X : SSet.{u + 1}}

/-- **Shape of an ∞-topos (HTT Definition 7.1.6.3).** Associated to a geometric morphism
`q_* : X ⟶ 𝒮` with inverse image `q^* : 𝒮 ⟶ X`, the shape functor is the composite
`q_* ∘ q^* : 𝒮 ⟶ 𝒮` (written diagrammatically as `q.inverseImage ≫ q.pushforward`). -/
@[expose] def shape (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    spaces.{u} ⟶ spaces.{u} :=
  q.inverseImage ≫ q.pushforward

/-- The shape functor `q_* ∘ q^* : 𝒮 ⟶ 𝒮` of an ∞-topos is left exact (HTT Definition 7.1.6.3). -/
theorem isLeftExact_shape (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsLeftExact (shape q) :=
  q.leftExact.comp (q.adjunction.isLeftExact_right q.sourceTopos.admitsFiniteColimits_op)

/-- **Well-definedness of the shape up to homotopy (HTT Remark 7.1.6.6).** Two geometric morphisms
`q₁, q₂ : X ⟶ 𝒮` with homotopic direct images define homotopic shape functors. -/
theorem areHomotopic_shape_of_areHomotopic
    {q₁ q₂ : GeometricMorphism.{u, u + 1} X spaces.{u}}
    (h : AreHomotopic q₁.pushforward q₂.pushforward) :
    AreHomotopic (shape q₁) (shape q₂) := by
  have hL : AreHomotopic q₁.inverseImage q₂.inverseImage :=
    (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage q₁ q₂).1 h
  exact (hL.comp_right q₁.pushforward).trans (h.comp_left q₂.inverseImage)

/-- The identity geometric morphism on the ∞-topos of spaces `𝒮`. -/
@[expose] def idSpacesGeometricMorphism :
    GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u} where
  sourceTopos := isInfinityTopos_spaces
  targetTopos := isInfinityTopos_spaces
  pushforward := 𝟙 spaces.{u}
  inverseImage := 𝟙 spaces.{u}
  adjunction := isQuasicategoryLeftAdjoint_of_areHomotopic_id
    (by rw [Category.id_comp]; exact .refl _)
    (by rw [Category.id_comp]; exact .refl _)
  leftExact := isLeftExact_idSpaces

@[simp]
theorem idSpacesGeometricMorphism_pushforward :
    idSpacesGeometricMorphism.{u}.pushforward = 𝟙 spaces.{u} := rfl

@[simp]
theorem idSpacesGeometricMorphism_inverseImage :
    idSpacesGeometricMorphism.{u}.inverseImage = 𝟙 spaces.{u} := rfl

@[simp]
theorem shape_idSpacesGeometricMorphism :
    shape idSpacesGeometricMorphism.{u} = 𝟙 spaces.{u} :=
  Category.id_comp _

/-- **Trivial shape (HTT Definition 7.1.6.11).** An ∞-topos `X` (with geometric morphism
`q : X ⟶ 𝒮`) has trivial shape if its shape `q_* ∘ q^* : 𝒮 ⟶ 𝒮` is homotopic to `𝟙 𝒮`. -/
@[expose] def HasTrivialShape (q : GeometricMorphism.{u, u + 1} X spaces.{u}) : Prop :=
  AreHomotopic (shape q) (𝟙 spaces.{u})

/-- An ∞-topos has trivial shape if and only if the inverse image `q^* : 𝒮 ⟶ X` is fully
faithful. -/
theorem hasTrivialShape_iff_isFullyFaithful_inverseImage
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    HasTrivialShape q ↔ SimplicialMap.IsFullyFaithful q.inverseImage :=
  have : X.Quasicategory := q.sourceTopos.quasicategory_carrier
  q.adjunction.isFullyFaithful_iff_areHomotopic_id.symm

/-- An ∞-topos has trivial shape if and only if every component `K ⟶ q_* q^* K` of a unit
transformation of `q^* ⊣ q_*` is an equivalence in `𝒮`. -/
theorem hasTrivialShape_iff_isIso_unit
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (η : AdjunctionUnitTransformation q.inverseImage q.pushforward) (hη : η.IsUnit) :
    HasTrivialShape q ↔ ∀ K : spaces.{u} _⦋0⦌, IsIso (homMk (η.component K)) :=
  have : X.Quasicategory := q.sourceTopos.quasicategory_carrier
  (hasTrivialShape_iff_isFullyFaithful_inverseImage q).trans
    (η.isFullyFaithful_iff_isIso_component hη)

/-- Triviality of shape depends on `q : X ⟶ 𝒮` only up to homotopy. -/
theorem hasTrivialShape_iff_of_areHomotopic
    {q₁ q₂ : GeometricMorphism.{u, u + 1} X spaces.{u}}
    (h : AreHomotopic q₁.pushforward q₂.pushforward) :
    HasTrivialShape q₁ ↔ HasTrivialShape q₂ :=
  let hs := areHomotopic_shape_of_areHomotopic h
  ⟨hs.symm.trans, hs.trans⟩

/-- The ∞-topos of spaces `𝒮` has trivial shape. -/
theorem hasTrivialShape_idSpacesGeometricMorphism :
    HasTrivialShape idSpacesGeometricMorphism.{u} := by
  rw [HasTrivialShape, shape_idSpacesGeometricMorphism]
  exact .refl _

end Shape

/-! ### Induced map of shapes (HTT Remark 7.1.6.5) -/

section ShapeComparison

variable {X Y : SSet.{u + 1}}

set_option backward.isDefEq.respectTransparency false in
/-- **Induced shape comparison transformation (HTT Remark 7.1.6.5).** Given geometric morphisms
`p : X ⟶ Y` and `q : Y ⟶ 𝒮` and a unit transformation `η : 𝟙 Y ⟶ p^* ≫ p_*`, whiskering `η` on
the left by `q^*` and on the right by `q_*` produces a natural transformation
`q_* q^* ⟶ q_* p_* p^* q^* = (q ∘ p)_* (q ∘ p)^*` in `Fun(𝒮, 𝒮)`, whose opposite is the induced
morphism of shapes `Sh(X) ⟶ Sh(Y)` in `Fun(𝒮, 𝒮)ᵒᵖ`. -/
@[expose] def shapeComparison (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) :
    SSet.Homotopy (shape q) (shape (p.comp q)) :=
  simplicialHomotopyOfCylinder
    (((q.inverseImage ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h) ≫ q.pushforward)
    (by
      have h₀ : SSet.ι₀ ≫ (q.inverseImage ▷ (Δ[1] : SSet.{u + 1})) = q.inverseImage ≫ SSet.ι₀ :=
        rfl
      rw [← Category.assoc, ← Category.assoc, h₀, Category.assoc, Category.assoc,
        ← Category.assoc SSet.ι₀, η.h₀, Category.id_comp]
      rfl)
    (by
      have h₁ : SSet.ι₁ ≫ (q.inverseImage ▷ (Δ[1] : SSet.{u + 1})) = q.inverseImage ≫ SSet.ι₁ :=
        rfl
      rw [← Category.assoc, ← Category.assoc, h₁, Category.assoc, Category.assoc,
        ← Category.assoc SSet.ι₁, η.h₁]
      simp [shape, GeometricMorphism.comp, Category.assoc])

set_option backward.isDefEq.respectTransparency false in
/-- The component of `shapeComparison p q η` at a space `K` is `q_*(η_{q^*(K)})`. -/
theorem shapeComparison_component (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) (K : spaces.{u} _⦋0⦌) :
    Edge.ofSimplicialObjectHomotopy (shapeComparison p q η).toSimplicialObjectHomotopy K =
      (η.component (q.inverseImage.app (op ⦋0⦌) K)).map q.pushforward := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    η.component_yoneda]
  change IntervalCorrespondence.intervalEdge K ≫
      (((q.inverseImage ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h) ≫ q.pushforward) =
    (IntervalCorrespondence.intervalEdge (q.inverseImage.app (op ⦋0⦌) K) ≫ η.h) ≫ q.pushforward
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact vertexEvaluation_whiskerRight K q.inverseImage η.h

set_option backward.isDefEq.respectTransparency false in
private theorem cylinderEdge_shapeComparison (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) (K : spaces.{u} _⦋0⦌) :
    cylinderEdge (shapeComparison p q η).h K =
      ((η.component (q.inverseImage.app (op ⦋0⦌) K)).map q.pushforward).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← shapeComparison_component p q η K, simplicialHomotopy_component_yoneda, cylinderEdge,
    Equiv.symm_apply_apply]

/-- The induced shape comparison as an actual edge in `functorSimplicialSet spaces.{u} spaces.{u}`
from `shape q` to `shape (p.comp q)`. Its opposite in
`((functorSimplicialSet spaces.{u} spaces.{u}).HomotopyCategory)ᵒᵖ` represents the morphism
`Sh(X) ⟶ Sh(Y)` of HTT Remark 7.1.6.5. -/
@[expose] def shapeComparisonEdge (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) :
    (functorSimplicialSet spaces.{u} spaces.{u}).Edge
      ((functorSimplicialSetVertexEquiv spaces.{u} spaces.{u}).symm (shape q))
      ((functorSimplicialSetVertexEquiv spaces.{u} spaces.{u}).symm (shape (p.comp q))) where
  edge := SSet.yonedaEquiv (curry (shapeComparison p q η).h)
  src_eq := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact (cylinder_endpoint_vertex (shapeComparison p q η).h 1).trans
      (congrArg _ (shapeComparison p q η).h₀)
  tgt_eq := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact (cylinder_endpoint_vertex (shapeComparison p q η).h 0).trans
      (congrArg _ (shapeComparison p q η).h₁)

@[simp]
theorem shapeComparisonEdge_edge (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) :
    (shapeComparisonEdge p q η).edge = SSet.yonedaEquiv (curry (shapeComparison p q η).h) := rfl

/-- `shapeComparisonEdge p q η` is an equivalence in `Fun(𝒮, 𝒮)` if and only if
`shapeComparison p q η` is an equivalence cylinder. -/
theorem isIso_homMk_shapeComparisonEdge_iff (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) :
    IsIso (homMk (shapeComparisonEdge p q η)) ↔
      IsEquivalenceCylinder (shapeComparison p q η).h :=
  (isIso_homMk_mk'_iff (shapeComparisonEdge p q η)).symm

/-- **Pointwise criterion for the induced shape comparison.** `shapeComparison p q η` is an
equivalence in `Fun(𝒮, 𝒮)` if and only if `q_*(η_{q^*(K)}) : q_* q^* K ⟶ q_* p_* p^* q^* K` is an
equivalence in `𝒮` for every space `K`. -/
theorem isEquivalenceCylinder_shapeComparison_iff (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) :
    IsEquivalenceCylinder (shapeComparison p q η).h ↔
      ∀ K : spaces.{u} _⦋0⦌,
        IsIso (homMk ((η.component (q.inverseImage.app (op ⦋0⦌) K)).map q.pushforward)) := by
  rw [isEquivalenceCylinder_iff]
  refine forall_congr' fun K ↦ ?_
  rw [cylinderEdge_shapeComparison p q η K]
  exact isIso_homMk_mk'_iff _

/-- Whether `shapeComparison p q η` is an equivalence is independent of the choice of unit
transformation `η` of `p^* ⊣ p_*`. -/
theorem isEquivalenceCylinder_shapeComparison_iff_of_isUnit
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    {η₁ η₂ : AdjunctionUnitTransformation p.inverseImage p.pushforward}
    (hη₁ : letI : Y.Quasicategory := p.leftExact.1; η₁.IsUnit)
    (hη₂ : letI : Y.Quasicategory := p.leftExact.1; η₂.IsUnit) :
    IsEquivalenceCylinder (shapeComparison p q η₁).h ↔
      IsEquivalenceCylinder (shapeComparison p q η₂).h := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  rw [isEquivalenceCylinder_shapeComparison_iff, isEquivalenceCylinder_shapeComparison_iff]
  let adj₁ := ordinaryAdjunction η₁ hη₁
  let adj₂ := ordinaryAdjunction η₂ hη₂
  let θ := adj₁.rightAdjointUniq adj₂
  refine forall_congr' fun K ↦ ?_
  let y := q.inverseImage.app (op ⦋0⦌) K
  have hrel : adj₁.unit.app (HomotopyCategory.mk y) ≫
      θ.hom.app ((mapHomotopyCategory p.inverseImage).obj (HomotopyCategory.mk y)) =
      adj₂.unit.app (HomotopyCategory.mk y) :=
    congrArg (fun t ↦ t.app (HomotopyCategory.mk y))
      (Adjunction.unit_rightAdjointUniq_hom adj₁ adj₂)
  have hmap := congrArg (mapHomotopyCategory q.pushforward).map hrel
  rw [Functor.map_comp] at hmap
  dsimp only [adj₁, adj₂] at hmap
  rw [ordinaryAdjunction_unit_app η₁ hη₁ y, ordinaryAdjunction_unit_app η₂ hη₂ y] at hmap
  have hθ : IsIso ((mapHomotopyCategory q.pushforward).map
      (θ.hom.app ((mapHomotopyCategory p.inverseImage).obj (HomotopyCategory.mk y)))) :=
    ((mapHomotopyCategory q.pushforward).mapIso (θ.app _)).isIso_hom
  change IsIso ((mapHomotopyCategory q.pushforward).map (homMk (η₁.component y))) ↔
    IsIso ((mapHomotopyCategory q.pushforward).map (homMk (η₂.component y)))
  exact (@isIso_comp_right_iff _ _ _ _ _
    ((mapHomotopyCategory q.pushforward).map (homMk (η₁.component y)))
    ((mapHomotopyCategory q.pushforward).map
      (θ.hom.app ((mapHomotopyCategory p.inverseImage).obj (HomotopyCategory.mk y)))) hθ).symm.trans
    (Iff.of_eq (congrArg IsIso hmap))

/-- **Shape equivalence (HTT Remark 7.1.6.5).** A geometric morphism `p : X ⟶ Y` is a shape
equivalence (with respect to `q : Y ⟶ 𝒮`) if the induced shape comparison transformation
`q_* q^* ⟶ (q ∘ p)_* (q ∘ p)^*` is an equivalence in `Fun(𝒮, 𝒮)`. -/
@[expose] def IsShapeEquivalence (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) : Prop :=
  letI : Y.Quasicategory := p.leftExact.1
  ∃ η : AdjunctionUnitTransformation p.inverseImage p.pushforward,
    η.IsUnit ∧ IsEquivalenceCylinder (shapeComparison p q η).h

/-- `IsShapeEquivalence p q` holds if and only if `shapeComparison p q η` is an equivalence
cylinder for every unit transformation `η` of `p^* ⊣ p_*`. -/
theorem isShapeEquivalence_iff_forall_isUnit (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    IsShapeEquivalence p q ↔
      letI : Y.Quasicategory := p.leftExact.1
      ∀ (η : AdjunctionUnitTransformation p.inverseImage p.pushforward),
        η.IsUnit → IsEquivalenceCylinder (shapeComparison p q η).h := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  constructor
  · rintro ⟨η₁, hη₁, h₁⟩ η₂ hη₂
    exact (isEquivalenceCylinder_shapeComparison_iff_of_isUnit p q hη₁ hη₂).1 h₁
  · intro hall
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 p.adjunction
    exact ⟨η, hη, hall η hη⟩

/-- `IsShapeEquivalence p q` in terms of any chosen unit transformation `η` and the edge
`shapeComparisonEdge p q η` in `Fun(𝒮, 𝒮)`. -/
theorem isShapeEquivalence_iff_isIso_homMk_shapeComparisonEdge
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsShapeEquivalence p q ↔ IsIso (homMk (shapeComparisonEdge p q η)) := by
  rw [isIso_homMk_shapeComparisonEdge_iff, isShapeEquivalence_iff_forall_isUnit]
  exact ⟨fun h ↦ h η hη, fun h η' hη' ↦
    (isEquivalenceCylinder_shapeComparison_iff_of_isUnit p q hη hη').1 h⟩

/-- A shape equivalence induces a homotopy between `shape (p.comp q)` and `shape q`. -/
theorem IsShapeEquivalence.areHomotopic_shape_comp {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y spaces.{u}} (h : IsShapeEquivalence p q) :
    AreHomotopic (shape (p.comp q)) (shape q) := by
  obtain ⟨η, -, hη⟩ := h
  exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (isoClass_of_equivalenceCylinder (shapeComparison p q η).h (shapeComparison p q η).h₀
      (shapeComparison p q η).h₁ hη)).symm

/-- A shape equivalence `p : X ⟶ Y` identifies `shape r` with `shape q` for every geometric
morphism `r : X ⟶ 𝒮` homotopic to `p.comp q`. -/
theorem IsShapeEquivalence.areHomotopic_shape {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y spaces.{u}}
    (r : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hpr : AreHomotopic r.pushforward (p.comp q).pushforward)
    (h : IsShapeEquivalence p q) :
    AreHomotopic (shape r) (shape q) :=
  (areHomotopic_shape_of_areHomotopic hpr).trans h.areHomotopic_shape_comp

/-- A shape equivalence preserves triviality of shape in both directions. -/
theorem IsShapeEquivalence.hasTrivialShape_comp_iff {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y spaces.{u}} (h : IsShapeEquivalence p q) :
    HasTrivialShape (p.comp q) ↔ HasTrivialShape q :=
  let hs := h.areHomotopic_shape_comp
  ⟨hs.symm.trans, hs.trans⟩

/-- A shape equivalence preserves triviality of shape in both directions for any `r : X ⟶ 𝒮`
homotopic to `p.comp q`. -/
theorem IsShapeEquivalence.hasTrivialShape_iff {p : GeometricMorphism.{u, u + 1} X Y}
    {q : GeometricMorphism.{u, u + 1} Y spaces.{u}}
    (r : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hpr : AreHomotopic r.pushforward (p.comp q).pushforward)
    (h : IsShapeEquivalence p q) :
    HasTrivialShape r ↔ HasTrivialShape q :=
  let hs := h.areHomotopic_shape r hpr
  ⟨hs.symm.trans, hs.trans⟩

/-- An ∞-topos `X` has trivial shape with respect to `q : X ⟶ 𝒮` if and only if `q` itself is a
shape equivalence into `idSpacesGeometricMorphism`. -/
theorem isShapeEquivalence_idSpaces_iff_hasTrivialShape
    (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    IsShapeEquivalence q idSpacesGeometricMorphism.{u} ↔ HasTrivialShape q := by
  have : X.Quasicategory := q.sourceTopos.quasicategory_carrier
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 q.adjunction
  rw [isShapeEquivalence_iff_isIso_homMk_shapeComparisonEdge q idSpacesGeometricMorphism η hη,
    isIso_homMk_shapeComparisonEdge_iff, isEquivalenceCylinder_shapeComparison_iff,
    hasTrivialShape_iff_isIso_unit q η hη]
  refine forall_congr' fun K ↦ ?_
  have hcomp : (η.component (idSpacesGeometricMorphism.inverseImage.app (op ⦋0⦌) K)).map
      idSpacesGeometricMorphism.pushforward = η.component K := by
    apply Edge.ext
    rfl
  rw [hcomp]
  exact Iff.rfl

end ShapeComparison

/-! ### HTT Remark 7.3.6.3 for general ∞-topoi -/

section CellLikeShapeEquivalence

variable {X Y Z : SSet.{u + 1}}

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 7.3.6.3 (first clause, iff form).** For a geometric morphism `p : X ⟶ Y` between
∞-topoi and a unit transformation `η : 𝟙 Y ⟶ p^* ≫ p_*`, `η` is an equivalence in `Fun(Y, Y)` if
and only if `p^*` is fully faithful. -/
theorem isEquivalenceCylinder_unit_iff_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsEquivalenceCylinder η.h ↔ SimplicialMap.IsFullyFaithful p.inverseImage := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  rw [isEquivalenceCylinder_iff, η.isFullyFaithful_iff_isIso_component hη]
  refine forall_congr' fun y ↦ ?_
  have he : cylinderEdge η.h y = (η.component y).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [η.component_yoneda, cylinderEdge, Equiv.symm_apply_apply]
  rw [he]
  exact isIso_homMk_mk'_iff _

/-- **HTT Remark 7.3.6.3 (first clause).** If a geometric morphism `p : X ⟶ Y` between ∞-topoi has
fully faithful inverse image `p^*` (in particular, if `p` is cell-like), then every unit
transformation `η : 𝟙 Y ⟶ p^* ≫ p_*` is an equivalence of functors in `Fun(Y, Y)`. -/
theorem isEquivalenceCylinder_unit_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y) (hp : SimplicialMap.IsFullyFaithful p.inverseImage)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsEquivalenceCylinder η.h :=
  (isEquivalenceCylinder_unit_iff_isFullyFaithful_inverseImage p η hη).2 hp

/-- **HTT Remark 7.3.6.3 (first clause, homotopy form).** If `p : X ⟶ Y` has fully faithful inverse
image `p^*`, then `p^* ≫ p_*` is homotopic to `𝟙 Y`. -/
theorem areHomotopic_unit_id_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y) (hp : SimplicialMap.IsFullyFaithful p.inverseImage) :
    AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y) :=
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  p.adjunction.areHomotopic_id_of_isFullyFaithful hp

/-- **HTT Remark 7.3.6.3 (second clause, explicit cylinder).** If `p : X ⟶ Y` is a geometric
morphism between ∞-topoi with fully faithful inverse image `p^*` (e.g., cell-like) and
`q : Y ⟶ 𝒮` is any geometric morphism to spaces, then for every unit `η` of `p^* ⊣ p_*`, the
induced shape comparison transformation `shapeComparison p q η : shape q ⟶ shape (p.comp q)` is
an equivalence in `Fun(𝒮, 𝒮)`. -/
theorem isEquivalenceCylinder_shapeComparison_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsEquivalenceCylinder (shapeComparison p q η).h := by
  have : X.Quasicategory := p.leftExact.2.1
  have : Y.Quasicategory := p.leftExact.1
  rw [isEquivalenceCylinder_shapeComparison_iff]
  intro K
  have hcomp : IsIso (homMk (η.component (q.inverseImage.app (op ⦋0⦌) K))) :=
    (η.isFullyFaithful_iff_isIso_component hη).1 hp _
  exact inferInstanceAs
    (IsIso ((mapHomotopyCategory q.pushforward).map
      (homMk (η.component (q.inverseImage.app (op ⦋0⦌) K)))))

/-- **HTT Remark 7.3.6.3 (second clause, edge in `Fun(𝒮, 𝒮)`).** Under the same hypotheses,
`shapeComparisonEdge p q η` represents an isomorphism in
`(functorSimplicialSet spaces.{u} spaces.{u}).HomotopyCategory`. -/
theorem isIso_homMk_shapeComparisonEdge_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsIso (homMk (shapeComparisonEdge p q η)) :=
  (isIso_homMk_shapeComparisonEdge_iff p q η).2
    (isEquivalenceCylinder_shapeComparison_of_isFullyFaithful_inverseImage p q hp η hη)

/-- **HTT Remark 7.3.6.3 (second clause, morphism in `hFun(𝒮, 𝒮)ᵒᵖ`).** The opposite morphism
`(homMk (shapeComparisonEdge p q η)).op : Sh(X) ⟶ Sh(Y)` in
`((functorSimplicialSet spaces.{u} spaces.{u}).HomotopyCategory)ᵒᵖ` (the ambient category
containing `hPro(𝒮)`) is an isomorphism. -/
theorem isIso_homMk_shapeComparisonEdge_op_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage)
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : letI : Y.Quasicategory := p.leftExact.1; η.IsUnit) :
    IsIso (homMk (shapeComparisonEdge p q η)).op := by
  have := isIso_homMk_shapeComparisonEdge_of_isFullyFaithful_inverseImage p q hp η hη
  infer_instance

/-- **HTT Remark 7.3.6.3 (general ∞-topoi).** Every geometric morphism `p : X ⟶ Y` between
arbitrary ∞-topoi whose inverse image `p^*` is fully faithful (in particular, every cell-like
geometric morphism) is a shape equivalence. Properness is not required. -/
theorem isShapeEquivalence_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) :
    IsShapeEquivalence p q :=
  (isShapeEquivalence_iff_forall_isUnit p q).2 fun η hη ↦
    isEquivalenceCylinder_shapeComparison_of_isFullyFaithful_inverseImage p q hp η hη

/-- If `p : X ⟶ Y` has fully faithful inverse image `p^*`, then `shape (p.comp q)` is homotopic
to `shape q`. -/
theorem areHomotopic_shape_comp_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) :
    AreHomotopic (shape (p.comp q)) (shape q) :=
  (isShapeEquivalence_of_isFullyFaithful_inverseImage p q hp).areHomotopic_shape_comp

/-- If `p : X ⟶ Y` has fully faithful inverse image `p^*` and `r : X ⟶ 𝒮` is any geometric
morphism homotopic to `p.comp q`, then `shape r` is homotopic to `shape q`. -/
theorem areHomotopic_shape_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (r : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hpr : AreHomotopic r.pushforward (p.comp q).pushforward)
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) :
    AreHomotopic (shape r) (shape q) :=
  (isShapeEquivalence_of_isFullyFaithful_inverseImage p q hp).areHomotopic_shape r hpr

/-- If `p : X ⟶ Y` has fully faithful inverse image `p^*`, then `X` (via `p.comp q`) has trivial
shape if and only if `Y` (via `q`) has trivial shape. -/
theorem hasTrivialShape_comp_iff_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) :
    HasTrivialShape (p.comp q) ↔ HasTrivialShape q :=
  (isShapeEquivalence_of_isFullyFaithful_inverseImage p q hp).hasTrivialShape_comp_iff

/-- If `p : X ⟶ Y` has fully faithful inverse image `p^*` and `r : X ⟶ 𝒮` is homotopic to
`p.comp q`, then `X` (via `r`) has trivial shape if and only if `Y` (via `q`) has trivial shape. -/
theorem hasTrivialShape_iff_of_isFullyFaithful_inverseImage
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (r : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hpr : AreHomotopic r.pushforward (p.comp q).pushforward)
    (hp : SimplicialMap.IsFullyFaithful p.inverseImage) :
    HasTrivialShape r ↔ HasTrivialShape q :=
  (isShapeEquivalence_of_isFullyFaithful_inverseImage p q hp).hasTrivialShape_iff r hpr

/-- Stability under composition: if `p₁ : X ⟶ Y` and `p₂ : Y ⟶ Z` both have fully faithful inverse
images, then `p₁.comp p₂ : X ⟶ Z` has fully faithful inverse image and is a shape equivalence. -/
theorem isShapeEquivalence_comp_of_isFullyFaithful_inverseImage
    (p₁ : GeometricMorphism.{u, u + 1} X Y) (p₂ : GeometricMorphism.{u, u + 1} Y Z)
    (q : GeometricMorphism.{u, u + 1} Z spaces.{u})
    (hp₁ : SimplicialMap.IsFullyFaithful p₁.inverseImage)
    (hp₂ : SimplicialMap.IsFullyFaithful p₂.inverseImage) :
    IsShapeEquivalence (p₁.comp p₂) q :=
  isShapeEquivalence_of_isFullyFaithful_inverseImage (p₁.comp p₂) q (hp₂.comp hp₁)

/-- Any geometric morphism whose pushforward is a categorical equivalence has fully faithful inverse
image and is therefore a shape equivalence. -/
theorem isShapeEquivalence_of_categoricalEquivalence
    (p : GeometricMorphism.{u, u + 1} X Y)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hp : SimplicialMap.IsCategoricalEquivalence p.pushforward) :
    IsShapeEquivalence p q := by
  have : X.Quasicategory := p.sourceTopos.quasicategory_carrier
  have : Y.Quasicategory := p.targetTopos.quasicategory_carrier
  obtain ⟨φ, hφ, -, h₂⟩ := exists_geometricMorphism_of_equivalence
    p.sourceTopos p.targetTopos hp.categoricalEquivalences
  have hL : AreHomotopic p.inverseImage φ.inverseImage :=
    (GeometricMorphism.areHomotopic_pushforward_iff_inverseImage p φ).1 (hφ ▸ .refl _)
  have hunit : AreHomotopic (p.inverseImage ≫ p.pushforward) (𝟙 Y) :=
    (hL.comp_right p.pushforward).trans (hφ.symm ▸ h₂)
  exact isShapeEquivalence_of_isFullyFaithful_inverseImage p q
    (p.adjunction.isFullyFaithful_iff_areHomotopic_id.2 hunit)

end CellLikeShapeEquivalence

/-! ### Compatibility with `CellLikeSheafMaps` for topological spaces -/

section TopologicalCompatibility

variable {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
  [Small.{u} X] [Small.{u} Y]

/-- The global-sections geometric morphism `Shv(X) ⟶ 𝒮` of a small topological space `X`. -/
@[expose] def sheafGlobalSectionsGeometricMorphism (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] :
    GeometricMorphism.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) spaces.{u} where
  sourceTopos := isInfinityTopos_sheavesOfSpace X
  targetTopos := isInfinityTopos_spaces
  pushforward := sheafGlobalSections X spaces.{u}
  inverseImage := constantSheafFunctor X
  adjunction := constantSheafFunctor_isLeftAdjoint X
  leftExact := isLeftExact_constantSheafFunctor X

@[simp]
theorem sheafGlobalSectionsGeometricMorphism_pushforward (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] :
    (sheafGlobalSectionsGeometricMorphism X).pushforward = sheafGlobalSections X spaces.{u} := rfl

@[simp]
theorem sheafGlobalSectionsGeometricMorphism_inverseImage (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] :
    (sheafGlobalSectionsGeometricMorphism X).inverseImage = constantSheafFunctor X := rfl

/-- The shape of `sheafGlobalSectionsGeometricMorphism X` is literally the constant-sheaf global
sections functor `K ↦ Γ(X, K)` used in `CellLikeSheafMaps`. -/
@[simp]
theorem shape_sheafGlobalSectionsGeometricMorphism (X : Type (u + 1)) [TopologicalSpace X]
    [Small.{u} X] :
    shape (sheafGlobalSectionsGeometricMorphism X) =
      constantSheafFunctor X ≫ sheafGlobalSections X spaces.{u} := rfl

/-- Compatibility with `HasTrivialSheafShape` from `CellLikeSheafMaps`. -/
theorem hasTrivialShape_sheafGlobalSectionsGeometricMorphism_iff (X : Type (u + 1))
    [TopologicalSpace X] [Small.{u} X] :
    HasTrivialShape (sheafGlobalSectionsGeometricMorphism X) ↔ HasTrivialSheafShape X :=
  (hasTrivialSheafShape_iff_areHomotopic X).symm

/-- On global sections, the composite geometric morphism `(sheafGeometricMorphism p).comp q_Y` has
the exact same pushforward as `sheafGlobalSectionsGeometricMorphism X`. -/
theorem sheafGeometricMorphism_comp_globalSections_pushforward (p : C(X, Y)) :
    ((sheafGeometricMorphism p).comp (sheafGlobalSectionsGeometricMorphism Y)).pushforward =
      (sheafGlobalSectionsGeometricMorphism X).pushforward :=
  sheafDirectImage_sheafGlobalSections p spaces.{u}

/-- The shape of the composite geometric morphism `(sheafGeometricMorphism p).comp q_Y` is
homotopic to the shape of `Shv(X)`. -/
theorem areHomotopic_shape_sheafGeometricMorphism_comp (p : C(X, Y)) :
    AreHomotopic
      (shape ((sheafGeometricMorphism p).comp (sheafGlobalSectionsGeometricMorphism Y)))
      (shape (sheafGlobalSectionsGeometricMorphism X)) :=
  areHomotopic_shape_of_areHomotopic
    (sheafGeometricMorphism_comp_globalSections_pushforward p ▸ .refl _)

/-- Compatibility with `CellLikeSheafMaps`: if `p^* : Shv(Y) ⟶ Shv(X)` is fully faithful, then
`sheafGeometricMorphism p` is a shape equivalence in the general-∞-topos sense. -/
theorem isShapeEquivalence_sheafGeometricMorphism_of_isFullyFaithful (p : C(X, Y))
    (hp : SimplicialMap.IsFullyFaithful (sheafPullback p)) :
    IsShapeEquivalence (sheafGeometricMorphism p) (sheafGlobalSectionsGeometricMorphism Y) :=
  isShapeEquivalence_of_isFullyFaithful_inverseImage
    (sheafGeometricMorphism p) (sheafGlobalSectionsGeometricMorphism Y) hp

/-- Recovering `areHomotopic_shape_of_isFullyFaithful` from the general-∞-topos theorem. -/
theorem areHomotopic_shape_sheafGlobalSections_of_isFullyFaithful (p : C(X, Y))
    (hp : SimplicialMap.IsFullyFaithful (sheafPullback p)) :
    AreHomotopic (shape (sheafGlobalSectionsGeometricMorphism X))
      (shape (sheafGlobalSectionsGeometricMorphism Y)) :=
  areHomotopic_shape_of_isFullyFaithful_inverseImage (sheafGeometricMorphism p)
    (sheafGlobalSectionsGeometricMorphism Y) (sheafGlobalSectionsGeometricMorphism X)
    ((sheafGeometricMorphism_comp_globalSections_pushforward p).symm ▸ .refl _) hp

/-- Recovering `hasTrivialSheafShape_iff_of_isFullyFaithful` from the general-∞-topos theorem. -/
theorem hasTrivialShape_sheafGlobalSections_iff_of_isFullyFaithful (p : C(X, Y))
    (hp : SimplicialMap.IsFullyFaithful (sheafPullback p)) :
    HasTrivialShape (sheafGlobalSectionsGeometricMorphism X) ↔
      HasTrivialShape (sheafGlobalSectionsGeometricMorphism Y) :=
  hasTrivialShape_iff_of_isFullyFaithful_inverseImage (sheafGeometricMorphism p)
    (sheafGlobalSectionsGeometricMorphism Y) (sheafGlobalSectionsGeometricMorphism X)
    ((sheafGeometricMorphism_comp_globalSections_pushforward p).symm ▸ .refl _) hp

end TopologicalCompatibility

end

end CellLikeShapeEquivalence

end HigherToposTheory
