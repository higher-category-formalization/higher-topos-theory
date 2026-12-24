module

public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter7.ToposShape.Accessibility
public import HigherToposTheory.Chapter7.ToposShape.HomotopyBicategory
public import HigherToposTheory.Chapter7.ToposShape.ProSpaceMorphisms
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter5.FilteredSpaceColimits

/-!
# The shape of an ∞-topos

[HTT, Definition 7.1.6.3 and Remark
7.1.6.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732).
Let `q` be a geometric morphism from an ∞-topos `X` to `𝒮`. The shape of `X` is the pro-space
`q_* q^*`, see `toposShape q`. The existence of `q` is HTT Proposition 6.3.4.1. It is not used here,
and `q` is part of the data. Its uniqueness is `areHomotopic_pushforward` and
`areHomotopic_inverseImage`.

A geometric morphism `p` from `Y` to `X` induces a morphism of shapes `shapeMap p qX qY`, for any
geometric morphisms `qX` and `qY` to `𝒮`.

* `shapeClass_eq_unit`: if `qY` is the composite of `p` and `qX`, then the morphism of shapes is
  given by the transformation `q_* q^* ⟶ q_* p_* p^* q^*` obtained from any unit of `p^* ⊣ p_*`.
  `exists_shapeClass_eq_homMk` describes its values. `shapeMap_eq_unit` and
  `exists_shapeMap_eq_homMk` are the same statements in `Pro(𝒮)`.
* `shapeMap_comp`, `shapeMap_id`: compatibility with composition and identities.
* `shapeMap_congr`: homotopic geometric morphisms induce the same morphism.

**Direction.** HTT says that `q_* q^* ⟶ q_* p_* p^* q^*` is a map `Sh(X) ⟶ Sh(Y)` in `Pro(𝒮)`. But
`Pro(𝒮)` is defined as a subcategory of the opposite of `Fun(𝒮, 𝒮)`, so it is a map
`Sh(Y) ⟶ Sh(X)`, which is also the direction in the definition of a shape equivalence at the end of
the same remark.

The construction takes place in homotopy categories. The refinement to a functor of ∞-categories
from HTT Remark 7.1.6.6 is not treated.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial Bicategory

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

variable {X Y Z : SSet.{u + 1}}

/-! ### The shape -/

/-- **HTT Definition 7.1.6.3.** The shape of an ∞-topos `X` is the pro-space `q_* q^*`, where `q`
is a geometric morphism from `X` to `𝒮`. -/
@[expose] def toposShape (q : GeometricMorphism.{u, u + 1} X spaces.{u}) : proSpaces.{u} _⦋0⦌ :=
  proVertex (q.inverseImage ≫ q.pushforward) (isProSpace_shapeFunctor q)

/-! ### Inverse images to `𝒮` are unique -/

private theorem nonempty_unique_inverseImage_hom
    (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Nonempty (Unique (functorClass q.inverseImage ⟶ functorClass q'.inverseImage)) := by
  have := q.sourceTopos.quasicategory_ambient
  have : ((ihom spaces.{u}).obj X).Quasicategory := quasicategory_ihom _ _
  exact nonempty_unique_hom_of_isWeaklyContractible
    (isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits
      q.sourceTopos.admitsSmallColimits q.preservesSmallColimits_inverseImage
      (q'.leftExact.isFinal_image isFinal_onePointSpace))

/-- There is exactly one natural transformation up to homotopy between the inverse images of two
geometric morphisms from `X` to `𝒮`. -/
instance subsingleton_inverseImage_hom (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Subsingleton (functorClass q.inverseImage ⟶ functorClass q'.inverseImage) := by
  obtain ⟨h⟩ := nonempty_unique_inverseImage_hom q q'
  infer_instance

/-- The canonical equivalence between two inverse images. -/
def inverseImageIso (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    functorClass q.inverseImage ≅ functorClass q'.inverseImage where
  hom := (nonempty_unique_inverseImage_hom q q').some.default
  inv := (nonempty_unique_inverseImage_hom q' q).some.default
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- **Uniqueness of the geometric morphism to `𝒮` (HTT Proposition 6.3.4.1, uniqueness).** The
inverse images of two geometric morphisms from `X` to `𝒮` are homotopic. -/
theorem areHomotopic_inverseImage (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    AreHomotopic q.inverseImage q'.inverseImage :=
  (areHomotopic_iff_nonempty_iso _ _).2 ⟨inverseImageIso q q'⟩

/-- **Uniqueness of the geometric morphism to `𝒮` (HTT Proposition 6.3.4.1, uniqueness).** Two
geometric morphisms from `X` to `𝒮` are homotopic. -/
theorem areHomotopic_pushforward (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    AreHomotopic q.pushforward q'.pushforward :=
  (q.areHomotopic_pushforward_iff_inverseImage q').2 (areHomotopic_inverseImage q q')

/-! ### The morphism of shapes -/

section Bicategory

variable {B : Type*} [Bicategory B] {S X Y : B}

private def rightWhiskeredUnit (r : X ⟶ S) (h : X ⟶ Y) (h' : Y ⟶ X) (η : 𝟙 X ⟶ h ≫ h') :
    r ⟶ h ≫ h' ≫ r :=
  (Bicategory.leftUnitor r).inv ≫ η ▷ r ≫ (Bicategory.associator h h' r).hom

private def whiskeredUnit (l : S ⟶ X) (r : X ⟶ S) (h : X ⟶ Y) (h' : Y ⟶ X) (η : 𝟙 X ⟶ h ≫ h') :
    l ≫ r ⟶ (l ≫ h) ≫ h' ≫ r :=
  l ◁ rightWhiskeredUnit r h h' η ≫ (Bicategory.associator l h (h' ≫ r)).inv

private theorem comparison_unit {lX : S ⟶ X} {rX : X ⟶ S}
    (adjX : Bicategory.Adjunction lX rX) {h : X ⟶ Y} {h' : Y ⟶ X} (adj : Bicategory.Adjunction h h')
    (adjY : Bicategory.Adjunction (lX ≫ h) (h' ≫ rX)) (hY : adjY = adjX.comp adj)
    {η : 𝟙 X ⟶ h ≫ h'} (hη : adj.unit = η) :
    comparison adjX adjY h (Iso.refl _) = whiskeredUnit lX rX h h' η := by
  subst hY hη
  exact comparison_comp_adjunction adjX adj

end Bicategory

section Cells

variable [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]

private def chosenAdjunction {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) :
    Bicategory.Adjunction (oneCell f) (oneCell g) :=
  have h' := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  (exists_adjunction_oneCell h'.choose h'.choose_spec).choose

private theorem subsingleton_cell (q q' : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    Subsingleton (oneCell q.inverseImage ⟶ oneCell q'.inverseImage) :=
  (twoCellEquiv _ _).subsingleton

private theorem adjunction_eq (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (adj : Bicategory.Adjunction (oneCell q.inverseImage) (oneCell q.pushforward)) :
    adj = chosenAdjunction q.adjunction := by
  have := subsingleton_cell q q
  exact subsingleton_adjunction.elim _ _

private def pullbackIso (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    oneCell qX.inverseImage ≫ oneCell p.inverseImage ≅ oneCell qY.inverseImage :=
  (oneCellIsoEquiv (qX.inverseImage ≫ p.inverseImage) qY.inverseImage).symm
    (inverseImageIso (p.comp qX) qY)

private theorem subsingleton_pullback (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    Subsingleton (oneCell qX.inverseImage ≫ oneCell p.inverseImage ⟶ oneCell qY.inverseImage) :=
  subsingleton_cell (p.comp qX) qY

private def shapeCell (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u}) :
    oneCell qX.inverseImage ≫ oneCell qX.pushforward ⟶
      oneCell qY.inverseImage ≫ oneCell qY.pushforward :=
  comparison (chosenAdjunction qX.adjunction) (chosenAdjunction qY.adjunction)
    (oneCell p.inverseImage) (pullbackIso p qX qY)

private theorem comparison_eq_shapeCell (p : GeometricMorphism.{u, u + 1} Y X)
    (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (h : HoQCat.of X ⟶ HoQCat.of Y) (e : h ≅ oneCell p.inverseImage)
    (γ : oneCell qX.inverseImage ≫ h ≅ oneCell qY.inverseImage) :
    comparison (chosenAdjunction qX.adjunction) (chosenAdjunction qY.adjunction) h γ =
      shapeCell p qX qY := by
  refine comparison_congr _ _ e _ _ ?_
  have := subsingleton_pullback p qX qY
  rw [← cancel_epi (oneCell qX.inverseImage ◁ e.inv)]
  exact Subsingleton.elim _ _

private theorem shapeCell_comp (p : GeometricMorphism.{u, u + 1} Y X)
    (p' : GeometricMorphism.{u, u + 1} Z Y) (qX : GeometricMorphism.{u, u + 1} X spaces.{u})
    (qY : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (qZ : GeometricMorphism.{u, u + 1} Z spaces.{u}) :
    shapeCell p qX qY ≫ shapeCell p' qY qZ = shapeCell (p'.comp p) qX qZ := by
  rw [shapeCell, shapeCell, comparison_comp]
  exact comparison_eq_shapeCell (p'.comp p) qX qZ _ (Iso.refl _) _

private theorem shapeCell_id (p : GeometricMorphism.{u, u + 1} X X)
    (hp : AreHomotopic p.inverseImage (𝟙 X)) (q : GeometricMorphism.{u, u + 1} X spaces.{u}) :
    shapeCell p q q = 𝟙 _ := by
  obtain ⟨e⟩ := (nonempty_oneCell_iso_iff _ _).2 hp.symm
  exact (comparison_eq_shapeCell p q q (𝟙 _) e (Bicategory.rightUnitor _)).symm.trans
    (comparison_id _)

private theorem shapeCell_unit (p : GeometricMorphism.{u, u + 1} Y X)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) (hη : η.IsUnit) :
    shapeCell p q (p.comp q) = whiskeredUnit (oneCell q.inverseImage) (oneCell q.pushforward)
      (oneCell p.inverseImage) (oneCell p.pushforward) (unitCell η) := by
  obtain ⟨adj, hadj⟩ := exists_adjunction_oneCell η hη
  have h' : (chosenAdjunction q.adjunction).comp adj = chosenAdjunction (p.comp q).adjunction :=
    adjunction_eq (p.comp q) _
  have h₁ := comparison_eq_shapeCell p q (p.comp q) _ (Iso.refl _) (Iso.refl _)
  have h₂ := comparison_unit (chosenAdjunction q.adjunction) adj _ h'.symm hadj
  exact h₁.symm.trans h₂

end Cells

private theorem twoCellEquiv_whiskeredUnit {S X Y : SSet.{u}} [S.Quasicategory] [X.Quasicategory]
    [Y.Quasicategory] (l : S ⟶ X) (r : X ⟶ S) (h : X ⟶ Y) (h' : Y ⟶ X)
    (η : 𝟙 (HoQCat.of X) ⟶ oneCell h ≫ oneCell h') :
    twoCellEquiv (l ≫ r) ((l ≫ h) ≫ h' ≫ r)
      (whiskeredUnit (oneCell l) (oneCell r) (oneCell h) (oneCell h') η) =
      (mapHomotopyCategory ((pre l).app S)).map
        ((mapHomotopyCategory ((ihom X).map r)).map (twoCellEquiv (𝟙 X) (h ≫ h') η)) := by
  have h₁ := twoCellEquiv_whiskerLeft l (g := r) (h := h ≫ h' ≫ r)
    (rightWhiskeredUnit (oneCell r) (oneCell h) (oneCell h') η)
  have h₂ : twoCellEquiv r (h ≫ h' ≫ r)
      (rightWhiskeredUnit (oneCell r) (oneCell h) (oneCell h') η) =
      𝟙 (functorClass r) ≫ twoCellEquiv (𝟙 X ≫ r) ((h ≫ h') ≫ r) (η ▷ oneCell r) ≫
        𝟙 (functorClass (h ≫ h' ≫ r)) := rfl
  have h₃ := twoCellEquiv_whiskerRight (f := 𝟙 X) (g := h ≫ h') η r
  exact (Category.comp_id _).trans (h₁.trans (congrArg _
    (h₂.trans (((Category.id_comp _).trans (Category.comp_id _)).trans h₃))))

section Maps

variable (p : GeometricMorphism.{u, u + 1} Y X) (p' : GeometricMorphism.{u, u + 1} Z Y)
  (qX : GeometricMorphism.{u, u + 1} X spaces.{u}) (qY : GeometricMorphism.{u, u + 1} Y spaces.{u})
  (qZ : GeometricMorphism.{u, u + 1} Z spaces.{u})

/-- The natural transformation `q_* q^* ⟶ q'_* q'^*` underlying the morphism of shapes. -/
def shapeClass : functorClass (qX.inverseImage ≫ qX.pushforward) ⟶
    functorClass (qY.inverseImage ≫ qY.pushforward) :=
  have := qX.sourceTopos.quasicategory_ambient
  have := qY.sourceTopos.quasicategory_ambient
  twoCellEquiv (qX.inverseImage ≫ qX.pushforward) (qY.inverseImage ≫ qY.pushforward)
    (shapeCell p qX qY)

/-- **HTT Remark 7.1.6.5.** The morphism of shapes `Sh(Y) ⟶ Sh(X)` in the homotopy category of
`Pro(𝒮)`. -/
def shapeMap : HomotopyCategory.mk (toposShape qY) ⟶ HomotopyCategory.mk (toposShape qX) :=
  proHomEquiv (isProSpace_shapeFunctor qX) (isProSpace_shapeFunctor qY) (shapeClass p qX qY)

/-- `shapeMap` is the morphism of pro-spaces which corresponds to `shapeClass` under
`proHomEquiv`. -/
theorem shapeMap_eq_proHomEquiv : shapeMap p qX qY =
    proHomEquiv (isProSpace_shapeFunctor qX) (isProSpace_shapeFunctor qY) (shapeClass p qX qY) := by
  rfl

/-- The morphism of shapes is an equivalence if and only if the underlying natural transformation
is. -/
theorem isIso_shapeMap_iff : IsIso (shapeMap p qX qY) ↔ IsIso (shapeClass p qX qY) :=
  isIso_proHomEquiv_iff _ _ _

/-- The morphism of shapes only depends on the inverse image up to homotopy. -/
theorem shapeMap_congr {p : GeometricMorphism.{u, u + 1} Y X}
    (p₁ : GeometricMorphism.{u, u + 1} Y X) (h : AreHomotopic p.inverseImage p₁.inverseImage) :
    shapeMap p qX qY = shapeMap p₁ qX qY := by
  have := qX.sourceTopos.quasicategory_ambient
  have := qY.sourceTopos.quasicategory_ambient
  obtain ⟨e⟩ := (nonempty_oneCell_iso_iff _ _).2 h
  exact congrArg (fun a ↦ proHomEquiv (isProSpace_shapeFunctor qX) (isProSpace_shapeFunctor qY)
    (twoCellEquiv (qX.inverseImage ≫ qX.pushforward) (qY.inverseImage ≫ qY.pushforward) a))
      (comparison_eq_shapeCell p₁ qX qY _ e (pullbackIso p qX qY))

/-- The natural transformations underlying the morphisms of shapes are compatible with
composition. -/
theorem shapeClass_comp :
    shapeClass p qX qY ≫ shapeClass p' qY qZ = shapeClass (p'.comp p) qX qZ := by
  have := qX.sourceTopos.quasicategory_ambient
  have := qY.sourceTopos.quasicategory_ambient
  have := qZ.sourceTopos.quasicategory_ambient
  exact (twoCellEquiv_comp (f := qX.inverseImage ≫ qX.pushforward)
    (g := qY.inverseImage ≫ qY.pushforward) (h := qZ.inverseImage ≫ qZ.pushforward)
    (shapeCell p qX qY) (shapeCell p' qY qZ)).symm.trans
      (congrArg (twoCellEquiv (qX.inverseImage ≫ qX.pushforward)
        (qZ.inverseImage ≫ qZ.pushforward)) (shapeCell_comp p p' qX qY qZ))

/-- The morphisms of shapes are compatible with composition. -/
theorem shapeMap_comp :
    shapeMap p' qY qZ ≫ shapeMap p qX qY = shapeMap (p'.comp p) qX qZ :=
  (proHomEquiv_comp _ (isProSpace_shapeFunctor qY) _ _ _).symm.trans
    (congrArg _ (shapeClass_comp p p' qX qY qZ))

/-- If the inverse image of `p : X ⟶ X` is homotopic to the identity, then the natural
transformation underlying the morphism of shapes is the identity. -/
theorem shapeClass_id {p : GeometricMorphism.{u, u + 1} X X}
    (hp : AreHomotopic p.inverseImage (𝟙 X)) : shapeClass p qX qX = 𝟙 _ := by
  have := qX.sourceTopos.quasicategory_ambient
  exact congrArg (twoCellEquiv (qX.inverseImage ≫ qX.pushforward)
    (qX.inverseImage ≫ qX.pushforward)) (shapeCell_id p hp qX)

/-- If the inverse image of `p : X ⟶ X` is homotopic to the identity, then `p` induces the identity
of the shape. -/
theorem shapeMap_id {p : GeometricMorphism.{u, u + 1} X X}
    (hp : AreHomotopic p.inverseImage (𝟙 X)) : shapeMap p qX qX = 𝟙 _ :=
  (congrArg _ (shapeClass_id qX hp)).trans (proHomEquiv_id _)

/-- **The morphism of shapes is given by the unit.** Let `η` be any unit of `p^* ⊣ p_*`. With
respect to the geometric morphisms `q` and `p ≫ q`, the morphism of shapes is
`q_* q^* ⟶ q_* p_* p^* q^*`, obtained from `η` by composition with `q^*` and `q_*`. -/
theorem shapeClass_eq_unit [X.Quasicategory] [Y.Quasicategory]
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : η.IsUnit) :
    shapeClass p qX (p.comp qX) =
      (mapHomotopyCategory ((pre qX.inverseImage).app spaces.{u})).map
        ((mapHomotopyCategory ((ihom X).map qX.pushforward)).map (unitClass η)) :=
 (congrArg (twoCellEquiv (qX.inverseImage ≫ qX.pushforward)
    ((qX.inverseImage ≫ p.inverseImage) ≫ p.pushforward ≫ qX.pushforward))
      (shapeCell_unit p qX η hη)).trans (twoCellEquiv_whiskeredUnit qX.inverseImage qX.pushforward
        p.inverseImage p.pushforward (unitCell η))

/-- **The values of the morphism of shapes.** The morphism of shapes is represented by a natural
transformation whose value at a space `K` is the map `q_* q^* K ⟶ q_* p_* p^* q^* K` obtained by
applying `q_*` to the unit of `p^* ⊣ p_*` at `q^* K`. -/
theorem exists_shapeClass_eq_homMk [X.Quasicategory] [Y.Quasicategory]
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) (hη : η.IsUnit) :
    ∃ e, HomotopyCategory.homMk e = shapeClass p qX (p.comp qX) ∧ ∀ K : spaces.{u} _⦋0⦌,
      (e.map (evalAtVertex K spaces.{u})).edge =
        ((η.component (qX.inverseImage.app (op ⦋0⦌) K)).map qX.pushforward).edge := by
  let e₀ := (η.postcompose X).component (functionSpaceVertexEquiv X X (𝟙 X))
  refine ⟨(e₀.map ((ihom X).map qX.pushforward)).map ((pre qX.inverseImage).app spaces.{u}),
    (shapeClass_eq_unit p qX η hη).symm, fun K ↦ ?_⟩
  let k := qX.inverseImage.app (op ⦋0⦌) K
  have h₁ := ConcreteCategory.congr_hom (congr_app
    (evalAtVertex_pre (C := spaces.{u}) qX.inverseImage K) (op ⦋1⦌))
      (e₀.map ((ihom X).map qX.pushforward)).edge
  have h₂ := ConcreteCategory.congr_hom (congr_app
    (ihom_map_comp_evalAtVertex k qX.pushforward) (op ⦋1⦌)) e₀.edge
  have h₃ := η.postcompose_component (functionSpaceVertexEquiv X X (𝟙 X)) k
  have h₄ : (evalAtVertex k X).app (op ⦋0⦌) (functionSpaceVertexEquiv X X (𝟙 X)) = k :=
    evalAtVertex_app_functionSpaceVertexEquiv (𝟙 X) k
  exact h₁.trans (h₂.trans (congrArg (qX.pushforward.app (op ⦋1⦌))
    (h₃.trans (congrArg (fun z ↦ (η.component z).edge) h₄))))

/-- **HTT Remark 7.1.6.5.** Let `η` be any unit of `p^* ⊣ p_*`. The morphism of shapes
`Sh(Y) ⟶ Sh(X)` with respect to the geometric morphisms `p ≫ q` and `q` corresponds to the
transformation `q_* q^* ⟶ q_* p_* p^* q^*` obtained from `η` by composition with `q^*` and `q_*`. -/
theorem shapeMap_eq_unit [X.Quasicategory] [Y.Quasicategory]
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) (hη : η.IsUnit) :
    shapeMap p qX (p.comp qX) =
      proHomEquiv (isProSpace_shapeFunctor qX) (isProSpace_shapeFunctor (p.comp qX))
        ((mapHomotopyCategory ((pre qX.inverseImage).app spaces.{u})).map
          ((mapHomotopyCategory ((ihom X).map qX.pushforward)).map (unitClass η))) :=
  congrArg _ (shapeClass_eq_unit p qX η hη)

/-- **HTT Remark 7.1.6.5, with values.** The morphism of shapes `Sh(Y) ⟶ Sh(X)` is the class of an
edge of `Pro(𝒮)` which is the opposite of a natural transformation `q_* q^* ⟶ q_* p_* p^* q^*`. The
value of this transformation at a space `K` is `q_*` of the unit of `p^* ⊣ p_*` at `q^* K`. -/
theorem exists_shapeMap_eq_homMk [X.Quasicategory] [Y.Quasicategory]
    (η : AdjunctionUnitTransformation p.inverseImage p.pushforward) (hη : η.IsUnit) :
    ∃ e, shapeMap p qX (p.comp qX) = HomotopyCategory.homMk (opEdge (proSpaceEdge
        (isProSpace_shapeFunctor qX) (isProSpace_shapeFunctor (p.comp qX)) e)) ∧
      ∀ K : spaces.{u} _⦋0⦌, (e.map (evalAtVertex K spaces.{u})).edge =
        ((η.component (qX.inverseImage.app (op ⦋0⦌) K)).map qX.pushforward).edge := by
  obtain ⟨e, he, h⟩ := exists_shapeClass_eq_homMk p qX η hη
  exact ⟨e, (congrArg _ he.symm).trans (proHomEquiv_homMk _ _ e), h⟩

end Maps

end

end HigherToposTheory.ToposShape
