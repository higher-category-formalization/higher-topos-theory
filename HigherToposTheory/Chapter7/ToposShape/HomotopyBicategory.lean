module

public import HigherToposTheory.Chapter5.ExponentialAdjunctions
public import HigherToposTheory.Chapter7.ToposShape.BicategoryCalculus
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The homotopy bicategory of ∞-categories

Mathlib defines a strict bicategory `SSet.QCat` whose objects are the quasicategories, whose 1-cells
are the maps of simplicial sets, and whose 2-cells `f ⟶ g` are the morphisms in the homotopy
category of the functor ∞-category. This file describes it in terms of `mapHomotopyCategory`.

* `twoCellEquiv f g`: the 2-cells from `f` to `g` are the morphisms
  `functorClass f ⟶ functorClass g` in the homotopy category of `Fun(A, B)`.
* `twoCellEquiv_whiskerLeft`, `twoCellEquiv_whiskerRight`: whiskering is induced by precomposition
  and postcomposition of functors.
* `exists_adjunction_oneCell`: a unit transformation of an adjunction of ∞-categories is the unit of
  an adjunction in the bicategory.
* `isIso_unitClass_of_isFullyFaithful`: the class of the unit is invertible if the left adjoint is
  fully faithful.

So statements about adjunctions in bicategories apply to ∞-categories up to homotopy.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet Bicategory
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The strict bicategory of ∞-categories, functors, and homotopy classes of natural
transformations. This is `SSet.QCat` with its bicategory structure; the synonym keeps the 2-cells
apart from other structures on `QCat`. -/
@[expose] def HoQCat : Type (u + 1) := QCat.{u}

namespace HoQCat

instance : Bicategory HoQCat.{u} := inferInstanceAs (Bicategory QCat.{u})

/-- An ∞-category as an object of the homotopy bicategory. -/
@[expose] def of (C : SSet.{u}) [h : C.Quasicategory] : HoQCat.{u} := (⟨C, h⟩ : QCat.{u})

end HoQCat

open HoQCat (of)

section TwoCells

variable {A B C D : SSet.{u}}

/-- The class of a functor in the homotopy category of the functor ∞-category. -/
abbrev functorClass (f : A ⟶ B) : ((ihom A).obj B).HomotopyCategory :=
  HomotopyCategory.mk (functionSpaceVertexEquiv A B f)

variable [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]

/-- A functor of ∞-categories as a 1-cell. -/
@[expose] def oneCell (f : A ⟶ B) : of A ⟶ of B :=
  (ObjectProperty.homMk f : (⟨A, inferInstance⟩ : QCat.{u}) ⟶ ⟨B, inferInstance⟩)

/-- Composites of 1-cells are composites of functors. -/
theorem oneCell_comp (f : A ⟶ B) (g : B ⟶ C) : oneCell (f ≫ g) = oneCell f ≫ oneCell g := rfl

/-- The identity 1-cell is the identity functor. -/
theorem oneCell_id : oneCell (𝟙 A) = 𝟙 (of A) := rfl

/-- The 2-cells between functors are the morphisms in the homotopy category of the functor
∞-category. -/
@[expose] def twoCellEquiv (f g : A ⟶ B) :
    (oneCell f ⟶ oneCell g) ≃ (functorClass f ⟶ functorClass g) where
  toFun α := CatEnrichedOrdinary.Hom.base (C := QCat.{u}) α
  invFun α := CatEnrichedOrdinary.Hom.mk (C := QCat.{u}) α
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity 2-cell is the identity morphism. -/
@[simp]
theorem twoCellEquiv_id (f : A ⟶ B) : twoCellEquiv f f (𝟙 _) = 𝟙 _ := rfl

/-- Vertical composition of 2-cells is composition in the homotopy category. -/
theorem twoCellEquiv_comp {f g h : A ⟶ B} (α : oneCell f ⟶ oneCell g) (β : oneCell g ⟶ oneCell h) :
    twoCellEquiv f h (α ≫ β) = twoCellEquiv f g α ≫ twoCellEquiv g h β := rfl

/-- Isomorphic 1-cells are the same as homotopic functors. -/
def oneCellIsoEquiv (f g : A ⟶ B) :
    (oneCell f ≅ oneCell g) ≃ (functorClass f ≅ functorClass g) where
  toFun e := ⟨twoCellEquiv _ _ e.hom, twoCellEquiv _ _ e.inv,
    congrArg (twoCellEquiv _ _) e.hom_inv_id, congrArg (twoCellEquiv _ _) e.inv_hom_id⟩
  invFun e := ⟨(twoCellEquiv _ _).symm e.hom, (twoCellEquiv _ _).symm e.inv,
    (twoCellEquiv _ _).injective e.hom_inv_id, (twoCellEquiv _ _).injective e.inv_hom_id⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two 1-cells are isomorphic if and only if the functors are homotopic. -/
theorem nonempty_oneCell_iso_iff (f g : A ⟶ B) :
    Nonempty (oneCell f ≅ oneCell g) ↔ AreHomotopic f g :=
  (oneCellIsoEquiv f g).nonempty_congr.trans (areHomotopic_iff_nonempty_iso f g).symm

end TwoCells

/-! ### Whiskering -/

section Whiskering

variable {A B C D : SSet.{u}}

private theorem unit_app_one {X : SSet.{u}} (p : 𝟙_ SSet.{u} ⟶ X) (y : (𝟙_ SSet.{u}) _⦋1⦌)
    (z : (𝟙_ SSet.{u}) _⦋0⦌) : p.app (op ⦋1⦌) y = X.σ 0 (p.app (op ⦋0⦌) z) := by
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.σ (0 : Fin 1)).op) z)
  rfl

private theorem leftUnitor_inv_whiskerRight_app {X Y Z : SSet.{u}} (p : 𝟙_ SSet.{u} ⟶ X)
    (m : X ⊗ Y ⟶ Z) (e : Y _⦋1⦌) (z : (𝟙_ SSet.{u}) _⦋0⦌) :
    ((λ_ Y).inv ≫ (p ▷ Y) ≫ m).app (op ⦋1⦌) e =
      m.app (op ⦋1⦌) (X.σ 0 (p.app (op ⦋0⦌) z), e) := by
  rw [← unit_app_one p PUnit.unit z]
  rfl

private theorem rightUnitor_inv_whiskerLeft_app {X Y Z : SSet.{u}} (p : 𝟙_ SSet.{u} ⟶ X)
    (m : Y ⊗ X ⟶ Z) (e : Y _⦋1⦌) (z : (𝟙_ SSet.{u}) _⦋0⦌) :
    ((ρ_ Y).inv ≫ (Y ◁ p) ≫ m).app (op ⦋1⦌) e =
      m.app (op ⦋1⦌) (e, X.σ 0 (p.app (op ⦋0⦌) z)) := by
  rw [← unit_app_one p PUnit.unit z]
  rfl

private def enrichedComp (A B C : SSet.{u}) :
    (ihom A).obj B ⊗ (ihom B).obj C ⟶ (ihom A).obj C :=
  eComp SSet A B C

private theorem enrichedComp_eq (A B C : SSet.{u}) :
    enrichedComp A B C = MonoidalClosed.comp A B C := by
  apply uncurry_injective
  refine Eq.trans ?_ (uncurry_curry _).symm
  rw [uncurry_eq, compTranspose_eq]
  ext n ⟨a, x, y⟩
  rfl

private theorem enrichedComp_app_left (f : A ⟶ B) (e : ((ihom B).obj C) _⦋1⦌) :
    (enrichedComp A B C).app (op ⦋1⦌)
      (((ihom A).obj B).σ 0 (functionSpaceVertexEquiv A B f), e) =
        ((pre f).app C).app (op ⦋1⦌) e := by
  have h := curry'_whiskerRight_comp (Z := C) f
  rw [← Iso.inv_comp_eq] at h
  rw [enrichedComp_eq, ← h]
  exact (leftUnitor_inv_whiskerRight_app (curry' f) (MonoidalClosed.comp A B C) e PUnit.unit).symm

private theorem enrichedComp_app_right (g : B ⟶ C) (e : ((ihom A).obj B) _⦋1⦌) :
    (enrichedComp A B C).app (op ⦋1⦌)
      (e, ((ihom B).obj C).σ 0 (functionSpaceVertexEquiv B C g)) =
        ((ihom A).map g).app (op ⦋1⦌) e := by
  have h := whiskerLeft_curry'_comp (X := A) g
  rw [← Iso.inv_comp_eq] at h
  rw [enrichedComp_eq, ← h]
  exact (rightUnitor_inv_whiskerLeft_app (curry' g) (MonoidalClosed.comp A B C) e PUnit.unit).symm

private abbrev pairing (A B C : SSet.{u}) :
    ((ihom A).obj B).HomotopyCategory × ((ihom B).obj C).HomotopyCategory ⥤
      ((ihom A).obj B ⊗ (ihom B).obj C).HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.BinaryProduct.inverse
    ((truncation 2).obj ((ihom A).obj B)) ((truncation 2).obj ((ihom B).obj C))

private theorem map_enrichedComp_left (f : A ⟶ B) {g h : B ⟶ C}
    (e : Edge (functionSpaceVertexEquiv B C g) (functionSpaceVertexEquiv B C h)) :
    (mapHomotopyCategory (enrichedComp A B C)).map ((pairing A B C).map
        (X := (functorClass f, functorClass g)) (Y := (functorClass f, functorClass h))
        (𝟙 (functorClass f), HomotopyCategory.homMk e)) =
      (HomotopyCategory.homMk (e.map ((pre f).app C)) :
        functorClass (f ≫ g) ⟶ functorClass (f ≫ h)) := by
  have h₃ := SSet.Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_id_homMk
    (X := (truncation 2).obj ((ihom A).obj B)) (functionSpaceVertexEquiv A B f)
    (Y := (truncation 2).obj ((ihom B).obj C)) e.toTruncated
  refine (congrArg (mapHomotopyCategory (enrichedComp A B C)).map h₃).trans ?_
  refine congrArg HomotopyCategory.homMk (Edge.ext ?_ : Edge.ofTruncated
    (((Truncated.Edge.id (X := (truncation 2).obj ((ihom A).obj B))
      (functionSpaceVertexEquiv A B f)).tensor e.toTruncated).map
        ((truncation 2).map (enrichedComp A B C))) = e.map ((pre f).app C))
  exact enrichedComp_app_left f e.edge

private theorem map_enrichedComp_right {f g : A ⟶ B} (h : B ⟶ C)
    (e : Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g)) :
    (mapHomotopyCategory (enrichedComp A B C)).map ((pairing A B C).map
        (X := (functorClass f, functorClass h)) (Y := (functorClass g, functorClass h))
        (HomotopyCategory.homMk e, 𝟙 (functorClass h))) =
      (HomotopyCategory.homMk (e.map ((ihom A).map h)) :
        functorClass (f ≫ h) ⟶ functorClass (g ≫ h)) := by
  have h₃ := SSet.Truncated.HomotopyCategory.BinaryProduct.inverse_map_mkHom_homMk_id
    (X := (truncation 2).obj ((ihom A).obj B)) e.toTruncated
    (Y := (truncation 2).obj ((ihom B).obj C)) (functionSpaceVertexEquiv B C h)
  refine (congrArg (mapHomotopyCategory (enrichedComp A B C)).map h₃).trans ?_
  refine congrArg HomotopyCategory.homMk (Edge.ext ?_ : Edge.ofTruncated
    ((e.toTruncated.tensor (Truncated.Edge.id (X := (truncation 2).obj ((ihom B).obj C))
      (functionSpaceVertexEquiv B C h))).map ((truncation 2).map (enrichedComp A B C))) =
        e.map ((ihom A).map h))
  exact enrichedComp_app_right h e.edge

variable [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]

omit [A.Quasicategory] in
private theorem exists_edge {f g : A ⟶ B} (α : functorClass f ⟶ functorClass g) :
    ∃ e, HomotopyCategory.homMk e = α :=
  LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom α

private def base {f g : A ⟶ B} (α : oneCell f ⟶ oneCell g) : functorClass f ⟶ functorClass g :=
  CatEnrichedOrdinary.Hom.base (C := QCat.{u}) α

private theorem base_whiskerLeft (f : A ⟶ B) {g h : B ⟶ C} (α : oneCell g ⟶ oneCell h) :
    base (f := f ≫ g) (g := f ≫ h) (oneCell f ◁ α) =
      (mapHomotopyCategory ((pre f).app C)).map (base α) := by
  obtain ⟨e, he⟩ := exists_edge (base α)
  have h₁ : base (f := f ≫ g) (g := f ≫ h) (oneCell f ◁ α) =
      𝟙 _ ≫ (eComp Cat (⟨A, inferInstance⟩ : QCat.{u}) ⟨B, inferInstance⟩
        ⟨C, inferInstance⟩).toFunctor.map (X := (functorClass f, functorClass g))
          (Y := (functorClass f, functorClass h)) (𝟙 (functorClass f), base α) ≫ 𝟙 _ := by
    rfl
  rw [h₁, ← he, Category.id_comp, Category.comp_id]
  have h₂ : (eComp Cat (⟨A, inferInstance⟩ : QCat.{u}) ⟨B, inferInstance⟩
        ⟨C, inferInstance⟩).toFunctor.map (X := (functorClass f, functorClass g))
          (Y := (functorClass f, functorClass h))
          (𝟙 (functorClass f), HomotopyCategory.homMk e) =
      (mapHomotopyCategory (eComp SSet A B C)).map
        ((SSet.Truncated.HomotopyCategory.BinaryProduct.inverse _ _).map
          (X := (functorClass f, functorClass g)) (Y := (functorClass f, functorClass h))
          (𝟙 (functorClass f), HomotopyCategory.homMk e)) := rfl
  rw [h₂]
  exact map_enrichedComp_left f e

private theorem base_whiskerRight {f g : A ⟶ B} (α : oneCell f ⟶ oneCell g) (h : B ⟶ C) :
    base (f := f ≫ h) (g := g ≫ h) (α ▷ oneCell h) =
      (mapHomotopyCategory ((ihom A).map h)).map (base α) := by
  obtain ⟨e, he⟩ := exists_edge (base α)
  have h₁ : base (f := f ≫ h) (g := g ≫ h) (α ▷ oneCell h) =
      𝟙 _ ≫ (eComp Cat (⟨A, inferInstance⟩ : QCat.{u}) ⟨B, inferInstance⟩
        ⟨C, inferInstance⟩).toFunctor.map (X := (functorClass f, functorClass h))
          (Y := (functorClass g, functorClass h)) (base α, 𝟙 (functorClass h)) ≫ 𝟙 _ := by
    rfl
  rw [h₁, ← he, Category.id_comp, Category.comp_id]
  have h₂ : (eComp Cat (⟨A, inferInstance⟩ : QCat.{u}) ⟨B, inferInstance⟩
        ⟨C, inferInstance⟩).toFunctor.map (X := (functorClass f, functorClass h))
          (Y := (functorClass g, functorClass h))
          (HomotopyCategory.homMk e, 𝟙 (functorClass h)) =
      (mapHomotopyCategory (eComp SSet A B C)).map
        ((SSet.Truncated.HomotopyCategory.BinaryProduct.inverse _ _).map
          (X := (functorClass f, functorClass h)) (Y := (functorClass g, functorClass h))
          (HomotopyCategory.homMk e, 𝟙 (functorClass h))) := rfl
  rw [h₂]
  exact map_enrichedComp_right h e

/-- Whiskering on the left is precomposition. -/
theorem twoCellEquiv_whiskerLeft (f : A ⟶ B) {g h : B ⟶ C} (α : oneCell g ⟶ oneCell h) :
    twoCellEquiv (f ≫ g) (f ≫ h) (oneCell f ◁ α) =
      (mapHomotopyCategory ((pre f).app C)).map (twoCellEquiv g h α) :=
  base_whiskerLeft f α

/-- Whiskering on the right is postcomposition. -/
theorem twoCellEquiv_whiskerRight {f g : A ⟶ B} (α : oneCell f ⟶ oneCell g) (h : B ⟶ C) :
    twoCellEquiv (f ≫ h) (g ≫ h) (α ▷ oneCell h) =
      (mapHomotopyCategory ((ihom A).map h)).map (twoCellEquiv f g α) :=
  base_whiskerRight α h

/-- The associators are identities. -/
theorem twoCellEquiv_associator {D : SSet.{u}} [D.Quasicategory] (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ D) : twoCellEquiv ((f ≫ g) ≫ h) (f ≫ g ≫ h)
      (α_ (oneCell f) (oneCell g) (oneCell h)).hom = 𝟙 _ := rfl

/-- The inverses of the associators are identities. -/
theorem twoCellEquiv_associator_inv {D : SSet.{u}} [D.Quasicategory] (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ D) : twoCellEquiv (f ≫ g ≫ h) ((f ≫ g) ≫ h)
      (α_ (oneCell f) (oneCell g) (oneCell h)).inv = 𝟙 _ := rfl

/-- The left unitors are identities. -/
theorem twoCellEquiv_leftUnitor (f : A ⟶ B) :
    twoCellEquiv (𝟙 A ≫ f) f (Bicategory.leftUnitor (oneCell f)).hom = 𝟙 _ := rfl

/-- The right unitors are identities. -/
theorem twoCellEquiv_rightUnitor_inv (f : A ⟶ B) :
    twoCellEquiv f (f ≫ 𝟙 B) (Bicategory.rightUnitor (oneCell f)).inv = 𝟙 _ := rfl

end Whiskering

/-! ### Adjunctions -/

section Adjunctions

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

/-- The morphism `𝟙 ⟶ f ≫ g` in the homotopy category of the functor ∞-category that is given by a
natural transformation. -/
@[expose] def unitClass (η : AdjunctionUnitTransformation f g) :
    functorClass (𝟙 C) ⟶ functorClass (f ≫ g) :=
  HomotopyCategory.homMk ((η.postcompose C).component (functionSpaceVertexEquiv C C (𝟙 C)))

private theorem map_pre_unitClass (η : AdjunctionUnitTransformation f g) {K : SSet.{u}}
    (k : K ⟶ C) :
    (mapHomotopyCategory ((pre k).app C)).map (unitClass η) =
      HomotopyCategory.homMk ((η.postcompose K).component (functionSpaceVertexEquiv K C k)) :=
  congrArg HomotopyCategory.homMk (Edge.ext
    (η.postcompose_component_pre k (functionSpaceVertexEquiv C C (𝟙 C))))

variable [C.Quasicategory] [D.Quasicategory]

/-- If the left adjoint is fully faithful, then the class of the unit is invertible. -/
theorem isIso_unitClass_of_isFullyFaithful (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (hf : SimplicialMap.IsFullyFaithful f) : IsIso (unitClass η) := by
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦ ?_
  exact isIso_homMk_of_edge_eq _ _
    (η.postcompose_component (functionSpaceVertexEquiv C C (𝟙 C)) k).symm
    ((η.isFullyFaithful_iff_isIso_component hη).1 hf _)

/-- The unit of an adjunction as a 2-cell. -/
@[expose] def unitCell (η : AdjunctionUnitTransformation f g) :
    𝟙 (of C) ⟶ oneCell f ≫ oneCell g :=
  (twoCellEquiv (𝟙 C) (f ≫ g)).symm (unitClass η)

private theorem twoCellEquiv_transpose (η : AdjunctionUnitTransformation f g) {K : SSet.{u}}
    [K.Quasicategory] (k : K ⟶ C) (m : K ⟶ D) (α : oneCell k ≫ oneCell f ⟶ oneCell m) :
    twoCellEquiv k (m ≫ g)
        (transpose (oneCell f) (oneCell g) (unitCell η) (oneCell k) (oneCell m) α) =
      (HomotopyCategory.homMk ((η.postcompose K).component (functionSpaceVertexEquiv K C k)) :
          functorClass k ⟶ functorClass (k ≫ f ≫ g)) ≫
        (mapHomotopyCategory ((ihom K).map g)).map (twoCellEquiv (k ≫ f) m α) := by
  refine Eq.trans ?_ (congrArg (fun a ↦ a ≫ (mapHomotopyCategory ((ihom K).map g)).map
    (twoCellEquiv (k ≫ f) m α)) (map_pre_unitClass η k))
  refine Eq.trans (b := 𝟙 (functorClass k) ≫ twoCellEquiv (k ≫ 𝟙 C) (k ≫ f ≫ g)
      (oneCell k ◁ unitCell η) ≫ 𝟙 (functorClass (k ≫ f ≫ g)) ≫
        twoCellEquiv ((k ≫ f) ≫ g) (m ≫ g) (α ▷ oneCell g)) rfl ?_
  rw [Category.id_comp, Category.id_comp]
  exact congrArg₂ (fun a b ↦ a ≫ b)
    (twoCellEquiv_whiskerLeft k (g := 𝟙 C) (h := f ≫ g) (unitCell η))
    (twoCellEquiv_whiskerRight (f := k ≫ f) (g := m) α g)

/-- **Adjunctions of ∞-categories are adjunctions in the homotopy bicategory.** -/
theorem exists_adjunction_oneCell (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    ∃ adj : oneCell f ⊣ oneCell g, adj.unit = unitCell η := by
  refine exists_adjunction_of_bijective _ _ _ fun {K} k m ↦ ?_
  have : K.obj.Quasicategory := K.property
  obtain ⟨adj, hadj⟩ := η.exists_adjunction_postcompose hη K.obj
  let k' : K.obj ⟶ C := k.hom
  let m' : K.obj ⟶ D := m.hom
  have h := ((twoCellEquiv (k' ≫ f) m').trans
    (adj.homEquiv (functorClass k') (functorClass m'))).bijective
  refine (Function.Bijective.of_comp_iff' (twoCellEquiv k' (m' ≫ g)).bijective _).1 ?_
  refine (congrArg Function.Bijective (funext fun α ↦ ?_)).mpr h
  refine (twoCellEquiv_transpose η k' m' α).trans ?_
  refine Eq.trans ?_ (adj.homEquiv_unit (functorClass k') (functorClass m')
    (twoCellEquiv (k' ≫ f) m' α)).symm
  exact congrArg (fun a ↦ a ≫ (mapHomotopyCategory ((ihom K.obj).map g)).map
    (twoCellEquiv (k' ≫ f) m' α)) (hadj _).symm

end Adjunctions

end

end HigherToposTheory.ToposShape
