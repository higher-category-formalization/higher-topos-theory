module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import Mathlib.AlgebraicTopology.ModelCategory.PathObject
public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
import LeanFormalizations.Quasicategories.KanPullbackCospans
import all HigherToposTheory.Chapter1.EnrichedDiagramFree
import all HigherToposTheory.Chapter1.CoherentRealizationComponents
import all HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter1.SimplicialNerveFibrations
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.IsofibrationEquivalenceCriterion
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import Mathlib.Logic.Small.Set

/-!
# Weak-equivalence spans of a simplicial chunk

The span category and the two projections of HTT Notation A.3.4.7, with the
path-object argument of [Theorem A.3.4.8, pp. 886–888](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=904). The bifibrant subcategory has the
original simplicial enrichment. The chosen product-map factorizations are
the part of the chunk structure used in this construction.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open Opposite
open scoped SSet.modelCategoryQuillen

universe s a h

namespace HigherToposTheory.EnrichedChunkPathObject

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]

/-- Two arrows in the full subcategory on `U`, pointing out of their common apex. -/
structure Span (U : ObjectProperty A) where
  apex : U.FullSubcategory
  left : U.FullSubcategory
  right : U.FullSubcategory
  l : apex.obj ⟶ left.obj
  r : apex.obj ⟶ right.obj

namespace Span

variable {U : ObjectProperty A}

abbrev ApexHom (X Y : Span U) := X.apex.obj ⟶[SSet.{s}] Y.apex.obj
abbrev LeftHom (X Y : Span U) := X.left.obj ⟶[SSet.{s}] Y.left.obj
abbrev RightHom (X Y : Span U) := X.right.obj ⟶[SSet.{s}] Y.right.obj

/-- The source of the endpoint comparison. -/
abbrev EndHom (X Y : Span U) := X.LeftHom Y ⊗ X.RightHom Y

/-- Both naturality squares have the same pair of target hom objects. -/
abbrev CrossHom (X Y : Span U) :=
  (X.apex.obj ⟶[SSet.{s}] Y.left.obj) ⊗ (X.apex.obj ⟶[SSet.{s}] Y.right.obj)

def post (X Y : Span U) : X.ApexHom Y ⟶ X.CrossHom Y :=
  lift (eHomWhiskerLeft SSet.{s} X.apex.obj Y.l)
    (eHomWhiskerLeft SSet.{s} X.apex.obj Y.r)

def pre (X Y : Span U) : X.EndHom Y ⟶ X.CrossHom Y :=
  eHomWhiskerRight SSet.{s} X.l Y.left.obj ⊗ₘ eHomWhiskerRight SSet.{s} X.r Y.right.obj

/-- A parametrized map of spans consists of three maps with two naturality squares. -/
abbrev Hom (X Y : Span U) := pullback (post X Y) (pre X Y)

abbrev apexMap (X Y : Span U) : Hom X Y ⟶ X.ApexHom Y := pullback.fst _ _
abbrev endMap (X Y : Span U) : Hom X Y ⟶ X.EndHom Y := pullback.snd _ _
abbrev leftMap (X Y : Span U) : Hom X Y ⟶ X.LeftHom Y := endMap X Y ≫ fst _ _
abbrev rightMap (X Y : Span U) : Hom X Y ⟶ X.RightHom Y := endMap X Y ≫ snd _ _

@[reassoc]
theorem comm_left (X Y : Span U) :
    apexMap X Y ≫ eHomWhiskerLeft SSet.{s} X.apex.obj Y.l =
      leftMap X Y ≫ eHomWhiskerRight SSet.{s} X.l Y.left.obj := by
  have e := pullback.condition_assoc (f := post X Y) (g := pre X Y) (fst _ _)
  rw [Category.assoc]
  rw [post, pre, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.tensorHom_fst] at e
  exact e

@[reassoc]
theorem comm_right (X Y : Span U) :
    apexMap X Y ≫ eHomWhiskerLeft SSet.{s} X.apex.obj Y.r =
      rightMap X Y ≫ eHomWhiskerRight SSet.{s} X.r Y.right.obj := by
  have e := pullback.condition_assoc (f := post X Y) (g := pre X Y) (snd _ _)
  rw [Category.assoc]
  rw [post, pre, CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.tensorHom_snd] at e
  exact e

theorem hom_ext {K : SSet.{s}} {X Y : Span U} {f g : K ⟶ Hom X Y}
    (ha : f ≫ apexMap X Y = g ≫ apexMap X Y)
    (hl : f ≫ leftMap X Y = g ≫ leftMap X Y)
    (hr : f ≫ rightMap X Y = g ≫ rightMap X Y) : f = g := by
  apply pullback.hom_ext ha
  apply CartesianMonoidalCategory.hom_ext <;> simpa only [Category.assoc]

/-- Assemble the three components of a parametrized map of spans. -/
def homLift {K : SSet.{s}} {X Y : Span U}
    (a : K ⟶ X.ApexHom Y) (l : K ⟶ X.LeftHom Y) (r : K ⟶ X.RightHom Y)
    (hl : a ≫ eHomWhiskerLeft SSet.{s} X.apex.obj Y.l =
      l ≫ eHomWhiskerRight SSet.{s} X.l Y.left.obj)
    (hr : a ≫ eHomWhiskerLeft SSet.{s} X.apex.obj Y.r =
      r ≫ eHomWhiskerRight SSet.{s} X.r Y.right.obj) : K ⟶ Hom X Y :=
  pullback.lift a (lift l r) (by
    apply CartesianMonoidalCategory.hom_ext
    · simpa [post, pre, CartesianMonoidalCategory.tensorHom_fst] using hl
    · simpa [post, pre, CartesianMonoidalCategory.tensorHom_snd] using hr)

@[reassoc (attr := simp)]
theorem homLift_apex {K : SSet.{s}} {X Y : Span U} (a : K ⟶ X.ApexHom Y)
    (l : K ⟶ X.LeftHom Y) (r : K ⟶ X.RightHom Y) (hl hr) :
    homLift a l r hl hr ≫ apexMap X Y = a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem homLift_left {K : SSet.{s}} {X Y : Span U} (a : K ⟶ X.ApexHom Y)
    (l : K ⟶ X.LeftHom Y) (r : K ⟶ X.RightHom Y) (hl hr) :
    homLift a l r hl hr ≫ leftMap X Y = l := by simp [homLift]

@[reassoc (attr := simp)]
theorem homLift_right {K : SSet.{s}} {X Y : Span U} (a : K ⟶ X.ApexHom Y)
    (l : K ⟶ X.LeftHom Y) (r : K ⟶ X.RightHom Y) (hl hr) :
    homLift a l r hl hr ≫ rightMap X Y = r := by simp [homLift]

@[reassoc (attr := simp)]
theorem unit_post {X Y : A} (f : X ⟶ Y) :
    eId SSet.{s} X ≫ eHomWhiskerLeft SSet.{s} X f = eHomEquiv SSet.{s} f := by
  have e := eHomEquiv_comp SSet.{s} (𝟙 X) f
  rw [Category.id_comp, eHomEquiv_id, tensorHom_def, Category.assoc, unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc] at e
  exact e.symm

@[reassoc (attr := simp)]
theorem unit_pre {X Y : A} (f : X ⟶ Y) :
    eId SSet.{s} Y ≫ eHomWhiskerRight SSet.{s} f Y = eHomEquiv SSet.{s} f := by
  have e := eHomEquiv_comp SSet.{s} f (𝟙 Y)
  rw [Category.comp_id, eHomEquiv_id, tensorHom_def', Category.assoc,
    ← leftUnitor_inv_naturality_assoc] at e
  exact e.symm

def id (X : Span U) : 𝟙_ SSet.{s} ⟶ Hom X X :=
  homLift (eId _ X.apex.obj) (eId _ X.left.obj) (eId _ X.right.obj) (by simp) (by simp)

theorem compose_naturality {K L : SSet.{s}} {X Y Z X' Y' Z' : A}
    (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z')
    (a : K ⟶ (X ⟶[SSet.{s}] Y)) (b : L ⟶ (Y ⟶[SSet.{s}] Z))
    (a' : K ⟶ (X' ⟶[SSet.{s}] Y')) (b' : L ⟶ (Y' ⟶[SSet.{s}] Z'))
    (ha : a ≫ eHomWhiskerLeft SSet.{s} X g = a' ≫ eHomWhiskerRight SSet.{s} f Y')
    (hb : b ≫ eHomWhiskerLeft SSet.{s} Y k = b' ≫ eHomWhiskerRight SSet.{s} g Z') :
    (a ⊗ₘ b) ≫ eComp SSet.{s} X Y Z ≫ eHomWhiskerLeft SSet.{s} X k =
      (a' ⊗ₘ b') ≫ eComp SSet.{s} X' Y' Z' ≫ eHomWhiskerRight SSet.{s} f Z' := by
  have hm :
      (𝟙 _ ⊗ₘ eHomWhiskerRight SSet.{s} g Z') ≫ eComp SSet.{s} X Y Z' =
        (eHomWhiskerLeft SSet.{s} X g ⊗ₘ 𝟙 _) ≫ eComp SSet.{s} X Y' Z' := by
    rw [id_tensorHom, tensorHom_id, EnrichedFunctorCategory.eComp_middle]
  rw [eComp_eHomWhiskerLeft, eComp_eHomWhiskerRight, ← id_tensorHom,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.comp_id, hb, ← Category.comp_id a,
    ← tensorHom_comp_tensorHom_assoc, hm, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, ha]

def comp (X Y Z : Span U) : Hom X Y ⊗ Hom Y Z ⟶ Hom X Z :=
  homLift ((apexMap X Y ⊗ₘ apexMap Y Z) ≫ eComp _ _ _ _)
    ((leftMap X Y ⊗ₘ leftMap Y Z) ≫ eComp _ _ _ _)
    ((rightMap X Y ⊗ₘ rightMap Y Z) ≫ eComp _ _ _ _)
    (compose_naturality X.l Y.l Z.l _ _ _ _ (comm_left X Y) (comm_left Y Z))
    (compose_naturality X.r Y.r Z.r _ _ _ _ (comm_right X Y) (comm_right Y Z))

@[reassoc (attr := simp)]
theorem comp_apex (X Y Z : Span U) :
    comp X Y Z ≫ apexMap X Z =
      (apexMap X Y ⊗ₘ apexMap Y Z) ≫ eComp _ _ _ _ := homLift_apex ..

@[reassoc (attr := simp)]
theorem comp_left (X Y Z : Span U) :
    comp X Y Z ≫ leftMap X Z =
      (leftMap X Y ⊗ₘ leftMap Y Z) ≫ eComp _ _ _ _ := homLift_left ..

@[reassoc (attr := simp)]
theorem comp_right (X Y Z : Span U) :
    comp X Y Z ≫ rightMap X Z =
      (rightMap X Y ⊗ₘ rightMap Y Z) ≫ eComp _ _ _ _ := homLift_right ..

@[reassoc (attr := simp)]
theorem id_apex (X : Span U) : id X ≫ apexMap X X = eId _ X.apex.obj :=
  homLift_apex ..

@[reassoc (attr := simp)]
theorem id_left (X : Span U) : id X ≫ leftMap X X = eId _ X.left.obj :=
  homLift_left ..

@[reassoc (attr := simp)]
theorem id_right (X : Span U) : id X ≫ rightMap X X = eId _ X.right.obj :=
  homLift_right ..

instance : EnrichedCategory SSet.{s} (Span U) where
  Hom := Hom
  id := id
  comp := comp
  id_comp X Y := by
    apply hom_ext <;>
      simp only [Category.assoc, comp_apex, comp_left, comp_right] <;>
      apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;> intro p
    · have e := congr($(id_apex X).app n PUnit.unit)
      change (apexMap X X).app n ((id X).app n PUnit.unit) =
        (eId SSet.{s} X.apex.obj).app n PUnit.unit at e
      change (eComp SSet.{s} X.apex.obj X.apex.obj Y.apex.obj).app n
        ((apexMap X X).app n ((id X).app n PUnit.unit), (apexMap X Y).app n p) = (apexMap X Y).app n p
      rw [e]
      exact congr($(e_id_comp SSet.{s} X.apex.obj Y.apex.obj).app n ((apexMap X Y).app n p))
    · have e := congr($(id_left X).app n PUnit.unit)
      change (leftMap X X).app n ((id X).app n PUnit.unit) =
        (eId SSet.{s} X.left.obj).app n PUnit.unit at e
      change (eComp SSet.{s} X.left.obj X.left.obj Y.left.obj).app n
        ((leftMap X X).app n ((id X).app n PUnit.unit), (leftMap X Y).app n p) = (leftMap X Y).app n p
      rw [e]
      exact congr($(e_id_comp SSet.{s} X.left.obj Y.left.obj).app n ((leftMap X Y).app n p))
    · have e := congr($(id_right X).app n PUnit.unit)
      change (rightMap X X).app n ((id X).app n PUnit.unit) =
        (eId SSet.{s} X.right.obj).app n PUnit.unit at e
      change (eComp SSet.{s} X.right.obj X.right.obj Y.right.obj).app n
        ((rightMap X X).app n ((id X).app n PUnit.unit), (rightMap X Y).app n p) = (rightMap X Y).app n p
      rw [e]
      exact congr($(e_id_comp SSet.{s} X.right.obj Y.right.obj).app n ((rightMap X Y).app n p))
  comp_id X Y := by
    apply hom_ext <;>
      simp only [Category.assoc, comp_apex, comp_left, comp_right] <;>
      apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;> intro p
    · have e := congr($(id_apex Y).app n PUnit.unit)
      change (apexMap Y Y).app n ((id Y).app n PUnit.unit) =
        (eId SSet.{s} Y.apex.obj).app n PUnit.unit at e
      change (eComp SSet.{s} X.apex.obj Y.apex.obj Y.apex.obj).app n
        ((apexMap X Y).app n p, (apexMap Y Y).app n ((id Y).app n PUnit.unit)) = (apexMap X Y).app n p
      rw [e]
      exact congr($(e_comp_id SSet.{s} X.apex.obj Y.apex.obj).app n ((apexMap X Y).app n p))
    · have e := congr($(id_left Y).app n PUnit.unit)
      change (leftMap Y Y).app n ((id Y).app n PUnit.unit) =
        (eId SSet.{s} Y.left.obj).app n PUnit.unit at e
      change (eComp SSet.{s} X.left.obj Y.left.obj Y.left.obj).app n
        ((leftMap X Y).app n p, (leftMap Y Y).app n ((id Y).app n PUnit.unit)) = (leftMap X Y).app n p
      rw [e]
      exact congr($(e_comp_id SSet.{s} X.left.obj Y.left.obj).app n ((leftMap X Y).app n p))
    · have e := congr($(id_right Y).app n PUnit.unit)
      change (rightMap Y Y).app n ((id Y).app n PUnit.unit) =
        (eId SSet.{s} Y.right.obj).app n PUnit.unit at e
      change (eComp SSet.{s} X.right.obj Y.right.obj Y.right.obj).app n
        ((rightMap X Y).app n p, (rightMap Y Y).app n ((id Y).app n PUnit.unit)) = (rightMap X Y).app n p
      rw [e]
      exact congr($(e_comp_id SSet.{s} X.right.obj Y.right.obj).app n ((rightMap X Y).app n p))
  assoc W X Y Z := by
    apply hom_ext <;>
      simp only [Category.assoc, comp_apex, comp_left, comp_right] <;>
      apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;> intro p
    · have e₁ := congr($(comp_apex W X Y).app n (p.1, p.2.1))
      have e₂ := congr($(comp_apex X Y Z).app n (p.2.1, p.2.2))
      change (apexMap W Y).app n ((comp W X Y).app n (p.1, p.2.1)) =
        (eComp SSet.{s} W.apex.obj X.apex.obj Y.apex.obj).app n
          ((apexMap W X).app n p.1, (apexMap X Y).app n p.2.1) at e₁
      change (apexMap X Z).app n ((comp X Y Z).app n (p.2.1, p.2.2)) =
        (eComp SSet.{s} X.apex.obj Y.apex.obj Z.apex.obj).app n
          ((apexMap X Y).app n p.2.1, (apexMap Y Z).app n p.2.2) at e₂
      change (eComp SSet.{s} W.apex.obj Y.apex.obj Z.apex.obj).app n
          ((apexMap W Y).app n ((comp W X Y).app n (p.1, p.2.1)), (apexMap Y Z).app n p.2.2) =
        (eComp SSet.{s} W.apex.obj X.apex.obj Z.apex.obj).app n
          ((apexMap W X).app n p.1, (apexMap X Z).app n ((comp X Y Z).app n (p.2.1, p.2.2)))
      rw [e₁, e₂]
      exact congr($(e_assoc SSet.{s} W.apex.obj X.apex.obj Y.apex.obj Z.apex.obj).app n
        ((apexMap W X).app n p.1, (apexMap X Y).app n p.2.1, (apexMap Y Z).app n p.2.2))
    · have e₁ := congr($(comp_left W X Y).app n (p.1, p.2.1))
      have e₂ := congr($(comp_left X Y Z).app n (p.2.1, p.2.2))
      change (leftMap W Y).app n ((comp W X Y).app n (p.1, p.2.1)) =
        (eComp SSet.{s} W.left.obj X.left.obj Y.left.obj).app n
          ((leftMap W X).app n p.1, (leftMap X Y).app n p.2.1) at e₁
      change (leftMap X Z).app n ((comp X Y Z).app n (p.2.1, p.2.2)) =
        (eComp SSet.{s} X.left.obj Y.left.obj Z.left.obj).app n
          ((leftMap X Y).app n p.2.1, (leftMap Y Z).app n p.2.2) at e₂
      change (eComp SSet.{s} W.left.obj Y.left.obj Z.left.obj).app n
          ((leftMap W Y).app n ((comp W X Y).app n (p.1, p.2.1)), (leftMap Y Z).app n p.2.2) =
        (eComp SSet.{s} W.left.obj X.left.obj Z.left.obj).app n
          ((leftMap W X).app n p.1, (leftMap X Z).app n ((comp X Y Z).app n (p.2.1, p.2.2)))
      rw [e₁, e₂]
      exact congr($(e_assoc SSet.{s} W.left.obj X.left.obj Y.left.obj Z.left.obj).app n
        ((leftMap W X).app n p.1, (leftMap X Y).app n p.2.1, (leftMap Y Z).app n p.2.2))
    · have e₁ := congr($(comp_right W X Y).app n (p.1, p.2.1))
      have e₂ := congr($(comp_right X Y Z).app n (p.2.1, p.2.2))
      change (rightMap W Y).app n ((comp W X Y).app n (p.1, p.2.1)) =
        (eComp SSet.{s} W.right.obj X.right.obj Y.right.obj).app n
          ((rightMap W X).app n p.1, (rightMap X Y).app n p.2.1) at e₁
      change (rightMap X Z).app n ((comp X Y Z).app n (p.2.1, p.2.2)) =
        (eComp SSet.{s} X.right.obj Y.right.obj Z.right.obj).app n
          ((rightMap X Y).app n p.2.1, (rightMap Y Z).app n p.2.2) at e₂
      change (eComp SSet.{s} W.right.obj Y.right.obj Z.right.obj).app n
          ((rightMap W Y).app n ((comp W X Y).app n (p.1, p.2.1)), (rightMap Y Z).app n p.2.2) =
        (eComp SSet.{s} W.right.obj X.right.obj Z.right.obj).app n
          ((rightMap W X).app n p.1, (rightMap X Z).app n ((comp X Y Z).app n (p.2.1, p.2.2)))
      rw [e₁, e₂]
      exact congr($(e_assoc SSet.{s} W.right.obj X.right.obj Y.right.obj Z.right.obj).app n
        ((rightMap W X).app n p.1, (rightMap X Y).app n p.2.1, (rightMap Y Z).app n p.2.2))

/-- Evaluation at the apex with its original enriched hom. -/
def apexFunctor : EnrichedFunctor SSet.{s} (Span U) U.FullSubcategory where
  obj := Span.apex
  map := apexMap
  map_id := id_apex
  map_comp := comp_apex

/-- Evaluation at the left endpoint with its original enriched hom. -/
def leftFunctor : EnrichedFunctor SSet.{s} (Span U) U.FullSubcategory where
  obj := Span.left
  map := leftMap
  map_id := id_left
  map_comp := comp_left

/-- Evaluation at the right endpoint with its original enriched hom. -/
def rightFunctor : EnrichedFunctor SSet.{s} (Span U) U.FullSubcategory where
  obj := Span.right
  map := rightMap
  map_id := id_right
  map_comp := comp_right

/-- A constant span on an object has both legs equal to the identity. -/
def diagonal (U : ObjectProperty A) : EnrichedFunctor SSet.{s} U.FullSubcategory (Span U) where
  obj X := ⟨X, X, X, 𝟙 _, 𝟙 _⟩
  map X Y := homLift (𝟙 (X.obj ⟶[SSet.{s}] Y.obj))
    (𝟙 (X.obj ⟶[SSet.{s}] Y.obj)) (𝟙 (X.obj ⟶[SSet.{s}] Y.obj))
    (by simp) (by simp)
  map_id X := by
    change _ ≫ _ = Span.id _
    apply hom_ext <;> simp only [Category.assoc, homLift_apex, homLift_left, homLift_right,
      id_apex, id_left, id_right] <;> rfl
  map_comp X Y Z := by
    change _ ≫ _ = (_ ⊗ₘ _) ≫ Span.comp _ _ _
    apply hom_ext <;>
      simp only [Category.assoc, homLift_apex, homLift_left, homLift_right, comp_apex,
        comp_left, comp_right, tensorHom_comp_tensorHom_assoc] <;>
      rfl

end Span

section Chunk

variable [ModelCategory A] {U : ObjectProperty A}

/-- The actual joint map to the product in the ambient model category. -/
abbrev Span.joint (X : Span U) : X.apex.obj ⟶ X.left.obj ⨯ X.right.obj :=
  prod.lift X.l X.r

/-- The selected binary case of the enriched factorization of HTT A.3.4.1(a). -/
structure ProductFactorization (U : ObjectProperty A) where
  apex : EnrichedFunctor SSet.{s} (Span U) U.FullSubcategory
  i (X : Span U) : X.apex.obj ⟶ (apex.obj X).obj
  p (X : Span U) : (apex.obj X).obj ⟶ X.left.obj ⨯ X.right.obj
  fac (X : Span U) : i X ≫ p X = X.joint
  trivial_i (X : Span U) : trivialCofibrations A (i X)
  fibration_p (X : Span U) : Fibration (p X)
  natural_i (X Y : Span U) :
    Span.apexMap X Y ≫ eHomWhiskerLeft SSet.{s} X.apex.obj (i Y) =
      apex.map X Y ≫ eHomWhiskerRight SSet.{s} (i X) (apex.obj Y).obj
  natural_left (X Y : Span U) :
    apex.map X Y ≫ eHomWhiskerLeft SSet.{s} (apex.obj X).obj (p Y ≫ prod.fst) =
      Span.leftMap X Y ≫ eHomWhiskerRight SSet.{s} (p X ≫ prod.fst) Y.left.obj
  natural_right (X Y : Span U) :
    apex.map X Y ≫ eHomWhiskerLeft SSet.{s} (apex.obj X).obj (p Y ≫ prod.snd) =
      Span.rightMap X Y ≫ eHomWhiskerRight SSet.{s} (p X ≫ prod.snd) Y.right.obj

namespace ProductFactorization

variable (F : ProductFactorization.{s} U)

/-- Replace the apex by the chosen factorization while retaining the endpoints. -/
def replace : EnrichedFunctor SSet.{s} (Span U) (Span U) where
  obj X := ⟨F.apex.obj X, X.left, X.right, F.p X ≫ prod.fst, F.p X ≫ prod.snd⟩
  map X Y := Span.homLift (F.apex.map X Y) (Span.leftMap X Y) (Span.rightMap X Y)
    (F.natural_left X Y) (F.natural_right X Y)
  map_id X := by
    change Span.id X ≫ _ = Span.id _
    apply Span.hom_ext <;> simp only [Category.assoc, Span.homLift_apex, Span.homLift_left,
      Span.homLift_right, Span.id_apex, Span.id_left, Span.id_right]
    exact F.apex.map_id X
  map_comp X Y Z := by
    change Span.comp X Y Z ≫ _ = (_ ⊗ₘ _) ≫ Span.comp _ _ _
    apply Span.hom_ext <;>
      simp only [Category.assoc, Span.homLift_apex, Span.homLift_left, Span.homLift_right,
        Span.comp_apex, Span.comp_left, Span.comp_right, tensorHom_comp_tensorHom_assoc]
    exact F.apex.map_comp X Y Z

@[simp]
theorem replace_joint (X : Span U) : (F.replace.obj X).joint = F.p X := by
  apply prod.hom_ext <;> simp [replace]

end ProductFactorization

/-- The full subcategory of the chunk on the bifibrant objects. -/
abbrev BifibrantChunk (U : ObjectProperty A) :=
  (StrictSimplicialDiagrams.bifibrantObjects U).FullSubcategory

/-- HTT A.3.4.7, as a predicate on the literal spans in the chunk. -/
def IsPath (X : Span U) : Prop :=
  (IsCofibrant X.apex.obj ∧ IsFibrant X.apex.obj) ∧
  (IsCofibrant X.left.obj ∧ IsFibrant X.left.obj) ∧
  (IsCofibrant X.right.obj ∧ IsFibrant X.right.obj) ∧
  WeakEquivalence X.l ∧ WeakEquivalence X.r ∧ Fibration X.joint

/-- All weak-equivalence spans of bifibrant objects with fibrant joint map. -/
abbrev Paths (U : ObjectProperty A) := {X : Span U // IsPath X}

instance : EnrichedCategory SSet.{s} (Paths U) where
  Hom X Y := Span.Hom X.val Y.val
  id X := Span.id X.val
  comp X Y Z := Span.comp X.val Y.val Z.val
  id_comp X Y := e_id_comp SSet.{s} X.val Y.val
  comp_id X Y := e_comp_id SSet.{s} X.val Y.val
  assoc W X Y Z := e_assoc SSet.{s} W.val X.val Y.val Z.val

abbrev Paths.left (X : Paths U) : BifibrantChunk U :=
  ⟨X.val.left.obj, X.val.left.property, X.property.2.1⟩

abbrev Paths.right (X : Paths U) : BifibrantChunk U :=
  ⟨X.val.right.obj, X.val.right.property, X.property.2.2.1⟩

/-- The endpoint `π` of HTT A.3.4.7. -/
def leftEndpoint : EnrichedFunctor SSet.{s} (Paths U) (BifibrantChunk U) where
  obj := Paths.left
  map X Y := Span.leftMap X.val Y.val
  map_id X := Span.id_left X.val
  map_comp X Y Z := Span.comp_left X.val Y.val Z.val

/-- The endpoint `π'` of HTT A.3.4.7. -/
def rightEndpoint : EnrichedFunctor SSet.{s} (Paths U) (BifibrantChunk U) where
  obj := Paths.right
  map X Y := Span.rightMap X.val Y.val
  map_id X := Span.id_right X.val
  map_comp X Y Z := Span.comp_right X.val Y.val Z.val

theorem ProductFactorization.isPath_replace (F : ProductFactorization.{s} U) (X : Span U)
    (ha : IsCofibrant X.apex.obj)
    (hl : IsCofibrant X.left.obj ∧ IsFibrant X.left.obj)
    (hr : IsCofibrant X.right.obj ∧ IsFibrant X.right.obj)
    (wl : WeakEquivalence X.l) (wr : WeakEquivalence X.r) : IsPath (F.replace.obj X) := by
  let : IsCofibrant X.apex.obj := ha
  let : IsFibrant X.left.obj := hl.2
  let : IsFibrant X.right.obj := hr.2
  let : Cofibration (F.i X) := (cofibration_iff _).2 (F.trivial_i X).1
  let : WeakEquivalence (F.i X) := (weakEquivalence_iff _).2 (F.trivial_i X).2
  let : Fibration (F.p X) := F.fibration_p X
  have h₁ : F.i X ≫ (F.p X ≫ prod.fst) = X.l := by rw [← Category.assoc, F.fac, prod.lift_fst]
  have h₂ : F.i X ≫ (F.p X ≫ prod.snd) = X.r := by rw [← Category.assoc, F.fac, prod.lift_snd]
  refine ⟨⟨isCofibrant_of_cofibration (F.i X), ?_⟩, hl, hr, ?_, ?_, ?_⟩
  · let : IsFibrant (X.left.obj ⨯ X.right.obj) :=
      isFibrant_of_fibration (prod.fst : X.left.obj ⨯ X.right.obj ⟶ X.left.obj)
    exact isFibrant_of_fibration (F.p X)
  · exact (weakEquivalence_precomp_iff (F.i X) _).1 (h₁ ▸ wl)
  · exact (weakEquivalence_precomp_iff (F.i X) _).1 (h₂ ▸ wr)
  · rw [F.replace_joint]
    infer_instance

/-- The section `τ`, obtained from the chosen enriched factorization of the diagonal. -/
def sectionFunctor (F : ProductFactorization.{s} U) :
    EnrichedFunctor SSet.{s} (BifibrantChunk U) (Paths U) :=
  let inc := StrictSimplicialDiagrams.fullInclusion
    (show StrictSimplicialDiagrams.bifibrantObjects U ≤ U from fun _ hx ↦ hx.1)
  let G := (inc.comp SSet.{s} (Span.diagonal U)).comp SSet.{s} F.replace
  { obj X := ⟨G.obj X, F.isPath_replace _ X.property.2.1 X.property.2 X.property.2
      (inferInstanceAs (WeakEquivalence (𝟙 X.obj))) (inferInstanceAs (WeakEquivalence (𝟙 X.obj)))⟩
    map := G.map
    map_id := G.map_id
    map_comp := G.map_comp }

@[simp]
theorem section_left (F : ProductFactorization.{s} U) :
    (sectionFunctor F).comp SSet.{s} leftEndpoint = EnrichedFunctor.id _ (BifibrantChunk U) := by
  apply EnrichedFunctor.ext _ (fun X ↦ by rfl)
  intro X Y
  simp [EnrichedFunctor.comp, sectionFunctor, ProductFactorization.replace, Span.diagonal,
    StrictSimplicialDiagrams.fullInclusion, leftEndpoint]
  rfl

@[simp]
theorem section_right (F : ProductFactorization.{s} U) :
    (sectionFunctor F).comp SSet.{s} rightEndpoint = EnrichedFunctor.id _ (BifibrantChunk U) := by
  apply EnrichedFunctor.ext _ (fun X ↦ by rfl)
  intro X Y
  simp [EnrichedFunctor.comp, sectionFunctor, ProductFactorization.replace, Span.diagonal,
    StrictSimplicialDiagrams.fullInclusion, rightEndpoint]
  rfl

/-- The span factorization of the diagonal on a bifibrant object. -/
abbrev diagonalSpan (X : BifibrantChunk U) : Span U :=
  (Span.diagonal U).obj ⟨X.obj, X.property.1⟩

theorem section_factorization (F : ProductFactorization.{s} U) (X : BifibrantChunk U) :
    F.i (diagonalSpan X) ≫ ((sectionFunctor F).obj X).val.joint =
      prod.lift (𝟙 X.obj) (𝟙 X.obj) := by
  change F.i (diagonalSpan X) ≫ (F.replace.obj (diagonalSpan X)).joint = _
  rw [F.replace_joint, F.fac]
  rfl

end Chunk

section MappingSpaces

open MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

attribute [local instance] kanQuillenModelCategory

variable [ModelCategory A] {U : ObjectProperty A}
variable (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
variable (hT : T.IsModelCompatible)

/-- The parametrized tensor adjunction for the original enriched bifunctor. -/
def tensorHomAdjunction : T.tensorBifunctor ⊣₂ eHomFunctor SSet.{s} A :=
  ParametrizedAdjunction.mk' T.tensorParameterAdjunction (by
    intro X Y f K Z g
    simp only [EnrichedTensors.tensorParameterAdjunction, Adjunction.adjunctionOfEquivLeft,
      Adjunction.mkOfHomEquiv_homEquiv]
    change T.tensor Y K ⟶ Z at g
    change T.homEquiv X K Z (T.coefficientMap f K ≫ g) =
      T.homEquiv Y K Z g ≫ eHomWhiskerRight SSet.{s} f Z
    rw [T.homEquiv_apply, eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc,
      ← eHom_whisker_exchange, ← T.homEquiv_apply_assoc])

include R hT in
theorem post_fibration (X : A) [IsCofibrant X] {Y Z : A} (p : Y ⟶ Z) [Fibration p] :
    Fibration (eHomWhiskerLeft SSet.{s} X p) := by
  apply (fibration_iff _).2
  rw [← trivialCofibrations_rlp]
  intro K L j hj
  let (M : SSet.{s}) : (T.tensorBifunctor.flip.obj M).IsLeftAdjoint :=
    (R.tensorCotensorAdjunction T M).isLeftAdjoint
  let P := Functor.PushoutObjObj.ofIsInitialLeft T.tensorBifunctor (initial.to X) j initialIsInitial
  have h := hT (initial.to X) j P (mem_cofibrations _) hj.1
  exact ((T.tensorParameterAdjunction X).hasLiftingProperty_iff j p).1
    (hasLiftingProperty_of_wfs (W₁ := trivialCofibrations A) _ _
      ⟨h.1, h.2 (Or.inr hj.2)⟩ (mem_fibrations p))

include R hT in
theorem post_trivialFibration (X : A) [IsCofibrant X] {Y Z : A} (p : Y ⟶ Z)
    [Fibration p] [WeakEquivalence p] :
    trivialFibrations SSet.{s} (eHomWhiskerLeft SSet.{s} X p) := by
  rw [← cofibrations_rlp]
  intro K L j hj
  let (M : SSet.{s}) : (T.tensorBifunctor.flip.obj M).IsLeftAdjoint :=
    (R.tensorCotensorAdjunction T M).isLeftAdjoint
  let P := Functor.PushoutObjObj.ofIsInitialLeft T.tensorBifunctor (initial.to X) j initialIsInitial
  exact ((T.tensorParameterAdjunction X).hasLiftingProperty_iff j p).1
    (hasLiftingProperty_of_wfs (W₂ := trivialFibrations A) _ _
      (hT (initial.to X) j P (mem_cofibrations _) hj).1 (mem_trivialFibrations p))

include hT in
theorem pre_trivialFibration {X Y : A} (i : X ⟶ Y) [Cofibration i] [WeakEquivalence i]
    (Z : A) [IsFibrant Z] :
    trivialFibrations SSet.{s} (eHomWhiskerRight SSet.{s} i Z) := by
  rw [← cofibrations_rlp]
  intro K L j hj
  let P := Functor.PushoutObjObj.ofHasPushout T.tensorBifunctor i j
  let (W : Aᵒᵖ) : ((eHomFunctor SSet.{s} A).obj W).IsRightAdjoint :=
    (T.tensorParameterAdjunction W.unop).isRightAdjoint
  let Q := Functor.PullbackObjObj.ofIsTerminal (eHomFunctor SSet.{s} A) i (terminal.from Z)
    terminalIsTerminal
  have h := hT i j P (mem_cofibrations i) hj
  exact ((tensorHomAdjunction T).hasLiftingProperty_iff P Q).1
    (hasLiftingProperty_of_wfs (W₁ := trivialCofibrations A) _ _
      ⟨h.1, h.2 (Or.inl (mem_weakEquivalences i))⟩ (mem_fibrations _))

include hT in
theorem pre_weakEquivalence {X Y : A} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] (Z : A) [IsFibrant Z] :
    WeakEquivalence (eHomWhiskerRight SSet.{s} f Z) := by
  obtain ⟨F⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  let : Cofibration F.i := (cofibration_iff _).2 F.hi
  let : WeakEquivalence (eHomWhiskerRight SSet.{s} F.i Z) :=
    (weakEquivalence_iff _).2 (pre_trivialFibration T hT F.i Z).2
  let : WeakEquivalence (eHomWhiskerRight SSet.{s} F.s Z) :=
    (weakEquivalence_iff _).2 (pre_trivialFibration T hT F.s Z).2
  let : WeakEquivalence (eHomWhiskerRight SSet.{s} F.p Z) :=
    weakEquivalence_of_postcomp_of_fac (by rw [← eHomWhiskerRight_comp, F.s_p, eHomWhiskerRight_id])
  rw [← F.fac, eHomWhiskerRight_comp]
  infer_instance

include R hT in
theorem postSpan_fibration (X Y : Paths U) : Fibration (Span.post X.val Y.val) := by
  let : IsCofibrant X.val.apex.obj := X.property.1.1
  let : Fibration Y.val.joint := Y.property.2.2.2.2.2
  let G := eCoyoneda SSet.{s} X.val.apex.obj
  let : G.IsRightAdjoint := (T.tensorParameterAdjunction X.val.apex.obj).isRightAdjoint
  let hc := isLimitOfHasBinaryProductOfPreservesLimit G Y.val.left.obj Y.val.right.obj
  let hcross : IsLimit (BinaryFan.mk
      (fst (G.obj Y.val.left.obj) (G.obj Y.val.right.obj))
      (snd _ _)) := CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _
  let e : G.obj (Y.val.left.obj ⨯ Y.val.right.obj) ≅ Span.CrossHom X.val Y.val :=
    hc.conePointUniqueUpToIso hcross
  have he : e.hom = lift (G.map (prod.fst : _ ⟶ Y.val.left.obj))
      (G.map (prod.snd : _ ⟶ Y.val.right.obj)) := by
    apply CartesianMonoidalCategory.hom_ext
    · change e.hom ≫ fst (G.obj Y.val.left.obj) (G.obj Y.val.right.obj) =
        lift (G.map prod.fst) (G.map prod.snd) ≫ fst (G.obj Y.val.left.obj) (G.obj Y.val.right.obj)
      rw [CartesianMonoidalCategory.lift_fst]
      exact hc.conePointUniqueUpToIso_hom_comp hcross ⟨WalkingPair.left⟩
    · change e.hom ≫ snd (G.obj Y.val.left.obj) (G.obj Y.val.right.obj) =
        lift (G.map prod.fst) (G.map prod.snd) ≫ snd (G.obj Y.val.left.obj) (G.obj Y.val.right.obj)
      rw [CartesianMonoidalCategory.lift_snd]
      exact hc.conePointUniqueUpToIso_hom_comp hcross ⟨WalkingPair.right⟩
  have hh : Span.post X.val Y.val = G.map Y.val.joint ≫ e.hom := by
    change lift (G.map Y.val.l) (G.map Y.val.r) = G.map Y.val.joint ≫ e.hom
    rw [he]
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst, ← G.map_comp, prod.lift_fst]
    · rw [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.lift_snd, ← G.map_comp, prod.lift_snd]
  let : Fibration (G.map Y.val.joint) := post_fibration T R hT X.val.apex.obj Y.val.joint
  rw [hh]
  infer_instance

include R hT in
/-- The joint endpoint map is a Kan fibration on every mapping simplicial set. -/
theorem endpointHom_fibration (X Y : Paths U) : Fibration (Span.endMap X.val Y.val) := by
  let : Fibration (Span.post X.val Y.val) := postSpan_fibration T R hT X Y
  exact kanFibration_pullback_snd _ _


private theorem kanTensor (V W : SSet.{s}) [V.KanComplex] [W.KanComplex] :
    (V ⊗ W).KanComplex := by
  let j := CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{s})
  have hp : Fibration (j.from W) := (isFibrant_iff_of_isTerminal _ j).1 inferInstance
  have hf : Fibration (fst V W) := (fibration_iff _).2
    ((fibrations SSet.{s}).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct V W) j).flip (mem_fibrations _))
  exact isFibrant_of_fibration (fst V W)

/-- Pull back the joint postcomposition map after replacing only the right
endpoint hom by the corresponding cross hom. -/
private theorem leftProjection_comparison {H L L' M M' : SSet.{s}}
    [H.KanComplex] [L.KanComplex] [L'.KanComplex] [M.KanComplex] [M'.KanComplex]
    (p : H ⟶ L' ⊗ M') [Fibration p] (a : L ⟶ L') (b : M ⟶ M')
    (hb : simplicialGeometricWeakEquivalences b)
    (hp : trivialFibrations SSet.{s} (p ≫ fst _ _)) :
    simplicialGeometricWeakEquivalences (pullback.snd p (a ⊗ₘ b) ≫ fst _ _) := by
  let : (L ⊗ M).KanComplex := kanTensor L M
  let : (L ⊗ M').KanComplex := kanTensor L M'
  let : (L' ⊗ M').KanComplex := kanTensor L' M'
  let t : L ⊗ M' ⟶ L' ⊗ M' := a ⊗ₘ 𝟙 M'
  let k : L ⊗ M ⟶ L ⊗ M' := 𝟙 L ⊗ₘ b
  have ht : k ≫ t = a ⊗ₘ b := by
    dsimp only [k, t]
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  let q := pullback.snd p t ≫ fst L M'
  have hq : IsPullback (pullback.fst p t) q (p ≫ fst L' M') a := by
    have w : pullback.fst p t ≫ p ≫ fst L' M' = q ≫ a := by
      rw [pullback.condition_assoc]
      simp [q, t]
    refine ⟨⟨by simpa only [Category.assoc] using w⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
    · intro c
      exact pullback.lift c.fst (lift c.snd (c.fst ≫ p ≫ snd L' M')) (by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
            ← Category.assoc (lift _ _) (fst _ _), CartesianMonoidalCategory.lift_fst]
          exact c.condition
        · simp [t])
    · intro c
      exact pullback.lift_fst _ _ _
    · intro c
      simp [q]
    · intro c m h₁ h₂
      apply pullback.hom_ext (by simpa only [pullback.lift_fst] using h₁)
      apply CartesianMonoidalCategory.hom_ext
      · simpa only [q, Category.assoc, pullback.lift_snd_assoc,
          CartesianMonoidalCategory.lift_fst] using h₂
      · have e := congrArg (fun z ↦ z ≫ snd L' M') (pullback.condition (f := p) (g := t))
        simp only [Category.assoc, t, CartesianMonoidalCategory.tensorHom_snd,
          Category.comp_id] at e
        simp only [Category.assoc, pullback.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
        rw [← e, reassoc_of% h₁]
  have hqw : simplicialGeometricWeakEquivalences q :=
    (trivialFibrations SSet.{s}).of_isPullback hq hp |>.2
  let d := pullback.map p (a ⊗ₘ b) p t (𝟙 H) k (𝟙 (L' ⊗ M'))
    (by simp) (by simpa using ht.symm)
  have hcomp : d ≫ q = pullback.snd p (a ⊗ₘ b) ≫ fst L M := by
    simp [d, q, k, pullback.map]
  have hk : simplicialGeometricWeakEquivalences k :=
    simplicialGeometricWeakEquivalences_tensor _ _ (simplicialGeometricWeakEquivalences.id_mem _) hb
  have inv {V W : SSet.{s}} [V.KanComplex] [W.KanComplex] (f : V ⟶ W)
      (hf : simplicialGeometricWeakEquivalences f) : HasSimplicialHomotopyInverse f :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
  have hd : HasSimplicialHomotopyInverse d :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans k (𝟙 H) (𝟙 (L' ⊗ M'))
      (by simpa using ht) (by simp) (inv _ hk)
      (inv _ (simplicialGeometricWeakEquivalences.id_mem _))
      (inv _ (simplicialGeometricWeakEquivalences.id_mem _))
  rw [← hcomp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hd) hqw

include R hT in
/-- The left projection is a geometric weak equivalence on each original hom. -/
theorem leftEndpoint_hom_weakEquivalence (X Y : Paths U) :
    simplicialGeometricWeakEquivalences (Span.leftMap X.val Y.val) := by
  let : IsCofibrant X.val.apex.obj := X.property.1.1
  let : IsCofibrant X.val.left.obj := X.property.2.1.1
  let : IsCofibrant X.val.right.obj := X.property.2.2.1.1
  let : IsFibrant Y.val.apex.obj := Y.property.1.2
  let : IsFibrant Y.val.left.obj := Y.property.2.1.2
  let : IsFibrant Y.val.right.obj := Y.property.2.2.1.2
  let : WeakEquivalence X.val.r := X.property.2.2.2.2.1
  let : WeakEquivalence Y.val.l := Y.property.2.2.2.1
  let : Fibration Y.val.joint := Y.property.2.2.2.2.2
  let : Fibration Y.val.l := by
    rw [← show Y.val.joint ≫ prod.fst = Y.val.l from prod.lift_fst _ _]
    infer_instance
  let : (Span.ApexHom X.val Y.val).KanComplex := T.kanComplex_hom R hT _ _
  let : (Span.LeftHom X.val Y.val).KanComplex := T.kanComplex_hom R hT _ _
  let : (Span.RightHom X.val Y.val).KanComplex := T.kanComplex_hom R hT _ _
  let : (X.val.apex.obj ⟶[SSet.{s}] Y.val.left.obj).KanComplex := T.kanComplex_hom R hT _ _
  let : (X.val.apex.obj ⟶[SSet.{s}] Y.val.right.obj).KanComplex := T.kanComplex_hom R hT _ _
  let : Fibration (Span.post X.val Y.val) := postSpan_fibration T R hT X Y
  apply leftProjection_comparison
  · exact (weakEquivalence_iff _).1 (pre_weakEquivalence T hT X.val.r Y.val.right.obj)
  · simpa only [Span.post, CartesianMonoidalCategory.lift_fst] using
      post_trivialFibration T R hT X.val.apex.obj Y.val.l

end MappingSpaces

section EquivalenceLifting

open SSet LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial
open MorphismProperty

attribute [local instance] kanQuillenModelCategory

/-- The degree-zero identification, with independent ordinary hom universe. -/
def ordinaryVertex {X Y : A} : (X ⟶ Y) ≃ (X ⟶[SSet.{s}] Y) _⦋0⦌ :=
  (eHomEquiv SSet.{s}).trans (SSet.unitHomEquiv _)

@[simp]
theorem ordinaryVertex_id (X : A) :
    ordinaryVertex (𝟙 X) = (eId SSet.{s} X).app _ PUnit.unit := by
  change (eHomEquiv SSet.{s} (𝟙 X)).app _ PUnit.unit = _
  rw [eHomEquiv_id]

theorem ordinaryVertex_comp {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ordinaryVertex (f ≫ g) =
      (eComp SSet.{s} X Y Z).app _ (ordinaryVertex f, ordinaryVertex g) := by
  change (eHomEquiv SSet.{s} (f ≫ g)).app _ PUnit.unit = _
  rw [eHomEquiv_comp]
  rfl

variable [ModelCategory A] {U : ObjectProperty A}
variable (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
variable (hT : T.IsModelCompatible)

include R hT in
private theorem tensorParameter_trivialCofibration (X : A) [IsCofibrant X]
    {K L : SSet.{s}} (j : K ⟶ L) (hj : trivialCofibrations SSet.{s} j) :
    trivialCofibrations A ((T.tensorParameter X).map j) := by
  let (M : SSet.{s}) : (T.tensorBifunctor.flip.obj M).IsLeftAdjoint :=
    (R.tensorCotensorAdjunction T M).isLeftAdjoint
  let P := Functor.PushoutObjObj.ofIsInitialLeft T.tensorBifunctor (initial.to X) j initialIsInitial
  have h := hT (initial.to X) j P (mem_cofibrations _) hj.1
  exact ⟨h.1, h.2 (Or.inr hj.2)⟩

include R hT in
theorem localized_ordinaryVertex_eq_of_edge {X Y : A} [IsCofibrant X]
    {x y : (X ⟶[SSet.{s}] Y) _⦋0⦌} (e : (X ⟶[SSet.{s}] Y).Edge x y) :
    (weakEquivalences A).Q.map (ordinaryVertex.symm x) =
      (weakEquivalences A).Q.map (ordinaryVertex.symm y) := by
  let G := T.tensorParameter X
  let F := (weakEquivalences A).Q
  let j : (𝟙_ SSet.{s}) ⟶ Δ[0] :=
    (SSet.unitHomEquiv _).symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{s})))
  have hj₀ : j.app (op ⦋0⦌) PUnit.unit = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{s})) := by
    change SSet.unitHomEquiv (Δ[0] : SSet.{s}) j = _
    exact (SSet.unitHomEquiv (Δ[0] : SSet.{s})).apply_symm_apply _
  let d := SSet.yonedaEquiv.symm e.edge
  let g := (T.homEquiv X Δ[1] Y).symm d
  let u := (eHomEquiv SSet.{s}).symm (T.unit X (𝟙_ SSet.{s}))
  have hj (i : Fin 2) : trivialCofibrations SSet.{s} (stdSimplex.δ i : Δ[0] ⟶ Δ[1]) :=
    ⟨inferInstanceAs (Mono (stdSimplex.δ i)),
      simplicialGeometricWeakEquivalences_stdSimplex _⟩
  have hδ (i : Fin 2) : IsIso (F.map (G.map (stdSimplex.δ i : Δ[0] ⟶ Δ[1]))) := by
    apply (weakEquivalence_iff_localization_isIso _).1
    exact (weakEquivalence_iff _).2 (tensorParameter_trivialCofibration T R hT X _ (hj i)).2
  let p : (Δ[1] : SSet.{s}) ⟶ Δ[0] := (SSet.stdSimplex.isTerminalObj₀).from _
  have hp (i : Fin 2) : stdSimplex.δ i ≫ p = 𝟙 _ :=
    (SSet.stdSimplex.isTerminalObj₀).hom_ext _ _
  let : IsIso (F.map (G.map (stdSimplex.δ (0 : Fin 2)))) := hδ 0
  have hh (i : Fin 2) : F.map (G.map (stdSimplex.δ i)) ≫ F.map (G.map p) = 𝟙 _ := by
    rw [← F.map_comp, ← G.map_comp, hp, G.map_id, F.map_id]
  let : IsIso (F.map (G.map p)) := by
    have : IsIso (F.map (G.map (stdSimplex.δ (0 : Fin 2))) ≫ F.map (G.map p)) := by
      rw [hh]
      infer_instance
    exact IsIso.of_isIso_comp_left (F.map (G.map (stdSimplex.δ (0 : Fin 2)))) _
  have heq : F.map (G.map (stdSimplex.δ (1 : Fin 2))) =
      F.map (G.map (stdSimplex.δ (0 : Fin 2))) := by
    rw [← cancel_mono (F.map (G.map p)), hh, hh]
  have hw (i : Fin 2) :
      eHomEquiv SSet.{s} (u ≫ G.map (j ≫ stdSimplex.δ i) ≫ g) =
        j ≫ stdSimplex.δ i ≫ d := by
    rw [EnrichedTensors.element_postcomp, Equiv.apply_symm_apply, eHomWhiskerLeft_comp,
      T.unit_tensorParameter_map_assoc, Category.assoc, ← T.homEquiv_apply, Equiv.apply_symm_apply]
  have hx : ordinaryVertex.symm x = u ≫ G.map (j ≫ stdSimplex.δ (1 : Fin 2)) ≫ g := by
    apply ordinaryVertex.injective
    rw [Equiv.apply_symm_apply]
    change x = SSet.unitHomEquiv _ (eHomEquiv SSet.{s} (_ ≫ _ ≫ _))
    rw [hw, show stdSimplex.δ (1 : Fin 2) ≫ d = SSet.yonedaEquiv.symm x
      from e.δ_one_yonedaEquiv_symm]
    change x = (SSet.yonedaEquiv.symm x).app _ (j.app _ PUnit.unit)
    rw [hj₀, SSet.yonedaEquiv_symm_app_id]
  have hy : ordinaryVertex.symm y = u ≫ G.map (j ≫ stdSimplex.δ (0 : Fin 2)) ≫ g := by
    apply ordinaryVertex.injective
    rw [Equiv.apply_symm_apply]
    change y = SSet.unitHomEquiv _ (eHomEquiv SSet.{s} (_ ≫ _ ≫ _))
    rw [hw, show stdSimplex.δ (0 : Fin 2) ≫ d = SSet.yonedaEquiv.symm y
      from e.δ_zero_yonedaEquiv_symm]
    change y = (SSet.yonedaEquiv.symm y).app _ (j.app _ PUnit.unit)
    rw [hj₀, SSet.yonedaEquiv_symm_app_id]
  change F.map _ = F.map _
  rw [hx, hy, G.map_comp, G.map_comp]
  simp only [F.map_comp, heq]

include R hT in
/-- The component category of the literal bifibrant chunk maps to the ambient
model localization by taking each vertex to its original ordinary morphism. -/
def componentLocalization :
    ComponentCategory.{s} (BifibrantChunk U) ⥤ (weakEquivalences A).Localization where
  obj X := (weakEquivalences A).Q.obj X.obj
  map {X Y} f :=
    let : IsCofibrant X.obj := X.property.2.1
    SSet.π₀.lift (fun x ↦ (weakEquivalences A).Q.map (ordinaryVertex.symm x))
      (fun _ _ e ↦ localized_ordinaryVertex_eq_of_edge T R hT e) f
  map_id X := by
    change SSet.π₀.lift _ _ (𝟙 (of (C := BifibrantChunk U) X)) = _
    rw [← homMk_id]
    change SSet.π₀.lift _ _ (SSet.π₀.mk ((eId SSet.{s} X.obj).app _ PUnit.unit)) = _
    rw [SSet.π₀.lift_mk, ← ordinaryVertex_id, Equiv.symm_apply_apply]
    exact (weakEquivalences A).Q.map_id _
  map_comp {X Y Z} f g := by
    obtain ⟨x, rfl⟩ := homMk_surjective (C := BifibrantChunk U) X Y f
    obtain ⟨y, rfl⟩ := homMk_surjective (C := BifibrantChunk U) Y Z g
    rw [homMk_comp]
    change SSet.π₀.lift _ _ (SSet.π₀.mk ((eComp SSet.{s} X.obj Y.obj Z.obj).app _ (x, y))) =
      SSet.π₀.lift _ _ (SSet.π₀.mk x) ≫ SSet.π₀.lift _ _ (SSet.π₀.mk y)
    simp only [SSet.π₀.lift_mk, ← Functor.map_comp]
    congr 1
    apply ordinaryVertex.injective
    rw [Equiv.apply_symm_apply, ordinaryVertex_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

include R hT in
theorem weakEquivalence_of_vertex_isIso {X Y : BifibrantChunk U}
    (x : (X ⟶[SSet.{s}] Y) _⦋0⦌) (h : IsIso (homMk x)) :
    WeakEquivalence (ordinaryVertex.symm x : X.obj ⟶ Y.obj) := by
  let := h
  let G := componentLocalization (U := U) T R hT
  have hmap : G.map (homMk (C := BifibrantChunk U) x) =
      (weakEquivalences A).Q.map (ordinaryVertex.symm x) := by
    rfl
  apply (weakEquivalence_iff_localization_isIso _).2
  rw [← hmap]
  infer_instance


include R hT in
/-- The first endpoint is fully faithful on the original component categories. -/
def leftComponentFullyFaithful :
    (componentFunctor (leftEndpoint (U := U))).FullyFaithful :=
  Classical.choice ((fullyFaithful_iff _).2 fun X Y ↦
    (isIso_iff_bijective (SSet.π₀Functor.map (Span.leftMap X.val Y.val))).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _
        (leftEndpoint_hom_weakEquivalence T R hT X Y)))

/-- The span obtained by composing the two legs with prescribed endpoint arrows. -/
def changeEndpoints (X : Paths U) (B C : BifibrantChunk U)
    (f : X.left.obj ⟶ B.obj) (g : X.right.obj ⟶ C.obj) : Span U :=
  ⟨X.val.apex, ⟨B.obj, B.property.1⟩, ⟨C.obj, C.property.1⟩, X.val.l ≫ f, X.val.r ≫ g⟩

/-- Refactor the changed span inside the chunk, as in the equivalence-lifting
part of the proof of HTT A.3.4.8. -/
def liftPath (F : ProductFactorization.{s} U) (X : Paths U) (B C : BifibrantChunk U)
    (f : X.left.obj ⟶ B.obj) (g : X.right.obj ⟶ C.obj)
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) : Paths U := by
  let Y := changeEndpoints X B C f g
  let : WeakEquivalence f := hf
  let : WeakEquivalence g := hg
  let : WeakEquivalence X.val.l := X.property.2.2.2.1
  let : WeakEquivalence X.val.r := X.property.2.2.2.2.1
  exact ⟨F.replace.obj Y, F.isPath_replace Y X.property.1.1 B.property.2 C.property.2
    (inferInstanceAs (WeakEquivalence (X.val.l ≫ f)))
    (inferInstanceAs (WeakEquivalence (X.val.r ≫ g)))⟩

/-- The unit-valued map of spans lifting the two endpoint arrows. -/
def liftHom (F : ProductFactorization.{s} U) (X : Paths U) (B C : BifibrantChunk U)
    (f : X.left.obj ⟶ B.obj) (g : X.right.obj ⟶ C.obj)
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) :
    𝟙_ SSet.{s} ⟶ (X ⟶[SSet.{s}] liftPath F X B C f g hf hg) :=
  Span.homLift (eHomEquiv SSet.{s} (F.i (changeEndpoints X B C f g)))
    (eHomEquiv SSet.{s} f) (eHomEquiv SSet.{s} g)
    (by
      rw [← EnrichedTensors.element_postcomp, ← EnrichedTensors.element_precomp]
      congr 1
      change F.i (changeEndpoints X B C f g) ≫ (F.p (changeEndpoints X B C f g) ≫ prod.fst) = _
      rw [← Category.assoc, F.fac, prod.lift_fst]
      rfl)
    (by
      rw [← EnrichedTensors.element_postcomp, ← EnrichedTensors.element_precomp]
      congr 1
      change F.i (changeEndpoints X B C f g) ≫ (F.p (changeEndpoints X B C f g) ≫ prod.snd) = _
      rw [← Category.assoc, F.fac, prod.lift_snd]
      rfl)

/-- The actual vertex of the span hom lifting the two endpoint arrows. -/
def liftVertex (F : ProductFactorization.{s} U) (X : Paths U) (B C : BifibrantChunk U)
    (f : X.left.obj ⟶ B.obj) (g : X.right.obj ⟶ C.obj)
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) :
    (X ⟶[SSet.{s}] liftPath F X B C f g hf hg) _⦋0⦌ :=
  SSet.unitHomEquiv _ (liftHom F X B C f g hf hg)

@[simp]
theorem liftVertex_left (F : ProductFactorization.{s} U) (X : Paths U) (B C : BifibrantChunk U)
    (f : X.left.obj ⟶ B.obj) (g : X.right.obj ⟶ C.obj)
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) :
    (Span.leftMap X.val (liftPath F X B C f g hf hg).val).app _ (liftVertex F X B C f g hf hg) =
      ordinaryVertex f := by
  change (liftHom F X B C f g hf hg ≫ Span.leftMap X.val (liftPath F X B C f g hf hg).val).app (op ⦋0⦌) PUnit.unit =
    (eHomEquiv SSet.{s} f).app (op ⦋0⦌) PUnit.unit
  rw [liftHom, Span.homLift_left]
  rfl

@[simp]
theorem liftVertex_right (F : ProductFactorization.{s} U) (X : Paths U) (B C : BifibrantChunk U)
    (f : X.left.obj ⟶ B.obj) (g : X.right.obj ⟶ C.obj)
    (hf : WeakEquivalence f) (hg : WeakEquivalence g) :
    (Span.rightMap X.val (liftPath F X B C f g hf hg).val).app _ (liftVertex F X B C f g hf hg) =
      ordinaryVertex g := by
  change (liftHom F X B C f g hf hg ≫ Span.rightMap X.val (liftPath F X B C f g hf hg).val).app (op ⦋0⦌) PUnit.unit =
    (eHomEquiv SSet.{s} g).app (op ⦋0⦌) PUnit.unit
  rw [liftHom, Span.homLift_right]
  rfl

include R hT in
/-- Lift a pair of equivalence vertices with their given target endpoints and
with equality on the actual vertices, as required in Bergner's condition F2. -/
theorem equivalence_lifting (F : ProductFactorization.{s} U) (X : Paths U)
    (B C : BifibrantChunk U)
    (f : (X.left ⟶[SSet.{s}] B) _⦋0⦌) (g : (X.right ⟶[SSet.{s}] C) _⦋0⦌)
    (hf : IsIso (homMk f)) (hg : IsIso (homMk g)) :
    ∃ (Y : Paths U) (hl : Y.left = B) (hr : Y.right = C)
      (e : (X ⟶[SSet.{s}] Y) _⦋0⦌), IsIso (homMk e) ∧
      hl ▸ (Span.leftMap X.val Y.val).app _ e = f ∧
      hr ▸ (Span.rightMap X.val Y.val).app _ e = g := by
  let f' : X.left.obj ⟶ B.obj := ordinaryVertex.symm f
  let g' : X.right.obj ⟶ C.obj := ordinaryVertex.symm g
  have hf' := weakEquivalence_of_vertex_isIso T R hT f hf
  have hg' := weakEquivalence_of_vertex_isIso T R hT g hg
  let Y := liftPath F X B C f' g' hf' hg'
  let e := liftVertex F X B C f' g' hf' hg'
  have he₁ := (liftVertex_left F X B C f' g' hf' hg').trans (ordinaryVertex.apply_symm_apply f)
  have he₂ := (liftVertex_right F X B C f' g' hf' hg').trans (ordinaryVertex.apply_symm_apply g)
  refine ⟨Y, rfl, rfl, e, ?_, he₁, he₂⟩
  let L := componentFunctor (leftEndpoint (U := U))
  let ff := leftComponentFullyFaithful (U := U) T R hT
  let : L.Full := ff.full
  let : L.Faithful := ff.faithful
  have : IsIso (L.map (homMk e)) := by
    change IsIso (homMk (C := BifibrantChunk U) (x := X.left) (y := Y.left)
      ((Span.leftMap X.val Y.val).app _ e))
    rw [he₁]
    exact hf
  exact isIso_of_reflects_iso (homMk e) L

end EquivalenceLifting

section SmallModels

open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

variable [ModelCategory A] {U : ObjectProperty A}

instance [Small.{s} U.FullSubcategory] : Small.{s} (BifibrantChunk U) :=
  small_of_injective
    (f := fun X : BifibrantChunk U ↦ (⟨X.obj, X.property.1⟩ : U.FullSubcategory))
    (fun _ _ e ↦ ObjectProperty.FullSubcategory.ext (congrArg (·.obj) e))

instance [Small.{s} U.FullSubcategory] : Small.{s} (Span U) := by
  let Code := Σ X Y Z : U.FullSubcategory,
    (X.obj ⟶[SSet.{s}] Y.obj) _⦋0⦌ × (X.obj ⟶[SSet.{s}] Z.obj) _⦋0⦌
  let encode (X : Span U) : Code :=
    ⟨X.apex, X.left, X.right, ordinaryVertex X.l, ordinaryVertex X.r⟩
  apply small_of_injective (f := encode)
  rintro ⟨X, Y, Z, l, r⟩ ⟨X', Y', Z', l', r'⟩ e
  change (Sigma.mk X _ : Code) = Sigma.mk X' _ at e
  obtain ⟨hx, e⟩ := Sigma.mk.inj_iff.mp e
  subst X'
  obtain ⟨hy, e⟩ := Sigma.mk.inj_iff.mp (eq_of_heq e)
  change Y = Y' at hy
  subst Y'
  obtain ⟨hz, e⟩ := Sigma.mk.inj_iff.mp (eq_of_heq e)
  change Z = Z' at hz
  subst Z'
  have e' : (ordinaryVertex l, ordinaryVertex r) = (ordinaryVertex l', ordinaryVertex r') :=
    eq_of_heq e
  have el := ordinaryVertex.injective (congrArg Prod.fst e')
  have er := ordinaryVertex.injective (congrArg Prod.snd e')
  subst l'
  subst r'
  rfl

instance [Small.{s} U.FullSubcategory] : Small.{s} (Paths U) := inferInstanceAs (Small.{s} (Subtype _))

end SmallModels

section SmallPresentation

open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

variable (B : Type a) [EnrichedCategory SSet.{s} B] [Small.{s} B]

instance shrinkEnrichment : EnrichedCategory SSet.{s} (Shrink.{s} B) where
  Hom X Y := (equivShrink B).symm X ⟶[SSet.{s}] (equivShrink B).symm Y
  id X := eId SSet.{s} ((equivShrink B).symm X)
  comp X Y Z := eComp SSet.{s} ((equivShrink B).symm X) ((equivShrink B).symm Y) ((equivShrink B).symm Z)
  id_comp X Y := e_id_comp SSet.{s} ((equivShrink B).symm X) ((equivShrink B).symm Y)
  comp_id X Y := e_comp_id SSet.{s} ((equivShrink B).symm X) ((equivShrink B).symm Y)
  assoc W X Y Z := e_assoc SSet.{s} ((equivShrink B).symm W) ((equivShrink B).symm X)
    ((equivShrink B).symm Y) ((equivShrink B).symm Z)

/-- Shrinking the objects retains the entire original mapping simplicial sets. -/
abbrev smallModel : SmallSimplicialCategory.{s} := EnrichedCat.of _ (Shrink.{s} B)

abbrev originalObject (X : smallModel B) : B := (equivShrink B).symm X

def toOriginal : EnrichedFunctor SSet.{s} (smallModel B) B where
  obj := originalObject B
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp SSet.{s} (originalObject B X) (originalObject B Y) (originalObject B Z) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{s} (originalObject B X) (originalObject B Y) (originalObject B Z)
    simp

def original_fullyFaithful : (componentFunctor (toOriginal B)).FullyFaithful :=
  Classical.choice ((fullyFaithful_iff _).2 fun x y ↦ by
    change Function.Bijective (SSet.mapπ₀
      (𝟙 (originalObject B x ⟶[SSet.{s}] originalObject B y)))
    exact (isIso_iff_bijective (SSet.π₀Functor.map (𝟙 _))).1 inferInstance)

variable {B} {D : Type h} [EnrichedCategory SSet.{s} D] [Small.{s} D]

/-- Transport an enriched hom map to equal target objects. -/
abbrev transportHom (F : EnrichedFunctor SSet.{s} B D) {X Y : B}
    {x y : D} (hx : F.obj X = x) (hy : F.obj Y = y) : (X ⟶[SSet.{s}] Y) ⟶ (x ⟶[SSet.{s}] y) :=
  F.map X Y ≫ eqToHom (by rw [hx, hy])

omit [Small.{s} B] [Small.{s} D] in
theorem transportHom_id (F : EnrichedFunctor SSet.{s} B D) {X : B}
    {x : D} (hx : F.obj X = x) :
    eId SSet.{s} X ≫ transportHom F hx hx = eId SSet.{s} x := by
  subst x
  simp [F.map_id]

omit [Small.{s} B] [Small.{s} D] in
theorem transportHom_comp (F : EnrichedFunctor SSet.{s} B D) {X Y Z : B}
    {x y z : D} (hx : F.obj X = x) (hy : F.obj Y = y) (hz : F.obj Z = z) :
    eComp SSet.{s} X Y Z ≫ transportHom F hx hz =
      (transportHom F hx hy ⊗ₘ transportHom F hy hz) ≫ eComp SSet.{s} x y z := by
  subst x y z
  simpa only [transportHom, eqToHom_refl, Category.comp_id] using F.map_comp X Y Z

/-- Transport an actual enriched functor along the bijections of object types. -/
def smallMap (F : EnrichedFunctor SSet.{s} B D) : smallModel B ⟶ smallModel D where
  obj X := equivShrink D (F.obj (originalObject B X))
  map _ _ := transportHom F ((equivShrink D).symm_apply_apply _).symm
    ((equivShrink D).symm_apply_apply _).symm
  map_id _ := transportHom_id F _
  map_comp _ _ _ := transportHom_comp F _ _ _

universe d

omit [Small.{s} B] [Small.{s} D] in
theorem transportHom_functorComp {E : Type d} [EnrichedCategory SSet.{s} E]
    (F : EnrichedFunctor SSet.{s} B D) (G : EnrichedFunctor SSet.{s} D E)
    {X Y : B} {a b : D} {x y : E}
    (ha : F.obj X = a) (hb : F.obj Y = b) (hx : G.obj a = x) (hy : G.obj b = y) :
    transportHom F ha hb ≫ transportHom G hx hy =
      transportHom (F.comp SSet.{s} G) ((congrArg G.obj ha).trans hx)
        ((congrArg G.obj hb).trans hy) := by
  subst a b x y
  simp [transportHom, EnrichedFunctor.comp]

@[simp]
theorem smallMap_id (B : Type a) [EnrichedCategory SSet.{s} B] [Small.{s} B] :
    smallMap (EnrichedFunctor.id SSet.{s} B) = 𝟙 (smallModel B) := by
  refine EnrichedFunctor.ext _ (fun X ↦ (equivShrink B).apply_symm_apply X) (fun X Y ↦ ?_)
  change (𝟙 _ ≫ eqToHom _) ≫ eqToHom _ = 𝟙 _
  rw [Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem smallMap_comp {E : Type d} [EnrichedCategory SSet.{s} E] [Small.{s} E]
    (F : EnrichedFunctor SSet.{s} B D) (G : EnrichedFunctor SSet.{s} D E) :
    smallMap F ≫ smallMap G = smallMap (F.comp SSet.{s} G) := by
  refine EnrichedFunctor.ext _
    (fun X ↦ congrArg (fun x ↦ equivShrink E (G.obj x))
      ((equivShrink D).symm_apply_apply (F.obj (originalObject B X)))) (fun X Y ↦ ?_)
  let ha := ((equivShrink D).symm_apply_apply (F.obj (originalObject B X))).symm
  let hb := ((equivShrink D).symm_apply_apply (F.obj (originalObject B Y))).symm
  let hx := ((equivShrink E).symm_apply_apply (G.obj (originalObject D ((smallMap F).obj X)))).symm
  let hy := ((equivShrink E).symm_apply_apply (G.obj (originalObject D ((smallMap F).obj Y)))).symm
  change (transportHom F ha hb ≫ transportHom G hx hy) ≫ eqToHom _ = _
  rw [transportHom_functorComp]
  change (_ ≫ eqToHom _) ≫ eqToHom _ = _ ≫ eqToHom _
  rw [Category.assoc, eqToHom_trans]

end SmallPresentation

section Bergner

open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial
open MorphismProperty

attribute [local instance] kanQuillenModelCategory

variable [ModelCategory A] {U : ObjectProperty A} [Small.{s} U.FullSubcategory]
variable (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
variable (hT : T.IsModelCompatible)

/-- The endpoints as a map into the original Book product of small simplicial categories. -/
def jointEndpoint : smallModel (Paths U) ⟶
    SimplicialCategoryProduct.obj (smallModel (BifibrantChunk U)) (smallModel (BifibrantChunk U)) :=
  SimplicialCategoryProduct.pair (smallMap leftEndpoint) (smallMap rightEndpoint)

/-- The actual diagonal section on the small presentations. -/
abbrev smallSection (F : ProductFactorization.{s} U) :
    smallModel (BifibrantChunk U) ⟶ smallModel (Paths U) :=
  smallMap (sectionFunctor F)

include R hT in
theorem jointEndpoint_local_fibration (X Y : smallModel (Paths U)) :
    Fibration ((jointEndpoint (U := U)).map X Y) := by
  let X' := originalObject (Paths U) X
  let Y' := originalObject (Paths U) Y
  let l : (X'.left ⟶[SSet.{s}] Y'.left) ⟶
      ((smallMap leftEndpoint).obj X ⟶[SSet.{s}] (smallMap leftEndpoint).obj Y) := eqToHom (by
    change _ = (originalObject _ (equivShrink (BifibrantChunk U) X'.left) ⟶[SSet.{s}]
      originalObject _ (equivShrink (BifibrantChunk U) Y'.left))
    simp [originalObject])
  let r : (X'.right ⟶[SSet.{s}] Y'.right) ⟶
      ((smallMap rightEndpoint).obj X ⟶[SSet.{s}] (smallMap rightEndpoint).obj Y) := eqToHom (by
    change _ = (originalObject _ (equivShrink (BifibrantChunk U) X'.right) ⟶[SSet.{s}]
      originalObject _ (equivShrink (BifibrantChunk U) Y'.right))
    simp [originalObject])
  change Fibration (lift (Span.leftMap X'.val Y'.val ≫ l) (Span.rightMap X'.val Y'.val ≫ r))
  have hp : lift (Span.leftMap X'.val Y'.val ≫ l) (Span.rightMap X'.val Y'.val ≫ r) =
      Span.endMap X'.val Y'.val ≫ (l ⊗ₘ r) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.tensorHom_fst]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.tensorHom_snd]
  rw [hp]
  let : Fibration (Span.endMap X'.val Y'.val) := endpointHom_fibration T R hT X' Y'
  have : IsIso (l ⊗ₘ r) := by dsimp [l, r]; infer_instance
  infer_instance

omit [Small.{s} U.FullSubcategory] in
include R hT in
theorem section_hom_weakEquivalence (F : ProductFactorization.{s} U) (X Y : BifibrantChunk U) :
    simplicialGeometricWeakEquivalences ((sectionFunctor F).map X Y) := by
  let f := (sectionFunctor F).map X Y
  let g := leftEndpoint.map ((sectionFunctor F).obj X) ((sectionFunctor F).obj Y)
  have hg : simplicialGeometricWeakEquivalences g := leftEndpoint_hom_weakEquivalence T R hT _ _
  have he : f ≫ g = 𝟙 _ := by
    simp [f, g, sectionFunctor, ProductFactorization.replace, Span.diagonal,
      StrictSimplicialDiagrams.fullInclusion, leftEndpoint, EnrichedFunctor.comp]
    rfl
  let : WeakEquivalence g := (weakEquivalence_iff _).2 hg
  let : WeakEquivalence (f ≫ g) := by rw [he]; infer_instance
  exact (weakEquivalence_iff _).1 (weakEquivalence_of_postcomp f g)

include R hT in
/-- The chosen section is a Bergner weak equivalence. -/
theorem section_bergnerWeakEquivalence (F : ProductFactorization.{s} U) : JoyalBergner.bergnerWeakEquivalences (smallSection F) := by
  refine ⟨?_, ⟨fun Y ↦ ?_⟩⟩
  · intro X Y
    change simplicialGeometricWeakEquivalences ((sectionFunctor F).map (originalObject _ X)
      (originalObject _ Y) ≫ eqToHom _)
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (section_hom_weakEquivalence T R hT F _ _)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  · let P := originalObject (Paths U) Y
    let X : smallModel (BifibrantChunk U) := equivShrink _ P.left
    refine ⟨X, ⟨?_⟩⟩
    let L := componentFunctor (leftEndpoint (U := U))
    let ff := leftComponentFullyFaithful (U := U) T R hT
    let H := componentFunctor (toOriginal (Paths U))
    let ff' := original_fullyFaithful (Paths U)
    have he : L.obj (H.obj ((componentFunctor (smallSection F)).obj X)) = L.obj (H.obj Y) := by
      change ((equivShrink (Paths U)).symm (equivShrink (Paths U)
        ((sectionFunctor F).obj ((equivShrink (BifibrantChunk U)).symm
          (equivShrink (BifibrantChunk U) P.left))))).left = P.left
      rw [(equivShrink (Paths U)).symm_apply_apply, (equivShrink (BifibrantChunk U)).symm_apply_apply]
      rfl
    exact ff'.preimageIso (ff.preimageIso (eqToIso he))


/-- Reindex a vertex along equal objects. -/
abbrev castVertex {D : Type h} [EnrichedCategory SSet.{s} D] {x y x' y' : D}
    (hx : x = x') (hy : y = y') (v : (x ⟶[SSet.{s}] y) _⦋0⦌) :
    (x' ⟶[SSet.{s}] y') _⦋0⦌ :=
  (eqToHom (by rw [hx, hy]) : (x ⟶[SSet.{s}] y) ⟶ (x' ⟶[SSet.{s}] y')).app _ v

theorem castVertex_heq {D : Type h} [EnrichedCategory SSet.{s} D] {x y x' y' : D}
    (hx : x = x') (hy : y = y') (v : (x ⟶[SSet.{s}] y) _⦋0⦌) :
    HEq (castVertex hx hy v) v := by
  subst x' y'
  simp only [castVertex, eqToHom_refl]
  rfl

theorem isIso_castVertex {D : Type h} [EnrichedCategory SSet.{s} D] {x y x' y' : D}
    (hx : x = x') (hy : y = y') (v : (x ⟶[SSet.{s}] y) _⦋0⦌)
    (h : IsIso (homMk v)) : IsIso (homMk (castVertex hx hy v)) := by
  subst x' y'
  exact h

theorem transportHom_vertex {B : Type a} {D : Type h}
    [EnrichedCategory SSet.{s} B] [EnrichedCategory SSet.{s} D]
    (F : EnrichedFunctor SSet.{s} B D) {X Y : B}
    {x y : D} (hx : F.obj X = x) (hy : F.obj Y = y)
    (v : (X ⟶[SSet.{s}] Y) _⦋0⦌) :
    HEq ((transportHom F hx hy).app _ v) ((F.map X Y).app _ v) := by
  subst x y
  simp only [transportHom, eqToHom_refl, Category.comp_id]
  rfl

private theorem heqPair {C D C' D' : Type s} (hc : C = C') (hd : D = D')
    {p : C × D} {q : C' × D'} (h₁ : HEq p.1 q.1) (h₂ : HEq p.2 q.2) : HEq p q := by
  subst C' D'
  exact heq_of_eq (Prod.ext (eq_of_heq h₁) (eq_of_heq h₂))

private theorem heq_of_vertex_transport {D : Type h} [EnrichedCategory SSet.{s} D]
    {x y z : D} (hy : y = z) {v : (x ⟶[SSet.{s}] y) _⦋0⦌}
    {w : (x ⟶[SSet.{s}] z) _⦋0⦌} (e : hy ▸ v = w) : HEq v w := by
  subst z
  exact heq_of_eq e

omit [Small.{s} U.FullSubcategory] in
private theorem leftMap_castTarget {X Y Z : Paths U} (hy : Y = Z)
    (v : (X ⟶[SSet.{s}] Y) _⦋0⦌) :
    HEq ((Span.leftMap X.val Z.val).app _ (castVertex rfl hy v))
      ((Span.leftMap X.val Y.val).app _ v) := by
  subst Z
  rfl

omit [Small.{s} U.FullSubcategory] in
private theorem rightMap_castTarget {X Y Z : Paths U} (hy : Y = Z)
    (v : (X ⟶[SSet.{s}] Y) _⦋0⦌) :
    HEq ((Span.rightMap X.val Z.val).app _ (castVertex rfl hy v))
      ((Span.rightMap X.val Y.val).app _ v) := by
  subst Z
  rfl

include R hT in
/-- Bergner's equivalence-lifting condition for the actual small joint map.
The image vertex agrees after the indicated equality of target objects. -/
theorem jointEndpoint_equivalence_lifting (F : ProductFactorization.{s} U)
    (X : smallModel (Paths U)) (D : SimplicialCategoryProduct.obj
      (smallModel (BifibrantChunk U)) (smallModel (BifibrantChunk U)))
    (v : ((jointEndpoint.obj X) ⟶[SSet.{s}] D) _⦋0⦌)
    (hv : IsIso (homMk v)) :
    ∃ (Y : smallModel (Paths U)), jointEndpoint.obj Y = D ∧
      ∃ (w : (X ⟶[SSet.{s}] Y) _⦋0⦌), IsIso (homMk w) ∧
        HEq ((jointEndpoint.map X Y).app _ w) v := by
  let X' := originalObject (Paths U) X
  let B := originalObject (BifibrantChunk U) D.1
  let C := originalObject (BifibrantChunk U) D.2
  have hl₀ : originalObject (BifibrantChunk U) (jointEndpoint.obj X).1 = X'.left :=
    (equivShrink (BifibrantChunk U)).symm_apply_apply _
  have hr₀ : originalObject (BifibrantChunk U) (jointEndpoint.obj X).2 = X'.right :=
    (equivShrink (BifibrantChunk U)).symm_apply_apply _
  let f : (X'.left ⟶[SSet.{s}] B) _⦋0⦌ := castVertex hl₀ rfl v.1
  let g : (X'.right ⟶[SSet.{s}] C) _⦋0⦌ := castVertex hr₀ rfl v.2
  let := hv
  let S := smallModel (BifibrantChunk U)
  let L := (componentFunctor (SimplicialCategoryProduct.π₁ S S)) ⋙
    componentFunctor (toOriginal (BifibrantChunk U))
  let R' := (componentFunctor (SimplicialCategoryProduct.π₂ S S)) ⋙
    componentFunctor (toOriginal (BifibrantChunk U))
  have hf₀ : IsIso (homMk (C := BifibrantChunk U) v.1) := L.map_isIso (homMk v)
  have hg₀ : IsIso (homMk (C := BifibrantChunk U) v.2) := R'.map_isIso (homMk v)
  have hf : IsIso (homMk f) := isIso_castVertex hl₀ rfl v.1 hf₀
  have hg : IsIso (homMk g) := isIso_castVertex hr₀ rfl v.2 hg₀
  obtain ⟨P, hP₁, hP₂, e, he, e₁, e₂⟩ := equivalence_lifting T R hT F X' B C f g hf hg
  let Y : smallModel (Paths U) := equivShrink _ P
  have hy : originalObject (Paths U) Y = P := (equivShrink (Paths U)).symm_apply_apply _
  have hy₁ : (jointEndpoint.obj Y).1 = D.1 := by
    change equivShrink _ (originalObject (Paths U) Y).left = D.1
    rw [hy, hP₁]
    exact (equivShrink (BifibrantChunk U)).apply_symm_apply _
  have hy₂ : (jointEndpoint.obj Y).2 = D.2 := by
    change equivShrink _ (originalObject (Paths U) Y).right = D.2
    rw [hy, hP₂]
    exact (equivShrink (BifibrantChunk U)).apply_symm_apply _
  let w : (X ⟶[SSet.{s}] Y) _⦋0⦌ := castVertex (D := Paths U) rfl hy.symm e
  refine ⟨Y, Prod.ext hy₁ hy₂, w, ?_, ?_⟩
  · let H := componentFunctor (toOriginal (Paths U))
    let ff := original_fullyFaithful (Paths U)
    let : H.Full := ff.full
    let : H.Faithful := ff.faithful
    have : IsIso (H.map (homMk w)) := isIso_castVertex rfl hy.symm e he
    exact isIso_of_reflects_iso (homMk w) H
  · have q₁ : HEq ((Span.leftMap X'.val (originalObject (Paths U) Y).val).app _ w) f :=
      (leftMap_castTarget hy.symm e).trans (heq_of_vertex_transport (x := X'.left) (v := (Span.leftMap X'.val P.val).app _ e) (w := f) hP₁ e₁)
    have q₂ : HEq ((Span.rightMap X'.val (originalObject (Paths U) Y).val).app _ w) g :=
      (rightMap_castTarget hy.symm e).trans (heq_of_vertex_transport (x := X'.right) (v := (Span.rightMap X'.val P.val).app _ e) (w := g) hP₂ e₂)
    apply heqPair
      (congrArg (fun z ↦ (((jointEndpoint.obj X).1 ⟶[SSet.{s}] z) : SSet.{s}) _⦋0⦌) hy₁)
      (congrArg (fun z ↦ (((jointEndpoint.obj X).2 ⟶[SSet.{s}] z) : SSet.{s}) _⦋0⦌) hy₂)
    · exact ((transportHom_vertex leftEndpoint
        ((equivShrink (BifibrantChunk U)).symm_apply_apply _).symm
        ((equivShrink (BifibrantChunk U)).symm_apply_apply _).symm w).trans q₁).trans
          (castVertex_heq hl₀ rfl v.1)
    · exact ((transportHom_vertex rightEndpoint
        ((equivShrink (BifibrantChunk U)).symm_apply_apply _).symm
        ((equivShrink (BifibrantChunk U)).symm_apply_apply _).symm w).trans q₂).trans
          (castVertex_heq hr₀ rfl v.2)

/-- The section followed by the joint endpoint map is the actual diagonal. -/
theorem section_jointEndpoint (F : ProductFactorization.{s} U) :
    smallSection F ≫ jointEndpoint =
      SimplicialCategoryProduct.pair (𝟙 (smallModel (BifibrantChunk U))) (𝟙 _) := by
  let S := smallModel (BifibrantChunk U)
  apply (SimplicialCategoryProduct.isLimit S S).hom_ext
  intro j
  cases j with
  | mk j =>
    cases j
    · change (_ ≫ _) ≫ SimplicialCategoryProduct.π₁ S S = _ ≫ SimplicialCategoryProduct.π₁ S S
      rw [Category.assoc, jointEndpoint, SimplicialCategoryProduct.pair_π₁,
        SimplicialCategoryProduct.pair_π₁, smallMap_comp, section_left, smallMap_id]
    · change (_ ≫ _) ≫ SimplicialCategoryProduct.π₂ S S = _ ≫ SimplicialCategoryProduct.π₂ S S
      rw [Category.assoc, jointEndpoint, SimplicialCategoryProduct.pair_π₂,
        SimplicialCategoryProduct.pair_π₂, smallMap_comp, section_right, smallMap_id]


/-- The two point-set conditions on a Bergner fibration. In the second
condition the equality of target objects supplies the vertex transport. -/
structure BergnerFibrationConditions {C D : SmallSimplicialCategory.{s}} (p : C ⟶ D) : Prop where
  local_fibration : ∀ x y : C, Fibration (p.map x y)
  lift_equivalence : ∀ (x : C) (y : D) (v : (p.obj x ⟶[SSet.{s}] y) _⦋0⦌),
    IsIso (homMk v) →
      ∃ (x' : C) (hy : p.obj x' = y) (w : (x ⟶[SSet.{s}] x') _⦋0⦌), IsIso (homMk w) ∧
        hy ▸ (p.map x x').app _ w = v

include R hT in
/-- HTT A.3.4.8 in the simplicial specialization, expressed by the two
Bergner fibration conditions and the Book's Bergner weak equivalences. -/
theorem pathObject (F : ProductFactorization.{s} U) :
    smallSection F ≫ jointEndpoint =
      SimplicialCategoryProduct.pair (𝟙 (smallModel (BifibrantChunk U))) (𝟙 _) ∧
    BergnerFibrationConditions (jointEndpoint (U := U)) ∧
    JoyalBergner.bergnerWeakEquivalences (smallSection F) :=
  ⟨section_jointEndpoint F,
    ⟨jointEndpoint_local_fibration T R hT, fun X Y v hv ↦ by
      obtain ⟨Z, e, w, hw, h⟩ := jointEndpoint_equivalence_lifting T R hT F X Y v hv
      exact ⟨Z, e, w, hw, by cases e; exact eq_of_heq h⟩⟩,
    section_bergnerWeakEquivalence T R hT F⟩

end Bergner


section RecognizedBergnerModel

open SSet MorphismProperty JoyalBergner
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open scoped Simplicial

private theorem isIso_heq {C : Type*} [Category* C] {x x' y y' : C}
    (hx : x = x') (hy : y = y') {f : x ⟶ y} {g : x' ⟶ y'} (h : HEq f g) :
    IsIso f ↔ IsIso g := by
  subst x' y'
  cases h
  rfl

private theorem homMk_of_homMap {C D : SmallSimplicialCategory.{s}} (F : C ⟶ D)
    {a b : C} {x y : D} (hx : F.obj a = x) (hy : F.obj b = y)
    (v : (a ⟶[SSet.{s}] b) _⦋0⦌) :
    HEq ((componentFunctor F).map (homMk v))
      (homMk ((LeanFormalizations.Quasicategories.RightMappingComparison.homMap F hx hy).app _ v)) := by
  subst x y
  rw [componentFunctor_map_homMk]
  simp only [LeanFormalizations.Quasicategories.RightMappingComparison.homMap, eqToHom_refl, Category.comp_id]
  rfl

private theorem nerveHom_value {C : SmallSimplicialCategory.{s}} {x y : C}
    (f : CoherentNerveEdge x y) :
    let F := SSet.yonedaEquiv f.val
    let z := (coherentIntervalPathIso.{s}.hom).app (op ⦋0⦌) PUnit.unit
    HEq ((componentFunctor F).map (homMk z))
      (homMk (coherentNerveEdgeEquiv x y f)) := by
  dsimp only
  rw [coherentNerveEdgeEquiv_apply]
  exact homMk_of_homMap _
    ((coherentNerveEdge_source f.val).symm.trans f.property.1)
    ((coherentNerveEdge_target f.val).symm.trans f.property.2) _

private theorem thinHomHEq {C : Type*} [Category* C]
    [∀ x y : C, Subsingleton (x ⟶ y)] {x x' y y' : C}
    (hx : x = x') (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y') :
    HEq f g := by
  subst x' y'
  exact heq_of_eq (Subsingleton.elim _ _)

private theorem map_heq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {x x' y y' : C} (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (h : HEq f g) : HEq (F.map f) (F.map g) := by
  subst x' y'
  cases h
  rfl

private theorem isIso_homMk_mk' {X : SSet.{s}} {x y : X _⦋0⦌}
    (e : X.Edge x y) {v : X _⦋1⦌} (h : e.edge = v) :
    IsIso (SSet.HomotopyCategory.homMk e) ↔
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' v)) := by
  rcases e with ⟨edge, hs, ht⟩
  subst x y v
  rfl

/-- Under the actual edge identification, invertibility in the coherent nerve
is invertibility in the component category of a locally Kan enrichment. -/
theorem coherentNerveEdgeEquiv_isIso_iff {C : SmallSimplicialCategory.{s}}
    [∀ x y : C, (x ⟶[SSet.{s}] y).KanComplex] {x y : C} (f : CoherentNerveEdge x y) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f.val))) ↔
      IsIso (homMk (coherentNerveEdgeEquiv x y f)) := by
  let N := simplicialNerveFunctor.obj C
  let P : SSet.{s} := Δ[1]
  let ε : coherentRealization.obj N ⟶ C := coherentRealizationAdjunction.counit.app C
  let H := (coherentRealizationComponentsIso.hom.app P).toFunctor
  let K := (coherentRealizationComponentsIso.hom.app N).toFunctor
  let t := SSet.yonedaEquiv f.val
  let g := (coherentRealizationStdSimplexIso.app ⦋1⦌).inv
  let u := (coherentIntervalPathIso.{s}.hom).app (op ⦋0⦌) PUnit.unit
  let k := (componentFunctor g).map (homMk u)
  let h := coherentRealization.map f.val
  have het : g ≫ h ≫ ε = t := by
    have he := coherentRealizationAdjunction_generator (X := N) ε f.val
    have he' : (coherentRealizationAdjunction.homEquiv N C) ε = 𝟙 N := by
      apply (coherentRealizationAdjunction.homEquiv N C).symm.injective
      rw [Equiv.symm_apply_apply]
      rw [Adjunction.homEquiv_counit, coherentRealization.map_id N, Category.id_comp]
    change ((coherentRealizationAdjunction.homEquiv N C) ε).app (op ⦋1⦌) t = _ at he
    rw [he'] at he
    exact he.symm
  let e := SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 P))
  have hv (i : Fin 2) :
      H.obj (of.{s, s} (g.obj (SimplicialThickening.mk (ULift.up i)))) =
        SSet.HomotopyCategory.mk (SSet.stdSimplex.obj₀Equiv.{s}.symm i) := by
    let a := g.obj (SimplicialThickening.mk (ULift.up i))
    have h₁ : coherentRealizationObjectsIso.hom.app P a = SSet.stdSimplex.obj₀Equiv.symm i := by
      rw [coherentRealizationObjectsIso_stdSimplex]
      have ha := congrArg (fun F : cosimplicialThickening.{s}.obj ⦋1⦌ ⟶ cosimplicialThickening.obj ⦋1⦌ ↦ F.obj (SimplicialThickening.mk (ULift.up i)))
        ((coherentRealizationStdSimplexIso.app ⦋1⦌).inv_hom_id)
      change (coherentRealizationStdSimplexIso.hom.app ⦋1⦌).obj a = _ at ha
      rw [ha]
      rfl
    have h₂ : coherentRealizationObjectsIso.inv.app P (SSet.stdSimplex.obj₀Equiv.{s}.symm i) = a := by
      rw [← h₁]
      exact ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app P) a
    change H.obj (of.{s, s} a) = _
    rw [← h₂]
    exact coherentRealizationComponentsIso_vertex _
  let Hthin := Cat.equivOfIso (ordinaryStandardIso.{s}.app ⦋1⦌)
  let (a b : SSet.HomotopyCategory P) : Subsingleton (a ⟶ b) :=
    ⟨fun u v ↦ Hthin.functor.map_injective
      ((orderHomThin (ULift.{s} (Fin 2)) (Hthin.functor.obj a) (Hthin.functor.obj b)).elim _ _)⟩
  have h₀ : H.obj ((componentFunctor g).obj (of coherentIntervalSource)) =
      SSet.HomotopyCategory.mk (P.δ 1 e.edge) := (hv 0).trans (by
        change _ = SSet.HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 P))
        rw [Category.comp_id, stdSimplex.δ_one_eq_const, ← SSet.yonedaEquiv_symm_zero,
          Equiv.apply_symm_apply])
  have h₁ : H.obj ((componentFunctor g).obj (of coherentIntervalTarget)) =
      SSet.HomotopyCategory.mk (P.δ 0 e.edge) := (hv 1).trans (by
        change _ = SSet.HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 P))
        rw [Category.comp_id, stdSimplex.δ_zero_eq_const, ← SSet.yonedaEquiv_symm_zero,
          Equiv.apply_symm_apply])
  have hk : HEq (H.map k) (SSet.HomotopyCategory.homMk e) :=
    thinHomHEq h₀ h₁ (H.map k) (SSet.HomotopyCategory.homMk e)
  let : (componentFunctor ε).IsEquivalence :=
    (LeanFormalizations.Quasicategories.SimplicialComponents.isEquivalence_iff _).2
      ⟨fun a b ↦ (isIso_iff_bijective (SSet.π₀Functor.map (ε.map a b))).1
        (simplicialGeometricWeakEquivalences_invertedBy_components _
          ((derivedCounit_weakEquivalence C).1 a b)), (derivedCounit_weakEquivalence C).2⟩
  let : K.IsEquivalence := (Cat.equivOfIso (coherentRealizationComponentsIso.app N)).isEquivalence_functor
  have hIso : IsIso ((mapHomotopyCategory f.val).map (H.map k)) ↔
      IsIso ((componentFunctor ε).map ((componentFunctor h).map k)) := by
    have hn := coherentRealizationComponentsIso_naturality f.val
    change IsIso ((H ⋙ mapHomotopyCategory f.val).map k) ↔ _
    rw [← hn]
    constructor
    · intro h₀'
      let : IsIso (K.map ((componentFunctor h).map k)) := h₀'
      let : IsIso ((componentFunctor h).map k) := isIso_of_reflects_iso _ K
      exact (componentFunctor ε).map_isIso _
    · intro h₀'
      let := h₀'
      let : IsIso ((componentFunctor h).map k) := isIso_of_reflects_iso _ (componentFunctor ε)
      exact K.map_isIso _
  -- Both descriptions send the single standard-interval component to the specified edge.
  have hLeft : IsIso ((mapHomotopyCategory f.val).map (H.map k)) ↔
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv f.val))) := by
    have hh := map_heq (mapHomotopyCategory f.val) h₀ h₁ hk
    have h₀' : IsIso ((mapHomotopyCategory f.val).map (H.map k)) ↔
        IsIso ((mapHomotopyCategory f.val).map (SSet.HomotopyCategory.homMk e)) :=
      isIso_heq (congrArg (mapHomotopyCategory f.val).obj h₀)
        (congrArg (mapHomotopyCategory f.val).obj h₁) hh
    rw [SSet.mapHomotopyCategory_map_homMk] at h₀'
    exact h₀'.trans (isIso_homMk_mk' (e.map f.val) (by
      change f.val.app _ (SSet.yonedaEquiv (𝟙 P)) = _
      rw [← SSet.yonedaEquiv_comp, Category.id_comp]))
  have hRight : IsIso ((componentFunctor ε).map ((componentFunctor h).map k)) ↔
      IsIso (homMk (coherentNerveEdgeEquiv x y f)) := by
    have hfun : componentFunctor (g ≫ h ≫ ε) =
        componentFunctor g ⋙ componentFunctor h ⋙ componentFunctor ε := by
      change componentFunctor (g.comp SSet.{s} (h.comp SSet.{s} ε)) = _
      rw [componentFunctor_comp, componentFunctor_comp]
    change IsIso ((componentFunctor g ⋙ componentFunctor h ⋙ componentFunctor ε).map (homMk u)) ↔ _
    rw [← hfun, het]
    exact isIso_heq (congrArg of ((coherentNerveEdge_source f.val).symm.trans f.property.1))
      (congrArg of ((coherentNerveEdge_target f.val).symm.trans f.property.2)) (nerveHom_value f)
  exact hLeft.symm.trans (hIso.trans hRight)


private theorem nerveQuasicategory (D : SmallSimplicialCategory.{s})
    [∀ x y : D, (x ⟶[SSet.{s}] y).KanComplex] :
    (simplicialNerveFunctor.obj D).Quasicategory := by
  let : ∀ x y : ForgetEnrichment SSet.{s} D, (x ⟶[SSet.{s}] y).KanComplex :=
    fun x y ↦ inferInstanceAs ((ForgetEnrichment.to SSet.{s} x ⟶[SSet.{s}]
      ForgetEnrichment.to SSet.{s} y).KanComplex)
  exact CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{s} D)

private theorem edge_eq_of_vertex_heq {D : SmallSimplicialCategory.{s}} {x y z : D}
    (hy : y = z) (e : CoherentNerveEdge x y) (e' : CoherentNerveEdge x z)
    (h : HEq (coherentNerveEdgeEquiv x y e) (coherentNerveEdgeEquiv x z e')) :
    e.val = e'.val := by
  subst z
  exact congrArg Subtype.val ((coherentNerveEdgeEquiv x y).injective (eq_of_heq h))

private theorem edge_invStruct_iff_isIso {X : SSet.{s}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : X.Edge x y) :
    Nonempty e.InvStruct ↔ IsIso (SSet.HomotopyCategory.homMk e) := by
  let F := (homotopyCategoryIsoEdgeHomotopyCategory X).hom.toFunctor
  let : F.IsEquivalence := (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)).isEquivalence_functor
  rw [SSet.edge_invStruct_iff_isIso₂, ← homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
  change IsIso (F.map _) ↔ _
  exact ⟨fun h ↦ let := h; isIso_of_reflects_iso _ F, fun h ↦ let := h; F.map_isIso _⟩

private theorem nerve_liftsEquivalenceEdges {C D : SmallSimplicialCategory.{s}}
    [∀ x y : C, (x ⟶[SSet.{s}] y).KanComplex]
    [∀ x y : D, (x ⟶[SSet.{s}] y).KanComplex]
    (p : C ⟶ D) (hp : BergnerFibrationConditions p) :
    LiftsEquivalenceEdges (simplicialNerveFunctor.map p) := by
  let := nerveQuasicategory C
  let := nerveQuasicategory D
  intro a e ha he
  let x := coherentNerveVertexEquiv C (SSet.yonedaEquiv a)
  let y := coherentNerveVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))
  have hs : coherentNerveVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) =
      p.obj x := by
    rw [← ha, SSet.yonedaEquiv_comp, coherentNerveVertexEquiv_naturality]
  let b : CoherentNerveEdge (p.obj x) y := ⟨e, hs, rfl⟩
  let v := coherentNerveEdgeEquiv (p.obj x) y b
  have hv : IsIso (homMk v) := (coherentNerveEdgeEquiv_isIso_iff b).1
    ((edge_invStruct_iff_isIso _).1 he)
  obtain ⟨z, hz, w, hw, heq⟩ := hp.lift_equivalence x y v hv
  let l := (coherentNerveEdgeEquiv x z).symm w
  refine ⟨l.val, ?_, ?_, ?_⟩
  · exact SSet.yonedaEquiv.injective ((coherentNerveVertexEquiv C).injective l.property.1)
  · let b' : CoherentNerveEdge (p.obj x) (p.obj z) := l.map p
    apply edge_eq_of_vertex_heq hz b' b
    rw [coherentNerveEdgeEquiv_naturality, Equiv.apply_symm_apply]
    exact heq_of_vertex_transport hz heq
  · apply (edge_invStruct_iff_isIso _).2
    apply (coherentNerveEdgeEquiv_isIso_iff l).2
    rw [Equiv.apply_symm_apply]
    exact hw


private def hornOrIso (i : Option (Σ n : ℕ, Fin (n + 2))) : Arrow (SmallSimplicialCategory.{s}) :=
  match i with
  | .none => Arrow.mk (coherentRealization.map coherentIso.sourceInclusion)
  | .some ⟨n, i⟩ => Arrow.mk (walkingSimplicialArrow.map Λ[n + 1, i].ι)

private abbrev hornOrIsoGenerators : MorphismProperty SmallSimplicialCategory.{s} :=
  ofHoms (fun i ↦ (hornOrIso.{s} i).hom)

section
variable [ModelCategory SmallSimplicialCategory.{s}]
variable (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
variable (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)

include hC hW in
private theorem hornOrIso_trivialCofibration :
    hornOrIsoGenerators.{s} ≤ trivialCofibrations SmallSimplicialCategory.{s} := by
  rintro _ _ _ ⟨(_ | ⟨n, i⟩)⟩
  · let := joyalModelCategory.{s}
    let : Mono (coherentIso.sourceInclusion : Δ[0] ⟶ _) := stdSimplex.isTerminalObj₀.mono_from _
    apply (isQuillenAdjunction_coherentRealization hC hW).map_trivialCofibration
    exact ⟨(joyalModelCategory_classes.{s}.1 ▸
      monomorphisms.infer_property (coherentIso.sourceInclusion : Δ[0] ⟶ _)),
      (joyalModelCategory_weakEquivalences_iff _).2
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
          coherentIso.categoricalEquivalence_sourceInclusion)⟩
  · exact walkingHorn_trivialCofibration hC hW n i

include hC in
/-- Over a locally Kan target, a weak equivalence passing both lifting tests
has Kan trivial fibrations on homs and is surjective on objects. -/
private theorem trivial_of_hornOrIso {D E : SmallSimplicialCategory.{s}}
    [∀ x y : D, (x ⟶[SSet.{s}] y).KanComplex] (q : E ⟶ D)
    (hr : hornOrIsoGenerators.rlp q) (hq : bergnerWeakEquivalences q) :
    trivialFibrations SmallSimplicialCategory.{s} q := by
  have hqf (x y : E) : Fibration (q.map x y) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro K L j hj
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    let k : Option (Σ n : ℕ, Fin (n + 2)) := .some ⟨n, i⟩
    have hm : hornOrIsoGenerators.{s} (hornOrIso.{s} k).hom :=
      MorphismProperty.ofHoms.mk k
    exact (hasLiftingProperty_walkingArrow_iff Λ[n + 1, i].ι q).1 (hr _ hm) x y
  have hqi : quasicategoryIsofibrations (simplicialNerveFunctor.map q) :=
    (quasicategoryIsofibrations_iff _).2 ⟨simplicialNerveMap_innerFibration q hqf,
      (coherentRealizationAdjunction.hasLiftingProperty_iff _ _).1 (hr (coherentRealization.map coherentIso.sourceInclusion) ⟨Option.none⟩)⟩
  let : ∀ x y : ForgetEnrichment SSet.{s} D, (x ⟶[SSet.{s}] y).KanComplex :=
    fun x y ↦ inferInstanceAs ((ForgetEnrichment.to SSet.{s} x ⟶[SSet.{s}]
      ForgetEnrichment.to SSet.{s} y).KanComplex)
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{s} D)
  let : InnerFibration (simplicialNerveFunctor.map q) := ((quasicategoryIsofibrations_iff _).1 hqi).1
  let : (simplicialNerveFunctor.obj E).Quasicategory := quasicategory_of_innerFibration (simplicialNerveFunctor.map q)
  let N := simplicialNerveFunctor
  have hqce : categoricalEquivalences (N.map q) := by
    let := joyalModelCategory.{s}
    apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    apply (joyalModelCategory_weakEquivalences_iff _).1
    apply (adjunct_weakEquivalence_iff _).2
    have e := coherentRealizationAdjunction.homEquiv_naturality_right_symm (𝟙 (N.obj E)) q
    change (coherentRealizationAdjunction.homEquiv (N.obj E) D).symm
      (𝟙 (N.obj E) ≫ N.map q) = _ at e
    rw [Category.id_comp] at e
    rw [e, Adjunction.homEquiv_counit, coherentRealization.map_id (N.obj E), Category.id_comp]
    let : ∀ x y : E, (x ⟶[SSet.{s}] y).KanComplex := fun x y ↦ by
      let := hqf x y
      exact isFibrant_of_fibration (q.map x y)
    exact bergnerWeakEquivalences.comp_mem _ _ (derivedCounit_weakEquivalence E) hq
  have hqn : (monomorphisms SSet.{s}).rlp (N.map q) := by
    have h := (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hqce
    exact rlp_monomorphisms_of_isofibration_of_fullyFaithful_of_essSurj _ hqi h.1 h.2
  have hs : Function.Surjective q.obj :=
    (hasLiftingProperty_objectGenerator_iff q).1
      ((coherentRealizationAdjunction.hasLiftingProperty_iff _ _).2
        (hqn _ (monomorphisms.infer_property (boundary 0).ι)))
  rw [trivialFibrations_eq_generating_rlp hC]
  exact (bergnerGenerators_rlp_iff _).2 ⟨hs, fun x y ↦ by
    let := hqf x y
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2
      (hq.1 x y)⟩

include hC hW in
/-- Factor the proposed fibration in the model structure. The fibration
factor has locally Kan source. Refactor the trivial cofibration using the walking
horns and coherent-source test. The second right factor is then a trivial
fibration, so the original trivial cofibration lifts against the proposed map. -/
private theorem fibration_of_local_and_coherentSource {C D : SmallSimplicialCategory.{s}}
    [∀ x y : D, (x ⟶[SSet.{s}] y).KanComplex] (p : C ⟶ D)
    (hp : ∀ x y : C, Fibration (p.map x y))
    (hi : HasLiftingProperty (coherentRealization.map coherentIso.sourceInclusion) p) :
    Fibration p := by
  let G := hornOrIsoGenerators.{s}
  let : IsLocallyPresentable.{s} SmallSimplicialCategory.{s} :=
    isLocallyPresentable_smallSimplicialCategory
  let : IsSmall.{s} G := by
    let : Small.{s} (Option (Σ n : ℕ, Fin (n + 2))) := small_lift.{0, 0, s} _
    exact isSmall_ofHoms (fun i ↦ (hornOrIso.{s} i).hom)
  let : HasFunctorialFactorization (weakSaturation.{s} G) G.rlp :=
    hasFunctorialFactorization_smallObject G
  let P := factorizationData (trivialCofibrations SmallSimplicialCategory.{s})
    (fibrations SmallSimplicialCategory.{s}) p
  let : Fibration P.p := (fibration_iff _).2 P.hp
  let : ∀ x y : P.Z, (x ⟶[SSet.{s}] y).KanComplex := fun x y ↦ by
    let := fibration_hom_of_bergner hC hW P.p x y
    exact isFibrant_of_fibration (P.p.map x y)
  let F := factorizationData (weakSaturation.{s} G) G.rlp P.i
  have hF : trivialCofibrations SmallSimplicialCategory.{s} F.i := by
    have hG := hornOrIso_trivialCofibration hC hW
    have hle : G.rlp.llp ≤ trivialCofibrations SmallSimplicialCategory.{s} := by
      rw [← fibrations_llp]
      apply antitone_llp
      rw [← trivialCofibrations_rlp]
      exact antitone_rlp hG
    exact hle _ (weakSaturation_le_llp_rlp G _ F.hi)
  let : WeakEquivalence F.i := (weakEquivalence_iff _).2 hF.2
  let : WeakEquivalence P.i := (weakEquivalence_iff _).2 P.hi.2
  have hq : bergnerWeakEquivalences F.p :=
    hW ▸ (weakEquivalence_iff _).1 (weakEquivalence_of_precomp_of_fac F.fac)
  have hqtr : trivialFibrations SmallSimplicialCategory.{s} F.p :=
    trivial_of_hornOrIso hC F.p F.hp hq
  have hpr : G.rlp p := by
    rintro _ _ _ ⟨(_ | ⟨n, i⟩)⟩
    · exact hi
    · apply (hasLiftingProperty_walkingArrow_iff _ p).2
      intro x y
      have h := (SSet.modelCategoryQuillen.fibration_iff _).1 (hp x y)
      apply h
      simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
      exact ⟨n, ⟨i⟩⟩
  have hL : HasLiftingProperty P.i F.p :=
    hasLiftingProperty_of_wfs (W₂ := trivialFibrations SmallSimplicialCategory.{s})
      _ _ P.hi.1 hqtr
  let := hL
  have hPi : G.rlp.llp P.i := G.rlp.llp.of_retract
    (RetractArrow.ofLeftLiftingProperty F.fac) (weakSaturation_le_llp_rlp G _ F.hi)
  let := hPi _ hpr
  exact (fibration_iff _).2 ((fibrations SmallSimplicialCategory.{s}).of_retract
    (RetractArrow.ofRightLiftingProperty P.fac) P.hp)

end

/-- The sufficiency direction of HTT A.3.2.24 over a locally Kan target,
for the Book model structure specified by its generating cofibrations and
Bergner weak equivalences. -/
theorem fibration_of_bergnerConditions [ModelCategory SmallSimplicialCategory.{s}]
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences)
    {C D : SmallSimplicialCategory.{s}} [∀ x y : D, (x ⟶[SSet.{s}] y).KanComplex]
    (p : C ⟶ D) (hp : BergnerFibrationConditions p) : Fibration p := by
  let (x y : C) : (x ⟶[SSet.{s}] y).KanComplex := by
    let := hp.local_fibration x y
    exact isFibrant_of_fibration (p.map x y)
  let := nerveQuasicategory D
  have h := (quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges
    (simplicialNerveFunctor.map p)).2
      ⟨simplicialNerveMap_innerFibration p hp.local_fibration, nerve_liftsEquivalenceEdges p hp⟩
  exact fibration_of_local_and_coherentSource hC hW p hp.local_fibration
    ((coherentRealizationAdjunction.hasLiftingProperty_iff _ _).2
      ((quasicategoryIsofibrations_iff _).1 h).2)

attribute [local instance] kanQuillenModelCategory

variable [ModelCategory A] {U : ObjectProperty A} [Small.{s} U.FullSubcategory]
variable (T : EnrichedTensors SSet.{s} A) (R : EnrichedCotensors SSet.{s} A)
variable (hT : T.IsModelCompatible)
variable [ModelCategory SmallSimplicialCategory.{s}]

include R hT in
/-- The actual joint endpoint functor is a fibration for the Book's Bergner
model structure. Only the binary product-map factorizations of the chunk enter. -/
theorem jointEndpoint_fibration (F : ProductFactorization.{s} U)
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences) :
    Fibration (jointEndpoint (U := U)) := by
  let B := smallModel (BifibrantChunk U)
  let k (X Y : B) : (X ⟶[SSet.{s}] Y).KanComplex := by
    let : IsCofibrant (originalObject (BifibrantChunk U) X).obj :=
      (originalObject (BifibrantChunk U) X).property.2.1
    let : IsFibrant (originalObject (BifibrantChunk U) Y).obj :=
      (originalObject (BifibrantChunk U) Y).property.2.2
    exact T.kanComplex_hom R hT _ _
  let (X Y : SimplicialCategoryProduct.obj B B) : (X ⟶[SSet.{s}] Y).KanComplex :=
    kanTensor (X.1 ⟶[SSet.{s}] Y.1) (X.2 ⟶[SSet.{s}] Y.2)
  exact fibration_of_bergnerConditions hC hW jointEndpoint (pathObject T R hT F).2.1

include R hT in
/-- HTT Theorem A.3.4.8 for a small simplicial chunk, in the Book's
recognized Bergner model structure. -/
theorem pathObject_in_bergnerModel (F : ProductFactorization.{s} U)
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences) :
    smallSection F ≫ jointEndpoint =
      SimplicialCategoryProduct.pair (𝟙 (smallModel (BifibrantChunk U))) (𝟙 _) ∧
    Fibration (jointEndpoint (U := U)) ∧ WeakEquivalence (smallSection F) := by
  refine ⟨section_jointEndpoint F, jointEndpoint_fibration T R hT F hC hW, ?_⟩
  rw [weakEquivalence_iff, hW]
  exact section_bergnerWeakEquivalence T R hT F

include R hT in
/-- The weak-equivalence-span path object with its two specified retractions. -/
def modelPathObject (F : ProductFactorization.{s} U)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences) :
    PathObject (smallModel (BifibrantChunk U)) where
  P := smallModel (Paths U)
  p₀ := smallMap leftEndpoint
  p₁ := smallMap rightEndpoint
  ι := smallSection F
  ι_p₀ := by rw [smallMap_comp, section_left, smallMap_id]
  ι_p₁ := by rw [smallMap_comp, section_right, smallMap_id]
  weakEquivalence_ι := by
    rw [weakEquivalence_iff, hW]
    exact section_bergnerWeakEquivalence T R hT F

include R hT in
/-- The Mathlib path object is good. Its joint map is the same endpoint pair
under the unique comparison of the two binary products. -/
theorem modelPathObject_isGood (F : ProductFactorization.{s} U)
    (hC : cofibrations SmallSimplicialCategory.{s} = weakSaturation.{s} bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{s} = bergnerWeakEquivalences) :
    (modelPathObject T R hT F hW).IsGood := by
  let B := smallModel (BifibrantChunk U)
  let hc := SimplicialCategoryProduct.isLimit B B
  let e := hc.conePointUniqueUpToIso (prodIsProd B B)
  have h₁ : e.hom ≫ prod.fst = SimplicialCategoryProduct.π₁ B B :=
    hc.conePointUniqueUpToIso_hom_comp (prodIsProd B B) ⟨WalkingPair.left⟩
  have h₂ : e.hom ≫ prod.snd = SimplicialCategoryProduct.π₂ B B :=
    hc.conePointUniqueUpToIso_hom_comp (prodIsProd B B) ⟨WalkingPair.right⟩
  have he : (modelPathObject T R hT F hW).p = jointEndpoint ≫ e.hom := by
    change prod.lift (smallMap leftEndpoint) (smallMap rightEndpoint) = _
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, h₁, jointEndpoint, SimplicialCategoryProduct.pair_π₁]
    · rw [prod.lift_snd, Category.assoc, h₂, jointEndpoint, SimplicialCategoryProduct.pair_π₂]
  let := jointEndpoint_fibration T R hT F hC hW
  constructor
  rw [he]
  infer_instance

end RecognizedBergnerModel

end

end EnrichedChunkPathObject
end HigherToposTheory
