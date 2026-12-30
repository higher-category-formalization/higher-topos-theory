module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Sign.DiscreteSlice
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter6.DiscreteRepresentableDensity
import HigherToposTheory.Chapter2.NerveLeftFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import HigherToposTheory.Chapter5.OrdinarySiftedCategories
import HigherToposTheory.Chapter1.NerveEdgeLocalization
import HigherToposTheory.Chapter5.StrictDiagramEvaluation
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import Mathlib.Tactic.FinCases
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Int.Basic

/-!
# The sign action on the integers and its discrete nerve over the classifying space

The action groupoid, sign maps and prism adapt
[Yonoha’s construction on Hub #3855](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3855#issuecomment-8026153654).
The slice comparison below exhibits the actual discrete object used by the band.
-/

section
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod
namespace SignLocalSystem
noncomputable section
inductive Base where | pt
instance : Groupoid Base where
  Hom _ _ := Bool
  id _ := false
  comp f g := f ^^ g
  inv f := f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl
  inv_comp f := by cases f <;> rfl
  comp_inv f := by cases f <;> rfl

def act (b : Bool) (n : ℤ) : ℤ := if b then -n else n
theorem act_xor (i j : Bool) (n : ℤ) : act (i ^^ j) n = act j (act i n) := by
  cases i <;> cases j <;> simp [act]
theorem act_twice (i : Bool) (n : ℤ) : act i (act i n) = n := by
  cases i <;> simp [act]

structure Total where
  val : ℤ

abbrev arrows (x y : Total) := {b : Bool // act b x.val = y.val}

instance : Groupoid Total where
  Hom := arrows
  id _ := ⟨false, rfl⟩
  comp f g := ⟨f.val ^^ g.val, by rw [act_xor, f.property, g.property]⟩
  inv f := ⟨f.val, (congrArg (act f.val) f.property).symm.trans (act_twice f.val _)⟩
  id_comp f := by apply Subtype.ext; change (false ^^ f.val) = f.val; cases f.val <;> rfl
  comp_id f := by apply Subtype.ext; change (f.val ^^ false) = f.val; cases f.val <;> rfl
  assoc f g h := by apply Subtype.ext; change ((f.val ^^ g.val) ^^ h.val) = (f.val ^^ (g.val ^^ h.val)); cases f.val <;> cases g.val <;> cases h.val <;> rfl
  inv_comp f := by apply Subtype.ext; change (f.val ^^ f.val) = false; cases f.val <;> rfl
  comp_inv f := by apply Subtype.ext; change (f.val ^^ f.val) = false; cases f.val <;> rfl

def proj : Total ⥤ Base where
  obj _ := Base.pt
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def fold (n : ℤ) : ℤ := if n < 0 then -n else n

def source := Discrete ℤ

def mapId : Discrete ℤ ⥤ Total := Discrete.functor (fun n ↦ ⟨n⟩)
def mapNeg : Discrete ℤ ⥤ Total := Discrete.functor (fun n ↦ ⟨-n⟩)
def mapFold : Discrete ℤ ⥤ Total := Discrete.functor (fun n ↦ ⟨fold n⟩)

def negComponent (x : Discrete ℤ) : mapId.obj x ⟶ mapNeg.obj x := ⟨true, rfl⟩
def foldComponent (x : Discrete ℤ) : mapId.obj x ⟶ mapFold.obj x :=
  ⟨decide (x.as < 0), by change act (decide (x.as < 0)) x.as = fold x.as; by_cases h : x.as < 0 <;> simp [act, fold, h]⟩

def negIso : mapId ≅ mapNeg := NatIso.ofComponents (fun x ↦ asIso (negComponent x)) (by
  intro x y f
  have h := Discrete.eq_of_hom f
  have hxy : x = y := Discrete.ext h
  subst y
  have hf : f = 𝟙 x := Subsingleton.elim _ _
  subst f
  simp)
def foldIso : mapId ≅ mapFold := NatIso.ofComponents (fun x ↦ asIso (foldComponent x)) (by
  intro x y f
  have h := Discrete.eq_of_hom f
  have hxy : x = y := Discrete.ext h
  subst y
  have hf : f = 𝟙 x := Subsingleton.elim _ _
  subst f
  simp)

theorem neg_projected_loop (x : Discrete ℤ) : proj.map (negIso.hom.app x) = true := rfl
theorem fold_projected_loop (x : Discrete ℤ) :
    proj.map (foldIso.hom.app x) = decide (x.as < 0) := rfl

def eta : Discrete ℤ ⥤ Base := (CategoryTheory.Functor.const _).obj Base.pt

theorem id_over_point : mapId ⋙ proj = eta := by
  apply CategoryTheory.Functor.ext
  · intro x y f
    have hxy : x = y := Discrete.ext (Discrete.eq_of_hom f)
    subst y
    have hf : f = 𝟙 x := Subsingleton.elim _ _
    subst f
    simp [eta]
  · intro x; rfl

theorem neg_over_point : mapNeg ⋙ proj = eta := by
  apply CategoryTheory.Functor.ext
  · intro x y f
    have hxy : x = y := Discrete.ext (Discrete.eq_of_hom f)
    subst y
    have hf : f = 𝟙 x := Subsingleton.elim _ _
    subst f
    simp [eta]
  · intro x; rfl

theorem fold_over_point : mapFold ⋙ proj = eta := by
  apply CategoryTheory.Functor.ext
  · intro x y f
    have hxy : x = y := Discrete.ext (Discrete.eq_of_hom f)
    subst y
    have hf : f = 𝟙 x := Subsingleton.elim _ _
    subst f
    simp [eta]
  · intro x; rfl

theorem fixed_identity_loop_iff (x y : Total) :
    (∃ f : x ⟶ y, proj.map f = 𝟙 Base.pt) ↔ x.val = y.val := by
  constructor
  · rintro ⟨f, hf⟩
    change f.val = false at hf
    have h := f.property
    rwa [hf] at h
  · intro h
    exact ⟨⟨false, h⟩, rfl⟩

theorem maps_not_fixed_hom :
    ¬ ∃ α : mapId ⟶ mapNeg, ∀ x, proj.map (α.app x) = 𝟙 Base.pt := by
  rintro ⟨α,hα⟩
  have h := (fixed_identity_loop_iff (mapId.obj (Discrete.mk 1)) (mapNeg.obj (Discrete.mk 1))).1
    ⟨α.app (Discrete.mk 1), hα _⟩
  change (1 : ℤ) = -1 at h
  exact (by decide : (1 : ℤ) ≠ -1) h

theorem fold_not_injective : ¬ Function.Injective fold := by
  intro h
  have he : fold 1 = fold (-1) := by decide
  have hn := h he
  exact (by decide : (1 : ℤ) ≠ -1) hn

theorem fold_not_additive : ¬ ∀ x y : ℤ, fold (x+y)=fold x+fold y := by
  intro h
  have hh := h 1 (-1)
  change fold 0 = fold 1 + fold (-1) at hh
  exact (by decide : fold 0 ≠ fold 1 + fold (-1)) hh

-- The literal original underlying nerve prism of the selected transformation.
def prismFunctor {F G : Discrete ℤ ⥤ Total} (a : F ⟶ G) : Discrete ℤ × Fin 2 ⥤ Total :=
  Functor.curryingFlipEquiv (ComposableArrows.mk₁ a)

def prism {F G : Discrete ℤ ⥤ Total} (a : F ⟶ G) :
    nerve (Discrete ℤ) ⊗ nerve (Fin 2) ⟶ nerve Total where
  app _ := ↾fun x ↦ x.1.prod' x.2 ⋙ prismFunctor a
  naturality _ _ _ := rfl

theorem prism_zero {F G : Discrete ℤ ⥤ Total} (a : F ⟶ G)
    (n : SimplexCategoryᵒᵖ) (x : (nerve (Discrete ℤ)).obj n) :
    (prism a).app n (x, (CategoryTheory.Functor.const _).obj (0 : Fin 2)) = (nerveMap F).app n x := by
  apply CategoryTheory.Functor.ext
  · intro i j f
    change F.map (x.map f) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (x.map f) ≫ 𝟙 _
    simp
  · intro i; rfl

theorem prism_one {F G : Discrete ℤ ⥤ Total} (a : F ⟶ G)
    (n : SimplexCategoryᵒᵖ) (x : (nerve (Discrete ℤ)).obj n) :
    (prism a).app n (x, (CategoryTheory.Functor.const _).obj (1 : Fin 2)) = (nerveMap G).app n x := by
  apply CategoryTheory.Functor.ext
  · intro i j f
    change G.map (x.map f) ≫ 𝟙 _ = 𝟙 _ ≫ G.map (x.map f) ≫ 𝟙 _
    simp
  · intro i; rfl

def unitIntervalEdge : ComposableArrows (Fin 2) 1 :=
  ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))

def pointDegEdge (x : ℤ) : ComposableArrows (Discrete ℤ) 1 :=
  ComposableArrows.mk₁ (𝟙 (Discrete.mk x))

theorem prism_cross_loop {F G : Discrete ℤ ⥤ Total} (a : F ⟶ G) (x : ℤ) :
    proj.map (((prism a).app (op ⦋1⦌) (pointDegEdge x, unitIntervalEdge)).map' 0 1)
      = proj.map (a.app (Discrete.mk x)) := by
  change proj.map ((F.map (𝟙 (Discrete.mk x))) ≫ a.app (Discrete.mk x)) = _
  simp

end
end SignLocalSystem
namespace SignLocalSystem
noncomputable section
def beta : ComposableArrows Base 1 := ComposableArrows.mk₁ (show Base.pt ⟶ Base.pt from true)
theorem checkProject :
    prismFunctor negIso.hom ⋙ proj = CategoryTheory.Prod.snd (Discrete ℤ) (Fin 2) ⋙ beta := by
  apply CategoryTheory.Functor.ext
  · rintro ⟨x,i⟩ ⟨y,j⟩ f
    have hxy : x = y := Discrete.ext (Discrete.eq_of_hom f.1)
    subst y
    fin_cases i <;> fin_cases j
    · have hf : f = 𝟙 _ := by apply Prod.ext <;> exact Subsingleton.elim _ _
      subst f
      rfl
    · have hf : f = (𝟙 x, homOfLE (by decide : (0 : Fin 2) ≤ 1)) := by apply Prod.ext <;> exact Subsingleton.elim _ _
      subst f
      rfl
    · exact False.elim (by have h := leOfHom f.2; exact absurd h (by decide : ¬ (1 : Fin 2) ≤ 0))
    · have hf : f = 𝟙 _ := by apply Prod.ext <;> exact Subsingleton.elim _ _
      subst f
      rfl
  · rintro ⟨x,i⟩
    fin_cases i <;> rfl

theorem checkAllDegrees (n : SimplexCategoryᵒᵖ) (x : (nerve (Discrete ℤ)).obj n)
    (t : (nerve (Fin 2)).obj n) :
    (nerveMap proj).app n ((prism negIso.hom).app n (x,t)) = (nerveMap beta).app n t := by
  change (x.prod' t) ⋙ (prismFunctor negIso.hom ⋙ proj) = t ⋙ beta
  rw [checkProject]
  rfl

theorem checkNegativeControl :
    ¬ ∃ b : ComposableArrows Base 1, ∀ (n : SimplexCategoryᵒᵖ)
      (x : (nerve (Discrete ℤ)).obj n) (t : (nerve (Fin 2)).obj n),
      (nerveMap proj).app n ((prism foldIso.hom).app n (x,t)) = (nerveMap b).app n t := by
  rintro ⟨b,h⟩
  have he := (h (op ⦋1⦌) (pointDegEdge (-1)) unitIntervalEdge).trans
    (h (op ⦋1⦌) (pointDegEdge 1) unitIntervalEdge).symm
  let label : (nerve Base).obj (op ⦋1⦌) → Bool := fun z => z.map' 0 1
  have falseEq : true = false := congrArg label he
  contradiction

theorem checkProjectionSquare :
    prism negIso.hom ≫ nerveMap proj =
      CartesianMonoidalCategory.snd _ _ ≫ nerveMap beta := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  exact checkAllDegrees n z.1 z.2
end
end SignLocalSystem
namespace SignLocalSystem
open CategoryTheory.Limits MonoidalClosed CartesianMonoidalCategory
noncomputable section
abbrev P := (ihom (nerve (Discrete ℤ))).map (nerveMap proj)
abbrev Q := MonoidalClosed.curry (CartesianMonoidalCategory.snd (nerve (Discrete ℤ)) (nerve Base))
theorem strictCompatibility : MonoidalClosed.curry (prism negIso.hom) ≫ P = nerveMap beta ≫ Q := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
    checkProjectionSquare]
  simp
def signPath : nerve (Fin 2) ⟶ pullback P Q :=
  pullback.lift (MonoidalClosed.curry (prism negIso.hom)) (nerveMap beta) strictCompatibility
def endpoint (i : Fin 2) : nerve (Fin 1) ⟶ nerve (Fin 2) :=
  nerveMap ((CategoryTheory.Functor.const _).obj i)
theorem signPath_zero :
    MonoidalClosed.uncurry (endpoint 0 ≫ signPath ≫ pullback.fst P Q) =
      CartesianMonoidalCategory.fst _ _ ≫ nerveMap mapId := by
  rw [signPath, pullback.lift_fst, uncurry_natural_left, uncurry_curry]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  exact prism_zero negIso.hom n z.1
theorem signPath_one :
    MonoidalClosed.uncurry (endpoint 1 ≫ signPath ≫ pullback.fst P Q) =
      CartesianMonoidalCategory.fst _ _ ≫ nerveMap mapNeg := by
  rw [signPath, pullback.lift_fst, uncurry_natural_left, uncurry_curry]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro z
  exact prism_one negIso.hom n z.1
theorem signPath_base : signPath ≫ pullback.snd P Q = nerveMap beta := by
  rw [signPath, pullback.lift_snd]
end
end SignLocalSystem
namespace SignLocalSystem
open CategoryTheory.EnrichedOrdinaryCategory CategoryTheory.Limits MonoidalClosed CartesianMonoidalCategory Enriched.FunctorCategory
noncomputable section
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}

abbrev topZ := nerve (Discrete ℤ)
abbrev pt := nerve (Discrete Unit)
def r : topZ ⟶ pt := nerveMap ((CategoryTheory.Functor.const _).obj (Discrete.mk ()))
def A : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ r
def B : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ (nerveMap proj)
def familyPrism (j : Fin 2) : A.obj j ⊗ nerve (Fin 2) ⟶ B.obj j := by
  match j with
  | 0 => exact prism negIso.hom
  | 1 => exact CartesianMonoidalCategory.snd pt _ ≫ nerveMap beta

theorem prismNatural (a b : Fin 2) (f : a ⟶ b) :
    familyPrism a ≫ B.map f = (A.map f ▷ nerve (Fin 2)) ≫ familyPrism b := by
  fin_cases a <;> fin_cases b
  · have : f = 𝟙 _ := Subsingleton.elim _ _
    subst f
    simp
  · change prism negIso.hom ≫ nerveMap proj =
      (r ▷ nerve (Fin 2)) ≫ CartesianMonoidalCategory.snd pt _ ≫ nerveMap beta
    rw [checkProjectionSquare]
    simp
  · exact False.elim (by have h := leOfHom f; exact absurd h (by decide : ¬ (1 : Fin 2) ≤ 0))
  · have : f = 𝟙 _ := Subsingleton.elim _ _
    subst f
    simp

set_option backward.isDefEq.respectTransparency false in
def enrichedSignPath : nerve (Fin 2) ⟶ enrichedHom SSet.{0} A B :=
  end_.lift (fun j ↦ MonoidalClosed.curry (familyPrism j)) (fun a b f ↦ by
    change MonoidalClosed.curry (familyPrism a) ≫ eHomWhiskerLeft SSet.{0} (A.obj a) (B.map f) =
      MonoidalClosed.curry (familyPrism b) ≫ eHomWhiskerRight SSet.{0} (A.map f) (B.obj b)
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft, enrichedOrdinaryCategorySelf_eHomWhiskerRight,
      ← curry_natural_right, curry_pre_app, prismNatural])
set_option backward.isDefEq.respectTransparency false in
theorem enrichedComponent (j : Fin 2) :
    enrichedSignPath ≫ enrichedHomπ SSet.{0} A B j = MonoidalClosed.curry (familyPrism j) := by
  unfold enrichedSignPath enrichedHomπ
  exact end_.lift_π (F := diagram SSet.{0} A B) (fun j ↦ MonoidalClosed.curry (familyPrism j)) _ j
theorem enrichedTop :
    enrichedSignPath ≫ enrichedHomπ SSet.{0} A B 0 = signPath ≫ pullback.fst P Q := by
  rw [enrichedComponent, signPath, pullback.lift_fst]
  rfl
theorem enrichedBottom :
    MonoidalClosed.uncurry (enrichedSignPath ≫ enrichedHomπ SSet.{0} A B 1) =
      CartesianMonoidalCategory.snd pt _ ≫ signPath ≫ pullback.snd P Q := by
  rw [enrichedComponent, uncurry_curry, signPath_base]
  rfl
end
end SignLocalSystem

open CategoryTheory MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.StrictDiagram LeanFormalizations.Quasicategories
open scoped Simplicial

namespace SignSquares
noncomputable section
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J

abbrev D := KanDiagram (Fin 2)
def interval : (Δ[1] : SSet.{1}) ⟶ (SSet.uliftFunctor.{1,0}).obj (nerve (Fin 2)) :=
  SSet.yonedaEquiv.symm ⟨ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩

def evaluateArrow : SimplicialNerve D ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0} :=
  MonoidalClosed.curry ((interval ▷ SimplicialNerve D) ≫ evalNerve (Fin 2))

theorem bridge {A B : D} (f g : A ⟶ B)
    (h : Edge (simplicialHomVertex f) (simplicialHomVertex g)) :
    Nonempty (Edge
      ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom f).map evaluateArrow))
      ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom g).map evaluateArrow))) := by
  apply (homMk_eq_iff_nonempty_cylinderMappingFiberEdge _ _).mp
  rw [← SSet.mapHomotopyCategory_map_homMk, ← SSet.mapHomotopyCategory_map_homMk,
    homMk_nerveEdgeOfHom_eq h]
end
end SignSquares
namespace SignSquares
noncomputable section
open SignLocalSystem
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J

def Zdiagram : D := ⟨A, by
  intro j
  fin_cases j
  · change (nerve (Discrete ℤ)).KanComplex
    exact kanComplex_nerve_of_isGroupoid _
  · change (nerve (Discrete Unit)).KanComplex
    exact kanComplex_nerve_of_isGroupoid _⟩
def Ediagram : D := ⟨B, by
  intro j
  fin_cases j
  · change (nerve Total).KanComplex
    exact kanComplex_nerve_of_isGroupoid _
  · change (nerve Base).KanComplex
    exact kanComplex_nerve_of_isGroupoid _⟩
def pathSimplex : (Zdiagram ⟶[SSet.{0}] Ediagram) _⦋1⦌ :=
  enrichedSignPath.app (op ⦋1⦌) unitIntervalEdge
theorem evaluatedPath :
    ∃ f g : Zdiagram ⟶ Ediagram,
      simplicialHomVertex f = (Zdiagram ⟶[SSet.{0}] Ediagram).δ 1 pathSimplex ∧
      simplicialHomVertex g = (Zdiagram ⟶[SSet.{0}] Ediagram).δ 0 pathSimplex ∧
      Nonempty (Edge
        ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom f).map evaluateArrow))
        ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom g).map evaluateArrow))) := by
  obtain ⟨f,hf⟩ := (simplicialHomVertex_bijective Zdiagram Ediagram).2
    ((Zdiagram ⟶[SSet.{0}] Ediagram).δ 1 pathSimplex)
  obtain ⟨g,hg⟩ := (simplicialHomVertex_bijective Zdiagram Ediagram).2
    ((Zdiagram ⟶[SSet.{0}] Ediagram).δ 0 pathSimplex)
  exact ⟨f,g,hf,hg,bridge f g (Edge.mk pathSimplex hf.symm hg.symm)⟩
end
end SignSquares

namespace SignSquares
noncomputable section
open SignLocalSystem CategoryTheory.EnrichedOrdinaryCategory
open Enriched.FunctorCategory MonoidalClosed
attribute [local instance 3000] kanEnrichment kanEnriched
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}
local instance (J : Type) [SmallCategory J] : EnrichedOrdinaryCategory SSet.{0} (J ⥤ SSet.{0}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{0} SSet.{0} J

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def signEnd (i : Fin 2) : 𝟙_ SSet.{0} ⟶ nerve (Fin 2) where
  app _ := ↾fun _ ↦ (CategoryTheory.Functor.const _).obj i
  naturality _ _ _ := rfl

theorem faceComponent (f : Zdiagram ⟶ Ediagram) (k i : Fin 2)
    (hf : simplicialHomVertex f = (Zdiagram ⟶[SSet.{0}] Ediagram).δ k pathSimplex)
    (hi : (nerve (Fin 2)).δ k unitIntervalEdge = (signEnd i).app (op ⦋0⦌) PUnit.unit)
    (j : Fin 2) :
    f.hom.app j = (ρ_ (A.obj j)).inv ≫ (A.obj j ◁ signEnd i) ≫ familyPrism j := by
  have H : Enriched.FunctorCategory.homEquiv SSet.{0} (show A ⟶ B from f.hom) =
      signEnd i ≫ enrichedSignPath := by
    apply (SSet.unitHomEquiv _).injective
    refine hf.trans ?_
    change (enrichedHom SSet.{0} A B).map (SimplexCategory.δ k).op
      (enrichedSignPath.app (op ⦋1⦌) unitIntervalEdge) =
      enrichedSignPath.app (op ⦋0⦌) ((signEnd i).app (op ⦋0⦌) PUnit.unit)
    rw [← hi]
    exact congr($(enrichedSignPath.naturality (SimplexCategory.δ k).op) unitIntervalEdge).symm
  have h := congrArg (fun u ↦ u ≫ enrichedHomπ SSet.{0} A B j) H
  dsimp only at h
  rw [homEquiv_apply_π, Category.assoc, enrichedComponent] at h
  change curry' (f.hom.app j) = signEnd i ≫ MonoidalClosed.curry (familyPrism j) at h
  have h' := congrArg MonoidalClosed.uncurry' h
  rw [uncurry'_curry'] at h'
  unfold MonoidalClosed.uncurry' at h'
  rw [uncurry_natural_left, uncurry_curry] at h'
  exact h'

theorem evaluatedPathFaces :
    ∃ f g : Zdiagram ⟶ Ediagram,
      f.hom.app 0 = nerveMap mapId ∧ g.hom.app 0 = nerveMap mapNeg ∧
      Nonempty (Edge
        ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom f).map evaluateArrow))
        ((cylinderMappingFiberVertexEquiv _ _).symm ((nerveEdgeOfHom g).map evaluateArrow))) := by
  obtain ⟨f,g,hf,hg,h⟩ := evaluatedPath
  refine ⟨f,g,?_,?_,h⟩
  · rw [faceComponent f 1 0 hf (ComposableArrows.ext₀ rfl) 0]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact prism_zero negIso.hom n x
  · rw [faceComponent g 0 1 hg (ComposableArrows.ext₀ rfl) 0]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact prism_one negIso.hom n x

end
end SignSquares

namespace SignLocalSystem
open CategoryTheory.Limits
noncomputable section

def signPoint : pt ⟶ nerve Base :=
  nerveMap ((CategoryTheory.Functor.const (Discrete Unit)).obj Base.pt)

private theorem mapId_label {i j : Discrete ℤ} (f : i ⟶ j) :
    proj.map (mapId.map f) = false := by
  have hij : i = j := Discrete.ext (Discrete.eq_of_hom f)
  subst j
  have hf : f = 𝟙 i := Subsingleton.elim _ _
  subst f
  rw [mapId.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem signStrictPullback :
    IsPullback (nerveMap mapId) r (nerveMap proj) signPoint := by
  have hw : nerveMap mapId ≫ nerveMap proj = r ≫ signPoint :=
    congrArg (fun F : Discrete ℤ ⥤ Base ↦ nerveMap F) id_over_point
  apply IsPullback.of_forall_isPullback_app
  intro d
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun k : topZ ⟶ nerve Base ↦ k.app d) hw, ?_, ?_⟩
  · intro x y h
    exact ComposableArrows.ext (fun i ↦ Discrete.ext
      (congrArg (fun z : (nerve Total).obj d ↦ (z.obj i).val) h.1))
      (fun _ _ ↦ Subsingleton.elim _ _)
  · intro x t h
    have label : ∀ {i j : Fin (d.unop.len + 1)} (f : i ⟶ j), proj.map (x.map f) = 𝟙 Base.pt := by
      intro i j f
      exact congrArg (fun z : (nerve Base).obj d ↦ (show Bool from z.map f)) h
    let y : Fin (d.unop.len + 1) ⥤ Discrete ℤ :=
      { obj := fun i ↦ Discrete.mk (x.obj i).val
        map := fun {i j} f ↦ ⟨(fixed_identity_loop_iff (x.obj i) (x.obj j)).mp
          ⟨x.map f, label f⟩⟩
        map_id := fun _ ↦ Subsingleton.elim _ _
        map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
    refine ⟨y, ?_, ComposableArrows.ext (fun i ↦ Discrete.ext (Subsingleton.elim _ _))
      (fun _ _ ↦ Subsingleton.elim _ _)⟩
    change y ⋙ mapId = x
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro i j f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.comp_map]
    apply Subtype.ext
    exact (mapId_label (y.map f)).trans (label f).symm

end
end SignLocalSystem

namespace SignLocalSystem
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

theorem signCofibered : HigherToposTheory.CofiberedInGroupoids proj := by
  constructor
  · intro x y b
    cases y
    refine ⟨⟨act b x.val⟩, ⟨b, rfl⟩, rfl, ?_⟩
    exact Category.comp_id b
  · intro x y a z
    constructor
    · intro k₁ k₂ he
      exact (cancel_epi a).mp (show a ≫ k₁ = a ≫ k₂ from congrArg (fun p => p.val.1) he)
    · rintro ⟨⟨g, h⟩, hh⟩
      let k : y ⟶ z := CategoryTheory.inv a ≫ g
      have hak : a ≫ k = g := by simp [k]
      have hfk : proj.map k = h := by
        apply (cancel_epi (proj.map a)).mp
        rw [← proj.map_comp, hak]
        exact hh.symm
      exact ⟨k, Subtype.ext (Prod.ext hak hfk)⟩

theorem signFibration : Fibration (nerveMap proj) := by
  let : (nerve Base).KanComplex := kanComplex_nerve_of_isGroupoid _
  exact HigherToposTheory.fibration_of_isLeftFibration_of_kanComplex _
    ((HigherToposTheory.cofiberedInGroupoids_iff_isLeftFibration_nerveMap proj).mp signCofibered)

end SignLocalSystem

namespace SignLocalSystem
open CategoryTheory.Limits CategoryTheory.MorphismProperty
noncomputable section
set_option backward.isDefEq.respectTransparency false

def signPointIso : (Δ[0] : SSet.{0}) ≅ pt where
  hom := SSet.const ((CategoryTheory.Functor.const (Fin 1)).obj (Discrete.mk ()))
  inv := SSet.stdSimplex.isTerminalObj₀.from _
  hom_inv_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact ComposableArrows.ext (fun i ↦ Discrete.ext (Subsingleton.elim _ _))
      (fun _ _ ↦ Subsingleton.elim _ _)

theorem signPoint_unique (v : (Δ[0] : SSet.{0}) ⟶ nerve Base) :
    v = signPointIso.hom ≫ signPoint := by
  apply SSet.yonedaEquiv.injective
  apply ComposableArrows.ext₀
  exact (show ∀ x y : Base, x = y from by rintro ⟨⟩ ⟨⟩; rfl) _ _

def signVertexFiberIso (v : (Δ[0] : SSet.{0}) ⟶ nerve Base) :
    pullback (nerveMap proj) v ≅ topZ :=
  asIso (pullback.map (nerveMap proj) v (nerveMap proj) signPoint
    (𝟙 _) signPointIso.hom (𝟙 _) (by simp)
    ((Category.comp_id _).trans (signPoint_unique v))) ≪≫
    signStrictPullback.isoPullback.symm

theorem signVertexFiberTruncated (v : (Δ[0] : SSet.{0}) ⟶ nerve Base) :
    IsHomotopyTruncated 0 (pullback (nerveMap proj) v) := by
  let e := signVertexFiberIso v ≪≫ asIso (HigherToposTheory.RelativeNerve.discreteNerveToConstant ℤ)
  exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences.of_isIso e.hom) 0).2
      (isHomotopyTruncated_zero_const ℤ)

end
end SignLocalSystem

namespace SignLocalSystem.SignAdd
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev V (d : SimplexCategoryᵒᵖ) := Fin (d.unop.len + 1)
variable {d e : SimplexCategoryᵒᵖ}

def fiber (b : (nerve Base).obj d) : AddSubgroup (V d → ℤ) where
  carrier := {v | ∀ (i j : V d) (f : i ⟶ j), act (b.map f) (v i) = v j}
  zero_mem' := by
    intro i j f
    change act (b.map f) 0 = 0
    simp [act]
  add_mem' := by
    intro v w hv hw i j f
    change act (b.map f) (v i + w i) = v j + w j
    rw [← hv i j f, ← hw i j f]
    exact (show ∀ t : Bool, act t (v i + w i) = act t (v i) + act t (w i) from by intro t; cases t <;> simp [act, add_comm]) (b.map f)
  neg_mem' := by
    intro v hv i j f
    change act (b.map f) (-v i) = -v j
    rw [← hv i j f]
    exact (show ∀ t : Bool, act t (-v i) = -act t (v i) from by intro t; cases t <;> simp [act]) (b.map f)

def pull (u : d ⟶ e) (b : (nerve Base).obj d) :
    fiber b →+ fiber ((nerve Base).map u b) where
  toFun v := ⟨fun i ↦ v.val ((SimplexCategory.toCat.map u.unop).toFunctor.obj i),
    fun _ _ f ↦ v.property _ _ ((SimplexCategory.toCat.map u.unop).toFunctor.map f)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def lift (b : (nerve Base).obj d) (v : fiber b) : (nerve Total).obj d where
  obj i := ⟨v.val i⟩
  map {i j} f := ⟨b.map f, v.property i j f⟩
  map_id i := by apply Subtype.ext; exact b.map_id i
  map_comp f g := by apply Subtype.ext; exact b.map_comp f g

theorem lift_pull (u : d ⟶ e) (b : (nerve Base).obj d) (v : fiber b) :
    lift _ (pull u b v) = (nerve Total).map u (lift b v) := rfl

theorem lift_add (b : (nerve Base).obj d) (v w : fiber b) (i : V d) :
    ((lift b (v + w)).obj i).val =
      ((lift b v).obj i).val + ((lift b w).obj i).val := rfl

private theorem base_ext {x y : (nerve Base).obj d}
    (h : ∀ (i j : V d) (f : i ⟶ j), (show Bool from x.map f) = y.map f) : x = y := by
  refine CategoryTheory.Functor.ext (fun i ↦ by cases x.obj i; cases y.obj i; rfl) ?_
  intro i j f
  have aux : ∀ {a b c k : Base} (p : a = b) (q : c = k) (g : b ⟶ c),
      (show Bool from eqToHom p ≫ g ≫ eqToHom q) = (show Bool from g) := by
    rintro a b c k rfl rfl g
    simp
  exact (h i j f).trans (aux _ _ _).symm

theorem lift_proj (b : (nerve Base).obj d) (v : fiber b) :
    (nerveMap proj).app d (lift b v) = b :=
  base_ext (fun _ _ _ ↦ rfl)

def coords (x : (nerve Total).obj d) : fiber ((nerveMap proj).app d x) :=
  ⟨fun i ↦ (x.obj i).val, fun _ _ f ↦ (x.map f).property⟩

theorem lift_coords (x : (nerve Total).obj d) :
    lift _ (coords x) = x := rfl

abbrev values (X : Over (nerve Base)) :=
  ∀ (n : SimplexCategoryᵒᵖ), X.left.obj n → V n → ℤ

def sections (X : Over (nerve Base)) : AddSubgroup (values X) where
  carrier := {v | (∀ n x, v n x ∈ fiber (X.hom.app n x)) ∧
    ∀ (n m : SimplexCategoryᵒᵖ) (u : n ⟶ m) (x : X.left.obj n) (i : V m),
      v m (X.left.map u x) i = v n x ((SimplexCategory.toCat.map u.unop).toFunctor.obj i)}
  zero_mem' := ⟨fun _ _ ↦ (fiber _).zero_mem, fun _ _ _ _ _ ↦ rfl⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨fun n x ↦ (fiber _).add_mem (ha.1 n x) (hb.1 n x),
      fun n m u x i ↦ congrArg₂ (· + ·) (ha.2 n m u x i) (hb.2 n m u x i)⟩
  neg_mem' := by
    intro a ha
    exact ⟨fun n x ↦ (fiber _).neg_mem (ha.1 n x),
      fun n m u x i ↦ congrArg Neg.neg (ha.2 n m u x i)⟩

def restrict {X Y : Over (nerve Base)} (f : X ⟶ Y) : sections Y →+ sections X where
  toFun v := ⟨fun n x ↦ v.val n (f.left.app n x), by
    constructor
    · intro n x
      have h : Y.hom.app n (f.left.app n x) = X.hom.app n x :=
        congrArg (fun k : X.left ⟶ nerve Base ↦ k.app n x) (Over.w f)
      rw [← h]
      exact v.property.1 n _
    · intro n m u x i
      have h : f.left.app m (X.left.map u x) = Y.left.map u (f.left.app n x) :=
        congr($(f.left.naturality u) x)
      dsimp only
      rw [h]
      exact v.property.2 n m u _ i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def strictSections : (Over (nerve Base))ᵒᵖ ⥤ CommGrpCat.{0} where
  obj X := CommGrpCat.of (Multiplicative (sections X.unop))
  map f := CommGrpCat.ofHom (AddMonoidHom.toMultiplicative (restrict f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

end
end SignLocalSystem.SignAdd

namespace SignLocalSystem.SignAdd
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d : SimplexCategoryᵒᵖ} {X : Over (nerve Base)}

theorem lift_ext {a b : (nerve Base).obj d} (v : fiber a) (w : fiber b)
    (h : a = b) (hv : ∀ i, v.val i = w.val i) : lift a v = lift b w := by
  subst b
  exact congrArg (lift a) (Subtype.ext (funext hv))

abbrev E := Over.mk (nerveMap proj)

def realize (v : sections X) : X.left ⟶ nerve Total where
  app n := ↾fun x ↦ lift (X.hom.app n x) ⟨v.val n x, v.property.1 n x⟩
  naturality n m u := by
    apply ConcreteCategory.hom_ext
    intro x
    exact lift_ext _ (pull u _ ⟨v.val n x, v.property.1 n x⟩)
      congr($(X.hom.naturality u) x) (v.property.2 n m u x)

def overMap (v : sections X) : X ⟶ E :=
  Over.homMk (realize v) (by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact lift_proj (X.hom.app n x) ⟨v.val n x, v.property.1 n x⟩)

theorem over_eq (f : X ⟶ E) (n : SimplexCategoryᵒᵖ) (x : X.left.obj n) :
    (nerveMap proj).app n (f.left.app n x) = X.hom.app n x :=
  congrArg (fun k : X.left ⟶ nerve Base ↦ k.app n x) (Over.w f)

def readMap (f : X ⟶ E) : sections X :=
  ⟨fun n x i ↦ ((f.left.app n x).obj i).val, by
    constructor
    · intro n x
      rw [← over_eq f n x]
      exact (coords (f.left.app n x)).property
    · intro n m u x i
      exact congrArg (fun z : (nerve Total).obj m ↦ (z.obj i).val)
        (show f.left.app m (X.left.map u x) = (nerve Total).map u (f.left.app n x)
          from congr($(f.left.naturality u) x))⟩

def strictChart : (strictSections ⋙ forget _).RepresentableBy E where
  homEquiv {X} :=
    { toFun := fun f ↦ Multiplicative.ofAdd (readMap f)
      invFun := fun v ↦ overMap v.toAdd
      left_inv := by
        intro f
        apply (Over.forget (nerve Base)).map_injective
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro x
        exact lift_ext ⟨(readMap f).val n x, (readMap f).property.1 n x⟩
          (coords (f.left.app n x)) (over_eq f n x).symm (fun _ ↦ rfl)
      right_inv := fun _ ↦ rfl }
  homEquiv_comp _ _ := rfl

end
end SignLocalSystem.SignAdd
namespace SignLocalSystem
open SSet HigherToposTheory
open scoped SSet.modelCategoryQuillen
local instance : (nerve Total).KanComplex := kanComplex_nerve_of_isGroupoid _
local instance : (nerve Base).KanComplex := kanComplex_nerve_of_isGroupoid _
theorem signSlice : IsTruncatedObject 0 (overcategoryVertex (spacesEdge (nerveMap proj))) := by
  let := signFibration
  exact truncatedSliceVertex _ signVertexFiberTruncated
namespace SignAdd
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory CategoryTheory.Over.braidedCategory
noncomputable abbrev strictGroup : CommGrpObj E := CommGrpObj.ofRepresentableBy E strictSections strictChart
end SignAdd
end SignLocalSystem

end
