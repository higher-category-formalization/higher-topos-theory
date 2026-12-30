module

public import HigherToposTheory.Chapter7.WielandSingularCircleCover
public import HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.CategoryTheory.Action

import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal

/-!
# The singular homotopy quotient in Wieland's example

The finite kernel of the original quotient acts on every singular simplex of
the larger circle by actual circle translation. In each degree its action
groupoid is equivalent to the discrete set of simplices of the smaller circle.
The diagonal of the bisimplicial nerve of these action groupoids (the simplicial
homotopy quotient) therefore maps by a weak equivalence to the singular complex
of the smaller circle. This is the geometric quotient input to the loop-space
descent in HTT Warning 7.2.2.31 (printed p.737 / PDF p.755, April 2017).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandProfiniteSite

variable (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : n ≤ m)

/-- The kernel of the original finite quotient map, in multiplicative notation
for Mathlib's native action groupoid. -/
abbrev singularCoverGroup :=
  Multiplicative (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom.ker

/-- The actual map of singular period complexes. -/
abbrev singularCoverProjection :
    (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶ (wielandSingularCircleFunctor p).obj ⟨n⟩ :=
  (wielandSingularCircleFunctor p).map (proj h)

/-- Each original kernel element acts by the actual site translation. -/
abbrev singularCoverTranslation (a : singularCoverGroup p h) :
    (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶ (wielandSingularCircleFunctor p).obj ⟨m⟩ :=
  (wielandSingularCircleFunctor p).map (translate m a.toAdd.val)

/-- Translation by an element of the original reduction kernel preserves the
actual singular period projection. -/
theorem singularCoverTranslation_comp_projection (a : singularCoverGroup p h) :
    singularCoverTranslation p h a ≫ singularCoverProjection p h = singularCoverProjection p h := by
  unfold singularCoverTranslation singularCoverProjection
  rw [← Functor.map_comp, translate_comp_proj_eq_proj h a.toAdd.property]

/-- The genuine finite kernel action on each degree of the singular circle. -/
@[instance_reducible] def singularCoverMulAction (k : SimplexCategoryᵒᵖ) :
    MulAction (singularCoverGroup p h) ((wielandSingularCircleFunctor p).obj ⟨m⟩ |>.obj k) where
  smul a x := (singularCoverTranslation p h a).app k x
  one_smul x := by
    change ((wielandSingularCircleFunctor p).map (translate m 0)).app k x = x
    rw [translate_zero]
    exact congrArg (fun f : (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶
      (wielandSingularCircleFunctor p).obj ⟨m⟩ => f.app k x)
      ((wielandSingularCircleFunctor p).map_id ⟨m⟩)
  mul_smul a b x := by
    have he := congrArg (fun f => (wielandSingularCircleFunctor p).map f)
      (translate_comp (p := p) m b.toAdd.val a.toAdd.val)
    rw [Functor.map_comp] at he
    have ha := congrArg (fun f : (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶
      (wielandSingularCircleFunctor p).obj ⟨m⟩ => f.app k x) he
    change ((wielandSingularCircleFunctor p).map (translate m (a.toAdd.val + b.toAdd.val))).app k x = _
    rw [add_comm]
    exact ha.symm

attribute [local instance] singularCoverMulAction

/-- The native action groupoid at a singular degree. -/
abbrev singularCoverActionCategory (k : SimplexCategoryᵒᵖ) :=
  ActionCategory (singularCoverGroup p h) (((wielandSingularCircleFunctor p).obj ⟨m⟩).obj k)

/-- The scalar action is the literal singular map of the original site translation. -/
theorem singularCover_smul_apply (k : SimplexCategoryᵒᵖ) (a : singularCoverGroup p h)
    (x : ((wielandSingularCircleFunctor p).obj ⟨m⟩).obj k) :
    a • x = (singularCoverTranslation p h a).app k x := rfl

/-- Every singular simplex operator is equivariant for the actual finite translation action. -/
theorem singularCover_map_smul {k l : SimplexCategoryᵒᵖ} (f : k ⟶ l)
    (a : singularCoverGroup p h) (x : ((wielandSingularCircleFunctor p).obj ⟨m⟩).obj k) :
    ((wielandSingularCircleFunctor p).obj ⟨m⟩).map f (a • x) =
      a • ((wielandSingularCircleFunctor p).obj ⟨m⟩).map f x := by
  rw [singularCover_smul_apply p h k, singularCover_smul_apply p h l]
  let V := (wielandSingularCircleFunctor p).obj ⟨m⟩
  have he := congrArg (fun g : V.obj k ⟶ V.obj l => g x)
    ((singularCoverTranslation p h a).naturality f)
  exact he.symm

/-- The strict diagram of finite actions is given in each degree by the native
functor from the single-object category of the kernel group. -/
@[reducible] def singularCoverActionDiagram : SimplexCategoryᵒᵖ ⥤ (SingleObj (singularCoverGroup p h) ⥤ Type) where
  obj k := actionAsFunctor (singularCoverGroup p h) (((wielandSingularCircleFunctor p).obj ⟨m⟩).obj k)
  map f := {
    app _ := ((wielandSingularCircleFunctor p).obj ⟨m⟩).map f
    naturality _ _ a := by
      ext x
      exact singularCover_map_smul p h f a x }
  map_id k := by
    ext a x
    exact ConcreteCategory.congr_hom (((wielandSingularCircleFunctor p).obj ⟨m⟩).map_id k) x
  map_comp f g := by
    ext a x
    exact ConcreteCategory.congr_hom (((wielandSingularCircleFunctor p).obj ⟨m⟩).map_comp f g) x

/-- The strict simplicial diagram of actual action groupoids. -/
abbrev singularCoverGroupoidDiagram : SimplexCategoryᵒᵖ ⥤ Cat :=
  singularCoverActionDiagram p h ⋙ Functor.elementsFunctor

/-- The actual bisimplicial action nerve. -/
abbrev singularCoverActionNerve : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  singularCoverGroupoidDiagram p h ⋙ nerveFunctor

/-- Each original finite orbit of singular simplices has constant image under the period cover. -/
theorem singularCover_projection_smul (k : SimplexCategoryᵒᵖ) (a : singularCoverGroup p h)
    (x : ((wielandSingularCircleFunctor p).obj ⟨m⟩).obj k) :
    (singularCoverProjection p h).app k (a • x) = (singularCoverProjection p h).app k x :=
  congrArg (fun f => f.app k x) (singularCoverTranslation_comp_projection p h a)

/-- The native action category projects to the discrete set of target singular simplices. -/
def singularCoverOrbitFunctor (k : SimplexCategoryᵒᵖ) :
    singularCoverActionCategory p h k ⥤ Discrete (((wielandSingularCircleFunctor p).obj ⟨n⟩).obj k) where
  obj x := Discrete.mk ((singularCoverProjection p h).app k x.back)
  map {x y} f := Discrete.eqToHom (by
    change (singularCoverProjection p h).app k x.back = (singularCoverProjection p h).app k y.back
    let a : singularCoverGroup p h := f.hom
    have he : a • x.back = y.back := f.map_val
    rw [← he]
    exact (singularCover_projection_smul p h k a x.back).symm)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Two singular simplices lie in the same fiber exactly when a unique native
scalar of the original finite group carries the first to the second. -/
theorem singularCover_proj_eq_iff_existsUnique_smul (k : SimplexCategoryᵒᵖ)
    (x y : ((wielandSingularCircleFunctor p).obj ⟨m⟩).obj k) :
    (singularCoverProjection p h).app k x = (singularCoverProjection p h).app k y ↔
      ∃! a : singularCoverGroup p h, a • x = y := by
  rcases k with ⟨⟨k⟩⟩
  exact wielandSingularCircleFunctor_proj_eq_iff_existsUnique_translation p h k x y

/-- Each genuine action groupoid projects equivalently to the discrete set of
singular simplices of the smaller-period circle. Fullness and faithfulness
are exactly existence and uniqueness of the original translation. -/
theorem singularCoverOrbitFunctor_isEquivalence (k : SimplexCategoryᵒᵖ) :
    (singularCoverOrbitFunctor p h k).IsEquivalence where
  faithful := ⟨fun {x y} f g _ => by
    let a : singularCoverGroup p h := f.hom
    let b : singularCoverGroup p h := g.hom
    have ha : a • x.back = y.back := f.map_val
    have hb : b • x.back = y.back := g.map_val
    have he : (singularCoverProjection p h).app k x.back =
        (singularCoverProjection p h).app k y.back := by
      rw [← ha, singularCover_projection_smul p h k]
    obtain ⟨c, hc, hu⟩ := (singularCover_proj_eq_iff_existsUnique_smul p h k x.back y.back).1 he
    exact Functor.Elements.hom_ext ((hu a ha).trans (hu b hb).symm)⟩
  full := ⟨fun {x y} f => by
    have he : (singularCoverProjection p h).app k x.back =
        (singularCoverProjection p h).app k y.back := Discrete.eq_of_hom f
    obtain ⟨a, ha, -⟩ := (singularCover_proj_eq_iff_existsUnique_smul p h k x.back y.back).1 he
    exact ⟨Functor.Elements.homMk a ha, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun y => by
    obtain ⟨x, hx⟩ := wielandSingularCircleFunctor_proj_surjective p h k y.as
    exact ⟨(ActionCategory.objEquiv (singularCoverGroup p h) _) x,
      ⟨Discrete.eqToIso hx⟩⟩⟩

/-- The orbit functors are a strict natural transformation in the simplex
index. On objects this is the naturality of the original singular projection. -/
def singularCoverOrbitTransformation : singularCoverGroupoidDiagram p h ⟶
    ((wielandSingularCircleFunctor p).obj ⟨n⟩ ⋙ typeToCat) where
  app k := (singularCoverOrbitFunctor p h k).toCatHom
  naturality k l f := by
    apply Cat.Hom.ext
    fapply CategoryTheory.Functor.ext
    · intro x
      apply Discrete.ext
      let x' : singularCoverActionCategory p h k := x
      change (singularCoverProjection p h).app l
        (((wielandSingularCircleFunctor p).obj ⟨m⟩).map f x'.back) =
          ((wielandSingularCircleFunctor p).obj ⟨n⟩).map f
            ((singularCoverProjection p h).app k x'.back)
      let A := (wielandSingularCircleFunctor p).obj ⟨m⟩
      let B := (wielandSingularCircleFunctor p).obj ⟨n⟩
      exact congrArg (fun g : A.obj k ⟶ B.obj l => g x'.back)
        ((singularCoverProjection p h).naturality f)
    · intro x y g
      apply Discrete.hom_eq

/-- The bisimplicial action nerve maps to the horizontal discrete nerve of
the actual target singular complex. -/
def singularCoverActionNerveProjection : singularCoverActionNerve p h ⟶
    (((wielandSingularCircleFunctor p).obj ⟨n⟩ ⋙ typeToCat) ⋙ nerveFunctor) :=
  Functor.whiskerRight (singularCoverOrbitTransformation p h) nerveFunctor

/-- The actual diagonal simplicial homotopy quotient of the finite kernel action. -/
def singularCoverHomotopyQuotient : SSet.{0} :=
  WeakExponentialLimit.Dugger.bisimplicialDiagonal.obj (singularCoverActionNerve p h)

/-- The Dugger diagonal has the same simplex objects and operators as the
existing explicit bar diagonal. This comparison permits reuse of its discrete
nerve calculation. -/
@[no_expose] def singularCoverDiagonalComparison (F : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    WeakExponentialLimit.Dugger.bisimplicialDiagonal.obj F ≅
      MarkedSimplicialPresheafDiagram.markedBarDiagonalFunctor.obj F :=
  NatIso.ofComponents (fun d => (Equiv.refl ((F.obj d).obj d)).toIso) (by
    intro k l f
    rfl)

/-- Its augmentation to the genuine smaller-period singular circle. -/
def singularCoverHomotopyQuotientProjection : singularCoverHomotopyQuotient p h ⟶
    (wielandSingularCircleFunctor p).obj ⟨n⟩ :=
  WeakExponentialLimit.Dugger.bisimplicialDiagonal.map (singularCoverActionNerveProjection p h) ≫
    (singularCoverDiagonalComparison _).hom ≫
    (MarkedSimplicialPresheafDiagram.discreteNerveDiagonalIso
      ((wielandSingularCircleFunctor p).obj ⟨n⟩)).hom

/-- A simplex in the diagonal is literally a chain of original kernel
translations of singular simplices. -/
abbrev singularCoverHomotopyQuotientChain (k : SimplexCategoryᵒᵖ)
    (a : (singularCoverHomotopyQuotient p h).obj k) :
    ComposableArrows (singularCoverActionCategory p h k) k.unop.len := a

/-- The augmentation evaluates a chain by projecting its initial singular simplex. -/
theorem singularCoverHomotopyQuotientProjection_app (k : SimplexCategoryᵒᵖ)
    (a : (singularCoverHomotopyQuotient p h).obj k) :
    (singularCoverHomotopyQuotientProjection p h).app k a =
      (singularCoverProjection p h).app k ((singularCoverHomotopyQuotientChain p h k a).obj 0).back := by
  rfl

/-- The discrete category of source simplices includes into each action groupoid
by sending every simplex to its corresponding object. -/
def singularCoverIdentityTransformation :
    ((wielandSingularCircleFunctor p).obj ⟨m⟩ ⋙ typeToCat) ⟶ singularCoverGroupoidDiagram p h where
  app k := (Discrete.functor (ActionCategory.objEquiv (singularCoverGroup p h)
    (((wielandSingularCircleFunctor p).obj ⟨m⟩).obj k))).toCatHom
  naturality _ _ _ := by
    apply Cat.Hom.ext
    apply Discrete.functor_ext
    intro x
    rfl

/-- Insert a singular simplex into the homotopy quotient as the constant chain
at that simplex, with each arrow the identity group element. -/
def singularCoverHomotopyQuotientInclusion :
    (wielandSingularCircleFunctor p).obj ⟨m⟩ ⟶ singularCoverHomotopyQuotient p h :=
  (MarkedSimplicialPresheafDiagram.discreteNerveDiagonalIso
    ((wielandSingularCircleFunctor p).obj ⟨m⟩)).inv ≫
  (singularCoverDiagonalComparison _).inv ≫
  WeakExponentialLimit.Dugger.bisimplicialDiagonal.map
    (Functor.whiskerRight (singularCoverIdentityTransformation p h) nerveFunctor)

/-- The inclusion followed by the homotopy quotient augmentation is literally
the original singular period map. -/
theorem singularCoverHomotopyQuotientInclusion_comp_projection :
    singularCoverHomotopyQuotientInclusion p h ≫ singularCoverHomotopyQuotientProjection p h =
      singularCoverProjection p h := by
  ext k x
  rfl

/-- The augmentation of the actual simplicial homotopy quotient is a geometric
weak equivalence to the smaller circle's singular complex. -/
theorem singularCoverHomotopyQuotientProjection_weak :
    simplicialGeometricWeakEquivalences (singularCoverHomotopyQuotientProjection p h) := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory
  have hdegree (k : SimplexCategoryᵒᵖ) :
      WeakEquivalence ((singularCoverActionNerveProjection p h).app k) := by
    let : (singularCoverOrbitFunctor p h k).IsEquivalence := singularCoverOrbitFunctor_isEquivalence p h k
    exact (weakEquivalence_iff _).2
      (simplicialGeometricWeakEquivalences_nerveMap_of_isEquivalence (singularCoverOrbitFunctor p h k))
  have hd := WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence
    (singularCoverActionNerveProjection p h) hdegree
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ ((weakEquivalence_iff _).1 hd)
    (simplicialGeometricWeakEquivalences.of_isIso _)

end HigherToposTheory.WielandProfiniteSite
