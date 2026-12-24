module

public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
public import HigherToposTheory.Chapter6.CartesianTransformations
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.ColimitTransformations
public import HigherToposTheory.Chapter6.SquareShapeComparison
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PresheafSequentialColimits

import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import all HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.ColimitTransformations
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Local classes of morphisms

[HTT Definition 6.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=566)
(April 9, 2017, printed p. 548, PDF p. 566) and the colimit-descent and
coproduct/pushout characterizations from Lemmas 6.1.3.5 and 6.1.3.7.

Let `X` be an ∞-category (in the source, presentable with universal colimits) and `S` a class
of morphisms in `X`. We define:

- `IsColimitDescentArrowClass.{u, w} S`: the colimit-descent condition of HTT Lemma 6.1.3.5(3)
  for all degreewise `w`-small shapes `K`.
- `IsLocalMorphismClass.{u, w} S`: `IsPullbackStableArrowClass S ∧ IsColimitDescentArrowClass.{u, w} S`
  (HTT Definition 6.1.3.8).
- `IsArrowClassCartesianConeColimit.{u, w} S`: every `w`-small Cartesian diagram in
  `O_X^S = arrowClassFullSubcategory S` whose target admits a colimit in `X` extends to a colimit
  diagram in `O_X^S` preserved by `arrowClassTarget S` with Cartesian cone edges.
- `IsStableUnderSmallCoproducts.{u, w} S` and `IsStableUnderCartesianArrowPushouts S`: the
  coproduct and Cartesian-pushout conditions of HTT Lemma 6.1.3.7(3).

## Main results

1. **Equivalence invariance & equivalence classes**:
   - Pullback-stable (and hence local) classes are closed under equivalence of arrows and under
     2-out-of-3 with equivalences, and contain all equivalences whenever they contain all
     identities (or the identity of a terminal object).
   - `isLocalMorphismClass_equivalenceArrows`: in every quasicategory `X`, the class
     `equivalenceArrows X` of equivalences is local.
2. **Intersection & preimage closure**:
   - `IsLocalMorphismClass.inter`, `IsLocalMorphismClass.sInter`, `IsLocalMorphismClass.iInter`:
     nonempty intersections of local classes are local.
   - `IsLocalMorphismClass.preimage_of_descent` / `IsLocalMorphismClass.preimage_of_reflectsPullbacks`:
     preimage of a local class along a pullback-preserving small-colimit-preserving functor (in
     particular, the inverse image of a geometric morphism into an ambient category satisfying
     descent).
3. **`O_X^S` Cartesian-cone colimit equivalence**:
   - `isLocalMorphismClass_iff_arrowClassCartesianConeColimit`: under pullbacks, `w`-small colimits,
     and universal `w`-small colimits, `IsLocalMorphismClass.{u, w} S` holds if and only if `S` is
     pullback-stable and satisfies `IsArrowClassCartesianConeColimit.{u, w} S`.
4. **HTT Lemma 6.1.3.7(3) equivalence**:
   - `isLocalMorphismClass_iff_coproductAndPushoutDescent`: under pullbacks, `w`-small colimits,
     and universal `w`-small colimits, `IsLocalMorphismClass.{u, w} S` holds if and only if `S` is
     pullback-stable, stable under `w`-small coproducts, and stable under Cartesian arrow pushouts.
   - `isLocalMorphismClass_univ_spaces`: via HTT Lemma 6.1.3.14 (`htt61314_original`), the class
     of all morphisms in `spaces.{u}` is local.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped CategoryTheory.Prod Simplicial

universe u w

namespace HigherToposTheory.LocalMorphismClasses

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Core definitions (HTT Definition 6.1.3.8 & Lemma 6.1.3.5 / 6.1.3.7) -/

/-- The horizontal edge `Δ[1] ⟶ Δ[1] ⊗ Δ[1]` at vertical coordinate `i : Fin 2`.
At universe `u + 1` this is definitionally `OriginalArrowSquare.horizontal i`. -/
def squareHorizontal (i : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The vertical edge `Δ[1] ⟶ Δ[1] ⊗ Δ[1]` at horizontal coordinate `i : Fin 2`.
At universe `u + 1` this is definitionally `OriginalArrowSquare.vertical i`. -/
def squareVertical (i : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)

/-- The class of equivalence arrows (edges whose homotopy-category class is an isomorphism)
in a quasicategory `X`. -/
def equivalenceArrows (X : SSet.{u}) [X.Quasicategory] :
    Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  { f | IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv f))) }

/-- **HTT Lemma 6.1.3.5(3)** quantified over all degreewise `w`-small simplicial sets `K`.
For every natural transformation `α : K^▷ ⟶ Fun(Δ¹, X)` between `w`-small colimit diagrams in `X`,
if `α|_K` is a Cartesian transformation with all base arrows in `S`, then `α` is a Cartesian
transformation and its apex arrow belongs to `S`. -/
def IsColimitDescentArrowClass {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X),
    IsColimitDiagram (α ≫ arrowEndpoint X 0) →
    IsColimitDiagram (α ≫ arrowEndpoint X 1) →
    IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α) →
    (∀ k : K _⦋0⦌, arrowVertexEquiv X
      ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k) ∈ S) →
    IsCartesianTransformation α ∧
      arrowVertexEquiv X (α.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S

/-- **HTT Definition 6.1.3.8.** A class `S` of morphisms in `X` is *local* (at smallness bound `w`)
when it is stable under pullback (`IsPullbackStableArrowClass`, HTT Notation 6.1.3.4) and satisfies
the colimit-descent condition (`IsColimitDescentArrowClass.{u, w}`, equivalent to HTT Lemma
6.1.3.7(3) and to the `O_X^S` Cartesian-cone colimit characterization). -/
def IsLocalMorphismClass {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  IsPullbackStableArrowClass S ∧ IsColimitDescentArrowClass.{u, w} S

/-- The `O_X^S` Cartesian-cone colimit characterization of a local class: every `w`-small diagram
`α : K ⟶ O_X^S` whose edges are Cartesian and whose target admits a colimit in `X` extends to a
colimit diagram in `O_X^S` that is preserved by `arrowClassTarget S : O_X^S ⟶ X` and has Cartesian
cone edges. -/
def IsArrowClassCartesianConeColimit {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K]
    (α : K ⟶ (arrowClassFullSubcategory S : SSet.{u})),
    IsCartesianTransformation (α ≫ (arrowClassFullSubcategory S).ι) →
    (∃ q : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ q = α ≫ arrowClassTarget S ∧
      IsColimitDiagram q) →
    ∃ αBar : simplicialRightCone K ⟶ (arrowClassFullSubcategory S : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ αBar = α ∧
      IsColimitDiagram αBar ∧
      IsColimitDiagram (αBar ≫ arrowClassTarget S) ∧
      IsCartesianTransformation (αBar ≫ (arrowClassFullSubcategory S).ι)

/-- Stability of an arrow class under `w`-small coproducts (first clause of HTT Lemma 6.1.3.7(3)):
if a `w`-small family of arrows in `S` has a coproduct in `Fun(Δ¹, X)` (i.e., both source and
target cocones are colimit diagrams), then the coproduct arrow lies in `S`. -/
def IsStableUnderSmallCoproducts {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  ∀ (I : Type u) [Small.{w} I]
    (α : simplicialRightCone (nerve (Discrete I)) ⟶ (ihom (Δ[1] : SSet.{u})).obj X),
    IsColimitDiagram (α ≫ arrowEndpoint X 0) →
    IsColimitDiagram (α ≫ arrowEndpoint X 1) →
    (∀ i : I, arrowVertexEquiv X
      ((simplicialRightConeDiagram.app _ ≫ α).app (op ⦋0⦌) (nerveVertex (Discrete.mk i))) ∈ S) →
    arrowVertexEquiv X (α.app (op ⦋0⦌) (simplicialRightConeVertex _)) ∈ S

/-- Stability of an arrow class under Cartesian pushouts in `Fun(Δ¹, X)` (second clause of HTT Lemma
6.1.3.7(3)): for every pushout square in `Fun(Δ¹, X)` whose north and west edges are Cartesian
transformations and whose `(0,0)`, `(1,0)`, `(0,1)` vertices lie in `S`, the south and east edges
are Cartesian transformations and the `(1,1)` vertex lies in `S`. -/
def IsStableUnderCartesianArrowPushouts {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  ∀ (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X),
    IsPushoutSquare σ →
    IsCartesianEdge (arrowEndpoint X 1) (squareHorizontal 0 ≫ σ) →
    IsCartesianEdge (arrowEndpoint X 1) (squareVertical 0 ≫ σ) →
    arrowVertexEquiv X (σ.app (op ⦋0⦌) (squareShapeVertex 0 0)) ∈ S →
    arrowVertexEquiv X (σ.app (op ⦋0⦌) (squareShapeVertex 1 0)) ∈ S →
    arrowVertexEquiv X (σ.app (op ⦋0⦌) (squareShapeVertex 0 1)) ∈ S →
    IsCartesianEdge (arrowEndpoint X 1) (squareHorizontal 1 ≫ σ) ∧
    IsCartesianEdge (arrowEndpoint X 1) (squareVertical 1 ≫ σ) ∧
    arrowVertexEquiv X (σ.app (op ⦋0⦌) (squareShapeVertex 1 1)) ∈ S

/-- Combined condition **(3)** of **HTT Lemma 6.1.3.7**: stability under `w`-small coproducts
together with stability under Cartesian arrow pushouts. -/
def IsCoproductAndPushoutDescentArrowClass {X : SSet.{u}}
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) : Prop :=
  IsStableUnderSmallCoproducts.{u, w} S ∧ IsStableUnderCartesianArrowPushouts S

/-! ### Section 2: Arrow-category & homotopy-invariance helpers -/

/-- The source and target arrows of an edge `F : Δ[1] ⟶ Fun(Δ[1], X)` evaluated at vertex `i`. -/
private theorem arrowVertexEquiv_δ_comp {X : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i ≫ F)) =
      arrowVertexEquiv X (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev)) := by
  congr 1
  rw [SSet.yonedaEquiv_comp]
  congr 1
  apply stdSimplex.obj₀Equiv.injective
  fin_cases i <;> rfl

/-- Evaluating an arrow vertex after postcomposition `(ihom Δ[1]).map F`. -/
theorem arrowVertexEquiv_postcomp {X Y : SSet.{u}} (F : X ⟶ Y)
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    arrowVertexEquiv Y (((ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) v) =
      arrowVertexEquiv X v ≫ F := by
  change uncurry' ((SSet.unitHomEquiv _).symm (((ihom Δ[1]).map F).app (op ⦋0⦌) v)) =
    uncurry' ((SSet.unitHomEquiv _).symm v) ≫ F
  have hv : (SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌) v) =
      (SSet.unitHomEquiv _).symm v ≫ (ihom (Δ[1] : SSet.{u})).map F := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = (((ihom (Δ[1] : SSet.{u})).map F).app (op ⦋0⦌))
      (((SSet.unitHomEquiv _).symm v).app (op ⦋0⦌) PUnit.unit)
    rw [show (((SSet.unitHomEquiv _).symm v).app (op ⦋0⦌) PUnit.unit) = v from
      Equiv.apply_symm_apply (SSet.unitHomEquiv _) v]
  rw [hv, uncurry', uncurry', uncurry_natural_right, Category.assoc]

/-- Evaluating `arrowEndpoint` after postcomposition `(ihom Δ[1]).map F`. -/
private theorem ihom_map_comp_arrowEndpoint {X Y : SSet.{u}} (F : X ⟶ Y) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map F ≫ arrowEndpoint Y i = arrowEndpoint X i ≫ F := by
  change (ihom (Δ[1] : SSet.{u})).map F ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) Y =
    evalAtVertex (stdSimplex.obj₀Equiv.symm i) X ≫ F
  rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map F), comp_evalAtVertex, uncurry_natural_right,
    ← Category.assoc, ← comp_evalAtVertex, Category.id_comp]

/-- The arrow of an `arrowVertexEquiv` agrees with `arrowVertexEdge`. -/
private theorem yonedaEquiv_arrowVertexEquiv {X : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    SSet.yonedaEquiv (arrowVertexEquiv X v) = (arrowVertexEdge v).edge :=
  (arrowVertexEdge_edge_eq v).symm

/-- Natural uncurrying map `Fun(A, Fun(B, X)) ⟶ Fun(B ⊗ A, X)`. -/
private def uncurryExpHom (A B X : SSet.{u}) :
    (ihom A).obj ((ihom B).obj X) ⟶ (ihom (B ⊗ A)).obj X :=
  curry ((α_ B A _).hom ≫ (B ◁ (ihom.ev A).app ((ihom B).obj X)) ≫ (ihom.ev B).app X)

private theorem uncurryExpHom_vertex {A B X : SSet.{u}} (f : A ⟶ (ihom B).obj X) :
    (uncurryExpHom A B X).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv A ((ihom B).obj X) f) =
      SSet.functionSpaceVertexEquiv (B ⊗ A) X (uncurry f) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurryExpHom, uncurry_curry, uncurry_vertex]
  have hf : uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A ((ihom B).obj X) f)) =
      fst A Δ[0] ≫ f := uncurry_vertex f
  rw [← Category.assoc, ← Category.assoc]
  have h1 : ((B ⊗ A) ◁ SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A ((ihom B).obj X) f)) ≫
      (α_ B A _).hom ≫ (B ◁ (ihom.ev A).app ((ihom B).obj X)) =
      (α_ B A Δ[0]).hom ≫ (B ◁ (fst A Δ[0] ≫ f)) := by
    rw [← hf, uncurry_eq]
    simp only [← Category.assoc]
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd]
      simp only [← Category.assoc]
      refine congrArg (· ≫ (ihom.ev A).app ((ihom B).obj X)) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [Category.assoc ((B ⊗ A) ◁ _) (α_ B A _).hom _, h1, Category.assoc, uncurry_eq]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (ihom.ev B).app X) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ f) ?_
    simp

private theorem areHomotopic_uncurry {A B X : SSet.{u}} [X.Quasicategory]
    {f g : A ⟶ (ihom B).obj X} (h : AreHomotopic f g) :
    AreHomotopic (uncurry f) (uncurry g) := by
  let : ((ihom B).obj X).Quasicategory := functorSimplicialSet_quasicategory B X
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  obtain ⟨iso⟩ := Quotient.exact h
  have hf : (mapHomotopyCategory (uncurryExpHom A B X)).obj
      (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A ((ihom B).obj X) f)) =
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (B ⊗ A) X (uncurry f)) :=
    congrArg HomotopyCategory.mk (uncurryExpHom_vertex f)
  have hg : (mapHomotopyCategory (uncurryExpHom A B X)).obj
      (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A ((ihom B).obj X) g)) =
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (B ⊗ A) X (uncurry g)) :=
    congrArg HomotopyCategory.mk (uncurryExpHom_vertex g)
  exact Quotient.sound ⟨(eqToIso hf).symm ≪≫
    (mapHomotopyCategory (uncurryExpHom A B X)).mapIso iso ≪≫ eqToIso hg⟩

theorem homotopyCategoryIso_of_areHomotopic_point {X : SSet.{u}} [X.Quasicategory]
    {f g : (Δ[0] : SSet.{u}) ⟶ X} (h : AreHomotopic f g) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv f) ≅ HomotopyCategory.mk (SSet.yonedaEquiv g)) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h
  obtain ⟨iso⟩ := Quotient.exact h
  let ev0 := LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    (Δ[0] : SSet.{u}) X (stdSimplex.obj₀Equiv.symm 0)
  have hf : (mapHomotopyCategory ev0).obj
      (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u}) X f)) =
      HomotopyCategory.mk (SSet.yonedaEquiv f) :=
    congrArg HomotopyCategory.mk (evaluation_point_vertex f)
  have hg : (mapHomotopyCategory ev0).obj
      (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u}) X g)) =
      HomotopyCategory.mk (SSet.yonedaEquiv g) :=
    congrArg HomotopyCategory.mk (evaluation_point_vertex g)
  exact ⟨(eqToIso hf).symm ≪≫ (mapHomotopyCategory ev0).mapIso iso ≪≫ eqToIso hg⟩

/-- `IsCartesianTransformation` is invariant under homotopy of transformations. -/
theorem isCartesianTransformation_of_areHomotopic {K X : SSet.{u}} [X.Quasicategory]
    {α β : K ⟶ (ihom (Δ[1] : SSet.{u})).obj X} (h : AreHomotopic α β)
    (hα : IsCartesianTransformation α) : IsCartesianTransformation β := by
  intro e
  have he : AreHomotopic (e ≫ α) (e ≫ β) := h.comp_left e
  let a : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X :=
    arrowCoherentSquare (e ≫ α)
  let b : simplicialJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X :=
    arrowCoherentSquare (e ≫ β)
  have hsq : AreHomotopic a b := by
    have ha : a = cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry (e ≫ α) :=
      arrowCoherentSquare_eq (e ≫ α)
    have hb : b = cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry (e ≫ β) :=
      arrowCoherentSquare_eq (e ≫ β)
    rw [ha, hb]
    exact ((areHomotopic_uncurry he).comp_left _).comp_left _
  exact (isLimitDiagram_iff_of_areHomotopic (K := (Λ[2, 2] : SSet.{u})) hsq).1 (hα e)

/-- An edge in `Fun(Δ[1], X)` that is an isomorphism in the homotopy category is Cartesian for
`arrowEndpoint X 1`, hence its square is a pullback square. -/
theorem isLimitDiagram_arrowCoherentSquare_of_isIso {X : SSet.{u}} [X.Quasicategory]
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hF : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv F)))) :
    IsLimitDiagram (arrowCoherentSquare F) := by
  rw [← isCartesianEdge_arrowTarget_iff_isLimitDiagram, isCartesianEdge_iff_shared]
  have : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv F)).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1 hF
  exact LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
    (arrowEndpoint X 1) F hInv

/-- Any edge in `Fun(Δ[1], X)` whose source and target vertices are both equivalences in `X`
is a pullback square (Cartesian edge for `arrowEndpoint X 1`). -/
theorem isLimitDiagram_arrowCoherentSquare_of_endpoints_isIso {X : SSet.{u}} [X.Quasicategory]
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∈
      equivalenceArrows X)
    (h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) ∈
      equivalenceArrows X) :
    IsLimitDiagram (arrowCoherentSquare F) := by
  rw [← isLimitDiagram_arrowCoherentSquare_transpose F]
  apply isLimitDiagram_arrowCoherentSquare_of_isIso (arrowTranspose F)
  rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
  intro a
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have hEval : arrowTranspose F ≫
      LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X
        (stdSimplex.obj₀Equiv.symm i) =
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ F)) := by
    have hEv : LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
        (Δ[1] : SSet.{u}) X (stdSimplex.obj₀Equiv.symm i) = arrowEndpoint X i := rfl
    rw [hEv]
    fin_cases i
    · change arrowTranspose F ≫ arrowEndpoint X 0 =
        arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F))
      rw [← arrowVertexEquiv_δ_one_arrowTranspose (arrowTranspose F), arrowTranspose_involutive]
    · exact arrowTranspose_comp_arrowEndpoint_one F
  have hEdge : ((Edge.mk' (SSet.yonedaEquiv (arrowTranspose F))).map
      (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X
        (stdSimplex.obj₀Equiv.symm i))).edge =
      SSet.yonedaEquiv (arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ F))) := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEval]
  fin_cases i
  · exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv _)) _ hEdge.symm h0
  · exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv _)) _ hEdge.symm h1

/-! ### Section 3: Equivalence invariance and closure properties -/

/-- A pullback-stable class of arrows is closed under equivalence of arrows in `Fun(Δ¹, X)`:
if `F : Δ¹ ⟶ Fun(Δ¹, X)` is an equivalence edge whose target arrow belongs to `S`, then its
source arrow belongs to `S`. -/
theorem mem_of_isIso_arrow_of_pullbackStable {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hF : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv F))))
    (hTarget : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) ∈ S) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∈ S :=
  hS F (isLimitDiagram_arrowCoherentSquare_of_isIso F hF) hTarget

/-- Two arrows that are isomorphic in the homotopy category of `Fun(Δ¹, X)` belong to a
pullback-stable class simultaneously. -/
theorem mem_iff_of_homotopyCategory_iso_of_pullbackStable {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    {v w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌}
    (e : HomotopyCategory.mk v ≅ HomotopyCategory.mk w) :
    arrowVertexEquiv X v ∈ S ↔ arrowVertexEquiv X w ∈ S := by
  have dir : ∀ {a b : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌},
      (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) →
      arrowVertexEquiv X b ∈ S → arrowVertexEquiv X a ∈ S := by
    intro a b iso hb
    obtain ⟨edge, hEdge⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
    let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := SSet.yonedaEquiv.symm edge.edge
    have hFiso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv F))) := by
      refine isIso_homMk_of_edge_eq edge _ (Equiv.apply_symm_apply _ _).symm ?_
      rw [hEdge]
      exact inferInstance
    have h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F) = b := by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact edge.tgt_eq
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) = a := by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact edge.src_eq
    have := mem_of_isIso_arrow_of_pullbackStable hS F hFiso (h0.symm ▸ hb)
    rwa [h1] at this
  exact ⟨fun hv ↦ dir e.symm hv, fun hw ↦ dir e hw⟩

/-- Two arrows that are isomorphic in the homotopy category of `Fun(Δ¹, X)` belong to a local
morphism class simultaneously. -/
theorem IsLocalMorphismClass.mem_iff_of_homotopyCategory_iso {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsLocalMorphismClass.{u, w} S)
    {v w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌}
    (e : HomotopyCategory.mk v ≅ HomotopyCategory.mk w) :
    arrowVertexEquiv X v ∈ S ↔ arrowVertexEquiv X w ∈ S :=
  mem_iff_of_homotopyCategory_iso_of_pullbackStable hS.1 e

/-- Helper: a square `sq : Δ[1] ⊗ Δ[1] ⟶ X` whose `arrowEndpoint 0` and `arrowEndpoint 1`
edges are equivalences gives a homotopy-category isomorphism between its `squareHorizontal 0` and
`squareHorizontal 1` arrows. -/
private theorem mem_iff_of_square_horizontal_endpoints_isIso {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (sq : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (h0 : squareVertical (0 : Fin 2) ≫ sq ∈ equivalenceArrows X)
    (h1 : squareVertical (1 : Fin 2) ≫ sq ∈ equivalenceArrows X) :
    squareHorizontal (0 : Fin 2) ≫ sq ∈ S ↔ squareHorizontal (1 : Fin 2) ≫ sq ∈ S := by
  let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry sq
  have hAt (j : Fin 2) :
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ j ≫ F)) =
        squareHorizontal j.rev ≫ sq := by
    have hc : stdSimplex.δ j ≫ F = curry (((Δ[1] : SSet.{u}) ◁ stdSimplex.δ j) ≫ sq) := by
      rw [curry_natural_left]
    rw [hc, arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [squareHorizontal]
    · simp only [squareHorizontal, Category.assoc, lift_snd, whiskerLeft_snd]
      fin_cases j <;> dsimp
      · rw [stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.comp_const]
      · rw [stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]
  have hEnd (i : Fin 2) : F ≫ arrowEndpoint X i = squareVertical i ≫ sq :=
    LeanFormalizations.Quasicategories.curry_arrowEndpoint i sq
  have hFiso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv F))) := by
    rw [LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff]
    intro a
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    have hEv : LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
        (Δ[1] : SSet.{u}) X (stdSimplex.obj₀Equiv.symm i) = arrowEndpoint X i := rfl
    have hEdge : ((Edge.mk' (SSet.yonedaEquiv F)).map
        (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation (Δ[1] : SSet.{u}) X
          (stdSimplex.obj₀Equiv.symm i))).edge = SSet.yonedaEquiv (squareVertical i ≫ sq) := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEv, hEnd i]
    fin_cases i
    · exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv _)) _ hEdge.symm h0
    · exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv _)) _ hEdge.symm h1
  have hIso : HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) := by
    have hsrc : ((ihom (Δ[1] : SSet.{u})).obj X).δ (1 : Fin 2) (SSet.yonedaEquiv F) =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) :=
      (stdSimplex.yonedaEquiv_δ_comp F 1).symm
    have htgt : ((ihom (Δ[1] : SSet.{u})).obj X).δ (0 : Fin 2) (SSet.yonedaEquiv F) =
        SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F) :=
      (stdSimplex.yonedaEquiv_δ_comp F 0).symm
    exact eqToIso (congrArg HomotopyCategory.mk hsrc.symm) ≪≫
      asIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv F))) ≪≫
      eqToIso (congrArg HomotopyCategory.mk htgt)
  have hF1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) =
      squareHorizontal (0 : Fin 2) ≫ sq := hAt 1
  have hF0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      squareHorizontal (1 : Fin 2) ≫ sq := hAt 0
  rw [← hF1, ← hF0]
  exact mem_iff_of_homotopyCategory_iso_of_pullbackStable hS hIso

/-- **2-out-of-3 invariance under precomposition with an equivalence.**
In a 2-simplex `σ : Δ[2] ⟶ X` representing `g ∘ f ≃ h`, if `f = δ₂ ≫ σ` is an equivalence,
then `h = δ₁ ≫ σ` belongs to a pullback-stable class `S` if and only if `g = δ₀ ≫ σ` does. -/
theorem mem_iff_of_twoOfThree_precomp_isIso {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hf : stdSimplex.δ (2 : Fin 3) ≫ σ ∈ equivalenceArrows X) :
    stdSimplex.δ (1 : Fin 3) ≫ σ ∈ S ↔ stdSimplex.δ (0 : Fin 3) ≫ σ ∈ S := by
  let sqMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
    squareIsoNerve.hom ≫ nerveMap
      (Monotone.functor (f := fun p : SquarePoset.{u} ↦
        ULift.up (if p.down.1 = 1 then (2 : Fin 3) else if p.down.2 = 1 then (1 : Fin 3) else (0 : Fin 3)))
        (by
          intro a b hab
          rcases a with ⟨⟨a1, a2⟩⟩; rcases b with ⟨⟨b1, b2⟩⟩
          have h1 : a1 ≤ b1 := hab.1
          have h2 : a2 ≤ b2 := hab.2
          fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp_all)) ≫
      (stdSimplex.isoNerve 2).inv
  have hH0 : squareHorizontal (0 : Fin 2) ≫ sqMap = stdSimplex.δ (1 : Fin 3) := by
    apply (cancel_mono (stdSimplex.isoNerve 2).hom).1
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hH1 : squareHorizontal (1 : Fin 2) ≫ sqMap = stdSimplex.δ (0 : Fin 3) := by
    apply (cancel_mono (stdSimplex.isoNerve 2).hom).1
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hV0 : squareVertical (0 : Fin 2) ≫ sqMap = stdSimplex.δ (2 : Fin 3) := by
    apply (cancel_mono (stdSimplex.isoNerve 2).hom).1
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hV1 : squareVertical (1 : Fin 2) ≫ sqMap =
      SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) := by
    apply (cancel_mono (stdSimplex.isoNerve 2).hom).1
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hV1σ : squareVertical (1 : Fin 2) ≫ sqMap ≫ σ ∈ equivalenceArrows X := by
    rw [← Category.assoc, hV1, SSet.const_comp]
    exact ColimitTransformation.isIso_homMk_const _ _ rfl
  have hV0σ : squareVertical (0 : Fin 2) ≫ sqMap ≫ σ ∈ equivalenceArrows X := by
    rwa [← Category.assoc, hV0]
  have h := mem_iff_of_square_horizontal_endpoints_isIso hS (sqMap ≫ σ) hV0σ hV1σ
  rwa [← Category.assoc, hH0, ← Category.assoc, hH1] at h

/-- **2-out-of-3 invariance under postcomposition with an equivalence.**
In a 2-simplex `σ : Δ[2] ⟶ X` representing `g ∘ f ≃ h`, if `g = δ₀ ≫ σ` is an equivalence,
then `f = δ₂ ≫ σ` belongs to a pullback-stable class `S` if and only if `h = δ₁ ≫ σ` does. -/
theorem mem_iff_of_twoOfThree_postcomp_isIso {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (σ : (Δ[2] : SSet.{u}) ⟶ X)
    (hg : stdSimplex.δ (0 : Fin 3) ≫ σ ∈ equivalenceArrows X) :
    stdSimplex.δ (2 : Fin 3) ≫ σ ∈ S ↔ stdSimplex.δ (1 : Fin 3) ≫ σ ∈ S := by
  let sqMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
    squareIsoNerve.hom ≫ nerveMap
      (Monotone.functor (f := fun p : SquarePoset.{u} ↦
        ULift.up (if p.down.1 = 0 then (0 : Fin 3) else if p.down.2 = 0 then (1 : Fin 3) else (2 : Fin 3)))
        (by
          intro a b hab
          rcases a with ⟨⟨a1, a2⟩⟩; rcases b with ⟨⟨b1, b2⟩⟩
          have h1 : a1 ≤ b1 := hab.1
          have h2 : a2 ≤ b2 := hab.2
          fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp_all)) ≫
      (stdSimplex.isoNerve 2).inv
  have hH0 : squareHorizontal (0 : Fin 2) ≫ sqMap = stdSimplex.δ (2 : Fin 3) := by
    apply (cancel_mono (stdSimplex.isoNerve 2).hom).1
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hH1 : squareHorizontal (1 : Fin 2) ≫ sqMap = stdSimplex.δ (1 : Fin 3) := by
    apply (cancel_mono (stdSimplex.isoNerve 2).hom).1
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hV0 : squareVertical (0 : Fin 2) ≫ sqMap =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 3)) := by
    apply (cancel_mono (stdSimplex.isoNerve 2).hom).1
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hV1 : squareVertical (1 : Fin 2) ≫ sqMap = stdSimplex.δ (0 : Fin 3) := by
    apply (cancel_mono (stdSimplex.isoNerve 2).hom).1
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have hV0σ : squareVertical (0 : Fin 2) ≫ sqMap ≫ σ ∈ equivalenceArrows X := by
    rw [← Category.assoc, hV0, SSet.const_comp]
    exact ColimitTransformation.isIso_homMk_const _ _ rfl
  have hV1σ : squareVertical (1 : Fin 2) ≫ sqMap ≫ σ ∈ equivalenceArrows X := by
    rwa [← Category.assoc, hV1]
  have h := mem_iff_of_square_horizontal_endpoints_isIso hS (sqMap ≫ σ) hV0σ hV1σ
  rwa [← Category.assoc, hH0, ← Category.assoc, hH1] at h

/-- If `S` is pullback-stable and contains every identity arrow `SSet.const x`, then `S` contains
all equivalence arrows. -/
theorem equivalenceArrows_subset_of_const_of_pullbackStable {X : SSet.{u}}
    [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hid : ∀ x : X _⦋0⦌, (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ S) :
    equivalenceArrows X ⊆ S := by
  intro f hf
  let x := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)
  let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
    curry (intervalMax ≫ f)
  have hAt (j : Fin 2) :
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ j ≫ F)) =
        lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j.rev)) ≫
          intervalMax ≫ f := by
    have hc : stdSimplex.δ j ≫ F =
        curry (((Δ[1] : SSet.{u}) ◁ stdSimplex.δ j) ≫ intervalMax ≫ f) := by
      rw [curry_natural_left]
    rw [hc, arrowVertexEquiv_yonedaEquiv_curry, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
      fin_cases j <;> dsimp
      · rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]; rfl
      · rw [stdSimplex.δ_one_eq_const, SSet.comp_const]; rfl
  have hF1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) = f := by
    rw [hAt 1, ← Category.assoc]
    change (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (ColimitTransformation.iv 0)) ≫ intervalMax) ≫ f = f
    rw [ColimitTransformation.lift_intervalMax_const_zero, Category.id_comp]
  have hF0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = SSet.const x := by
    rw [hAt 0, ← Category.assoc]
    change (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (ColimitTransformation.iv 1)) ≫ intervalMax) ≫ f =
      SSet.const x
    rw [ColimitTransformation.lift_intervalMax_const_one]
    have hx : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≫ f =
        SSet.const x := by
      rw [SSet.const_comp]
      congr 1
      change f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f)
      rw [SSet.yonedaEquiv_comp]
      congr 1
      apply stdSimplex.obj₀Equiv.injective; rfl
    exact hx
  have hConstIso : (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) ∈ equivalenceArrows X :=
    ColimitTransformation.isIso_homMk_const x (Edge.mk' (SSet.yonedaEquiv (SSet.const x))) rfl
  have hLim : IsLimitDiagram (arrowCoherentSquare F) :=
    isLimitDiagram_arrowCoherentSquare_of_endpoints_isIso F (hF1.symm ▸ hf) (hF0.symm ▸ hConstIso)
  exact hF1 ▸ hS F hLim (hF0.symm ▸ hid x)

/-- If `S` is pullback-stable and contains the identity arrow of a final (terminal) object `t` of
`X`, then `S` contains all equivalence arrows. -/
theorem equivalenceArrows_subset_of_final_const {X : SSet.{u}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    {t : X _⦋0⦌} (ht : LeanFormalizations.Quasicategories.IsFinal X t)
    (htS : (SSet.const t : (Δ[1] : SSet.{u}) ⟶ X) ∈ S) :
    equivalenceArrows X ⊆ S := by
  apply equivalenceArrows_subset_of_const_of_pullbackStable hS
  intro x
  -- Since `t` is final, there is an edge `e : x ⟶ t`; the constant-vertical square `id_x ⟶ id_t`
  -- has both vertical arrows equivalences, hence is a pullback square.
  obtain ⟨e, he0, he1⟩ : ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e) = x ∧
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e) = t := by
    have hfin := SimplicialMap.isHFinal_of_isFinal ht
    obtain ⟨hTerm⟩ := hfin.isTerminal_homotopyCategory
    obtain ⟨edge, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
      (hTerm.from (HomotopyCategory.mk x))
    refine ⟨SSet.yonedaEquiv.symm edge.edge, ?_, ?_⟩
    · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact edge.src_eq
    · rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]; exact edge.tgt_eq
  let F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry (snd Δ[1] Δ[1] ≫ e)
  have hAt (j : Fin 2) :
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ j ≫ F)) =
        SSet.const (SSet.yonedaEquiv (stdSimplex.δ j ≫ e)) := by
    have hc : stdSimplex.δ j ≫ F = curry (((Δ[1] : SSet.{u}) ◁ stdSimplex.δ j) ≫ snd Δ[1] Δ[1] ≫ e) := by
      rw [curry_natural_left]
    rw [hc, arrowVertexEquiv_yonedaEquiv_curry, whiskerLeft_snd_assoc, lift_snd_assoc]
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply (stdSimplex.δ j ≫ e),
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hF1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) = SSet.const x := by
    rw [hAt 1, he0]
  have hF0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = SSet.const t := by
    rw [hAt 0, he1]
  have hLim : IsLimitDiagram (arrowCoherentSquare F) :=
    isLimitDiagram_arrowCoherentSquare_of_endpoints_isIso F
      (hF1.symm ▸ ColimitTransformation.isIso_homMk_const x _ rfl)
      (hF0.symm ▸ ColimitTransformation.isIso_homMk_const t _ rfl)
  exact hF1 ▸ hS F hLim (hF0.symm ▸ htS)

/-- In every quasicategory `X`, the class `equivalenceArrows X` of equivalences is pullback-stable. -/
theorem isPullbackStableArrowClass_equivalenceArrows (X : SSet.{u}) [X.Quasicategory] :
    IsPullbackStableArrowClass (equivalenceArrows X) := by
  intro F hF h0
  have key (i : Fin 2) :
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i ≫ F)) ∈ equivalenceArrows X ↔
      IsTruncatedMorphism (-2)
        (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev))) := by
    rw [arrowVertexEquiv_δ_comp, equivalenceArrows, Set.mem_ofPred_eq,
      isTruncatedMorphism_neg_two_iff_isIso]
    constructor
    · exact isIso_homMk_of_edge_eq _ _ (yonedaEquiv_arrowVertexEquiv _)
    · exact isIso_homMk_of_edge_eq _ _ (yonedaEquiv_arrowVertexEquiv _).symm
  exact (key 1).2 (IsLimitDiagram.isTruncatedMorphism_of_pullback hF ((key 0).1 h0))

/-- In every quasicategory `X` (for every smallness bound `w`), the class `equivalenceArrows X` of
equivalences is a local morphism class. -/
theorem isLocalMorphismClass_equivalenceArrows (X : SSet.{u}) [X.Quasicategory] :
    IsLocalMorphismClass.{u, w} (equivalenceArrows X) := by
  refine ⟨isPullbackStableArrowClass_equivalenceArrows X, fun K _ α h₀ h₁ _ hS ↦ ?_⟩
  have hApexIso : IsIso (HomotopyCategory.homMk
      (arrowVertexEdge (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α)))) := by
    apply isIso_apex_of_isColimitDiagram α h₀ h₁
    intro k
    have hk := hS k
    exact isIso_homMk_of_edge_eq _ _ (yonedaEquiv_arrowVertexEquiv _) hk
  have hApexEq : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ α) =
      α.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  have hApexMem : arrowVertexEquiv X (α.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈
      equivalenceArrows X := by
    rw [← hApexEq]
    exact isIso_homMk_of_edge_eq _ _ (yonedaEquiv_arrowVertexEquiv _).symm hApexIso
  have hAll (v : (simplicialRightCone K) _⦋0⦌) :
      arrowVertexEquiv X (α.app (op ⦋0⦌) v) ∈ equivalenceArrows X := by
    rcases simplicialJoin_vertex_mem_range K Δ[0] v with ⟨k, rfl⟩ | ⟨w, rfl⟩
    · exact hS k
    · have hw : w = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst hw
      exact hApexMem
  refine ⟨fun e ↦ ?_, hApexMem⟩
  apply isLimitDiagram_arrowCoherentSquare_of_endpoints_isIso (e ≫ α)
  · rw [arrowVertexEquiv_δ_comp]
    exact hAll _
  · rw [arrowVertexEquiv_δ_comp]
    exact hAll _

/-- Arbitrary intersections of pullback-stable classes are pullback-stable. -/
theorem isPullbackStableArrowClass_sInter {X : SSet.{u}}
    {𝒮 : Set (Set ((Δ[1] : SSet.{u}) ⟶ X))}
    (h𝒮 : ∀ S ∈ 𝒮, IsPullbackStableArrowClass S) :
    IsPullbackStableArrowClass (⋂₀ 𝒮) :=
  fun F hF h0 S hS ↦ h𝒮 S hS F hF (h0 S hS)

/-- Nonempty intersections of local morphism classes are local. (The nonemptiness hypothesis is
necessary because the empty intersection `Set.univ` is local if and only if `X` satisfies descent.) -/
theorem IsLocalMorphismClass.sInter {X : SSet.{u}}
    {𝒮 : Set (Set ((Δ[1] : SSet.{u}) ⟶ X))} (hne : 𝒮.Nonempty)
    (h𝒮 : ∀ S ∈ 𝒮, IsLocalMorphismClass.{u, w} S) :
    IsLocalMorphismClass.{u, w} (⋂₀ 𝒮) := by
  refine ⟨isPullbackStableArrowClass_sInter fun S hS ↦ (h𝒮 S hS).1, ?_⟩
  intro K _ α h₀ h₁ hCart hMem
  obtain ⟨S₀, hS₀⟩ := hne
  have hCart' : IsCartesianTransformation α :=
    ((h𝒮 S₀ hS₀).2 K α h₀ h₁ hCart fun k ↦ hMem k S₀ hS₀).1
  refine ⟨hCart', fun S hS ↦ ?_⟩
  exact ((h𝒮 S hS).2 K α h₀ h₁ hCart fun k ↦ hMem k S hS).2

/-- Indexed nonempty intersections of local morphism classes are local. -/
theorem IsLocalMorphismClass.iInter {X : SSet.{u}} {ι : Sort*} [Nonempty ι]
    {S : ι → Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hS : ∀ i, IsLocalMorphismClass.{u, w} (S i)) :
    IsLocalMorphismClass.{u, w} (⋂ i, S i) := by
  rw [← Set.sInter_range]
  exact IsLocalMorphismClass.sInter (Set.range_nonempty S) (by rintro _ ⟨i, rfl⟩; exact hS i)

/-- Binary intersection of local morphism classes is local. -/
theorem IsLocalMorphismClass.inter {X : SSet.{u}}
    {S₁ S₂ : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (h₁ : IsLocalMorphismClass.{u, w} S₁) (h₂ : IsLocalMorphismClass.{u, w} S₂) :
    IsLocalMorphismClass.{u, w} (S₁ ∩ S₂) := by
  rw [← Set.sInter_pair]
  exact IsLocalMorphismClass.sInter (Set.insert_nonempty _ _) (by
    rintro S (rfl | rfl)
    · exact h₁
    · exact h₂)

/-- Preimage of a pullback-stable arrow class along a pullback-preserving functor is
pullback-stable. -/
theorem isPullbackStableArrowClass_preimage {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    {S : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hS : IsPullbackStableArrowClass S) :
    IsPullbackStableArrowClass ((· ≫ F) ⁻¹' S) := by
  intro e he h0
  have he' : IsLimitDiagram (arrowCoherentSquare (e ≫ (ihom (Δ[1] : SSet.{u})).map F)) := by
    have hEq : arrowCoherentSquare (e ≫ (ihom (Δ[1] : SSet.{u})).map F) =
        arrowCoherentSquare e ≫ F := by
      simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]
    exact (congrArg (fun c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ Y ↦ IsLimitDiagram c)
      hEq).mpr (hF _ he)
  have h0' : arrowVertexEquiv Y
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e ≫ (ihom (Δ[1] : SSet.{u})).map F)) ∈ S := by
    rw [arrowVertexEquiv_δ_comp, NatTrans.comp_app_apply, arrowVertexEquiv_postcomp,
      ← arrowVertexEquiv_δ_comp]
    exact h0
  have h1' := hS (e ≫ (ihom (Δ[1] : SSet.{u})).map F) he' h0'
  rw [arrowVertexEquiv_δ_comp, NatTrans.comp_app_apply, arrowVertexEquiv_postcomp,
    ← arrowVertexEquiv_δ_comp] at h1'
  exact h1'

/-- A left exact functor preserves pullback diagrams `simplicialLeftCone Λ[2, 2] ⟶ X`. -/
theorem preservesPullbacks_of_isLeftExact {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsLeftExact F) :
    ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F) :=
  fun _ hc ↦ hF.isLimitDiagram_postcomp inferInstance hc

/-- Unconditional apex-membership descent for the preimage of a local class along a functor
preserving pullbacks and `w`-small colimits. -/
theorem IsLocalMorphismClass.preimage_apex_mem {X Y : SSet.{u}} {F : X ⟶ Y}
    (hFPb : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (hFColim : PreservesSmallColimits.{w} F)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hS : IsLocalMorphismClass.{u, w} S)
    (K : SSet.{u}) [FunctorToTypes.Small.{w} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h₀ : IsColimitDiagram (α ≫ arrowEndpoint X 0))
    (h₁ : IsColimitDiagram (α ≫ arrowEndpoint X 1))
    (hCart : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α))
    (hMem : ∀ k : K _⦋0⦌, arrowVertexEquiv X
      ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k) ∈ (· ≫ F) ⁻¹' S) :
    IsCartesianTransformation (α ≫ (ihom (Δ[1] : SSet.{u})).map F) ∧
      arrowVertexEquiv X (α.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ (· ≫ F) ⁻¹' S := by
  let α' := α ≫ (ihom (Δ[1] : SSet.{u})).map F
  have h₀' : IsColimitDiagram (α' ≫ arrowEndpoint Y 0) := by
    have hEq : α' ≫ arrowEndpoint Y 0 = (α ≫ arrowEndpoint X 0) ≫ F := by
      rw [Category.assoc, ihom_map_comp_arrowEndpoint, ← Category.assoc]
    exact (congrArg (fun c : simplicialRightCone K ⟶ Y ↦ IsColimitDiagram c) hEq).mpr (hFColim _ h₀)
  have h₁' : IsColimitDiagram (α' ≫ arrowEndpoint Y 1) := by
    have hEq : α' ≫ arrowEndpoint Y 1 = (α ≫ arrowEndpoint X 1) ≫ F := by
      rw [Category.assoc, ihom_map_comp_arrowEndpoint, ← Category.assoc]
    exact (congrArg (fun c : simplicialRightCone K ⟶ Y ↦ IsColimitDiagram c) hEq).mpr (hFColim _ h₁)
  have hCart' : IsCartesianTransformation (simplicialRightConeDiagram.app K ≫ α') := by
    rw [← Category.assoc]
    exact hCart.postcomp_of_preservesPullbacks hFPb
  have hMem' : ∀ k : K _⦋0⦌, arrowVertexEquiv Y
      ((simplicialRightConeDiagram.app K ≫ α').app (op ⦋0⦌) k) ∈ S := fun k ↦ by
    have hEq : arrowVertexEquiv Y ((simplicialRightConeDiagram.app K ≫ α').app (op ⦋0⦌) k) =
        arrowVertexEquiv X ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k) ≫ F := by
      change arrowVertexEquiv Y (((ihom Δ[1]).map F).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app K ≫ α).app (op ⦋0⦌) k)) = _
      exact arrowVertexEquiv_postcomp F _
    rw [hEq]
    exact hMem k
  obtain ⟨hCartOut, hApexOut⟩ := hS.2 K α' h₀' h₁' hCart' hMem'
  refine ⟨hCartOut, ?_⟩
  change arrowVertexEquiv X (α.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≫ F ∈ S
  rw [← arrowVertexEquiv_postcomp F]
  exact hApexOut

/-- Preimage of a local class along a pullback-preserving and `w`-small-colimit-preserving functor
`F : X ⟶ Y` is local whenever `X` satisfies colimit descent (`IsLocalMorphismClass.{u, w} Set.univ`,
as in any ∞-topos or `spaces.{u}`). -/
theorem IsLocalMorphismClass.preimage_of_descent {X Y : SSet.{u}} {F : X ⟶ Y}
    (hDescent : IsLocalMorphismClass.{u, w} (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ X)))
    (hFPb : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (hFColim : PreservesSmallColimits.{w} F)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hS : IsLocalMorphismClass.{u, w} S) :
    IsLocalMorphismClass.{u, w} ((· ≫ F) ⁻¹' S) :=
  ⟨isPullbackStableArrowClass_preimage hFPb hS.1, fun K _ α h₀ h₁ hCart hMem ↦
    ⟨(hDescent.2 K α h₀ h₁ hCart fun _ ↦ Set.mem_univ _).1,
      (hS.preimage_apex_mem hFPb hFColim K α h₀ h₁ hCart hMem).2⟩⟩

/-- Specialization to a left exact small-colimit-preserving functor (such as the inverse image
`f.inverseImage` of a geometric morphism `f : GeometricMorphism Y X`). -/
theorem IsLocalMorphismClass.preimage_of_isLeftExact {X Y : SSet.{u}} {F : X ⟶ Y}
    (hDescent : IsLocalMorphismClass.{u, w} (Set.univ : Set ((Δ[1] : SSet.{u}) ⟶ X)))
    (hFLeft : IsLeftExact F) (hFColim : PreservesSmallColimits.{w} F)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hS : IsLocalMorphismClass.{u, w} S) :
    IsLocalMorphismClass.{u, w} ((· ≫ F) ⁻¹' S) :=
  IsLocalMorphismClass.preimage_of_descent hDescent
    (preservesPullbacks_of_isLeftExact hFLeft) hFColim hS

/-- Preimage of a local class along a pullback-preserving, pullback-reflecting,
`w`-small-colimit-preserving functor is local (without assuming descent on `X`). -/
theorem IsLocalMorphismClass.preimage_of_reflectsPullbacks {X Y : SSet.{u}} {F : X ⟶ Y}
    (hFPb : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram c → IsLimitDiagram (c ≫ F))
    (hFRefl : ∀ c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ X,
      IsLimitDiagram (c ≫ F) → IsLimitDiagram c)
    (hFColim : PreservesSmallColimits.{w} F)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ Y)} (hS : IsLocalMorphismClass.{u, w} S) :
    IsLocalMorphismClass.{u, w} ((· ≫ F) ⁻¹' S) := by
  refine ⟨isPullbackStableArrowClass_preimage hFPb hS.1, fun K _ α h₀ h₁ hCart hMem ↦ ?_⟩
  obtain ⟨hCart', hApex⟩ := hS.preimage_apex_mem hFPb hFColim K α h₀ h₁ hCart hMem
  refine ⟨fun e ↦ hFRefl _ ?_, hApex⟩
  have hEq : arrowCoherentSquare (e ≫ α) ≫ F =
      arrowCoherentSquare (e ≫ α ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
    rw [arrowCoherentSquare_eq, arrowCoherentSquare_eq, Category.assoc, Category.assoc,
      ← Category.assoc e α _, uncurry_natural_right]
  exact (congrArg (fun c : simplicialLeftCone (Λ[2, 2] : SSet.{u}) ⟶ Y ↦ IsLimitDiagram c)
    hEq).mpr (hCart' e)

/-! ### Section 4: Equivalence with `O_X^S` Cartesian-cone colimits -/

/-- Helper: colimit diagrams in `Fun(Δ¹, X)` are characterized by their source and target
evaluations when `X` admits `w`-small colimits. -/
theorem isColimitDiagram_arrow_iff {X : SSet.{u}} [X.Quasicategory]
    (hColim : AdmitsSmallColimits.{w} X) {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    IsColimitDiagram α ↔
      IsColimitDiagram (α ≫ arrowEndpoint X 0) ∧ IsColimitDiagram (α ≫ arrowEndpoint X 1) := by
  have hEx (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
      ∃ c' : simplicialRightCone K ⟶ X,
        simplicialRightConeDiagram.app K ≫ c' =
          (simplicialRightConeDiagram.app K ≫ α) ≫ evalAtVertex s X ∧ IsColimitDiagram c' :=
    @hColim K inferInstance ((simplicialRightConeDiagram.app K ≫ α) ≫ evalAtVertex s X)
  have hIff := isColimitDiagram_functorSimplicialSet_iff (K := K) (S := (Δ[1] : SSet.{u})) α hEx
  rw [hIff]
  constructor
  · intro h
    exact ⟨h (stdSimplex.obj₀Equiv.symm 0), h (stdSimplex.obj₀Equiv.symm 1)⟩
  · rintro ⟨h0, h1⟩ s
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact h0
    · exact h1

/-- **Equivalence with the `O_X^S` Cartesian-cone colimit characterization.**
In a quasicategory `X` admitting pullbacks, `w`-small colimits, and universal `w`-small colimits,
a class `S` of morphisms is local (`IsLocalMorphismClass.{u, w} S`) if and only if `S` is
pullback-stable and every `w`-small Cartesian diagram in `O_X^S` whose target admits a colimit in
`X` extends to a colimit diagram in `O_X^S` preserved by `arrowClassTarget S` with Cartesian cone
edges. -/
theorem isLocalMorphismClass_iff_arrowClassCartesianConeColimit {X : SSet.{u}} [X.Quasicategory]
    (hPb : IsCartesianFibration (arrowEndpoint X 1))
    (hColim : AdmitsSmallColimits.{w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X)
    (S : Set ((Δ[1] : SSet.{u}) ⟶ X)) :
    IsLocalMorphismClass.{u, w} S ↔
      IsPullbackStableArrowClass S ∧ IsArrowClassCartesianConeColimit.{u, w} S := by
  have hColimInf : ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K] (d : K ⟶ X),
      ∃ c, IsInfinityColimit d c := fun K _ d ↦ by
    obtain ⟨q, hq, hcol⟩ := @hColim K inferInstance d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hUniv5 := (hasSmallUniversalColimits_tfae hPb hColimInf).out 1 5 |>.1 hUniv
  constructor
  · rintro ⟨hPull, hDesc⟩
    refine ⟨hPull, fun K _ α hCart _ ↦ ?_⟩
    have hEx (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
        ∃ c : simplicialRightCone K ⟶ X,
          simplicialRightConeDiagram.app K ≫ c =
            (α ≫ (arrowClassFullSubcategory S).ι) ≫ evalAtVertex s X ∧ IsColimitDiagram c :=
      @hColim K inferInstance ((α ≫ (arrowClassFullSubcategory S).ι) ≫ evalAtVertex s X)
    obtain ⟨αBar₀, hαBar₀Base, hαBar₀Colim⟩ :=
      exists_colimitDiagram_functorSimplicialSet (K := K) (S := (Δ[1] : SSet.{u}))
        (α ≫ (arrowClassFullSubcategory S).ι) hEx
    obtain ⟨h₀, h₁⟩ := (isColimitDiagram_arrow_iff hColim αBar₀).1 hαBar₀Colim
    have hBaseMem (k : K _⦋0⦌) : arrowVertexEquiv X
        ((simplicialRightConeDiagram.app K ≫ αBar₀).app (op ⦋0⦌) k) ∈ S := by
      rw [hαBar₀Base]
      exact (mem_fullSubcategory_obj_zero _ _).1 (α.app (op ⦋0⦌) k).property
    obtain ⟨hCartBar, hApexMem⟩ := hDesc K αBar₀ h₀ h₁ (hαBar₀Base.symm ▸ hCart) hBaseMem
    have hRange : Subcomplex.range αBar₀ ≤ arrowClassFullSubcategory S := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      rcases simplicialJoin_vertex_mem_range K Δ[0] v with ⟨k, rfl⟩ | ⟨w, rfl⟩
      · exact hBaseMem k
      · have hw : w = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
          stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        subst hw
        exact hApexMem
    let αBar : simplicialRightCone K ⟶ (arrowClassFullSubcategory S : SSet.{u}) :=
      Subcomplex.lift αBar₀ hRange
    have hι : αBar ≫ (arrowClassFullSubcategory S).ι = αBar₀ := Subcomplex.lift_ι αBar₀ hRange
    refine ⟨αBar, ?_, ?_, ?_, ?_⟩
    · apply (cancel_mono (arrowClassFullSubcategory S).ι).1
      exact (Category.assoc _ _ _).trans ((congrArg (simplicialRightConeDiagram.app K ≫ ·) hι).trans
        hαBar₀Base)
    · exact isColimitDiagram_of_fullSubcategory _ αBar (hι.symm ▸ hαBar₀Colim)
    · have hEq : αBar ≫ arrowClassTarget S = αBar₀ ≫ arrowEndpoint X 1 := by
        change αBar ≫ (arrowClassFullSubcategory S).ι ≫ arrowEndpoint X 1 = _
        rw [← Category.assoc, hι]
      exact (congrArg (fun c : simplicialRightCone K ⟶ X ↦ IsColimitDiagram c) hEq).mpr h₁
    · rwa [hι]
  · rintro ⟨hPull, hCone⟩
    refine ⟨hPull, fun K _ αBar₀ h₀ h₁ hCartBase hBaseMem ↦ ?_⟩
    have hRangeBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ αBar₀) ≤
        arrowClassFullSubcategory S :=
      range_le_fullSubcategory_of_vertices _ _ hBaseMem
    let α : K ⟶ (arrowClassFullSubcategory S : SSet.{u}) :=
      Subcomplex.lift (simplicialRightConeDiagram.app K ≫ αBar₀) hRangeBase
    have hαι : α ≫ (arrowClassFullSubcategory S).ι = simplicialRightConeDiagram.app K ≫ αBar₀ :=
      Subcomplex.lift_ι _ _
    have hTargetColim : ∃ q : simplicialRightCone K ⟶ X,
        simplicialRightConeDiagram.app K ≫ q = α ≫ arrowClassTarget S ∧ IsColimitDiagram q := by
      refine ⟨αBar₀ ≫ arrowEndpoint X 1, ?_, h₁⟩
      change simplicialRightConeDiagram.app K ≫ αBar₀ ≫ arrowEndpoint X 1 =
        α ≫ (arrowClassFullSubcategory S).ι ≫ arrowEndpoint X 1
      rw [← Category.assoc, ← Category.assoc, hαι]
    obtain ⟨αBar, hαBarBase, _, hαBarTargetColim, hαBarCart⟩ :=
      hCone K α (hαι.symm ▸ hCartBase) hTargetColim
    let αBar' : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
      αBar ≫ (arrowClassFullSubcategory S).ι
    have hαBar'Base : simplicialRightConeDiagram.app K ≫ αBar' =
        simplicialRightConeDiagram.app K ≫ αBar₀ := by
      rw [← Category.assoc, hαBarBase, hαι]
    have hαBar'Target : IsColimitDiagram (αBar' ≫ arrowEndpoint X 1) := by
      have hEq : αBar' ≫ arrowEndpoint X 1 = αBar ≫ arrowClassTarget S := Category.assoc _ _ _
      exact (congrArg (fun c : simplicialRightCone K ⟶ X ↦ IsColimitDiagram c) hEq).mpr
        hαBarTargetColim
    have hαBar'Source : IsColimitDiagram (αBar' ≫ arrowEndpoint X 0) :=
      hUniv5 K αBar' hαBarCart hαBar'Target
    have hαBar'Colim : IsColimitDiagram αBar' :=
      (isColimitDiagram_arrow_iff hColim αBar').2 ⟨hαBar'Source, hαBar'Target⟩
    have hαBar₀Colim : IsColimitDiagram αBar₀ :=
      (isColimitDiagram_arrow_iff hColim αBar₀).2 ⟨h₀, h₁⟩
    let : ((ihom (Δ[1] : SSet.{u})).obj X).Quasicategory :=
      functorSimplicialSet_quasicategory Δ[1] X
    have hHom : AreHomotopic αBar' αBar₀ :=
      areHomotopic_of_isColimitDiagram_same_base hαBar'Colim hαBar₀Colim hαBar'Base
    refine ⟨isCartesianTransformation_of_areHomotopic hHom hαBarCart, ?_⟩
    have hApexHom : Nonempty (HomotopyCategory.mk (αBar'.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        HomotopyCategory.mk (αBar₀.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      have hv := homotopyCategoryIso_of_areHomotopic_point
        (hHom.comp_left (simplicialRightConePoint.app K))
      have hvEq (c : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
          SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) =
            c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      simpa only [hvEq] using hv
    obtain ⟨hApexIso⟩ := hApexHom
    have hApex'Mem : arrowVertexEquiv X (αBar'.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S :=
      (mem_fullSubcategory_obj_zero _ _).1 (αBar.app (op ⦋0⦌) (simplicialRightConeVertex K)).property
    exact (mem_iff_of_homotopyCategory_iso_of_pullbackStable hPull hApexIso).1 hApex'Mem

end

end HigherToposTheory.LocalMorphismClasses
