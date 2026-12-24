module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
public import HigherToposTheory.Chapter5.DiagramsIntoTruncated
public import HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
public import HigherToposTheory.Chapter7.ClosedBaseChange
public import HigherToposTheory.Chapter7.ClosedSubspaceSheaves
public import HigherToposTheory.Chapter7.ConstantSimplicialPresheaves
public import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
public import HigherToposTheory.Chapter7.SheafLimits
public import HigherToposTheory.Chapter7.SheafTopos
public import HigherToposTheory.Chapter7.SkyscraperSheaves
public import HigherToposTheory.Chapter7.StrictSheavesOfSpace
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Sheaves.Sheaf

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.CategoryTheory.Sites.Spaces
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Space-valued sheaves versus set-valued sheaves (HTT Warning 6.5.4.1)

[HTT Warning 6.5.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=699) (April 9, 2017,
printed p. 681) stresses that for a topological space `X`, `Shv(X)` always denotes the
`∞`-category of `𝒮`-valued sheaves on `X` (`sheavesOfSpace X spaces.{u}`), rather than the
ordinary category `Shv_Set(X)` of set-valued sheaves (`SetSheaves X`).

This module formalizes both the exact relationship and the strict separation between `Shv(X)` and
`Shv_Set(X)`:

1. **Identification of `Shv_Set(X)` with the `0`-truncated (discrete) sheaves `τ≤0 Shv(X)`**:
   For any small topological space `X : Type (u + 1)` (`[Small.{u} X]`), sending a set-valued sheaf
   `P : SetSheaves X` to its diagram of discrete spaces produces a canonical simplicial embedding
   `setSheavesInclusion X : nerve (SetSheaves X) ⟶ sheavesOfSpace X spaces.{u}` which factors
   through `setSheavesToTruncated X : nerve (SetSheaves X) ⟶ truncatedObjects 0 (sheavesOfSpace X spaces.{u})`.
   We prove:
   - `isSheaf_discreteSpacesDiagram_iff`: a presheaf of sets `P : (Opens X)ᵒᵖ ⥤ Type u` gives a
     sheaf of spaces `discreteSpacesDiagram P` if and only if `P` is a sheaf of sets.
   - `setSheavesEquivalenceDiscreteObjects`: `SetSheaves X ≌ discreteObjectsCategory (sheavesOfSpace X spaces.{u})`,
     identifying `Shv_Set(X)` with `h(τ≤0 Shv(X))`.
   - `isCategoricalEquivalence_setSheavesToTruncated`: `N(Shv_Set(X)) ⟶ τ≤0 Shv(X)` is a
     categorical equivalence (using HTT Notation 5.5.6.2).
   - `isFullyFaithful_setSheavesInclusion` and `mem_essImage_setSheavesInclusion_iff`:
     `N(Shv_Set(X)) ⟶ Shv(X)` is fully faithful with essential image precisely the discrete
     (`0`-truncated) sheaves.

2. **Strict separation for nonempty spaces**:
   For any nontrivial group `G : Type u` (concretely `ZMod2Group := ULift.{u} (Multiplicative (ZMod 2))`),
   the nerve `classifyingSpace G := nerve (SingleObj G)` is a Kan complex which is not
   `0`-truncated (`not_isHomotopyTruncated_zero_classifyingSpace`). For any topological space `X`
   with a point `x : X`, the skyscraper sheaf of spaces `skyscraperSpaceSheaf x (classifyingSpace G)`
   is a sheaf of spaces on `X` which is not `0`-truncated (`not_isTruncatedObject_zero_skyscraperSpaceSheaf`).
   Consequently, whenever `Nonempty X`:
   - `(truncatedObjects 0 (sheavesOfSpace X spaces.{u})).ι` is not essentially surjective and not
     a categorical equivalence;
   - `setSheavesInclusion X : N(Shv_Set(X)) ⟶ Shv(X)` is not a categorical equivalence;
   - `Shv(X)` is not categorically equivalent (in either direction) to `nerve 𝒞` for any ordinary
     category `𝒞` — in particular, not to `nerve (SetSheaves X)`.

3. **Positive boundary contrast (empty space) and sharp dichotomy**:
   When `IsEmpty X` (concretely `X = PEmpty.{u + 2}`), every sheaf on `X` is final, hence
   `0`-truncated; `Shv(∅)` is contractible (`isCategoricalEquivalence_toTerminal_of_isEmpty`),
   `τ≤0 Shv(∅) = ⊤`, and `N(Shv_Set(∅)) ⟶ Shv(∅)` *is* a categorical equivalence. Thus the
   nonemptiness hypothesis is sharp (`isCategoricalEquivalence_setSheavesInclusion_iff_isEmpty`,
   `exists_categoricalEquivalence_nerve_iff_isEmpty`).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
  TopologicalSpace
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesVsSetSheaves

noncomputable section

/-! ### Part 1: Ordinary set-valued sheaves and their embedding into `Shv(X)` -/

/-- **HTT Warning 6.5.4.1 (`Shv_Set(X)`).** The ordinary category of set-valued sheaves on a
topological space `X : Type (u + 1)` with values in `Type u`. -/
abbrev SetSheaves (X : Type (u + 1)) [TopologicalSpace X] : Type (u + 1) :=
  TopCat.Sheaf (Type u) (TopCat.of X)

section NerveHelpers

/-- The canonical functor from a small category to the homotopy category of its nerve. -/
private def toNerveHomotopyCategory (J : Type (u + 1)) [SmallCategory J] :
    J ⥤ (nerve J).HomotopyCategory where
  obj j := .mk (nerveVertex j)
  map f := homMk (nerve.edgeMk f)
  map_id j := (congrArg homMk (nerve.edgeMk_id j)).trans (HomotopyCategory.homMk_id _)
  map_comp f g := (HomotopyCategory.homMk_comp_homMk
    ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some).symm

private instance (J : Type (u + 1)) [SmallCategory J] :
    (toNerveHomotopyCategory J).IsEquivalence where
  faithful := ⟨fun {X Y f g} h ↦ by
    have key (f : X ⟶ Y) : (SSet.Truncated.HomotopyCategory.descOfTruncation
        (𝟙 ((SSet.truncation 2).obj (nerve J)))).map (homMk (nerve.edgeMk f)) = f :=
      (SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
        (nerve.homEquiv_edgeMk f)
    rw [← key f, ← key g]
    exact congrArg _ h⟩
  full := ⟨fun f ↦ by
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨g, rfl⟩⟩
  essSurj := ⟨fun X ↦ ⟨nerveEquiv (HomotopyCategory.objEquiv X),
    ⟨eqToIso (congrArg HomotopyCategory.mk (nerveEquiv.symm_apply_apply _))⟩⟩⟩

private theorem isCategoricalEquivalence_nerveMap {A B : Type (u + 1)} [SmallCategory A]
    [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence] :
    SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_nerveMap (.ofFullyFaithful F), ?_⟩
  refine ⟨fun Y ↦ ?_⟩
  let N := toNerveHomotopyCategory B
  let a := F.objPreimage (N.objPreimage Y)
  exact ⟨(toNerveHomotopyCategory A).obj a, ⟨eqToIso (congrArg HomotopyCategory.mk
    (nerveMap_app_mk₀ F a)) ≪≫ N.mapIso (F.objObjPreimageIso _) ≪≫ N.objObjPreimageIso Y⟩⟩

/-- Every object in the nerve of an ordinary category is discrete (`0`-truncated). -/
theorem isDiscreteObject_nerve (𝒞 : Type (u + 1)) [SmallCategory 𝒞] (c : (nerve 𝒞) _⦋0⦌) :
    IsDiscreteObject c := by
  have hmodel : ∃ (D : SSet.{u + 1}) (f : D ⟶ nerve 𝒞),
      IsNCategory 1 D ∧ SimplicialMap.IsCategoricalEquivalence f :=
    ⟨nerve 𝒞, 𝟙 _, isNCategory_one_nerve 𝒞, SimplicialMap.IsCategoricalEquivalence.id _⟩
  have h : ∀ x y : (nerve 𝒞) _⦋0⦌, IsHomotopyTruncated (1 - 1) (rightMappingSpace x y) :=
    ((tfae_categoricalEquivalence_isNCategory (C := nerve 𝒞) (n := 1) (by norm_num)).out 2 3).1 hmodel
  intro d
  simpa only [sub_self] using h d c

end NerveHelpers

section DiscretePresheaves

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- Evaluation of a pair of composable chains `(c, d)` of opens and set-valued presheaves. -/
private def presheafEvalChain {n : ℕ}
    (c : ComposableArrows (Opens X)ᵒᵖ n) (d : ComposableArrows ((Opens X)ᵒᵖ ⥤ Type u) n) :
    ComposableArrows (Type u) n where
  obj i := (d.obj i).obj (c.obj i)
  map {i j} hij := (d.obj i).map (c.map hij) ≫ (d.map hij).app (c.obj j)
  map_id i := by
    rw [c.map_id, (d.obj i).map_id, d.map_id, NatTrans.id_app, Category.id_comp]
  map_comp {i j k} hij hjk := by
    rw [c.map_comp, (d.obj i).map_comp, d.map_comp, NatTrans.comp_app, Category.assoc,
      Category.assoc, ← NatTrans.naturality_assoc]

/-- Evaluation of composable chains of presheaves on composable chains of open subsets. -/
private def presheafEvalNerve (X : Type (u + 1)) [TopologicalSpace X] :
    nerve (Opens X)ᵒᵖ ⊗ nerve ((Opens X)ᵒᵖ ⥤ Type u) ⟶ nerve (Type u) where
  app n := ↾fun p ↦ presheafEvalChain p.1 p.2
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro p
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- The canonical simplicial functor from the nerve of set-valued presheaves on `X` to the
`∞`-category of space-valued presheaves `Fun(N(Opens Xᵒᵖ), 𝒮)`. -/
def discretePresheavesFunctor (X : Type (u + 1)) [TopologicalSpace X] :
    nerve ((Opens X)ᵒᵖ ⥤ Type u) ⟶ (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} :=
  MonoidalClosed.curry (presheafEvalNerve X ≫ discreteSpaces.{u})

private theorem uncurry_functionSpaceVertexEquiv {A B : SSet.{u + 1}} (f : A ⟶ B) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) =
      CartesianMonoidalCategory.fst A (Δ[0] : SSet.{u + 1}) ≫ f := by
  change MonoidalClosed.uncurry (MonoidalClosed.curry (CartesianMonoidalCategory.fst A _ ≫ f)) = _
  exact MonoidalClosed.uncurry_curry _

/-- On vertices, `discretePresheavesFunctor X` sends a presheaf `P` to `discreteSpacesDiagram P`. -/
theorem discretePresheavesFunctor_vertex (P : (Opens X)ᵒᵖ ⥤ Type u) :
    (discretePresheavesFunctor X).app (op ⦋0⦌) (nerveVertex P) =
      functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u} (discreteSpacesDiagram P) := by
  apply SSet.yonedaEquiv.symm.injective
  apply ((ihom.adjunction (nerve (Opens X)ᵒᵖ)).homEquiv _ _).symm.injective
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((discretePresheavesFunctor X).app (op ⦋0⦌) (nerveVertex P))) =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u} (discreteSpacesDiagram P)))
  rw [uncurry_functionSpaceVertexEquiv, ← SSet.yonedaEquiv_symm_comp, discretePresheavesFunctor,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro p
  change discreteSpaces.{u}.app n (presheafEvalChain p.1 _) = discreteSpaces.{u}.app n (p.1 ⋙ P)
  congr 1

/-- Evaluating an edge `discretePresheavesFunctor X` on a natural transformation `α : P ⟶ Q` at an
open subset `U` produces the edge of `discreteKanFunctor.map (α.app (op U))`. -/
theorem discretePresheavesFunctor_edge_evalAtVertex {P Q : (Opens X)ᵒᵖ ⥤ Type u} (α : P ⟶ Q)
    (U : Opens X) :
    ((discretePresheavesFunctor X ≫ evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋1⦌))
        (nerve.edgeMk α).edge =
      (spacesEdgeOfHom (discreteKanFunctor.map (α.app (op U)))).edge := by
  have hcomp :
      SSet.yonedaEquiv.symm (((discretePresheavesFunctor X ≫
          evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋1⦌)) (nerve.edgeMk α).edge) =
        CartesianMonoidalCategory.lift (SSet.const (posetOpVertex U))
          (SSet.yonedaEquiv.symm (nerve.edgeMk α).edge) ≫
            presheafEvalNerve X ≫ discreteSpaces.{u} := by
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    rw [comp_evalAtVertex (posetOpVertex U), discretePresheavesFunctor,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← Category.assoc]
    congr 1
  apply SSet.yonedaEquiv.symm.injective
  rw [hcomp]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  change discreteSpaces.{u}.app (op ⦋1⦌) _ = _
  rw [discreteSpaces_app]
  congr 1
  refine ComposableArrows.ext₁ rfl rfl ?_
  change discreteKanFunctor.map ((P.map (𝟙 (op U)) ≫ α.app (op U)) ≫ 𝟙 _) =
    𝟙 _ ≫ discreteKanFunctor.map (α.app (op U))
  simp

end DiscretePresheaves

section SmallEquivalence

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- Transport of a topological space structure along `equivShrink.{u} X`. -/
private abbrev shrinkTopology (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    TopologicalSpace (Shrink.{u} X) :=
  TopologicalSpace.induced (equivShrink.{u} X).symm inferInstance

/-- The canonical homeomorphism `X ≃ₜ Shrink.{u} X` for a `u`-small space `X`. -/
private def homeomorphShrink (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    letI := shrinkTopology X
    X ≃ₜ Shrink.{u} X :=
  letI := shrinkTopology X
  { toEquiv := equivShrink.{u} X
    continuous_toFun := continuous_induced_rng.2 (by
      show Continuous (fun x : X ↦ (equivShrink.{u} X).symm (equivShrink.{u} X x))
      simp only [Equiv.symm_apply_apply]
      exact continuous_id)
    continuous_invFun := continuous_induced_dom }

/-- Comparing `TopCat.Presheaf.IsSheaf` across a homeomorphism `e : X ≃ₜ X₀`. -/
private theorem isSheaf_comp_opensCongr_iff {X₀ : Type u} [TopologicalSpace X₀]
    (e : X ≃ₜ X₀) (P : (Opens X)ᵒᵖ ⥤ Type u) :
    TopCat.Presheaf.IsSheaf (X := TopCat.of X₀)
        (e.opensCongr.symm.monotone.functor.op ⋙ P) ↔
      TopCat.Presheaf.IsSheaf (X := TopCat.of X) P := by
  let P₀ : TopCat.Presheaf (Type u) (TopCat.of X₀) := e.opensCongr.symm.monotone.functor.op ⋙ P
  rw [TopCat.Presheaf.IsSheaf, isSheaf_iff_isSheaf_of_type,
    TopCat.Presheaf.IsSheaf, isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h U S hS
    let S₀ : Sieve (e.opensCongr U) :=
      { arrows := fun V₀ f₀ ↦ S.arrows (homOfLE (e.opensCongr.symm_apply_le.2 (leOfHom f₀)))
        downward_closed := fun {Y₀ Z₀} {f₀} hf₀ g₀ ↦ by
          have hle : e.opensCongr.symm Z₀ ≤ e.opensCongr.symm Y₀ :=
            e.opensCongr.symm.monotone (leOfHom g₀)
          exact S.downward_closed hf₀ (homOfLE hle) }
    have hS₀ : S₀ ∈ Opens.grothendieckTopology X₀ (e.opensCongr U) := by
      intro x₀ hx₀
      have hx : e.symm x₀ ∈ U := hx₀
      obtain ⟨V, f, hf, hxV⟩ := hS (e.symm x₀) hx
      refine ⟨e.opensCongr V, homOfLE (e.opensCongr.monotone (leOfHom f)), ?_, hxV⟩
      have heq : e.opensCongr.symm (e.opensCongr V) = V := e.opensCongr.symm_apply_apply V
      have hcomp : homOfLE (e.opensCongr.symm_apply_le.2 (e.opensCongr.monotone (leOfHom f))) =
          eqToHom heq ≫ f := Subsingleton.elim _ _
      change S.arrows _
      rw [hcomp]
      exact S.downward_closed hf (eqToHom heq)
    have hsh := h S₀ hS₀
    intro x hx
    let x₀ : Presieve.FamilyOfElements P₀ S₀.arrows :=
      fun V₀ f₀ hf₀ ↦ x (homOfLE (e.opensCongr.symm_apply_le.2 (leOfHom f₀))) hf₀
    have hx₀ : x₀.Compatible := by
      intro Y₁ Y₂ Z₀ g₁ g₂ f₁ f₂ hf₁ hf₂ _
      exact hx (homOfLE (e.opensCongr.symm.monotone (leOfHom g₁)))
        (homOfLE (e.opensCongr.symm.monotone (leOfHom g₂))) hf₁ hf₂ (Subsingleton.elim _ _)
    obtain ⟨t₀, ht₀, huniq₀⟩ := hsh x₀ hx₀
    let t : P.obj (op U) := P.map (eqToHom (e.opensCongr.symm_apply_apply U).symm).op t₀
    refine ⟨t, fun V f hf ↦ ?_, fun s hs ↦ ?_⟩
    · have hV : e.opensCongr.symm (e.opensCongr V) = V := e.opensCongr.symm_apply_apply V
      have hf₀ : S₀.arrows (homOfLE (e.opensCongr.monotone (leOfHom f))) := by
        change S.arrows _
        have : homOfLE (e.opensCongr.symm_apply_le.2 (e.opensCongr.monotone (leOfHom f))) =
            eqToHom hV ≫ f := Subsingleton.elim _ _
        rw [this]
        exact S.downward_closed hf (eqToHom hV)
      have h1 := ht₀ (homOfLE (e.opensCongr.monotone (leOfHom f))) hf₀
      have h2 := congrArg (P.map (eqToHom hV.symm).op) h1
      have hlhs : P.map (eqToHom hV.symm).op
          (P₀.map (homOfLE (e.opensCongr.monotone (leOfHom f))).op t₀) = P.map f.op t := by
        change P.map (eqToHom hV.symm).op (P.map _ t₀) = P.map f.op (P.map _ t₀)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        congr 1
      have hrhs : P.map (eqToHom hV.symm).op
          (x₀ (homOfLE (e.opensCongr.monotone (leOfHom f))) hf₀) = x f hf := by
        have hcomp := hx (eqToHom hV.symm) (𝟙 V) hf₀ hf (Subsingleton.elim _ _)
        simpa [x₀] using hcomp
      exact hlhs.symm.trans (h2.trans hrhs)
    · let s₀ : P₀.obj (op (e.opensCongr U)) :=
        P.map (eqToHom (e.opensCongr.symm_apply_apply U)).op s
      have hs₀ : ∀ ⦃V₀ : Opens X₀⦄ (f₀ : V₀ ⟶ e.opensCongr U) (hf₀ : S₀.arrows f₀),
          P₀.map f₀.op s₀ = x₀ f₀ hf₀ := by
        intro V₀ f₀ hf₀
        have : P₀.map f₀.op s₀ =
            P.map (homOfLE (e.opensCongr.symm_apply_le.2 (leOfHom f₀))).op s := by
          change P.map _ (P.map _ s) = _
          rw [← Functor.map_comp_apply]
          congr 1
        rw [this]
        exact hs _ hf₀
      have hts := huniq₀ s₀ hs₀
      change s = P.map (eqToHom (e.opensCongr.symm_apply_apply U).symm).op t₀
      rw [← hts]
      change s = P.map (eqToHom (e.opensCongr.symm_apply_apply U).symm).op
        (P.map (eqToHom (e.opensCongr.symm_apply_apply U)).op s)
      rw [← Functor.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id]
      exact (Functor.map_id_apply P (op U) s).symm
  · intro h U₀ S₀ hS₀
    let S : Sieve (e.opensCongr.symm U₀) :=
      { arrows := fun V f ↦ S₀.arrows (homOfLE (e.opensCongr.le_symm_apply.1 (leOfHom f)))
        downward_closed := fun {Y Z} {f} hf g ↦ by
          have hle : e.opensCongr Z ≤ e.opensCongr Y := e.opensCongr.monotone (leOfHom g)
          exact S₀.downward_closed hf (homOfLE hle) }
    have hS : S ∈ Opens.grothendieckTopology X (e.opensCongr.symm U₀) := by
      intro x hx
      have hx₀ : e x ∈ U₀ := hx
      obtain ⟨V₀, f₀, hf₀, hxV₀⟩ := hS₀ (e x) hx₀
      refine ⟨e.opensCongr.symm V₀, homOfLE (e.opensCongr.symm.monotone (leOfHom f₀)), ?_, hxV₀⟩
      have heq : e.opensCongr (e.opensCongr.symm V₀) = V₀ := e.opensCongr.apply_symm_apply V₀
      have hcomp : homOfLE (e.opensCongr.le_symm_apply.1 (e.opensCongr.symm.monotone (leOfHom f₀))) =
          eqToHom heq ≫ f₀ := Subsingleton.elim _ _
      change S₀.arrows _
      rw [hcomp]
      exact S₀.downward_closed hf₀ (eqToHom heq)
    have hsh := h S hS
    intro x₀ hx₀
    let x : Presieve.FamilyOfElements P S.arrows := fun V f hf ↦
      P.map (eqToHom (e.opensCongr.symm_apply_apply V).symm).op
        (x₀ (homOfLE (e.opensCongr.le_symm_apply.1 (leOfHom f))) hf)
    have hx : x.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ _
      dsimp only [x]
      have hcomm := hx₀ (homOfLE (e.opensCongr.monotone (leOfHom g₁)))
        (homOfLE (e.opensCongr.monotone (leOfHom g₂))) hf₁ hf₂ (Subsingleton.elim _ _)
      have hZ := congrArg (P.map (eqToHom (e.opensCongr.symm_apply_apply Z).symm).op) hcomm
      have hl : P.map g₁.op (P.map (eqToHom (e.opensCongr.symm_apply_apply Y₁).symm).op
          (x₀ _ hf₁)) = P.map (eqToHom (e.opensCongr.symm_apply_apply Z).symm).op
          (P₀.map (homOfLE (e.opensCongr.monotone (leOfHom g₁))).op (x₀ _ hf₁)) := by
        change P.map _ (P.map _ _) = P.map _ (P.map _ _)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        congr 1
      have hr : P.map g₂.op (P.map (eqToHom (e.opensCongr.symm_apply_apply Y₂).symm).op
          (x₀ _ hf₂)) = P.map (eqToHom (e.opensCongr.symm_apply_apply Z).symm).op
          (P₀.map (homOfLE (e.opensCongr.monotone (leOfHom g₂))).op (x₀ _ hf₂)) := by
        change P.map _ (P.map _ _) = P.map _ (P.map _ _)
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        congr 1
      exact hl.trans (hZ.trans hr.symm)
    obtain ⟨t, ht, huniq⟩ := hsh x hx
    refine ⟨t, fun V₀ f₀ hf₀ ↦ ?_, fun s₀ hs₀ ↦ ?_⟩
    · have hV₀ : e.opensCongr (e.opensCongr.symm V₀) = V₀ := e.opensCongr.apply_symm_apply V₀
      have hf : S.arrows (homOfLE (e.opensCongr.symm.monotone (leOfHom f₀))) := by
        change S₀.arrows _
        have : homOfLE (e.opensCongr.le_symm_apply.1 (e.opensCongr.symm.monotone (leOfHom f₀))) =
            eqToHom hV₀ ≫ f₀ := Subsingleton.elim _ _
        rw [this]
        exact S₀.downward_closed hf₀ (eqToHom hV₀)
      have h1 := ht (homOfLE (e.opensCongr.symm.monotone (leOfHom f₀))) hf
      have h1' : P.map (homOfLE (e.opensCongr.symm.monotone (leOfHom f₀))).op t = P₀.map f₀.op t := rfl
      have hrhs : x (homOfLE (e.opensCongr.symm.monotone (leOfHom f₀))) hf = x₀ f₀ hf₀ := by
        dsimp only [x]
        have hcomp := hx₀ (eqToHom hV₀.symm) (𝟙 V₀) hf hf₀ (Subsingleton.elim _ _)
        change P₀.map (eqToHom hV₀.symm).op (x₀ _ hf) = P₀.map (𝟙 V₀).op (x₀ f₀ hf₀) at hcomp
        rw [op_id, Functor.map_id_apply] at hcomp
        have heq : P.map (eqToHom (e.opensCongr.symm_apply_apply (e.opensCongr.symm V₀)).symm).op
            (x₀ _ hf) = P₀.map (eqToHom hV₀.symm).op (x₀ _ hf) := by
          change P.map _ _ = P.map _ _
          congr 1
        exact heq.trans hcomp
      exact h1'.symm.trans (h1.trans hrhs)
    · refine huniq s₀ fun V f hf ↦ ?_
      have h1 := hs₀ (homOfLE (e.opensCongr.le_symm_apply.1 (leOfHom f))) hf
      have h2 := congrArg (P.map (eqToHom (e.opensCongr.symm_apply_apply V).symm).op) h1
      have hlhs : P.map (eqToHom (e.opensCongr.symm_apply_apply V).symm).op
          (P₀.map (homOfLE (e.opensCongr.le_symm_apply.1 (leOfHom f))).op s₀) = P.map f.op s₀ := by
        change P.map _ (P.map _ s₀) = P.map _ s₀
        rw [← Functor.map_comp_apply]
        congr 1
      exact hlhs.symm.trans h2

/-- A presheaf of sets `P : (Opens X)ᵒᵖ ⥤ Type u` on a `u`-small space `X : Type (u + 1)` gives a
sheaf of spaces `discreteSpacesDiagram P` if and only if `P` is an ordinary sheaf of sets. -/
theorem isSheaf_discreteSpacesDiagram_iff [Small.{u} X] (P : (Opens X)ᵒᵖ ⥤ Type u) :
    IsSheaf (discreteSpacesDiagram P) ↔ TopCat.Presheaf.IsSheaf (X := TopCat.of X) P := by
  let : TopologicalSpace (Shrink.{u} X) := shrinkTopology X
  let e : X ≃ₜ Shrink.{u} X := homeomorphShrink X
  let P₀ : TopCat.Presheaf (Type u) (TopCat.of (Shrink.{u} X)) :=
    e.opensCongr.symm.monotone.functor.op ⋙ P
  have hdiag : strictPresheafDiagram e.opensCongr (constantSimplicialPresheaf P₀)
      (kanComplex_constantSimplicialPresheaf P₀) = discreteSpacesDiagram P := by
    have hcomp : e.opensCongr.monotone.functor.op ⋙ P₀ = P := by
      refine CategoryTheory.Functor.ext (fun U ↦ congrArg P.obj (congrArg op
        (e.opensCongr.symm_apply_apply U.unop))) fun U V f ↦ ?_
      have hf : (e.opensCongr.symm.monotone.functor.op.map
          (e.opensCongr.monotone.functor.op.map f)) =
          eqToHom (congrArg op (e.opensCongr.symm_apply_apply U.unop)) ≫ f ≫
            eqToHom (congrArg op (e.opensCongr.symm_apply_apply V.unop)).symm :=
        Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      change P.map _ = _
      rw [hf, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro c
    rw [strictPresheafDiagram, strictKanDiagramNerve, discreteSpacesDiagram, discreteSpaces]
    change ordinaryChainSimplex ((c ⋙ e.opensCongr.monotone.functor.op) ⋙
        strictKanDiagram (constantSimplicialPresheaf P₀)
          (kanComplex_constantSimplicialPresheaf P₀)) =
      ordinaryChainSimplex ((c ⋙ P) ⋙ discreteKanFunctor)
    congr 1
    have hstrict : strictKanDiagram (constantSimplicialPresheaf P₀)
        (kanComplex_constantSimplicialPresheaf P₀) = P₀ ⋙ discreteKanFunctor := rfl
    rw [hstrict, ← Functor.assoc]
    change ((c ⋙ e.opensCongr.monotone.functor.op ⋙ P₀) ⋙ discreteKanFunctor) =
      (c ⋙ P) ⋙ discreteKanFunctor
    rw [hcomp]
  rw [← hdiag, ← isSimplicialPresheafSheaf_iff_isSheaf e (constantSimplicialPresheaf P₀)
    (kanComplex_constantSimplicialPresheaf P₀)]
  have hcov : (fun (U : Opens (Shrink.{u} X)) (S : Set (Opens (Shrink.{u} X))) ↦
      (U : Set (Shrink.{u} X)) ⊆ ⋃ V ∈ S, (V : Set (Shrink.{u} X))) =
      openSieveCovers (X := TopCat.of (Shrink.{u} X)) := by
    funext U S
    exact propext (by simp [openSieveCovers, Set.subset_def])
  rw [hcov, isSimplicialPresheafSheaf_constant_iff_isSheaf P₀]
  exact isSheaf_comp_opensCongr_iff e P

/-- **Canonical embedding `N(Shv_Set(X)) ⟶ Shv(X)`.** Sends a set-valued sheaf to its diagram of
discrete spaces in `sheavesOfSpace X spaces.{u}`. -/
def setSheavesInclusion (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    nerve (SetSheaves X) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X)) ≫
    discretePresheavesFunctor X) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨P, rfl⟩ := nerveEquiv.symm.surjective x
      have hv : (nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X)) ≫
          discretePresheavesFunctor X).app (op ⦋0⦌) (nerveEquiv.symm P) =
            functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}
              (discreteSpacesDiagram P.obj) := by
        change (discretePresheavesFunctor X).app (op ⦋0⦌)
          ((nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X))).app (op ⦋0⦌) (nerveVertex P)) = _
        have hmk : (nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X))).app (op ⦋0⦌)
            (nerveVertex P) = nerveVertex P.obj := nerveMap_app_mk₀ _ P
        rw [hmk]
        exact discretePresheavesFunctor_vertex P.obj
      change sheafObjects X spaces.{u} (HomotopyCategory.mk
        ((nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X)) ≫
          discretePresheavesFunctor X).app (op ⦋0⦌) (nerveEquiv.symm P)))
      rw [hv]
      exact (mem_fullSubcategory_obj_zero _ _).1
        ((mem_sheavesOfSpace_vertex (discreteSpacesDiagram P.obj)).2
          ((isSheaf_discreteSpacesDiagram_iff P.obj).2 P.property)))

@[reassoc]
theorem setSheavesInclusion_ι [Small.{u} X] :
    setSheavesInclusion X ≫ (sheavesOfSpace X spaces.{u}).ι =
      nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X)) ≫ discretePresheavesFunctor X :=
  Subcomplex.lift_ι _ _

/-- On vertices, `setSheavesInclusion X` sends a set sheaf `P` to the sheaf with diagram
`discreteSpacesDiagram P.obj`. -/
theorem sheafDiagram_setSheavesInclusion_vertex [Small.{u} X] (P : SetSheaves X) :
    sheafDiagram ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)) =
      discreteSpacesDiagram P.obj := by
  have hv : ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)).val =
      functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u} (discreteSpacesDiagram P.obj) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (setSheavesInclusion_ι (X := X))
      (op ⦋0⦌)) (nerveVertex P)
    refine h.trans ?_
    change (discretePresheavesFunctor X).app (op ⦋0⦌)
      ((nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X))).app (op ⦋0⦌) (nerveVertex P)) = _
    have hmk : (nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X))).app (op ⦋0⦌)
        (nerveVertex P) = nerveVertex P.obj := nerveMap_app_mk₀ _ P
    rw [hmk]
    exact discretePresheavesFunctor_vertex P.obj
  change (functionSpaceVertexEquiv _ _).symm _ = _
  rw [hv, Equiv.symm_apply_apply]

/-- Every set-valued sheaf embeds as a `0`-truncated (discrete) object of `Shv(X)`. -/
theorem isDiscreteObject_setSheavesInclusion_vertex [Small.{u} X] (P : SetSheaves X) :
    IsDiscreteObject ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)) := by
  refine IsTruncatedObject.of_fullSubcategory (C := (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u})
    (P := sheafObjects X spaces.{u}) ?_
  have hv : ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)).val =
      functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u} (discreteSpacesDiagram P.obj) := by
    rw [← sheafDiagram_setSheavesInclusion_vertex P, sheafDiagram, Equiv.apply_symm_apply]
  rw [hv]
  refine isTruncatedObject_functionSpaceVertexEquiv (discreteSpacesDiagram P.obj) fun j ↦ ?_
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective j
  exact (discreteSpacesDiagram_vertex P.obj j).symm ▸ isTruncatedObject_ofKan_discreteKan _

/-- **Factorization through discrete sheaves `N(Shv_Set(X)) ⟶ τ≤0 Shv(X)`.** -/
def setSheavesToTruncated (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    nerve (SetSheaves X) ⟶
      (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
  Subcomplex.lift (setSheavesInclusion X) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨P, rfl⟩ := nerveEquiv.symm.surjective x
    exact isDiscreteObject_setSheavesInclusion_vertex P)

@[reassoc]
theorem setSheavesToTruncated_comp_ι [Small.{u} X] :
    setSheavesToTruncated X ≫
        (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι =
      setSheavesInclusion X :=
  Subcomplex.lift_ι _ _

/-- The induced ordinary functor `Shv_Set(X) ⥤ Disc(Shv(X)) = h(τ≤0 Shv(X))`. -/
def setSheavesToDiscreteObjects (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    SetSheaves X ⥤ discreteObjectsCategory (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  toNerveHomotopyCategory (SetSheaves X) ⋙ mapHomotopyCategory (setSheavesToTruncated X)

/-- On path components at `U`, `setSheavesInclusion X` sends a morphism `α : P ⟶ Q` of set sheaves
to `α.hom.app (op U)`. -/
private theorem discreteSpacesDiagramπ₀Equiv_setSheavesInclusion_map [Small.{u} X]
    {P Q : SetSheaves X} (α : P ⟶ Q) (U : Opens X)
    (c : π₀ (sheafSections ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)) U)) :
    discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q) (op U)
      (mapπ₀ (sheafSectionsMap ((nerve.edgeMk α).map (setSheavesInclusion X)) U) c) =
      α.hom.app (op U)
        (discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) (op U) c) := by
  have hy : sheafValue ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)) U =
      spaces.ofKan (discreteKan (P.obj.obj (op U))) :=
    (congrArg (fun g : nerve (Opens X)ᵒᵖ ⟶ spaces.{u} ↦ g.app (op ⦋0⦌) (posetOpVertex U))
      (sheafDiagram_setSheavesInclusion_vertex P)).trans (discreteSpacesDiagram_vertex P.obj (op U))
  have hz : sheafValue ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex Q)) U =
      spaces.ofKan (discreteKan (Q.obj.obj (op U))) :=
    (congrArg (fun g : nerve (Opens X)ᵒᵖ ⟶ spaces.{u} ↦ g.app (op ⦋0⦌) (posetOpVertex U))
      (sheafDiagram_setSheavesInclusion_vertex Q)).trans (discreteSpacesDiagram_vertex Q.obj (op U))
  have he : (sheafValueMap ((nerve.edgeMk α).map (setSheavesInclusion X)) U).edge =
      (spacesEdgeOfHom (discreteKanFunctor.map (α.hom.app (op U)))).edge := by
    have hcomp : setSheavesInclusion X ≫ (sheavesOfSpace X spaces.{u}).ι ≫
        evalAtVertex (posetOpVertex U) spaces.{u} =
        nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X)) ≫
          discretePresheavesFunctor X ≫ evalAtVertex (posetOpVertex U) spaces.{u} := by
      rw [setSheavesInclusion_ι_assoc]
    change (((sheavesOfSpace X spaces.{u}).ι ≫ evalAtVertex (posetOpVertex U) spaces.{u}).app
        (op ⦋1⦌)) (((setSheavesInclusion X).app (op ⦋1⦌)) (nerve.edgeMk α).edge) = _
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋1⦌)) (nerve.edgeMk α).edge
    refine h1.trans ?_
    have hforget : (nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X))).app (op ⦋1⦌)
        (nerve.edgeMk α).edge = (nerve.edgeMk α.hom).edge :=
      ComposableArrows.ext₁ rfl rfl (by
        change α.hom = 𝟙 _ ≫ α.hom ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id])
    change ((discretePresheavesFunctor X ≫ evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋1⦌))
        ((nerveMap (TopCat.Sheaf.forget (Type u) (TopCat.of X))).app (op ⦋1⦌)
          (nerve.edgeMk α).edge) = _
    rw [hforget]
    exact discretePresheavesFunctor_edge_evalAtVertex α.hom U
  have hcast : ∀ {y z : spaces.{u} _⦋0⦌} {A B : Type u}
      (hy' : y = spaces.ofKan (discreteKan A)) (hz' : z = spaces.ofKan (discreteKan B))
      (φ : A ⟶ B) (e : Edge y z),
      e.edge = (spacesEdgeOfHom (discreteKanFunctor.map φ)).edge →
      ∀ d : π₀ (spaces.vertexEquiv y).obj,
        discretePointEquiv hz' (mapπ₀ (spacesHom e).hom d) = φ (discretePointEquiv hy' d) := by
    intro y z A B hy' hz' φ e hφ d
    subst hy' hz'
    obtain rfl : e = spacesEdgeOfHom (discreteKanFunctor.map φ) := Edge.ext hφ
    change π₀DiscreteKanEquiv B
      (mapπ₀ (spacesHom (spacesEdgeOfHom (discreteKanFunctor.map φ))).hom d) =
      φ (π₀DiscreteKanEquiv A d)
    rw [spacesHom_spacesEdgeOfHom]
    induction d with | _ a
    rfl
  exact hcast hy hz (α.hom.app (op U)) _ he c

/-- Extract a natural transformation of set sheaves from a morphism in `h(Shv(X))` between images of
set sheaves. -/
private def setSheafHomOfEdge [Small.{u} X] {P Q : SetSheaves X}
    (f : Edge ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P))
      ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex Q))) : P ⟶ Q :=
  ObjectProperty.homMk
    { app := fun U ↦ ↾fun a ↦
        discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q) U
          (mapπ₀ (sheafSectionsMap f U.unop)
            ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) U).symm a))
      naturality := fun U V h ↦ by
        apply ConcreteCategory.hom_ext
        intro a
        let F_P := (setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)
        let F_Q := (setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex Q)
        have hres := mapπ₀_sheafSectionsMap_restriction f (leOfHom h.unop)
          ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) U).symm a)
        have hP := discreteSpacesDiagramπ₀Equiv_map (sheafDiagram_setSheavesInclusion_vertex P) h
          ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) U).symm a)
        have hQ := discreteSpacesDiagramπ₀Equiv_map (sheafDiagram_setSheavesInclusion_vertex Q) h
          (mapπ₀ (sheafSectionsMap f U.unop)
            ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) U).symm a))
        rw [Equiv.apply_symm_apply] at hP
        have hle := leOfHom h.unop
        have hEdgeP : (nerve.edgeMk h).map (sheafDiagram F_P) = sheafRestriction F_P hle := by
          obtain rfl : h = (homOfLE hle).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
          rfl
        have hEdgeQ : (nerve.edgeMk h).map (sheafDiagram F_Q) = sheafRestriction F_Q hle := by
          obtain rfl : h = (homOfLE hle).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
          rfl
        have hP' : mapπ₀ (sheafSectionsRestriction F_P hle)
            ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) U).symm a) =
            (discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) V).symm
              (P.obj.map h a) := by
          apply (discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) V).injective
          rw [Equiv.apply_symm_apply]
          rw [hEdgeP] at hP
          exact hP
        have hQ' : discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q) V
            (mapπ₀ (sheafSectionsRestriction F_Q hle)
              (mapπ₀ (sheafSectionsMap f U.unop)
                ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) U).symm a))) =
            Q.obj.map h (discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q) U
              (mapπ₀ (sheafSectionsMap f U.unop)
                ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) U).symm a))) := by
          rw [hEdgeQ] at hQ
          exact hQ
        change discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q) V
          (mapπ₀ (sheafSectionsMap f V.unop)
            ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) V).symm
              (P.obj.map h a))) =
          Q.obj.map h (discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q) U
            (mapπ₀ (sheafSectionsMap f U.unop)
              ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) U).symm a)))
        rw [← hP']
        exact (congrArg (discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q) V)
          hres).trans hQ' }

/-- The presheaf of path components `U ↦ π₀(F(U))` associated to any sheaf of spaces `F`. -/
private def piZeroPresheaf (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (Opens X)ᵒᵖ ⥤ Type u :=
  toNerveHomotopyCategory (Opens X)ᵒᵖ ⋙ mapHomotopyCategory (sheafDiagram F) ⋙ spacesπ₀

private theorem piZeroPresheaf_map (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {U V : (Opens X)ᵒᵖ} (h : U ⟶ V) (c : π₀ (sheafSections F U.unop)) :
    (piZeroPresheaf F).map h c = mapπ₀ (sheafSectionsRestriction F (leOfHom h.unop)) c := by
  have hle := leOfHom h.unop
  obtain rfl : h = (homOfLE hle).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact spacesπ₀_map_homMk (sheafRestriction F hle) c

/-- Auxiliary lemma: `discretePointEquiv` commutes with `eqToHom` between discrete vertices. -/
private theorem discretePointEquiv_spacesπ₀_eqToHom {y z : spaces.{u} _⦋0⦌} {A : Type u}
    (hy : y = spaces.ofKan (discreteKan A)) (hz : z = spaces.ofKan (discreteKan A))
    (d : π₀ (spaces.vertexEquiv y).obj) :
    discretePointEquiv hz
      (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk (hy.trans hz.symm))) d) =
      discretePointEquiv hy d := by
  subst hy hz
  simp only [eqToHom_refl]
  rfl

/-- Auxiliary lemma: `homMk` of `e.ofEq hx hy` is conjugated by `eqToHom`. -/
private theorem homMk_eq_eqToHom_ofEq {C : SSet.{u + 1}} {x y x' y' : C _⦋0⦌}
    (hx : x = x') (hy : y = y') (e : Edge x y) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk (e.ofEq hx hy) ≫
      eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst hx hy
  have h1 : e.ofEq rfl rfl = e := Edge.ext rfl
  rw [h1, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Auxiliary lemma: an isomorphism `x ≅ discreteKan (π₀ x)` for a `0`-truncated space `x`. -/
private theorem exists_iso_discreteKan_piZero {x : spaces.{u} _⦋0⦌} (hx : IsTruncatedObject 0 x) :
    ∃ e : HomotopyCategory.mk x ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan (π₀ (spaces.vertexEquiv x).obj))),
      ∀ c : π₀ (spaces.vertexEquiv x).obj,
        π₀DiscreteKanEquiv (π₀ (spaces.vertexEquiv x).obj) (spacesπ₀.map e.hom c) = c := by
  obtain ⟨W, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  let : W.obj.KanComplex := W.property
  have htrW : IsHomotopyTruncated 0 W.obj := (isTruncatedObject_spaces_iff 0 W.obj).1 hx
  have hcomp : HasSimplicialHomotopyInverse (componentLabel W.obj) :=
    isHomotopyTruncated_zero_iff_componentLabel.1 htrW
  let f : W ⟶ discreteKan (π₀ W.obj) := toDiscreteKan (X := W) id
  have hf_eq : f.hom = componentLabel W.obj := by
    change componentLabel W.obj ≫ (SimplicialObject.const (Type u)).map (𝟙 (π₀ W.obj)) = _
    rw [(SimplicialObject.const (Type u)).map_id, Category.comp_id]
  have hf : IsIso (homMk (spacesEdgeOfHom f)) :=
    isIso_homMk_spacesEdgeOfHom f (hf_eq.symm ▸ hcomp)
  refine ⟨@asIso _ _ _ _ (homMk (spacesEdgeOfHom f)) hf, fun c ↦ ?_⟩
  change π₀DiscreteKanEquiv (π₀ W.obj) (spacesπ₀.map (homMk (spacesEdgeOfHom f)) c) = c
  rw [spacesπ₀_map_homMk (spacesEdgeOfHom f) c, spacesHom_spacesEdgeOfHom]
  exact π₀DiscreteKanEquiv_toDiscreteKan (X := W) id c

/-- Every `0`-truncated (discrete) sheaf of spaces `F` is isomorphic in `Fun(N(Opens Xᵒᵖ), 𝒮)` to
the diagram of discrete spaces of its path-component presheaf `piZeroPresheaf F`. -/
private theorem nonempty_iso_discreteSpacesDiagram_piZeroPresheaf
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (hF : IsDiscreteObject F) :
    Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}
        (sheafDiagram F)) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}
        (discreteSpacesDiagram (piZeroPresheaf F)))) := by
  let a : nerve (Opens X)ᵒᵖ ⟶ spaces.{u} := sheafDiagram F
  let b : nerve (Opens X)ᵒᵖ ⟶ spaces.{u} := discreteSpacesDiagram (piZeroPresheaf F)
  have hb_trunc (j : (nerve (Opens X)ᵒᵖ) _⦋0⦌) : IsTruncatedObject 0 (b.app (op ⦋0⦌) j) := by
    obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective j
    exact (discreteSpacesDiagram_vertex (piZeroPresheaf F) U).symm ▸
      isTruncatedObject_ofKan_discreteKan _
  have ha_iso (U : Opens X) :
      ∃ e : HomotopyCategory.mk (sheafValue F U) ≅
        HomotopyCategory.mk (spaces.ofKan (discreteKan (π₀ (sheafSections F U)))),
        ∀ c : π₀ (sheafSections F U),
          π₀DiscreteKanEquiv (π₀ (sheafSections F U)) (spacesπ₀.map e.hom c) = c :=
    exists_iso_discreteKan_piZero (isTruncatedObject_sheafValue hF U)
  choose eU heU using ha_iso
  let s (j : (nerve (Opens X)ᵒᵖ) _⦋0⦌) :
      HomotopyCategory.mk (a.app (op ⦋0⦌) j) ⟶ HomotopyCategory.mk (b.app (op ⦋0⦌) j) :=
    let U := (nerveEquiv j).unop
    eqToHom (congrArg (fun w ↦ HomotopyCategory.mk (a.app (op ⦋0⦌) w))
      (ComposableArrows.ext₀ rfl : j = posetOpVertex U)) ≫
      (eU U).hom ≫
      eqToHom (congrArg HomotopyCategory.mk
        ((discreteSpacesDiagram_vertex (piZeroPresheaf F) (op U)).symm.trans
          (congrArg (b.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl : posetOpVertex U = j))))
  have hs_iso (j : (nerve (Opens X)ᵒᵖ) _⦋0⦌) : IsIso (s j) := by
    dsimp only [s]
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) inferInstance)
  have hs_eval (W : Opens X) (d : π₀ (sheafSections F W)) :
      discretePointEquiv (discreteSpacesDiagram_vertex (piZeroPresheaf F) (op W))
        (spacesπ₀.map (s (posetOpVertex W)) d) = d := by
    have hsimp : s (posetOpVertex W) =
        (eU W).hom ≫ eqToHom (congrArg HomotopyCategory.mk
          (discreteSpacesDiagram_vertex (piZeroPresheaf F) (op W)).symm) := by
      dsimp only [s]
      exact Category.id_comp _
    rw [hsimp]
    have hcomp := ConcreteCategory.congr_hom (spacesπ₀.map_comp (eU W).hom
      (eqToHom (congrArg HomotopyCategory.mk
        (discreteSpacesDiagram_vertex (piZeroPresheaf F) (op W)).symm))) d
    refine (congrArg (discretePointEquiv _) hcomp).trans ?_
    have h2 := discretePointEquiv_spacesπ₀_eqToHom rfl
      (discreteSpacesDiagram_vertex (piZeroPresheaf F) (op W)) (spacesπ₀.map (eU W).hom d)
    exact h2.trans (heU W d)
  have hs_nat : ∀ ⦃j k : (nerve (Opens X)ᵒᵖ) _⦋0⦌⦄ (e : Edge j k),
      homMk (e.map a) ≫ s k = s j ≫ homMk (e.map b) := by
    intro j k e
    obtain ⟨⟨U⟩, rfl⟩ := nerveEquiv.symm.surjective j
    obtain ⟨⟨V⟩, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    have hbv : b.app (op ⦋0⦌) (posetOpVertex V) =
        spaces.ofKan (discreteKan ((piZeroPresheaf F).obj (op V))) :=
      discreteSpacesDiagram_vertex (piZeroPresheaf F) (op V)
    refine (bijective_spacesπ₀_map hbv).1 (funext fun c ↦ ?_)
    apply (discretePointEquiv hbv).injective
    have hLHS : discretePointEquiv hbv
        (spacesπ₀.map (homMk ((nerve.edgeMk f).map a) ≫ s (posetOpVertex V)) c) =
        mapπ₀ (sheafSectionsRestriction F (leOfHom f.unop)) c := by
      have hcomp := ConcreteCategory.congr_hom
        (spacesπ₀.map_comp (homMk ((nerve.edgeMk f).map a)) (s (posetOpVertex V))) c
      refine (congrArg (discretePointEquiv hbv) hcomp).trans ?_
      have h1 := hs_eval V (spacesπ₀.map (homMk ((nerve.edgeMk f).map a)) c)
      refine h1.trans ?_
      have hle := leOfHom f.unop
      obtain rfl : f = (homOfLE hle).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
      exact spacesπ₀_map_homMk (sheafRestriction F hle) c
    have hRHS : discretePointEquiv hbv
        (spacesπ₀.map (s (posetOpVertex U) ≫ homMk ((nerve.edgeMk f).map b)) c) =
        mapπ₀ (sheafSectionsRestriction F (leOfHom f.unop)) c := by
      have hcomp := ConcreteCategory.congr_hom
        (spacesπ₀.map_comp (s (posetOpVertex U)) (homMk ((nerve.edgeMk f).map b))) c
      refine (congrArg (discretePointEquiv hbv) hcomp).trans ?_
      have h1 := spacesπ₀_map_homMk ((nerve.edgeMk f).map b) (spacesπ₀.map (s (posetOpVertex U)) c)
      refine (congrArg (discretePointEquiv hbv) h1).trans ?_
      have hmap := discreteSpacesDiagramπ₀Equiv_map (F := piZeroPresheaf F) (g := b) rfl f
        (spacesπ₀.map (s (posetOpVertex U)) c)
      refine hmap.trans ((piZeroPresheaf_map F f _).trans ?_)
      exact congrArg (mapπ₀ (sheafSectionsRestriction F (leOfHom f.unop))) (hs_eval U c)
    exact hLHS.trans hRHS.symm
  obtain ⟨η, hη⟩ := exists_edge_functionSpace_of_natural a b hb_trunc s hs_nat
  have hIso : IsIso (homMk η) := by
    refine (PointwiseIsomorphisms.isIso_homMk_iff η).2 fun j ↦ ?_
    have hEq : homMk (η.map (evalAtVertex j spaces.{u})) =
        eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv a j)) ≫
          homMk (functionSpaceEdgeValue η j) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (evalAtVertex_app_functionSpaceVertexEquiv b j).symm) :=
      homMk_eq_eqToHom_ofEq (evalAtVertex_app_functionSpaceVertexEquiv a j)
        (evalAtVertex_app_functionSpaceVertexEquiv b j) (η.map (evalAtVertex j spaces.{u}))
    change IsIso (homMk (η.map (evalAtVertex j spaces.{u})))
    rw [hEq, hη j]
    have := hs_iso j
    have : IsIso (s j ≫ eqToHom (congrArg HomotopyCategory.mk
        (evalAtVertex_app_functionSpaceVertexEquiv b j).symm)) := IsIso.comp_isIso
    exact IsIso.comp_isIso
  exact ⟨@asIso _ _ _ _ (homMk η) hIso⟩

/-- Being a sheaf is invariant under isomorphism in the homotopy category of presheaves. -/
private theorem isSheaf_of_iso {F G : nerve (Opens X)ᵒᵖ ⟶ spaces.{u}}
    (e : HomotopyCategory.mk (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u} F) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u} G))
    (hF : IsSheaf F) : IsSheaf G := by
  intro U S hS
  have hF' := hF U S hS
  let coneF := posetCone (· ∈ S) U ≫ F
  let coneG := posetCone (· ∈ S) U ≫ G
  have hcone : HomotopyCategory.mk (functionSpaceVertexEquiv _ spaces.{u} coneF) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ spaces.{u} coneG) := by
    have he' := (mapHomotopyCategory ((pre (posetCone (· ∈ S) U)).app spaces.{u})).mapIso e
    exact eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _).symm) ≪≫
      he' ≪≫ eqToIso (congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre _ _))
  exact (isLimitDiagram_iff_of_areHomotopic
    ((areHomotopic_iff_functionSpaceIsoClass_eq coneF coneG).2 (Quotient.sound ⟨hcone⟩))).1 hF'

private theorem setSheavesToTruncated_vertex_val [Small.{u} X] (P : SetSheaves X) :
    ((setSheavesToTruncated X).app (op ⦋0⦌) (nerveVertex P)).val =
      (setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P) :=
  rfl

/-- Auxiliary lemma: `setSheavesToDiscreteObjects` is faithful. -/
private theorem setSheavesToDiscreteObjects_faithful [Small.{u} X] :
    (setSheavesToDiscreteObjects X).Faithful := by
  let ι₀ := (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι
  have hcomp_eq : ∀ {P Q : SetSheaves X} (α : P ⟶ Q),
      (mapHomotopyCategory ι₀).map ((setSheavesToDiscreteObjects X).map α) =
        homMk ((nerve.edgeMk α).map (setSheavesInclusion X)) := by
    intro P Q α
    change homMk (((nerve.edgeMk α).map (setSheavesToTruncated X)).map ι₀) = _
    congr 1
  refine ⟨fun {P Q α β} h ↦ ?_⟩
  have h1 := congrArg (mapHomotopyCategory ι₀).map h
  rw [hcomp_eq α, hcomp_eq β] at h1
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext ⟨U⟩
  apply ConcreteCategory.hom_ext
  intro a
  have hπ := mapπ₀_sheafSectionsMap_eq_of_homMk_eq h1 U
  have h2 := congrArg (discreteSpacesDiagramπ₀Equiv
    (sheafDiagram_setSheavesInclusion_vertex Q) (op U))
    (congrFun hπ ((discreteSpacesDiagramπ₀Equiv
      (sheafDiagram_setSheavesInclusion_vertex P) (op U)).symm a))
  have hα := discreteSpacesDiagramπ₀Equiv_setSheavesInclusion_map α U
    ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) (op U)).symm a)
  have hβ := discreteSpacesDiagramπ₀Equiv_setSheavesInclusion_map β U
    ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) (op U)).symm a)
  rw [Equiv.apply_symm_apply] at hα hβ
  exact hα.symm.trans (h2.trans hβ)

/-- Auxiliary lemma: `setSheavesToDiscreteObjects` is full. -/
private theorem setSheavesToDiscreteObjects_full [Small.{u} X] :
    (setSheavesToDiscreteObjects X).Full := by
  let ι₀ := (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι
  let ιShv := (sheavesOfSpace X spaces.{u}).ι
  obtain ⟨ff₀⟩ := (isFullyFaithful_fullSubcategory_ι
    (truncatedObjectProperty 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))).ordinary
  obtain ⟨ffShv⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  have hcomp_eq : ∀ {P Q : SetSheaves X} (α : P ⟶ Q),
      (mapHomotopyCategory ι₀).map ((setSheavesToDiscreteObjects X).map α) =
        homMk ((nerve.edgeMk α).map (setSheavesInclusion X)) := by
    intro P Q α
    change homMk (((nerve.edgeMk α).map (setSheavesToTruncated X)).map ι₀) = _
    congr 1
  refine ⟨fun {P Q} f ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom ((mapHomotopyCategory ι₀).map f)
  let α : P ⟶ Q := setSheafHomOfEdge e
  refine ⟨α, ff₀.map_injective ?_⟩
  rw [hcomp_eq α, ← he]
  apply ffShv.map_injective
  have diag_eq (R : SetSheaves X) :
      functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}
        (sheafDiagram ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex R))) =
        ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex R)).val :=
    Equiv.apply_symm_apply _ _
  let d₁ := (((nerve.edgeMk α).map (setSheavesInclusion X)).map ιShv).ofEq
    (diag_eq P).symm (diag_eq Q).symm
  let d₂ := (e.map ιShv).ofEq (diag_eq P).symm (diag_eq Q).symm
  have hd : homMk d₁ = homMk d₂ := by
    refine homMk_eq_of_functionSpaceEdgeValue (fun j ↦ ?_) fun j ↦ ?_
    · obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective j
      have hEq : (sheafDiagram ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex Q))).app
          (op ⦋0⦌) (nerveVertex U) = spaces.ofKan (discreteKan (Q.obj.obj U)) := by
        rw [sheafDiagram_setSheavesInclusion_vertex Q]
        exact discreteSpacesDiagram_vertex Q.obj U
      exact hEq ▸ isTruncatedObject_ofKan_discreteKan _
    · obtain ⟨⟨U⟩, rfl⟩ := nerveEquiv.symm.surjective j
      have hEq : (sheafDiagram ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex Q))).app
          (op ⦋0⦌) (posetOpVertex U) = spaces.ofKan (discreteKan (Q.obj.obj (op U))) := by
        rw [sheafDiagram_setSheavesInclusion_vertex Q]
        exact discreteSpacesDiagram_vertex Q.obj (op U)
      refine (bijective_spacesπ₀_map hEq).1 (funext fun c ↦ ?_)
      have hv1 : functionSpaceEdgeValue d₁ (posetOpVertex U) =
          sheafValueMap ((nerve.edgeMk α).map (setSheavesInclusion X)) U := Edge.ext rfl
      have hv2 : functionSpaceEdgeValue d₂ (posetOpVertex U) = sheafValueMap e U := Edge.ext rfl
      change spacesπ₀.map (homMk (functionSpaceEdgeValue d₁ (posetOpVertex U))) c =
        spacesπ₀.map (homMk (functionSpaceEdgeValue d₂ (posetOpVertex U))) c
      rw [hv1, hv2]
      refine (spacesπ₀_map_homMk _ c).trans (Eq.trans ?_ (spacesπ₀_map_homMk _ c).symm)
      apply (discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q) (op U)).injective
      refine (discreteSpacesDiagramπ₀Equiv_setSheavesInclusion_map α U c).trans ?_
      exact congrArg (fun d ↦ discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex Q)
        (op U) (mapπ₀ (sheafSectionsMap e U) d))
        ((discreteSpacesDiagramπ₀Equiv (sheafDiagram_setSheavesInclusion_vertex P) (op U)).symm_apply_apply c)
  have key {x y x' y' : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) _⦋0⦌}
      (hx : x = x') (hy : y = y') {e₁ e₂ : Edge x y}
      (h : homMk (e₁.ofEq hx hy) = homMk (e₂.ofEq hx hy)) : homMk e₁ = homMk e₂ := by
    subst hx hy; exact h
  exact key (diag_eq P).symm (diag_eq Q).symm hd

/-- Auxiliary lemma: `setSheavesToDiscreteObjects` is essentially surjective. -/
private theorem setSheavesToDiscreteObjects_essSurj [Small.{u} X] :
    (setSheavesToDiscreteObjects X).EssSurj := by
  obtain ⟨ff₀⟩ := (isFullyFaithful_fullSubcategory_ι
    (truncatedObjectProperty 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}))).ordinary
  obtain ⟨ffShv⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  refine ⟨fun F ↦ ?_⟩
  induction F using HomotopyCategory.rec with
  | mk F =>
    have hF : IsDiscreteObject F.val := (mem_fullSubcategory_obj_zero _ _).1 F.prop
    obtain ⟨isoPre⟩ := nonempty_iso_discreteSpacesDiagram_piZeroPresheaf F.val hF
    have hSheafDiag : IsSheaf (discreteSpacesDiagram (piZeroPresheaf F.val)) :=
      isSheaf_of_iso isoPre (isSheaf_sheafDiagram F.val)
    have hSetSheaf : TopCat.Presheaf.IsSheaf (X := TopCat.of X) (piZeroPresheaf F.val) :=
      (isSheaf_discreteSpacesDiagram_iff _).1 hSheafDiag
    let P : SetSheaves X := ⟨piZeroPresheaf F.val, hSetSheaf⟩
    have hvalEq : ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)).val =
        functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u}
          (discreteSpacesDiagram (piZeroPresheaf F.val)) := by
      rw [← sheafDiagram_setSheavesInclusion_vertex P, sheafDiagram, Equiv.apply_symm_apply]
    have hFval : functionSpaceVertexEquiv (nerve (Opens X)ᵒᵖ) spaces.{u} (sheafDiagram F.val) =
        F.val.val := Equiv.apply_symm_apply _ _
    have hShvIso :
        HomotopyCategory.mk ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)) ≅
          HomotopyCategory.mk F.val :=
      ffShv.preimageIso (eqToIso (congrArg HomotopyCategory.mk hvalEq) ≪≫ isoPre.symm ≪≫
        eqToIso (congrArg HomotopyCategory.mk hFval))
    exact ⟨P, ⟨ff₀.preimageIso hShvIso⟩⟩

/-- **HTT Warning 6.5.4.1 & Notation 5.5.6.2 (ordinary equivalence).** For any `u`-small topological
space `X : Type (u + 1)`, the canonical functor `Shv_Set(X) ⥤ Disc(Shv(X)) = h(τ≤0 Shv(X))` is an
equivalence of ordinary categories. -/
theorem isEquivalence_setSheavesToDiscreteObjects [Small.{u} X] :
    (setSheavesToDiscreteObjects X).IsEquivalence :=
  { faithful := setSheavesToDiscreteObjects_faithful
    full := setSheavesToDiscreteObjects_full
    essSurj := setSheavesToDiscreteObjects_essSurj }

/-- **HTT Warning 6.5.4.1 & Notation 5.5.6.2 (explicit equivalence `Shv_Set(X) ≌ h(τ≤0 Shv(X))`).** -/
def setSheavesEquivalenceDiscreteObjects [Small.{u} X] :
    SetSheaves X ≌ discreteObjectsCategory (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
  have := isEquivalence_setSheavesToDiscreteObjects (X := X)
  (setSheavesToDiscreteObjects X).asEquivalence

/-- **HTT Warning 6.5.4.1 & Notation 5.5.6.2 (`N(Shv_Set(X)) ≃ τ≤0 Shv(X)`).**
The canonical embedding `setSheavesToTruncated X` from the nerve of set-valued sheaves on `X` to
the `∞`-category `τ≤0 Shv(X)` of `0`-truncated (discrete) space-valued sheaves is a categorical
equivalence. -/
theorem isCategoricalEquivalence_setSheavesToTruncated [Small.{u} X] :
    SimplicialMap.IsCategoricalEquivalence (setSheavesToTruncated X) := by
  let T : SSet.{u + 1} := truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  have hunit : SimplicialMap.IsCategoricalEquivalence (nerveAdjunction.unit.app T) :=
    isCategoricalEquivalence_truncatedObjects_zero_nerveUnit
      (sheavesOfSpace X spaces.{u} : SSet.{u + 1})
  have hUnitN : IsIso (nerveAdjunction.unit.app (nerve (SetSheaves X))) :=
    (isNCategory_one_nerve (SetSheaves X)).isIso_nerveAdjunction_unit
  have hEquivComp :
      (toNerveHomotopyCategory (SetSheaves X) ⋙
        mapHomotopyCategory (setSheavesToTruncated X)).IsEquivalence :=
    isEquivalence_setSheavesToDiscreteObjects
  have hEquivHo : (mapHomotopyCategory (setSheavesToTruncated X)).IsEquivalence :=
    Functor.isEquivalence_of_comp_left (toNerveHomotopyCategory (SetSheaves X))
      (mapHomotopyCategory (setSheavesToTruncated X))
  have hnat : setSheavesToTruncated X ≫ nerveAdjunction.unit.app T =
      nerveAdjunction.unit.app (nerve (SetSheaves X)) ≫
        nerveMap (mapHomotopyCategory (setSheavesToTruncated X)) :=
    nerveAdjunction.unit.naturality (setSheavesToTruncated X)
  have hcomp : SimplicialMap.IsCategoricalEquivalence
      (setSheavesToTruncated X ≫ nerveAdjunction.unit.app T) := by
    rw [hnat]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
      (isCategoricalEquivalence_nerveMap (mapHomotopyCategory (setSheavesToTruncated X)))
  exact hunit.of_postcomp hcomp

/-- **Fully faithful embedding of set-valued sheaves into space-valued sheaves.** -/
theorem isFullyFaithful_setSheavesInclusion [Small.{u} X] :
    SimplicialMap.IsFullyFaithful (setSheavesInclusion X) := by
  rw [← setSheavesToTruncated_comp_ι]
  have h1 : SimplicialMap.IsFullyFaithful (setSheavesToTruncated X) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (isCategoricalEquivalence_setSheavesToTruncated (X := X))).1
  have h2 : SimplicialMap.IsFullyFaithful
      (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι :=
    isFullyFaithful_fullSubcategory_ι _
  exact SimplicialMap.IsFullyFaithful.comp h1 h2

/-- The essential image of `N(Shv_Set(X)) ⟶ Shv(X)` consists precisely of the discrete
(`0`-truncated) sheaves of spaces. -/
theorem mem_essImage_setSheavesInclusion_iff [Small.{u} X]
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (mapHomotopyCategory (setSheavesInclusion X)).essImage (HomotopyCategory.mk F) ↔
      IsDiscreteObject F := by
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    induction x using HomotopyCategory.rec with
    | mk x =>
      obtain ⟨P, rfl⟩ := nerveEquiv.symm.surjective x
      have e' : HomotopyCategory.mk ((setSheavesInclusion X).app (op ⦋0⦌) (nerveVertex P)) ≅
          HomotopyCategory.mk F := e
      exact (isTruncatedObject_iff_of_iso e' 0).1 (isDiscreteObject_setSheavesInclusion_vertex P)
  · intro hF
    let F₀ : (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨F, (mem_fullSubcategory_obj_zero _ _).2 hF⟩
    have : (setSheavesToDiscreteObjects X).IsEquivalence :=
      isEquivalence_setSheavesToDiscreteObjects
    obtain ⟨P, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (setSheavesToDiscreteObjects X)
      (HomotopyCategory.mk F₀)
    refine ⟨HomotopyCategory.mk (nerveVertex P), ⟨?_⟩⟩
    exact (mapHomotopyCategory
      (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι).mapIso e

end SmallEquivalence

/-! ### Part 2: Non-`0`-truncated classifying spaces and skyscraper sheaves of spaces -/

section ClassifyingSpace

/-- The nerve of a one-object groupoid `SingleObj G` is a Kan complex. -/
theorem kanComplex_nerve_singleObj (G : Type u) [Group G] :
    (nerve (SingleObj G)).KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid (nerve (SingleObj G))).2 ⟨inferInstance, ?_⟩
  refine ⟨fun {x y} f ↦ ?_⟩
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
      obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
      have : IsIso g :=
        { out := ⟨(g : G)⁻¹, by change (g : G)⁻¹ * (g : G) = 1; exact inv_mul_cancel _,
            by change (g : G) * (g : G)⁻¹ = 1; exact mul_inv_cancel _⟩ }
      have hinv : homMk (nerve.edgeMk (inv g)) ≫ homMk (nerve.edgeMk g) = 𝟙 _ := by
        rw [HomotopyCategory.homMk_comp_homMk
          ((nerve.nonempty_compStruct_iff (inv g) g (inv g ≫ g)).2 rfl).some,
          IsIso.inv_hom_id, nerve.edgeMk_id]
        exact HomotopyCategory.homMk_id (X := nerve (SingleObj G)) (nerveEquiv.symm b)
      have hhom : homMk (nerve.edgeMk g) ≫ homMk (nerve.edgeMk (inv g)) = 𝟙 _ := by
        rw [HomotopyCategory.homMk_comp_homMk
          ((nerve.nonempty_compStruct_iff g (inv g) (g ≫ inv g)).2 rfl).some,
          IsIso.hom_inv_id, nerve.edgeMk_id]
        exact HomotopyCategory.homMk_id (X := nerve (SingleObj G)) (nerveEquiv.symm a)
      exact ⟨⟨homMk (nerve.edgeMk (inv g)), hhom, hinv⟩⟩

/-- **Classifying space `B(G)`** of a group `G : Type u`, realized as the Kan complex
`nerve (SingleObj G)`. -/
@[expose] def classifyingSpace (G : Type u) [Group G] : KanCat.{u} :=
  letI : (nerve (SingleObj G)).KanComplex := kanComplex_nerve_singleObj G
  KanCat.of (nerve (SingleObj G))

private theorem singleObj_eq_id_comp_id {G : Type u} [Group G]
    {a : SingleObj G} (x y : a ⟶ a) (h : x = y) :
    x = eqToHom rfl ≫ y ≫ eqToHom rfl := by
  simp [h]

/-- The boundary `∂Δ[2] ⟶ nerve (SingleObj G)` with faces `(1, g, 1)`. -/
private def nonTrivialBoundary (G : Type u) [Group G] (g : G) :
    (∂Δ[2] : SSet.{u}) ⟶ nerve (SingleObj G) where
  app n := ↾fun s ↦
    let f := (stdSimplex.objEquiv s.val).toOrderHom
    { obj := fun _ ↦ SingleObj.star G
      map := fun {i j} _ ↦
        if f i = 0 ∧ f j = 2 then (g : SingleObj.star G ⟶ SingleObj.star G) else 𝟙 _
      map_id := fun i ↦ by
        have h : ¬ (f i = 0 ∧ f i = 2) := fun ⟨h0, h2⟩ ↦ by
          have : (0 : Fin 3) = 2 := h0.symm.trans h2
          exact absurd this (by decide)
        simp [h]
      map_comp := fun {i j k} hij hjk ↦ by
        obtain ⟨m, hm⟩ := (SSet.mem_boundary_iff_notMem_range s.val).1 s.prop
        have hmono₁ : f i ≤ f j := f.monotone (leOfHom hij)
        have hmono₂ : f j ≤ f k := f.monotone (leOfHom hjk)
        by_cases hik : f i = 0 ∧ f k = 2
        · rcases hik with ⟨hi, hk⟩
          have hj_ne_one : f j ≠ 1 := by
            intro hj
            fin_cases m
            · exact hm ⟨i, hi⟩
            · exact hm ⟨j, hj⟩
            · exact hm ⟨k, hk⟩
          have hj_lt : (f j).val < 3 := (f j).isLt
          have hj_ne : (f j).val ≠ 1 := fun h ↦ hj_ne_one (Fin.ext h)
          have hj_cases : f j = 0 ∨ f j = 2 := by
            rcases (by omega : (f j).val = 0 ∨ (f j).val = 2) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hj_cases with hj | hj
          · simp [hi, hj, hk]
          · simp [hi, hj, hk]
        · have h1 : ¬ (f i = 0 ∧ f j = 2) := fun ⟨hi, hj⟩ ↦
            hik ⟨hi, le_antisymm (Fin.le_last _) (hj ▸ hmono₂)⟩
          have h2 : ¬ (f j = 0 ∧ f k = 2) := fun ⟨hj, hk⟩ ↦
            hik ⟨le_antisymm (hj ▸ hmono₁) (Fin.zero_le _), hk⟩
          simp [hik, h1, h2] }
  naturality m n α := by
    apply ConcreteCategory.hom_ext
    intro s
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ singleObj_eq_id_comp_id _ _ rfl

/-- For any nontrivial group `G : Type u`, the classifying space `B(G) = nerve (SingleObj G)` is
**not** `0`-truncated (`π₁(B(G)) ≅ G ≠ 1`). -/
theorem not_isHomotopyTruncated_zero_classifyingSpace (G : Type u) [Group G] [Nontrivial G] :
    ¬ IsHomotopyTruncated 0 (classifyingSpace G).obj := by
  intro htr
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let : (nerve (SingleObj G)).KanComplex := kanComplex_nerve_singleObj G
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : Fibration (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G))) :=
    (isFibrant_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G)))
      stdSimplex.isTerminalObj₀).1 inferInstance
  have hlift : HasLiftingProperty (boundary 2).ι
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G))) :=
    hasLiftingProperty_boundary_of_fibration_of_isHomotopyTruncated
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G))) htr
      (isHomotopyTruncated_stdSimplex_zero 0) 2 (by omega)
  let sq : CommSq (nonTrivialBoundary G g) (boundary 2).ι
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj G)))
      (stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u})) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let h : (Δ[2] : SSet.{u}) ⟶ nerve (SingleObj G) := sq.lift
  have hfac : (boundary 2).ι ≫ h = nonTrivialBoundary G g := sq.fac_left
  let σ : ComposableArrows (SingleObj G) 2 :=
    h.app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hmem (k : Fin 3) : stdSimplex.objEquiv.symm (SimplexCategory.δ k) ∈
      (boundary 2 : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
    rw [SSet.mem_boundary_iff_notMem_range]
    refine ⟨k, ?_⟩
    rintro ⟨i, hi⟩
    exact Fin.succAbove_ne k i hi
  have hface (k : Fin 3) :
      (nerve (SingleObj G)).map (SimplexCategory.δ k).op σ =
        (nonTrivialBoundary G g).app (op ⦋1⦌)
          ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ k), hmem k⟩ := by
    have h1 := ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ k).op)
      (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋1⦌))
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ k), hmem k⟩
    have harg : (Δ[2] : SSet.{u}).map (SimplexCategory.δ k).op (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) =
        ((boundary 2).ι.app (op ⦋1⦌)) ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ k), hmem k⟩ := by
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      ext i
      rfl
    exact h1.symm.trans ((congrArg (h.app (op ⦋1⦌)) harg).trans h2)
  have h01 : σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = (1 : G) := by
    have h2 := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦
      c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hface 2)
    refine h2.trans ?_
    change (if (SimplexCategory.δ (2 : Fin 3)).toOrderHom 0 = 0 ∧
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 2 then g else 1) = 1
    have hne : (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 ≠ 2 := by decide
    simp [hne]
  have h12 : σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = (1 : G) := by
    have h0 := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦
      c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hface 0)
    refine h0.trans ?_
    change (if (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = 0 ∧
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1 = 2 then g else 1) = 1
    have hne : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 ≠ 0 := by decide
    simp [hne]
  have h02 : σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) = g := by
    have h1 := congrArg (fun c : ComposableArrows (SingleObj G) 1 ↦
      c.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hface 1)
    refine h1.trans ?_
    change (if (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0 ∧
        (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 then g else 1) = g
    have h0 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0 := by decide
    have h2 : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 := by decide
    simp [h0, h2]
  have hcomp : σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
      σ.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
        σ.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) :=
    σ.map_comp _ _
  rw [h02, h01, h12] at hcomp
  exact hg (hcomp.trans (mul_one 1))

/-- Concrete universe-polymorphic group `ℤ/2` (multiplicatively). -/
abbrev ZMod2Group : Type u := ULift.{u} (Multiplicative (ZMod 2))

/-- The concrete classifying space `B(ℤ/2)` in `KanCat.{u}`. -/
abbrev classifyingSpaceZMod2 : KanCat.{u} := classifyingSpace ZMod2Group.{u}

/-- `B(ℤ/2)` is not `0`-truncated. -/
theorem not_isHomotopyTruncated_zero_classifyingSpaceZMod2 :
    ¬ IsHomotopyTruncated 0 classifyingSpaceZMod2.{u}.obj :=
  not_isHomotopyTruncated_zero_classifyingSpace ZMod2Group.{u}

end ClassifyingSpace

section SkyscraperSpaces

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- Object function for `propKanFunctor`: `K` at `True`, `onePointSpace` at `False`. -/
private def propKanObj (K : KanCat.{u}) (p : Prop) : KanCat.{u} :=
  @ite _ p (Classical.propDecidable p) K onePointSpace.{u}

private theorem propKanObj_of_true (K : KanCat.{u}) {p : Prop} (hp : p) :
    propKanObj K p = K := by
  unfold propKanObj
  exact ite_eq_left hp

private theorem propKanObj_of_false (K : KanCat.{u}) {p : Prop} (hp : ¬ p) :
    propKanObj K p = onePointSpace.{u} := by
  unfold propKanObj
  exact ite_eq_right hp

/-- The unique map from a Kan complex to `onePointSpace`. -/
private def toOnePointKan (A : KanCat.{u}) : A ⟶ onePointSpace.{u} :=
  ObjectProperty.homMk
    { app := fun _ ↦ ↾fun _ ↦ PUnit.unit
      naturality := fun _ _ _ ↦ rfl }

private theorem toOnePointKan_ext {A : KanCat.{u}} (f g : A ⟶ onePointSpace.{u}) : f = g := by
  apply ObjectProperty.hom_ext
  apply SSet.hom_ext
  intro _
  apply ConcreteCategory.hom_ext
  intro _
  rfl

/-- Morphism function for `propKanFunctor`. -/
private def propKanMap (K : KanCat.{u}) {p q : Prop} (h : q → p) :
    propKanObj K p ⟶ propKanObj K q :=
  @dite _ q (Classical.propDecidable q)
    (fun hq ↦ eqToHom (propKanObj_of_true K (h hq)) ≫ eqToHom (propKanObj_of_true K hq).symm)
    (fun hq ↦ toOnePointKan (propKanObj K p) ≫ eqToHom (propKanObj_of_false K hq).symm)

/-- The functor on `(ULift Prop)ᵒᵖ` sending `True` to a Kan complex `K` and `False` to
`onePointSpace`. -/
private def propKanFunctor (K : KanCat.{u}) : (ULift.{u + 1} Prop)ᵒᵖ ⥤ KanCat.{u} where
  obj p := propKanObj K p.unop.down
  map {p q} f := propKanMap K (leOfHom f.unop)
  map_id p := by
    unfold propKanMap
    by_cases hp : p.unop.down
    · rw [dite_eq_left hp]
      simp
    · rw [dite_eq_right hp]
      have hEq := propKanObj_of_false K hp
      rw [← cancel_mono (eqToHom hEq)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.id_comp]
      exact toOnePointKan_ext _ _
  map_comp {p q r} f g := by
    unfold propKanMap
    by_cases hr : r.unop.down
    · have hq : q.unop.down := leOfHom g.unop hr
      rw [dite_eq_left hr, dite_eq_left hq, dite_eq_left hr]
      simp
    · rw [dite_eq_right hr]
      have hEq := propKanObj_of_false K hr
      rw [← cancel_mono (eqToHom hEq)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact toOnePointKan_ext _ _

/-- The diagram `nerve (ULift Prop)ᵒᵖ ⟶ spaces.{u}` of `propKanFunctor K`. -/
private def propKanDiagram (K : KanCat.{u}) :
    nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ spaces.{u} :=
  ({ app := fun _ ↦ ↾fun c ↦ (c ⋙ propKanFunctor K : ComposableArrows KanCat.{u} _)
     naturality := fun _ _ _ ↦ rfl } : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ nerve KanCat.{u}) ≫
    ordinaryToSimplicialNerve KanCat.{u}

/-- The diagram of the skyscraper presheaf of spaces at `x : X` with stalk `K : KanCat.{u}`. -/
def skyscraperSpaceDiagram (x : X) (K : KanCat.{u}) :
    nerve (Opens X)ᵒᵖ ⟶ spaces.{u} :=
  nerveMap (memOrderHom x).monotone.functor.op ≫ propKanDiagram K

/-- The value of `skyscraperSpaceDiagram x K` on an open `V` containing `x` is `K`. -/
theorem skyscraperSpaceDiagram_vertex_of_mem (x : X) (K : KanCat.{u}) {V : Opens X} (hx : x ∈ V) :
    (skyscraperSpaceDiagram x K).app (op ⦋0⦌) (posetOpVertex V) = spaces.ofKan K := by
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  exact propKanObj_of_true K hx

/-- The value of `skyscraperSpaceDiagram x K` on an open `V` not containing `x` is
`onePointSpace`. -/
theorem skyscraperSpaceDiagram_vertex_of_notMem (x : X) (K : KanCat.{u}) {V : Opens X}
    (hx : x ∉ V) :
    (skyscraperSpaceDiagram x K).app (op ⦋0⦌) (posetOpVertex V) =
      spaces.ofKan onePointSpace.{u} := by
  apply spaces.vertexEquiv.injective
  rw [spaces.vertexEquiv_ofKan]
  exact propKanObj_of_false K hx

/-- **The skyscraper presheaf of spaces is a sheaf** for any topological space `X`, any point
`x : X`, and any Kan complex `K : KanCat.{u}`. -/
theorem isSheaf_skyscraperSpaceDiagram (x : X) (K : KanCat.{u}) :
    IsSheaf (skyscraperSpaceDiagram x K) := by
  intro U S hS
  by_cases hx : x ∈ U
  · exact isLimitDiagram_posetCone_of_monotone (memOrderHom x) (propKanDiagram K)
      (fun b _ ↦ by
        obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
        exact ⟨V, hS.2.1 V hV, hV, fun _ ↦ hxV⟩)
      (fun b _ V₁ _ V₂ _ h₁ _ hb₁ hb₂ ↦
        ⟨V₁ ⊓ V₂, inf_le_left, inf_le_right, hS.1 inf_le_left h₁, fun h ↦ ⟨hb₁ h, hb₂ h⟩⟩)
  · refine isLimitDiagram_posetCone_of_isFinal _ _ fun V hV ↦ ?_
    rw [skyscraperSpaceDiagram_vertex_of_notMem x K fun hxV ↦ hx (hV hxV)]
    exact isFinal_onePointSpace

/-- **The skyscraper sheaf of spaces** at `x : X` with stalk `K : KanCat.{u}` as an object of
`Shv(X)`. -/
def skyscraperSpaceSheaf (x : X) (K : KanCat.{u}) :
    (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  sheafOfDiagram (skyscraperSpaceDiagram x K) (isSheaf_skyscraperSpaceDiagram x K)

/-- The value of `skyscraperSpaceSheaf x K` on an open `V` containing `x` is `K`. -/
theorem sheafValue_skyscraperSpaceSheaf_of_mem (x : X) (K : KanCat.{u}) {V : Opens X}
    (hx : x ∈ V) :
    sheafValue (skyscraperSpaceSheaf x K) V = spaces.ofKan K := by
  rw [sheafValue, skyscraperSpaceSheaf, sheafDiagram_sheafOfDiagram]
  exact skyscraperSpaceDiagram_vertex_of_mem x K hx

/-- The global sections of `skyscraperSpaceSheaf x K` are `K`. -/
theorem sheafValue_skyscraperSpaceSheaf_top (x : X) (K : KanCat.{u}) :
    sheafValue (skyscraperSpaceSheaf x K) ⊤ = spaces.ofKan K :=
  sheafValue_skyscraperSpaceSheaf_of_mem x K trivial

/-- If `K` is not `0`-truncated, then `skyscraperSpaceSheaf x K` is not `0`-truncated in `Shv(X)`. -/
theorem not_isTruncatedObject_zero_skyscraperSpaceSheaf (x : X) (K : KanCat.{u})
    (hK : ¬ IsHomotopyTruncated 0 K.obj) :
    ¬ IsDiscreteObject (skyscraperSpaceSheaf x K) := by
  intro htr
  have htop : IsTruncatedObject 0 (sheafValue (skyscraperSpaceSheaf x K) ⊤) :=
    isTruncatedObject_sheafValue htr ⊤
  rw [sheafValue_skyscraperSpaceSheaf_top] at htop
  let : K.obj.KanComplex := K.property
  exact hK ((isTruncatedObject_spaces_iff 0 K.obj).1 htop)

end SkyscraperSpaces

/-! ### Part 3: Strict separation for nonempty spaces (HTT Warning 6.5.4.1) -/

section NonemptySeparation

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- **HTT Warning 6.5.4.1 (non-discrete sheaf witness).** On every nonempty topological space `X`,
`Shv(X)` contains a sheaf of spaces (explicitly the skyscraper sheaf with stalk `B(ℤ/2)`) which is
not `0`-truncated. -/
theorem exists_not_isDiscreteObject_sheavesOfSpace [Nonempty X] :
    ∃ F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌, ¬ IsDiscreteObject F := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨skyscraperSpaceSheaf x classifyingSpaceZMod2.{u},
    not_isTruncatedObject_zero_skyscraperSpaceSheaf x classifyingSpaceZMod2.{u}
      not_isHomotopyTruncated_zero_classifyingSpaceZMod2⟩

/-- On every nonempty space `X`, the inclusion `τ≤0 Shv(X) ↪ Shv(X)` is not essentially surjective. -/
theorem not_essSurj_truncatedObjects_zero_ι [Nonempty X] :
    ¬ (mapHomotopyCategory
      (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι).EssSurj := by
  intro hES
  obtain ⟨F, hF⟩ := exists_not_isDiscreteObject_sheavesOfSpace (X := X)
  obtain ⟨G, ⟨e⟩⟩ := hES.mem_essImage (HomotopyCategory.mk F)
  induction G using HomotopyCategory.rec with
  | mk G =>
    have hG : IsDiscreteObject G.val := (mem_fullSubcategory_obj_zero _ _).1 G.prop
    exact hF ((isTruncatedObject_iff_of_iso e 0).1 hG)

/-- On every nonempty space `X`, the inclusion `τ≤0 Shv(X) ↪ Shv(X)` is not a categorical
equivalence. -/
theorem not_isCategoricalEquivalence_truncatedObjects_zero_ι [Nonempty X] :
    ¬ SimplicialMap.IsCategoricalEquivalence
      (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι := fun h ↦
  not_essSurj_truncatedObjects_zero_ι (X := X) h.isEquivalence_mapHomotopyCategory.essSurj

/-- On every nonempty small space `X`, the canonical embedding `N(Shv_Set(X)) ⟶ Shv(X)` is not a
categorical equivalence. -/
theorem not_isCategoricalEquivalence_setSheavesInclusion [Small.{u} X] [Nonempty X] :
    ¬ SimplicialMap.IsCategoricalEquivalence (setSheavesInclusion X) := fun h ↦ by
  rw [← setSheavesToTruncated_comp_ι] at h
  exact not_isCategoricalEquivalence_truncatedObjects_zero_ι (X := X)
    ((isCategoricalEquivalence_setSheavesToTruncated (X := X)).of_precomp h)

/-- **HTT Warning 6.5.4.1 (no equivalence to any ordinary category).** On every nonempty topological
space `X`, `Shv(X)` is not categorically equivalent to `nerve 𝒞` for any ordinary category `𝒞`. -/
theorem not_exists_categoricalEquivalence_to_nerve [Nonempty X]
    (𝒞 : Type (u + 1)) [SmallCategory 𝒞] :
    ¬ ∃ e : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ nerve 𝒞,
      SimplicialMap.IsCategoricalEquivalence e := by
  rintro ⟨e, he⟩
  obtain ⟨F, hF⟩ := exists_not_isDiscreteObject_sheavesOfSpace (X := X)
  have htr : IsDiscreteObject (e.app (op ⦋0⦌) F) := isDiscreteObject_nerve 𝒞 _
  exact hF ((isTruncatedObject_iff_of_categoricalEquivalence he.categoricalEquivalences F).1 htr)

/-- Symmetric form: on every nonempty topological space `X`, there is no categorical equivalence
`nerve 𝒞 ⟶ Shv(X)` for any ordinary category `𝒞`. -/
theorem not_exists_categoricalEquivalence_from_nerve [Nonempty X]
    (𝒞 : Type (u + 1)) [SmallCategory 𝒞] :
    ¬ ∃ e : nerve 𝒞 ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      SimplicialMap.IsCategoricalEquivalence e := by
  rintro ⟨e, he⟩
  obtain ⟨F, hF⟩ := exists_not_isDiscreteObject_sheavesOfSpace (X := X)
  have hES := he.isEquivalence_mapHomotopyCategory.essSurj
  obtain ⟨x, ⟨iso⟩⟩ := hES.mem_essImage (HomotopyCategory.mk F)
  induction x using HomotopyCategory.rec with
  | mk x =>
    have hx : IsDiscreteObject (e.app (op ⦋0⦌) x) :=
      (isTruncatedObject_iff_of_categoricalEquivalence he.categoricalEquivalences x).2
        (isDiscreteObject_nerve 𝒞 x)
    have iso' : HomotopyCategory.mk (e.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk F := iso
    exact hF ((isTruncatedObject_iff_of_iso iso' 0).1 hx)

/-- In particular, for every nonempty topological space `X`, `Shv(X)` is not categorically
equivalent to `N(Shv_Set(X))` in either direction. -/
theorem not_exists_categoricalEquivalence_setSheaves [Nonempty X] :
    (¬ ∃ e : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ nerve (SetSheaves X),
      SimplicialMap.IsCategoricalEquivalence e) ∧
    (¬ ∃ e : nerve (SetSheaves X) ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}),
      SimplicialMap.IsCategoricalEquivalence e) :=
  ⟨not_exists_categoricalEquivalence_to_nerve (SetSheaves X),
   not_exists_categoricalEquivalence_from_nerve (SetSheaves X)⟩

end NonemptySeparation

/-! ### Part 4: Empty-space positive boundary contrast and sharp dichotomy -/

section EmptySpaceContrast

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- On an empty topological space `X`, every sheaf of spaces is final in `Shv(X)`. -/
theorem isFinal_sheavesOfSpace_of_isEmpty [IsEmpty X]
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsFinal (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) F := by
  refine (isFinal_sheavesOfSpace_iff ⟨spaces.ofKan onePointSpace.{u}, isFinal_onePointSpace⟩ F).2
    fun U ↦ ?_
  have hU : U = ⊥ := Opens.ext (Set.eq_empty_of_isEmpty (U : Set X))
  rw [hU, sheafEvaluation_app_vertex]
  exact (isSheaf_sheafDiagram F).isFinal_bot

/-- On an empty topological space `X`, every sheaf of spaces is `0`-truncated (discrete). -/
theorem isDiscreteObject_sheavesOfSpace_of_isEmpty [IsEmpty X]
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsDiscreteObject F :=
  ((isTruncatedObject_neg_two_iff_isFinal F).2 (isFinal_sheavesOfSpace_of_isEmpty F)).mono
    (by decide)

/-- On an empty topological space `X`, `τ≤0 Shv(X) = ⊤`. -/
theorem truncatedObjects_zero_sheavesOfSpace_eq_top_of_isEmpty [IsEmpty X] :
    truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) = ⊤ := by
  refine le_antisymm le_top fun n s _ ↦ ?_
  exact (mem_fullSubcategory_obj _ _).2 fun i ↦ isDiscreteObject_sheavesOfSpace_of_isEmpty _

/-- On an empty topological space `X`, the inclusion `τ≤0 Shv(X) ↪ Shv(X)` is an isomorphism, hence
a categorical equivalence. -/
theorem isCategoricalEquivalence_truncatedObjects_zero_ι_of_isEmpty [IsEmpty X] :
    SimplicialMap.IsCategoricalEquivalence
      (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι := by
  have htop := truncatedObjects_zero_sheavesOfSpace_eq_top_of_isEmpty (X := X)
  let invMap : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶
      (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) : SSet.{u + 1}) :=
    { app := fun n ↦ ↾fun s ↦ ⟨s, by rw [htop]; trivial⟩
      naturality := fun _ _ _ ↦ rfl }
  have hIso : IsIso (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι :=
    ⟨invMap, by ext n s; rfl, by ext n s; rfl⟩
  exact SimplicialMap.IsCategoricalEquivalence.of_isIso _

/-- On an empty topological space `X`, the canonical embedding `N(Shv_Set(X)) ⟶ Shv(X)` *is* a
categorical equivalence. -/
theorem isCategoricalEquivalence_setSheavesInclusion_of_isEmpty [IsEmpty X] :
    SimplicialMap.IsCategoricalEquivalence (setSheavesInclusion X) := by
  rw [← setSheavesToTruncated_comp_ι]
  exact (isCategoricalEquivalence_setSheavesToTruncated (X := X)).comp
    (isCategoricalEquivalence_truncatedObjects_zero_ι_of_isEmpty (X := X))

/-- On an empty topological space `X`, `Shv(X)` is contractible: the unique map `Shv(X) ⟶ Δ[0]` is
a categorical equivalence. -/
theorem isCategoricalEquivalence_toTerminal_of_isEmpty [IsEmpty X] :
    SimplicialMap.IsCategoricalEquivalence
      (stdSimplex.isTerminalObj₀.from (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) := by
  let C : SSet.{u + 1} := sheavesOfSpace X spaces.{u}
  let f : C ⟶ (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.from C
  refine SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f
    ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).2
      ⟨?_, ?_⟩)
  · obtain ⟨F, -⟩ := exists_isFinal_sheavesOfSpace X ⟨spaces.ofKan onePointSpace.{u},
      isFinal_onePointSpace⟩
    refine ⟨fun y ↦ ?_⟩
    induction y using HomotopyCategory.rec with
    | mk y =>
      refine ⟨HomotopyCategory.mk F, ⟨eqToIso ?_⟩⟩
      exact congrArg HomotopyCategory.mk
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  · intro x y
    have hy : IsTruncatedObject (-2) y :=
      (isTruncatedObject_neg_two_iff_isFinal y).2 (isFinal_sheavesOfSpace_of_isEmpty y)
    have hmap : IsHomotopyTruncated (-2) (rightMappingSpace x y) := hy x
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
    have hinv_xy : HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from (rightMappingSpace x y)) :=
      (isHomotopyTruncated_neg_two_iff (X := rightMappingSpace x y)).1 hmap
    have htr_pt : IsHomotopyTruncated (-2)
        (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) := by
      have hmodel : ∃ (D : SSet.{u + 1}) (g : D ⟶ (Δ[0] : SSet.{u + 1})),
          IsNCategory (-1) D ∧ SimplicialMap.IsCategoricalEquivalence g :=
        ⟨Δ[0], 𝟙 _, isNCategory_stdSimplex_zero (-1), SimplicialMap.IsCategoricalEquivalence.id _⟩
      have h : ∀ a b : (Δ[0] : SSet.{u + 1}) _⦋0⦌,
          IsHomotopyTruncated ((-1 : ℤ) - 1) (rightMappingSpace a b) :=
        ((tfae_categoricalEquivalence_isNCategory (C := (Δ[0] : SSet.{u + 1})) (n := -1)
          le_rfl).out 2 3).1 hmodel
      simpa only [show (-1 : ℤ) - 1 = -2 by decide] using h (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
    have hinv_pt : HasSimplicialHomotopyInverse
        (stdSimplex.isTerminalObj₀.from
          (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))) :=
      (isHomotopyTruncated_neg_two_iff (X := rightMappingSpace _ _)).1 htr_pt
    have htri : rightMappingSpaceMap f x y ≫
        stdSimplex.isTerminalObj₀.from _ =
        stdSimplex.isTerminalObj₀.from (rightMappingSpace x y) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have h1 : IsIso (toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from (rightMappingSpace x y))) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hinv_xy
    have h2 : IsIso (toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from
          (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)))) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hinv_pt
    have h3 : IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap f x y)) := by
      have : IsIso (toKanHomotopyCategory.map (rightMappingSpaceMap f x y) ≫
          toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from _)) := by
        rw [← Functor.map_comp, htri]
        exact h1
      exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map (rightMappingSpaceMap f x y))
        (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from _))
    have hinv_map : HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 h3
    have hsq := rightMappingSpaceIso_naturality f x y
    have hEq : LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y =
        (rightMappingSpaceIso x y).inv ≫ rightMappingSpaceMap f x y ≫
          (rightMappingSpaceIso _ _).hom := by
      rw [hsq, Iso.inv_hom_id_assoc]
    have hG : simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
      rw [hEq]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences_of_homotopyInverse hinv_map)
          (simplicialGeometricWeakEquivalences.of_isIso _))
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hG)

/-- `nerve (Discrete PUnit)` is isomorphic to `Δ[0]`. -/
private def nerveDiscretePUnitIso : nerve (Discrete PUnit.{u + 2}) ≅ (Δ[0] : SSet.{u + 1}) where
  hom := stdSimplex.isTerminalObj₀.from _
  inv :=
    { app := fun _ ↦ ↾fun _ ↦
        { obj := fun _ ↦ ⟨PUnit.unit⟩
          map := fun _ ↦ 𝟙 _
          map_id := fun _ ↦ rfl
          map_comp := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro c
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Sharp dichotomy (inclusion of discrete sheaves).** For any topological space `X`, the
inclusion `τ≤0 Shv(X) ↪ Shv(X)` is a categorical equivalence if and only if `X` is empty. -/
theorem isCategoricalEquivalence_truncatedObjects_zero_ι_iff_isEmpty :
    SimplicialMap.IsCategoricalEquivalence
        (truncatedObjects 0 (sheavesOfSpace X spaces.{u} : SSet.{u + 1})).ι ↔
      IsEmpty X := by
  constructor
  · intro h
    by_contra hne
    have : Nonempty X := not_isEmpty_iff.1 hne
    exact not_isCategoricalEquivalence_truncatedObjects_zero_ι (X := X) h
  · intro h
    exact isCategoricalEquivalence_truncatedObjects_zero_ι_of_isEmpty (X := X)

/-- **Sharp dichotomy (`N(Shv_Set(X)) ⟶ Shv(X)`).** For any `u`-small topological space `X`, the
canonical embedding `N(Shv_Set(X)) ⟶ Shv(X)` is a categorical equivalence if and only if `X` is
empty. -/
theorem isCategoricalEquivalence_setSheavesInclusion_iff_isEmpty [Small.{u} X] :
    SimplicialMap.IsCategoricalEquivalence (setSheavesInclusion X) ↔ IsEmpty X := by
  constructor
  · intro h
    by_contra hne
    have : Nonempty X := not_isEmpty_iff.1 hne
    exact not_isCategoricalEquivalence_setSheavesInclusion (X := X) h
  · intro h
    exact isCategoricalEquivalence_setSheavesInclusion_of_isEmpty (X := X)

/-- **Sharp dichotomy (equivalence to an ordinary category).** For any topological space `X`,
`Shv(X)` is categorically equivalent to the nerve of some ordinary category `𝒞` if and only if `X`
is empty. -/
theorem exists_categoricalEquivalence_nerve_iff_isEmpty :
    (∃ (𝒞 : Type (u + 1)) (_ : SmallCategory 𝒞)
        (e : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ nerve 𝒞),
        SimplicialMap.IsCategoricalEquivalence e) ↔
      IsEmpty X := by
  constructor
  · rintro ⟨𝒞, _, e, he⟩
    by_contra hne
    have : Nonempty X := not_isEmpty_iff.1 hne
    exact not_exists_categoricalEquivalence_to_nerve 𝒞 ⟨e, he⟩
  · intro h
    refine ⟨Discrete PUnit.{u + 2}, inferInstance,
      stdSimplex.isTerminalObj₀.from _ ≫ (nerveDiscretePUnitIso.{u}).inv, ?_⟩
    exact (isCategoricalEquivalence_toTerminal_of_isEmpty (X := X)).comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

end EmptySpaceContrast

end

end HigherToposTheory.SpacesVsSetSheaves
