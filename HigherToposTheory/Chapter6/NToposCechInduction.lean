module

public import HigherToposTheory.Chapter6.LeftExactDetection
public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.EfficientGroupoidRelations
public import HigherToposTheory.Chapter6.CanonicalTopologyEffectiveEpimorphisms
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import all HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import HigherToposTheory.Chapter2.RelativeOvercategories
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter5.PresheafRecognition
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.EffectiveGroupoidEfficiency
import HigherToposTheory.Chapter5.LocalObjectsAndEquivalences
import HigherToposTheory.Chapter5.ProductPreservingLocalization
import HigherToposTheory.Chapter6.CotopologicalLocalizations
import HigherToposTheory.Chapter6.CanonicalTopologyAdjoint
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import all HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps
import all HigherToposTheory.Chapter6.NegOneTopos
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
import HigherToposTheory.Chapter6.CechTruncation
import all HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import all HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# Čech induction toward HTT Proposition 6.4.3.6

[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) (April 9, 2017,
printed pp. 646–648) shows that the sheaves `A` on an `n`-site which are `(n - 1)`-truncated lie in
the essential image of `G : X ⟶ P(C)`, by induction on the truncation degree of `A`. The inductive
step covers `A` by an effective epimorphism `p : G(U) → A`, lifts the Čech nerve `U•` of `p` to an
`n`-efficient groupoid object of `X`, realizes it there, and compares the realization with `A`
through a monomorphism which is locally surjective. This file proves the inductive step and
assembles the induction, with three inputs of the printed proof as hypotheses (see Boundary).

The work follows the sketch on Hub #4121 (opened by windshower) and the source-level plan by Yonoha
in [Hub #3949, comment 8031747372](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3949#issuecomment-8031747372).
Step 1 of that comment (lift the whole Čech diagram through the essential image) is
`IsGroupoidObject.exists_lift`. Step 4 (`G(q)` is locally surjective, so the monomorphism `t` is a
local equivalence of sheaves and hence an equivalence) is
`SiteSheaves.isIso_homMk_of_isMonomorphism_of_comp_eq_map`. The proof departs from step 2, which
derives `n`-efficiency of the lift from the truncation of the pair map `P₁ → P₀ × P₀`: here the Čech
nerve of `p` is shown `n`-efficient through its representable matching maps
(`IsCechNerve.isNEfficientGroupoid_forget`), `n`-efficiency is moved along `Q• ≫ G ≃ U•`
(`isNEfficientGroupoid_iff_of_areHomotopic`) and reflected by `G` (`IsNEfficientGroupoid.of_comp`).
Step 3 is carried out with different tools: the realization cone is moved by lifting along the
isofibration of restriction to `N(Δ)ᵒᵖ`
(`AugmentedSimplicialObjectIn.exists_forget_eq_of_areHomotopic`), and the monomorphism comes from
`CechTruncation.isTruncation_of_isCechNerveOf`.

## Main results

* `isTruncatedMorphism_functorSpaces_iff_forall`: a morphism of `Fun(K, S)` is `k`-truncated
  exactly when all of its values are. In particular truncation in `P(C)` is pointwise.
* `IsGroupoidObject.range_le_essentialImageSubcategory`: for a fully faithful left exact `G`, a
  groupoid object whose terms `U₀` and `U₁` lie in the essential image of `G` has all its terms
  there. The proof uses the pullback squares `Uₘ₊₁ ≃ Uₘ ×_{U₀} U₁`
  (`IsGroupoidObject.prop_app_of_isStableUnderFiniteLimits`).
* `IsGroupoidObject.exists_lift` and `IsNEfficientGroupoid.exists_lift`: such a groupoid object
  `U•` is equivalent to `Q• ≫ G` for a groupoid object `Q•` of `X`, which is `n`-efficient when
  `U•` is.
* `isNEfficientGroupoid_iff_of_areHomotopic`, `isNEfficientGroupoid_comp_iff` and
  `IsNEfficientGroupoid.of_comp`: `n`-efficiency is invariant under equivalence of simplicial
  objects and under categorical equivalences, and is reflected by fully faithful left exact
  functors.
* `IsCechNerve.isNEfficientGroupoid_forget`: the Čech nerve of a map into an `(n - 1)`-truncated
  object is an `n`-efficient groupoid object. This is the step "`U•` is `n`-efficient" of the
  printed proof.
* `SiteSheaves.IsLocallySurjective.isIso_homMk_of_isMonomorphism`: a locally surjective
  monomorphism between sheaves is an equivalence.
* `SiteSheaves.isIso_homMk_of_isMonomorphism_of_comp_eq_map`: in the situation of HTT Proposition
  6.2.4.6(2), a monomorphism `m : A → B` with `A` a canonical sheaf and `B ≃ G(Z)`, through which
  `G(p)` factors for an effective epimorphism `p : Y → Z` of `X`, is an equivalence. That `B` is a
  sheaf is derived (HTT Proposition 6.2.4.6(1)), not assumed. This is the step "`u` is an
  equivalence" of the printed proof.
* `AugmentedSimplicialObjectIn.exists_forget_eq_of_areHomotopic`: an augmented simplicial object
  moves along an equivalence of its underlying simplicial object to one with that literal
  underlying simplicial object. This transports the realization cone of `Q•` along
  `Q• ≫ G ≃ U•`.
* `SiteSheaves.essentialImageProperty_of_isEffectiveEpimorphism`: **the inductive step.** An
  `(n - 1)`-truncated canonical sheaf `A` with an effective epimorphism `p : G(U) → A` whose kernel
  pair lies in the essential image of `G` lies in the essential image. The map `A → G(|Q•|)` comes
  from the colimit property of the Čech nerve of `p` and is a monomorphism by HTT Proposition
  6.2.3.4 (`CechTruncation.isTruncation_of_isCechNerveOf`).
* `IsCechNerve.prop_degree_one_of_isStableUnderFiniteLimits` and
  `SiteSheaves.isStableUnderFiniteLimits_mem_sheavesOnSite`: the kernel pair of a map of sheaves is
  a sheaf.
* `SiteSheaves.essentialImageProperty_of_isTruncatedMorphism` and
  `SiteSheaves.essentialImageProperty_of_isTruncatedObject`: **the induction on the truncation
  degree**, and its conclusion that every `(n - 1)`-truncated canonical sheaf lies in the essential
  image of `G`, from the hypotheses listed below.

## Boundary

The induction `SiteSheaves.essentialImageProperty_of_isTruncatedMorphism` takes three inputs of the
printed proof as explicit hypotheses:

* `hGtrunc`: the values of `G` are `(n - 1)`-truncated (printed: HTT Proposition 6.4.3.4 and left
  exactness of `G`);
* `hcover`: every `(n - 1)`-truncated canonical sheaf is covered by an effective epimorphism from a
  value of `G` (printed: stability of the essential image under coproducts);
* `hker`: the kernel pair `G(U) ×_A G(U)` of a cover of `A` has a `(k - 1)`-truncated map to a value
  of `G` when `A → G(Y)` is `k`-truncated (printed: base change of the diagonal `A → A ×_Y A`,
  HTT Lemma 5.5.6.15). This needs a pasting of pullback squares that this file does not construct.

These inputs are discharged in later modules: `hker` in
`HigherToposTheory.Chapter6.NToposKernelPairTruncation`, `hGtrunc` (with `heff`) from hypothesis (iv)
in `HigherToposTheory.Chapter6.NToposValueTruncation`, and `hcover` from two printed inputs in
`HigherToposTheory.Chapter6.NToposCoverByValues`. The assembled statement is in
`HigherToposTheory.Chapter6.NToposEssentialImage`.

The other hypotheses (`G` fully faithful, `X` with finite limits, `n`-efficient groupoid objects of
`X` effective) are hypotheses of the printed proposition or of its setting. The identification of
`X` with `n`-truncated sheaves on a small `n`-category is not stated here. Neither is the first half
of the printed proof: the minimality argument and the choice of `κ`, that `G` factors through
`Shv≤n−1(C)`, that `G(∅)` is initial, and that the essential image is stable under coproducts.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
  (endpointPair exists_coherentCylinder_of_functionSpaceIsoClass_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (simplicialJoin simplicialJoinInl simplicialJoinInr simplicialJoinBifunctor
   simplicialJoinInl_naturality nerveJoinIso nerveJoinIso_inl)

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Pointwise truncation in functor spaces -/

section FunctorSpaces

variable {K : SSet.{u + 1}}

/-- **Truncated morphisms of diagrams of spaces are detected pointwise.** A morphism of
`Fun(K, 𝒮)` is `k`-truncated, for `k ≥ -2`, exactly when all of its values are. -/
theorem isTruncatedMorphism_functorSpaces_iff_forall [((ihom K).obj spaces.{u}).Quasicategory]
    {k : ℤ} (hk : -2 ≤ k) {x y : ((ihom K).obj spaces.{u}) _⦋0⦌} (f : Edge x y) :
    IsTruncatedMorphism k f ↔
      ∀ v : K _⦋0⦌, IsTruncatedMorphism k (f.map (evalAtVertex v spaces.{u})) := by
  refine ⟨fun hf v ↦ (presheaves.isLeftExact_value K v).isTruncatedMorphism_map
    (fun _ hK q ↦ presheaves.finiteLimits_functorSpace K hK q) k f hf, fun h ↦ ?_⟩
  exact isTruncatedMorphism_of_forall_map (F := fun v ↦ evalAtVertex v spaces.{u})
    (fun q ↦ presheaves.finiteLimits_functorSpace K inferInstance q)
    (fun v ↦ presheaves.isLeftExact_value K v)
    (fun _ _ g hg ↦ (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff g).2
      hg) hk h

end FunctorSpaces

/-! ### Vertices of the face squares -/

namespace SimplicialObjectRestriction

set_option backward.isDefEq.respectTransparency false in
/-- A vertex of a face square of `U` which corresponds to the object `z` of the square shape is
the value of `U` at the degree given by the label of `z`. -/
private theorem faceSquareDiagram_app_eq {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s})
    (w : (simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})) _⦋0⦌) (z : FaceSquare.{u})
    (hw : squareShapeIso.hom.app (op ⦋0⦌) w = nerveVertex z) :
    (faceSquareDiagram U S T s h).app (op ⦋0⦌) w =
      U.app (op ⦋0⦌) (SSet.opObjEquiv.symm
        (nerveVertex (AsSmall.up.obj ⦋(squareLabel S T s (op z)).card - 1⦌))) := by
  have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
  change U.app (op ⦋0⦌) ((projection Δ[n]).app (op ⦋0⦌)
      ((SSet.opFunctor.map (nerveMap (squareData S T s (Finset.mem_inter.1 hs).1
        (Finset.mem_inter.1 hs).2))).app (op ⦋0⦌)
        ((nerveOppositeIso FaceSquare.{u}).hom.app (op ⦋0⦌)
          (squareShapeIso.hom.app (op ⦋0⦌) w)))) = _
  have hw' : (nerveOppositeIso FaceSquare.{u}).hom.app (op ⦋0⦌) (nerveVertex z) =
      SSet.opObjEquiv.symm (nerveVertex (op z : FaceSquare.{u}ᵒᵖ)) := by
    apply SSet.opObjEquiv.injective
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  rw [hw, hw']
  refine congrArg (U.app (op ⦋0⦌)) ?_
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  change AsSmall.up.obj ⦋((squareData S T s (Finset.mem_inter.1 hs).1
    (Finset.mem_inter.1 hs).2).obj (op z)).dim⦌ = _
  rw [simplexFaceDiagram_obj_dim, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The vertex of a face square at an object `x` of the walking cospan. -/
private theorem faceSquareDiagram_app_inr {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s})
    (x : WalkingCospan) :
    (faceSquareDiagram U S T s h).app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj x))) =
      U.app (op ⦋0⦌) (SSet.opObjEquiv.symm
        (nerveVertex (AsSmall.up.obj ⦋(faceLabel S T s x).card - 1⦌))) := by
  refine faceSquareDiagram_app_eq U S T s h _ (Join.right (AsSmall.up.obj x)) ?_
  have hc := ConcreteCategory.congr_hom (congr_app squareShapeIso_inr (op ⦋0⦌))
    (nerveVertex (AsSmall.up.obj x))
  refine hc.trans ?_
  exact ComposableArrows.ext₀ rfl

set_option backward.isDefEq.respectTransparency false in
/-- The cone point of a face square is the value at `[n]`. -/
theorem faceSquareDiagram_app_vertex {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareDiagram U S T s h).app (op ⦋0⦌) (simplicialLeftConeVertex (nerve FaceCospan.{u})) =
      U.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌))) := by
  refine (faceSquareDiagram_app_eq U S T s h _ (Join.left (ULift.up 0)) ?_).trans ?_
  · have key : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ squareShapeIso.hom =
        (stdSimplex.isoNerve 0).hom ≫ nerveMap (Join.inclLeft Point.{u} FaceCospan.{u}) := by
      rw [squareShapeIso, Iso.trans_hom, ← Category.assoc]
      change (simplicialJoinInl Δ[0] (nerve FaceCospan) ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve FaceCospan))) ≫
          (nerveJoinIso Point FaceCospan).inv = _
      rw [simplicialJoinInl_naturality, Category.assoc]
      exact congrArg ((stdSimplex.isoNerve 0).hom ≫ ·) (nerveJoinIso_inl Point FaceCospan)
    have hc := congrArg SSet.yonedaEquiv key
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hc
    refine hc.trans ?_
    exact ComposableArrows.ext₀ rfl
  · change U.app (op ⦋0⦌) (SSet.opObjEquiv.symm
      (nerveVertex (AsSmall.up.obj ⦋(Finset.univ : Finset (Fin (n + 1))).card - 1⦌))) = _
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- The vertex of a face square at the first face `S` is the value at `[|S| - 1]`. -/
theorem faceSquareDiagram_app_left {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareDiagram U S T s h).app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj WalkingCospan.left))) =
      U.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋S.card - 1⦌))) :=
  faceSquareDiagram_app_inr U S T s h _

/-- The vertex of a face square at the second face `T` is the value at `[|T| - 1]`. -/
theorem faceSquareDiagram_app_right {C : SSet.{u}} (U : (simplexCategoryNerve.{u}).op ⟶ C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) :
    (faceSquareDiagram U S T s h).app (op ⦋0⦌)
      ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})).app (op ⦋0⦌)
        (nerveVertex (AsSmall.up.obj WalkingCospan.right))) =
      U.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋T.card - 1⦌))) :=
  faceSquareDiagram_app_inr U S T s h _

end SimplicialObjectRestriction

/-! ### Groupoid objects with terms in a subcategory stable under finite limits -/

/-- The vertex `[m]` of `N(Δ)ᵒᵖ`. -/
abbrev simplexOpVertex (m : ℕ) : (simplexCategoryNerve.{u}).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌))

/-- Every vertex of `N(Δ)ᵒᵖ` is a vertex `[m]`. -/
theorem exists_eq_simplexOpVertex (x : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    ∃ m : ℕ, x = simplexOpVertex m := by
  let y : ComposableArrows (AsSmall.{u} SimplexCategory) 0 := SSet.opObjEquiv x
  refine ⟨(AsSmall.down.obj (y.obj 0)).len, ?_⟩
  exact (SSet.opObjEquiv.symm_apply_apply x).symm.trans
    (congrArg SSet.opObjEquiv.symm (ComposableArrows.ext₀ rfl))

open SimplicialObjectRestriction in
/-- **The terms of a groupoid object are iterated pullbacks of its terms in degrees `0` and `1`.**
If a full subcategory is stable under finite limits and contains `U₀` and `U₁`, then it contains
every term `Uₘ` of the groupoid object `U`. The proof uses the pullback square
`Uₘ₊₁ = Uₘ ×_{U₀} U₁` of the faces `{0, …, m}` and `{m, m + 1}` of `Δ[m + 1]`. -/
theorem IsGroupoidObject.prop_app_of_isStableUnderFiniteLimits {C : SSet.{u}}
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderFiniteLimits P)
    {U : SimplicialObjectIn C} (hU : IsGroupoidObject U)
    (h₀ : P (HomotopyCategory.mk (U.app (op ⦋0⦌) (simplexOpVertex 0))))
    (h₁ : P (HomotopyCategory.mk (U.app (op ⦋0⦌) (simplexOpVertex 1))))
    (x : (simplexCategoryNerve.{u}).op _⦋0⦌) : P (HomotopyCategory.mk (U.app (op ⦋0⦌) x)) := by
  obtain ⟨m, rfl⟩ := exists_eq_simplexOpVertex x
  induction m with
  | zero => exact h₀
  | succ m ih =>
    cases m with
    | zero => exact h₁
    | succ k =>
      have : (nerve FaceCospan.{u}).Finite := finite_nerve_faceCospan
      let s : Fin (k + 3) := ⟨k + 1, by omega⟩
      let S : Finset (Fin (k + 3)) := Finset.Iic s
      let T : Finset (Fin (k + 3)) := {s, Fin.last (k + 2)}
      have hST : S ∪ T = Finset.univ := by
        ext i
        simp only [S, T, s, Finset.mem_union, Finset.mem_Iic, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_univ, iff_true, Fin.le_def, Fin.ext_iff, Fin.val_last]
        omega
      have hInter : S ∩ T = {s} := by
        ext i
        simp only [S, T, s, Finset.mem_inter, Finset.mem_Iic, Finset.mem_insert,
          Finset.mem_singleton, Fin.le_def, Fin.ext_iff, Fin.val_last]
        omega
      have hS : S.card - 1 = k + 1 := by
        simp only [S, Fin.card_Iic, s]
        omega
      have hT : T.card - 1 = 1 := by
        have hne : s ≠ Fin.last (k + 2) := by
          simp only [s, ne_eq, Fin.ext_iff, Fin.val_last]
          omega
        simp only [T, Finset.card_pair hne]
      have hlim := hU (k + 2) S T s hST hInter
      have key := hP (K := nerve FaceCospan.{u}) (faceSquareDiagram U S T s hInter) hlim
        (fun c ↦ ?_)
      · exact (congrArg (fun z ↦ P (HomotopyCategory.mk z))
          (faceSquareDiagram_app_vertex U S T s hInter)).mp key
      · obtain ⟨⟨c⟩, rfl⟩ : ∃ z : FaceCospan.{u}, c = nerveVertex z :=
          ⟨c.obj 0, ComposableArrows.ext₀ rfl⟩
        change P (HomotopyCategory.mk ((faceSquareDiagram U S T s hInter).app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u})).app (op ⦋0⦌)
            (nerveVertex (AsSmall.up.obj c)))))
        rcases c with _ | (_ | _)
        · change P (HomotopyCategory.mk ((faceSquareDiagram U S T s hInter).app (op ⦋0⦌)
            cospanSquareCorner))
          rw [faceSquareDiagram_corner]
          exact h₀
        · rw [faceSquareDiagram_app_left, hS]
          exact ih
        · rw [faceSquareDiagram_app_right, hT]
          exact h₁

/-- Every term of a groupoid object lies in the essential image of a left exact fully faithful
functor out of an ∞-category with finite limits, if its terms in degrees `0` and `1` do. -/
theorem IsGroupoidObject.range_le_essentialImageSubcategory {X C : SSet.{u}} [X.Quasicategory]
    [C.Quasicategory] {G : X ⟶ C} (hX : AdmitsFiniteColimits X.op) (hG : IsLeftExact G)
    (hff : SimplicialMap.IsFullyFaithful G) {U : SimplicialObjectIn C} (hU : IsGroupoidObject U)
    (h₀ : essentialImageProperty G (HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 0))))
    (h₁ : essentialImageProperty G (HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 1)))) :
    Subcomplex.range U ≤ essentialImageSubcategory G := by
  rw [U.yonedaEquiv_degree] at h₀ h₁
  exact range_le_fullSubcategory_of_vertices _ _
    (hU.prop_app_of_isStableUnderFiniteLimits
      (isStableUnderFiniteLimits_essentialImageProperty hX hG hff) h₀ h₁)

open SimplicialObjectRestriction in
/-- A fully faithful functor reflects groupoid objects: if `Q ≫ G` is homotopic to a groupoid
object, then `Q` is a groupoid object. -/
theorem IsGroupoidObject.of_areHomotopic_comp {X C : SSet.{u}} [X.Quasicategory]
    [C.Quasicategory] {G : X ⟶ C} (hff : SimplicialMap.IsFullyFaithful G)
    {Q : SimplicialObjectIn X} {U : SimplicialObjectIn C} (hQU : AreHomotopic (Q ≫ G) U)
    (hU : IsGroupoidObject U) : IsGroupoidObject Q := by
  intro n S T s hST h
  refine isLimitDiagram_of_fullyFaithful hff _ ?_
  have hh : AreHomotopic (faceSquareDiagram (Q ≫ G) S T s h) (faceSquareDiagram U S T s h) := by
    have hs : s ∈ S ∩ T := h.symm ▸ Finset.mem_singleton_self s
    exact hQU.comp_left (squareIndexMap S T s (Finset.mem_inter.1 hs).1
      (Finset.mem_inter.1 hs).2 ≫ projection Δ[n])
  have h' := (isLimitDiagram_iff_of_areHomotopic hh).2 (hU n S T s hST h)
  rwa [faceSquareDiagram_comp] at h'

/-- **Whole-diagram lifting of groupoid objects.** Let `G : X ⟶ C` be a left exact fully faithful
functor out of an ∞-category with finite limits, and let `U` be a groupoid object of `C` whose
terms `U₀` and `U₁` lie in the essential image of `G`. Then `U` lifts along `G`: there is a groupoid
object `Q` of `X` with `Q ≫ G` homotopic to `U` as a diagram `N(Δ)ᵒᵖ ⟶ C`, that is, by one natural
equivalence including all faces and degeneracies. -/
theorem IsGroupoidObject.exists_lift {X C : SSet.{u}} [X.Quasicategory]
    [C.Quasicategory] {G : X ⟶ C} (hX : AdmitsFiniteColimits X.op) (hG : IsLeftExact G)
    (hff : SimplicialMap.IsFullyFaithful G) {U : SimplicialObjectIn C} (hU : IsGroupoidObject U)
    (h₀ : essentialImageProperty G (HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 0))))
    (h₁ : essentialImageProperty G (HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 1)))) :
    ∃ Q : SimplicialObjectIn X, AreHomotopic (Q ≫ G) U ∧ IsGroupoidObject Q := by
  have hrange := hU.range_le_essentialImageSubcategory hX hG hff h₀ h₁
  let W := essentialImageSubcategory G
  have hE : categoricalEquivalences (toEssentialImage G) :=
    categoricalEquivalences_toEssentialImage hff
  obtain ⟨e, -, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hE
  have h₂ : AreHomotopic (e ≫ toEssentialImage G) (𝟙 (W : SSet.{u})) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂
  let d : SimplicialObjectIn (W : SSet.{u}) := Subcomplex.lift U hrange
  have hd : d ≫ W.ι = U := Subcomplex.lift_ι U hrange
  have hQU : AreHomotopic ((d ≫ e) ≫ G) U := by
    have := (h₂.comp_left d).comp_right W.ι
    rwa [Category.comp_id, hd, Category.assoc, Category.assoc, toEssentialImage_ι,
      ← Category.assoc] at this
  exact ⟨d ≫ e, hQU, IsGroupoidObject.of_areHomotopic_comp hff hQU hU⟩

/-! ### Invariance of `n`-efficiency -/

/-- Postcomposition `C_{/p} ⟶ D_{/p ≫ F}` sends the vertex given by an extension `c` of `p` to the
vertex given by `c ≫ F`. -/
theorem simplicialOvercategoryPostcomp_app_vertexEquiv_symm {K C D : SSet.{u}} (p : K ⟶ C)
    (F : C ⟶ D) (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hc : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = p) :
    (simplicialOvercategoryPostcomp p F).app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩) =
      (simplicialOvercategoryVertexEquiv (p ≫ F)).symm
        ⟨c ≫ F, by rw [← Category.assoc, hc]⟩ := by
  let v : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩
  apply (simplicialOvercategoryVertexEquiv (p ≫ F)).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  have hy : SSet.yonedaEquiv.symm ((simplicialOvercategoryPostcomp p F).app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm v ≫ simplicialOvercategoryPostcomp p F := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (simplicialOvercategoryHomEquiv (p ≫ F) Δ[0]
    (SSet.yonedaEquiv.symm ((simplicialOvercategoryPostcomp p F).app (op ⦋0⦌) v))).val = c ≫ F
  rw [hy, simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
    Equiv.apply_symm_apply]

/-- A categorical equivalence preserves and reflects `k`-truncation of a cone regarded as an object
of the overcategory of its base. -/
theorem isTruncatedObject_vertexEquiv_symm_comp_iff {K C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : categoricalEquivalences F) (k : ℤ) {p : K ⟶ C}
    {p' : K ⟶ D} (hp : p ≫ F = p') (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C)
    (hc : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = p)
    (hc' : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c ≫ F = p') :
    IsTruncatedObject k ((simplicialOvercategoryVertexEquiv p').symm ⟨c ≫ F, hc'⟩) ↔
      IsTruncatedObject k ((simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩) := by
  subst hp
  have : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  have : (simplicialOvercategory (p ≫ F)).Quasicategory := quasicategory_simplicialOvercategory _
  rw [← simplicialOvercategoryPostcomp_app_vertexEquiv_symm]
  exact isTruncatedObject_iff_of_categoricalEquivalence
    (categoricalEquivalences_simplicialOvercategoryPostcomp p F hF) _

/-- **Categorical equivalences preserve and reflect `n`-efficient groupoid objects.** -/
theorem isNEfficientGroupoid_comp_iff {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : categoricalEquivalences F) (n : ℕ) (U : SimplicialObjectIn C) :
    IsNEfficientGroupoid n (U ≫ F) ↔ IsNEfficientGroupoid n U := by
  refine and_congr ?_ ?_
  · refine forall_congr' fun m ↦ forall_congr' fun S ↦ forall_congr' fun T ↦ forall_congr' fun s ↦
      forall_congr' fun _ ↦ forall_congr' fun h ↦ ?_
    rw [SimplicialObjectRestriction.faceSquareDiagram_comp]
    exact isLimitDiagram_comp_iff_of_categoricalEquivalences hF _
  · have hp : (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C) ≫ F =
        SSet.const (SSet.yonedaEquiv (SimplicialObjectIn.degree (U ≫ F) 0)) := by
      rw [SSet.const_comp, SimplicialObjectIn.yonedaEquiv_degree,
        SimplicialObjectIn.yonedaEquiv_degree]
      rfl
    exact isTruncatedObject_vertexEquiv_symm_comp_iff hF _ hp (groupoidPairCone U)
      (groupoidPairCone_inr U) _

/-- **Homotopy invariance of `n`-efficiency.** Homotopic simplicial objects of an ∞-category are
`n`-efficient groupoid objects together. -/
theorem isNEfficientGroupoid_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    {U U' : SimplicialObjectIn C} (h : AreHomotopic U U') :
    IsNEfficientGroupoid n U ↔ IsNEfficientGroupoid n U' := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq U U').1 h)
  let L : SSet.{u} := (simplexCategoryNerve.{u}).op
  let J : SSet.{u} := SSet.coherentIso.{u}
  have : ((ihom J).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let H' : L ⟶ (ihom J).obj C := curry ((β_ J L).hom ≫ H)
  let ev (x : J _⦋0⦌) : (ihom J).obj C ⟶ C :=
    (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIso C).hom
  have hEvEq (x : J _⦋0⦌) :
      H' ≫ ev x = lift (𝟙 L) (SSet.const x) ≫ H := by
    change curry ((β_ J L).hom ≫ H) ≫
      (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C ≫ (pointIhomIso C).hom = _
    rw [← Category.assoc]
    dsimp only [pointIhomIso]
    change lift (stdSimplex.isTerminalObj₀.from L) (𝟙 L) ≫
      uncurry (curry ((β_ J L).hom ≫ H) ≫
        (pre (SSet.const x : (Δ[0] : SSet.{u}) ⟶ J)).app C) = _
    rw [uncurry_pre_app, uncurry_curry, ← Category.assoc, ← Category.assoc]
    congr 1
  have hEvCat (x : J _⦋0⦌) : SSet.categoricalEquivalences (ev x) :=
    SSet.categoricalEquivalences.comp_mem _ _
      ((SSet.categoricalEquivalences_iff_pre (SSet.const x)).1
        (coherentIso_endpoint_categoricalEquivalence x) C)
      (SSet.categoricalEquivalences.of_isIso _)
  have e0 : H' ≫ ev SSet.coherentIso.x₀ = U := (hEvEq SSet.coherentIso.x₀).trans h₀
  have e1 : H' ≫ ev SSet.coherentIso.x₁ = U' := (hEvEq SSet.coherentIso.x₁).trans h₁
  rw [← e0, ← e1]
  exact (isNEfficientGroupoid_comp_iff (hEvCat SSet.coherentIso.x₀) n H').trans
    (isNEfficientGroupoid_comp_iff (hEvCat SSet.coherentIso.x₁) n H').symm

/-! ### Reflection of `n`-efficiency -/

/-- The discrete simplicial set on two points is finite. -/
private theorem finite_endpointPair : (endpointPair.{u}).Finite :=
  SSet.finite_of_mono LeanFormalizations.Quasicategories.endpointInclusion

/-- A left exact fully faithful functor out of an ∞-category with pullbacks reflects `k`-truncated
morphisms, for `k ≥ -2`. -/
theorem isTruncatedMorphism_of_isTruncatedMorphism_map {X C : SSet.{u}} [X.Quasicategory]
    [C.Quasicategory] {G : X ⟶ C} (hX : AdmitsFiniteColimits X.op) (hG : IsLeftExact G)
    (hff : SimplicialMap.IsFullyFaithful G) {k : ℤ} (hk : -2 ≤ k) {x y : X _⦋0⦌} {f : Edge x y}
    (hf : IsTruncatedMorphism k (f.map G)) : IsTruncatedMorphism k f := by
  obtain ⟨ff⟩ := hff.ordinary
  have := ff.full
  have := ff.faithful
  refine isTruncatedMorphism_of_forall_map (ι := PUnit.{1}) (F := fun _ ↦ G)
    (fun p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX _ p) (fun _ ↦ hG)
    (fun _ _ g hg ↦ ?_) hk (fun _ ↦ hf)
  have h := hg PUnit.unit
  change IsIso ((mapHomotopyCategory G).map (homMk g)) at h
  exact isIso_of_fully_faithful (mapHomotopyCategory G) (homMk g)

/-- The truncation step of `IsNEfficientGroupoid.of_comp`, for an arbitrary cone `c` with a map to
a limit cone `r` over the same base. -/
private theorem isTruncatedObject_vertexEquiv_symm_of_comp {X C : SSet.{u}} [X.Quasicategory]
    [C.Quasicategory] {G : X ⟶ C} (hX : AdmitsFiniteColimits X.op) (hG : IsLeftExact G)
    (hff : SimplicialMap.IsFullyFaithful G) {k : ℤ} (hk : -2 ≤ k) {K : SSet.{u}} [K.Finite]
    {b : K ⟶ X} {b' : K ⟶ C} (hb : b ≫ G = b') (c r : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ X)
    (hc : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c = b)
    (hr : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ r = b) (hlim : IsLimitDiagram r)
    (f : Edge ((simplicialOvercategoryVertexEquiv b).symm ⟨c, hc⟩)
      ((simplicialOvercategoryVertexEquiv b).symm ⟨r, hr⟩))
    (hc' : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ c ≫ G = b')
    (h : IsTruncatedObject k ((simplicialOvercategoryVertexEquiv b').symm ⟨c ≫ G, hc'⟩)) :
    IsTruncatedObject k ((simplicialOvercategoryVertexEquiv b).symm ⟨c, hc⟩) := by
  subst hb
  have : (simplicialOvercategory b).Quasicategory := quasicategory_simplicialOvercategory b
  have : (simplicialOvercategory (b ≫ G)).Quasicategory := quasicategory_simplicialOvercategory _
  let F := simplicialOvercategoryPostcomp b G
  have hfin (D : SSet.{u}) [D.Quasicategory] (p : K ⟶ D)
      (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D)
      (hq : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = p) (hlq : IsLimitDiagram q) :
      haveI : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
      IsTruncatedObject k ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) := by
    have : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
    refine ((isTruncatedObject_neg_two_iff_isFinal _).2 ?_).mono hk
    rw [← IsInfinityLimit, isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hlq
  have hsrc := simplicialOvercategoryPostcomp_app_vertexEquiv_symm b G c hc
  have htgt := simplicialOvercategoryPostcomp_app_vertexEquiv_symm b G r hr
  have hF : IsTruncatedObject k (F.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv b).symm
      ⟨c, hc⟩)) := by
    rw [hsrc]
    exact h
  have hFt : IsTruncatedObject k (F.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv b).symm
      ⟨r, hr⟩)) := by
    rw [htgt]
    exact hfin C _ (r ≫ G) _ (hG.isLimitDiagram_postcomp ‹_› hlim)
  have h₁ := (isTruncatedObject_source_iff_isTruncatedMorphism hFt (f.map F)).1 hF
  have h₂ :=
    ((isRightFibration_simplicialOvercategoryProjection (b ≫ G)).isTruncatedMorphism_map_iff
      k _).1 h₁
  have h₃ : IsTruncatedMorphism k ((f.map (simplicialOvercategoryProjection b)).map G) := by
    refine (isTruncatedMorphism_iff_of_edge ?_).1 h₂
    change (simplicialOvercategoryProjection (b ≫ G)).app (op ⦋1⦌) (F.app (op ⦋1⦌) f.edge) =
      G.app (op ⦋1⦌) ((simplicialOvercategoryProjection b).app (op ⦋1⦌) f.edge)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryPostcomp_projection b G) (op ⦋1⦌)) f.edge
  have h₄ := isTruncatedMorphism_of_isTruncatedMorphism_map hX hG hff hk h₃
  have h₅ := ((isRightFibration_simplicialOvercategoryProjection b).isTruncatedMorphism_map_iff
    k f).2 h₄
  exact (isTruncatedObject_source_iff_isTruncatedMorphism (hfin X b r hr hlim) f).2 h₅

/-- **A left exact fully faithful functor reflects `n`-efficient groupoid objects**, if its source
has finite limits. -/
theorem IsNEfficientGroupoid.of_comp {X C : SSet.{u}} [X.Quasicategory] [C.Quasicategory]
    {G : X ⟶ C} (hX : AdmitsFiniteColimits X.op) (hG : IsLeftExact G)
    (hff : SimplicialMap.IsFullyFaithful G) {n : ℕ} {Q : SimplicialObjectIn X}
    (h : IsNEfficientGroupoid n (Q ≫ G)) : IsNEfficientGroupoid n Q := by
  have : (endpointPair.{u}).Finite := finite_endpointPair
  refine ⟨IsGroupoidObject.of_areHomotopic_comp hff (AreHomotopic.refl _) h.1, ?_⟩
  let b : endpointPair.{u} ⟶ X := SSet.const (SSet.yonedaEquiv (Q.degree 0))
  obtain ⟨v, hv⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX _ b
  let r := (simplicialOvercategoryVertexEquiv b v).val
  have hr : simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫ r = b :=
    (simplicialOvercategoryVertexEquiv b v).property
  have hlim : IsLimitDiagram r := (isInfinityLimit_iff_isLimitDiagram b v).1 hv
  obtain ⟨f⟩ := exists_groupoidMatchingEdge_to_productCone Q r hr hlim
  have hb : b ≫ G = SSet.const (SSet.yonedaEquiv (SimplicialObjectIn.degree (Q ≫ G) 0)) := by
    rw [SSet.const_comp, SimplicialObjectIn.yonedaEquiv_degree,
      SimplicialObjectIn.yonedaEquiv_degree]
    rfl
  exact isTruncatedObject_vertexEquiv_symm_of_comp hX hG hff (by omega) hb (groupoidPairCone Q) r
    (groupoidPairCone_inr Q) hr hlim f _ h.2

/-- **Whole-diagram lifting of `n`-efficient groupoid objects.** In the situation of
`IsGroupoidObject.exists_lift`, if `U` is moreover `n`-efficient, then so is the lift `Q`. -/
theorem IsNEfficientGroupoid.exists_lift {X C : SSet.{u}} [X.Quasicategory]
    [C.Quasicategory] {G : X ⟶ C} (hX : AdmitsFiniteColimits X.op) (hG : IsLeftExact G)
    (hff : SimplicialMap.IsFullyFaithful G) {n : ℕ} {U : SimplicialObjectIn C}
    (hU : IsNEfficientGroupoid n U)
    (h₀ : essentialImageProperty G (HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 0))))
    (h₁ : essentialImageProperty G (HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 1)))) :
    ∃ Q : SimplicialObjectIn X, AreHomotopic (Q ≫ G) U ∧ IsNEfficientGroupoid n Q := by
  obtain ⟨Q, hQU, -⟩ := hU.isGroupoidObject.exists_lift hX hG hff h₀ h₁
  exact ⟨Q, hQU, IsNEfficientGroupoid.of_comp hX hG hff
    ((isNEfficientGroupoid_iff_of_areHomotopic n hQU).2 hU)⟩

/-! ### Čech nerves of maps into truncated objects are efficient -/

set_option backward.isDefEq.respectTransparency false in
/-- The corner of the degree-one augmentation cospan of `V` is the augmentation object `V₋₁`. -/
private theorem cospanApex_effectiveGroupoidCospanCone {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) :
    SSet.yonedaEquiv (cospanApex ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) ≫
      effectiveGroupoidCospanCone V) = V.app (op ⦋0⦌) augmentedEmptyVertex := by
  have hbase : simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
      effectiveGroupoidCospanCone V =
        groupoidCospanIso.hom ≫ nerveMap augmentationCospanFunctor ≫ V := by
    rw [effectiveGroupoidCospanCone, ← Category.assoc, simplicialJoinInr_naturality]
    simp only [augmentationPullbackSquare, Category.assoc]
    exact congrArg (groupoidCospanIso.hom ≫ ·) ((reassoc_of% augmentationPullbackSquareIndex_inr) V)
  have h : cospanApex.{u} ≫ groupoidCospanIso.hom ≫ nerveMap augmentationCospanFunctor =
      SSet.const augmentedEmptyVertex := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply ComposableArrows.ext₀
    with_unfolding_all rfl
  change SSet.yonedaEquiv (cospanApex ≫ simplicialJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
    effectiveGroupoidCospanCone V) = _
  rw [hbase, ← Category.assoc, ← Category.assoc, Category.assoc cospanApex, h,
    SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
open LeanFormalizations.Quasicategories in
/-- The matching map of a Čech nerve `V` at `x` is `(n - 2)`-truncated when the mapping space
`Map(x, V₋₁)` is `(n - 1)`-truncated. -/
private theorem isTruncatedKanMap_effectiveGroupoidMatchingMap_of_isHomotopyTruncated
    {C : SSet.{u}} [C.Quasicategory] {n : ℕ} (V : AugmentedSimplicialObjectIn C)
    (hCech : IsCechNerve V) (x : C _⦋0⦌)
    (h : IsHomotopyTruncated ((n : ℤ) - 1) (HigherToposTheory.rightMappingSpace x
      (V.app (op ⦋0⦌) augmentedEmptyVertex))) :
    IsTruncatedKanMap ((n : ℤ) - 2) (effectiveGroupoidMatchingMap V x) := by
  let c := effectiveGroupoidCospanCone V
  let i := simplicialLeftConeDiagram.app cospan.{u}
  let p := representableLeftFibration x
  let g := i ≫ c
  let X := pullback p (cospanVertex false ≫ g)
  let Y := pullback p (cospanVertex true ≫ g)
  let hp := representableLeftFibration_leftFibrations x
  let : pt.{u}.KanComplex := kanComplex_standardPoint
  let : (sectionSpace p c).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p g).KanComplex := kanComplex_sectionSpace_left hp _
  let : X.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : Y.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : (X ⊗ Y).KanComplex := kanComplex_product X Y
  let r := sectionSpaceRestriction i p c
  have hr : HasSimplicialHomotopyInverse r :=
    (isLimitDiagram_iff_representableSectionRestriction c).1
      (isLimitDiagram_effectiveGroupoidCospanCone V hCech) x
  let q := lift (pointSectionEvaluation p g (cospanVertex false))
    (pointSectionEvaluation p g (cospanVertex true))
  have hEq : r ≫ q = effectiveGroupoidMatchingMap V x := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [q, effectiveGroupoidMatchingMap, Category.assoc,
        CartesianMonoidalCategory.lift_fst]
      exact pointSectionEvaluation_restrict p c i (cospanVertex false)
    · simp only [q, effectiveGroupoidMatchingMap, Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      exact pointSectionEvaluation_restrict p c i (cospanVertex true)
  rw [← hEq]
  apply (isTruncatedKanMap_iff_precomp_equivalence _ r hr q).2
  have hZ := (truncation_representableFiber_iff x (cospanApex ≫ g) _).2
    ((cospanApex_effectiveGroupoidCospanCone V).symm ▸ h)
  have hq := isTruncatedKanMap_cospanSections p hp g (by omega : -1 ≤ (n : ℤ) - 1) hZ
  rwa [show (n : ℤ) - 1 - 1 = (n : ℤ) - 2 by omega] at hq

/-- **The Čech nerve of a map into an `(n - 1)`-truncated object is `n`-efficient.** If `V` is a
Čech nerve whose augmentation object `V₋₁` is `(n - 1)`-truncated, then the underlying groupoid
object of `V` is `n`-efficient: its matching map `V₁ → V₀ × V₀` is a base change of the diagonal
of `V₋₁`, which is `(n - 2)`-truncated. This is the step "`U•` is an `n`-efficient groupoid
object" of the proof of HTT Proposition 6.4.3.6. -/
theorem IsCechNerve.isNEfficientGroupoid_forget {C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerve V)
    (hA : IsTruncatedObject ((n : ℤ) - 1) (V.app (op ⦋0⦌) augmentedEmptyVertex)) :
    IsNEfficientGroupoid n V.forget := by
  rw [isNEfficientGroupoid_iff_representable]
  exact ⟨((isCechNerve_iff V).1 hV).1, fun x ↦
    (isTruncatedKanMap_effectiveGroupoidMatchingMap_iff _ V x).1
      (isTruncatedKanMap_effectiveGroupoidMatchingMap_of_isHomotopyTruncated V hV x (hA x))⟩

set_option backward.isDefEq.respectTransparency false in
/-- **The term `V₁` of a Čech nerve is a pullback `V₀ ×_{V₋₁} V₀`.** So a full subcategory stable
under finite limits which contains `V₀` and `V₋₁` contains `V₁`. -/
theorem IsCechNerve.prop_degree_one_of_isStableUnderFiniteLimits {C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} (hP : IsStableUnderFiniteLimits P)
    {V : AugmentedSimplicialObjectIn C} (hV : IsCechNerve V)
    (h₀ : P (HomotopyCategory.mk (V.app (op ⦋0⦌) (augmentedSimplexVertex 0))))
    (hAug : P (HomotopyCategory.mk (V.app (op ⦋0⦌) augmentedEmptyVertex))) :
    P (HomotopyCategory.mk (V.app (op ⦋0⦌) (augmentedSimplexVertex 1))) := by
  have : (nerve SimplicialObjectRestriction.FaceCospan.{u}).Finite :=
    SimplicialObjectRestriction.finite_nerve_faceCospan
  have hlim := ((isCechNerve_iff V).1 hV).2
  have key := hP (K := nerve SimplicialObjectRestriction.FaceCospan.{u})
    (augmentationPullbackSquare V) hlim (fun c ↦ ?_)
  · have hv := congrArg SSet.yonedaEquiv
      ((reassoc_of% augmentationPullbackSquareIndex_inl.{u}) V)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hv
    exact (congrArg (fun z ↦ P (HomotopyCategory.mk z)) hv).mp key
  · obtain ⟨⟨c⟩, rfl⟩ : ∃ z : SimplicialObjectRestriction.FaceCospan.{u}, c = nerveVertex z :=
      ⟨c.obj 0, ComposableArrows.ext₀ rfl⟩
    have hv := ConcreteCategory.congr_hom (congr_app
      ((reassoc_of% augmentationPullbackSquareIndex_inr.{u}) V) (op ⦋0⦌)) (nerveVertex ⟨c⟩)
    change P (HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ augmentationPullbackSquare V).app
      (op ⦋0⦌) (nerveVertex ⟨c⟩)))
    rw [augmentationPullbackSquare, hv]
    rcases c with _ | (_ | _)
    · exact hAug
    · exact h₀
    · exact h₀

/-! ### Moving augmented simplicial objects -/

/-- **Moving an augmented simplicial object along an equivalence of its underlying simplicial
object.** If `V.forget` is homotopic to `U`, then `V` is homotopic to an augmented simplicial
object `V'` whose underlying simplicial object is literally `U`. Restriction along
`N(Δ)ᵒᵖ ⊆ N(Δ_+)ᵒᵖ` is an isofibration, so the equivalence `V.forget ≃ U` lifts to an equivalence
starting at `V`. -/
theorem AugmentedSimplicialObjectIn.exists_forget_eq_of_areHomotopic {C : SSet.{u}}
    [C.Quasicategory] (V : AugmentedSimplicialObjectIn C) {U : SimplicialObjectIn C}
    (h : AreHomotopic V.forget U) :
    ∃ V' : AugmentedSimplicialObjectIn C, V'.forget = U ∧ AreHomotopic V V' := by
  let A := augmentedSimplicialObjectIndex.{u}
  let e := simplicialObjectAugmentationInclusion.{u}
  let R := (pre e).app C
  have hR := LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono e C
  obtain ⟨-, hlift⟩ := (SSet.quasicategoryIsofibrations_iff R).1 hR
  obtain ⟨iso⟩ : Nonempty (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C V.forget) ≅
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv _ C U)) :=
    Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  obtain ⟨k, hk₀, hk₁⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices iso
  have sq : CommSq (SSet.const (SSet.functionSpaceVertexEquiv A C V)) coherentIso.sourceInclusion
      R k := by
    constructor
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, hk₀,
      SSet.functionSpaceVertexEquiv_pre]
    rfl
  obtain ⟨⟨⟨l, hl₀, hl₁⟩⟩⟩ := hlift.sq_hasLift sq
  obtain ⟨V', hlV'⟩ : ∃ V' : AugmentedSimplicialObjectIn C,
      l.app (op ⦋0⦌) coherentIso.x₁ = SSet.functionSpaceVertexEquiv A C V' :=
    ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  have hlV : l.app (op ⦋0⦌) coherentIso.x₀ = SSet.functionSpaceVertexEquiv A C V := by
    have := congrArg SSet.yonedaEquiv hl₀
    rw [coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const, ← SSet.yonedaEquiv_symm_zero,
      SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] at this
    exact this
  have hk1' : R.app (op ⦋0⦌) (l.app (op ⦋0⦌) coherentIso.x₁) = k.app (op ⦋0⦌) coherentIso.x₁ := by
    rw [← hl₁]
    rfl
  have hV'e : e ≫ V' = U := by
    apply (SSet.functionSpaceVertexEquiv _ C).injective
    rw [← SSet.functionSpaceVertexEquiv_pre, ← hk₁, ← hk1', hlV']
  have hVV' : AreHomotopic V V' := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    change Nonempty (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A C V) ≅
      HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A C V'))
    rw [← hlV, ← hlV']
    let a := coherentIso.hom.map l
    let inv := coherentIso.invStructHom.map l
    exact ⟨⟨HomotopyCategory.homMk a, HomotopyCategory.homMk inv.inv,
      by simpa using HomotopyCategory.homMk_comp_homMk inv.homInvId,
      by simpa using HomotopyCategory.homMk_comp_homMk inv.invHomId⟩⟩
  exact ⟨V', hV'e, hVV'⟩

/-! ### The local-equivalence step -/

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory] {J : InfinityGrothendieckTopology C}

/-- If `q` factors as `k` followed by `m` in the homotopy category and `q` is locally surjective,
then so is `m`. -/
theorem IsLocallySurjective.of_comp_eq {E F' F : (presheaves C) _⦋0⦌}
    {q : (presheaves C).Edge E F} {m : (presheaves C).Edge F' F}
    {k : HomotopyCategory.mk E ⟶ HomotopyCategory.mk F'} (hk : k ≫ homMk m = homMk q)
    (hq : IsLocallySurjective J q) : IsLocallySurjective J m := by
  intro c η
  obtain ⟨R, hR, h⟩ := hq c η
  refine ⟨R, hR, fun d g hg ↦ ?_⟩
  obtain ⟨l, hl⟩ := h d g hg
  exact ⟨l ≫ k, (Category.assoc l k _).trans ((congrArg (l ≫ ·) hk).trans hl)⟩

/-- If `k ≫ m` agrees with `q` followed by an isomorphism `φ` in the homotopy category and `q` is
locally surjective, then so is `m`. -/
theorem IsLocallySurjective.of_comp_eq_comp_iso {E F₀ F' F : (presheaves C) _⦋0⦌}
    {q : (presheaves C).Edge E F₀} {m : (presheaves C).Edge F' F}
    (φ : HomotopyCategory.mk F₀ ≅ HomotopyCategory.mk F)
    {k : HomotopyCategory.mk E ⟶ HomotopyCategory.mk F'} (hk : k ≫ homMk m = homMk q ≫ φ.hom)
    (hq : IsLocallySurjective J q) : IsLocallySurjective J m := by
  intro c η
  obtain ⟨η', hη'⟩ :=
    LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (homMk η ≫ φ.inv)
  obtain ⟨R, hR, h⟩ := hq c η'
  refine ⟨R, hR, fun d g hg ↦ ?_⟩
  obtain ⟨l, hl⟩ := h d g hg
  refine ⟨l ≫ k, (Category.assoc l k _).trans ((congrArg (l ≫ ·) hk).trans
    ((Category.assoc l _ _).symm.trans ((congrArg (· ≫ φ.hom) hl).trans ?_)))⟩
  refine (Category.assoc _ _ _).trans (congrArg (homMk (yonedaEdge g) ≫ ·) ?_)
  exact (congrArg (· ≫ φ.hom) hη').trans ((Category.assoc _ _ _).trans
    ((congrArg (homMk η ≫ ·) φ.inv_hom_id).trans (Category.comp_id _)))

omit [C.Quasicategory] in
/-- The vertex `i` of `Δ¹` is the face opposite to the vertex `j ≠ i`. -/
private theorem vertex_eq_yonedaEquiv_δ (i j : Fin 2) (h : i = j.rev) :
    stdSimplex.obj₀Equiv.symm i =
      SSet.yonedaEquiv (stdSimplex.δ j : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
  subst h
  apply stdSimplex.obj₀Equiv.injective
  fin_cases j <;> rfl

/-- **A locally surjective monomorphism of sheaves is an equivalence.** It is a local equivalence
(`IsLocallySurjective.isLocalEquivalence_of_isMonomorphism`), and a local equivalence between local
objects is an equivalence. -/
theorem IsLocallySurjective.isIso_homMk_of_isMonomorphism {F' F : (presheaves C) _⦋0⦌}
    {m : (presheaves C).Edge F' F} (hm : IsLocallySurjective J m) (hmono : IsMonomorphism m)
    (hF' : F' ∈ (sheavesOnSite J).obj (op ⦋0⦌)) (hF : F ∈ (sheavesOnSite J).obj (op ⦋0⦌)) :
    IsIso (homMk m) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hs : edgeSource (SSet.yonedaEquiv.symm m.edge) = F' := by
    have h := congrArg SSet.yonedaEquiv (SSet.Edge.δ_one_yonedaEquiv_symm m)
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h
    refine Eq.trans ?_ h
    exact congrArg ((SSet.yonedaEquiv.symm m.edge).app (op ⦋0⦌))
      (vertex_eq_yonedaEquiv_δ 0 1 rfl)
  have ht : edgeTarget (SSet.yonedaEquiv.symm m.edge) = F := by
    have h := congrArg SSet.yonedaEquiv (SSet.Edge.δ_zero_yonedaEquiv_symm m)
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp] at h
    refine Eq.trans ?_ h
    exact congrArg ((SSet.yonedaEquiv.symm m.edge).app (op ⦋0⦌))
      (vertex_eq_yonedaEquiv_δ 1 0 rfl)
  have he := isEquivalenceEdge_of_isSEquivalence (hm.isLocalEquivalence_of_isMonomorphism hmono)
    (by rw [hs]; exact (mem_sheavesOnSite_iff J F').1 hF')
    (by rw [ht]; exact (mem_sheavesOnSite_iff J F).1 hF)
  exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) he

variable {X : SSet.{u + 1}} [X.Quasicategory] {F : presheaves C ⟶ X} {G : X ⟶ presheaves C}

open LeanFormalizations.Quasicategories hiding IsWeaklyContractible

/-- **The local-equivalence step of HTT Proposition 6.4.3.6.** In the situation of HTT Proposition
6.2.4.6(2), let `p : Y → Z` be an effective epimorphism of `X`, let `m : A → B` be a monomorphism of
presheaves whose source `A` is a sheaf for the canonical topology, and let `φ : G(Z) ≃ B` be an
equivalence such that `G(p)` followed by `φ` factors through `m`. Then `m` is an equivalence. Indeed
`G(p)` is locally surjective (`isLocallySurjective_map_rightAdjoint`), hence so is `m`; and `B` is a
sheaf because `G(Z)` is one, by HTT Proposition 6.2.4.6(1) (`rightAdjoint_mem_sheavesOnSite`). For
the printed statement, with `m : A → G(Z)`, take `φ` to be the identity. -/
theorem isIso_homMk_of_isMonomorphism_of_comp_eq_map (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    {Y Z : X _⦋0⦌} {p : X.Edge Y Z} (hp : IsEffectiveEpimorphism p) {A B : (presheaves C) _⦋0⦌}
    {m : (presheaves C).Edge A B} (hm : IsMonomorphism m)
    (φ : HomotopyCategory.mk (G.app (op ⦋0⦌) Z) ≅ HomotopyCategory.mk B)
    {k : HomotopyCategory.mk (G.app (op ⦋0⦌) Y) ⟶ HomotopyCategory.mk A}
    (hk : k ≫ homMk m = homMk (p.map G) ≫ φ.hom)
    (hA : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    IsIso (homMk m) :=
  ((isLocallySurjective_map_rightAdjoint adj hC hf hUniv hColim hff hgen hp).of_comp_eq_comp_iso
    φ hk).isIso_homMk_of_isMonomorphism hm hA
    ((GrothendieckSiteSheaves.mem_sheavesOnSite_iff_of_iso _ φ).1
      (rightAdjoint_mem_sheavesOnSite adj hC hf hUniv hColim Z))

open CechTruncation in
/-- **The realization step of HTT Proposition 6.4.3.6.** In the situation of HTT Proposition
6.2.4.6(2), let `G` be fully faithful, let `X` have finite limits, and suppose that every
`n`-efficient groupoid object of `X` is effective (assumption (iv) of the proposition). Let `A` be
an `(n - 1)`-truncated sheaf for the canonical topology and `p : G(U) → A` an effective
epimorphism of presheaves, with a Čech nerve `V` whose term `V₁ = G(U) ×_A G(U)` lies in the
essential image of `G`. Then `A` lies in the essential image of `G`.

The proof follows the printed one. `V.forget` is an `n`-efficient groupoid object
(`IsCechNerve.isNEfficientGroupoid_forget`) which lifts to an `n`-efficient groupoid object `Q` of
`X` (`IsNEfficientGroupoid.exists_lift`). Its realization `W` is a Čech nerve of an effective
epimorphism `q : Q₀ → W₋₁`, and `G ∘ W` is a Čech nerve which moves to a Čech nerve `W'` with
underlying simplicial object `V.forget`
(`AugmentedSimplicialObjectIn.exists_forget_eq_of_areHomotopic`).
The colimit cone of `V`, with apex `A`, maps to the cone of `W'`; the comparison `t : A → W'₋₁` is a
monomorphism by HTT Proposition 6.2.3.4 (`CechTruncation.isTruncation_of_isCechNerveOf`), and
`G(q)` factors through `t` up to the equivalence `G(W₋₁) ≃ W'₋₁`. So `t` is an equivalence
(`isIso_homMk_of_isMonomorphism_of_comp_eq_map`), and `A ≃ G(W₋₁)`. -/
theorem essentialImageProperty_of_isEffectiveEpimorphism (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {n : ℕ}
    (heff : ∀ Q : SimplicialObjectIn X, IsNEfficientGroupoid n Q → IsEffectiveGroupoid Q)
    {U : X _⦋0⦌} {A : (presheaves C) _⦋0⦌} {p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A}
    (hp : IsEffectiveEpimorphism p) (hA : IsTruncatedObject ((n : ℤ) - 1) A)
    (hAsh : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌))
    (hR : ∃ V : AugmentedSimplicialObjectIn (presheaves C), IsCechNerveOf V p ∧
      essentialImageProperty G (HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 1)))) :
    essentialImageProperty G (HomotopyCategory.mk A) := by
  let P := presheaves C
  have hG : IsLeftExact G := IsQuasicategoryLeftAdjoint.isLeftExact_right adj hX
  obtain ⟨V, hV, hV₁⟩ := hR
  -- Step 1: the Čech nerve of `p` lifts to an `n`-efficient groupoid object `Q` of `X`.
  have hVeff : IsNEfficientGroupoid n V.forget :=
    hV.1.isNEfficientGroupoid_forget (by rw [hV.augmentation]; exact hA)
  have hV₀ : essentialImageProperty G
      (HomotopyCategory.mk (SSet.yonedaEquiv (V.forget.degree 0))) := by
    rw [hV.degree_zero]
    exact ⟨HomotopyCategory.mk U, ⟨Iso.refl _⟩⟩
  obtain ⟨Q, hQV, hQ⟩ := hVeff.exists_lift hX hG hGff hV₀ hV₁
  -- Step 2: `Q` is effective; its realization `W` is a Čech nerve of `q : Q₀ → W₋₁`.
  obtain ⟨W, ⟨hWQ, hWcol⟩, hWcech⟩ := heff Q hQ
  let a : augmentedSimplicialObjectIndex.{u + 1}.Edge _ _ := SSet.Edge.mk' augmentationEdge
  let q : X.Edge _ _ := a.map W
  have hWq : IsCechNerveOf W q := ⟨hWcech, rfl⟩
  have hq : IsEffectiveEpimorphism q := ⟨W, hWq, hWcol⟩
  have hGW : IsCechNerveOf (W ≫ G) (q.map G) := hWq.comp_of_isLeftExact hG
  -- Step 3: move `G ∘ W` to a Čech nerve `W'` with underlying simplicial object `V.forget`.
  have hforget : AreHomotopic (AugmentedSimplicialObjectIn.forget (W ≫ G)) V.forget := by
    have : AugmentedSimplicialObjectIn.forget (W ≫ G) = W.forget ≫ G :=
      (Category.assoc _ _ _).symm
    rw [this, hWQ]
    exact hQV
  obtain ⟨W', hW'V, hGWW'⟩ :=
    AugmentedSimplicialObjectIn.exists_forget_eq_of_areHomotopic (W ≫ G) hforget
  let b : P.Edge _ _ := a.map W'
  have hW'b : IsCechNerveOf W' b := ⟨hGW.1.of_areHomotopic hGWW', rfl⟩
  -- Step 4: the diagram `Φ` from the colimit cone of `V` with apex `A` to the cone of `W'`.
  have hψ : IsColimitDiagram (augmentedSimplicialObjectConeEquiv P V) :=
    hp.isSimplicialResolution hV
  obtain ⟨Φ, hΦin, hΦout⟩ := exists_of_isColimitDiagram hψ
    (augmentedSimplicialObjectConeEquiv P W')
    (by rw [augmentedSimplicialObjectConeEquiv_inl, augmentedSimplicialObjectConeEquiv_inl, hW'V])
  have hΦ : IsColimitDiagram (simplicialJoinInl _ Δ[0] ≫ Φ) := by
    rw [hΦin]
    exact hψ
  have := ProductPreservingLocalization.small_simplexCategoryNerve_op.{u}
  have hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u + 1}).op P :=
    functorSpaces_hasSmallUniversalColimits _ _
  have hCol : ∀ d : (simplexCategoryNerve.{u + 1}).op ⟶ P, ∃ c, IsInfinityColimit d c := by
    intro d
    obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSpaces d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 (by rwa [Equiv.apply_symm_apply])⟩
  -- Step 5: the apex edge `t : A → W'₋₁` is a monomorphism (HTT Proposition 6.2.3.4).
  obtain ⟨hmono, -⟩ := isTruncation_of_isCechNerveOf hU hCol hW'b hΦ hΦout
  have ht : IsMonomorphism (apexEdgeToTarget Φ) :=
    isMonomorphism_of_edge_eq (e := SSet.Edge.mk' (SSet.yonedaEquiv (apexEdge Φ))) rfl
      ((isTruncatedObject_apex_iff Φ).1 hmono)
  -- Step 6: the triangle `b ≃ t ∘ k₁`.
  obtain ⟨e⟩ := (nonempty_edge_apex_iff hΦ hmono).1 ⟨SSet.Edge.id _⟩
  obtain ⟨hT, hbase⟩ := base_degreeVertex_zero_eq_overcategoryVertex_of_isCechNerveOf hW'b hΦout
  rw [hbase, apex_eq_overcategoryVertex] at e
  obtain ⟨k₁, hk₁⟩ := exists_comp_eq_of_edge_overcategoryVertex e
  -- Step 7: naturality of `G ∘ W ≃ W'` at the augmentation edge.
  obtain ⟨θ⟩ := AreHomotopic.nonempty_mapHomotopyCategory_iso hGWW'
  have hnat := θ.hom.naturality (homMk a)
  rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at hnat
  -- Step 8: the source of `t` is `A`.
  have hsrc : P.δ 1 (SSet.yonedaEquiv (apexEdge Φ)) = A := by
    have h1 : stdSimplex.δ 1 ≫ apexEdge Φ =
        simplicialJoinInr _ Δ[0] ≫ augmentedSimplicialObjectConeEquiv P V := by
      rw [apexEdge, ← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ 1),
        δ_one_comp_joinEdge, Category.assoc, hΦin]
    rw [← stdSimplex.yonedaEquiv_δ_comp, h1, augmentedSimplicialObjectConeEquiv_inr,
      AugmentedSimplicialObjectIn.augmentationVertex, simplicialObjectAugmentationPoint,
      SSet.yonedaEquiv_comp]
    exact hV.augmentation
  let t : P.Edge A (target Φ) := (apexEdgeToTarget Φ).ofEq hsrc rfl
  have ht' : IsMonomorphism t := isMonomorphism_of_edge_eq (e := apexEdgeToTarget Φ) rfl ht
  let I := augmentedSimplicialObjectIndex.{u + 1}
  let θ₀ : HomotopyCategory.mk (G.app (op ⦋0⦌) (W.app (op ⦋0⦌) (I.δ 1 augmentationEdge))) ≅
      HomotopyCategory.mk (W'.app (op ⦋0⦌) (I.δ 1 augmentationEdge)) :=
    θ.app (HomotopyCategory.mk (I.δ 1 augmentationEdge))
  let θ₁ : HomotopyCategory.mk (G.app (op ⦋0⦌) (W.app (op ⦋0⦌) (I.δ 0 augmentationEdge))) ≅
      HomotopyCategory.mk (W'.app (op ⦋0⦌) (I.δ 0 augmentationEdge)) :=
    θ.app (HomotopyCategory.mk (I.δ 0 augmentationEdge))
  have hnat' : homMk (q.map G) ≫ θ₁.hom = θ₀.hom ≫ homMk b := hnat
  let φ := θ₁ ≪≫ eqToIso (congrArg HomotopyCategory.mk hT)
  have h1 := LeanFormalizations.Quasicategories.homMk_ofEq (apexEdgeToTarget Φ) hsrc rfl
  have h2 := LeanFormalizations.Quasicategories.homMk_ofEq b rfl hT
  rw [eqToHom_refl, Category.comp_id] at h1
  rw [eqToHom_refl, Category.id_comp] at h2
  have hk : (θ₀.hom ≫ k₁ ≫ eqToHom (congrArg HomotopyCategory.mk hsrc)) ≫ homMk t =
      homMk (q.map G) ≫ φ.hom := by
    calc (θ₀.hom ≫ k₁ ≫ eqToHom (congrArg HomotopyCategory.mk hsrc)) ≫ homMk t
        = θ₀.hom ≫ k₁ ≫ (eqToHom (congrArg HomotopyCategory.mk hsrc) ≫ homMk t) := by
          simp only [Category.assoc]
      _ = θ₀.hom ≫ homMk b ≫ eqToHom (congrArg HomotopyCategory.mk hT) := by
          rw [h1, hk₁, h2]
      _ = (homMk (q.map G) ≫ θ₁.hom) ≫ eqToHom (congrArg HomotopyCategory.mk hT) := by
          rw [hnat', Category.assoc]
      _ = homMk (q.map G) ≫ φ.hom := Category.assoc _ _ _
  have hiso := isIso_homMk_of_isMonomorphism_of_comp_eq_map adj hC hf hUniv hColim hff hgen
    hq ht' φ hk hAsh
  exact ⟨HomotopyCategory.mk (W.app (op ⦋0⦌) (I.δ 0 augmentationEdge)),
    ⟨φ ≪≫ (asIso (homMk t)).symm⟩⟩

/-! ### The induction on the truncation degree -/

/-- Sheaves are stable under finite limits in presheaves. -/
theorem isStableUnderFiniteLimits_mem_sheavesOnSite (J : InfinityGrothendieckTopology C) :
    IsStableUnderFiniteLimits (fun F : (presheaves C).HomotopyCategory ↦
      HomotopyCategory.objEquiv F ∈ (sheavesOnSite J).obj (op ⦋0⦌)) := by
  intro K _ q hq h
  exact (mem_sheavesOnSite_iff J _).2 (isStableUnderFiniteLimits_isSheafObj J q hq
    fun k ↦ (mem_sheavesOnSite_iff J _).1 (h k))


/-- **The induction on the truncation degree in HTT Proposition 6.4.3.6.** In the situation of
`essentialImageProperty_of_isEffectiveEpimorphism`, suppose moreover that

* `G` takes `(n - 1)`-truncated values (`hGtrunc`; in the printed proof, `X` is equivalent to an
  `n`-category by HTT Proposition 6.4.3.4 and `G` is left exact),
* every `(n - 1)`-truncated canonical sheaf `A` admits an effective epimorphism `G(U) → A`
  (`hcover`; in the printed proof, from the coproduct of representables), and
* the kernel-pair step of the printed proof (`hker`): for a `k`-truncated map `f : A → G(Y)` with
  `k ≥ -1` and a Čech nerve `V` of `p : G(U) → A`, the term `V₁ = G(U) ×_A G(U)` has a
  `(k - 1)`-truncated map to a value of `G`. In the printed proof this is the base change
  `U ×_A U → U ×_Y U` of the `(k - 1)`-truncated diagonal `A → A ×_Y A` (HTT Lemma 5.5.6.15), with
  `G(U ×_Y U) ≃ G(U) ×_{G(Y)} G(U)`.

Then every `(n - 1)`-truncated canonical sheaf `A` with a `k`-truncated map `f : A → G(Y)`, for
`-2 ≤ k ≤ n - 1`, lies in the essential image of `G`. The induction is on `k`. For `k = -2` the
map `f` is an equivalence. In the inductive step, `V₁` is an `(n - 1)`-truncated canonical sheaf
(`IsCechNerve.prop_degree_one_of_isStableUnderFiniteLimits`) with a `(k - 1)`-truncated map to a
value of `G`, so it lies in the essential image, and
`essentialImageProperty_of_isEffectiveEpimorphism` applies. -/
theorem essentialImageProperty_of_isTruncatedMorphism (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {n : ℕ}
    (heff : ∀ Q : SimplicialObjectIn X, IsNEfficientGroupoid n Q → IsEffectiveGroupoid Q)
    (hGtrunc : ∀ x : X _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) (G.app (op ⦋0⦌) x))
    (hcover : ∀ A : (presheaves C) _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) A →
      A ∈ (sheavesOnSite
        (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌) →
      ∃ (U : X _⦋0⦌) (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A), IsEffectiveEpimorphism p)
    (hker : ∀ {k : ℤ}, -1 ≤ k → ∀ {A : (presheaves C) _⦋0⦌} {Y U : X _⦋0⦌}
      (f : (presheaves C).Edge A (G.app (op ⦋0⦌) Y)), IsTruncatedMorphism k f →
      ∀ (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A)
        (V : AugmentedSimplicialObjectIn (presheaves C)), IsCechNerveOf V p →
        ∃ (Y' : X _⦋0⦌) (g : (presheaves C).Edge (SSet.yonedaEquiv (V.forget.degree 1))
          (G.app (op ⦋0⦌) Y')), IsTruncatedMorphism (k - 1) g)
    {k : ℤ} (hk : -2 ≤ k) (hkn : k ≤ (n : ℤ) - 1) {A : (presheaves C) _⦋0⦌}
    (hA : IsTruncatedObject ((n : ℤ) - 1) A)
    (hAsh : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌))
    {Y : X _⦋0⦌} (f : (presheaves C).Edge A (G.app (op ⦋0⦌) Y)) (hfk : IsTruncatedMorphism k f) :
    essentialImageProperty G (HomotopyCategory.mk A) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) - 2 := ⟨(k + 2).toNat, by omega⟩
  clear hk
  induction m generalizing A Y with
  | zero =>
    rw [Nat.cast_zero, zero_sub] at hfk
    have := (isTruncatedMorphism_neg_two_iff_isIso f).1 hfk
    exact ⟨HomotopyCategory.mk Y, ⟨(asIso (homMk f)).symm⟩⟩
  | succ m ih =>
    obtain ⟨U, p, hp⟩ := hcover A hA hAsh
    obtain ⟨V, hV⟩ := exists_isCechNerveOf_functorSpaces p
    obtain ⟨Y', g, hg⟩ := hker (by omega) f hfk p V hV
    rw [show ((m + 1 : ℕ) : ℤ) - 2 - 1 = (m : ℤ) - 2 by push_cast; ring] at hg
    have hV₁t : IsTruncatedObject ((n : ℤ) - 1) (SSet.yonedaEquiv (V.forget.degree 1)) :=
      (isTruncatedObject_source_iff_isTruncatedMorphism (hGtrunc Y') g).2 (hg.mono (by omega))
    have hV₁s : SSet.yonedaEquiv (V.forget.degree 1) ∈ (sheavesOnSite
        (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj
          (op ⦋0⦌) := by
      have hdeg (j : ℕ) : SSet.yonedaEquiv (V.forget.degree j) =
          V.app (op ⦋0⦌) (augmentedSimplexVertex j) := by
        rw [AugmentedSimplicialObjectIn.forget_degree]
        rfl
      rw [hdeg 1]
      refine IsCechNerve.prop_degree_one_of_isStableUnderFiniteLimits
        (isStableUnderFiniteLimits_mem_sheavesOnSite _) hV.1 ?_ ?_
      · change V.app (op ⦋0⦌) (augmentedSimplexVertex 0) ∈ _
        rw [← hdeg 0, hV.degree_zero]
        exact rightAdjoint_mem_sheavesOnSite adj hC hf hUniv hColim U
      · change V.app (op ⦋0⦌) augmentedEmptyVertex ∈ _
        rw [hV.augmentation]
        exact hAsh
    exact essentialImageProperty_of_isEffectiveEpimorphism adj hC hf hUniv hColim hff hgen hGff hX
      heff hp hA hAsh ⟨V, hV, ih hV₁t hV₁s g (by omega) hg⟩

/-- **The conclusion of the induction in HTT Proposition 6.4.3.6.** Under the hypotheses of
`essentialImageProperty_of_isTruncatedMorphism`, every `(n - 1)`-truncated sheaf for the canonical
topology lies in the essential image of `G`. Take `k = n - 1` and `Y` a final object of `X`, whose
image is a final object of presheaves. -/
theorem essentialImageProperty_of_isTruncatedObject (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {n : ℕ}
    (heff : ∀ Q : SimplicialObjectIn X, IsNEfficientGroupoid n Q → IsEffectiveGroupoid Q)
    (hGtrunc : ∀ x : X _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) (G.app (op ⦋0⦌) x))
    (hcover : ∀ A : (presheaves C) _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) A →
      A ∈ (sheavesOnSite
        (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌) →
      ∃ (U : X _⦋0⦌) (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A), IsEffectiveEpimorphism p)
    (hker : ∀ {k : ℤ}, -1 ≤ k → ∀ {A : (presheaves C) _⦋0⦌} {Y U : X _⦋0⦌}
      (f : (presheaves C).Edge A (G.app (op ⦋0⦌) Y)), IsTruncatedMorphism k f →
      ∀ (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A)
        (V : AugmentedSimplicialObjectIn (presheaves C)), IsCechNerveOf V p →
        ∃ (Y' : X _⦋0⦌) (g : (presheaves C).Edge (SSet.yonedaEquiv (V.forget.degree 1))
          (G.app (op ⦋0⦌) Y')), IsTruncatedMorphism (k - 1) g)
    {A : (presheaves C) _⦋0⦌} (hA : IsTruncatedObject ((n : ℤ) - 1) A)
    (hAsh : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    essentialImageProperty G (HomotopyCategory.mk A) := by
  obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op' hX
  have hGt : IsTruncatedObject (-2) (G.app (op ⦋0⦌) t) :=
    (isTruncatedObject_neg_two_iff_isFinal _).2
      ((IsQuasicategoryLeftAdjoint.isLeftExact_right adj hX).isFinal_image ht)
  obtain ⟨f⟩ := (isFinal_iff_forall_nonempty_edge_of_isTruncatedObject (hGt.mono (by norm_num))).1
    ((isTruncatedObject_neg_two_iff_isFinal _).1 hGt) A
  exact essentialImageProperty_of_isTruncatedMorphism adj hC hf hUniv hColim hff hgen hGff hX heff
    hGtrunc hcover hker (by omega) le_rfl hA hAsh f
    ((isTruncatedObject_source_iff_isTruncatedMorphism (hGt.mono (by omega)) f).1 hA)


end SiteSheaves

end

end HigherToposTheory
