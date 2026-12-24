module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter7.ClosedSubtoposLocalization
public import HigherToposTheory.Chapter7.LeftAdjointableReflections

import HigherToposTheory.Chapter4.FullSubcategoryIsofibration
import HigherToposTheory.Chapter6.GeometricMorphismUniqueness
import HigherToposTheory.Chapter7.AdjunctionFullSubcategories
import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.LeftAdjointableFullSubcategories
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos

/-!
# Pullback of closed subtopoi along a geometric morphism

Let `π_* : X ⟶ Y` be a geometric morphism of ∞-topoi with left exact left adjoint `π^*`, and let `U`
be an object of `Y`.
[HTT Proposition 7.3.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=780) (April 9, 2017,
printed pp. 762–763) states that `π_*` restricts to a geometric morphism of closed subtopoi
`X/π^*U ⟶ Y/U`, and that the square
```
X/π^*U ---> Y/U
  |          |
  v          v
  X  ----->  Y
```
is left adjointable and exhibits `X/π^*U` as the fiber product of `X` and `Y/U` over `Y` in the
∞-category `RTop` of ∞-topoi and geometric morphisms. In the printed statement the roles of `X` and
`Y` are exchanged in two places: `U` is an element of `Sub(1_Y)`, and `π^*` is a map from `Sub(1_Y)`
to `Sub(1_X)`.

* `range_closedSubtopos_ι_comp_rightAdjoint_le`, `range_closedSubtopos_ι_comp_isLeftExact_le`: `π_*`
  maps `X/π^*U` into `Y/U`, and `π^*` maps `Y/U` into `X/π^*U`. The restrictions are
  `closedSubtoposDirectImage` and `closedSubtoposInverseImage`.
* `isQuasicategoryLeftAdjoint_closedSubtoposInverseImage`, `isLeftExact_closedSubtoposInverseImage`,
  `isGeometricMorphism_closedSubtoposDirectImage`: the restrictions form a geometric morphism.
* `isLeftAdjointableSquare_closedSubtopos`: the square is left adjointable.
* `isPullback_geometricMorphisms_closedSubtopos`: for every ∞-topos `Z` the square of the
  ∞-categories `Fun_*(Z, -)` of geometric morphisms is a pullback of simplicial sets. It is also a
  homotopy pullback of ∞-categories (`isJoyalHomotopyCartesian_geometricMorphisms_closedSubtopos`),
  and the square of the largest Kan complexes `[Z, -]` is homotopy Cartesian
  (`isHomotopyCartesian_equivalenceCore_geometricMorphisms_closedSubtopos`).
* `exists_geometricMorphism_closedSubtopos_iff`: so a geometric morphism `φ_* : Z ⟶ X` factors
  through `X/π^*U` if and only if `π_* φ_*` factors through `Y/U`.
* `subterminalClassMap`: the map `π^* : Sub(1_Y) ⟶ Sub(1_X)` of partially ordered sets.
* `exists_closedSubtoposSquare`: these statements together, for `U` in `Sub(1_Y)`.

Apart from the last two items, `U` is an arbitrary object of `Y`; the proof does not use that `U` is
subterminal.

## Proof

We follow HTT. If `x` is trivial on `π^*U` and there is an arrow `V ⟶ U`, then `Map(V, π_* x)` is
equivalent to `Map(π^*V, x)`, which is contractible. That `π^*` preserves trivial objects follows
from [HTT Lemma 7.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=777), which
characterizes them by a product cone. For the pullback,
[HTT Lemma 7.3.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=779) identifies the
vertical functors with inclusions of full subcategories, and `φ_*` belongs to `Fun_*(Z, X/π^*U)` if
and only if `φ^* π^* U` is initial, that is, if `π_* φ_*` belongs to `Fun_*(Z, Y/U)`. These full
subcategories are closed under equivalence, so the inclusions are categorical fibrations, and Kan
fibrations on the largest Kan complexes. So the strict pullbacks are homotopy pullbacks.

## What is missing for the fiber product in `RTop`

HTT concludes with
[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275): a square in the
coherent nerve of a simplicial category with Kan mapping complexes is a pullback if and only if the
squares of mapping complexes out of every object are homotopy Cartesian.
`isHomotopyCartesian_equivalenceCore_geometricMorphisms_closedSubtopos` proves the condition on the
squares. The passage to `RTop` still needs

1. the ∞-category `RTop`
   ([HTT Definition 6.3.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)),
2. the square above as a square in `RTop`, and the identification of the mapping spaces of `RTop`
   with the Kan complexes `[Z, X]`, compatibly with composition,
3. Theorem 4.2.4.1 for this square. `HigherToposTheory.Chapter4.StrictKanPullbacks` has only the
   case of a strict pullback square in the simplicial category of Kan complexes.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (fibration_equivalenceCoreMap_of_quasicategoryIsofibrations
  isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations leftMappingSpace)
open scoped Simplicial

universe u

namespace HigherToposTheory.ClosedSubtoposPullback

noncomputable section

open ClosedComplementLocality ClosedComplementSubtopos ClosedSubtoposLocalization

/-! ### The two functors between the closed subtopoi -/

section Functors

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {πL : Y ⟶ X} {πR : X ⟶ Y}

/-- If `x` is trivial on `π^* U`, then `π_* x` is trivial on `U`, for every adjunction
`π^* ⊣ π_*`. -/
theorem isTrivialOn_rightAdjoint (adj : IsQuasicategoryLeftAdjoint πL πR) {U : Y _⦋0⦌} {x : X _⦋0⦌}
    (hx : isTrivialOn X (πL.app (op ⦋0⦌) U) (HomotopyCategory.mk x)) :
    isTrivialOn Y U (HomotopyCategory.mk (πR.app (op ⦋0⦌) x)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj
  rintro V ⟨e⟩
  exact (isWeaklyContractible_leftMappingSpace_adjunction_iff η hη V x).2 (hx _ ⟨e.map πL⟩)

/-- If `y` is trivial on `U`, then `F y` is trivial on `F U`, for every left exact functor `F`. The
proof uses HTT Lemma 7.3.2.4(3): `y` is trivial on `U` if and only if `U` is the product of `U` and
`y`. -/
theorem isTrivialOn_map_of_isLeftExact (hL : IsLeftExact πL) {U y : Y _⦋0⦌}
    (hy : isTrivialOn Y U (HomotopyCategory.mk y)) :
    isTrivialOn X (πL.app (op ⦋0⦌) U) (HomotopyCategory.mk (πL.app (op ⦋0⦌) y)) := by
  obtain ⟨g, hg⟩ := (ClosedComplementSubtopos.isTrivialOn_iff_exists_originalProductCone U y).1 hy
  exact (ClosedComplementSubtopos.isTrivialOn_iff_exists_originalProductCone _ _).2 ⟨g.map πL,
    (isLimitDiagram_originalProductCone_map_iff g πL).1
      (hL.isLimitDiagram_postcomp inferInstance hg)⟩

/-- `π_*` maps `X/π^*U` into `Y/U`. -/
theorem range_closedSubtopos_ι_comp_rightAdjoint_le (adj : IsQuasicategoryLeftAdjoint πL πR)
    (U : Y _⦋0⦌) :
    Subcomplex.range ((closedSubtopos X (πL.app (op ⦋0⦌) U)).ι ≫ πR) ≤ closedSubtopos Y U :=
  range_le_fullSubcategory_of_vertices _ _ fun x ↦
    isTrivialOn_rightAdjoint adj ((mem_fullSubcategory_obj_zero _ _).1 x.2)

/-- A left exact functor `F : Y ⟶ X` maps `Y/U` into `X/F U`. -/
theorem range_closedSubtopos_ι_comp_isLeftExact_le (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    Subcomplex.range ((closedSubtopos Y U).ι ≫ πL) ≤ closedSubtopos X (πL.app (op ⦋0⦌) U) :=
  range_le_fullSubcategory_of_vertices _ _ fun y ↦
    isTrivialOn_map_of_isLeftExact hL ((mem_fullSubcategory_obj_zero _ _).1 y.2)

/-- The restriction `X/π^*U ⟶ Y/U` of the direct image functor `π_*`. -/
@[expose] def closedSubtoposDirectImage (adj : IsQuasicategoryLeftAdjoint πL πR) (U : Y _⦋0⦌) :
    (closedSubtopos X (πL.app (op ⦋0⦌) U) : SSet.{u}) ⟶ (closedSubtopos Y U : SSet.{u}) :=
  Subcomplex.lift _ (range_closedSubtopos_ι_comp_rightAdjoint_le adj U)

/-- The restriction `Y/U ⟶ X/π^*U` of the inverse image functor `π^*`. -/
@[expose] def closedSubtoposInverseImage (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    (closedSubtopos Y U : SSet.{u}) ⟶ (closedSubtopos X (πL.app (op ⦋0⦌) U) : SSet.{u}) :=
  Subcomplex.lift _ (range_closedSubtopos_ι_comp_isLeftExact_le hL U)

/-- The square of the direct image functors commutes strictly. -/
@[reassoc (attr := simp)]
theorem closedSubtoposDirectImage_ι (adj : IsQuasicategoryLeftAdjoint πL πR) (U : Y _⦋0⦌) :
    closedSubtoposDirectImage adj U ≫ (closedSubtopos Y U).ι =
      (closedSubtopos X (πL.app (op ⦋0⦌) U)).ι ≫ πR :=
  Subcomplex.lift_ι _ _

/-- The square of the inverse image functors commutes strictly. -/
@[reassoc (attr := simp)]
theorem closedSubtoposInverseImage_ι (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    closedSubtoposInverseImage hL U ≫ (closedSubtopos X (πL.app (op ⦋0⦌) U)).ι =
      (closedSubtopos Y U).ι ≫ πL :=
  Subcomplex.lift_ι _ _

/-- The functor `π^* : Y/U ⟶ X/π^*U` is left adjoint to `π_* : X/π^*U ⟶ Y/U`. -/
theorem isQuasicategoryLeftAdjoint_closedSubtoposInverseImage
    (adj : IsQuasicategoryLeftAdjoint πL πR) (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (closedSubtoposInverseImage hL U)
      (closedSubtoposDirectImage adj U) :=
  adj.fullSubcategories (closedSubtoposInverseImage_ι hL U) (closedSubtoposDirectImage_ι adj U)

/-- The functor `π^* : Y/U ⟶ X/π^*U` is left exact if `Y` has finite limits. -/
theorem isLeftExact_closedSubtoposInverseImage
    (hY : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (hL : IsLeftExact πL) (U : Y _⦋0⦌) : IsLeftExact (closedSubtoposInverseImage hL U) := by
  have hC : AdmitsFiniteColimits (closedSubtopos Y U : SSet.{u}).op :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦
      exists_isInfinityLimit_closedSubtopos U d (hY K _)
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hC _).2 fun K hK q hq ↦ ?_
  refine isLimitDiagram_of_comp_closedSubtopos_ι _ _ ?_
  rw [Category.assoc, closedSubtoposInverseImage_ι]
  exact (isLeftExact_comp (isLeftExact_closedSubtopos_ι U hY) hL).isLimitDiagram_postcomp hK hq

/-- **HTT Proposition 7.3.2.12, geometric morphism.** If `π_*` is a geometric morphism with left
exact left adjoint `π^*`, then `π_* : X/π^*U ⟶ Y/U` is a geometric morphism. -/
theorem isGeometricMorphism_closedSubtoposDirectImage
    (hY : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (adj : IsQuasicategoryLeftAdjoint πL πR) (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    IsGeometricMorphism (closedSubtoposDirectImage adj U) :=
  ⟨_, isQuasicategoryLeftAdjoint_closedSubtoposInverseImage adj hL U,
    isLeftExact_closedSubtoposInverseImage hY hL U⟩

/-- **HTT Proposition 7.3.2.12, left adjointability.** The square of the direct image functors
```
X/π^*U ---> Y/U
  |          |
  v          v
  X  ----->  Y
```
is left adjointable. This is the predicate of HTT Definition 7.3.1.2 for the strictly commutative
square: the horizontal functors have left adjoints, and the canonical transformation from
`Y/U ⟶ Y ⟶ X` to `Y/U ⟶ X/π^*U ⟶ X` is an isomorphism of functors between homotopy categories. The
proof uses that the square of the inverse image functors commutes. -/
theorem isLeftAdjointableSquare_closedSubtopos (adj : IsQuasicategoryLeftAdjoint πL πR)
    (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    IsLeftAdjointableSquare (strictSquareIso (closedSubtoposDirectImage_ι adj U)) :=
  isLeftAdjointableSquare_of_fullyFaithful_vertical (closedSubtopos_inclusion_isFullyFaithful _)
    (closedSubtopos_inclusion_isFullyFaithful _) adj
    (isQuasicategoryLeftAdjoint_closedSubtoposInverseImage adj hL U)
    (closedSubtoposInverseImage_ι hL U ▸ AreHomotopic.refl _) _

end Functors

/-! ### Subterminal objects -/

section Subterminal

/-- The map `Sub(1_C) ⟶ Sub(1_D)` induced by a left exact functor `F : C ⟶ D`, where `C` has finite
limits. It is a map of partially ordered sets. -/
@[expose] def subterminalClassMap {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hF : IsLeftExact F)
    (hC : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ C), ∃ c, IsInfinityLimit d c) :
    SubterminalClass C →o SubterminalClass D where
  toFun := Quotient.map
    (fun u ↦ ⟨F.app (op ⦋0⦌) u.1, hF.isTruncatedObject_map (fun K _ p ↦ hC K p) (-1) u.2⟩)
    fun _ _ ⟨e⟩ ↦ ⟨(mapHomotopyCategory F).mapIso e⟩
  monotone' := by
    rintro ⟨u⟩ ⟨v⟩ h
    obtain ⟨e⟩ := (subterminalClassMk_le_iff u v).1 h
    exact (subterminalClassMk_le_iff _ _).2 ⟨e.map F⟩

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {πL : Y ⟶ X} {πR : X ⟶ Y}

@[simp]
theorem subterminalClassMap_mk (hF : IsLeftExact πL)
    (hY : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (u : SubterminalObject Y) :
    subterminalClassMap hF hY (subterminalClassMk u) = subterminalClassMk
      ⟨πL.app (op ⦋0⦌) u.1, hF.isTruncatedObject_map (fun K _ p ↦ hY K p) (-1) u.2⟩ :=
  rfl

/-- The closed subtopos of `X` at the class `π^* U`, for the class `U` of a subterminal object. -/
theorem closedSubtoposOfSubterminal_subterminalClassMap (hF : IsLeftExact πL)
    (hY : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (u : SubterminalObject Y) :
    closedSubtoposOfSubterminal X (subterminalClassMap hF hY (subterminalClassMk u)) =
      closedSubtopos X (πL.app (op ⦋0⦌) u.1) :=
  rfl

/-- Homotopic functors, in particular two left adjoints of `π_*`, induce the same map on classes of
subterminal objects. -/
theorem subterminalClassMap_eq_of_areHomotopic {F G : Y ⟶ X} (hF : IsLeftExact F)
    (hG : IsLeftExact G) (hY : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ Y), ∃ c, IsInfinityLimit d c)
    (h : AreHomotopic F G) : subterminalClassMap hF hY = subterminalClassMap hG hY := by
  ext U
  induction U using Quotient.inductionOn with
  | h u =>
    obtain ⟨e⟩ := h.nonempty_mapHomotopyCategory_iso
    exact (subterminalClassMk_eq_iff _ _).2 ⟨e.app (HomotopyCategory.mk u.1)⟩

end Subterminal

/-! ### The fiber product -/

section GeometricMorphisms

/-- The two descriptions of the vertices of `Fun(Z, Y)` as functors agree. -/
private theorem functorOfVertex_eq {Z Y : SSet.{u}} (f : ((ihom Z).obj Y) _⦋0⦌) :
    functorOfVertex f = functorSimplicialSetVertexEquiv Z Y f := by
  change _ = ((ρ_ Z).inv ≫ (𝟙 Z ⊗ₘ (stdSimplex.isTerminalObj₀.uniqueUpToIso
    CartesianMonoidalCategory.isTerminalTensorUnit).inv)) ≫
      ((ihom.adjunction Z).homEquiv (Δ[0] : SSet.{u}) Y).symm (SSet.yonedaEquiv.symm f) ≫ 𝟙 Y
  rw [Category.comp_id, functorOfVertex]
  congr 1

/-- Every geometric morphism is an object of the ∞-category of geometric morphisms. -/
theorem exists_functorOfVertex_eq {Z Y : SSet.{u}} {g : Z ⟶ Y}
    (hg : IsGeometricMorphism g) :
    ∃ f : (geometricMorphisms Z Y : SSet.{u}) _⦋0⦌, functorOfVertex f.1 = g := by
  have h : functorOfVertex ((functorSimplicialSetVertexEquiv Z Y).symm g) = g :=
    (functorOfVertex_eq _).trans (Equiv.apply_symm_apply _ _)
  exact ⟨⟨_, (mem_fullSubcategory_obj_zero _ _).2 (h.symm ▸ hg)⟩, h⟩

/-- Composition with a geometric morphism `f_* : X ⟶ Y` as a functor
`Fun_*(Z, X) ⟶ Fun_*(Z, Y)`. -/
@[expose] def geometricMorphismsPostcomp (Z : SSet.{u}) {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsGeometricMorphism f) :
    (geometricMorphisms Z X : SSet.{u}) ⟶ (geometricMorphisms Z Y : SSet.{u}) :=
  Subcomplex.lift ((geometricMorphisms Z X).ι ≫ (ihom Z).map f)
    (range_le_fullSubcategory_of_vertices _ _ fun g ↦ by
      change IsGeometricMorphism (functorOfVertex (((ihom Z).map f).app (op ⦋0⦌) g.1))
      rw [functorOfVertex_ihom_map]
      exact isGeometricMorphism_comp ((mem_fullSubcategory_obj_zero _ _).1 g.2) hf)

@[reassoc (attr := simp)]
theorem geometricMorphismsPostcomp_ι (Z : SSet.{u}) {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsGeometricMorphism f) :
    geometricMorphismsPostcomp Z hf ≫ (geometricMorphisms Z Y).ι =
      (geometricMorphisms Z X).ι ≫ (ihom Z).map f :=
  Subcomplex.lift_ι _ _

/-- The functor `geometricMorphismsPostcomp` is `g ↦ g ≫ f` on objects. -/
theorem functorOfVertex_geometricMorphismsPostcomp {Z X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsGeometricMorphism f) (g : (geometricMorphisms Z X : SSet.{u}) _⦋0⦌) :
    functorOfVertex ((geometricMorphismsPostcomp Z hf).app (op ⦋0⦌) g).1 =
      functorOfVertex g.1 ≫ f :=
  functorOfVertex_ihom_map f g.1

/-- Composition with `f` and then with `g` is composition with `f ≫ g`. -/
theorem geometricMorphismsPostcomp_comp (Z : SSet.{u}) {W X Y : SSet.{u}} {f : W ⟶ X} {g : X ⟶ Y}
    (hf : IsGeometricMorphism f) (hg : IsGeometricMorphism g) :
    geometricMorphismsPostcomp Z hf ≫ geometricMorphismsPostcomp Z hg =
      geometricMorphismsPostcomp Z (isGeometricMorphism_comp hf hg) := by
  rw [← cancel_mono (geometricMorphisms Z Y).ι]
  simp [Functor.map_comp]

/-- A strictly commutative square of geometric morphisms induces a strictly commutative square of
∞-categories of geometric morphisms out of `Z`. -/
theorem commSq_geometricMorphismsPostcomp (Z : SSet.{u}) {W X Y V : SSet.{u}} {a : W ⟶ X}
    {b : W ⟶ Y} {c : X ⟶ V} {d : Y ⟶ V} (ha : IsGeometricMorphism a) (hb : IsGeometricMorphism b)
    (hc : IsGeometricMorphism c) (hd : IsGeometricMorphism d) (h : a ≫ c = b ≫ d) :
    CommSq (geometricMorphismsPostcomp Z ha) (geometricMorphismsPostcomp Z hb)
      (geometricMorphismsPostcomp Z hc) (geometricMorphismsPostcomp Z hd) :=
  ⟨by simp only [geometricMorphismsPostcomp_comp, h]⟩

/-- A square of simplicial sets is a pullback if its vertical maps are, up to isomorphism, the
inclusions of a subcomplex and of its preimage. -/
private theorem isPullback_of_iso_preimage {P G A S : SSet.{u}} {t : P ⟶ A} {l : P ⟶ G}
    {r : A ⟶ S} {b : G ⟶ S} (sq : CommSq t l r b) {B : S.Subcomplex} {B' : G.Subcomplex}
    (hB : B.preimage b = B') (e : A ≅ (B : SSet.{u})) (he : e.hom ≫ B.ι = r)
    (e' : P ≅ (B' : SSet.{u})) (he' : e'.hom ≫ B'.ι = l) : IsPullback t l r b := by
  subst hB
  refine IsPullback.of_iso (Subcomplex.isPullback_fromPreimage B b) e'.symm e.symm (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · have : Mono r := he ▸ inferInstance
    rw [← cancel_mono r, Category.assoc, Category.assoc, sq.w, ← he, ← he']
    simp
  · simp [← he']
  · simp [← he]
  · simp

/-- The preimage of a full subcategory is the full subcategory on the preimage of its objects. -/
private theorem preimage_fullSubcategory {C D : SSet.{u}} (f : C ⟶ D)
    {P : ObjectProperty C.HomotopyCategory} {Q : ObjectProperty D.HomotopyCategory}
    (h : ∀ x : C _⦋0⦌, Q (HomotopyCategory.mk (f.app (op ⦋0⦌) x)) ↔ P (HomotopyCategory.mk x)) :
    (fullSubcategory D Q).preimage f = fullSubcategory C P := by
  ext d x
  change (∀ v : ⦋0⦌ ⟶ d.unop, Q (HomotopyCategory.mk (D.map v.op (f.app d x)))) ↔
    ∀ v : ⦋0⦌ ⟶ d.unop, P (HomotopyCategory.mk (C.map v.op x))
  exact forall_congr' fun v ↦ by rw [← NatTrans.naturality_apply, h]

private theorem hasUniversalEmptyColimits {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    HasUniversalColimitsOfShape (⊥_ SSet.{u + 1}) Z := by
  have : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun n ↦
    have : IsEmpty ((⊥_ SSet.{u + 1}).obj n) := ⟨fun x ↦
      ((initial.to ((Functor.const _).obj PEmpty.{u + 2}) : _ ⟶ (_ : SSet.{u + 1})).app n x).elim⟩
    inferInstance
  exact hZ.hasSmallUniversalColimits_anyUniverse _

variable {X Y Z : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory] {πL : Y ⟶ X} {πR : X ⟶ Y}
  (hZ : IsInfinityTopos.{u, u + 1} Z)

include hZ in
/-- **HTT Proposition 7.3.2.12, factorization.** A geometric morphism `φ_* : Z ⟶ X` maps into
`X/π^*U` if and only if `π_* φ_*` maps into `Y/U`. -/
theorem range_le_closedSubtopos_iff_comp {φ : Z ⟶ X} (hφ : IsGeometricMorphism φ)
    (adj : IsQuasicategoryLeftAdjoint πL πR) (U : Y _⦋0⦌) :
    Subcomplex.range φ ≤ closedSubtopos X (πL.app (op ⦋0⦌) U) ↔
      Subcomplex.range (φ ≫ πR) ≤ closedSubtopos Y U := by
  let : Z.Quasicategory := hZ.quasicategory
  obtain ⟨φL, hφL, -⟩ := hφ
  rw [range_le_closedSubtopos_iff_isInitial (hasUniversalEmptyColimits hZ) _ hφL,
    range_le_closedSubtopos_iff_isInitial (hasUniversalEmptyColimits hZ) U
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ adj hφL)]
  rfl

include hZ in
/-- The geometric morphisms `φ_* : Z ⟶ X` for which `φ^* π^* U` is initial are the ones for which
`(π φ)^* U` is initial. -/
theorem preimage_closedSubtoposGeometricSubcomplex (hπ : IsGeometricMorphism πR)
    (adj : IsQuasicategoryLeftAdjoint πL πR) (U : Y _⦋0⦌) :
    (closedSubtoposGeometricSubcomplex Z Y U).preimage (geometricMorphismsPostcomp Z hπ) =
      closedSubtoposGeometricSubcomplex Z X (πL.app (op ⦋0⦌) U) := by
  let : Z.Quasicategory := hZ.quasicategory
  have key {W : SSet.{u + 1}} [W.Quasicategory] (V : W _⦋0⦌) {g : Z ⟶ W}
      (hg : IsGeometricMorphism g) : (∀ gL : W ⟶ Z, IsQuasicategoryLeftAdjoint gL g →
        LeanFormalizations.Quasicategories.IsInitial Z (gL.app (op ⦋0⦌) V)) ↔
          Subcomplex.range g ≤ closedSubtopos W V := by
    obtain ⟨gL, hgL, -⟩ := hg
    have h {gL : W ⟶ Z} := range_le_closedSubtopos_iff_isInitial (hasUniversalEmptyColimits hZ) V
      (π_upper := gL) (π_lower := g)
    exact ⟨fun h' ↦ (h hgL).2 (h' gL hgL), fun h' _ hgL' ↦ (h hgL').1 h'⟩
  refine preimage_fullSubcategory _ fun g ↦ ?_
  have hg : IsGeometricMorphism (functorOfVertex g.1) := (mem_fullSubcategory_obj_zero _ _).1 g.2
  change (∀ gL : Y ⟶ Z, IsQuasicategoryLeftAdjoint gL (functorOfVertex
    ((geometricMorphismsPostcomp Z hπ).app (op ⦋0⦌) g).1) → _) ↔ _
  rw [functorOfVertex_geometricMorphismsPostcomp]
  exact ((key U (isGeometricMorphism_comp hg hπ)).trans
    (range_le_closedSubtopos_iff_comp hZ hg adj U).symm).trans (key _ hg).symm

variable (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y)

omit [X.Quasicategory] [Y.Quasicategory] in
include hY in
/-- An ∞-topos has all finite limits. -/
theorem exists_isInfinityLimit_of_isInfinityTopos (K : SSet.{u + 1}) [K.Finite] (d : K ⟶ Y) :
    ∃ c, IsInfinityLimit d c :=
  let : Y.Quasicategory := hY.quasicategory
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hY.admitsFiniteColimits_op K d

include hZ in
/-- **HTT Proposition 7.3.2.12, fiber product.** For all ∞-topoi `X`, `Y` and `Z` and every
geometric morphism `π_* : X ⟶ Y`, the square
```
Fun_*(Z, X/π^*U) ---> Fun_*(Z, Y/U)
      |                    |
      v                    v
  Fun_*(Z, X)  ------> Fun_*(Z, Y)
```
is a pullback of simplicial sets. -/
theorem isPullback_geometricMorphisms_closedSubtopos (adj : IsQuasicategoryLeftAdjoint πL πR)
    (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    IsPullback
      (geometricMorphismsPostcomp Z (isGeometricMorphism_closedSubtoposDirectImage
        (exists_isInfinityLimit_of_isInfinityTopos hY) adj hL U))
      (geometricMorphismsPostcomp Z (isGeometricMorphism_closedSubtopos_ι hX
        (πL.app (op ⦋0⦌) U)))
      (geometricMorphismsPostcomp Z (isGeometricMorphism_closedSubtopos_ι hY U))
      (geometricMorphismsPostcomp Z ⟨πL, adj, hL⟩) := by
  obtain ⟨e, he⟩ := exists_iso_geometricMorphisms_closedSubtopos hZ hY U
  obtain ⟨e', he'⟩ := exists_iso_geometricMorphisms_closedSubtopos hZ hX (πL.app (op ⦋0⦌) U)
  exact isPullback_of_iso_preimage
    (commSq_geometricMorphismsPostcomp Z _ _ _ _ (closedSubtoposDirectImage_ι adj U))
    (preimage_closedSubtoposGeometricSubcomplex hZ ⟨πL, adj, hL⟩ adj U) e he e' he'

private theorem areHomotopic_of_iso {K C : SSet.{u}} {f g : (functorSimplicialSet K C) _⦋0⦌}
    (e : HomotopyCategory.mk f ≅ HomotopyCategory.mk g) : AreHomotopic
      (functorSimplicialSetVertexEquiv K C f) (functorSimplicialSetVertexEquiv K C g) := by
  rw [AreHomotopic, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨e⟩

include hZ in
/-- The property defining `closedSubtoposGeometricSubcomplex` is invariant under equivalence. -/
private theorem isClosedUnderIsomorphisms_inverseImage_isInitial (U : Y _⦋0⦌) :
    ObjectProperty.IsClosedUnderIsomorphisms (C := (geometricMorphisms Z Y :
      SSet.{u + 1}).HomotopyCategory) fun f ↦ ∀ πL : Y ⟶ Z,
        IsQuasicategoryLeftAdjoint πL (functorOfVertex (HomotopyCategory.objEquiv f).val) →
          LeanFormalizations.Quasicategories.IsInitial Z (πL.app (op ⦋0⦌) U) where
  of_iso {f g} e hf πL h := by
    let : Z.Quasicategory := hZ.quasicategory
    induction f using HomotopyCategory.rec with | mk f
    induction g using HomotopyCategory.rec with | mk g
    refine hf πL ((AreHomotopic.isQuasicategoryLeftAdjoint_iff_right ?_ πL).2 h)
    change AreHomotopic (functorOfVertex f.1) (functorOfVertex g.1)
    rw [functorOfVertex_eq, functorOfVertex_eq]
    exact areHomotopic_of_iso ((mapHomotopyCategory (geometricMorphisms Z Y).ι).mapIso e)

omit [Y.Quasicategory] in
include hZ in
/-- The inclusion of `Fun_*(Z, Y/U)` in `Fun_*(Z, Y)` is an isofibration of ∞-categories. -/
theorem quasicategoryIsofibrations_geometricMorphismsPostcomp_closedSubtopos (U : Y _⦋0⦌) :
    quasicategoryIsofibrations (geometricMorphismsPostcomp Z
      (isGeometricMorphism_closedSubtopos_ι hY U)) := by
  let : Y.Quasicategory := hY.quasicategory
  let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  obtain ⟨e, he⟩ := exists_iso_geometricMorphisms_closedSubtopos hZ hY U
  have := isClosedUnderIsomorphisms_inverseImage_isInitial hZ U
  change quasicategoryIsofibrations (geometricPostcomp hZ hY U)
  let : (geometricMorphisms Z Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso quasicategoryIsofibrations e.hom _).2
    (quasicategoryIsofibrations_fullSubcategory_ι _)

include hZ in
/-- The square of the largest Kan complexes `[Z, -]` contained in the ∞-categories `Fun_*(Z, -)` is
a pullback of simplicial sets. -/
theorem isPullback_equivalenceCore_geometricMorphisms_closedSubtopos
    (adj : IsQuasicategoryLeftAdjoint πL πR) (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    IsPullback
      (equivalenceCoreMap (geometricMorphismsPostcomp Z
        (isGeometricMorphism_closedSubtoposDirectImage
          (exists_isInfinityLimit_of_isInfinityTopos hY) adj hL U)))
      (equivalenceCoreMap (geometricMorphismsPostcomp Z
        (isGeometricMorphism_closedSubtopos_ι hX (πL.app (op ⦋0⦌) U))))
      (equivalenceCoreMap (geometricMorphismsPostcomp Z
        (isGeometricMorphism_closedSubtopos_ι hY U)))
      (equivalenceCoreMap (geometricMorphismsPostcomp Z ⟨πL, adj, hL⟩)) := by
  let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  let : ((ihom Z).obj X).Quasicategory := functorSimplicialSet_quasicategory Z X
  let : (geometricMorphisms Z X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (geometricMorphisms Z Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (isPullback_geometricMorphisms_closedSubtopos hZ hX hY adj hL U).flip
    (quasicategoryIsofibrations_geometricMorphismsPostcomp_closedSubtopos hZ hY U)).flip

include hZ in
/-- **HTT Proposition 7.3.2.12, homotopy Cartesian squares.** Let `[Z, X]` be the largest Kan
complex contained in `Fun_*(Z, X)`. For every ∞-topos `Z` the square
```
[Z, X/π^*U] ---> [Z, Y/U]
     |              |
     v              v
  [Z, X]  ------> [Z, Y]
```
is homotopy Cartesian. This is the statement to which HTT reduces the fiber product in `RTop`. -/
theorem isHomotopyCartesian_equivalenceCore_geometricMorphisms_closedSubtopos
    (adj : IsQuasicategoryLeftAdjoint πL πR) (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    IsHomotopyCartesian
      (equivalenceCoreMap (geometricMorphismsPostcomp Z
        (isGeometricMorphism_closedSubtoposDirectImage
          (exists_isInfinityLimit_of_isInfinityTopos hY) adj hL U)))
      (equivalenceCoreMap (geometricMorphismsPostcomp Z
        (isGeometricMorphism_closedSubtopos_ι hX (πL.app (op ⦋0⦌) U))))
      (equivalenceCoreMap (geometricMorphismsPostcomp Z
        (isGeometricMorphism_closedSubtopos_ι hY U)))
      (equivalenceCoreMap (geometricMorphismsPostcomp Z ⟨πL, adj, hL⟩)) := by
  let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  let : (geometricMorphisms Z Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations
    _ (quasicategoryIsofibrations_geometricMorphismsPostcomp_closedSubtopos hZ hY U)
  exact isHomotopyCartesian_of_isPullback
    (isPullback_equivalenceCore_geometricMorphisms_closedSubtopos hZ hX hY adj hL U)

include hZ in
/-- The square of ∞-categories of geometric morphisms is a homotopy pullback for the Joyal model
structure. -/
theorem isJoyalHomotopyCartesian_geometricMorphisms_closedSubtopos
    (adj : IsQuasicategoryLeftAdjoint πL πR) (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    IsJoyalHomotopyCartesian
      (geometricMorphismsPostcomp Z (isGeometricMorphism_closedSubtoposDirectImage
        (exists_isInfinityLimit_of_isInfinityTopos hY) adj hL U))
      (geometricMorphismsPostcomp Z (isGeometricMorphism_closedSubtopos_ι hX
        (πL.app (op ⦋0⦌) U)))
      (geometricMorphismsPostcomp Z (isGeometricMorphism_closedSubtopos_ι hY U))
      (geometricMorphismsPostcomp Z ⟨πL, adj, hL⟩) := by
  let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  let : ((ihom Z).obj X).Quasicategory := functorSimplicialSet_quasicategory Z X
  let : (geometricMorphisms Z X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (geometricMorphisms Z Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact .of_isPullback (isPullback_geometricMorphisms_closedSubtopos hZ hX hY adj hL U)
    (categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_geometricMorphismsPostcomp_closedSubtopos hZ hY U))

include hZ hX hY in
/-- **HTT Proposition 7.3.2.12, factorization of geometric morphisms.** A geometric morphism
`φ_* : Z ⟶ X` factors through the geometric morphism `X/π^*U ⟶ X` if and only if `π_* φ_*` factors
through `Y/U ⟶ Y`. The factorizations are unique, since the inclusions are monomorphisms. -/
theorem exists_geometricMorphism_closedSubtopos_iff {φ : Z ⟶ X} (hφ : IsGeometricMorphism φ)
    (adj : IsQuasicategoryLeftAdjoint πL πR) (hL : IsLeftExact πL) (U : Y _⦋0⦌) :
    (∃ ψ : Z ⟶ (closedSubtopos X (πL.app (op ⦋0⦌) U) : SSet.{u + 1}),
        IsGeometricMorphism ψ ∧ ψ ≫ (closedSubtopos X (πL.app (op ⦋0⦌) U)).ι = φ) ↔
      ∃ χ : Z ⟶ (closedSubtopos Y U : SSet.{u + 1}),
        IsGeometricMorphism χ ∧ χ ≫ (closedSubtopos Y U).ι = φ ≫ πR := by
  have key {W : SSet.{u + 1}} (hW : IsInfinityTopos.{u, u + 1} W) (V : W _⦋0⦌) {g : Z ⟶ W}
      (hg : IsGeometricMorphism g) : (∃ ψ : Z ⟶ (closedSubtopos W V : SSet.{u + 1}),
        IsGeometricMorphism ψ ∧ ψ ≫ (closedSubtopos W V).ι = g) ↔
          Subcomplex.range g ≤ closedSubtopos W V := by
    let : W.Quasicategory := hW.quasicategory
    let : Z.Quasicategory := hZ.quasicategory
    refine ⟨fun ⟨ψ, _, h⟩ ↦ h ▸ (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι]),
      fun h ↦ ⟨Subcomplex.lift g h, ?_, Subcomplex.lift_ι _ _⟩⟩
    rw [isGeometricMorphism_comp_closedSubtopos_ι_iff V
      (exists_isInfinityLimit_of_isInfinityTopos hW) (isGeometricMorphism_closedSubtopos_ι hW V),
      Subcomplex.lift_ι]
    exact hg
  rw [key hX _ hφ, key hY U (isGeometricMorphism_comp hφ ⟨πL, adj, hL⟩)]
  exact range_le_closedSubtopos_iff_comp hZ hφ adj U

end GeometricMorphisms

/-! ### The proposition -/

/-- **HTT Proposition 7.3.2.12**, with the fiber product in the form to which HTT reduces it. Let
`π_* : X ⟶ Y` be a geometric morphism of ∞-topoi with left exact left adjoint `π^*`, and let `U` be
an element of `Sub(1_Y)`. Then `X/π^*U` and `Y/U` are ∞-topoi, there is a strictly commutative
square of geometric morphisms from `X/π^*U ⟶ Y/U` to `π_* : X ⟶ Y` whose vertical maps are the
inclusions, the square is left adjointable, and for every ∞-topos `Z` the induced square of the
∞-categories `Fun_*(Z, -)` is a pullback and the induced square of the Kan complexes `[Z, -]` is
homotopy Cartesian. The statement that the square is a pullback in the ∞-category `RTop` is not
included. -/
theorem exists_closedSubtoposSquare {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) {πL : Y ⟶ X}
    {πR : X ⟶ Y} (adj : IsQuasicategoryLeftAdjoint πL πR) (hL : IsLeftExact πL)
    (U : SubterminalClass Y) :
    let V : SubterminalClass X :=
      subterminalClassMap hL (exists_isInfinityLimit_of_isInfinityTopos hY) U
    let i := (closedSubtoposOfSubterminal X V).ι
    let j := (closedSubtoposOfSubterminal Y U).ι
    IsInfinityTopos.{u, u + 1} (closedSubtoposOfSubterminal X V : SSet.{u + 1}) ∧
      IsInfinityTopos.{u, u + 1} (closedSubtoposOfSubterminal Y U : SSet.{u + 1}) ∧
      ∃ (hi : IsGeometricMorphism i) (hj : IsGeometricMorphism j)
        (r : (closedSubtoposOfSubterminal X V : SSet.{u + 1}) ⟶
          (closedSubtoposOfSubterminal Y U : SSet.{u + 1})) (hr : IsGeometricMorphism r)
        (w : r ≫ j = i ≫ πR), IsLeftAdjointableSquare (strictSquareIso w) ∧
          ∀ Z : SSet.{u + 1}, IsInfinityTopos.{u, u + 1} Z →
            IsPullback (geometricMorphismsPostcomp Z hr) (geometricMorphismsPostcomp Z hi)
                (geometricMorphismsPostcomp Z hj) (geometricMorphismsPostcomp Z ⟨πL, adj, hL⟩) ∧
              IsHomotopyCartesian (equivalenceCoreMap (geometricMorphismsPostcomp Z hr))
                (equivalenceCoreMap (geometricMorphismsPostcomp Z hi))
                (equivalenceCoreMap (geometricMorphismsPostcomp Z hj))
                (equivalenceCoreMap (geometricMorphismsPostcomp Z ⟨πL, adj, hL⟩)) := by
  induction U using Quotient.inductionOn with
  | h U =>
    exact ⟨isInfinityTopos_closedSubtopos hX _, isInfinityTopos_closedSubtopos hY _,
      isGeometricMorphism_closedSubtopos_ι hX _, isGeometricMorphism_closedSubtopos_ι hY _,
      closedSubtoposDirectImage adj U.1, isGeometricMorphism_closedSubtoposDirectImage
        (exists_isInfinityLimit_of_isInfinityTopos hY) adj hL U.1,
      closedSubtoposDirectImage_ι adj U.1, isLeftAdjointableSquare_closedSubtopos adj hL U.1,
      fun Z hZ ↦ ⟨isPullback_geometricMorphisms_closedSubtopos hZ hX hY adj hL U.1,
        isHomotopyCartesian_equivalenceCore_geometricMorphisms_closedSubtopos hZ hX hY adj hL
          U.1⟩⟩

end

end HigherToposTheory.ClosedSubtoposPullback
