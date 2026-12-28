module

public import HigherToposTheory.Chapter6.RelativeHomotopyLongExactSequence
public import HigherToposTheory.Chapter6.HomotopyGroupMaps
public import HigherToposTheory.Chapter6.SliceTopoi
import all HigherToposTheory.Chapter6.RelativeHomotopyLongExactSequence
import HigherToposTheory.Chapter4.FatJoinSimplices
import HigherToposTheory.Chapter5.PostnikovTowers
import all HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.HomotopyGroupMaps
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyPullbackIdentification
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.SelfProductSquares
import all HigherToposTheory.Chapter6.SlicePullbackComparison
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SliceTautologicalArrow
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage
import all HigherToposTheory.Chapter7.ArrowsOverEdge

/-!
# Direct identifications of `i`, `j`, and `δ` for composable triangles (HTT Remark 6.5.1.5)

Given a composable pair of morphisms `x --f--> y --g--> z` with composite `h : Edge x z`
(`σ : Edge.CompStruct f g h`) in an ∞-topos `X`, `RelativeHomotopyLongExactSequence σ` records the
objects, pointed morphisms, term identifications, exactness, and degree-0 orbit action of
[HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678) (printed p. 660).
Because `IsInfinityTopos.exists_relativeHomotopyLongExactSequence` returns `Nonempty`, it does not
expose in the structure fields how `iMap n`, `jMap n`, and `δMap n` arise from the composable
triangle `σ` and the hemisphere-pushout restriction sequence
`RelativeHomotopySeq (triangleEdgeInSlice σ)` in `X_{/z}`.

This module resolves that gap without modifying `RelativeHomotopyLongExactSequence`:

1. **Explicit slice-equivalence transport (`Section 1`):**
   We expose the canonical slice equivalence `triangleSliceEquiv h : (X_{/z})_{/h} ⟶ X_{/x}` and
   the transported pointed objects, pointed morphisms (`triangleIMap`, `triangleJMap`,
   `triangleδMap`), pre-truncated arrow-shape restriction morphisms (`triangleRawI`,
   `triangleRawJ`, `triangleRawδ`), and `0`-truncation localization units in `pointSlice X x`,
   together with the explicit hemisphere-pushout restriction factorization
   `triangleRawδ_eq_hemisphere_restriction` of `δ_{n+1}` along `hemiTgtToHemiSrc n`.
2. **Enriched composable-triangle sequence (`RelativeHomotopyTriangleSequence σ`, `Section 2`):**
   Extending `RelativeHomotopyLongExactSequence σ`, this structure carries the underlying
   `seq : RelativeHomotopySeq (triangleEdgeInSlice σ)` and directly identifies `relObj`, `compObj`,
   `pullObj`, `iMap`, `jMap`, and `δMap` with the `triangleSliceEquiv h`-transport of `seq`.
   We construct it explicitly from any `seq` (`RelativeHomotopyTriangleSequence.ofSeq`), prove its
   existence in every ∞-topos (`IsInfinityTopos.exists_relativeHomotopyTriangleSequence`), prove
   the defining `0`-truncation universal squares and uniqueness of `iMap`, `jMap`, and `δMap` in
   both `ho(pointSlice X x)` and `discreteObjectsCategory (pointSlice X x)`, and prove canonical
   uniqueness of the entire sequence up to commuting pointed isomorphism
   (`RelativeHomotopyTriangleSequence.exists_iso` and `exists_iso_disc`).
3. **Geometric forgetful-projection identification of `i_n` (`Section 3`):**
   We prove that `seq.cones.rawI n` equals the evaluation of the unique cone morphism induced by
   the slice projection `(X_{/z})_{/v_g} ⟶ X_{/z}` from `(overcategoryVertex e)^{Sⁿ}` to
   `v_h^{Sⁿ}` (`ArrowConeBundle.rawI_eq_forgetfulConeMap`), and deduce that `L.iMap n` is the
   unique morphism on `0`-truncations induced by that forgetful projection
   (`RelativeHomotopyTriangleSequence.exists_iMap_eq_forgetfulProjection`).
4. **Geometric `cotensorComponentsMap` identification of `j_n` (`Section 4`):**
   We prove that for any morphism `f : Edge x y` in an ∞-topos `X`, any `S : RelativeHomotopySeq f`,
   any slice pullback `P` along `f`, and any sphere homotopy group `(t_y, b_y)` at `y`, under the
   induced pointed isomorphism `ePull : (S.pullObj n).obj ≅ P.functor(t_y)` and Cartesian
   projection `P.overEdge t_y`, `S.jMap n` equals `cotensorComponentsMap f` (HTT Lemma 6.5.1.9) in
   `ho(ArrowsOver f)` (`RelativeHomotopySeq.exists_jMap_eq_cotensorComponentsMap`), and specialize
   this to `e := triangleEdgeInSlice σ` in `X_{/z}` for any `L : RelativeHomotopyTriangleSequence σ`
   (`RelativeHomotopyTriangleSequence.exists_jMap_eq_cotensorComponentsMap`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

public section

noncomputable section

/-! ### Section 1: Explicit slice-equivalence transport from `(X_{/z})_{/h}` to `X_{/x}` -/

section TriangleTransport

/-- Transport a `PointedVertex` along an equality of basepoints. -/
@[expose] def trianglePointedVertexOfEq {E : SSet.{u}} {t t' : E _⦋0⦌} (ht : t = t')
    (V : PointedVertex E t) : PointedVertex E t' where
  obj := V.obj
  point := V.point.ofEq ht rfl

/-- Transport a `PointedMorphism` along an equality of basepoints. -/
@[expose] def trianglePointedMorphismOfEq {E : SSet.{u}} [E.Quasicategory] {t t' : E _⦋0⦌}
    (ht : t = t') {U V : PointedVertex E t} (m : PointedMorphism U V) :
    PointedMorphism (trianglePointedVertexOfEq ht U) (trianglePointedVertexOfEq ht V) where
  edge := m.edge
  pointed := by subst ht; exact m.pointed

/-- The canonical slice equivalence `Φ_h : (X_{/z})_{/h} ⟶ X_{/x}` induced by the projection
`X_{/z} ⟶ X` at `h : x ⟶ z`. -/
@[expose] def triangleSliceEquiv {X : SSet.{u}} {x z : X _⦋0⦌} (h : Edge x z) :
    simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)) ⟶
    simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
  sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))
    (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h)

/-- `triangleSliceEquiv h` is a categorical equivalence `(X_{/z})_{/h} ≃ X_{/x}`. -/
theorem categoricalEquivalences_triangleSliceEquiv {X : SSet.{u}} [X.Quasicategory]
    {x z : X _⦋0⦌} (h : Edge x z) :
    categoricalEquivalences (triangleSliceEquiv h) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact categoricalEquivalences_sliceMapOfEq (isRightFibration_simplicialOvercategoryProjection _)
    (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h)

/-- `triangleSliceEquiv h` sends the terminal basepoint `id_h` to `id_x`. -/
theorem triangleSliceEquiv_id {X : SSet.{u}} {x z : X _⦋0⦌} (h : Edge x z) :
    (triangleSliceEquiv h).app (op ⦋0⦌) (overcategoryVertex (Edge.id (overcategoryVertex h))) =
      overcategoryVertex (Edge.id x) :=
  sliceMapOfEq_id _ _ _

variable {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h)

/-- Pointed object `π_n(f)` in `pointSlice X x` obtained by transporting `seq.relObj n` along
`triangleSliceEquiv h`. -/
@[expose] def triangleRelObj
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (overcategoryVertex (Edge.id x)) :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  trianglePointedVertexOfEq (triangleSliceEquiv_id h)
    ((seq.relObj n).map (triangleSliceEquiv h))

/-- Pointed object `π_n(g ∘ f)` in `pointSlice X x` obtained by transporting `seq.domObj n` along
`triangleSliceEquiv h`. -/
@[expose] def triangleCompObj
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (overcategoryVertex (Edge.id x)) :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  trianglePointedVertexOfEq (triangleSliceEquiv_id h)
    ((seq.domObj n).map (triangleSliceEquiv h))

/-- Pointed object `f^* π_n(g)` in `pointSlice X x` obtained by transporting `seq.pullObj n` along
`triangleSliceEquiv h`. -/
@[expose] def trianglePullObj
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (overcategoryVertex (Edge.id x)) :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  trianglePointedVertexOfEq (triangleSliceEquiv_id h)
    ((seq.pullObj n).map (triangleSliceEquiv h))

/-- The canonical transported morphism `i_n : π_n(f) ⟶ π_n(g ∘ f)` in `pointSlice X x`. -/
@[expose] def triangleIMap
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    PointedMorphism (triangleRelObj σ seq n) (triangleCompObj σ seq n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  trianglePointedMorphismOfEq (triangleSliceEquiv_id h)
    ((seq.iMap n).map (triangleSliceEquiv h))

/-- The canonical transported morphism `j_n : π_n(g ∘ f) ⟶ f^* π_n(g)` in `pointSlice X x`. -/
@[expose] def triangleJMap
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    PointedMorphism (triangleCompObj σ seq n) (trianglePullObj σ seq n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  trianglePointedMorphismOfEq (triangleSliceEquiv_id h)
    ((seq.jMap n).map (triangleSliceEquiv h))

/-- The canonical transported boundary morphism `δ_{n+1} : f^* π_{n+1}(g) ⟶ π_n(f)` in
`pointSlice X x`. -/
@[expose] def triangleδMap
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    PointedMorphism (trianglePullObj σ seq (n + 1)) (triangleRelObj σ seq n) :=
  letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  trianglePointedMorphismOfEq (triangleSliceEquiv_id h)
    ((seq.δMap n).map (triangleSliceEquiv h))

/-- Pre-truncated object `X^{Sⁿ} ×_{Y^{Sⁿ}} Y` in `pointSlice X x`. -/
abbrev triangleRawRelVertex
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (triangleSliceEquiv h).app (op ⦋0⦌) (seq.cones.fibJoinVertex n)

/-- Pre-truncated object `X^{Sⁿ} ×_{Z^{Sⁿ}} Z` in `pointSlice X x`. -/
abbrev triangleRawCompVertex
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (triangleSliceEquiv h).app (op ⦋0⦌) (seq.cones.domVertex n)

/-- Pre-truncated object `X ×_Y Y^{Sⁿ} ×_{Z^{Sⁿ}} Z` in `pointSlice X x`. -/
abbrev triangleRawPullVertex
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (triangleSliceEquiv h).app (op ⦋0⦌) (seq.cones.pullVertex n)

/-- Pre-truncated hemisphere-source object `X^{D⁻} ×_{Y^{D⁻}} Y^{S^{n+1}} ×_{Z^{S^{n+1}}} Z` in
`pointSlice X x`. -/
abbrev triangleRawHemiSrcVertex
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (triangleSliceEquiv h).app (op ⦋0⦌) (seq.cones.hemiSrcVertex n)

/-- Pre-truncated hemisphere-target object `X^{Sⁿ} ×_{Y^{Sⁿ}} Y^{D⁺}` in `pointSlice X x`. -/
abbrev triangleRawHemiTgtVertex
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (triangleSliceEquiv h).app (op ⦋0⦌) (seq.cones.hemiTgtVertex n)

/-- Pre-truncated arrow-model fiber object `X^{Sⁿ} ×_{Y^{Sⁿ}} Y` in `pointSlice X x`. -/
abbrev triangleRawFibArrowVertex
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (triangleSliceEquiv h).app (op ⦋0⦌) (seq.cones.fibArrowVertex n)

/-- Pre-truncated restriction map `i_n` in `ho(pointSlice X x)`. -/
@[expose] def triangleRawI
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    HomotopyCategory.mk (triangleRawRelVertex σ seq n) ⟶
      HomotopyCategory.mk (triangleRawCompVertex σ seq n) :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (mapHomotopyCategory (triangleSliceEquiv h)).map (seq.cones.rawI n)

/-- Pre-truncated restriction map `j_n` in `ho(pointSlice X x)`. -/
@[expose] def triangleRawJ
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    HomotopyCategory.mk (triangleRawCompVertex σ seq n) ⟶
      HomotopyCategory.mk (triangleRawPullVertex σ seq n) :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (mapHomotopyCategory (triangleSliceEquiv h)).map (seq.cones.rawJ n)

/-- Pre-truncated hemisphere-boundary restriction map `δ_{n+1}` in `ho(pointSlice X x)`. -/
@[expose] def triangleRawδ
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    HomotopyCategory.mk (triangleRawPullVertex σ seq (n + 1)) ⟶
      HomotopyCategory.mk (triangleRawRelVertex σ seq n) :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (mapHomotopyCategory (triangleSliceEquiv h)).map (seq.cones.rawδ n)

/-- Explicit hemisphere-pushout restriction factorization of `triangleRawδ σ seq n` in
`ho(pointSlice X x)`, matching printed HTT Remark 6.5.1.5:
`X ×_Y Y^{S^{n+1}} ×_{Z^{S^{n+1}}} Z ≃ X^{D⁻} ×_{Y^{D⁻}} Y^{S^{n+1}} ×_{Z^{S^{n+1}}} Z`
followed by restriction along `hemiTgtToHemiSrc n : hemiTgtShape n ⟶ hemiSrcShape n`
to `X^{Sⁿ} ×_{Y^{Sⁿ}} Y^{D⁺} ≃ X^{Sⁿ} ×_{Y^{Sⁿ}} Y`. -/
theorem triangleRawδ_eq_hemisphere_restriction
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
        (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let MΦ := mapHomotopyCategory (triangleSliceEquiv h)
    triangleRawδ σ seq n =
      (MΦ.mapIso (seq.cones.hemiSrcToPullIso n)).inv ≫
        MΦ.map ((seq.cones.hemiSrc n).res (seq.cones.hemiTgt n) (hemiTgtToHemiSrc n)
          (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
          (hemiSrcBase n) (hemiSrcBase_proj n) (hemiTgtBase n) (hemiTgtBase_proj n)
          (hemiTgtToHemiSrc_base n)) ≫
        (MΦ.mapIso (seq.cones.fibArrowToHemiTgtIso n)).inv ≫
        (MΦ.mapIso (seq.cones.fibJoinToArrowIso n)).inv := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  dsimp only [triangleRawδ, ArrowConeBundle.rawδ]
  simp only [Functor.map_comp, Functor.mapIso_inv]
  rfl

/-- Transported `0`-truncation localization edge for `π_n(f)` in `pointSlice X x`. -/
@[expose] def triangleRelTruncEdge
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    Edge (triangleRawRelVertex σ seq n) (triangleRelObj σ seq n).obj :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (seq.relTrunc n).truncEdge.map (triangleSliceEquiv h)

/-- Transported `0`-truncation localization edge for `π_n(g ∘ f)` in `pointSlice X x`. -/
@[expose] def triangleCompTruncEdge
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    Edge (triangleRawCompVertex σ seq n) (triangleCompObj σ seq n).obj :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (seq.domTrunc n).truncEdge.map (triangleSliceEquiv h)

/-- Transported `0`-truncation localization edge for `f^* π_n(g)` in `pointSlice X x`. -/
@[expose] def trianglePullTruncEdge
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    Edge (triangleRawPullVertex σ seq n) (trianglePullObj σ seq n).obj :=
  letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  (seq.pullTrunc n).truncEdge.map (triangleSliceEquiv h)

theorem isLocalizationMorphism_triangleRelTruncEdge
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (triangleRelTruncEdge σ seq n).edge) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEq : SSet.yonedaEquiv.symm (triangleRelTruncEdge σ seq n).edge =
      SSet.yonedaEquiv.symm (seq.relTrunc n).truncEdge.edge ≫ triangleSliceEquiv h :=
    (SSet.yonedaEquiv_symm_comp (seq.relTrunc n).truncEdge.edge (triangleSliceEquiv h)).symm
  rw [hEq]
  exact (PostnikovTowers.isLocalizationMorphism_truncated_comp_iff_of_categoricalEquivalence
    (categoricalEquivalences_triangleSliceEquiv h) _).2 (seq.relTrunc n).isLoc

theorem isLocalizationMorphism_triangleCompTruncEdge
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (triangleCompTruncEdge σ seq n).edge) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEq : SSet.yonedaEquiv.symm (triangleCompTruncEdge σ seq n).edge =
      SSet.yonedaEquiv.symm (seq.domTrunc n).truncEdge.edge ≫ triangleSliceEquiv h :=
    (SSet.yonedaEquiv_symm_comp (seq.domTrunc n).truncEdge.edge (triangleSliceEquiv h)).symm
  rw [hEq]
  exact (PostnikovTowers.isLocalizationMorphism_truncated_comp_iff_of_categoricalEquivalence
    (categoricalEquivalences_triangleSliceEquiv h) _).2 (seq.domTrunc n).isLoc

theorem isLocalizationMorphism_trianglePullTruncEdge
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (trianglePullTruncEdge σ seq n).edge) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEq : SSet.yonedaEquiv.symm (trianglePullTruncEdge σ seq n).edge =
      SSet.yonedaEquiv.symm (seq.pullTrunc n).truncEdge.edge ≫ triangleSliceEquiv h :=
    (SSet.yonedaEquiv_symm_comp (seq.pullTrunc n).truncEdge.edge (triangleSliceEquiv h)).symm
  rw [hEq]
  exact (PostnikovTowers.isLocalizationMorphism_truncated_comp_iff_of_categoricalEquivalence
    (categoricalEquivalences_triangleSliceEquiv h) _).2 (seq.pullTrunc n).isLoc

/-- Defining `0`-truncation square for `triangleIMap σ seq n` in `ho(pointSlice X x)`. -/
theorem triangleIMap_truncation_square
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    homMk (triangleRelTruncEdge σ seq n) ≫ homMk (triangleIMap σ seq n).edge =
      triangleRawI σ seq n ≫ homMk (triangleCompTruncEdge σ seq n) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hSq : homMk (seq.relTrunc n).truncEdge ≫ homMk (seq.iMap n).edge =
      seq.cones.rawI n ≫ homMk (seq.domTrunc n).truncEdge :=
    truncPointedMorphism_comm (seq.relTrunc n) (seq.domTrunc n) (seq.cones.rawI n) _
  have hMap := congrArg (mapHomotopyCategory (triangleSliceEquiv h)).map hSq
  rw [Functor.map_comp, Functor.map_comp] at hMap
  exact hMap

/-- Defining `0`-truncation square for `triangleJMap σ seq n` in `ho(pointSlice X x)`. -/
theorem triangleJMap_truncation_square
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    homMk (triangleCompTruncEdge σ seq n) ≫ homMk (triangleJMap σ seq n).edge =
      triangleRawJ σ seq n ≫ homMk (trianglePullTruncEdge σ seq n) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hSq : homMk (seq.domTrunc n).truncEdge ≫ homMk (seq.jMap n).edge =
      seq.cones.rawJ n ≫ homMk (seq.pullTrunc n).truncEdge :=
    truncPointedMorphism_comm (seq.domTrunc n) (seq.pullTrunc n) (seq.cones.rawJ n) _
  have hMap := congrArg (mapHomotopyCategory (triangleSliceEquiv h)).map hSq
  rw [Functor.map_comp, Functor.map_comp] at hMap
  exact hMap

/-- Defining `0`-truncation square for `triangleδMap σ seq n` in `ho(pointSlice X x)`. -/
theorem triangleδMap_truncation_square
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) (n : ℕ) :
    homMk (trianglePullTruncEdge σ seq (n + 1)) ≫ homMk (triangleδMap σ seq n).edge =
      triangleRawδ σ seq n ≫ homMk (triangleRelTruncEdge σ seq n) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hSq : homMk (seq.pullTrunc (n + 1)).truncEdge ≫ homMk (seq.δMap n).edge =
      seq.cones.rawδ n ≫ homMk (seq.relTrunc n).truncEdge :=
    truncPointedMorphism_comm (seq.pullTrunc (n + 1)) (seq.relTrunc n) (seq.cones.rawδ n) _
  have hMap := congrArg (mapHomotopyCategory (triangleSliceEquiv h)).map hSq
  rw [Functor.map_comp, Functor.map_comp] at hMap
  exact hMap

end TriangleTransport

/-! ### Section 2: Enriched composable-triangle sequence and uniqueness -/

section TriangleSequence

/-- The composable-triangle realization of the relative homotopy exact sequence.
The underlying sequence and transport equations are inherited from the long exact sequence. -/
structure RelativeHomotopyTriangleSequence {X : SSet.{u + 1}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) extends RelativeHomotopyLongExactSequence σ

/-- Explicit construction of a `RelativeHomotopyTriangleSequence σ` from any
`seq : RelativeHomotopySeq (triangleEdgeInSlice σ)` in `X_{/z}`, reusing the shared internal
constructor `relativeHomotopyLongExactSequenceOfSeq`. -/
def RelativeHomotopyTriangleSequence.ofSeq
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    (seq : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) :
    RelativeHomotopyTriangleSequence σ :=
  ⟨relativeHomotopyLongExactSequenceOfSeq hX σ seq⟩

/-- **Existence of an enriched composable-triangle sequence** in any ∞-topos `X`. -/
theorem IsInfinityTopos.exists_relativeHomotopyTriangleSequence
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) :
    Nonempty (RelativeHomotopyTriangleSequence σ) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨seq⟩ := RelativeHomotopySeq.nonempty_of_isInfinityTopos
    (isInfinityTopos_simplicialOvercategory hX z) (triangleEdgeInSlice σ)
  exact ⟨RelativeHomotopyTriangleSequence.ofSeq hX σ seq⟩

namespace RelativeHomotopyTriangleSequence

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  {σ : Edge.CompStruct f g h}

/-- The underlying arrow-shape hemisphere-boundary sequence in `X_{/z}`. -/
abbrev seq (L : RelativeHomotopyTriangleSequence σ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    RelativeHomotopySeq (triangleEdgeInSlice σ) :=
  L.sliceSeq

private theorem pointedVertex_eq_of_obj_eq_of_edge_eq {D : SSet.{u}} {t : D _⦋0⦌}
    {V W : PointedVertex D t} (hObj : V.obj = W.obj) (hEdge : V.point.edge = W.point.edge) :
    V = W := by
  obtain ⟨v, p⟩ := V
  obtain ⟨w, q⟩ := W
  change v = w at hObj
  subst w
  have hPoint : p = q := Edge.ext hEdge
  cases hPoint
  rfl

/-- The relative term is the slice transport of the corresponding term of `L.seq`. -/
theorem relObj_eq (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    L.relObj n = triangleRelObj σ L.seq n :=
  pointedVertex_eq_of_obj_eq_of_edge_eq (L.relObj_obj_eq n) (L.relObj_point_edge_eq n)

/-- The composite term is the slice transport of the corresponding term of `L.seq`. -/
theorem compObj_eq (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    L.compObj n = triangleCompObj σ L.seq n :=
  pointedVertex_eq_of_obj_eq_of_edge_eq (L.compObj_obj_eq n) (L.compObj_point_edge_eq n)

/-- The pullback term is the slice transport of the corresponding term of `L.seq`. -/
theorem pullObj_eq (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    L.pullObj n = trianglePullObj σ L.seq n :=
  pointedVertex_eq_of_obj_eq_of_edge_eq (L.pullObj_obj_eq n) (L.pullObj_point_edge_eq n)

/-- The edge of `L.iMap n` is the transported edge of `L.seq.iMap n`. -/
theorem iMap_edge_eq (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    (L.iMap n).edge.edge = (triangleIMap σ L.seq n).edge.edge :=
  L.iMap_sliceSeq_edge_eq n

/-- The edge of `L.jMap n` is the transported edge of `L.seq.jMap n`. -/
theorem jMap_edge_eq (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    (L.jMap n).edge.edge = (triangleJMap σ L.seq n).edge.edge :=
  L.jMap_sliceSeq_edge_eq n

/-- The edge of `L.δMap n` is the transported edge of `L.seq.δMap n`. -/
theorem δMap_edge_eq (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    (L.δMap n).edge.edge = (triangleδMap σ L.seq n).edge.edge :=
  L.δMap_sliceSeq_edge_eq n

private theorem homMk_eq_of_edge_eq {D : SSet.{u + 1}} {a b a' b' : D _⦋0⦌}
    (ha : a = a') (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a' b') (he : e₁.edge = e₂.edge) :
    eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext he)

/-- **Direct characterization of `iMap n`:** in `ho(pointSlice X x)`, `L.iMap n` makes the
`0`-truncation square with `triangleRawI σ L.seq n` commute. -/
theorem iMap_truncation_square (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    homMk (triangleRelTruncEdge σ L.seq n) ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq n).symm) ≫
        homMk (L.iMap n).edge ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq n)) =
      triangleRawI σ L.seq n ≫ homMk (triangleCompTruncEdge σ L.seq n) := by
  rw [homMk_eq_of_edge_eq (congrArg PointedVertex.obj (L.relObj_eq n))
    (congrArg PointedVertex.obj (L.compObj_eq n)) (L.iMap n).edge
    (triangleIMap σ L.seq n).edge (L.iMap_edge_eq n)]
  exact triangleIMap_truncation_square σ L.seq n

/-- **Uniqueness of `iMap n` from its `0`-truncation square** in `ho(pointSlice X x)`. -/
theorem eq_iMap_of_truncation_square (L : RelativeHomotopyTriangleSequence σ) (n : ℕ)
    {ψ : HomotopyCategory.mk (L.relObj n).obj ⟶ HomotopyCategory.mk (L.compObj n).obj}
    (hψ : homMk (triangleRelTruncEdge σ L.seq n) ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq n).symm) ≫
        ψ ≫ eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq n)) =
      triangleRawI σ L.seq n ≫ homMk (triangleCompTruncEdge σ L.seq n)) :
    ψ = homMk (L.iMap n).edge := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hTrunc : IsTruncatedObject 0 (triangleCompObj σ L.seq n).obj := by
    rw [← congrArg PointedVertex.obj (L.compObj_eq n)]
    exact L.isTruncatedObject_comp n
  have hBij := ((isLocalizationMorphism_zero_iff_bijective (triangleRelTruncEdge σ L.seq n)).1
    (isLocalizationMorphism_triangleRelTruncEdge σ L.seq n)).2 _ hTrunc
  have hEq := hBij.1 (hψ.trans (L.iMap_truncation_square n).symm)
  exact (cancel_mono (eqToHom _)).1 ((cancel_epi (eqToHom _)).1 hEq)

/-- **Direct characterization of `jMap n`:** in `ho(pointSlice X x)`, `L.jMap n` makes the
`0`-truncation square with `triangleRawJ σ L.seq n` commute. -/
theorem jMap_truncation_square (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    homMk (triangleCompTruncEdge σ L.seq n) ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq n).symm) ≫
        homMk (L.jMap n).edge ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq n)) =
      triangleRawJ σ L.seq n ≫ homMk (trianglePullTruncEdge σ L.seq n) := by
  rw [homMk_eq_of_edge_eq (congrArg PointedVertex.obj (L.compObj_eq n))
    (congrArg PointedVertex.obj (L.pullObj_eq n)) (L.jMap n).edge
    (triangleJMap σ L.seq n).edge (L.jMap_edge_eq n)]
  exact triangleJMap_truncation_square σ L.seq n

/-- **Uniqueness of `jMap n` from its `0`-truncation square** in `ho(pointSlice X x)`. -/
theorem eq_jMap_of_truncation_square (L : RelativeHomotopyTriangleSequence σ) (n : ℕ)
    {ψ : HomotopyCategory.mk (L.compObj n).obj ⟶ HomotopyCategory.mk (L.pullObj n).obj}
    (hψ : homMk (triangleCompTruncEdge σ L.seq n) ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq n).symm) ≫
        ψ ≫ eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq n)) =
      triangleRawJ σ L.seq n ≫ homMk (trianglePullTruncEdge σ L.seq n)) :
    ψ = homMk (L.jMap n).edge := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hTrunc : IsTruncatedObject 0 (trianglePullObj σ L.seq n).obj := by
    rw [← congrArg PointedVertex.obj (L.pullObj_eq n)]
    exact L.isTruncatedObject_pull n
  have hBij := ((isLocalizationMorphism_zero_iff_bijective (triangleCompTruncEdge σ L.seq n)).1
    (isLocalizationMorphism_triangleCompTruncEdge σ L.seq n)).2 _ hTrunc
  have hEq := hBij.1 (hψ.trans (L.jMap_truncation_square n).symm)
  exact (cancel_mono (eqToHom _)).1 ((cancel_epi (eqToHom _)).1 hEq)

/-- **Direct characterization of `δMap n`:** in `ho(pointSlice X x)`, `L.δMap n` makes the
`0`-truncation square with the hemisphere-boundary restriction `triangleRawδ σ L.seq n` commute. -/
theorem δMap_truncation_square (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    homMk (trianglePullTruncEdge σ L.seq (n + 1)) ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq (n + 1)).symm) ≫
        homMk (L.δMap n).edge ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq n)) =
      triangleRawδ σ L.seq n ≫ homMk (triangleRelTruncEdge σ L.seq n) := by
  rw [homMk_eq_of_edge_eq (congrArg PointedVertex.obj (L.pullObj_eq (n + 1)))
    (congrArg PointedVertex.obj (L.relObj_eq n)) (L.δMap n).edge
    (triangleδMap σ L.seq n).edge (L.δMap_edge_eq n)]
  exact triangleδMap_truncation_square σ L.seq n

/-- **Uniqueness of `δMap n` from its hemisphere-boundary `0`-truncation square** in
`ho(pointSlice X x)`. -/
theorem eq_δMap_of_truncation_square (L : RelativeHomotopyTriangleSequence σ) (n : ℕ)
    {ψ : HomotopyCategory.mk (L.pullObj (n + 1)).obj ⟶ HomotopyCategory.mk (L.relObj n).obj}
    (hψ : homMk (trianglePullTruncEdge σ L.seq (n + 1)) ≫
        eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq (n + 1)).symm) ≫
        ψ ≫ eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq n)) =
      triangleRawδ σ L.seq n ≫ homMk (triangleRelTruncEdge σ L.seq n)) :
    ψ = homMk (L.δMap n).edge := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hTrunc : IsTruncatedObject 0 (triangleRelObj σ L.seq n).obj := by
    rw [← congrArg PointedVertex.obj (L.relObj_eq n)]
    exact L.isTruncatedObject_rel n
  have hBij := ((isLocalizationMorphism_zero_iff_bijective (trianglePullTruncEdge σ L.seq (n + 1))).1
    (isLocalizationMorphism_trianglePullTruncEdge σ L.seq (n + 1))).2 _ hTrunc
  have hEq := hBij.1 (hψ.trans (L.δMap_truncation_square n).symm)
  exact (cancel_mono (eqToHom _)).1 ((cancel_epi (eqToHom _)).1 hEq)

set_option maxHeartbeats 600000 in
/-- **Canonical uniqueness up to pointed isomorphism in `ho(pointSlice X x)`:** any two
`RelativeHomotopyTriangleSequence σ` are connected by pointed isomorphisms in every degree
commuting with `iMap`, `jMap`, and `δMap`. -/
theorem exists_iso (L₁ L₂ : RelativeHomotopyTriangleSequence σ) :
    ∃ (eRel : ∀ n, HomotopyCategory.mk (L₁.relObj n).obj ≅ HomotopyCategory.mk (L₂.relObj n).obj)
      (eComp : ∀ n, HomotopyCategory.mk (L₁.compObj n).obj ≅ HomotopyCategory.mk (L₂.compObj n).obj)
      (ePull : ∀ n, HomotopyCategory.mk (L₁.pullObj n).obj ≅ HomotopyCategory.mk (L₂.pullObj n).obj),
      (∀ n, homMk (L₁.relObj n).point ≫ (eRel n).hom = homMk (L₂.relObj n).point) ∧
      (∀ n, homMk (L₁.compObj n).point ≫ (eComp n).hom = homMk (L₂.compObj n).point) ∧
      (∀ n, homMk (L₁.pullObj n).point ≫ (ePull n).hom = homMk (L₂.pullObj n).point) ∧
      (∀ n, homMk (L₁.iMap n).edge ≫ (eComp n).hom = (eRel n).hom ≫ homMk (L₂.iMap n).edge) ∧
      (∀ n, homMk (L₁.jMap n).edge ≫ (ePull n).hom = (eComp n).hom ≫ homMk (L₂.jMap n).edge) ∧
      (∀ n, homMk (L₁.δMap n).edge ≫ (eRel n).hom = (ePull (n + 1)).hom ≫ homMk (L₂.δMap n).edge) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨eRelZ, eDomZ, ePullZ, hPtRelZ, hPtDomZ, hPtPullZ, hIZ, hJZ, hδZ⟩ :=
    L₁.seq.exists_iso L₂.seq
  let MΦ := mapHomotopyCategory (triangleSliceEquiv h)
  let eRel (n : ℕ) : HomotopyCategory.mk (L₁.relObj n).obj ≅ HomotopyCategory.mk (L₂.relObj n).obj :=
    eqToIso (congrArg (fun V : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex (Edge.id x)) ↦ HomotopyCategory.mk V.obj) (L₁.relObj_eq n)) ≪≫
      MΦ.mapIso (eRelZ n) ≪≫
      eqToIso (congrArg (fun V : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex (Edge.id x)) ↦ HomotopyCategory.mk V.obj) (L₂.relObj_eq n).symm)
  let eComp (n : ℕ) : HomotopyCategory.mk (L₁.compObj n).obj ≅ HomotopyCategory.mk (L₂.compObj n).obj :=
    eqToIso (congrArg (fun V : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex (Edge.id x)) ↦ HomotopyCategory.mk V.obj) (L₁.compObj_eq n)) ≪≫
      MΦ.mapIso (eDomZ n) ≪≫
      eqToIso (congrArg (fun V : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex (Edge.id x)) ↦ HomotopyCategory.mk V.obj) (L₂.compObj_eq n).symm)
  let ePull (n : ℕ) : HomotopyCategory.mk (L₁.pullObj n).obj ≅ HomotopyCategory.mk (L₂.pullObj n).obj :=
    eqToIso (congrArg (fun V : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex (Edge.id x)) ↦ HomotopyCategory.mk V.obj) (L₁.pullObj_eq n)) ≪≫
      MΦ.mapIso (ePullZ n) ≪≫
      eqToIso (congrArg (fun V : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex (Edge.id x)) ↦ HomotopyCategory.mk V.obj) (L₂.pullObj_eq n).symm)
  have hPtTransport : ∀ {V₁ V₂ : PointedVertex (simplicialOvercategory
        (SSet.const (overcategoryVertex h) :
          (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)))
        (overcategoryVertex (Edge.id (overcategoryVertex h)))}
      {W₁ W₂ : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex (Edge.id x))}
      (hW₁ : W₁ = trianglePointedVertexOfEq (triangleSliceEquiv_id h) (V₁.map (triangleSliceEquiv h)))
      (hW₂ : W₂ = trianglePointedVertexOfEq (triangleSliceEquiv_id h) (V₂.map (triangleSliceEquiv h)))
      (eV : HomotopyCategory.mk V₁.obj ≅ HomotopyCategory.mk V₂.obj),
      homMk V₁.point ≫ eV.hom = homMk V₂.point →
      homMk W₁.point ≫
          (eqToIso (congrArg (fun V : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
              (overcategoryVertex (Edge.id x)) ↦ HomotopyCategory.mk V.obj) hW₁) ≪≫
            MΦ.mapIso eV ≪≫
            eqToIso (congrArg (fun V : PointedVertex (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
              (overcategoryVertex (Edge.id x)) ↦ HomotopyCategory.mk V.obj) hW₂.symm)).hom =
        homMk W₂.point := by
    intro V₁ V₂ W₁ W₂ hW₁ hW₂ eV hPt
    subst hW₁ hW₂
    change homMk _ ≫ (𝟙 _ ≫ MΦ.map eV.hom ≫ 𝟙 _) = homMk _
    erw [Category.id_comp, Category.comp_id]
    have hMap := congrArg MΦ.map hPt
    rw [MΦ.map_comp] at hMap
    have hKey : ∀ {o o' a b : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
        (ho : o = o') (p₁ : Edge o a) (p₂ : Edge o b)
        (u : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b),
        homMk p₁ ≫ u = homMk p₂ → homMk (p₁.ofEq ho rfl) ≫ u = homMk (p₂.ofEq ho rfl) := by
      rintro o _ a b rfl p₁ p₂ u h; exact h
    exact hKey (triangleSliceEquiv_id h) (V₁.point.map (triangleSliceEquiv h))
      (V₂.point.map (triangleSliceEquiv h)) (MΦ.map eV.hom) hMap
  have hMapTransport : ∀ {A₁ B₁ A₂ B₂ : (simplicialOvercategory
        (SSet.const (overcategoryVertex h) :
          (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
      {a₁ b₁ a₂ b₂ : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (ha₁ : a₁ = (triangleSliceEquiv h).app (op ⦋0⦌) A₁)
      (hb₁ : b₁ = (triangleSliceEquiv h).app (op ⦋0⦌) B₁)
      (ha₂ : a₂ = (triangleSliceEquiv h).app (op ⦋0⦌) A₂)
      (hb₂ : b₂ = (triangleSliceEquiv h).app (op ⦋0⦌) B₂)
      (m₁ : Edge a₁ b₁) (m₂ : Edge a₂ b₂)
      (M₁ : Edge A₁ B₁) (M₂ : Edge A₂ B₂)
      (hm₁ : m₁.edge = (M₁.map (triangleSliceEquiv h)).edge)
      (hm₂ : m₂.edge = (M₂.map (triangleSliceEquiv h)).edge)
      (eA : HomotopyCategory.mk A₁ ≅ HomotopyCategory.mk A₂)
      (eB : HomotopyCategory.mk B₁ ≅ HomotopyCategory.mk B₂),
      homMk M₁ ≫ eB.hom = eA.hom ≫ homMk M₂ →
      homMk m₁ ≫ (eqToIso (congrArg HomotopyCategory.mk hb₁) ≪≫ MΦ.mapIso eB ≪≫
          eqToIso (congrArg HomotopyCategory.mk hb₂.symm)).hom =
        (eqToIso (congrArg HomotopyCategory.mk ha₁) ≪≫ MΦ.mapIso eA ≪≫
          eqToIso (congrArg HomotopyCategory.mk ha₂.symm)).hom ≫ homMk m₂ := by
    rintro A₁ B₁ A₂ B₂ _ _ _ _ rfl rfl rfl rfl m₁ m₂ M₁ M₂ hm₁ hm₂ eA eB hSq
    change homMk m₁ ≫ (𝟙 _ ≫ MΦ.map eB.hom ≫ 𝟙 _) = (𝟙 _ ≫ MΦ.map eA.hom ≫ 𝟙 _) ≫ homMk m₂
    erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    rw [Edge.ext hm₁, Edge.ext hm₂]
    have hMap := congrArg MΦ.map hSq
    rw [MΦ.map_comp, MΦ.map_comp] at hMap
    exact hMap
  refine ⟨eRel, eComp, ePull,
    fun n ↦ hPtTransport (L₁.relObj_eq n) (L₂.relObj_eq n) (eRelZ n) (hPtRelZ n),
    fun n ↦ hPtTransport (L₁.compObj_eq n) (L₂.compObj_eq n) (eDomZ n) (hPtDomZ n),
    fun n ↦ hPtTransport (L₁.pullObj_eq n) (L₂.pullObj_eq n) (ePullZ n) (hPtPullZ n),
    fun n ↦ hMapTransport (congrArg PointedVertex.obj (L₁.relObj_eq n))
      (congrArg PointedVertex.obj (L₁.compObj_eq n))
      (congrArg PointedVertex.obj (L₂.relObj_eq n))
      (congrArg PointedVertex.obj (L₂.compObj_eq n))
      (L₁.iMap n).edge (L₂.iMap n).edge (L₁.seq.iMap n).edge (L₂.seq.iMap n).edge
      (L₁.iMap_edge_eq n) (L₂.iMap_edge_eq n) (eRelZ n) (eDomZ n) (hIZ n),
    fun n ↦ hMapTransport (congrArg PointedVertex.obj (L₁.compObj_eq n))
      (congrArg PointedVertex.obj (L₁.pullObj_eq n))
      (congrArg PointedVertex.obj (L₂.compObj_eq n))
      (congrArg PointedVertex.obj (L₂.pullObj_eq n))
      (L₁.jMap n).edge (L₂.jMap n).edge (L₁.seq.jMap n).edge (L₂.seq.jMap n).edge
      (L₁.jMap_edge_eq n) (L₂.jMap_edge_eq n) (eDomZ n) (ePullZ n) (hJZ n),
    fun n ↦ hMapTransport (congrArg PointedVertex.obj (L₁.pullObj_eq (n + 1)))
      (congrArg PointedVertex.obj (L₁.relObj_eq n))
      (congrArg PointedVertex.obj (L₂.pullObj_eq (n + 1)))
      (congrArg PointedVertex.obj (L₂.relObj_eq n))
      (L₁.δMap n).edge (L₂.δMap n).edge (L₁.seq.δMap n).edge (L₂.seq.δMap n).edge
      (L₁.δMap_edge_eq n) (L₂.δMap_edge_eq n) (ePullZ (n + 1)) (eRelZ n) (hδZ n)⟩

/-- **Canonical uniqueness up to pointed isomorphism in the ordinary topos `Disc(X_{/x})`:**
any two `RelativeHomotopyTriangleSequence σ` are connected by pointed isomorphisms in
`discreteObjectsCategory (pointSlice X x)` commuting with `iMap`, `jMap`, and `δMap`. -/
theorem exists_iso_disc (L₁ L₂ : RelativeHomotopyTriangleSequence σ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (truncatedObjects 0
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let hId := isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x)
    ∃ (eRel : ∀ n, HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_rel n)) ≅
          HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_rel n)))
      (eComp : ∀ n, HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_comp n)) ≅
          HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_comp n)))
      (ePull : ∀ n, HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_pull n)) ≅
          HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_pull n))),
      (∀ n, homMk (discreteEdgeOf (L₁.relObj n).point hId (L₁.isTruncatedObject_rel n)) ≫
          (eRel n).hom =
        homMk (discreteEdgeOf (L₂.relObj n).point hId (L₂.isTruncatedObject_rel n))) ∧
      (∀ n, homMk (discreteEdgeOf (L₁.compObj n).point hId (L₁.isTruncatedObject_comp n)) ≫
          (eComp n).hom =
        homMk (discreteEdgeOf (L₂.compObj n).point hId (L₂.isTruncatedObject_comp n))) ∧
      (∀ n, homMk (discreteEdgeOf (L₁.pullObj n).point hId (L₁.isTruncatedObject_pull n)) ≫
          (ePull n).hom =
        homMk (discreteEdgeOf (L₂.pullObj n).point hId (L₂.isTruncatedObject_pull n))) ∧
      (∀ n, homMk (discreteEdgeOf (L₁.iMap n).edge (L₁.isTruncatedObject_rel n)
            (L₁.isTruncatedObject_comp n)) ≫ (eComp n).hom =
        (eRel n).hom ≫ homMk (discreteEdgeOf (L₂.iMap n).edge (L₂.isTruncatedObject_rel n)
            (L₂.isTruncatedObject_comp n))) ∧
      (∀ n, homMk (discreteEdgeOf (L₁.jMap n).edge (L₁.isTruncatedObject_comp n)
            (L₁.isTruncatedObject_pull n)) ≫ (ePull n).hom =
        (eComp n).hom ≫ homMk (discreteEdgeOf (L₂.jMap n).edge (L₂.isTruncatedObject_comp n)
            (L₂.isTruncatedObject_pull n))) ∧
      (∀ n, homMk (discreteEdgeOf (L₁.δMap n).edge (L₁.isTruncatedObject_pull (n + 1))
            (L₁.isTruncatedObject_rel n)) ≫ (eRel n).hom =
        (ePull (n + 1)).hom ≫ homMk (discreteEdgeOf (L₂.δMap n).edge
            (L₂.isTruncatedObject_pull (n + 1)) (L₂.isTruncatedObject_rel n))) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (truncatedObjects 0
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
    SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨eRel, eComp, ePull, hPtRel, hPtComp, hPtPull, hI, hJ, hδ⟩ := L₁.exists_iso L₂
  let I := mapHomotopyCategory (truncatedObjects 0
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))).ι
  obtain ⟨ff⟩ : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 _)).ordinary
  let eRelD (n : ℕ) := ff.preimageIso (X := HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_rel n)))
    (Y := HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_rel n))) (eRel n)
  let eCompD (n : ℕ) := ff.preimageIso (X := HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_comp n)))
    (Y := HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_comp n))) (eComp n)
  let ePullD (n : ℕ) := ff.preimageIso (X := HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_pull n)))
    (Y := HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_pull n))) (ePull n)
  have hRelMap (n : ℕ) : I.map (eRelD n).hom = (eRel n).hom :=
    ff.map_preimage (X := HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_rel n)))
      (Y := HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_rel n))) (eRel n).hom
  have hCompMap (n : ℕ) : I.map (eCompD n).hom = (eComp n).hom :=
    ff.map_preimage (X := HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_comp n)))
      (Y := HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_comp n))) (eComp n).hom
  have hPullMap (n : ℕ) : I.map (ePullD n).hom = (ePull n).hom :=
    ff.map_preimage (X := HomotopyCategory.mk (discreteObj (L₁.isTruncatedObject_pull n)))
      (Y := HomotopyCategory.mk (discreteObj (L₂.isTruncatedObject_pull n))) (ePull n).hom
  refine ⟨eRelD, eCompD, ePullD, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; apply ff.map_injective; rw [I.map_comp]
    change (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _)) ≫ I.map (eRelD n).hom =
      (mapHomotopyCategory (truncatedObjects 0 _).ι).map (homMk (discreteEdgeOf _ _ _))
    rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf,
      hRelMap n]
    exact hPtRel n
  · intro n; apply ff.map_injective; rw [I.map_comp]
    change (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _)) ≫ I.map (eCompD n).hom =
      (mapHomotopyCategory (truncatedObjects 0 _).ι).map (homMk (discreteEdgeOf _ _ _))
    rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf,
      hCompMap n]
    exact hPtComp n
  · intro n; apply ff.map_injective; rw [I.map_comp]
    change (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _)) ≫ I.map (ePullD n).hom =
      (mapHomotopyCategory (truncatedObjects 0 _).ι).map (homMk (discreteEdgeOf _ _ _))
    rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf,
      hPullMap n]
    exact hPtPull n
  · intro n; apply ff.map_injective; rw [I.map_comp, I.map_comp]
    change (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _)) ≫ I.map (eCompD n).hom =
      I.map (eRelD n).hom ≫ (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _))
    rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf,
      hRelMap n, hCompMap n]
    exact hI n
  · intro n; apply ff.map_injective; rw [I.map_comp, I.map_comp]
    change (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _)) ≫ I.map (ePullD n).hom =
      I.map (eCompD n).hom ≫ (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _))
    rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf,
      hCompMap n, hPullMap n]
    exact hJ n
  · intro n; apply ff.map_injective; rw [I.map_comp, I.map_comp]
    change (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _)) ≫ I.map (eRelD n).hom =
      I.map (ePullD (n + 1)).hom ≫ (mapHomotopyCategory (truncatedObjects 0 _).ι).map
        (homMk (discreteEdgeOf _ _ _))
    rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf,
      hPullMap (n + 1), hRelMap n]
    exact hδ n

end RelativeHomotopyTriangleSequence

end TriangleSequence

/-! ### Section 3: Geometric forgetful-projection identification of `i_n` -/

section ForgetfulIdentification

private theorem triangle_mapHomotopyCategory_comp_eq {A B D : SSet.{u}} (F : A ⟶ B) (G : B ⟶ D) :
    mapHomotopyCategory (F ≫ G) = mapHomotopyCategory F ⋙ mapHomotopyCategory G := by
  let e : mapHomotopyCategory (F ≫ G) ≅ mapHomotopyCategory F ⋙ mapHomotopyCategory G :=
    Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _)
      fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ φ ↦ ?_)
  change (mapHomotopyCategory (F ≫ G)).map φ =
    eqToHom rfl ≫ (mapHomotopyCategory G).map ((mapHomotopyCategory F).map φ) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (Category.comp_id _).symm.trans ((e.hom.naturality φ).trans (Category.id_comp _))

private theorem triangle_simplicialOvercategoryRestrict_comp_eq {C A B D : SSet.{u}} {p : D ⟶ C}
    {r : B ⟶ C} {s : A ⟶ C} (g : A ⟶ B) (k : B ⟶ D)
    (hk : k ≫ p = r) (hg : g ≫ r = s) :
    simplicialOvercategoryRestrict k hk ≫ simplicialOvercategoryRestrict g hg =
      simplicialOvercategoryRestrict (g ≫ k) (by rw [Category.assoc, hk, hg]) := by
  apply (simplicialOvercategoryHomEquiv s (simplicialOvercategory p)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict k hk),
    simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict (g ≫ k) _),
    simplicialOvercategoryHomEquiv_restrict,
    ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

private theorem triangle_simplicialOvercategoryRestrict_congr {C A B : SSet.{u}} {p : B ⟶ C}
    {r : A ⟶ C} {g g' : A ⟶ B} (h : g = g') (hg : g ≫ p = r) (hg' : g' ≫ p = r) :
    simplicialOvercategoryRestrict g hg = simplicialOvercategoryRestrict g' hg' := by
  subst h; rfl

/-- Given an edge `e : a ⟶ b` in a quasicategory `C`, a cone `qS` over `overcategoryVertex e` in
`C_{/b}` of shape `Equator n`, and a limit cone `q₀` over `a` in `C` of shape `Equator n`,
`forgetfulConeMap` is the evaluation at `boundaryLastVertex n` of the unique morphism of cones
`(qS ≫ π_b) ⟶ q₀` in `ho(C_{/const a})`. -/
def forgetfulConeMap {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌} (e : Edge a b) (n : ℕ)
    (qS : simplicialJoin (Δ[0] : SSet.{u}) (Equator.{u} n) ⟶
      simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C))
    (hqS : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator.{u} n) ≫ qS =
      SSet.const (overcategoryVertex e))
    (q₀ : simplicialJoin (Δ[0] : SSet.{u}) (Equator.{u} n) ⟶ C)
    (hq₀ : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator.{u} n) ≫ q₀ = SSet.const a)
    (hlim₀ : IsLimitDiagram q₀) :
    HomotopyCategory.mk (cotensorEvaluation
        (qS ≫ simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C))
        (by rw [← Category.assoc, hqS, SSet.const_comp,
          simplicialOvercategoryProjection_overcategoryVertex e])
        (boundaryLastVertex n)) ⟶
      HomotopyCategory.mk (cotensorEvaluation q₀ hq₀ (boundaryLastVertex n)) :=
  let πb := simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)
  let hqSπ : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator.{u} n) ≫ (qS ≫ πb) = SSet.const a := by
    rw [← Category.assoc, hqS, SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex e]
  let E₀ := constantSliceRestrict a (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator n)
  let tq₀ := (isTerminal_coneSliceVertex hq₀ hlim₀).some
  eqToHom (congrArg HomotopyCategory.mk
      (constantSliceRestrict_coneSliceVertex (SSet.const (boundaryLastVertex n)) hqSπ).symm) ≫
    (mapHomotopyCategory E₀).map (tq₀.from (HomotopyCategory.mk (coneSliceVertex (qS ≫ πb) hqSπ))) ≫
    eqToHom (congrArg HomotopyCategory.mk
      (constantSliceRestrict_coneSliceVertex (SSet.const (boundaryLastVertex n)) hq₀))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- **Direct geometric identification of `rawI n`:** for any `ArrowConeBundle e`, `B.rawI n`
coincides with `forgetfulConeMap e n qS hqS q₀ hq₀ hlim₀`, where `qS` is the limit cone over
`overcategoryVertex e` in `C_{/b}` corresponding to `B.fibJoin n` and `q₀` is the limit cone over
`a` in `C` obtained by restricting `B.dom n` along `arrowShapeZero (𝟙 (Equator n))`. -/
theorem RelativeHomotopySequence.ArrowConeBundle.rawI_eq_forgetfulConeMap
    {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} {e : Edge a b} (B : ArrowConeBundle e) (n : ℕ)
    (qS : simplicialJoin (Δ[0] : SSet.{u}) (Equator.{u} n) ⟶
      simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C))
    (hqS : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator.{u} n) ≫ qS =
      SSet.const (overcategoryVertex e))
    (hComp : qS ≫ simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinInl (Equator.{u} n) (Δ[0] : SSet.{u})) ≫ (B.fibJoin n).cone) :
    let πb := simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)
    let z₀ : Equator.{u} n ⟶ domShape.{u} n := arrowShapeZero (𝟙 (Equator n))
    let hz₀ : z₀ ≫ edgeDiagram e (arrowShapeProj (𝟙 (Equator n))) = SSet.const a := by
      rw [edgeDiagram, ← Category.assoc, arrowShapeZero_proj, const_zero_comp_edge]
    let q₀ : simplicialJoin (Δ[0] : SSet.{u}) (Equator.{u} n) ⟶ C :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ z₀) ≫ (B.dom n).cone
    let hq₀ : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator.{u} n) ≫ q₀ = SSet.const a := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, (B.dom n).base_eq, hz₀]
    let hqSπ : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator.{u} n) ≫ (qS ≫ πb) = SSet.const a := by
      rw [← Category.assoc, hqS, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex e]
    ∃ (hlim₀ : IsLimitDiagram q₀)
      (hEvalFib : cotensorEvaluation (qS ≫ πb) hqSπ (boundaryLastVertex n) = B.fibJoinVertex n)
      (hEvalDom : cotensorEvaluation q₀ hq₀ (boundaryLastVertex n) = B.domVertex n),
      B.rawI n =
        eqToHom (congrArg HomotopyCategory.mk hEvalFib.symm) ≫
          forgetfulConeMap e n qS hqS q₀ hq₀ hlim₀ ≫
          eqToHom (congrArg HomotopyCategory.mk hEvalDom) := by
  let πb := simplicialOvercategoryProjection (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)
  let z₀ : Equator.{u} n ⟶ domShape.{u} n := arrowShapeZero (𝟙 (Equator n))
  have hz₀ : z₀ ≫ edgeDiagram e (arrowShapeProj (𝟙 (Equator n))) = SSet.const a := by
    rw [edgeDiagram, ← Category.assoc, arrowShapeZero_proj, const_zero_comp_edge]
  let q₀ : simplicialJoin (Δ[0] : SSet.{u}) (Equator.{u} n) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ z₀) ≫ (B.dom n).cone
  have hq₀ : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator.{u} n) ≫ q₀ = SSet.const a := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, (B.dom n).base_eq, hz₀]
  have hqSπ : simplicialJoinInr (Δ[0] : SSet.{u}) (Equator.{u} n) ≫ (qS ≫ πb) = SSet.const a := by
    rw [← Category.assoc, hqS, SSet.const_comp,
      simplicialOvercategoryProjection_overcategoryVertex e]
  let : (simplicialOvercategory (edgeDiagram e (arrowShapeProj (𝟙 (Equator.{u} n))))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const a : Equator.{u} n ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let R := simplicialOvercategoryRestrict z₀ hz₀
  have hCat : categoricalEquivalences R :=
    categoricalEquivalences_of_trivialKanFibrations (trivialKanFibrations_restrict_domZero e (Equator n))
  have hAppDom : R.app (op ⦋0⦌) (coneSliceVertex (B.dom n).cone (B.dom n).base_eq) =
      coneSliceVertex q₀ hq₀ := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  have hlim₀ : IsLimitDiagram q₀ := by
    have hFin := isFinal_coneSliceVertex (B.dom n).isLimit (B.dom n).base_eq
    have hEq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences R hCat
    have hFin' := (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEq _).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin))
    rw [hAppDom] at hFin'
    have key : ∀ {p : Equator.{u} n ⟶ C} (hp : simplicialJoinInr _ _ ≫ q₀ = p),
        IsFinal (simplicialOvercategory p) (coneSliceVertex q₀ hp) → IsLimitDiagram q₀ := by
      intro p hp hf; subst hp; exact hf
    exact key hq₀ hFin'
  have hEvalFib : cotensorEvaluation (qS ≫ πb) hqSπ (boundaryLastVertex n) = B.fibJoinVertex n := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [cotensorEvaluation, coneSliceVertex, Equiv.apply_symm_apply]
    change _ = (simplicialOvercategoryVertexEquiv _ (edgeConeEval e (B.fibJoin n).cone
      (B.fibJoin n).base_eq (fibJoinBase n) _)).val
    rw [edgeConeEval, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    dsimp only
    rw [hComp, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]
  have hEvalDom : cotensorEvaluation q₀ hq₀ (boundaryLastVertex n) = B.domVertex n := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [cotensorEvaluation, coneSliceVertex, Equiv.apply_symm_apply]
    change _ = (simplicialOvercategoryVertexEquiv _ (edgeConeEval e (B.dom n).cone
      (B.dom n).base_eq (domBase n) _)).val
    rw [edgeConeEval, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    dsimp only [q₀]
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp]
  refine ⟨hlim₀, hEvalFib, hEvalDom, ?_⟩
  let φ₁ : domShape.{u} n ⟶ fibArrowShape.{u} n := domToHemiTgt n ≫ hemiTgtToFibArrow n
  have hφ₁ : φ₁ ≫ arrowShapeProj (stdSimplex.isTerminalObj₀.from (Equator n)) =
      arrowShapeProj (𝟙 (Equator n)) := by
    dsimp only [φ₁]
    rw [Category.assoc, hemiTgtToFibArrow, arrowShapeMap_proj, domToHemiTgt, arrowShapeMap_proj]
  let φI : domShape.{u} n ⟶ fibJoinShape.{u} n := φ₁ ≫ fibArrowToJoin n
  have hφI : φI ≫ fibJoinProj n = arrowShapeProj (𝟙 (Equator n)) := by
    rw [Category.assoc, fibArrowToJoin_proj, hφ₁]
  have hφI_base : φI.app (op ⦋0⦌) (domBase n) = fibJoinBase n := by
    change (fibArrowToJoin n).app (op ⦋0⦌) ((hemiTgtToFibArrow n).app (op ⦋0⦌)
      ((domToHemiTgt n).app (op ⦋0⦌) (domBase n))) = fibJoinBase n
    rw [domToHemiTgt_base, hemiTgtToFibArrow_base, fibArrowToJoin_base]
  have hRawI : B.rawI n =
      edgeConeResMap e (B.fibJoin n).cone (B.fibJoin n).base_eq (B.dom n).cone (B.dom n).base_eq
        (B.dom n).isLimit φI hφI (fibJoinBase n) (fibJoinBase_proj n) (domBase n) (domBase_proj n)
        hφI_base := by
    dsimp only [ArrowConeBundle.rawI, ArrowConeBundle.fibJoinToArrowIso,
      ArrowConeBundle.fibArrowToHemiTgtIso, asIso_hom, EdgeLimitCone.res]
    rw [← Category.assoc, edgeConeResMap_comp, edgeConeResMap_comp]
    exact edgeConeResMap_congr e _ _ _ _ _ (Category.assoc _ _ _).symm _ _ _ _ _ _ _ _
  have hz₀_φI : z₀ ≫ φI = simplicialJoinInl (Equator.{u} n) (Δ[0] : SSet.{u}) := by
    dsimp only [z₀, φI, φ₁]
    rw [← Category.assoc, ← Category.assoc, domToHemiTgt, arrowShapeZero_map, Category.id_comp,
      hemiTgtToFibArrow, arrowShapeZero_map, Category.id_comp, fibArrowToJoin_zero]
  let Rφ := simplicialOvercategoryRestrict φI (edgeDiagram_precomp e φI hφI)
  let E₀ := constantSliceRestrict a (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator n)
  let Edom := simplicialOvercategoryRestrict (SSet.const (domBase n) : (Δ[0] : SSet.{u}) ⟶ domShape n)
    (const_edgeDiagram_eq e (domBase n) (domBase_proj n))
  have hRE₀ : R ≫ E₀ = Edom := by
    refine (triangle_simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans ?_
    exact triangle_simplicialOvercategoryRestrict_congr
      (SSet.const_comp (boundaryLastVertex n) z₀) _ _
  have hAppFib : R.app (op ⦋0⦌) (Rφ.app (op ⦋0⦌) (coneSliceVertex (B.fibJoin n).cone
      (B.fibJoin n).base_eq)) = coneSliceVertex (qS ≫ πb) hqSπ := by
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, hz₀_φI, hComp]
  let tDom := (isTerminal_coneSliceVertex (B.dom n).base_eq (B.dom n).isLimit).some
  let tq₀ := (isTerminal_coneSliceVertex hq₀ hlim₀).some
  have hFrom : (mapHomotopyCategory R).map
        (tDom.from (HomotopyCategory.mk (Rφ.app (op ⦋0⦌) (coneSliceVertex (B.fibJoin n).cone
          (B.fibJoin n).base_eq)))) ≫ eqToHom (congrArg HomotopyCategory.mk hAppDom) =
      eqToHom (congrArg HomotopyCategory.mk hAppFib) ≫
        tq₀.from (HomotopyCategory.mk (coneSliceVertex (qS ≫ πb) hqSπ)) :=
    tq₀.hom_ext _ _
  have hMapEq : mapHomotopyCategory Edom = mapHomotopyCategory R ⋙ mapHomotopyCategory E₀ := by
    rw [← hRE₀]; exact triangle_mapHomotopyCategory_comp_eq R E₀
  have hNat := Functor.congr_hom hMapEq
    (tDom.from (HomotopyCategory.mk (Rφ.app (op ⦋0⦌) (coneSliceVertex (B.fibJoin n).cone
      (B.fibJoin n).base_eq))))
  have hEdomDom : Edom.app (op ⦋0⦌) (coneSliceVertex (B.dom n).cone (B.dom n).base_eq) =
      E₀.app (op ⦋0⦌) (coneSliceVertex q₀ hq₀) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hRE₀.symm (op ⦋0⦌)) _).trans
      (congrArg (E₀.app (op ⦋0⦌)) hAppDom)
  have hEdomFib : Edom.app (op ⦋0⦌) (Rφ.app (op ⦋0⦌) (coneSliceVertex (B.fibJoin n).cone
      (B.fibJoin n).base_eq)) = E₀.app (op ⦋0⦌) (coneSliceVertex (qS ≫ πb) hqSπ) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hRE₀.symm (op ⦋0⦌)) _).trans
      (congrArg (E₀.app (op ⦋0⦌)) hAppFib)
  have hNat' : (mapHomotopyCategory Edom).map
        (tDom.from (HomotopyCategory.mk (Rφ.app (op ⦋0⦌) (coneSliceVertex (B.fibJoin n).cone
          (B.fibJoin n).base_eq)))) ≫
        eqToHom (congrArg HomotopyCategory.mk hEdomDom) =
      eqToHom (congrArg HomotopyCategory.mk hEdomFib) ≫
        (mapHomotopyCategory E₀).map (tq₀.from (HomotopyCategory.mk (coneSliceVertex (qS ≫ πb) hqSπ))) := by
    have h1 := congrArg (mapHomotopyCategory E₀).map hFrom
    rw [(mapHomotopyCategory E₀).map_comp, (mapHomotopyCategory E₀).map_comp,
      eqToHom_map, eqToHom_map] at h1
    have hCancel : ∀ {𝒞 : Type u} [Category.{u} 𝒞] {x0 x1 x2 y0 y1 y2 : 𝒞}
        (hx01 : x0 = x1) (hx12 : x1 = x2) (hy10 : y1 = y0) (hy02 : y0 = y2)
        {u : x1 ⟶ y1} {v : x2 ⟶ y2} {w : x0 ⟶ y0},
        w = eqToHom hx01 ≫ u ≫ eqToHom hy10 →
        u ≫ eqToHom (hy10.trans hy02) = eqToHom hx12 ≫ v →
        w ≫ eqToHom hy02 = eqToHom (hx01.trans hx12) ≫ v := by
      rintro 𝒞 _ x0 _ _ y0 _ _ rfl rfl rfl rfl u v w hw h
      simpa [hw] using h
    exact hCancel
      (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hRE₀.symm (op ⦋0⦌)) _))
      (congrArg HomotopyCategory.mk (congrArg (E₀.app (op ⦋0⦌)) hAppFib))
      (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hRE₀ (op ⦋0⦌)) _))
      (congrArg HomotopyCategory.mk hEdomDom)
      hNat h1
  rw [hRawI]
  dsimp only [edgeConeResMap, forgetfulConeMap]
  have hStep : ∀ {𝒞 : Type u} [Category.{u} 𝒞] {x0 x1 x2 x3 y0 y1 y2 : 𝒞}
      (h01 : x0 = x1) (h02 : x0 = x2) (h23 : x2 = x3) (hy12 : y1 = y2) (hy20 : y2 = y0)
      {u : x1 ⟶ y0} {v : x3 ⟶ y1},
      u ≫ eqToHom (hy20.symm.trans hy12.symm) =
        eqToHom (h01.symm.trans (h02.trans h23)) ≫ v →
      eqToHom h01 ≫ u = eqToHom h02 ≫ (eqToHom h23 ≫ v ≫ eqToHom hy12) ≫ eqToHom hy20 := by
    rintro 𝒞 _ x0 _ _ _ y0 _ _ rfl rfl rfl rfl rfl u v h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
    exact h
  exact hStep _ (congrArg HomotopyCategory.mk hEvalFib.symm) _ _
    (congrArg HomotopyCategory.mk hEvalDom) hNat'

set_option backward.isDefEq.respectTransparency false in
/-- **Direct geometric identification of `L.iMap n` for a composable triangle `σ`:**
there exist limit cones `qS` (presenting `(overcategoryVertex (triangleEdgeInSlice σ))^{Sⁿ}` in
`(X_{/z})_{/v_g}`) and `q₀` (presenting `(overcategoryVertex h)^{Sⁿ}` in `X_{/z}`) such that
`triangleRawI σ L.seq n` equals the `triangleSliceEquiv h`-transport of the forgetful
slice-projection cone morphism `forgetfulConeMap (triangleEdgeInSlice σ) n qS hqS q₀ hq₀ hlim₀`,
and `L.iMap n` is the unique morphism on `0`-truncations induced by that forgetful projection. -/
theorem RelativeHomotopyTriangleSequence.exists_iMap_eq_forgetfulProjection
    {X : SSet.{u + 1}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} (L : RelativeHomotopyTriangleSequence σ) (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let Xz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let πvg := simplicialOvercategoryProjection
      (SSet.const (overcategoryVertex g) : (Δ[0] : SSet.{u + 1}) ⟶ Xz)
    let Φh := triangleSliceEquiv h
    ∃ (qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶
        simplicialOvercategory (SSet.const (overcategoryVertex g) : (Δ[0] : SSet.{u + 1}) ⟶ Xz))
      (hqS : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫ qS =
        SSet.const (overcategoryVertex (triangleEdgeInSlice σ)))
      (_ : IsLimitDiagram qS)
      (q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ Xz)
      (hq₀ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫ q₀ =
        SSet.const (overcategoryVertex h))
      (hlim₀ : IsLimitDiagram q₀)
      (hEvalFib : cotensorEvaluation (qS ≫ πvg)
          (by rw [← Category.assoc, hqS, SSet.const_comp,
            simplicialOvercategoryProjection_overcategoryVertex (triangleEdgeInSlice σ)])
          (boundaryLastVertex n) = L.seq.cones.fibJoinVertex n)
      (hEvalDom : cotensorEvaluation q₀ hq₀ (boundaryLastVertex n) = L.seq.cones.domVertex n),
      triangleRawI σ L.seq n =
        eqToHom (congrArg HomotopyCategory.mk (congrArg (Φh.app (op ⦋0⦌)) hEvalFib.symm)) ≫
          (mapHomotopyCategory Φh).map (forgetfulConeMap (triangleEdgeInSlice σ) n qS hqS q₀ hq₀ hlim₀) ≫
          eqToHom (congrArg HomotopyCategory.mk (congrArg (Φh.app (op ⦋0⦌)) hEvalDom)) ∧
      homMk (triangleRelTruncEdge σ L.seq n) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq n).symm) ≫
          homMk (L.iMap n).edge ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.compObj_eq n)) =
        (eqToHom (congrArg HomotopyCategory.mk (congrArg (Φh.app (op ⦋0⦌)) hEvalFib.symm)) ≫
          (mapHomotopyCategory Φh).map (forgetfulConeMap (triangleEdgeInSlice σ) n qS hqS q₀ hq₀ hlim₀) ≫
          eqToHom (congrArg HomotopyCategory.mk (congrArg (Φh.app (op ⦋0⦌)) hEvalDom))) ≫
        homMk (triangleCompTruncEdge σ L.seq n) := by
  let Xz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Xz.Quasicategory := quasicategory_simplicialOvercategory _
  let e := triangleEdgeInSlice σ
  let πvg := simplicialOvercategoryProjection
    (SSet.const (overcategoryVertex g) : (Δ[0] : SSet.{u + 1}) ⟶ Xz)
  let Q := L.seq.cones.fibJoin n
  have hDiag : overcategoryJoinDiagram (SSet.const (overcategoryVertex g))
      (SSet.const (overcategoryVertex e) : Equator.{u + 1} n ⟶ _) =
      edgeDiagram e (fibJoinProj n) := by
    have hC : (SSet.const (overcategoryVertex e) : Equator.{u + 1} n ⟶ _) =
        stdSimplex.isTerminalObj₀.from (Equator n) ≫ SSet.yonedaEquiv.symm (overcategoryVertex e) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hC, overcategoryJoinDiagram_comp]
    have hV : overcategoryJoinDiagram (SSet.const (overcategoryVertex g))
        (SSet.yonedaEquiv.symm (overcategoryVertex e)) =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge := by
      rw [overcategoryJoinDiagram, ← simplicialOvercategoryVertexEquiv_apply_val,
        simplicialOvercategoryVertexEquiv_overcategoryVertex]
    rw [hV, ← Category.assoc]
    rfl
  obtain ⟨qS, hqS, hAmb, hLimS⟩ := exists_limitDiagram_overcategory
    (SSet.const (overcategoryVertex g))
    (SSet.const (overcategoryVertex e) : Equator.{u + 1} n ⟶ _)
    (r := Q.cone) (Q.base_eq.trans hDiag.symm) Q.isLimit
  have hComp : qS ≫ πvg =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        simplicialJoinInl (Equator n) (Δ[0] : SSet.{u + 1})) ≫ Q.cone := by
    rw [← simplicialJoinInl_overcategoryJoinDiagram, ← hAmb, overcategoryAmbientCone,
      ← Category.assoc]
    congr 1
    rw [Iso.eq_comp_inv]
    exact LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator (Δ[0] : SSet.{u + 1})
      (Equator n) (Δ[0] : SSet.{u + 1})
  obtain ⟨hlim₀, hEvalFib, hEvalDom, hRawI⟩ := L.seq.cones.rawI_eq_forgetfulConeMap n qS hqS hComp
  let z₀ : Equator.{u + 1} n ⟶ domShape.{u + 1} n := arrowShapeZero (𝟙 (Equator n))
  have hz₀ : z₀ ≫ edgeDiagram e (arrowShapeProj (𝟙 (Equator n))) =
      SSet.const (overcategoryVertex h) := by
    rw [edgeDiagram, ← Category.assoc, arrowShapeZero_proj, const_zero_comp_edge]
  let q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ Xz :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ z₀) ≫ (L.seq.cones.dom n).cone
  have hq₀ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫ q₀ =
      SSet.const (overcategoryVertex h) := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      (L.seq.cones.dom n).base_eq, hz₀]
  have hRawI_X : triangleRawI σ L.seq n =
      eqToHom (congrArg HomotopyCategory.mk
        (congrArg ((triangleSliceEquiv h).app (op ⦋0⦌)) hEvalFib.symm)) ≫
      (mapHomotopyCategory (triangleSliceEquiv h)).map
        (forgetfulConeMap e n qS hqS q₀ hq₀ hlim₀) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (congrArg ((triangleSliceEquiv h).app (op ⦋0⦌)) hEvalDom)) := by
    dsimp only [triangleRawI]
    rw [hRawI, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  refine ⟨qS, hqS, hLimS, q₀, hq₀, hlim₀, hEvalFib, hEvalDom, hRawI_X, ?_⟩
  rw [← hRawI_X]
  exact L.iMap_truncation_square n

end ForgetfulIdentification

/-! ### Section 4: Geometric `cotensorComponentsMap` identification of `j_n` (HTT Lemma 6.5.1.9) -/

section FunctorialJIdentification

open HigherToposTheory.Chapter5.ArrowLimits

private def prismJoinLeftMap :
    (Δ[3] : SSet.{u}) ⟶ simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) :=
  (simplicialJoinStdIso 1 1).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)

private def prismJoinRightMap :
    (Δ[3] : SSet.{u}) ⟶ simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) :=
  (simplicialJoinStdIso 1 1).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂)

private def prismLeftVert (a : Fin 2) (b : Fin 3) : Fin 4 :=
  if a = 0 then
    if b = 0 then 0 else 1
  else
    if b = 2 then 3 else 2

private def prismRightVert (a : Fin 2) (b : Fin 3) : Fin 4 :=
  if a = 0 then
    if b = 0 then 0 else if b = 1 then 1 else 2
  else
    3

private theorem prismMidVert_mono (a₁ a₂ : Fin 2) (b₁ b₂ : Fin 3)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (if a₁ = 0 then if b₁ = 0 then (0 : Fin 3) else 1 else 2) ≤
      (if a₂ = 0 then if b₂ = 0 then (0 : Fin 3) else 1 else 2) := by
  revert a₁ a₂ b₁ b₂ ha hb; decide

private theorem prismLeft_eq_mid (a : Fin 2) (b : Fin 3)
    (h02 : ¬ (a = 0 ∧ b = 2)) (h101 : ¬ (a = 1 ∧ b.val ≤ 1)) :
    prismLeftVert a b =
      (SimplexCategory.δ (2 : Fin 4)).toOrderHom
        (if a = 0 then if b = 0 then (0 : Fin 3) else 1 else 2) := by
  revert a b h02 h101; decide

private theorem prismRight_eq_mid (a : Fin 2) (b : Fin 3)
    (h02 : ¬ (a = 0 ∧ b = 2)) (h101 : ¬ (a = 1 ∧ b.val ≤ 1)) :
    prismRightVert a b =
      (SimplexCategory.δ (2 : Fin 4)).toOrderHom
        (if a = 0 then if b = 0 then (0 : Fin 3) else 1 else 2) := by
  revert a b h02 h101; decide

private theorem prismLeftVert_mono_case (a₁ a₂ : Fin 2) (b₁ b₂ : Fin 3)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hi : ¬ (a₁ = 0 ∧ b₁ = 2)) (hj : ¬ (a₂ = 0 ∧ b₂ = 2)) :
    prismLeftVert a₁ b₁ ≤ prismLeftVert a₂ b₂ := by
  revert a₁ a₂ b₁ b₂ ha hb hi hj; decide

private theorem prismRightVert_mono_case (a₁ a₂ : Fin 2) (b₁ b₂ : Fin 3)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hi : ¬ (a₁ = 1 ∧ b₁.val ≤ 1)) (hj : ¬ (a₂ = 1 ∧ b₂.val ≤ 1)) :
    prismRightVert a₁ b₁ ≤ prismRightVert a₂ b₂ := by
  revert a₁ a₂ b₁ b₂ ha hb hi hj; decide

private theorem prismJoin_agree_on_common {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌)
    (t : (Δ[2] : SSet.{u}) _⦋m⦌)
    (h02 : ∀ k, ¬ (stdSimplex.asOrderHom s k = 0 ∧ stdSimplex.asOrderHom t k = 2))
    (h101 : ∀ k, ¬ (stdSimplex.asOrderHom s k = 1 ∧ (stdSimplex.asOrderHom t k).val ≤ 1))
    (hsL : Monotone (fun k ↦ prismLeftVert (stdSimplex.asOrderHom s k) (stdSimplex.asOrderHom t k)))
    (hsR : Monotone (fun k ↦ prismRightVert (stdSimplex.asOrderHom s k) (stdSimplex.asOrderHom t k))) :
    prismJoinLeftMap.{u}.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨_, hsL⟩)) =
    prismJoinRightMap.{u}.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨_, hsR⟩)) := by
  let f : Fin (m + 1) →o Fin 3 :=
    ⟨fun k ↦ if stdSimplex.asOrderHom s k = 0 then
        if stdSimplex.asOrderHom t k = 0 then 0 else 1
      else 2,
      fun i j hij ↦ prismMidVert_mono _ _ _ _ ((stdSimplex.asOrderHom s).monotone hij)
        ((stdSimplex.asOrderHom t).monotone hij)⟩
  let g : (Δ[2] : SSet.{u}) ⟶ Δ[3] := stdSimplex.δ (2 : Fin 4)
  have hL : stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨_, hsL⟩) =
      g.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f)) := by
    apply stdSimplex.ext; intro k
    exact prismLeft_eq_mid _ _ (h02 k) (h101 k)
  have hR : stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨_, hsR⟩) =
      g.app (op ⦋m⦌) (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk f)) := by
    apply stdSimplex.ext; intro k
    exact prismRight_eq_mid _ _ (h02 k) (h101 k)
  rw [hL, hR]
  have hg : g ≫ prismJoinLeftMap.{u} = g ≫ prismJoinRightMap.{u} := by
    have hFactor : g ≫ (simplicialJoinStdIso.{u} 1 1).inv =
        (simplicialJoinStdIso 1 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (𝟙 (⦋1⦌ : SimplexCategory)) (SimplexCategory.δ (0 : Fin 2))
      rw [CategoryTheory.Functor.map_id stdSimplex ⦋1⦌] at hNat
      erw [hNat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    dsimp only [prismJoinLeftMap, prismJoinRightMap]
    rw [← Category.assoc, ← Category.assoc, hFactor, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp, Category.id_comp,
      SSet.horn₂₂.isPushout.w]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋m⦌)) _

private theorem prismLeftVert_monotone {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌)
    (t : (Δ[2] : SSet.{u}) _⦋m⦌)
    (h02 : ∀ k, ¬ (stdSimplex.asOrderHom s k = 0 ∧ stdSimplex.asOrderHom t k = 2)) :
    Monotone (fun k ↦ prismLeftVert (stdSimplex.asOrderHom s k) (stdSimplex.asOrderHom t k)) :=
  fun i j hij ↦ prismLeftVert_mono_case _ _ _ _ ((stdSimplex.asOrderHom s).monotone hij)
    ((stdSimplex.asOrderHom t).monotone hij) (h02 i) (h02 j)

private theorem prismRightVert_monotone {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌)
    (t : (Δ[2] : SSet.{u}) _⦋m⦌)
    (h101 : ∀ k, ¬ (stdSimplex.asOrderHom s k = 1 ∧ (stdSimplex.asOrderHom t k).val ≤ 1)) :
    Monotone (fun k ↦ prismRightVert (stdSimplex.asOrderHom s k) (stdSimplex.asOrderHom t k)) :=
  fun i j hij ↦ prismRightVert_mono_case _ _ _ _ ((stdSimplex.asOrderHom s).monotone hij)
    ((stdSimplex.asOrderHom t).monotone hij) (h101 i) (h101 j)

private theorem prism_no101_of_not_no02 {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌)
    (t : (Δ[2] : SSet.{u}) _⦋m⦌)
    (h : ¬ ∀ k, ¬ (stdSimplex.asOrderHom s k = 0 ∧ stdSimplex.asOrderHom t k = 2)) :
    ∀ k, ¬ (stdSimplex.asOrderHom s k = 1 ∧ (stdSimplex.asOrderHom t k).val ≤ 1) := by
  push Not at h
  obtain ⟨k₀, hk₀s, hk₀t⟩ := h
  intro k ⟨hks, hkt⟩
  have hlt : k₀ < k := by
    by_contra hle; push Not at hle
    have := (stdSimplex.asOrderHom s).monotone hle
    rw [hk₀s, hks] at this; exact absurd this (by decide)
  have htb := (stdSimplex.asOrderHom t).monotone (le_of_lt hlt)
  rw [hk₀t] at htb
  have htbv : (2 : ℕ) ≤ (stdSimplex.asOrderHom t k).val := htb
  omega

/-- Explicit simplicial prism `Δ[1] ⊗ Δ[2] ⟶ Δ[1] ★ Λ[2, 2]` realizing a cone morphism in
`X_{/Λ[2, 2]}` as a `2`-simplex in `ArrowsOver e`. -/
private def prismToJoinHorn :
    ((Δ[1] : SSet.{u}) ⊗ Δ[2]) ⟶ simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) where
  app n := ↾fun p ↦ by
    classical
    exact if h : ∀ k, ¬ (stdSimplex.asOrderHom p.1 k = 0 ∧ stdSimplex.asOrderHom p.2 k = 2) then
      prismJoinLeftMap.app n (stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨_, prismLeftVert_monotone p.1 p.2 h⟩))
    else
      prismJoinRightMap.app n (stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨_, prismRightVert_monotone p.1 p.2
          (prism_no101_of_not_no02 p.1 p.2 h)⟩))
  naturality m n α := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s, t⟩
    classical
    change (if h : ∀ k, ¬ (stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map α s) k = 0 ∧
          stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map α t) k = 2) then _ else _) =
      (simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u})).map α
        (if h : ∀ k, ¬ (stdSimplex.asOrderHom s k = 0 ∧ stdSimplex.asOrderHom t k = 2) then _ else _)
    split_ifs with h2 h1 h1
    · rw [← ConcreteCategory.comp_apply, ← prismJoinLeftMap.naturality α]
      rfl
    · rw [← ConcreteCategory.comp_apply, ← prismJoinRightMap.naturality α]
      exact prismJoin_agree_on_common ((Δ[1] : SSet.{u}).map α s) ((Δ[2] : SSet.{u}).map α t) h2
        (fun k hk ↦ prism_no101_of_not_no02 s t h1 (α.unop.toOrderHom k) hk) _ _
    · exfalso
      apply h2; intro k; exact h1 (α.unop.toOrderHom k)
    · rw [← ConcreteCategory.comp_apply, ← prismJoinRightMap.naturality α]
      rfl

private theorem prismToJoinHorn_app_left {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌)
    (t : (Δ[2] : SSet.{u}) _⦋m⦌)
    (h02 : ∀ k, ¬ (stdSimplex.asOrderHom s k = 0 ∧ stdSimplex.asOrderHom t k = 2)) :
    prismToJoinHorn.{u}.app (op ⦋m⦌) (s, t) =
      prismJoinLeftMap.{u}.app (op ⦋m⦌) (stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨_, prismLeftVert_monotone s t h02⟩)) := by
  classical
  change (if h : _ then _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true h02)]

private theorem prismToJoinHorn_app_right {m : ℕ} (s : (Δ[1] : SSet.{u}) _⦋m⦌)
    (t : (Δ[2] : SSet.{u}) _⦋m⦌)
    (h101 : ∀ k, ¬ (stdSimplex.asOrderHom s k = 1 ∧ (stdSimplex.asOrderHom t k).val ≤ 1)) :
    prismToJoinHorn.{u}.app (op ⦋m⦌) (s, t) =
      prismJoinRightMap.{u}.app (op ⦋m⦌) (stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨_, prismRightVert_monotone s t h101⟩)) := by
  classical
  change (if h : _ then _ else _) = _
  split_ifs with h02
  · exact prismJoin_agree_on_common s t h02 h101 _ _
  · rfl

set_option maxHeartbeats 600000 in
private theorem prismToJoinHorn_δ₂ :
    ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (2 : Fin 3)) ≫ prismToJoinHorn.{u} =
      lift (lift (snd (Δ[1] : SSet.{u}) Δ[1]) (stdSimplex.isTerminalObj₀.from _))
          (fst (Δ[1] : SSet.{u}) Δ[1]) ≫
        fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
          (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) := by
  have hFactor : fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 1 1).hom =
      fatJoinStdCylinderOrdinal.{u} 1 0 ≫ stdSimplex.δ (3 : Fin 4) := by
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality
      (𝟙 (⦋1⦌ : SimplexCategory)) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id stdSimplex ⦋1⦌] at hNat
    have hNat' : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 1 1).hom = (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.δ (3 : Fin 4) := by
      refine hNat.trans ?_
      congr 1
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [hNat', ← Category.assoc, fatJoinCylinderComparison_stdSimplex 1 0]
  have hRHS :
      lift (lift (snd (Δ[1] : SSet.{u}) Δ[1]) (stdSimplex.isTerminalObj₀.from _))
          (fst (Δ[1] : SSet.{u}) Δ[1]) ≫
        fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
          (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) =
      (lift (lift (snd (Δ[1] : SSet.{u}) Δ[1]) (stdSimplex.isTerminalObj₀.from _))
          (fst (Δ[1] : SSet.{u}) Δ[1]) ≫
        fatJoinStdCylinderOrdinal.{u} 1 0 ≫ stdSimplex.δ (3 : Fin 4)) ≫
        prismJoinLeftMap.{u} := by
    dsimp only [prismJoinLeftMap]
    have hSplit : simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
          (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) =
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
      rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
    have hMid : fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[0] ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
          (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂)) =
        (fatJoinStdCylinderOrdinal.{u} 1 0 ≫ stdSimplex.δ (3 : Fin 4)) ≫
          (simplicialJoinStdIso 1 1).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
      calc fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[0] ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ
                (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂))
          = (fatJoinCylinderComparison (Δ[1] : SSet.{u}) Δ[0] ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
              (simplicialJoinStdIso 1 1).hom) ≫
            (simplicialJoinStdIso 1 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
              rw [hSplit, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
        _ = _ := by rw [hFactor]
    rw [hMid]
    simp only [Category.assoc]
  rw [hRHS]
  apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨s, t⟩
  have hNo02 : ∀ k : Fin (m + 1),
      ¬ (stdSimplex.asOrderHom s k = 0 ∧
         stdSimplex.asOrderHom ((stdSimplex.δ (2 : Fin 3)).app (op ⦋m⦌) t) k = 2) := by
    intro k ⟨_, ht⟩
    change (SimplexCategory.δ (2 : Fin 3)).toOrderHom (stdSimplex.asOrderHom t k) = 2 at ht
    generalize stdSimplex.asOrderHom t k = b at ht
    revert b ht; decide
  change prismToJoinHorn.app (op ⦋m⦌) (s, (stdSimplex.δ (2 : Fin 3)).app (op ⦋m⦌) t) =
    prismJoinLeftMap.app (op ⦋m⦌) _
  rw [prismToJoinHorn_app_left s _ hNo02]
  congr 1
  apply stdSimplex.ext; intro k; apply Fin.ext
  let p : ((Δ[1] ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u}) _⦋m⦌ :=
    (lift (lift (snd (Δ[1] : SSet.{u}) Δ[1]) (stdSimplex.isTerminalObj₀.from _))
      (fst (Δ[1] : SSet.{u}) Δ[1])).app (op ⦋m⦌) (s, t)
  change (prismLeftVert (stdSimplex.asOrderHom s k)
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (stdSimplex.asOrderHom t k)) : ℕ) =
    ((SimplexCategory.δ (3 : Fin 4)).toOrderHom ((fatJoinStdCylinderOrdinal 1 0).app (op ⦋m⦌) p k) : ℕ)
  have hδ3 : ∀ x : Fin 3, ((SimplexCategory.δ (3 : Fin 4)).toOrderHom x : ℕ) = x.val := by
    decide
  rw [hδ3, fatJoinStdCylinderOrdinal_apply 1 0 p k]
  have hp1 : p.1.1 k = stdSimplex.asOrderHom t k := rfl
  have hp2 : p.1.2 k = 0 := Fin.eq_zero _
  have hp3 : p.2 k = stdSimplex.asOrderHom s k := rfl
  rw [hp1, hp2, hp3]
  generalize stdSimplex.asOrderHom s k = a
  generalize stdSimplex.asOrderHom t k = b
  revert a b; decide

private theorem prismToJoinHorn_δ_horn_case0 (i : Fin 2) (v : Fin 3) :
    ¬ ((if 1 ≤ v.val then (1 : Fin 2) else 0) = 0 ∧
       (SimplexCategory.δ i.castSucc).toOrderHom (if 2 ≤ v.val then (1 : Fin 2) else 0) = 2) := by
  revert i v; decide

private theorem prismToJoinHorn_δ_horn_eq0 (i : Fin 2) (v : Fin 3) :
    prismLeftVert (if 1 ≤ v.val then (1 : Fin 2) else 0)
      ((SimplexCategory.δ i.castSucc).toOrderHom (if 2 ≤ v.val then (1 : Fin 2) else 0)) =
      (SimplexCategory.δ i.castSucc.castSucc).toOrderHom v := by
  revert i v; decide

private theorem prismToJoinHorn_δ_horn_case1 (i : Fin 2) (v : Fin 3) :
    ¬ ((if 2 ≤ v.val then (1 : Fin 2) else 0) = 1 ∧
       ((SimplexCategory.δ i.castSucc).toOrderHom (if 1 ≤ v.val then (1 : Fin 2) else 0)).val ≤ 1) := by
  revert i v; decide

private theorem prismToJoinHorn_δ_horn_eq1 (i : Fin 2) (v : Fin 3) :
    prismRightVert (if 2 ≤ v.val then (1 : Fin 2) else 0)
      ((SimplexCategory.δ i.castSucc).toOrderHom (if 1 ≤ v.val then (1 : Fin 2) else 0)) =
      (SimplexCategory.δ i.castSucc.castSucc).toOrderHom v := by
  revert i v; decide

set_option maxHeartbeats 600000 in
private theorem prismToJoinHorn_δ_horn (i : Fin 2) :
    ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ i.castSucc) ≫ prismToJoinHorn.{u} =
      horn22LeftConeIsoSquare.{u}.inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) := by
  apply (cancel_epi horn22LeftConeIsoSquare.{u}.hom).1
  rw [Iso.hom_inv_id_assoc]
  let J0 := simplicialJoinFixedLeft (Δ[0] : SSet.{u})
  let : PreservesColimitsOfShape WalkingSpan J0 :=
    simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan (Δ[0] : SSet.{u})
  have hPush := SSet.horn₂₂.isPushout.{u}.map J0
  have hδJoin (k : Fin 2) :
      (simplicialJoinStdIso.{u} 0 1).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ k ×ₘ 𝟙 (Δ[1] : SSet.{u})) =
      stdSimplex.δ (k.castSucc.castSucc) ≫ (simplicialJoinStdIso.{u} 1 1).inv := by
    rw [Iso.eq_comp_inv, Category.assoc]
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.δ k) (𝟙 (⦋1⦌ : SimplexCategory))
    rw [CategoryTheory.Functor.map_id stdSimplex ⦋1⦌] at hNat
    erw [hNat, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j
    fin_cases k <;> fin_cases j <;> rfl
  apply hPush.hom_ext
  · apply (cancel_epi (simplicialJoinStdIso.{u} 0 1).inv).1
    change (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        horn22LeftConeIsoSquare.hom ≫ ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ i.castSucc) ≫
        prismToJoinHorn =
      (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Λ[2, 2] : SSet.{u}))
    have hR : (simplicialJoinStdIso.{u} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) =
        stdSimplex.δ i.castSucc.castSucc ≫ prismJoinLeftMap.{u} := by
      dsimp only [prismJoinLeftMap]
      rw [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      have hSplit : (stdSimplex.δ i ×ₘ SSet.horn₂₂.ι₀₂) =
          (stdSimplex.δ i ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
        rw [prod_comp, Category.comp_id, Category.id_comp]
      rw [hSplit, Functor.map_comp, ← Category.assoc, hδJoin i, Category.assoc]
    rw [hR]
    have hT0 := congrArg (· ≫ ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ i.castSucc) ≫ prismToJoinHorn)
      horn22LeftConeIsoSquare_triangleZero.{u}
    simp only [Category.assoc] at hT0
    rw [hT0]
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro α
    let s : (Δ[1] : SSet.{u}) _⦋m⦌ := (stdSimplex.map (SimplexCategory.Hom.mk
      ⟨fun j : Fin 3 ↦ if 1 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩)).app
      (op ⦋m⦌) α
    let t : (Δ[2] : SSet.{u}) _⦋m⦌ := (stdSimplex.δ i.castSucc).app (op ⦋m⦌)
      ((stdSimplex.map (SimplexCategory.Hom.mk
        ⟨fun j : Fin 3 ↦ if 2 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩)).app
        (op ⦋m⦌) α)
    have hNo02 : ∀ k : Fin (m + 1), ¬ (stdSimplex.asOrderHom s k = 0 ∧ stdSimplex.asOrderHom t k = 2) :=
      fun k ↦ prismToJoinHorn_δ_horn_case0 i (stdSimplex.asOrderHom α k)
    change prismToJoinHorn.app (op ⦋m⦌) (s, t) = prismJoinLeftMap.app (op ⦋m⦌) _
    rw [prismToJoinHorn_app_left s t hNo02]
    congr 1
    apply stdSimplex.ext; intro k
    exact prismToJoinHorn_δ_horn_eq0 i (stdSimplex.asOrderHom α k)
  · apply (cancel_epi (simplicialJoinStdIso.{u} 0 1).inv).1
    change (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        horn22LeftConeIsoSquare.hom ≫ ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ i.castSucc) ≫
        prismToJoinHorn =
      (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Λ[2, 2] : SSet.{u}))
    have hR : (simplicialJoinStdIso.{u} 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) =
        stdSimplex.δ i.castSucc.castSucc ≫ prismJoinRightMap.{u} := by
      dsimp only [prismJoinRightMap]
      rw [← Functor.map_comp, prod_comp, Category.id_comp, Category.comp_id]
      have hSplit : (stdSimplex.δ i ×ₘ SSet.horn₂₂.ι₁₂) =
          (stdSimplex.δ i ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) := by
        rw [prod_comp, Category.comp_id, Category.id_comp]
      rw [hSplit, Functor.map_comp, ← Category.assoc, hδJoin i, Category.assoc]
    rw [hR]
    have hT1 := congrArg (· ≫ ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ i.castSucc) ≫ prismToJoinHorn)
      horn22LeftConeIsoSquare_triangleOne.{u}
    simp only [Category.assoc] at hT1
    rw [hT1]
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro α
    let s : (Δ[1] : SSet.{u}) _⦋m⦌ := (stdSimplex.map (SimplexCategory.Hom.mk
      ⟨fun j : Fin 3 ↦ if 2 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩)).app
      (op ⦋m⦌) α
    let t : (Δ[2] : SSet.{u}) _⦋m⦌ := (stdSimplex.δ i.castSucc).app (op ⦋m⦌)
      ((stdSimplex.map (SimplexCategory.Hom.mk
        ⟨fun j : Fin 3 ↦ if 1 ≤ j.val then 1 else 0, by intro a b h; dsimp; split_ifs <;> omega⟩)).app
        (op ⦋m⦌) α)
    have hNo101 : ∀ k : Fin (m + 1),
        ¬ (stdSimplex.asOrderHom s k = 1 ∧ (stdSimplex.asOrderHom t k).val ≤ 1) :=
      fun k ↦ prismToJoinHorn_δ_horn_case1 i (stdSimplex.asOrderHom α k)
    change prismToJoinHorn.app (op ⦋m⦌) (s, t) = prismJoinRightMap.app (op ⦋m⦌) _
    rw [prismToJoinHorn_app_right s t hNo101]
    congr 1
    apply stdSimplex.ext; intro k
    exact prismToJoinHorn_δ_horn_eq1 i (stdSimplex.asOrderHom α k)

private theorem prismToJoinHorn_δ₀ :
    ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ prismToJoinHorn.{u} =
      horn22LeftConeIsoSquare.{u}.inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) :=
  prismToJoinHorn_δ_horn (0 : Fin 2)

private theorem prismToJoinHorn_δ₁ :
    ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ prismToJoinHorn.{u} =
      horn22LeftConeIsoSquare.{u}.inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) :=
  prismToJoinHorn_δ_horn (1 : Fin 2)

private theorem prismToJoinHorn_bottom_eq (v : Fin 3) :
    prismLeftVert 1 v =
      (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌).toOrderHom ((SimplexCategory.σ (0 : Fin 2)).toOrderHom v) := by
  revert v; decide

private theorem prismToJoinHorn_bottom :
    leftCylinderEndpoint 1 (Δ[2] : SSet.{u}) ≫ prismToJoinHorn.{u} =
      stdSimplex.σ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫
        simplicialJoinInr (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) := by
  have hRHS : stdSimplex.σ (0 : Fin 2) ≫ SSet.horn₂₂.ι₀₂ ≫
        simplicialJoinInr (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) =
      (stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋1⦌)) ≫
        prismJoinLeftMap.{u} := by
    dsimp only [prismJoinLeftMap]
    calc _
        = stdSimplex.σ (0 : Fin 2) ≫ simplicialJoinInr (Δ[1] : SSet.{u}) Δ[1] ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
          rw [← simplicialJoinInr_naturality]
      _ = stdSimplex.σ (0 : Fin 2) ≫
            (simplicialJoinInr (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 1 1).hom) ≫
            (simplicialJoinStdIso 1 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [simplicialJoinStdIso_inr 1 1]; simp only [Category.assoc]
  rw [hRHS]
  apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro t
  let s : (Δ[1] : SSet.{u}) _⦋m⦌ :=
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : (Δ[2] : SSet.{u}) ⟶ Δ[1]).app (op ⦋m⦌) t
  have hNo02 : ∀ k : Fin (m + 1), ¬ (stdSimplex.asOrderHom s k = 0 ∧ stdSimplex.asOrderHom t k = 2) := by
    intro k ⟨h, _⟩
    change (1 : Fin 2) = 0 at h
    exact absurd h (by decide)
  change prismToJoinHorn.app (op ⦋m⦌) (s, t) = prismJoinLeftMap.app (op ⦋m⦌) _
  rw [prismToJoinHorn_app_left s t hNo02]
  congr 1
  apply stdSimplex.ext; intro k
  exact prismToJoinHorn_bottom_eq (stdSimplex.asOrderHom t k)

set_option maxHeartbeats 600000 in
/-- **2-simplex in `ArrowsOver e` from any cospan cone edge:**
given an edge `w : H_sq ⟶ cospanQL e P u₁` in `C_{/cospanDL e u₁}` whose source vertex `H_sq`
corresponds under `pullCospanIsoHorn22` and `horn22LeftConeIsoSquare` to a square `E_sq` in
`ArrowsOver e`, the prism `prismToJoinHorn` produces a `2`-simplex in `ArrowsOver e` witnessing
`ofSource(w.map (cospanEL e u₁)) ≫ P.overEdge u₁ = E_sq`. -/
private theorem homMk_comp_overEdge_of_cospanEdge {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b)
    (P : SlicePullback (SSet.const a) (SSet.const b) (SSet.yonedaEquiv.symm e.edge))
    {u₀ : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {u₁ : (simplicialOvercategory (SSet.const b : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (E_sq : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) u₀)
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) u₁))
    (hE_int : SSet.yonedaEquiv.symm E_sq.edge ≫ ArrowsOver.toInterval e = 𝟙 (Δ[1] : SSet.{u}))
    {H_sq : (simplicialOvercategory (cospanDL e u₁)) _⦋0⦌}
    (hH_sq : (simplicialOvercategoryVertexEquiv (cospanDL e u₁) H_sq).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.hom) ≫
        horn22LeftConeIsoSquare.hom ≫
        uncurry (SSet.yonedaEquiv.symm E_sq.edge ≫ ArrowsOver.toArrow e))
    (hEL_H : (cospanEL e u₁).app (op ⦋0⦌) H_sq = u₀)
    (w : Edge H_sq (coneSliceVertex (cospanQL e P u₁) (inr_qL_eq_DL e P u₁))) :
    homotopyCategoryMap (ArrowsOver.ofSource e)
        (homMk ((w.map (cospanEL e u₁)).ofEq hEL_H (cospanEL_qL e P u₁))) ≫
      homMk (P.overEdge u₁) = homMk E_sq := by
  let H_join : simplicialJoin (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanIsoHorn22.inv) ≫
      (simplicialOvercategoryHomEquiv (cospanDL e u₁) Δ[1] (SSet.yonedaEquiv.symm w.edge)).val
  have hH_inr : simplicialJoinInr (Δ[1] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ H_join =
      pullCospanIsoHorn22.inv ≫ cospanDL e u₁ := by
    dsimp only [H_join]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      (simplicialOvercategoryHomEquiv (cospanDL e u₁) Δ[1] (SSet.yonedaEquiv.symm w.edge)).property]
  have hι₀₂_inv : SSet.horn₂₂.ι₀₂ ≫ pullCospanIsoHorn22.{u}.inv = ptProdIso.inv ≫ pullCospanInl := by
    dsimp only [pullCospanIsoHorn22]
    exact SSet.horn₂₂.isPushout.inl_desc _ _ _
  have hBot : curry (prismToJoinHorn.{u} ≫ H_join) ≫ arrowEndpoint C 1 =
      stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [curry_arrowEndpoint, ← Category.assoc, prismToJoinHorn_bottom, Category.assoc,
      Category.assoc, hH_inr, ← Category.assoc SSet.horn₂₂.ι₀₂, hι₀₂_inv, Category.assoc,
      pushout.inl_desc]
    have hPt : ptProdIso.{u}.inv ≫ snd (Δ[0] : SSet.{u}) Δ[1] = 𝟙 (Δ[1] : SSet.{u}) :=
      ptProdIso.inv_hom_id
    rw [← Category.assoc ptProdIso.inv, hPt, Category.id_comp]
  let τ : (Δ[2] : SSet.{u}) ⟶ ArrowsOver e :=
    pullback.lift (curry (prismToJoinHorn.{u} ≫ H_join)) (stdSimplex.σ (0 : Fin 2)) hBot
  have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm (((w.map (cospanEL e u₁)).ofEq hEL_H
        (cospanEL_qL e P u₁)).map (ArrowsOver.ofSource e)).edge := by
    have hMapW : SSet.yonedaEquiv.symm (((w.map (cospanEL e u₁)).ofEq hEL_H
        (cospanEL_qL e P u₁)).map (ArrowsOver.ofSource e)).edge =
        SSet.yonedaEquiv.symm w.edge ≫ cospanEL e u₁ ≫ ArrowsOver.ofSource e := by
      change SSet.yonedaEquiv.symm ((ArrowsOver.ofSource e).app (op ⦋1⦌)
        ((cospanEL e u₁).app (op ⦋1⦌) w.edge)) = _
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
    rw [hMapW]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
        ArrowsOver.ofSource_toArrow]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, prismToJoinHorn_δ₂]
      change _ = uncurry ((SSet.yonedaEquiv.symm w.edge ≫ cospanEL e u₁) ≫
        overcategoryArrow (SSet.const a))
      rw [uncurry_overcategoryArrow, simplicialOvercategoryHomEquiv_restrict]
      simp only [Category.assoc]
      congr 2
      dsimp only [H_join]
      rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
        prod_comp, Category.id_comp, cospanV0f_inl_const]
      congr 1
      apply congrArg simplicialJoinBifunctor.map
      apply Prod.ext
      · rfl
      · change (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫ pullCospanIsoHorn22.inv =
          SSet.ι₀ ≫ pullCospanInl
        rw [Category.assoc, hι₀₂_inv, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · dsimp only [ptProdIso]
          rw [Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const, SSet.ι₀_snd]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc,
        ArrowsOver.ofSource_toInterval, SSet.comp_const, SSet.comp_const]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> decide
  have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm (P.overEdge u₁).edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, SlicePullback.yonedaEquiv_symm_overEdge,
        Category.assoc, SlicePullback.overMap, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
        prismToJoinHorn_δ₀, Category.assoc]
      have hFace0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
          H_join = horn22LeftConeIsoSquare.hom ≫ P.objectSquare u₁ := by
        dsimp only [H_join]
        have hSwap : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanIsoHorn22.inv) =
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.inv) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 pullCospanShape) := by
          rw [← Functor.map_comp, ← Functor.map_comp]; congr 1
        rw [← Category.assoc, hSwap, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
          w.δ_zero_yonedaEquiv_symm, ← simplicialOvercategoryVertexEquiv_apply_val,
          coneSliceVertex_val]
        dsimp only [cospanQL]
        rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
          prod_comp, Category.id_comp, Iso.inv_hom_id, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      rw [hFace0, Iso.inv_hom_id_assoc]; rfl
    · rw [Category.assoc, pullback.lift_snd, SlicePullback.yonedaEquiv_symm_overEdge,
        Category.assoc, SlicePullback.overMap, pullback.lift_snd,
        IntervalCorrespondence.intervalEdge, lift_snd]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> decide
  have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm E_sq.edge := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, ← Category.assoc,
        prismToJoinHorn_δ₁, Category.assoc]
      have hFace1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
          H_join = horn22LeftConeIsoSquare.hom ≫
            uncurry (SSet.yonedaEquiv.symm E_sq.edge ≫ ArrowsOver.toArrow e) := by
        dsimp only [H_join]
        have hSwap : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Λ[2, 2] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ pullCospanIsoHorn22.inv) =
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.inv) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 pullCospanShape) := by
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; congr 1
        rw [← Category.assoc, hSwap, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
          w.δ_one_yonedaEquiv_symm, ← simplicialOvercategoryVertexEquiv_apply_val, hH_sq,
          ← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id,
          ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [hFace1, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, pullback.lift_snd, hE_int]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> decide
  have hc : Edge.CompStruct
      (((w.map (cospanEL e u₁)).ofEq hEL_H (cospanEL_qL e P u₁)).map (ArrowsOver.ofSource e))
      (P.overEdge u₁) E_sq :=
    Edge.CompStruct.mk (SSet.yonedaEquiv τ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hδ2, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hδ0, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hδ1, Equiv.apply_symm_apply])
  rw [homotopyCategoryMap_homMk]
  exact HomotopyCategory.homMk_comp_homMk hc

set_option maxHeartbeats 600000 in
/-- Explicit uncurrying of `arrowConeSquare` in terms of `uncurry q`. -/
private theorem uncurry_arrowConeSquare {C K : SSet.{u}} {a b : C _⦋0⦌} (e : Edge a b)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (arrowVertexOfEdge e))
    {c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C}
    (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const a)
    (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const b)
    (h₀ : q ≫ arrowEndpoint C 0 = c₀) (h₁ : q ≫ arrowEndpoint C 1 = c₁) (v : K _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm (arrowConeSquare e hq hc₀ hc₁ h₀ h₁ v).edge ≫
        ArrowsOver.toArrow e) =
      lift (snd (Δ[1] : SSet.{u}) Δ[1])
        (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) ≫
        uncurry q := by
  let vq := cotensorEvaluation q hq v
  rw [arrowConeSquare_edge, yonedaEquiv_symm_arrowSliceSquare, Category.assoc, arrowSliceSquares,
    pullback.lift_fst, uncurry_natural_left, uncurry_curry]
  dsimp only [arrowSliceSquaresMap]
  have hReord : ((Δ[1] : SSet.{u}) ◁ lift (SSet.const vq) (𝟙 (Δ[1] : SSet.{u}))) ≫
      lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) =
      lift (snd (Δ[1] : SSet.{u}) Δ[1])
        (lift (fst (Δ[1] : SSet.{u}) Δ[1]) (stdSimplex.isTerminalObj₀.from _)) ≫
      ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ SSet.const vq)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.comp_const]
  rw [← Category.assoc, hReord, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left,
    uncurry_overcategoryArrow]
  have hCyl : lift (lift (snd (Δ[1] : SSet.{u}) Δ[0]) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) Δ[0]) ≫ fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[0] =
      fst (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, fatJoinCylinderComparison_stdSimplex 0 0]
    apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨s, z⟩
    apply stdSimplex.ext; intro k; apply Fin.ext
    let p : ((Δ[0] ⊗ Δ[0]) ⊗ Δ[1] : SSet.{u}) _⦋m⦌ :=
      (lift (lift (snd (Δ[1] : SSet.{u}) Δ[0]) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) Δ[0])).app (op ⦋m⦌) (s, z)
    change ((fatJoinStdCylinderOrdinal 0 0).app (op ⦋m⦌) p k : ℕ) = (s k : ℕ)
    rw [fatJoinStdCylinderOrdinal_apply 0 0 p k]
    have hp0 : p.1.1 k = 0 := Fin.eq_zero _
    have hp1 : p.1.2 k = 0 := Fin.eq_zero _
    have hp2 : p.2 k = s k := rfl
    rw [hp0, hp1, hp2]
    generalize s k = a; revert a; decide
  have hVal : (simplicialOvercategoryHomEquiv (SSet.const (arrowVertexOfEdge e)) (Δ[0] : SSet.{u})
      (SSet.const vq)).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) ≫ q := by
    rw [← SSet.yonedaEquiv_symm_zero vq, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [vq, cotensorEvaluation]
    exact coneSliceVertex_val _ _
  rw [← Category.assoc, hCyl, hVal, Category.assoc,
    ← Category.assoc (fst (Δ[1] : SSet.{u}) Δ[0]),
    ← Category.assoc (fst (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).inv),
    uncurry_natural_left, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The cospan map `pullCospanShape ⟶ coneCylBase K` sending `Δ[0] ⊗ Δ[1]` to the cylinder at `v`
and `Δ[0] ★ Δ[0]` to the cone leg at `v`. -/
private def cospanToConeCylBase {K : SSet.{u}} (v : K _⦋0⦌) :
    pullCospanShape.{u} ⟶ coneCylBase K :=
  pushout.desc
    ((SSet.const v ▷ (Δ[1] : SSet.{u})) ≫ (β_ K (Δ[1] : SSet.{u})).hom ≫
      pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K))
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) ≫
      pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K))
    (by
      have h1 : (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫
          (SSet.const v ▷ (Δ[1] : SSet.{u})) ≫ (β_ K (Δ[1] : SSet.{u})).hom =
          SSet.const v ≫ leftCylinderEndpoint 1 K := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
      rw [← Category.assoc (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]),
        ← Category.assoc (SSet.ι₁ ≫ (SSet.const v ▷ (Δ[1] : SSet.{u}))),
        Category.assoc (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]),
        h1, Category.assoc, pushout.condition,
        ← Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]),
        simplicialJoinInr_naturality]
      exact (Category.assoc _ _ _).symm)

private def delta21Ge1 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun j : Fin 3 ↦ if 1 ≤ j.val then 1 else 0, by decide⟩

private def delta21Ge2 : (⦋2⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun j : Fin 3 ↦ if 2 ≤ j.val then 1 else 0, by decide⟩

private theorem idMap_cospan_inl_fst {K : SSet.{u}} (v : K _⦋0⦌) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ptProdIso.inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫
          (β_ K (Δ[1] : SSet.{u})).hom)) ≫
      simplicialJoinBifunctor.map (toPt (Δ[0] : SSet.{u}) ×ₘ fst (Δ[1] : SSet.{u}) K) =
    𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[1]) := by
  have hFst : ptProdIso.{u}.inv ≫ ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫
      (β_ K (Δ[1] : SSet.{u})).hom ≫ fst (Δ[1] : SSet.{u}) K = 𝟙 (Δ[1] : SSet.{u}) := by
    dsimp only [ptProdIso]; simp
  have hToPt : toPt (Δ[0] : SSet.{u}) = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  have hP : (𝟙 (Δ[0] : SSet.{u}) ×ₘ ptProdIso.inv) ≫
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫
          (β_ K (Δ[1] : SSet.{u})).hom)) ≫
      (toPt (Δ[0] : SSet.{u}) ×ₘ fst (Δ[1] : SSet.{u}) K) = 𝟙 (Δ[0], Δ[1]) := by
    apply Prod.ext
    · change 𝟙 (Δ[0] : SSet.{u}) ≫ 𝟙 _ ≫ toPt _ = 𝟙 _
      rw [Category.id_comp, Category.id_comp, hToPt]
    · change ptProdIso.inv ≫
        (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫
          (β_ K (Δ[1] : SSet.{u})).hom) ≫ fst _ _ = 𝟙 _
      simpa only [Category.assoc] using hFst
  rw [hP, CategoryTheory.Functor.map_id]

private theorem compMap_cospan_inl_snd {K : SSet.{u}} (v : K _⦋0⦌) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ptProdIso.inv) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫
          (β_ K (Δ[1] : SSet.{u})).hom)) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ snd (Δ[1] : SSet.{u}) K) =
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) := by
  have hSnd : ptProdIso.{u}.inv ≫ ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫
      (β_ K (Δ[1] : SSet.{u})).hom ≫ snd (Δ[1] : SSet.{u}) K =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.const v := by
    dsimp only [ptProdIso]; simp [SSet.comp_const]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  refine congrArg simplicialJoinBifunctor.map (Prod.ext ?_ ?_)
  · simp
  · change ptProdIso.inv ≫
      (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫
        (β_ K (Δ[1] : SSet.{u})).hom) ≫ snd _ _ =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ SSet.const v
    simpa only [Category.assoc] using hSnd

private theorem fst_map_cospan_inr {K : SSet.{u}} (v : K _⦋0⦌) :
    simplicialJoinBifunctor.map (lift (𝟙 (Δ[1] : SSet.{u})) (toPt Δ[1]) ×ₘ
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) ≫
      simplicialJoinBifunctor.map (fst (Δ[1] : SSet.{u}) Δ[0] ×ₘ toPt K) =
    𝟙 (simplicialJoin (Δ[1] : SSet.{u}) Δ[0]) := by
  have hConstPt : SSet.const v ≫ toPt K = 𝟙 (Δ[0] : SSet.{u}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← CategoryTheory.Functor.map_comp, prod_comp, lift_fst, hConstPt, ← prod_id,
    CategoryTheory.Functor.map_id]

private theorem snd_map_cospan_inr {K : SSet.{u}} (v : K _⦋0⦌) :
    simplicialJoinBifunctor.map (lift (𝟙 (Δ[1] : SSet.{u})) (toPt Δ[1]) ×ₘ
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) ≫
      simplicialJoinBifunctor.map (snd (Δ[1] : SSet.{u}) Δ[0] ×ₘ 𝟙 K) =
    simplicialJoinBifunctor.map (toPt (Δ[1] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) := by
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, prod_comp, prod_comp,
    lift_snd, Category.comp_id, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Left pushout branch of `intervalProdConeIso_cospan_map`. -/
private theorem intervalProdConeIso_cospan_map_inl {K : SSet.{u}} (v : K _⦋0⦌) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInl) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanToConeCylBase v) ≫
        (intervalProdConeIso K).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInl) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.hom) ≫
          horn22LeftConeIsoSquare.hom ≫
          lift (snd (Δ[1] : SSet.{u}) Δ[1])
            (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) := by
  rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ pullCospanInl)),
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
    ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ pullCospanInl)),
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, pullCospanIsoHorn22_hom_inl]
  dsimp only [cospanToConeCylBase]
  rw [pushout.inl_desc]
  let e2 := simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod ptProdIso) ≪≫
    simplicialJoinStdIso 0 1
  apply (cancel_epi e2.inv).1
  have hInv : e2.inv = (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ptProdIso.inv) := rfl
  have hRHS : e2.inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (ptProdIso.hom ≫ SSet.horn₂₂.ι₀₂)) ≫
      horn22LeftConeIsoSquare.hom =
      lift (stdSimplex.map delta21Ge1) (stdSimplex.map delta21Ge2) := by
    rw [hInv, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, ptProdIso.inv_hom_id_assoc]
    exact horn22LeftConeIsoSquare_triangleZero
  have hLHS_step : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫ (β_ K (Δ[1] : SSet.{u})).hom ≫
          pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K))) ≫
      (intervalProdConeIso K).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫ (β_ K (Δ[1] : SSet.{u})).hom)) ≫
      intervalJoinRight (Δ[0] : SSet.{u}) K := by
    have hSplit : (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫ (β_ K (Δ[1] : SSet.{u})).hom ≫
            pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K))) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (((SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) ▷ (Δ[1] : SSet.{u})) ≫
            (β_ K (Δ[1] : SSet.{u})).hom)) ≫
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ pushout.inl _ _) := by
      rw [prod_comp, Category.id_comp, Category.assoc]
    rw [hSplit, CategoryTheory.Functor.map_comp, Category.assoc]
    change simplicialJoinBifunctor.map _ ≫
      (sJoinBif.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        pushout.inl (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)) ≫
        (intervalProdConeIso K).hom) = _
    rw [intervalProdConeIso_hom_inl K]
  have hRHS' := congrArg (· ≫ lift (snd (Δ[1] : SSet.{u}) Δ[1])
    (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v))) hRHS
  simp only [Category.assoc] at hRHS'
  rw [hLHS_step, hRHS']
  have hLiftFst : lift (snd (Δ[1] : SSet.{u}) Δ[1])
        (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) ≫
        fst (Δ[1] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) =
      snd (Δ[1] : SSet.{u}) Δ[1] := lift_fst _ _
  have hLiftSnd : lift (snd (Δ[1] : SSet.{u}) Δ[1])
        (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) ≫
        snd (Δ[1] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) =
      fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) := lift_snd _ _
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [intervalJoinRight, sJoinBif, sJoinStdIso]
    rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, hLiftFst, lift_snd, hInv,
      Category.assoc]
    have h := congrArg (fun u ↦ (simplicialJoinStdIso 0 1).inv ≫ u ≫
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)) (idMap_cospan_inl_fst v)
    simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc] at h
    exact Eq.trans h (stdSimplex_ext_eq fun j ↦ by fin_cases j <;> decide)
  · dsimp only [intervalJoinRight, sJoinBif, sJoinStdIso]
    rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, hLiftSnd, lift_fst_assoc, hInv,
      Category.assoc]
    have h := congrArg (fun u ↦ (simplicialJoinStdIso 0 1).inv ≫ u) (compMap_cospan_inl_snd v)
    refine Eq.trans h ?_
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.eq_comp_inv, Category.assoc]
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (𝟙 (⦋0⦌ : SimplexCategory)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hNat
    have hFrom : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) =
        stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hFrom]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom) = _
    rw [hNat, Iso.inv_hom_id_assoc]
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> decide

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Right pushout branch of `intervalProdConeIso_cospan_map`. -/
private theorem intervalProdConeIso_cospan_map_inr {K : SSet.{u}} (v : K _⦋0⦌) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInr) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanToConeCylBase v) ≫
        (intervalProdConeIso K).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanInr) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.hom) ≫
          horn22LeftConeIsoSquare.hom ≫
          lift (snd (Δ[1] : SSet.{u}) Δ[1])
            (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) := by
  rw [← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ pullCospanInr)),
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
    ← Category.assoc (simplicialJoinBifunctor.map (𝟙 _ ×ₘ pullCospanInr)),
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, pullCospanIsoHorn22_hom_inr]
  dsimp only [cospanToConeCylBase]
  rw [pushout.inr_desc]
  let e2 := simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod (simplicialJoinStdIso 0 0)) ≪≫
    simplicialJoinStdIso 0 1
  apply (cancel_epi e2.inv).1
  have hInv : e2.inv = (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (simplicialJoinStdIso 0 0).inv) := rfl
  have hRHS : e2.inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ((simplicialJoinStdIso 0 0).hom ≫ SSet.horn₂₂.ι₁₂)) ≫
      horn22LeftConeIsoSquare.hom =
      lift (stdSimplex.map delta21Ge2) (stdSimplex.map delta21Ge1) := by
    rw [hInv, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp, Iso.inv_hom_id_assoc]
    exact horn22LeftConeIsoSquare_triangleOne
  have hInrIso : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)) ≫
      (intervalProdConeIso K).hom =
      (simplicialJoinBifunctor.mapIso (intervalPointJoinIso.prod (Iso.refl K)) ≪≫
        simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] K).inv ≫
      intervalJoinLeft (Δ[0] : SSet.{u}) K := by
    dsimp only [intervalProdConeIso]
    exact IsPushout.inr_isoIsPushout_hom _ _ _ _
  have hSplitInr : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)) ≫
          pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K))) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K))) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        pushout.inr (leftCylinderEndpoint 1 K) (sJoinInr (Δ[0] : SSet.{u}) K)) := by
    rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  have hRHS' := congrArg (· ≫ lift (snd (Δ[1] : SSet.{u}) Δ[1])
    (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v))) hRHS
  simp only [Category.assoc] at hRHS'
  rw [hSplitInr, Category.assoc, hInrIso, hRHS']
  have hAssocMove : e2.inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) ≫
      (simplicialJoinBifunctor.mapIso (intervalPointJoinIso.prod (Iso.refl K)) ≪≫
        simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] K).inv =
      (simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (lift (𝟙 (Δ[1] : SSet.{u})) (toPt Δ[1]) ×ₘ SSet.const v) := by
    have hNat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] K).inv =
        (simplicialJoinAssociator (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
        simplicialJoinBifunctor.map (𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ SSet.const v) := by
      have hN := LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality
        (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u})) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K)
      rw [← prod_id, CategoryTheory.Functor.map_id] at hN
      exact (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 hN)).symm
    rw [Iso.trans_inv (simplicialJoinBifunctor.mapIso (intervalPointJoinIso.prod (Iso.refl K))),
      ← Category.assoc (simplicialJoinBifunctor.map _), hNat, Category.assoc]
    have hMapInv : simplicialJoinBifunctor.map (𝟙 (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ SSet.const v) ≫
        (simplicialJoinBifunctor.mapIso (intervalPointJoinIso.prod (Iso.refl K))).inv =
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (lift (𝟙 (Δ[1] : SSet.{u})) (toPt Δ[1]) ×ₘ SSet.const v) := by
      have hInvEq : intervalPointJoinIso.{u}.inv =
          (simplicialJoinStdIso 0 0).hom ≫ lift (𝟙 (Δ[1] : SSet.{u})) (toPt Δ[1]) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id]
          have hH : intervalPointJoinIso.{u}.hom ≫ (simplicialJoinStdIso 0 0).hom =
              fst (Δ[1] : SSet.{u}) Δ[0] := by
            dsimp only [intervalPointJoinIso, Iso.trans_hom, Iso.symm_hom, sJoinStdIso]
            change fst (Δ[1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).inv ≫
              (simplicialJoinStdIso 0 0).hom = _
            rw [Iso.inv_hom_id, Category.comp_id]
          rw [← hH, ← Category.assoc, intervalPointJoinIso.inv_hom_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      change simplicialJoinBifunctor.map _ ≫
        simplicialJoinBifunctor.map (intervalPointJoinIso.inv ×ₘ 𝟙 K) = _
      rw [hInvEq, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        prod_comp, prod_comp, Category.id_comp, Category.comp_id, Category.id_comp]
    rw [hMapInv, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
    rw [Iso.inv_hom_id, Category.assoc, Category.assoc]
    exact isoJoin_assoc_std
  rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Category.assoc e2.inv, hAssocMove,
    Category.assoc]
  have hLiftFst : lift (snd (Δ[1] : SSet.{u}) Δ[1])
        (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) ≫
        fst (Δ[1] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) =
      snd (Δ[1] : SSet.{u}) Δ[1] := lift_fst _ _
  have hLiftSnd : lift (snd (Δ[1] : SSet.{u}) Δ[1])
        (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) ≫
        snd (Δ[1] : SSet.{u}) (sJoin (Δ[0] : SSet.{u}) K) =
      fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) := lift_snd _ _
  apply CartesianMonoidalCategory.hom_ext
  · dsimp only [intervalJoinLeft, sJoinBif, sJoinStdIso]
    rw [Category.assoc, Category.assoc, lift_fst, Category.assoc, hLiftFst, lift_snd]
    have h := congrArg (fun u ↦ (simplicialJoinStdIso 1 0).inv ≫ u ≫
      (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)) (fst_map_cospan_inr v)
    simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc] at h
    exact Eq.trans h (stdSimplex_ext_eq fun j ↦ by fin_cases j <;> decide)
  · dsimp only [intervalJoinLeft, sJoinBif, sJoinStdIso]
    rw [Category.assoc, Category.assoc, lift_snd, Category.assoc, hLiftSnd, lift_fst_assoc]
    have h := congrArg (fun u ↦ (simplicialJoinStdIso 1 0).inv ≫ u) (snd_map_cospan_inr v)
    refine Eq.trans h ?_
    rw [← Category.assoc, ← Category.assoc _ (simplicialJoinStdIso 0 0).inv]
    congr 1
    rw [Iso.eq_comp_inv, Category.assoc]
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 (⦋0⦌ : SimplexCategory))
    rw [CategoryTheory.Functor.map_id stdSimplex ⦋0⦌] at hNat
    have hFrom : toPt (Δ[1] : SSet.{u}) = stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hFrom]
    change (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).inv ≫
      (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom) = _
    rw [hNat, Iso.inv_hom_id_assoc]
    exact stdSimplex_ext_eq fun j ↦ by fin_cases j <;> decide

set_option backward.isDefEq.respectTransparency false in
/-- Pure simplicial identity identifying the restriction of `intervalProdConeIso K` along
`cospanToConeCylBase v` with `pullCospanIsoHorn22.hom ≫ horn22LeftConeIsoSquare.hom` composed with
the square map of `arrowConeSquare`. -/
private theorem intervalProdConeIso_cospan_map {K : SSet.{u}} (v : K _⦋0⦌) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanToConeCylBase v) ≫
        (intervalProdConeIso K).hom =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ pullCospanIsoHorn22.hom) ≫
        horn22LeftConeIsoSquare.hom ≫
        lift (snd (Δ[1] : SSet.{u}) Δ[1])
          (fst (Δ[1] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v)) := by
  let J0 := simplicialJoinFixedLeft (Δ[0] : SSet.{u})
  let : PreservesColimitsOfShape WalkingSpan J0 :=
    simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan (Δ[0] : SSet.{u})
  have hPushJ0 := (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
    (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])).map J0
  apply hPushJ0.hom_ext
  · exact intervalProdConeIso_cospan_map_inl v
  · exact intervalProdConeIso_cospan_map_inr v

set_option backward.isDefEq.respectTransparency false in
/-- Shape map `domShape n ⟶ coneCylBase (Equator n)`. -/
private def domToConeCylBase (n : ℕ) : domShape.{u} n ⟶ coneCylBase (Equator.{u} n) :=
  pushout.desc
    ((β_ (Equator.{u} n) (Δ[1] : SSet.{u})).hom ≫
      pushout.inl (leftCylinderEndpoint 1 (Equator n)) (sJoinInr (Δ[0] : SSet.{u}) (Equator n)))
    (sJoinInr (Δ[0] : SSet.{u}) (Equator n) ≫
      pushout.inr (leftCylinderEndpoint 1 (Equator n)) (sJoinInr (Δ[0] : SSet.{u}) (Equator n)))
    (by
      have h1 : (SSet.ι₁ : Equator.{u} n ⟶ Equator n ⊗ Δ[1]) ≫
          (β_ (Equator.{u} n) (Δ[1] : SSet.{u})).hom = leftCylinderEndpoint 1 (Equator n) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
      rw [← Category.assoc, h1, pushout.condition, Category.id_comp])

set_option backward.isDefEq.respectTransparency false in
/-- Shape map `pullConeShape n ⟶ coneCylBase (Equator n)`. -/
private def pullConeToConeCylBase (n : ℕ) :
    pullConeShape.{u} n ⟶ coneCylBase (Equator.{u} n) :=
  pushout.desc
    (((SSet.const (boundaryLastVertex.{u} n) : (Δ[0] : SSet.{u}) ⟶ Equator n) ▷ (Δ[1] : SSet.{u})) ≫
      (β_ (Equator.{u} n) (Δ[1] : SSet.{u})).hom ≫
      pushout.inl (leftCylinderEndpoint 1 (Equator n)) (sJoinInr (Δ[0] : SSet.{u}) (Equator n)))
    (pushout.inr (leftCylinderEndpoint 1 (Equator n)) (sJoinInr (Δ[0] : SSet.{u}) (Equator n)))
    (by
      have h1 : (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) ≫
          ((SSet.const (boundaryLastVertex.{u} n) : (Δ[0] : SSet.{u}) ⟶ Equator n) ▷ (Δ[1] : SSet.{u})) ≫
          (β_ (Equator.{u} n) (Δ[1] : SSet.{u})).hom =
          SSet.const (boundaryLastVertex n) ≫ leftCylinderEndpoint 1 (Equator n) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
      rw [← Category.assoc (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]),
        ← Category.assoc (SSet.ι₁ ≫ _), Category.assoc (SSet.ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]),
        h1, Category.assoc, pushout.condition, Category.assoc]
      rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem pullToDom_comp_domToConeCylBase (n : ℕ) :
    pullToDom.{u} n ≫ domToConeCylBase n = pullToConeShape n ≫ pullConeToConeCylBase n := by
  apply pushout.hom_ext
  · dsimp only [pullToDom, domToConeCylBase, pullToConeShape, pullConeToConeCylBase]
    rw [arrowShapeInl_map_assoc, pushout.inl_desc, pushout.inl_desc_assoc, pushout.inl_desc]
  · dsimp only [pullToDom, domToConeCylBase, pullToConeShape, pullConeToConeCylBase]
    rw [arrowShapeInr_map_assoc, Category.id_comp, pushout.inr_desc, pushout.inr_desc_assoc,
      Category.assoc, pushout.inr_desc]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem cospanToConeShape_comp_pullConeToConeCylBase (n : ℕ) :
    cospanToConeShape.{u} n ≫ pullConeToConeCylBase n = cospanToConeCylBase (boundaryLastVertex n) := by
  apply pushout.hom_ext
  · dsimp only [cospanToConeShape, pullConeToConeCylBase, cospanToConeCylBase]
    rw [pushout.inl_desc_assoc, pushout.inl_desc, pushout.inl_desc]
  · dsimp only [cospanToConeShape, pullConeToConeCylBase, cospanToConeCylBase]
    rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, pushout.inr_desc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Raw cone-level identification of `S.cones.rawJ n` with `arrowConeSquare` under a chosen
slice pullback `P` and limit cone `c₁` over `y`. -/
private theorem exists_rawJ_square_eq_arrowConeSquare
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} (f : Edge x y) (S : RelativeHomotopySeq f)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (n : ℕ)
    {c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ X}
    (hc₁ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫ c₁ = SSet.const y)
    (hlim₁ : IsLimitDiagram c₁) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let z₀ : Equator.{u + 1} n ⟶ domShape.{u + 1} n := arrowShapeZero (𝟙 (Equator n))
    let c₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ X :=
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ z₀) ≫ (S.cones.dom n).cone
    ∃ (hc₀ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫ c₀ = SSet.const x)
      (_ : IsLimitDiagram c₀)
      (hEvalDom : cotensorEvaluation c₀ hc₀ (boundaryLastVertex n) = S.cones.domVertex n)
      (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
      (hq : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫ q =
        SSet.const (arrowVertexOfEdge f))
      (h₀ : q ≫ arrowEndpoint X 0 = c₀)
      (h₁ : q ≫ arrowEndpoint X 1 = c₁)
      (eRaw : HomotopyCategory.mk (S.cones.pullVertex n) ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌)
          (cotensorEvaluation c₁ hc₁ (boundaryLastVertex n)))),
      homotopyCategoryMap (ArrowsOver.ofSource f) (S.cones.rawJ n ≫ eRaw.hom) ≫
          homMk (P.overEdge (cotensorEvaluation c₁ hc₁ (boundaryLastVertex n))) =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) z))
            hEvalDom.symm) ≫
          homMk (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ (boundaryLastVertex n)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let v_n : (Equator.{u + 1} n) _⦋0⦌ := boundaryLastVertex n
  let u₁ := cotensorEvaluation c₁ hc₁ v_n
  -- Step 1: Canonical limit cone `c₀` over `x` from `(S.cones.dom n).cone`.
  let z₀ : Equator.{u + 1} n ⟶ domShape.{u + 1} n := arrowShapeZero (𝟙 (Equator n))
  have hz₀ : z₀ ≫ edgeDiagram f (arrowShapeProj (𝟙 (Equator n))) = SSet.const x := by
    rw [edgeDiagram, ← Category.assoc, arrowShapeZero_proj, const_zero_comp_edge]
  let c₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ X :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ z₀) ≫ (S.cones.dom n).cone
  have hc₀ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫ c₀ = SSet.const x := by
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, (S.cones.dom n).base_eq, hz₀]
  let : (simplicialOvercategory (edgeDiagram f (arrowShapeProj (𝟙 (Equator.{u + 1} n))))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : Equator.{u + 1} n ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let Rz₀ := simplicialOvercategoryRestrict z₀ hz₀
  have hRz₀_triv : trivialKanFibrations Rz₀ := trivialKanFibrations_restrict_domZero f (Equator n)
  have hRz₀_dom : Rz₀.app (op ⦋0⦌) (coneSliceVertex (S.cones.dom n).cone (S.cones.dom n).base_eq) =
      coneSliceVertex c₀ hc₀ := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  have hlim₀ : IsLimitDiagram c₀ := by
    have hFin := (isFinal_iff_of_trivialKanFibrations Rz₀ hRz₀_triv _).1
      (isFinal_coneSliceVertex (S.cones.dom n).isLimit (S.cones.dom n).base_eq)
    rw [hRz₀_dom] at hFin
    have key : ∀ {p : Equator.{u + 1} n ⟶ X} (hp : simplicialJoinInr _ _ ≫ c₀ = p),
        IsFinal (simplicialOvercategory p) (coneSliceVertex c₀ hp) → IsLimitDiagram c₀ := by
      intro p hp hf; subst hp; exact hf
    exact key hc₀ hFin
  have hEvalDom : cotensorEvaluation c₀ hc₀ v_n = S.cones.domVertex n := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [cotensorEvaluation, coneSliceVertex, Equiv.apply_symm_apply]
    change _ = (simplicialOvercategoryVertexEquiv _ (edgeConeEval f (S.cones.dom n).cone
      (S.cones.dom n).base_eq (domBase n) _)).val
    rw [edgeConeEval, simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    dsimp only [c₀]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
      SSet.const_comp]
  -- Step 2: Span `X_{/D_pull} <--R₁-- X_{/D_M} --R₂--> X_{/D_L}` and raw isomorphism `eRaw`.
  let D_pull := spanDiagPull f n
  let D_M := spanDiagM f c₁ hc₁
  let D_L := spanDiagL f c₁ hc₁
  let R₁ := spanR1 f c₁ hc₁
  let R₂ := spanR2 f c₁ hc₁
  let E_pull := spanEPull f n
  let E_M := spanEM f c₁ hc₁
  let E_L := spanEL f c₁ hc₁
  have hR₁E : R₁ ≫ E_pull = E_M := spanR1_comp_EPull f c₁ hc₁
  have hR₂E : R₂ ≫ E_L = E_M := spanR2_comp_EL f c₁ hc₁
  let : (simplicialOvercategory D_pull).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory D_M).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory D_L).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory c₁).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (spanQev c₁ hc₁)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : Equator.{u + 1} n ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (spanDiagF f)).Quasicategory := quasicategory_simplicialOvercategory _
  have hDF_eq_pull : arrowShapeInl (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ D_pull = spanDiagF f := by
    dsimp only [D_pull, spanDiagPull, spanDiagF, edgeDiagram]; rw [← Category.assoc, arrowShapeInl_proj]
  have hDF_eq_M : pullConeInl n ≫ D_M = spanDiagF f := pushout.inl_desc _ _ _
  have hDF_eq_L : pullCospanInl ≫ D_L = spanDiagF f := pushout.inl_desc _ _ _
  have hPb_pull := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ Equator n))
    hDF_eq_pull
    (show arrowShapeInr (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ D_pull = SSet.const y from by
      dsimp only [D_pull, spanDiagPull, edgeDiagram]; rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge])
    (spanDiagF_ι₁ f) (SSet.comp_const _ y)
  have hPb_M := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      (SSet.const v_n ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator n)))
    hDF_eq_M (pushout.inr_desc _ _ _) (spanDiagF_ι₁ f)
    (by rw [Category.assoc, hc₁, SSet.comp_const])
  have hPb_L := isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0]))
    hDF_eq_L (pushout.inr_desc _ _ _) (spanDiagF_ι₁ f) (spanQev_inr c₁ hc₁)
  have : Mono (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1]) :=
    SplitMono.mono ⟨fst _ _, SSet.ι₁_fst (Δ[0] : SSet.{u + 1})⟩
  have hIsoFib_f : quasicategoryIsofibrations (spanEvF1 f) :=
    quasicategoryIsofibrations_of_isRightFibration
      (isRightFibration_simplicialOvercategoryRestrict (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] ⊗ Δ[1])
        (spanDiagF_ι₁ f))
  have hR₁_cat : categoricalEquivalences R₁ := by
    have hEqQ := categoricalEquivalences_restrict_inr_of_isLimitDiagram hc₁ hlim₁
    exact categoricalEquivalences_of_pullbackMap hPb_M.flip hPb_pull.flip hIsoFib_f hIsoFib_f
      (by rw [Category.comp_id, triangle_simplicialOvercategoryRestrict_comp_eq])
      (by rw [Category.comp_id, Category.id_comp])
      hEqQ (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      (by dsimp only [R₁, spanR1]; rw [triangle_simplicialOvercategoryRestrict_comp_eq,
            triangle_simplicialOvercategoryRestrict_comp_eq]
          exact triangle_simplicialOvercategoryRestrict_congr (pushout.inr_desc _ _ _) _ _)
      (by dsimp only [R₁, spanR1]; rw [Category.comp_id, triangle_simplicialOvercategoryRestrict_comp_eq]
          exact triangle_simplicialOvercategoryRestrict_congr (pushout.inl_desc _ _ _) _ _)
  have hR₂_cat : categoricalEquivalences R₂ := by
    have hEqV : categoricalEquivalences (simplicialOvercategoryRestrict
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n))
        (p := c₁) (r := spanQev c₁ hc₁) (spanQev_eq c₁ hc₁).symm) :=
      (show ∀ {r : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ X}
          (hr : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n) ≫ c₁ = r),
          categoricalEquivalences (simplicialOvercategoryRestrict
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v_n)) hr) from by
        rintro _ rfl; exact categoricalEquivalences_restrict_cone_vertex c₁ (SSet.const v_n))
        (spanQev_eq c₁ hc₁).symm
    exact categoricalEquivalences_of_pullbackMap hPb_M.flip hPb_L.flip hIsoFib_f hIsoFib_f
      (by rw [Category.comp_id, triangle_simplicialOvercategoryRestrict_comp_eq]
          exact triangle_simplicialOvercategoryRestrict_congr
            (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) (SSet.const v_n)).symm _ _)
      (by rw [Category.comp_id, Category.id_comp])
      hEqV (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      (by dsimp only [R₂, spanR2]; rw [triangle_simplicialOvercategoryRestrict_comp_eq,
            triangle_simplicialOvercategoryRestrict_comp_eq]
          exact triangle_simplicialOvercategoryRestrict_congr (pushout.inr_desc _ _ _) _ _)
      (by dsimp only [R₂, spanR2]; rw [Category.comp_id, triangle_simplicialOvercategoryRestrict_comp_eq]
          exact triangle_simplicialOvercategoryRestrict_congr (pushout.inl_desc _ _ _) _ _)
  have hLim_qL : IsLimitDiagram (cospanQL f P u₁) :=
    (isLimitDiagram_iff_of_iso pullCospanIsoHorn22
      (arrowCoherentSquare (IntervalCorrespondence.intervalEdge u₁ ≫ P.square))).1
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 (P.isCartesianEdge_square u₁))
  have hq_L : simplicialJoinInr (Δ[0] : SSet.{u + 1}) pullCospanShape ≫ cospanQL f P u₁ = D_L :=
    inr_qL_eq_DL f P u₁
  have hEL_qL : E_L.app (op ⦋0⦌) (coneSliceVertex (cospanQL f P u₁) hq_L) = P.functor.app (op ⦋0⦌) u₁ :=
    cospanEL_qL f P u₁
  have hR₁Eq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences R₁ hR₁_cat
  have hR₂Eq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences R₂ hR₂_cat
  obtain ⟨q_M_cone, hq_M_cone, hLim_qM⟩ :=
    hX.connectivityAmbient.exists_isLimitDiagram (pullConeShape.{u + 1} n) D_M
  let q_M : (simplicialOvercategory D_M) _⦋0⦌ := coneSliceVertex q_M_cone hq_M_cone
  have hFin_qM : IsFinal (simplicialOvercategory D_M) q_M := isFinal_coneSliceVertex hLim_qM hq_M_cone
  have hFin_qL : IsFinal (simplicialOvercategory D_L) (coneSliceVertex (cospanQL f P u₁) hq_L) :=
    isFinal_coneSliceVertex hLim_qL hq_L
  have hFin_R₁qM : IsFinal (simplicialOvercategory D_pull) (R₁.app (op ⦋0⦌) q_M) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hR₁Eq q_M).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_qM))
  have hFin_R₂qM : IsFinal (simplicialOvercategory D_L) (R₂.app (op ⦋0⦌) q_M) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hR₂Eq q_M).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_qM))
  let Q_pull := S.cones.pull n
  let tQ_pull := (isTerminal_coneSliceVertex Q_pull.base_eq Q_pull.isLimit).some
  let tR₁qM := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_R₁qM).isTerminal_homotopyCategory.some
  let tq_L := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_qL).isTerminal_homotopyCategory.some
  let tR₂qM := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_R₂qM).isTerminal_homotopyCategory.some
  let tq_M := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_qM).isTerminal_homotopyCategory.some
  let iso1 : HomotopyCategory.mk (coneSliceVertex Q_pull.cone Q_pull.base_eq) ≅
      HomotopyCategory.mk (R₁.app (op ⦋0⦌) q_M) := tQ_pull.uniqueUpToIso tR₁qM
  let iso2 : HomotopyCategory.mk (R₂.app (op ⦋0⦌) q_M) ≅
      HomotopyCategory.mk (coneSliceVertex (cospanQL f P u₁) hq_L) := tR₂qM.uniqueUpToIso tq_L
  have hE₁_eq : E_pull.app (op ⦋0⦌) (R₁.app (op ⦋0⦌) q_M) = E_M.app (op ⦋0⦌) q_M :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hR₁E (op ⦋0⦌)) q_M
  have hE₂_eq : E_L.app (op ⦋0⦌) (R₂.app (op ⦋0⦌) q_M) = E_M.app (op ⦋0⦌) q_M :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hR₂E (op ⦋0⦌)) q_M
  let eRaw : HomotopyCategory.mk (S.cones.pullVertex n) ≅
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) u₁) :=
    (mapHomotopyCategory E_pull).mapIso iso1 ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hE₁_eq.trans hE₂_eq.symm)) ≪≫
      (mapHomotopyCategory E_L).mapIso iso2 ≪≫
      eqToIso (congrArg HomotopyCategory.mk hEL_qL)
  -- Step 3: Arrow cone `q` over `f` and its `intervalProdConeIso` cone `H`.
  obtain ⟨q, hq, h₀, h₁⟩ := exists_arrowCone f c₀ c₁ hc₀ hc₁ hlim₁
  let H : simplicialJoin (Δ[0] : SSet.{u + 1}) (coneCylBase (Equator.{u + 1} n)) ⟶ X :=
    (intervalProdConeIso (Equator n)).hom ≫ uncurry q
  have hH_inr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (coneCylBase (Equator n)) ≫ H =
      pushout.desc (fst (Δ[1] : SSet.{u + 1}) (Equator n) ≫ SSet.yonedaEquiv.symm f.edge) c₁
        (by rw [leftCylinderEndpoint, lift_fst_assoc, const_one_comp_edge]; exact hc₁.symm) := by
    dsimp only [H]
    change (sJoinInr (Δ[0] : SSet.{u + 1}) (coneCylBase (Equator n)) ≫
        (intervalProdConeIso (Equator n)).hom) ≫ uncurry q = _
    rw [intervalProdConeIso_hom_inr_comp]
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, pushout.inl_desc, ← uncurry_natural_left]
      change uncurry (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator n) ≫ q) = _
      rw [hq, uncurry_const_arrowVertexOfEdge]
    · rw [pushout.inr_desc_assoc, pushout.inr_desc, ← curry_arrowEndpoint, curry_uncurry, h₁]
  let H_dom := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ domToConeCylBase n) ≫ H
  have hH_dom : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (domShape n) ≫ H_dom =
      edgeDiagram f (arrowShapeProj (𝟙 (Equator n))) := by
    dsimp only [H_dom]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hH_inr]
    apply pushout.hom_ext
    · dsimp only [domToConeCylBase, edgeDiagram]
      rw [pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc, ← Category.assoc]
      change ((β_ (Equator n) Δ[1]).hom ≫ fst _ _) ≫ _ =
        arrowShapeInl (𝟙 (Equator n)) ≫ arrowShapeProj (𝟙 (Equator n)) ≫ _
      rw [← Category.assoc, arrowShapeInl_proj, braiding_hom_fst]
    · dsimp only [domToConeCylBase, edgeDiagram]
      rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
      change simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator n) ≫ c₁ =
        arrowShapeInr (𝟙 (Equator n)) ≫ arrowShapeProj (𝟙 (Equator n)) ≫ _
      rw [← Category.assoc, arrowShapeInr_proj, const_one_comp_edge]
      exact hc₁
  let H_M := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ pullConeToConeCylBase n) ≫ H
  have hH_M : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (pullConeShape n) ≫ H_M = D_M := by
    dsimp only [H_M, D_M, spanDiagM]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hH_inr]
    apply pushout.hom_ext
    · dsimp only [pullConeToConeCylBase, spanDiagF]
      rw [pushout.inl_desc_assoc, Category.assoc, Category.assoc, pushout.inl_desc,
        pushout.inl_desc, ← Category.assoc _ (fst _ _), braiding_hom_fst, whiskerRight_snd_assoc]
    · dsimp only [pullConeToConeCylBase]
      rw [pushout.inr_desc_assoc, pushout.inr_desc, pushout.inr_desc]
  let H_L := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ cospanToConeCylBase v_n) ≫ H
  have hH_L : simplicialJoinInr (Δ[0] : SSet.{u + 1}) pullCospanShape ≫ H_L = D_L := by
    dsimp only [H_L, D_L]
    have hSplitC : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ cospanToConeCylBase v_n) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ cospanToConeShape n) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ pullConeToConeCylBase n) := by
      rw [← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
        cospanToConeShape_comp_pullConeToConeCylBase n]
    rw [hSplitC, Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    change cospanToConeShape n ≫ (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (pullConeShape n) ≫ H_M) = _
    rw [hH_M]
    exact spanDiagM_comp_cospan f c₁ hc₁
  let v_Hdom := coneSliceVertex H_dom hH_dom
  let v_HM := coneSliceVertex H_M hH_M
  let v_HL := coneSliceVertex H_L hH_L
  -- Step 4: `v_Hdom` is final and maps to `coneSliceVertex c₀ hc₀` under `Rz₀`.
  have hRz₀_Hdom : Rz₀.app (op ⦋0⦌) v_Hdom = coneSliceVertex c₀ hc₀ := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex_val, coneSliceVertex_val]
    dsimp only [H_dom, H]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
    have hz₀_φ : z₀ ≫ domToConeCylBase n =
        leftCylinderEndpoint 0 (Equator n) ≫ pushout.inl (leftCylinderEndpoint 1 (Equator n))
          (sJoinInr (Δ[0] : SSet.{u + 1}) (Equator n)) := by
      dsimp only [z₀, arrowShapeZero, domToConeCylBase]
      rw [Category.assoc, pushout.inl_desc, ← Category.assoc]
      refine congrArg (· ≫ pushout.inl (leftCylinderEndpoint 1 (Equator n))
        (sJoinInr (Δ[0] : SSet.{u + 1}) (Equator n))) ?_
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rw [hz₀_φ, ← Category.assoc]
    change (sJoinBif.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        (leftCylinderEndpoint 0 (Equator n) ≫ pushout.inl (leftCylinderEndpoint 1 (Equator n))
          (sJoinInr (Δ[0] : SSet.{u + 1}) (Equator n)))) ≫
        (intervalProdConeIso (Equator n)).hom) ≫ uncurry q = c₀
    rw [intervalProdConeIso_hom_leftEndpoint_zero, ← curry_arrowEndpoint, curry_uncurry, h₀]
  have hFin_Hdom : IsFinal (simplicialOvercategory (edgeDiagram f (arrowShapeProj (𝟙 (Equator n))))) v_Hdom :=
    (isFinal_iff_of_trivialKanFibrations Rz₀ hRz₀_triv v_Hdom).2
      (hRz₀_Hdom.symm ▸ isFinal_coneSliceVertex hlim₀ hc₀)
  let tDom := (isTerminal_coneSliceVertex (S.cones.dom n).base_eq (S.cones.dom n).isLimit).some
  let tHdom := ((SimplicialMap.isHFinal_iff_isFinal _).2 hFin_Hdom).isTerminal_homotopyCategory.some
  let eDom : HomotopyCategory.mk (coneSliceVertex (S.cones.dom n).cone (S.cones.dom n).base_eq) ≅
      HomotopyCategory.mk v_Hdom := tDom.uniqueUpToIso tHdom
  let E_dom := simplicialOvercategoryRestrict (SSet.const (domBase n))
    (const_edgeDiagram_eq f (domBase n) (domBase_proj n))
  let E₀ := constantSliceRestrict x (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
  have hRE₀ : Rz₀ ≫ E₀ = E_dom := by
    refine (triangle_simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans ?_
    exact triangle_simplicialOvercategoryRestrict_congr (SSet.const_comp v_n z₀) _ _
  have hEdom_Hdom : E_dom.app (op ⦋0⦌) v_Hdom = S.cones.domVertex n := by
    rw [← hRE₀]
    change E₀.app (op ⦋0⦌) (Rz₀.app (op ⦋0⦌) v_Hdom) = _
    rw [hRz₀_Hdom]
    exact (constantSliceRestrict_coneSliceVertex (SSet.const v_n) hc₀).trans hEvalDom
  have hEdom_eDom : (mapHomotopyCategory E_dom).map eDom.hom =
      eqToHom (congrArg HomotopyCategory.mk hEdom_Hdom.symm) := by
    let tc₀ := (isTerminal_coneSliceVertex hc₀ hlim₀).some
    have h1 : (mapHomotopyCategory Rz₀).map eDom.hom =
        eqToHom (congrArg HomotopyCategory.mk (hRz₀_dom.trans hRz₀_Hdom.symm)) := by
      have := tc₀.hom_ext
        (eqToHom (congrArg HomotopyCategory.mk hRz₀_dom.symm) ≫
          (mapHomotopyCategory Rz₀).map eDom.hom ≫
          eqToHom (congrArg HomotopyCategory.mk hRz₀_Hdom))
        (𝟙 _)
      have h2 := congrArg (fun u ↦ eqToHom (congrArg HomotopyCategory.mk hRz₀_dom) ≫ u ≫
        eqToHom (congrArg HomotopyCategory.mk hRz₀_Hdom.symm)) this
      simpa only [Category.assoc, Category.comp_id, Category.id_comp, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl] using h2
    have hMapEq : mapHomotopyCategory E_dom = mapHomotopyCategory Rz₀ ⋙ mapHomotopyCategory E₀ := by
      rw [← hRE₀]; exact triangle_mapHomotopyCategory_comp_eq Rz₀ E₀
    have hNat := Functor.congr_hom hMapEq eDom.hom
    rw [hNat]
    change eqToHom _ ≫ (mapHomotopyCategory E₀).map ((mapHomotopyCategory Rz₀).map eDom.hom) ≫
      eqToHom _ = _
    rw [h1, eqToHom_map, eqToHom_trans, eqToHom_trans]
  -- Step 5: Connect `S.cones.rawJ n ≫ eRaw.hom` to an edge `w : v_HL ⟶ cospanQL f P u₁` in `X_{/D_L}`.
  let R_pull := simplicialOvercategoryRestrict (pullToDom n)
    (edgeDiagram_precomp f (pullToDom n) (arrowShapeMap_proj _ _ _))
  have hRpull_E : R_pull ≫ E_pull = E_dom := by
    refine (triangle_simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans ?_
    exact triangle_simplicialOvercategoryRestrict_congr
      (by
        rw [SSet.const_comp]
        exact congrArg SSet.const (pullToDom_base n)) _ _
  have hRpull_Hdom : R_pull.app (op ⦋0⦌) v_Hdom = R₁.app (op ⦋0⦌) v_HM := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict,
      ← simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex_val, coneSliceVertex_val]
    dsimp only [H_dom, H_M]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
      pullToDom_comp_domToConeCylBase]
  have hR₂_HM : R₂.app (op ⦋0⦌) v_HM = v_HL := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex_val, coneSliceVertex_val]
    dsimp only [H_M, H_L]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
      cospanToConeShape_comp_pullConeToConeCylBase]
  have hEL_HL : E_L.app (op ⦋0⦌) v_HL = cotensorEvaluation c₀ hc₀ v_n := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex_val, cotensorEvaluation, coneSliceVertex_val]
    dsimp only [H_L, H]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
    have hV0 : (SSet.const (pullCospanInl.app (op ⦋0⦌) spanV0f.{u}) :
        (Δ[0] : SSet.{u + 1}) ⟶ pullCospanShape) ≫ cospanToConeCylBase v_n =
        SSet.const v_n ≫ leftCylinderEndpoint 0 (Equator n) ≫
          pushout.inl (leftCylinderEndpoint 1 (Equator n)) (sJoinInr (Δ[0] : SSet.{u + 1}) (Equator n)) := by
      have h0 : (SSet.const (pullCospanInl.app (op ⦋0⦌) spanV0f.{u}) :
          (Δ[0] : SSet.{u + 1}) ⟶ pullCospanShape) = SSet.ι₀ ≫ pullCospanInl := by
        rw [← SSet.const_comp, spanV0f_const]
      rw [h0, Category.assoc]
      dsimp only [cospanToConeCylBase]
      rw [pushout.inl_desc]
      simp only [← Category.assoc]
      refine congrArg (· ≫ pushout.inl (leftCylinderEndpoint 1 (Equator n))
        (sJoinInr (Δ[0] : SSet.{u + 1}) (Equator n))) ?_
      apply CartesianMonoidalCategory.hom_ext <;>
        (simp [leftCylinderEndpoint, SSet.comp_const]; rfl)
    rw [hV0]
    have hSplit : (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        ((SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ Equator n) ≫ leftCylinderEndpoint 0 (Equator n) ≫
          pushout.inl (leftCylinderEndpoint 1 (Equator n)) (sJoinInr (Δ[0] : SSet.{u + 1}) (Equator n)))) =
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)) ≫
        (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (leftCylinderEndpoint 0 (Equator n) ≫ pushout.inl _ _)) := by
      rw [prod_comp, Category.id_comp]
    rw [hSplit, CategoryTheory.Functor.map_comp, Category.assoc]
    congr 1
    change (sJoinBif.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        (leftCylinderEndpoint 0 (Equator n) ≫ pushout.inl (leftCylinderEndpoint 1 (Equator n))
          (sJoinInr (Δ[0] : SSet.{u + 1}) (Equator n)))) ≫
        (intervalProdConeIso (Equator n)).hom) ≫ uncurry q = c₀
    rw [intervalProdConeIso_hom_leftEndpoint_zero, ← curry_arrowEndpoint, curry_uncurry, h₀]
  let u_M := tq_M.from (HomotopyCategory.mk v_HM)
  let wHom : HomotopyCategory.mk v_HL ⟶ HomotopyCategory.mk (coneSliceVertex (cospanQL f P u₁) hq_L) :=
    eqToHom (congrArg HomotopyCategory.mk hR₂_HM.symm) ≫ (mapHomotopyCategory R₂).map u_M ≫ iso2.hom
  obtain ⟨w, hw⟩ := exists_edge_of_homotopyCategory_hom wHom
  have hRawJ_eq : S.cones.rawJ n ≫ eRaw.hom =
      eqToHom (congrArg HomotopyCategory.mk hEvalDom.symm) ≫
      homMk ((w.map (cospanEL f u₁)).ofEq hEL_HL (cospanEL_qL f P u₁)) := by
    have hTerm : (mapHomotopyCategory R_pull).map eDom.hom ≫
        eqToHom (congrArg HomotopyCategory.mk hRpull_Hdom) ≫
        (mapHomotopyCategory R₁).map u_M =
        tQ_pull.from (HomotopyCategory.mk (R_pull.app (op ⦋0⦌)
          (coneSliceVertex (S.cones.dom n).cone (S.cones.dom n).base_eq))) ≫ iso1.hom :=
      tR₁qM.hom_ext _ _
    have hMap1 := congrArg (mapHomotopyCategory E_pull).map hTerm
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hMap1
    have hNatP : (mapHomotopyCategory E_pull).map ((mapHomotopyCategory R_pull).map eDom.hom) =
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hRpull_E (op ⦋0⦌)) _)) ≫
        (mapHomotopyCategory E_dom).map eDom.hom ≫
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hRpull_E (op ⦋0⦌)) _).symm) := by
      have hC : mapHomotopyCategory R_pull ⋙ mapHomotopyCategory E_pull = mapHomotopyCategory E_dom := by
        rw [← hRpull_E]; exact (triangle_mapHomotopyCategory_comp_eq R_pull E_pull).symm
      exact Functor.congr_hom hC eDom.hom
    have hNat1 : (mapHomotopyCategory E_pull).map ((mapHomotopyCategory R₁).map u_M) =
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hR₁E (op ⦋0⦌)) _)) ≫
        (mapHomotopyCategory E_M).map u_M ≫
        eqToHom (congrArg HomotopyCategory.mk hE₁_eq.symm) := by
      have hC : mapHomotopyCategory R₁ ⋙ mapHomotopyCategory E_pull = mapHomotopyCategory E_M := by
        rw [← hR₁E]; exact (triangle_mapHomotopyCategory_comp_eq R₁ E_pull).symm
      exact Functor.congr_hom hC u_M
    have hNat2 : (mapHomotopyCategory E_L).map ((mapHomotopyCategory R₂).map u_M) =
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hR₂E (op ⦋0⦌)) _)) ≫
        (mapHomotopyCategory E_M).map u_M ≫
        eqToHom (congrArg HomotopyCategory.mk hE₂_eq.symm) := by
      have hC : mapHomotopyCategory R₂ ⋙ mapHomotopyCategory E_L = mapHomotopyCategory E_M := by
        rw [← hR₂E]; exact (triangle_mapHomotopyCategory_comp_eq R₂ E_L).symm
      exact Functor.congr_hom hC u_M
    have hW_E : homMk ((w.map (cospanEL f u₁)).ofEq hEL_HL (cospanEL_qL f P u₁)) =
        eqToHom (congrArg HomotopyCategory.mk hEL_HL.symm) ≫
        (mapHomotopyCategory E_L).map wHom ≫
        eqToHom (congrArg HomotopyCategory.mk hEL_qL) := by
      rw [← hw]
      have key : ∀ {a b a' b' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          (ha : a = a') (hb : b = b') (p : Edge a b),
          homMk (p.ofEq ha hb) = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk p ≫
            eqToHom (congrArg HomotopyCategory.mk hb) := by
        rintro a b _ _ rfl rfl p; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      exact key hEL_HL (cospanEL_qL f P u₁) (w.map (cospanEL f u₁))
    rw [hW_E]
    dsimp only [wHom, ArrowConeBundle.rawJ, EdgeLimitCone.res, edgeConeResMap, eRaw,
      Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, eqToIso.hom]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
    rw [hNatP, hEdom_eDom, hNat1] at hMap1
    rw [hNat2]
    have hRawEq : (mapHomotopyCategory (simplicialOvercategoryRestrict (SSet.const (pullBase n))
          (const_edgeDiagram_eq f (pullBase n) (pullBase_proj n)))).map
        ((isTerminal_coneSliceVertex (S.cones.pull n).base_eq (S.cones.pull n).isLimit).some.from
          (HomotopyCategory.mk ((simplicialOvercategoryRestrict (pullToDom n)
            (edgeDiagram_precomp f (pullToDom n)
              (by unfold pullToDom; exact arrowShapeMap_proj _ _ _))).app (op ⦋0⦌)
            (coneSliceVertex (S.cones.dom n).cone (S.cones.dom n).base_eq)))) =
        (mapHomotopyCategory E_pull).map (tQ_pull.from (HomotopyCategory.mk (R_pull.app (op ⦋0⦌)
          (coneSliceVertex (S.cones.dom n).cone (S.cones.dom n).base_eq)))) := rfl
    simp only [Category.assoc, eqToHom_trans_assoc] at hMap1 ⊢
    rw [hRawEq, ← Category.assoc ((mapHomotopyCategory E_pull).map _), ← hMap1]
    simp only [Category.assoc, eqToHom_trans_assoc]
  -- Step 6: Apply `homMk_comp_overEdge_of_cospanEdge` to `w` and `arrowConeSquare`!
  have hE_int : SSet.yonedaEquiv.symm (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ v_n).edge ≫
      ArrowsOver.toInterval f = 𝟙 (Δ[1] : SSet.{u + 1}) := by
    rw [arrowConeSquare_edge, yonedaEquiv_symm_arrowSliceSquare, Category.assoc, arrowSliceSquares,
      pullback.lift_snd, lift_snd]
  have hH_sq : (simplicialOvercategoryVertexEquiv (cospanDL f u₁) v_HL).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ pullCospanIsoHorn22.hom) ≫
        horn22LeftConeIsoSquare.hom ≫
        uncurry (SSet.yonedaEquiv.symm (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ v_n).edge ≫
          ArrowsOver.toArrow f) := by
    rw [coneSliceVertex_val, uncurry_arrowConeSquare]
    dsimp only [H_L, H]
    rw [← Category.assoc, intervalProdConeIso_cospan_map v_n, Category.assoc, Category.assoc]
  have hRawSquare :
      homotopyCategoryMap (ArrowsOver.ofSource f) (S.cones.rawJ n ≫ eRaw.hom) ≫
          homMk (P.overEdge u₁) =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk ((ArrowsOver.ofSource f).app (op ⦋0⦌) z))
            hEvalDom.symm) ≫
          homMk (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ v_n) := by
    rw [hRawJ_eq, homotopyCategoryMap_comp, Category.assoc]
    have hEq := homMk_comp_overEdge_of_cospanEdge f P (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ v_n)
      hE_int hH_sq hEL_HL w
    rw [hEq]
    exact congrArg (· ≫ homMk (arrowConeSquare f hq hc₀ hc₁ h₀ h₁ v_n))
      (eqToHom_map (mapHomotopyCategory (ArrowsOver.ofSource f)) _)
  exact ⟨hc₀, hlim₀, hEvalDom, q, hq, h₀, h₁, eRaw, hRawSquare⟩

set_option maxHeartbeats 600000 in
/-- Basepoint compatibility for the canonical domain limit cone `c₀` extracted from
`(S.cones.dom n).cone`. -/
private theorem domCone_basePoint_eq
    {X : SSet.{u + 1}} [X.Quasicategory]
    {x y : X _⦋0⦌} (f : Edge x y) (S : RelativeHomotopySeq f) (n : ℕ)
    (hc₀ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeZero (𝟙 (Equator n))) ≫
        (S.cones.dom n).cone) = SSet.const x)
    (hlim₀ : IsLimitDiagram (simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeZero (𝟙 (Equator n))) ≫ (S.cones.dom n).cone))
    (hEvalDom : cotensorEvaluation
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeZero (𝟙 (Equator n))) ≫
        (S.cones.dom n).cone) hc₀ (boundaryLastVertex n) = S.cones.domVertex n)
    {κ₀ : simplicialJoin (Δ[1] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ X}
    (hκ₀ : IsConstantConeMorphism x
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeZero (𝟙 (Equator n))) ≫
        (S.cones.dom n).cone) κ₀) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk (hκ₀.constantPoint (boundaryLastVertex n)) ≫
        homMk ((S.domTrunc n).truncEdge.ofEq hEvalDom.symm rfl) =
      homMk (S.domObj n).point := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram f (arrowShapeProj (𝟙 (Equator.{u + 1} n))))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : Equator.{u + 1} n ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let v_n : (Equator.{u + 1} n) _⦋0⦌ := boundaryLastVertex n
  let z₀ : Equator.{u + 1} n ⟶ domShape.{u + 1} n := arrowShapeZero (𝟙 (Equator n))
  have hz₀ : z₀ ≫ edgeDiagram f (arrowShapeProj (𝟙 (Equator n))) = SSet.const x := by
    rw [edgeDiagram, ← Category.assoc, arrowShapeZero_proj, const_zero_comp_edge]
  let c₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ X :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ z₀) ≫ (S.cones.dom n).cone
  let Rz₀ := simplicialOvercategoryRestrict z₀ hz₀
  let E_dom := simplicialOvercategoryRestrict (SSet.const (domBase n))
    (const_edgeDiagram_eq f (domBase n) (domBase_proj n))
  let E₀ := constantSliceRestrict x (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
  have hRE₀ : Rz₀ ≫ E₀ = E_dom := by
    refine (triangle_simplicialOvercategoryRestrict_comp_eq _ _ _ _).trans ?_
    exact triangle_simplicialOvercategoryRestrict_congr (SSet.const_comp v_n z₀) _ _
  have hRz₀_dom : Rz₀.app (op ⦋0⦌) (coneSliceVertex (S.cones.dom n).cone (S.cones.dom n).base_eq) =
      coneSliceVertex c₀ hc₀ := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      Equiv.apply_symm_apply]
  let tDom := (isTerminal_coneSliceVertex (S.cones.dom n).base_eq (S.cones.dom n).isLimit).some
  let tc₀ := (isTerminal_coneSliceVertex hc₀ hlim₀).some
  have hConstR : Rz₀.app (op ⦋0⦌) (coneSliceVertex (constEdgeCone f (arrowShapeProj (𝟙 (Equator n))))
      (inr_constEdgeCone f (arrowShapeProj (𝟙 (Equator n))))) =
      coneSliceVertex (SSet.const x) (SSet.comp_const _ x) := by
    apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
    rw [coneSliceVertex_val, simplicialOvercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_restrict,
      ← simplicialOvercategoryVertexEquiv_apply_val, coneSliceVertex_val,
      precomp_constEdgeCone f z₀ (arrowShapeZero_proj _)]
    change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ collapseConeMap ≫
          SSet.yonedaEquiv.symm f.edge = SSet.const x
    have hConst0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Equator.{u + 1} n ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from (Equator n) ≫
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := (SSet.comp_const _ _).symm
    have hMap0 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Equator.{u + 1} n ⟶ Δ[1])) =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          stdSimplex.isTerminalObj₀.from (Equator n)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])) := by
      rw [← CategoryTheory.Functor.map_comp]
      refine congrArg simplicialJoinBifunctor.map (Prod.ext ?_ ?_)
      · change 𝟙 (Δ[0] : SSet.{u + 1}) = 𝟙 _ ≫ 𝟙 _; exact (Category.id_comp _).symm
      · change SSet.const (stdSimplex.obj₀Equiv.symm 0) = _ ≫ _; exact hConst0
    rw [hMap0, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]))),
      leg_zero_collapseConeMap, Category.assoc, const_zero_comp_edge, SSet.comp_const,
      SSet.comp_const]
  have hFrom : (mapHomotopyCategory Rz₀).map
        (tDom.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f _) (inr_constEdgeCone f _)))) ≫
      eqToHom (congrArg HomotopyCategory.mk hRz₀_dom) =
      eqToHom (congrArg HomotopyCategory.mk hConstR) ≫ homMk hκ₀.coneEdge :=
    tc₀.hom_ext _ _
  have hE₀_obj : E₀.app (op ⦋0⦌) (coneSliceVertex (SSet.const x) (SSet.comp_const _ x)) =
      overcategoryVertex (Edge.id x) :=
    (constantSliceRestrict_coneSliceVertex (SSet.const v_n) (SSet.comp_const _ x)).trans
      (by rw [← coneSliceVertex_const x]; apply (simplicialOvercategoryVertexEquiv _).injective
          apply Subtype.ext; rw [coneSliceVertex_val, coneSliceVertex_val, SSet.comp_const])
  have hE₀_obj1 : cotensorEvaluation c₀ hc₀ v_n = E₀.app (op ⦋0⦌) (coneSliceVertex c₀ hc₀) :=
    (constantSliceRestrict_coneSliceVertex (SSet.const v_n) hc₀).symm
  have hE₀ : (mapHomotopyCategory E₀).map (homMk hκ₀.coneEdge) =
      eqToHom (congrArg HomotopyCategory.mk hE₀_obj) ≫
      homMk (hκ₀.constantPoint v_n) ≫
      eqToHom (congrArg HomotopyCategory.mk hE₀_obj1) := by
    have hEdge := hκ₀.map_coneEdge_edge (SSet.const v_n : (Δ[0] : SSet.{u + 1}) ⟶ Equator n)
    have key : ∀ {a b c d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
        (hab : a = b) (hcd : c = d) (e₁ : Edge a d) (e₂ : Edge b c), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hab) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hcd) := by
      rintro a _ c _ rfl rfl e₁ e₂ he; simp [Edge.ext he]
    exact key hE₀_obj hE₀_obj1 (hκ₀.coneEdge.map E₀) (hκ₀.constantPoint v_n) hEdge
  have hBPEq : homMk (hκ₀.constantPoint v_n) ≫ eqToHom (congrArg HomotopyCategory.mk hEvalDom) =
      (S.cones.dom n).basePointHom (domBase n) (domBase_proj n) := by
    dsimp only [EdgeLimitCone.basePointHom, edgeConeBasePoint]
    have key : ∀ {𝒞₁ 𝒞₂ 𝒞₃ : Type (u + 1)} [Category.{u + 1} 𝒞₁] [Category.{u + 1} 𝒞₂]
        [Category.{u + 1} 𝒞₃]
        (F : 𝒞₁ ⥤ 𝒞₂) (G : 𝒞₂ ⥤ 𝒞₃) (K : 𝒞₁ ⥤ 𝒞₃) (hFG : F ⋙ G = K)
        {a0 a1 : 𝒞₁} {b0 b1 : 𝒞₂} {d0 d1 : 𝒞₃}
        (u : a0 ⟶ a1) (v : b0 ⟶ b1) (w : d0 ⟶ d1)
        (hb0 : F.obj a0 = b0) (hb1 : F.obj a1 = b1)
        (hd0 : G.obj b0 = d0) (hd1 : d1 = G.obj b1)
        (he0 : K.obj a0 = d0) (he1 : d1 = K.obj a1),
        F.map u ≫ eqToHom hb1 = eqToHom hb0 ≫ v →
        G.map v = eqToHom hd0 ≫ w ≫ eqToHom hd1 →
        w ≫ eqToHom he1 = eqToHom he0.symm ≫ K.map u := by
      intro 𝒞₁ 𝒞₂ 𝒞₃ _ _ _ F G K hFG a0 a1 b0 b1 d0 d1 u v w hb0 hb1 hd0 hd1 he0 he1 h1 h2
      subst hFG; subst hb0; subst hb1; subst hd0; subst hd1
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h1 h2 ⊢
      have hM := congrArg G.map h1
      rw [h2] at hM
      exact hM.symm
    exact key (mapHomotopyCategory Rz₀) (mapHomotopyCategory E₀) (mapHomotopyCategory E_dom)
      (by rw [← hRE₀]; exact (triangle_mapHomotopyCategory_comp_eq Rz₀ E₀).symm)
      (tDom.from (HomotopyCategory.mk (coneSliceVertex (constEdgeCone f _) (inr_constEdgeCone f _))))
      (homMk hκ₀.coneEdge) (homMk (hκ₀.constantPoint v_n))
      (congrArg HomotopyCategory.mk hConstR) (congrArg HomotopyCategory.mk hRz₀_dom)
      (congrArg HomotopyCategory.mk hE₀_obj) (congrArg HomotopyCategory.mk hE₀_obj1)
      (congrArg HomotopyCategory.mk (edgeConeEval_constEdgeCone f (domBase n) (domBase_proj n)))
      (congrArg HomotopyCategory.mk hEvalDom) hFrom hE₀
  have hσ₀_eq : homMk ((S.domTrunc n).truncEdge.ofEq hEvalDom.symm rfl) =
      eqToHom (congrArg HomotopyCategory.mk hEvalDom) ≫ homMk (S.domTrunc n).truncEdge := by
    have key : ∀ {a a' b : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
        (ha : a = a') (p : Edge a b),
        homMk (p.ofEq ha rfl) = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk p := by
      rintro a _ b rfl p; simp only [eqToHom_refl, Category.id_comp]; rfl
    exact key hEvalDom.symm (S.domTrunc n).truncEdge
  rw [hσ₀_eq, ← Category.assoc, hBPEq, ← EdgeLimitCone.homMk_basePointEdge]
  exact (S.domTrunc n).comm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- **Direct identification of `S.jMap n` with `cotensorComponentsMap` (HTT Lemma 6.5.1.9):**
for any morphism `f : Edge x y` in an ∞-topos `X`, any `S : RelativeHomotopySeq f`, any pullback
functor `P : SlicePullback (const x) (const y) (yonedaEquiv.symm f.edge)`, any degree `n : ℕ`,
and any sphere homotopy group `(t_y, b_y)` at `y`, there exist limit cones `c₀, c₁` and
`0`-truncations `σ₀, σ₁` presenting `(S.domObj n).obj` and `t_y`, together with pointed
isomorphisms `eId : id_x ≅ P.functor(id_y)` and `ePull : (S.pullObj n).obj ≅ P.functor(t_y)` in
`ho(pointSlice X x)`, such that in `ho(ArrowsOver f)` the composite
`ofSource(S.jMap n ≫ ePull.hom) ≫ P.overEdge t_y` equals `cotensorComponentsMap f`. -/
theorem RelativeHomotopySequence.RelativeHomotopySeq.exists_jMap_eq_cotensorComponentsMap
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} (f : Edge x y) (S : RelativeHomotopySeq f)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (n : ℕ)
    {t_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (b_y : Edge (overcategoryVertex (Edge.id y)) t_y)
    (hb_y : IsSphereHomotopyGroup n (boundaryLastVertex n) b_y) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ X)
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const x)
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const y)
      (_ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁)
      (σ₀ : Edge (cotensorEvaluation c₀ hc₀ (boundaryLastVertex n)) (S.domObj n).obj)
      (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
      (σ₁ : Edge (cotensorEvaluation c₁ hc₁ (boundaryLastVertex n)) t_y)
      (_ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))))
      (ePull : HomotopyCategory.mk (S.pullObj n).obj ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t_y)),
      homMk (S.pullObj n).point ≫ ePull.hom =
        eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk b_y) ∧
      homotopyCategoryMap (ArrowsOver.ofSource f) (homMk (S.jMap n).edge ≫ ePull.hom) ≫
          homMk (P.overEdge t_y) =
        cotensorComponentsMap f hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁
          (boundaryLastVertex n) hσ₀ σ₁ hb_y.isTruncatedObject := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨c₁, κ₁, hκ₁, hlim₁, σ₁, hσ₁, hb₁⟩ := hb_y
  have hc₁ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ≫ c₁ = SSet.const y :=
    hκ₁.inr_comp_target
  let v_n : (Equator.{u + 1} n) _⦋0⦌ := boundaryLastVertex n
  let u₁ := cotensorEvaluation c₁ hc₁ v_n
  let c₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ X :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeZero (𝟙 (Equator n))) ≫
      (S.cones.dom n).cone
  obtain ⟨hc₀, hlim₀, hEvalDom, q, hq, h₀, h₁, eRaw, hRawSquare⟩ :=
    exists_rawJ_square_eq_arrowConeSquare hX f S P n hc₁ hlim₁
  let σ₀ : Edge (cotensorEvaluation c₀ hc₀ v_n) (S.domObj n).obj :=
    (S.domTrunc n).truncEdge.ofEq hEvalDom.symm rfl
  have hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge) :=
    (S.domTrunc n).isLoc
  -- Step 7: Induce `ePull : (S.pullObj n).obj ≅ P.functor t_y` on `0`-truncations and identify `jMap`!
  have hLocP : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (σ₁.map P.functor).edge) :=
    isLocalizationMorphism_zero_slicePullback hX f P σ₁ hσ₁
  have hTruncP : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t_y) :=
    isTruncatedObject_slicePullback_functor P ((isLocalizationMorphism_zero_iff_bijective σ₁).1 hσ₁).1
  have hBijPull := ((isLocalizationMorphism_zero_iff_bijective (S.pullTrunc n).truncEdge).1
    (S.pullTrunc n).isLoc).2 _ hTruncP
  obtain ⟨ePullHom, hePullHom⟩ := hBijPull.2
    (eRaw.hom ≫ (mapHomotopyCategory P.functor).map (homMk σ₁))
  have hBijP := ((isLocalizationMorphism_zero_iff_bijective (σ₁.map P.functor)).1 hLocP).2 _
    (S.isTruncatedObject_pull n)
  obtain ⟨ePullInv, hePullInv⟩ := hBijP.2 (eRaw.inv ≫ homMk (S.pullTrunc n).truncEdge)
  dsimp only at hePullHom hePullInv
  have hPullHomInv : ePullHom ≫ ePullInv = 𝟙 _ := by
    have hBijSelf := ((isLocalizationMorphism_zero_iff_bijective (S.pullTrunc n).truncEdge).1
      (S.pullTrunc n).isLoc).2 _ (S.isTruncatedObject_pull n)
    apply hBijSelf.1
    change homMk (S.pullTrunc n).truncEdge ≫ ePullHom ≫ ePullInv =
      homMk (S.pullTrunc n).truncEdge ≫ 𝟙 _
    rw [← Category.assoc, hePullHom, Category.assoc]
    have hMapσ : (mapHomotopyCategory P.functor).map (homMk σ₁) = homMk (σ₁.map P.functor) := rfl
    rw [hMapσ, hePullInv, ← Category.assoc, eRaw.hom_inv_id, Category.id_comp, Category.comp_id]
  have hPullInvHom : ePullInv ≫ ePullHom = 𝟙 _ := by
    have hBijSelf := ((isLocalizationMorphism_zero_iff_bijective (σ₁.map P.functor)).1 hLocP).2 _
      hTruncP
    apply hBijSelf.1
    change homMk (σ₁.map P.functor) ≫ ePullInv ≫ ePullHom = homMk (σ₁.map P.functor) ≫ 𝟙 _
    rw [← Category.assoc, hePullInv, Category.assoc, hePullHom, ← Category.assoc,
      eRaw.inv_hom_id, Category.id_comp, Category.comp_id]
    rfl
  let ePull : HomotopyCategory.mk (S.pullObj n).obj ≅
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t_y) :=
    ⟨ePullHom, ePullInv, hPullHomInv, hPullInvHom⟩
  have hJ_eq :
      homotopyCategoryMap (ArrowsOver.ofSource f) (homMk (S.jMap n).edge ≫ ePull.hom) ≫
          homMk (P.overEdge t_y) =
        cotensorComponentsMap f hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁
          v_n hσ₀ σ₁ ((isLocalizationMorphism_zero_iff_bijective σ₁).1 hσ₁).1 := by
    refine eq_cotensorComponentsMap f hX.connectivityAmbient.isCartesianFibration
      hc₀ hc₁ hlim₀ hlim₁ v_n hσ₀ σ₁ _ hq h₀ h₁ ?_
    have hσ₀_eq : homMk σ₀ = eqToHom (congrArg HomotopyCategory.mk hEvalDom) ≫
        homMk (S.domTrunc n).truncEdge := by
      have key : ∀ {a a' b : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          (ha : a = a') (p : Edge a b),
          homMk (p.ofEq ha rfl) = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk p := by
        rintro a _ b rfl p; simp only [eqToHom_refl, Category.id_comp]; rfl
      exact key hEvalDom.symm (S.domTrunc n).truncEdge
    rw [← Category.assoc, ← homotopyCategoryMap_comp, hσ₀_eq, Category.assoc,
      ← Category.assoc (homMk (S.domTrunc n).truncEdge)]
    have hSqJ : homMk (S.domTrunc n).truncEdge ≫ homMk (S.jMap n).edge =
        S.cones.rawJ n ≫ homMk (S.pullTrunc n).truncEdge :=
      truncPointedMorphism_comm (S.domTrunc n) (S.pullTrunc n) (S.cones.rawJ n) _
    rw [hSqJ, Category.assoc, hePullHom, ← Category.assoc (S.cones.rawJ n),
      homotopyCategoryMap_comp, homotopyCategoryMap_comp, Category.assoc, Category.assoc]
    have hNatOver : homotopyCategoryMap (ArrowsOver.ofSource f)
          ((mapHomotopyCategory P.functor).map (homMk σ₁)) ≫ homMk (P.overEdge t_y) =
        homMk (P.overEdge u₁) ≫ homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk σ₁) := by
      rw [homotopyCategoryMap_homMk]
      exact (SlicePullback.homMk_overEdge_naturality P σ₁).symm
    rw [hNatOver]
    dsimp only [u₁, v_n]
    rw [← Category.assoc (homotopyCategoryMap (ArrowsOver.ofSource f) (S.cones.rawJ n ≫ eRaw.hom)),
      hRawSquare, ← Category.assoc, ← Category.assoc]
    dsimp only [homotopyCategoryMap]
    rw [eqToHom_map, eqToHom_trans, eqToHom_refl, Category.id_comp]
  -- Step 8: Deduce basepoint compatibility from `cotensorComponentsMap_basePoint`!
  let tIdX := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_overcategoryVertex_id x)).isTerminal_homotopyCategory.some
  let tPIdY := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_slicePullback_id f P)).isTerminal_homotopyCategory.some
  let eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
      HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))) :=
    tIdX.uniqueUpToIso tPIdY
  obtain ⟨κ₀, hκ₀⟩ := hlim₀.exists_isConstantConeMorphism hc₀
  have hb₀ : homMk (hκ₀.constantPoint v_n) ≫ homMk σ₀ = homMk (S.domObj n).point :=
    domCone_basePoint_eq f S n hc₀ hlim₀ hEvalDom hκ₀
  have hPointed : homMk (S.pullObj n).point ≫ ePull.hom =
      eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk b_y) := by
    have hB : Function.Bijective fun χ : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t_y) ↦
          homotopyCategoryMap (ArrowsOver.ofSource f) χ ≫ homMk (P.overEdge t_y) :=
      (ArrowsOver.bijective_comp (P.overEdge t_y) (P.isCartesianEdge_overEdge t_y)
        (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource _ _)
    have hIdSq : homMk (identityArrowSquare f) =
        homotopyCategoryMap (ArrowsOver.ofSource f) eId.hom ≫
          homMk (P.overEdge (overcategoryVertex (Edge.id y))) := by
      have hB0 : Function.Bijective fun χ : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ⟶
          HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))) ↦
            homotopyCategoryMap (ArrowsOver.ofSource f) χ ≫
              homMk (P.overEdge (overcategoryVertex (Edge.id y))) :=
        (ArrowsOver.bijective_comp (P.overEdge _) (P.isCartesianEdge_overEdge _)
          (ArrowsOver.ofSource_app_toInterval _ _ _)).comp (ArrowsOver.bijective_map_ofSource _ _)
      obtain ⟨χ, hχ⟩ := hB0.2 (homMk (identityArrowSquare f))
      rw [← hχ, tPIdY.hom_ext χ eId.hom]
    apply hB.1
    change homotopyCategoryMap (ArrowsOver.ofSource f) (homMk (S.pullObj n).point ≫ ePull.hom) ≫
        homMk (P.overEdge t_y) =
      homotopyCategoryMap (ArrowsOver.ofSource f)
        (eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk b_y)) ≫ homMk (P.overEdge t_y)
    rw [← (S.jMap n).pointed, Category.assoc, homotopyCategoryMap_comp, Category.assoc, hJ_eq]
    rw [cotensorComponentsMap_basePoint f hX.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₀ hlim₁
      v_n hσ₀ σ₁ _ hκ₀ hκ₁ hb₀ hb₁, hIdSq, Category.assoc]
    have hNatB : homMk (P.overEdge (overcategoryVertex (Edge.id y))) ≫
          homotopyCategoryMap (ArrowsOver.ofTarget f) (homMk b_y) =
        homotopyCategoryMap (ArrowsOver.ofSource f) ((mapHomotopyCategory P.functor).map (homMk b_y)) ≫
          homMk (P.overEdge t_y) := by
      change _ = homotopyCategoryMap (ArrowsOver.ofSource f) (homMk (b_y.map P.functor)) ≫ _
      rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
      exact SlicePullback.homMk_overEdge_naturality P b_y
    rw [hNatB, ← Category.assoc, ← homotopyCategoryMap_comp]
  exact ⟨c₀, c₁, hc₀, hc₁, hlim₀, hlim₁, σ₀, hσ₀, σ₁, hσ₁, eId, ePull, hPointed, hJ_eq⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Direct geometric `cotensorComponentsMap` identification of `L.jMap n` for a composable
triangle `σ`:** in `X_{/z}`, let `e := triangleEdgeInSlice σ : v_h ⟶ v_g`. For any pullback
functor `P_e` along `e` and any sphere homotopy group `(t_g, b_g)` at `v_g`, `L.jMap n` is the
`triangleSliceEquiv h`-transport of `L.seq.jMap n` (`L.jMap_edge_eq n`), and under the pointed
isomorphism `ePull : (L.seq.pullObj n).obj ≅ P_e.functor(t_g)` and Cartesian projection
`P_e.overEdge t_g`, `L.seq.jMap n` equals `cotensorComponentsMap e` (HTT Lemma 6.5.1.9) in
`ho(ArrowsOver e)`. -/
theorem RelativeHomotopyTriangleSequence.exists_jMap_eq_cotensorComponentsMap
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} (L : RelativeHomotopyTriangleSequence σ) (n : ℕ)
    (P_e : SlicePullback
      (SSet.const (overcategoryVertex h) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (SSet.const (overcategoryVertex g) :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (SSet.yonedaEquiv.symm (triangleEdgeInSlice σ).edge))
    {t_g : (simplicialOvercategory (SSet.const (overcategoryVertex g) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
    (b_g : Edge (overcategoryVertex (Edge.id (overcategoryVertex g))) t_g)
    (hb_g : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsSphereHomotopyGroup n (boundaryLastVertex n) b_g) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let Xz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let e := triangleEdgeInSlice σ
    let hXz := isInfinityTopos_simplicialOvercategory hX z
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex h) : (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (overcategoryVertex g) : (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ (c₀ c₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (Equator.{u + 1} n) ⟶ Xz)
      (hc₀ : simplicialJoinInr _ _ ≫ c₀ = SSet.const (overcategoryVertex h))
      (hc₁ : simplicialJoinInr _ _ ≫ c₁ = SSet.const (overcategoryVertex g))
      (_ : IsLimitDiagram c₀) (hlim₁ : IsLimitDiagram c₁)
      (σ₀ : Edge (cotensorEvaluation c₀ hc₀ (boundaryLastVertex n)) (L.seq.domObj n).obj)
      (hσ₀ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₀.edge))
      (σ₁ : Edge (cotensorEvaluation c₁ hc₁ (boundaryLastVertex n)) t_g)
      (_ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ₁.edge))
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex h))) ≅
        HomotopyCategory.mk (P_e.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id (overcategoryVertex g)))))
      (ePull : HomotopyCategory.mk (L.seq.pullObj n).obj ≅
        HomotopyCategory.mk (P_e.functor.app (op ⦋0⦌) t_g)),
      (L.jMap n).edge.edge = ((L.seq.jMap n).edge.map (triangleSliceEquiv h)).edge ∧
      homMk (L.seq.pullObj n).point ≫ ePull.hom =
        eId.hom ≫ (mapHomotopyCategory P_e.functor).map (homMk b_g) ∧
      homotopyCategoryMap (ArrowsOver.ofSource e) (homMk (L.seq.jMap n).edge ≫ ePull.hom) ≫
          homMk (P_e.overEdge t_g) =
        cotensorComponentsMap e hXz.connectivityAmbient.isCartesianFibration hc₀ hc₁ hlim₁
          (boundaryLastVertex n) hσ₀ σ₁ hb_g.isTruncatedObject := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let hXz := isInfinityTopos_simplicialOvercategory hX z
  obtain ⟨c₀, c₁, hc₀, hc₁, hlim₀, hlim₁, σ₀, hσ₀, σ₁, hσ₁, eId, ePull, hPt, hJ⟩ :=
    L.seq.exists_jMap_eq_cotensorComponentsMap hXz (triangleEdgeInSlice σ) P_e n b_g hb_g
  exact ⟨c₀, c₁, hc₀, hc₁, hlim₀, hlim₁, σ₀, hσ₀, σ₁, hσ₁, eId, ePull, L.jMap_edge_eq n, hPt, hJ⟩

end FunctorialJIdentification

end

end

end HigherToposTheory
