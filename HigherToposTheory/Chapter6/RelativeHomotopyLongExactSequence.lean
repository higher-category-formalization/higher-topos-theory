module

public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
public import HigherToposTheory.Chapter6.RelativeHomotopyPullbackIdentification
public import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
public import HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.RelativeHomotopyInfinityToposExactness
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceTautologicalArrow
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage

/-!
# An exact sequence of relative homotopy objects in an ∞-topos (toward HTT Remark 6.5.1.5)

For any ∞-topos `X` (`IsInfinityTopos.{u, u + 1} X`) and any composable pair of morphisms
`x --f--> y --g--> z` with composite `h : Edge x z` (`σ : Edge.CompStruct f g h`), this module
constructs an exact sequence of pointed discrete objects

```
··· ⟶ f^* π_{n+1}(g) --δ_{n+1}--> π_n(f) --i_n--> π_n(g ∘ f) --j_n--> f^* π_n(g) --δ_n--> ···
```

in `pointSlice X x` and in the ordinary topos `Disc(X_{/x}) = discreteObjectsCategory (pointSlice X x)`.
It supplies the following results toward [HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678)
(printed p. 660).

1. **Term identifications with HTT 6.5.1.1 / 6.5.1.3 / 6.5.1.4:**
   - `relObj n` satisfies `IsRelativeSphereHomotopyGroup f n (boundaryLastVertex n)`.
   - `compObj n` satisfies `IsRelativeSphereHomotopyGroup h n (boundaryLastVertex n)`.
   - For every pullback functor `P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)`
     and every `(t_g, b_g)` witnessing `IsRelativeSphereHomotopyGroup g n (boundaryLastVertex n) b_g`,
     `pullObj n` is pointedly isomorphic to `P.functor(t_g)` in `ho(pointSlice X x)` and in
     `discreteObjectsCategory (pointSlice X x)`.
2. **Exactness of the three consecutive pairs in the displayed sequence:**
   both in `pointSlice X x` (`IsExactPointedPair`) and in `discreteObjectsCategory (pointSlice X x)`
   (`IsExactPointedPairInDisc`: ordinary `CategoryTheory.IsPullback` kernel and Mathlib
   `CategoryTheory.EffectiveEpi`).
3. **Degree-0 group action and orbit exactness:**
   an action `act : f^* π₁(g) × π₀(f) ⟶ π₀(f)` equipped with the canonical `GrpObj` structure on
   `f^* π₁(g)`, satisfying the unit law, `δ₁`-compatibility, `i₀`-invariance, and the exact
   group multiplication / associativity law (`PointedDegreeZeroGroupAction` and
   `PointedDegreeZeroGroupActionInDisc`), such that
   `⟨prF, act⟩ : f^* π₁(g) × π₀(f) ⟶ π₀(f) ×_{π₀(g ∘ f)} π₀(f)` is an effective epimorphism in
   `pointSlice X x` (`IsEffectiveEpimorphism`) and in `discreteObjectsCategory (pointSlice X x)`
   (`CategoryTheory.EffectiveEpi`).
4. **Exact `σ`-realized morphism characterization:**
   exposes the underlying slice realization `sliceSeq : RelativeHomotopySeq (triangleEdgeInSlice σ)`
   together with explicit object and edge equations identifying `relObj`, `compObj`, `pullObj`,
   `iMap`, `jMap`, and `δMap` with the canonical `Φ_h`-transport of `sliceSeq`.

The accompanying `RelativeHomotopyTriangleMaps` module compares the slice-level maps with
the forgetful, cotensor-component, and hemispherical maps for the supplied triangle.

## Method

Working in the slice ∞-topos `X_{/z}` (`isInfinityTopos_simplicialOvercategory hX z`), the
composite triangle `σ : Edge.CompStruct f g h` defines a morphism
`e := triangleEdgeInSlice σ : Edge (overcategoryVertex h) (overcategoryVertex g)`.
The results of `RelativeHomotopySequenceConstruction`, `RelativeHomotopyPullbackIdentification`,
`RelativeHomotopyInfinityToposExactness`, and `RelativeHomotopyDegreeZeroAction` give an
exact sequence and degree-zero operation for `e` in `(X_{/z})_{/h}`, which we transport along the
categorical equivalence `Φ_h := sliceMapOfEq π_z (overcategoryVertex h) _ : (X_{/z})_{/h} ⟶ X_{/x}`
and transfer to `discreteObjectsCategory (pointSlice X x)`.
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

/-! ### Section 1: Basepoint and equivalence transport helpers -/

section TransportHelpers

/-- Transport a `PointedVertex` along an equality of basepoints. -/
private def pointedVertexOfEq {E : SSet.{u}} {t t' : E _⦋0⦌} (ht : t = t')
    (V : PointedVertex E t) : PointedVertex E t' where
  obj := V.obj
  point := V.point.ofEq ht rfl

/-- Transport a `PointedMorphism` along an equality of basepoints. -/
private def pointedMorphismOfEq {E : SSet.{u}} [E.Quasicategory] {t t' : E _⦋0⦌} (ht : t = t')
    {U V : PointedVertex E t} (m : PointedMorphism U V) :
    PointedMorphism (pointedVertexOfEq ht U) (pointedVertexOfEq ht V) where
  edge := m.edge
  pointed := by subst ht; exact m.pointed

/-- Transport `IsExactPointedPair` along an equality of basepoints. -/
private theorem isExactPointedPair_ofEq {E : SSet.{u}} [E.Quasicategory] {t t' : E _⦋0⦌}
    (ht : t = t') {A B C : PointedVertex E t}
    {α : PointedMorphism A B} {β : PointedMorphism B C}
    (h : IsExactPointedPair α β) :
    IsExactPointedPair (pointedMorphismOfEq ht α) (pointedMorphismOfEq ht β) := by
  subst ht; exact h

/-- Transport `PointedDegreeZeroAction` along an equality of basepoints. -/
private def pointedDegreeZeroActionOfEq {E : SSet.{u}} [E.Quasicategory] {t t' : E _⦋0⦌}
    (ht : t = t') {G F D : PointedVertex E t}
    {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
    (A : PointedDegreeZeroAction δ₁ i₀) :
    PointedDegreeZeroAction (pointedMorphismOfEq ht δ₁) (pointedMorphismOfEq ht i₀) := by
  subst ht; exact A

/-- Transport `PointedDegreeZeroGroupAction` along an equality of basepoints. -/
private def pointedDegreeZeroGroupActionOfEq {E : SSet.{u}} [E.Quasicategory]
    [CartesianMonoidalCategory E.HomotopyCategory] {t t' : E _⦋0⦌}
    (ht : t = t') {G F D : PointedVertex E t}
    {δ₁ : PointedMorphism G F} {i₀ : PointedMorphism F D}
    (A : PointedDegreeZeroGroupAction δ₁ i₀) :
    PointedDegreeZeroGroupAction (pointedMorphismOfEq ht δ₁) (pointedMorphismOfEq ht i₀) := by
  subst ht; exact A

/-- A categorical equivalence between ∞-topoi preserves `IsEffectiveEpimorphism`. -/
private theorem isEffectiveEpimorphism_map_of_isCategoricalEquivalence
    {E E' : SSet.{u + 1}} [E.Quasicategory] [E'.Quasicategory]
    (hE : IsInfinityTopos.{u, u + 1} E) (hE' : IsInfinityTopos.{u, u + 1} E')
    {Φ : E ⟶ E'} (hΦ : categoricalEquivalences Φ)
    {a b : E _⦋0⦌} {e : Edge a b} (he : IsEffectiveEpimorphism e) :
    IsEffectiveEpimorphism (e.map Φ) := by
  let P := mapHomotopyCategory Φ
  have hEqΦ := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ
  let : P.IsEquivalence := hEqΦ.isEquivalence_mapHomotopyCategory
  rw [hE'.connectivityAmbient.isEffectiveEpimorphism_iff_injective]
  intro T' hT' φ ψ hEq
  dsimp only at hEq
  obtain ⟨z, ⟨eT⟩⟩ := Functor.EssSurj.mem_essImage (F := P) (HomotopyCategory.mk T')
  induction z using SSet.HomotopyCategory.rec with
  | mk T =>
    change HomotopyCategory.mk (Φ.app (op ⦋0⦌) T) ≅ HomotopyCategory.mk T' at eT
    have hT : IsTruncatedObject 0 T :=
      (isTruncatedObject_iff_of_categoricalEquivalence hΦ T).1
        ((isTruncatedObject_iff_of_iso eT 0).2 hT')
    have hEq' : homMk (e.map Φ) ≫ (φ ≫ eT.inv) = homMk (e.map Φ) ≫ (ψ ≫ eT.inv) := by
      rw [← Category.assoc, ← Category.assoc, hEq]
    obtain ⟨φ₀, hφ₀⟩ := P.map_surjective
      (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk T) (φ ≫ eT.inv)
    obtain ⟨ψ₀, hψ₀⟩ := P.map_surjective
      (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk T) (ψ ≫ eT.inv)
    have hEq0 : homMk e ≫ φ₀ = homMk e ≫ ψ₀ := by
      apply P.map_injective
      rw [P.map_comp, P.map_comp, hφ₀, hψ₀]
      exact hEq'
    have h0 : φ₀ = ψ₀ :=
      (hE.connectivityAmbient.isEffectiveEpimorphism_iff_injective e).1 he T hT hEq0
    exact (cancel_mono eT.inv).1 (hφ₀.symm.trans ((congrArg P.map h0).trans hψ₀))

/-- A categorical equivalence between ∞-topoi preserves `IsExactPointedPair`. -/
private theorem isExactPointedPair_map_of_isCategoricalEquivalence
    {E E' : SSet.{u + 1}} [E.Quasicategory] [E'.Quasicategory]
    (hE : IsInfinityTopos.{u, u + 1} E) (hE' : IsInfinityTopos.{u, u + 1} E')
    {Φ : E ⟶ E'} (hΦ : categoricalEquivalences Φ)
    {t : E _⦋0⦌} {A B C : PointedVertex E t}
    {α : PointedMorphism A B} {β : PointedMorphism B C}
    (h : IsExactPointedPair α β) :
    IsExactPointedPair (α.map Φ) (β.map Φ) := by
  have hEqΦ := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ
  obtain ⟨K, αBar, hFac, hEpi⟩ := h
  refine ⟨K.map (fun c hc ↦ (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hEqΦ c).2 hc),
    αBar.map Φ, ?_, isEffectiveEpimorphism_map_of_isCategoricalEquivalence hE hE' hΦ hEpi⟩
  have h1 := congrArg (mapHomotopyCategory Φ).map hFac
  rwa [Functor.map_comp] at h1

/-- Projection compatibility for `sliceMapOfEq`. -/
private theorem sliceMapOfEq_projection {E C : SSet.{u}} (F : E ⟶ C) (v : E _⦋0⦌)
    {x : C _⦋0⦌} (hv : F.app (op ⦋0⦌) v = x) :
    sliceMapOfEq F v hv ≫ simplicialOvercategoryProjection (SSet.const x) =
      simplicialOvercategoryProjection (SSet.const v) ≫ F := by
  subst hv
  rw [sliceMapOfEq_rfl]
  exact pointSliceMap_projection F v

/-- Tautological-arrow compatibility for `sliceMapOfEq`. -/
private theorem sliceMapOfEq_overcategoryArrow {E C : SSet.{u}} (F : E ⟶ C) (v : E _⦋0⦌)
    {x : C _⦋0⦌} (hv : F.app (op ⦋0⦌) v = x) :
    sliceMapOfEq F v hv ≫ overcategoryArrow (SSet.const x) =
      overcategoryArrow (SSet.const v) ≫ (ihom (Δ[1] : SSet.{u})).map F := by
  subst hv
  rw [sliceMapOfEq_rfl]
  exact SliceClassification.pointSliceMap_overcategoryArrow (U := v) F

end TransportHelpers

/-! ### Section 2: Term identifications across the slice equivalence `(X_{/z})_{/h} ≃ X_{/x}` -/

section TermIdentifications

/-- Transport `IsRelativeCotensorComponents` along a right fibration `πz : Xz ⟶ X`. -/
private theorem isRelativeCotensorComponents_of_rightFibration
    {Xz X : SSet.{u + 1}} [Xz.Quasicategory] [X.Quasicategory]
    (hXz : IsInfinityTopos.{u, u + 1} Xz)
    {πz : Xz ⟶ X} (hπz : IsRightFibration πz)
    {v_g : Xz _⦋0⦌} {y : X _⦋0⦌} (hv_g : πz.app (op ⦋0⦌) v_g = y)
    {v : (simplicialOvercategory (SSet.const v_g : (Δ[0] : SSet.{u + 1}) ⟶ Xz)) _⦋0⦌}
    {w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (hvw : (sliceMapOfEq πz v_g hv_g).app (op ⦋0⦌) v = w)
    {v_h : Xz _⦋0⦌}
    (hv : (simplicialOvercategoryProjection (SSet.const v_g : (Δ[0] : SSet.{u + 1}) ⟶ Xz)).app
        (op ⦋0⦌) v = v_h)
    {x : X _⦋0⦌}
    (hw : (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).app
        (op ⦋0⦌) w = x)
    (hv_h : πz.app (op ⦋0⦌) v_h = x)
    (n : ℕ)
    {t : (simplicialOvercategory (SSet.const v_h : (Δ[0] : SSet.{u + 1}) ⟶ Xz)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id v_h)) t}
    (hb : IsRelativeCotensorComponents
        (simplicialOvercategoryProjection (SSet.const v_g : (Δ[0] : SSet.{u + 1}) ⟶ Xz))
        hv (boundaryLastVertex n) b) :
    IsRelativeCotensorComponents
      (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))
      hw (boundaryLastVertex n)
      ((b.map (sliceMapOfEq πz v_h hv_h)).ofEq (sliceMapOfEq_id _ _ _) rfl) := by
  subst hv_g hvw hv hv_h
  let : (simplicialOvercategory (SSet.const v_g : (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (πz.app (op ⦋0⦌) v_g) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const
      ((simplicialOvercategoryProjection (SSet.const v_g)).app (op ⦋0⦌) v) :
    (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const
      (πz.app (op ⦋0⦌) ((simplicialOvercategoryProjection (SSet.const v_g)).app (op ⦋0⦌) v)) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let Φ_g := sliceMapOfEq πz v_g rfl
  have hΦg : categoricalEquivalences Φ_g := categoricalEquivalences_sliceMapOfEq hπz v_g rfl
  have hEqΦg := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ_g).2 hΦg
  let πvg := simplicialOvercategoryProjection (SSet.const v_g : (Δ[0] : SSet.{u + 1}) ⟶ Xz)
  let πy := simplicialOvercategoryProjection (SSet.const (πz.app (op ⦋0⦌) v_g) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hΦg_proj : Φ_g ≫ πy = πvg ≫ πz := sliceMapOfEq_projection πz v_g rfl
  obtain ⟨q, hq, hlim⟩ := hXz.connectivityAmbient.exists_isLimitDiagram_overcategory v_g
    (∂Δ[n + 1] : SSet.{u + 1}) (SSet.const v)
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
  have hlim' : IsLimitDiagram (q ≫ Φ_g) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hEqΦg q).2 hlim
  have hc : IsConstantConeMorphism (πz.app (op ⦋0⦌) (πvg.app (op ⦋0⦌) v))
      ((q ≫ Φ_g) ≫ πy) ((κ ≫ Φ_g) ≫ πy) := by
    rw [Category.assoc, Category.assoc, hΦg_proj, ← Category.assoc, ← Category.assoc]
    exact (hκ.comp πvg).comp πz
  have hΦ_eq : sliceMapOfEq πz (πvg.app (op ⦋0⦌) v) rfl =
      pointSliceMap πz (πvg.app (op ⦋0⦌) v) := sliceMapOfEq_rfl _ _
  refine (isRelativeCotensorComponents_iff (isRightFibration_simplicialOvercategoryProjection _)
    hw (boundaryLastVertex n) _ (hκ.comp Φ_g) hlim' hc).2 ?_
  have hb0 := (isRelativeCotensorComponents_iff
    (isRightFibration_simplicialOvercategoryProjection _) rfl (boundaryLastVertex n) b
    hκ hlim (hκ.comp πvg)).1 hb
  have hMap : IsPointedZeroTruncation
      (((hκ.comp πvg).constantPoint (boundaryLastVertex n)).map (sliceMapOfEq πz _ rfl))
      (b.map (sliceMapOfEq πz _ rfl)) :=
    (isPointedZeroTruncation_map_iff
      (categoricalEquivalences_sliceMapOfEq hπz _ rfl) _ _).2 hb0
  refine hMap.of_edge_eq ?_ rfl
  have hE1 : (((hκ.comp πvg).constantPoint (boundaryLastVertex n)).map
      (sliceMapOfEq πz _ rfl)).edge =
      (((hκ.comp πvg).constantPoint (boundaryLastVertex n)).map (pointSliceMap πz _)).edge := by
    rw [hΦ_eq]
  refine hE1.trans (((hκ.comp πvg).comp_constantPoint_edge πz (boundaryLastVertex n)).symm.trans
    (IsConstantConeMorphism.constantPoint_edge_eq _ _ _ _ ?_))
  rw [Category.assoc, Category.assoc, hΦg_proj]

/-- Action of `sliceMapOfEq` on `overcategoryVertex`, allowing an equality on the source vertex. -/
private theorem sliceMapOfEq_overcategoryVertex' {E C : SSet.{u}} (F : E ⟶ C) {a v : E _⦋0⦌}
    {x y : C _⦋0⦌} (ha : F.app (op ⦋0⦌) a = x) (hv : F.app (op ⦋0⦌) v = y)
    {e : Edge a v} {e' : Edge x y} (he : (e.map F).edge = e'.edge) :
    (sliceMapOfEq F v hv).app (op ⦋0⦌) (overcategoryVertex e) = overcategoryVertex e' := by
  subst ha hv
  rw [sliceMapOfEq_rfl, pointSliceMap_overcategoryVertex, Edge.ext he]

/-- **Term 1 identification (`π_n(f)`):** transporting `IsRelativeSphereHomotopyGroup (triangleEdgeInSlice σ)`
along `Φ_h : (X_{/z})_{/h} ⟶ X_{/x}` yields `IsRelativeSphereHomotopyGroup f`. -/
private theorem isRelativeSphereHomotopyGroup_of_triangleEdgeInSlice
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (n : ℕ)
    {t : (simplicialOvercategory (SSet.const (overcategoryVertex h) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (overcategoryVertex h))) t}
    (hb : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsRelativeSphereHomotopyGroup (triangleEdgeInSlice σ) n (boundaryLastVertex n) b) :
    let Φ_h := sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h)
    IsRelativeSphereHomotopyGroup f n (boundaryLastVertex n)
      ((b.map Φ_h).ofEq (sliceMapOfEq_id _ _ _) rfl) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hv_h := simplicialOvercategoryProjection_overcategoryVertex h
  have hv_g := simplicialOvercategoryProjection_overcategoryVertex g
  have he_proj : ((triangleEdgeInSlice σ).map
      (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))).edge = f.edge :=
    SSet.yonedaEquiv.symm.injective (triangleEdgeInSlice_projection σ)
  have hΦg_e : (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (overcategoryVertex g) hv_g).app (op ⦋0⦌) (overcategoryVertex (triangleEdgeInSlice σ)) =
      overcategoryVertex f :=
    sliceMapOfEq_overcategoryVertex' _ hv_h hv_g he_proj
  exact isRelativeCotensorComponents_of_rightFibration
    (isInfinityTopos_simplicialOvercategory hX z)
    (isRightFibration_simplicialOvercategoryProjection _)
    hv_g hΦg_e (simplicialOvercategoryProjection_overcategoryVertex (triangleEdgeInSlice σ))
    (simplicialOvercategoryProjection_overcategoryVertex f) hv_h n hb

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- **Term 3 comparison (`Φ_h ∘ P_e.functor ≅ P.functor ∘ Φ_g`):**
for a composable pair `σ : Edge.CompStruct f g h`, any pullback functor `P_e` along
`e = triangleEdgeInSlice σ` in `X_{/z}` and any pullback functor `P` along `f` in `X`,
every morphism `B_g : id_{v_g} ⟶ T_g` in `(X_{/z})_{/v_g}` induces a pointed isomorphism
`Φ_h(P_e(T_g)) ≅ P(Φ_g(T_g))` in `ho(pointSlice X x)`. -/
private theorem exists_iso_slicePullback_triangleEdgeInSlice
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    (P_e : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      SlicePullback (SSet.const (overcategoryVertex h)) (SSet.const (overcategoryVertex g))
        (SSet.yonedaEquiv.symm (triangleEdgeInSlice σ).edge))
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    {T_g : (simplicialOvercategory (SSet.const (overcategoryVertex g) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌}
    (B_g : Edge (overcategoryVertex (Edge.id (overcategoryVertex g))) T_g) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let πz := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let Φ_h := sliceMapOfEq πz (overcategoryVertex h)
      (simplicialOvercategoryProjection_overcategoryVertex h)
    let Φ_g := sliceMapOfEq πz (overcategoryVertex g)
      (simplicialOvercategoryProjection_overcategoryVertex g)
    ∃ (e0 : HomotopyCategory.mk ((P_e.functor ≫ Φ_h).app (op ⦋0⦌)
          (overcategoryVertex (Edge.id (overcategoryVertex g)))) ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))))
      (e1 : HomotopyCategory.mk ((P_e.functor ≫ Φ_h).app (op ⦋0⦌) T_g) ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (Φ_g.app (op ⦋0⦌) T_g))),
      homMk (B_g.map (P_e.functor ≫ Φ_h)) ≫ e1.hom =
        e0.hom ≫ (mapHomotopyCategory P.functor).map
          (homMk ((B_g.map Φ_g).ofEq (sliceMapOfEq_id _ _ _) rfl)) := by
  let Xz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Xz.Quasicategory := quasicategory_simplicialOvercategory _
  let πz := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let v_h : Xz _⦋0⦌ := overcategoryVertex h
  let v_g : Xz _⦋0⦌ := overcategoryVertex g
  let e : Edge v_h v_g := triangleEdgeInSlice σ
  have hv_h : πz.app (op ⦋0⦌) v_h = x := simplicialOvercategoryProjection_overcategoryVertex h
  have hv_g : πz.app (op ⦋0⦌) v_g = y := simplicialOvercategoryProjection_overcategoryVertex g
  let Φ_h := sliceMapOfEq πz v_h hv_h
  let Φ_g := sliceMapOfEq πz v_g hv_g
  let K := simplicialOvercategory (SSet.const v_g : (Δ[0] : SSet.{u + 1}) ⟶ Xz)
  let fMap : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm f.edge
  have hf_ep0 : edgeEndpointPoint fMap 0 = SSet.const x := by
    dsimp only [fMap]
    rw [edgeEndpointPoint_zero, f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have he_map : SSet.yonedaEquiv.symm e.edge ≫ πz = fMap := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact triangleEdgeInSlice_projection σ
  -- Define the two families `H, H' : K ⊗ Δ[1] ⟶ Fun(Δ¹, X)` over `fMap`.
  let H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    P_e.square ≫ (ihom (Δ[1] : SSet.{u + 1})).map πz
  let H' : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (Φ_g ▷ (Δ[1] : SSet.{u + 1})) ≫ P.square
  have hOver : H ≫ arrowEndpoint X 1 = snd K Δ[1] ≫ fMap := by
    dsimp only [H]
    rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc, P_e.square_target,
      Category.assoc, he_map]
  have hOver' : H' ≫ arrowEndpoint X 1 = snd K Δ[1] ≫ fMap := by
    dsimp only [H']
    rw [Category.assoc, P.square_target, whiskerRight_snd_assoc]
  have hTarget : IntervalCorrespondence.intervalFace K 1 ≫ H =
      IntervalCorrespondence.intervalFace K 1 ≫ H' := by
    have hWhisker : IntervalCorrespondence.intervalFace K 1 ≫ (Φ_g ▷ (Δ[1] : SSet.{u + 1})) =
        Φ_g ≫ IntervalCorrespondence.intervalFace _ 1 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    dsimp only [H, H']
    rw [← Category.assoc, ← Category.assoc, hWhisker, Category.assoc]
    change (SSet.ι₁ ≫ P_e.square) ≫ (ihom (Δ[1] : SSet.{u + 1})).map πz =
      Φ_g ≫ SSet.ι₁ ≫ P.square
    rw [P_e.square_one, P.square_one, sliceMapOfEq_overcategoryArrow πz v_g hv_g]
  have hCart' : ∀ w : K _⦋0⦌,
      IsCartesianEdge (arrowEndpoint X 1) (IntervalCorrespondence.intervalEdge w ≫ H') := fun w ↦ by
    have hE : IntervalCorrespondence.intervalEdge w ≫ (Φ_g ▷ (Δ[1] : SSet.{u + 1})) =
        IntervalCorrespondence.intervalEdge (Φ_g.app (op ⦋0⦌) w) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]; rfl
    dsimp only [H']
    rw [← Category.assoc, hE]
    exact P.isCartesianEdge_square (Φ_g.app (op ⦋0⦌) w)
  have hCartH : ∀ w : K _⦋0⦌,
      IsCartesianEdge (arrowEndpoint X 1) (IntervalCorrespondence.intervalEdge w ≫ H) := fun w ↦ by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    dsimp only [H]
    rw [← Category.assoc, uncurry_natural_right]
    change IsPullbackSquare (P_e.objectSquare w ≫ πz)
    exact (isPullbackSquare_comp_iff_of_isRightFibration
      (isRightFibration_simplicialOvercategoryProjection _) (P_e.objectSquare w)).2
      (P_e.isPullbackSquare_objectSquare w)
  -- Apply `exists_fiberPullbackComparison` to get a natural equivalence cylinder `T` in the fiber!
  obtain ⟨_, T, _, _, _, _, hT0, hT1, hTIso⟩ :=
    exists_fiberPullbackComparison hX.connectivityAmbient.isCartesianFibration fMap H H'
      hOver hOver' hTarget hCart'
  let F := pullback (arrowEndpoint X 1) (edgeEndpointPoint fMap 0)
  let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
  let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  let J : simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ F :=
    overcategoryToFixedTargetArrowFiber (SSet.const x) ≫
      eqToHom (congrArg (fun p : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ pullback (arrowEndpoint X 1) p) hf_ep0.symm)
  have hJFst : J ≫ pullback.fst (arrowEndpoint X 1) (edgeEndpointPoint fMap 0) =
      overcategoryArrow (SSet.const x) := by
    dsimp only [J]
    rw [Category.assoc]
    have hEq : ∀ {p q : (Δ[0] : SSet.{u + 1}) ⟶ X} (hpq : p = q),
        eqToHom (congrArg (fun r : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ pullback (arrowEndpoint X 1) r) hpq) ≫
          pullback.fst (arrowEndpoint X 1) q =
          pullback.fst (arrowEndpoint X 1) p := by
      rintro p _ rfl; simp
    rw [hEq hf_ep0.symm]
  have hT0' : SSet.ι₀ ≫ T = P_e.functor ≫ Φ_h ≫ J := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, hJFst, ← Category.assoc,
        sliceMapOfEq_overcategoryArrow πz v_h hv_h, ← Category.assoc, ← P_e.square_zero]
      exact hT0
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hT1' : SSet.ι₁ ≫ T = Φ_g ≫ P.functor ≫ J := by
    have hWhisker0 : IntervalCorrespondence.intervalFace K 0 ≫ (Φ_g ▷ (Δ[1] : SSet.{u + 1})) =
        Φ_g ≫ IntervalCorrespondence.intervalFace _ 0 := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, hJFst, ← Category.assoc, ← P.square_zero]
      change (IntervalCorrespondence.intervalFace K 1 ≫ T) ≫ _ = _
      rw [hT1]
      dsimp only [H']
      rw [← Category.assoc, hWhisker0, Category.assoc]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  -- Naturality square of `T` on the edge `B_g` in `K`!
  have hNat := RelativeHomotopyBoundary.cylinder_naturality_square T hT0' hT1' B_g
  have hIso0 : IsIso (homMk (RelativeHomotopyBoundary.cylinderCompEdge T hT0' hT1'
      (overcategoryVertex (Edge.id v_g)))) := by
    have hEdge : (RelativeHomotopyBoundary.cylinderCompEdge T hT0' hT1'
        (overcategoryVertex (Edge.id v_g))).edge =
        (Edge.mk' (SSet.yonedaEquiv
          (IntervalCorrespondence.intervalEdge (overcategoryVertex (Edge.id v_g)) ≫ T))).edge := rfl
    exact isIso_homMk_of_edge_eq _ _ hEdge.symm ((hTIso _).2 (hCartH _))
  have hIso1 : IsIso (homMk (RelativeHomotopyBoundary.cylinderCompEdge T hT0' hT1' T_g)) := by
    have hEdge : (RelativeHomotopyBoundary.cylinderCompEdge T hT0' hT1' T_g).edge =
        (Edge.mk' (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge T_g ≫ T))).edge := rfl
    exact isIso_homMk_of_edge_eq _ _ hEdge.symm ((hTIso _).2 (hCartH _))
  -- Reflect the commutative square of isomorphisms back along the categorical equivalence `J`!
  have hJCat : categoricalEquivalences J := by
    dsimp only [J]
    have h2 : ∀ {p q : (Δ[0] : SSet.{u + 1}) ⟶ X} (hpq : p = q),
        categoricalEquivalences (overcategoryToFixedTargetArrowFiber p ≫
          eqToHom (congrArg (fun r : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ pullback (arrowEndpoint X 1) r) hpq)) := by
      rintro p _ rfl
      rw [eqToHom_refl, Category.comp_id]
      exact categoricalEquivalences_overcategoryToFixedTargetArrowFiber p
    exact h2 hf_ep0.symm
  have hJEq := (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences J).2 hJCat
  let MJ := mapHomotopyCategory J
  let : MJ.IsEquivalence := hJEq.isEquivalence_mapHomotopyCategory
  obtain ⟨e0Hom, he0Hom⟩ := MJ.map_surjective
    (X := HomotopyCategory.mk ((P_e.functor ≫ Φ_h).app (op ⦋0⦌) (overcategoryVertex (Edge.id v_g))))
    (Y := HomotopyCategory.mk ((Φ_g ≫ P.functor).app (op ⦋0⦌) (overcategoryVertex (Edge.id v_g))))
    (homMk (RelativeHomotopyBoundary.cylinderCompEdge T hT0' hT1' (overcategoryVertex (Edge.id v_g))))
  obtain ⟨e1Hom, he1Hom⟩ := MJ.map_surjective
    (X := HomotopyCategory.mk ((P_e.functor ≫ Φ_h).app (op ⦋0⦌) T_g))
    (Y := HomotopyCategory.mk ((Φ_g ≫ P.functor).app (op ⦋0⦌) T_g))
    (homMk (RelativeHomotopyBoundary.cylinderCompEdge T hT0' hT1' T_g))
  have : IsIso (MJ.map e0Hom) := he0Hom.symm ▸ hIso0
  have : IsIso (MJ.map e1Hom) := he1Hom.symm ▸ hIso1
  have : IsIso e0Hom := isIso_of_reflects_iso e0Hom MJ
  have : IsIso e1Hom := isIso_of_reflects_iso e1Hom MJ
  have hComm : homMk (B_g.map (P_e.functor ≫ Φ_h)) ≫ e1Hom =
      e0Hom ≫ homMk (B_g.map (Φ_g ≫ P.functor)) := by
    apply MJ.map_injective
    rw [MJ.map_comp, MJ.map_comp, he0Hom, he1Hom]
    exact hNat
  have hIdY : (Φ_g ≫ P.functor).app (op ⦋0⦌) (overcategoryVertex (Edge.id v_g)) =
      P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y)) :=
    congrArg (P.functor.app (op ⦋0⦌)) (sliceMapOfEq_id πz v_g hv_g)
  refine ⟨asIso e0Hom ≪≫ eqToIso (congrArg HomotopyCategory.mk hIdY), asIso e1Hom, ?_⟩
  dsimp only [Iso.trans_hom, asIso_hom, eqToIso.hom]
  rw [hComm, Category.assoc]
  congr 1
  change homMk ((B_g.map Φ_g).map P.functor) =
    eqToHom (congrArg HomotopyCategory.mk hIdY) ≫
      homMk (((B_g.map Φ_g).ofEq (sliceMapOfEq_id πz v_g hv_g) rfl).map P.functor)
  have hKey : ∀ {a b c : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (hab : a = b) (p : Edge a c),
      homMk (p.map P.functor) =
        eqToHom (congrArg HomotopyCategory.mk (congrArg (P.functor.app (op ⦋0⦌)) hab)) ≫
          homMk ((p.ofEq hab rfl).map P.functor) := by
    rintro a _ c rfl p; simp only [eqToHom_refl, Category.id_comp]; rfl
  exact hKey (sliceMapOfEq_id πz v_g hv_g) (B_g.map Φ_g)

end TermIdentifications

/-! ### Section 3: The exact sequence and its existence theorem -/

section MainTheorem

/-- An exact sequence of relative homotopy objects for a composable pair of morphisms
`x --f--> y --g--> z` with composite `h` (`σ : Edge.CompStruct f g h`) in an ∞-topos `X`.
This records part of HTT Remark 6.5.1.5 (printed p. 660).

```
··· ⟶ f^* π_{n+1}(g) --δ_{n+1}--> π_n(f) --i_n--> π_n(g ∘ f) --j_n--> f^* π_n(g) --δ_n--> ···
```

recording:
- pointed `0`-truncated objects `relObj n` (`π_n(f)`), `compObj n` (`π_n(g ∘ f)`), and
  `pullObj n` (`f^* π_n(g)`) in `pointSlice X x` (hence in `Disc(X_{/x})`),
- full identifications with HTT 6.5.1.1 / 6.5.1.3 / 6.5.1.4,
- exactness of the displayed consecutive pairs in both `pointSlice X x` and the
  ordinary topos `discreteObjectsCategory (pointSlice X x)`,
- the pointed operation `f^* π₁(g) × π₀(f) ⟶ π₀(f)` and orbit exactness in both
  `pointSlice X x` and `discreteObjectsCategory (pointSlice X x)`.

The record retains the exact pointed maps between the identified terms. Their identification
with the specific maps of the original triangle and the multiplication law for the operation
remain open. -/
structure RelativeHomotopyLongExactSequence {X : SSet.{u + 1}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) where
  /-- `π_n(f)` as a pointed object of `pointSlice X x`. -/
  relObj (n : ℕ) : PointedVertex
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (overcategoryVertex (Edge.id x))
  /-- `π_n(g ∘ f) = π_n(h)` as a pointed object of `pointSlice X x`. -/
  compObj (n : ℕ) : PointedVertex
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (overcategoryVertex (Edge.id x))
  /-- `f^* π_n(g)` as a pointed object of `pointSlice X x`. -/
  pullObj (n : ℕ) : PointedVertex
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (overcategoryVertex (Edge.id x))
  /-- The pointed map from `π_n(f)` to `π_n(g ∘ f)` in this exact sequence. -/
  iMap (n : ℕ) : PointedMorphism (relObj n) (compObj n)
  /-- The pointed map from `π_n(g ∘ f)` to `f^* π_n(g)` in this exact sequence. -/
  jMap (n : ℕ) : PointedMorphism (compObj n) (pullObj n)
  /-- The pointed connecting map from `f^* π_{n+1}(g)` to `π_n(f)` in this exact sequence. -/
  δMap (n : ℕ) : PointedMorphism (pullObj (n + 1)) (relObj n)
  /-- `π_n(f)` is `0`-truncated (discrete) in `pointSlice X x`. -/
  isTruncatedObject_rel (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 (relObj n).obj
  /-- `π_n(g ∘ f)` is `0`-truncated (discrete) in `pointSlice X x`. -/
  isTruncatedObject_comp (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 (compObj n).obj
  /-- `f^* π_n(g)` is `0`-truncated (discrete) in `pointSlice X x`. -/
  isTruncatedObject_pull (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 (pullObj n).obj
  /-- Identification 1: `relObj n` is `π_n(f)` in the sense of HTT 6.5.1.1 / 6.5.1.3. -/
  isRelativeSphereHomotopyGroup_rel (n : ℕ) :
    IsRelativeSphereHomotopyGroup f n (boundaryLastVertex n) (relObj n).point
  /-- Identification 2: `compObj n` is `π_n(h) = π_n(g ∘ f)` in the sense of HTT 6.5.1.1 / 6.5.1.3. -/
  isRelativeSphereHomotopyGroup_comp (n : ℕ) :
    IsRelativeSphereHomotopyGroup h n (boundaryLastVertex n) (compObj n).point
  /-- Identification 3: `pullObj n` is pointedly isomorphic to `f^* π_n(g)` for every pullback
  functor `P` along `f` and every representative `(t_g, b_g)` of `π_n(g)`. -/
  exists_iso_pullObj
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)) (n : ℕ)
    {t_g : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (b_g : Edge (overcategoryVertex (Edge.id y)) t_g)
    (hb_g : IsRelativeSphereHomotopyGroup g n (boundaryLastVertex n) b_g) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))))
      (e : HomotopyCategory.mk (pullObj n).obj ≅
        HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t_g)),
      homMk (pullObj n).point ≫ e.hom =
        eId.hom ≫ (mapHomotopyCategory P.functor).map (homMk b_g)
  /-- Exactness at `π_n(g ∘ f)` in `pointSlice X x` for every `n : ℕ`. -/
  exact_ij (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsExactPointedPair (iMap n) (jMap n)
  /-- Exactness at `π_n(f)` in `pointSlice X x` for every `n : ℕ`. -/
  exact_δi (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsExactPointedPair (δMap n) (iMap n)
  /-- Exactness at `f^* π_{n+1}(g)` in `pointSlice X x` for every `n : ℕ`. -/
  exact_jδ (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsExactPointedPair (jMap (n + 1)) (δMap n)
  /-- Exactness at `π_n(g ∘ f)` in the ordinary topos `Disc(X_{/x})` for every `n : ℕ`. -/
  exact_ij_disc (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsExactPointedPairInDisc (iMap n) (jMap n)
      (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
      (isTruncatedObject_rel n) (isTruncatedObject_comp n) (isTruncatedObject_pull n)
  /-- Exactness at `π_n(f)` in the ordinary topos `Disc(X_{/x})` for every `n : ℕ`. -/
  exact_δi_disc (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsExactPointedPairInDisc (δMap n) (iMap n)
      (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
      (isTruncatedObject_pull (n + 1)) (isTruncatedObject_rel n) (isTruncatedObject_comp n)
  /-- Exactness at `f^* π_{n+1}(g)` in the ordinary topos `Disc(X_{/x})` for every `n : ℕ`. -/
  exact_jδ_disc (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsExactPointedPairInDisc (jMap (n + 1)) (δMap n)
      (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
      (isTruncatedObject_comp (n + 1)) (isTruncatedObject_pull (n + 1)) (isTruncatedObject_rel n)
  /-- Pointed degree-zero operation and orbit exactness in `pointSlice X x`. -/
  degreeZeroAction :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    PointedDegreeZeroAction (δMap 0) (iMap 0)
  /-- Pointed degree-zero operation and orbit exactness in the ordinary topos
  `Disc(X_{/x})`. -/
  degreeZeroActionInDisc :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    PointedDegreeZeroActionInDisc (δMap 0) (iMap 0)
      (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
      (isTruncatedObject_pull 1) (isTruncatedObject_rel 0) (isTruncatedObject_comp 0)
  /-- Underlying `σ`-realized relative homotopy sequence `RelativeHomotopySeq (triangleEdgeInSlice σ)`
  in `X_{/z}`, tying `iMap`, `jMap`, and `δMap` to the canonical hemisphere-inclusion and
  boundary-restriction morphisms of `σ`. -/
  sliceSeq :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    RelativeHomotopySeq (triangleEdgeInSlice σ)
  /-- Exact object realization of `relObj n` as the `Φ_h`-transport of `sliceSeq.relObj n`. -/
  relObj_obj_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (relObj n).obj =
      (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h)).app
        (op ⦋0⦌) (sliceSeq.relObj n).obj
  /-- Exact basepoint-edge realization of `relObj n` as the `Φ_h`-transport of `sliceSeq.relObj n`. -/
  relObj_point_edge_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (relObj n).point.edge =
      ((sliceSeq.relObj n).point.map
        (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h))).edge
  /-- Exact object realization of `compObj n` as the `Φ_h`-transport of `sliceSeq.domObj n`. -/
  compObj_obj_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (compObj n).obj =
      (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h)).app
        (op ⦋0⦌) (sliceSeq.domObj n).obj
  /-- Exact basepoint-edge realization of `compObj n` as the `Φ_h`-transport of `sliceSeq.domObj n`. -/
  compObj_point_edge_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (compObj n).point.edge =
      ((sliceSeq.domObj n).point.map
        (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h))).edge
  /-- Exact object realization of `pullObj n` as the `Φ_h`-transport of `sliceSeq.pullObj n`. -/
  pullObj_obj_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (pullObj n).obj =
      (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h)).app
        (op ⦋0⦌) (sliceSeq.pullObj n).obj
  /-- Exact basepoint-edge realization of `pullObj n` as the `Φ_h`-transport of `sliceSeq.pullObj n`. -/
  pullObj_point_edge_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (pullObj n).point.edge =
      ((sliceSeq.pullObj n).point.map
        (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h))).edge
  /-- Exact morphism realization of `iMap n` as the `Φ_h`-transport of `sliceSeq.iMap n`. -/
  iMap_sliceSeq_edge_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (iMap n).edge.edge =
      ((sliceSeq.iMap n).edge.map
        (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h))).edge
  /-- Exact morphism realization of `jMap n` as the `Φ_h`-transport of `sliceSeq.jMap n`. -/
  jMap_sliceSeq_edge_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (jMap n).edge.edge =
      ((sliceSeq.jMap n).edge.map
        (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h))).edge
  /-- Exact morphism realization of `δMap n` as the `Φ_h`-transport of `sliceSeq.δMap n`. -/
  δMap_sliceSeq_edge_eq (n : ℕ) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (δMap n).edge.edge =
      ((sliceSeq.δMap n).edge.map
        (sliceMapOfEq (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (overcategoryVertex h) (simplicialOvercategoryProjection_overcategoryVertex h))).edge
  /-- Degree-0 group action of `f^* π₁(g)` on `π₀(f)` in `ho(pointSlice X x)` with full group
  multiplication compatibility (`right_mul_law` and `left_mul_law`) and orbit exactness. -/
  degreeZeroGroupAction :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∀ [CartesianMonoidalCategory
        (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory],
      PointedDegreeZeroGroupAction (δMap 0) (iMap 0)
  /-- Degree-0 group action of `f^* π₁(g)` on `π₀(f)` in the ordinary topos `Disc(X_{/x})` with
  full group multiplication compatibility (`right_mul_law` and `left_mul_law`) and orbit exactness. -/
  degreeZeroGroupActionInDisc :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    ∀ [CartesianMonoidalCategory
        (discreteObjectsCategory
          (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)))],
      PointedDegreeZeroGroupActionInDisc (δMap 0) (iMap 0)
        (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
        (isTruncatedObject_pull 1) (isTruncatedObject_rel 0) (isTruncatedObject_comp 0)

namespace RelativeHomotopyLongExactSequence

/-- The edge of `iMap n` is transported from the underlying slice sequence. -/
alias iMap_edge_eq := iMap_sliceSeq_edge_eq

/-- The edge of `jMap n` is transported from the underlying slice sequence. -/
alias jMap_edge_eq := jMap_sliceSeq_edge_eq

/-- The boundary edge of `δMap n` is transported from the underlying slice sequence. -/
alias δMap_edge_eq := δMap_sliceSeq_edge_eq

end RelativeHomotopyLongExactSequence

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Internal shared constructor building a `RelativeHomotopyLongExactSequence σ` from any
`Sz : RelativeHomotopySeq (triangleEdgeInSlice σ)` in `X_{/z}` by transporting along the slice
equivalence `Φ_h : (X_{/z})_{/h} ⟶ X_{/x}`. Reused by both
`IsInfinityTopos.exists_relativeHomotopyLongExactSequence` and
`RelativeHomotopyTriangleSequence.ofSeq`. -/
private def relativeHomotopyLongExactSequenceOfSeq
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    (Sz : letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      RelativeHomotopySeq (triangleEdgeInSlice σ)) :
    RelativeHomotopyLongExactSequence σ := by
  let Xz := simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Xz.Quasicategory := quasicategory_simplicialOvercategory _
  have hXz : IsInfinityTopos.{u, u + 1} Xz := isInfinityTopos_simplicialOvercategory hX z
  let πz := simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let v_h : Xz _⦋0⦌ := overcategoryVertex h
  let v_g : Xz _⦋0⦌ := overcategoryVertex g
  let e : Edge v_h v_g := triangleEdgeInSlice σ
  have hv_h : πz.app (op ⦋0⦌) v_h = x := simplicialOvercategoryProjection_overcategoryVertex h
  have hv_g : πz.app (op ⦋0⦌) v_g = y := simplicialOvercategoryProjection_overcategoryVertex g
  let Φ_h := sliceMapOfEq πz v_h hv_h
  have hΦh : categoricalEquivalences Φ_h :=
    categoricalEquivalences_sliceMapOfEq (isRightFibration_simplicialOvercategoryProjection _) v_h hv_h
  have hΦh_id : Φ_h.app (op ⦋0⦌) (overcategoryVertex (Edge.id v_h)) =
      overcategoryVertex (Edge.id x) := sliceMapOfEq_id πz v_h hv_h
  let : (simplicialOvercategory (SSet.const v_h : (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const v_g : (Δ[0] : SSet.{u + 1}) ⟶ Xz)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hEz : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const v_h : (Δ[0] : SSet.{u + 1}) ⟶ Xz)) :=
    isInfinityTopos_simplicialOvercategory hXz v_h
  have hEx : IsInfinityTopos.{u, u + 1}
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    isInfinityTopos_simplicialOvercategory hX x
  -- Construct exactness and the pointed degree-zero operation for `e` in `Xz`.
  have hExactZ := isExact_of_edge_infinityTopos hXz Sz
  let ActZ := (exists_pointedDegreeZeroAction_of_edge_infinityTopos hXz Sz).some
  -- Transport objects, morphisms, exactness, and degree-0 action along `Φ_h` to `pointSlice X x`.
  let relObj (n : ℕ) := pointedVertexOfEq hΦh_id ((Sz.relObj n).map Φ_h)
  let compObj (n : ℕ) := pointedVertexOfEq hΦh_id ((Sz.domObj n).map Φ_h)
  let pullObj (n : ℕ) := pointedVertexOfEq hΦh_id ((Sz.pullObj n).map Φ_h)
  let iMap (n : ℕ) : PointedMorphism (relObj n) (compObj n) :=
    pointedMorphismOfEq hΦh_id ((Sz.iMap n).map Φ_h)
  let jMap (n : ℕ) : PointedMorphism (compObj n) (pullObj n) :=
    pointedMorphismOfEq hΦh_id ((Sz.jMap n).map Φ_h)
  let δMap (n : ℕ) : PointedMorphism (pullObj (n + 1)) (relObj n) :=
    pointedMorphismOfEq hΦh_id ((Sz.δMap n).map Φ_h)
  have hTruncRel (n : ℕ) : IsTruncatedObject 0 (relObj n).obj :=
    (isTruncatedObject_iff_of_categoricalEquivalence hΦh _).2 (Sz.isTruncatedObject_rel n)
  have hTruncComp (n : ℕ) : IsTruncatedObject 0 (compObj n).obj :=
    (isTruncatedObject_iff_of_categoricalEquivalence hΦh _).2 (Sz.isTruncatedObject_dom n)
  have hTruncPull (n : ℕ) : IsTruncatedObject 0 (pullObj n).obj :=
    (isTruncatedObject_iff_of_categoricalEquivalence hΦh _).2 (Sz.isTruncatedObject_pull n)
  have hExIJ (n : ℕ) : IsExactPointedPair (iMap n) (jMap n) :=
    isExactPointedPair_ofEq hΦh_id
      (isExactPointedPair_map_of_isCategoricalEquivalence hEz hEx hΦh (hExactZ.1 n))
  have hExδI (n : ℕ) : IsExactPointedPair (δMap n) (iMap n) :=
    isExactPointedPair_ofEq hΦh_id
      (isExactPointedPair_map_of_isCategoricalEquivalence hEz hEx hΦh (hExactZ.2.1 n))
  have hExJδ (n : ℕ) : IsExactPointedPair (jMap (n + 1)) (δMap n) :=
    isExactPointedPair_ofEq hΦh_id
      (isExactPointedPair_map_of_isCategoricalEquivalence hEz hEx hΦh (hExactZ.2.2 n))
  let ActX : PointedDegreeZeroAction (δMap 0) (iMap 0) :=
    pointedDegreeZeroActionOfEq hΦh_id (ActZ.map_of_isCategoricalEquivalence hEz hEx hΦh)
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const v_h : (Δ[0] : SSet.{u + 1}) ⟶ Xz)).HomotopyCategory :=
    hEz.hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const v_h : (Δ[0] : SSet.{u + 1}) ⟶ Xz)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let GrpActZ := Classical.choice (exists_pointedDegreeZeroGroupAction_of_edge_infinityTopos hXz Sz)
  let GrpActX : ∀ [CartesianMonoidalCategory
        (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory],
      PointedDegreeZeroGroupAction (δMap 0) (iMap 0) :=
    pointedDegreeZeroGroupActionOfEq hΦh_id
      (GrpActZ.map_of_isCategoricalEquivalence hEz hEx hΦh (isFinal_overcategoryVertex_id v_h))
  let GrpActDisc : ∀ [CartesianMonoidalCategory
        (discreteObjectsCategory
          (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)))],
      PointedDegreeZeroGroupActionInDisc (δMap 0) (iMap 0)
        (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
        (hTruncPull 1) (hTruncRel 0) (hTruncComp 0) :=
    letI : HasFiniteProducts
        (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
      hEx.hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory
        (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
      CartesianMonoidalCategory.ofChosenFiniteProducts
        (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
    GrpActX.toDisc hEx (isFinal_overcategoryVertex_id x)
      (hTruncPull 1) (hTruncRel 0) (hTruncComp 0)
  exact {
    relObj := relObj
    compObj := compObj
    pullObj := pullObj
    iMap := iMap
    jMap := jMap
    δMap := δMap
    isTruncatedObject_rel := hTruncRel
    isTruncatedObject_comp := hTruncComp
    isTruncatedObject_pull := hTruncPull
    isRelativeSphereHomotopyGroup_rel := fun n ↦
      isRelativeSphereHomotopyGroup_of_triangleEdgeInSlice hX σ n
        (Sz.isRelativeSphereHomotopyGroup_rel n)
    isRelativeSphereHomotopyGroup_comp := fun n ↦ by
      rw [isRelativeSphereHomotopyGroup_iff]
      exact ⟨(Sz.domObj n).obj, (Sz.domObj n).point, Sz.isSphereHomotopyGroup_dom n,
        Iso.refl _, by rw [Iso.refl_hom, Category.comp_id]; rfl⟩
    exists_iso_pullObj := fun P n {t_g} b_g hb_g ↦ by
      rw [isRelativeSphereHomotopyGroup_iff] at hb_g
      obtain ⟨T_g, B_g, hB_g, i_g, hi_g⟩ := hb_g
      obtain ⟨P_e⟩ := nonempty_slicePullback hXz.connectivityAmbient.isCartesianFibration e
      obtain ⟨eIdZ, ePullZ, hPullZ⟩ := exists_iso_pullObj_slicePullback hXz e Sz P_e n B_g hB_g
      obtain ⟨e0, e1, h01⟩ := exists_iso_slicePullback_triangleEdgeInSlice hX σ P_e P B_g
      let MΦh := mapHomotopyCategory Φ_h
      let MP := mapHomotopyCategory P.functor
      have hPullZ' := congrArg MΦh.map hPullZ
      rw [MΦh.map_comp, MΦh.map_comp] at hPullZ'
      have hKey : ∀ {a b c : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          (hab : a = b) (p : Edge a c),
          homMk (p.ofEq hab rfl) = eqToHom (congrArg HomotopyCategory.mk hab.symm) ≫ homMk p := by
        rintro a _ c rfl p; simp only [eqToHom_refl, Category.id_comp]; rfl
      have hPtEq : homMk (pullObj n).point =
          eqToHom (congrArg HomotopyCategory.mk hΦh_id.symm) ≫ MΦh.map (homMk (Sz.pullObj n).point) :=
        hKey hΦh_id ((Sz.pullObj n).point.map Φ_h)
      let eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
          HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))) :=
        eqToIso (congrArg HomotopyCategory.mk hΦh_id.symm) ≪≫ MΦh.mapIso eIdZ ≪≫ e0
      let eIso : HomotopyCategory.mk (pullObj n).obj ≅
          HomotopyCategory.mk (P.functor.app (op ⦋0⦌) t_g) :=
        MΦh.mapIso ePullZ ≪≫ e1 ≪≫ MP.mapIso i_g
      refine ⟨eId, eIso, ?_⟩
      dsimp only [eId, eIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
      have hMapPe : MΦh.map ((mapHomotopyCategory P_e.functor).map (homMk B_g)) =
          homMk (B_g.map (P_e.functor ≫ Φ_h)) := rfl
      rw [hPtEq, Category.assoc, reassoc_of% hPullZ', hMapPe, reassoc_of% h01,
        ← MP.map_comp, hi_g, Category.assoc, Category.assoc]
    exact_ij := hExIJ
    exact_δi := hExδI
    exact_jδ := hExJδ
    exact_ij_disc := fun n ↦
      (isExactPointedPair_iff_discreteObjectsCategory hEx (isFinal_overcategoryVertex_id x)
        (iMap n) (jMap n) (hTruncRel n) (hTruncComp n) (hTruncPull n)).1 (hExIJ n)
    exact_δi_disc := fun n ↦
      (isExactPointedPair_iff_discreteObjectsCategory hEx (isFinal_overcategoryVertex_id x)
        (δMap n) (iMap n) (hTruncPull (n + 1)) (hTruncRel n) (hTruncComp n)).1 (hExδI n)
    exact_jδ_disc := fun n ↦
      (isExactPointedPair_iff_discreteObjectsCategory hEx (isFinal_overcategoryVertex_id x)
        (jMap (n + 1)) (δMap n) (hTruncComp (n + 1)) (hTruncPull (n + 1)) (hTruncRel n)).1 (hExJδ n)
    degreeZeroAction := ActX
    degreeZeroActionInDisc := ActX.toDisc hEx (isFinal_overcategoryVertex_id x)
      (hTruncPull 1) (hTruncRel 0) (hTruncComp 0)
    sliceSeq := Sz
    relObj_obj_eq := fun _ ↦ rfl
    relObj_point_edge_eq := fun _ ↦ rfl
    compObj_obj_eq := fun _ ↦ rfl
    compObj_point_edge_eq := fun _ ↦ rfl
    pullObj_obj_eq := fun _ ↦ rfl
    pullObj_point_edge_eq := fun _ ↦ rfl
    iMap_sliceSeq_edge_eq := fun _ ↦ rfl
    jMap_sliceSeq_edge_eq := fun _ ↦ rfl
    δMap_sliceSeq_edge_eq := fun _ ↦ rfl
    degreeZeroGroupAction := GrpActX
    degreeZeroGroupActionInDisc := GrpActDisc }

/-- Every composable pair of morphisms
`x --f--> y --g--> z` with composite `h` (`σ : Edge.CompStruct f g h`) in an ∞-topos `X`
admits a `RelativeHomotopyLongExactSequence σ` with the term identifications and exactness
properties in `pointSlice X x` and its ordinary topos of discrete objects. This is the scoped
existence result toward HTT Remark 6.5.1.5. -/
theorem IsInfinityTopos.exists_relativeHomotopyLongExactSequence
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) :
    Nonempty (RelativeHomotopyLongExactSequence σ) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨Sz⟩ := RelativeHomotopySeq.nonempty_of_isInfinityTopos
    (isInfinityTopos_simplicialOvercategory hX z) (triangleEdgeInSlice σ)
  exact ⟨relativeHomotopyLongExactSequenceOfSeq hX σ Sz⟩

/-- In the ordinary topos `discreteObjectsCategory (pointSlice X x)`, the pullback identification
`exists_iso_pullObj` of `RelativeHomotopyLongExactSequence σ` yields a pointed isomorphism between
`pullObj n` and `P.functor(t_g)`. -/
theorem RelativeHomotopyLongExactSequence.exists_iso_pullObj_disc
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} (L : RelativeHomotopyLongExactSequence σ)
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge)) (n : ℕ)
    {t_g : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (b_g : Edge (overcategoryVertex (Edge.id y)) t_g)
    (hb_g : IsRelativeSphereHomotopyGroup g n (boundaryLastVertex n) b_g) :
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (truncatedObjects 0
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    ∃ (hIdP : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))))
      (hTgP : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t_g))
      (eId : HomotopyCategory.mk
          (discreteObj (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))) ≅
        HomotopyCategory.mk (discreteObj hIdP))
      (e : HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull n)) ≅
        HomotopyCategory.mk (discreteObj hTgP)),
      homMk (discreteEdgeOf (L.pullObj n).point
          (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
          (L.isTruncatedObject_pull n)) ≫ e.hom =
        eId.hom ≫ homMk (discreteEdgeOf (b_g.map P.functor) hIdP hTgP) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (truncatedObjects 0
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
    SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have _ := hX
  obtain ⟨eId, e, hComm⟩ := L.exists_iso_pullObj P n b_g hb_g
  have hIdP : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id y))) :=
    (isTruncatedObject_iff_of_iso eId 0).1
      (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))
  have hTgP : IsTruncatedObject 0 (P.functor.app (op ⦋0⦌) t_g) :=
    (isTruncatedObject_iff_of_iso e 0).1 (L.isTruncatedObject_pull n)
  let I := mapHomotopyCategory (truncatedObjects 0
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))).ι
  obtain ⟨ff⟩ : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 _)).ordinary
  let eIdD : HomotopyCategory.mk
      (discreteObj (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))) ≅
      HomotopyCategory.mk (discreteObj hIdP) :=
    ff.preimageIso eId
  let eD : HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull n)) ≅
      HomotopyCategory.mk (discreteObj hTgP) :=
    ff.preimageIso e
  refine ⟨hIdP, hTgP, eIdD, eD, ?_⟩
  apply ff.map_injective
  rw [I.map_comp, I.map_comp]
  have h1 : I.map eD.hom = e.hom :=
    ff.map_preimage (X := HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull n)))
      (Y := HomotopyCategory.mk (discreteObj hTgP)) e.hom
  have h2 : I.map eIdD.hom = eId.hom :=
    ff.map_preimage
      (X := HomotopyCategory.mk (discreteObj (isTruncatedObject_zero_of_isFinal (isFinal_overcategoryVertex_id x))))
      (Y := HomotopyCategory.mk (discreteObj hIdP)) eId.hom
  change (mapHomotopyCategory (truncatedObjects 0 _).ι).map
      (homMk (discreteEdgeOf (L.pullObj n).point _ _)) ≫ I.map eD.hom =
    I.map eIdD.hom ≫ (mapHomotopyCategory (truncatedObjects 0 _).ι).map
      (homMk (discreteEdgeOf (b_g.map P.functor) hIdP hTgP))
  rw [mapHomotopyCategory_ι_homMk_discreteEdgeOf, mapHomotopyCategory_ι_homMk_discreteEdgeOf,
    h1, h2]
  exact hComm

end MainTheorem

end

end

end HigherToposTheory
