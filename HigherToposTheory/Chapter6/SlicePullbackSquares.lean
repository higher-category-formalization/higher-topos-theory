module

public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps

/-!
# Pullback functors on slices as Cartesian transformations

Let `C` be a quasicategory with pullbacks and `e : t ⟶ z` a morphism. Pullback along `e` is a
functor `C_{/z} ⟶ C_{/t}`, `x ↦ t ×_z x`
([HTT §6.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=549), printed p. 531). We record
it together with the natural transformation formed by the pullback squares of `t ×_z x`. The
projections `t ×_z x ⟶ x` are a Cartesian transformation: for every morphism `σ : a ⟶ b` over `z`
the square

```
t ×_z a ⟶ a
   |       |
t ×_z b ⟶ b
```

is a pullback square in `C`. The functor has a left adjoint, so it preserves all limits. We record
only the existence of the left adjoint, not that it is composition with `e`. If `b` is the cotensor
of `a` by a simplicial set in `C_{/z}` and `σ` its constant section, then `t ×_z b` is therefore the
cotensor of `t ×_z a` in `C_{/t}`, and a point of `t ×_z b` is constant as soon as its image in `b`
is.

## Main results

- `SlicePullback` and `nonempty_slicePullback`: a pullback functor with its squares, for every edge
  `e : t ⟶ z`.
- `SlicePullback.isPullbackSquare_morphismSquare`: the square displayed above.
- `SlicePullback.exists_hom`: its weak universal property in the homotopy category.
- `SlicePullback.isLimitDiagram_comp_functor`: pullback functors preserve limits.
- `SlicePullback.constantSection_comp_functor`: pullback functors preserve the constant sections of
  cotensors.
- `SlicePullback.isPullbackSquare_objectSquare`: the pullback square that defines `t ×_z x`, and
  `SlicePullback.exists_hom_object`, its weak universal property.
- `IsPullbackSquare.exists_hom`: morphisms into the apex of any pullback square.
- `arrowVertexEdge_overcategoryArrow`: the arrow underlying an object of `C_{/z}` is its structure
  map `overVertexEdgeStruct`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The arrow `x ⟶ z` underlying an object of the slice over `z`, as a map from the slice to the
arrows of `C`. -/
abbrev overcategoryArrow {C : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategory p ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  overcategoryToFixedTargetArrowFiber p ≫ pullback.fst (arrowEndpoint C 1) p

/-- The source of the arrow underlying an object of the slice is the projection. -/
theorem overcategoryArrow_source {C : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ C) :
    overcategoryArrow p ≫ arrowEndpoint C 0 = simplicialOvercategoryProjection p := by
  rw [Category.assoc, overcategoryToFixedTargetArrowFiber_source]

/-- The arrow underlying an object of the slice over `z` is its structure map to `z`. -/
theorem arrowVertexEdge_overcategoryArrow {C : SSet.{u}} {z : C _⦋0⦌}
    (x : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    (arrowVertexEdge ((overcategoryArrow (SSet.const z)).app (op ⦋0⦌) x)).edge =
      (overVertexEdgeStruct z x).edge := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const z
  let k : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm x
  let J : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ Δ[1] := (simplicialJoinStdIso 0 0).hom
  have hk : (simplicialOvercategoryHomEquiv p _ k).val = J ≫ overVertexEdge z x := by
    rw [← simplicialOvercategoryVertexEquiv_apply_val]
    exact (Iso.hom_inv_id_assoc (simplicialJoinStdIso 0 0) _).symm
  have hJ : fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[0] ≫ J = snd _ _ := by
    have h := fatJoinCylinderComparison_comp_projection (Δ[0] : SSet.{u}) Δ[0]
    have h₀ : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h₀, ← prod_id, CategoryTheory.Functor.map_id] at h
    exact (congrArg (fatJoinCylinderComparison _ _ ≫ ·) (Category.id_comp J)).symm.trans h
  have h := fatOvercategoryFixedTargetIso_hom_fst p (k ≫ fatOvercategoryComparison p)
  rw [fatOvercategoryHomEquiv_comparison, hk, fatJoinCylinder_comparison_assoc,
    ← Category.assoc (fatJoinCylinderComparison _ _), hJ, lift_snd_assoc] at h
  have hv : SSet.yonedaEquiv.symm
      ((overcategoryArrow p).app (op ⦋0⦌) x) =
      (k ≫ fatOvercategoryComparison p) ≫ (fatOvercategoryFixedTargetIso p).hom ≫
        pullback.fst (arrowEndpoint C 1) p := by
    rw [← SSet.yonedaEquiv_symm_comp]
    simp only [overcategoryArrow, overcategoryToFixedTargetArrowFiber, Category.assoc]
    rfl
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    uncurry (SSet.yonedaEquiv.symm _)) = _
  rw [hv, h, lift_fst_assoc, Category.id_comp]
  rfl

/-- The structure map of the object `f : x ⟶ z` of the slice over `z` is `f`. -/
theorem overVertexEdgeStruct_overcategoryVertex {C : SSet.{u}} {x z : C _⦋0⦌} (f : Edge x z) :
    (overVertexEdgeStruct z (overcategoryVertex f)).edge = f.edge :=
  overVertexEdgeStruct_overcategoryVertex_edge f

/-- A pullback functor `x ↦ t ×_z x` from the slice over `z` to the slice over `t`, along an edge
`e : t ⟶ z` of `C`, together with its pullback squares. The points `p₀` and `p₁` are `t` and `z`. -/
structure SlicePullback {C : SSet.{u}} (p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ C)
    (e : (Δ[1] : SSet.{u}) ⟶ C) where
  /-- The functor `x ↦ t ×_z x`. -/
  functor : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀
  /-- The natural family of squares from `t ×_z x ⟶ t` to `x ⟶ z`, as edges of `Fun(Δ¹, C)`. -/
  square : simplicialOvercategory p₁ ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C
  /-- On targets, every square is the edge `e`. -/
  square_target : square ≫ arrowEndpoint C 1 = snd _ _ ≫ e
  /-- The squares start at the structure maps `t ×_z x ⟶ t`. -/
  square_zero : SSet.ι₀ ≫ square = functor ≫ overcategoryArrow p₀
  /-- The squares end at the structure maps `x ⟶ z`. -/
  square_one : SSet.ι₁ ≫ square = overcategoryArrow p₁
  /-- Every square is a pullback square. -/
  isCartesianEdge_square (x : (simplicialOvercategory p₁) _⦋0⦌) :
    IsCartesianEdge (arrowEndpoint C 1) (IntervalCorrespondence.intervalEdge x ≫ square)
  /-- The functor has some left adjoint. That it is given by composition with `e` is not
  recorded. -/
  exists_leftAdjoint : ∃ f, IsQuasicategoryLeftAdjoint f functor

/-- Retain the given right adjoint and the squares of its chosen Cartesian cylinder. -/
theorem fixedSquarePullback {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (e : (Δ[1] : SSet.{u}) ⟶ C)
    (g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶ simplicialOvercategory (edgeEndpointPoint e 0))
    (hg : (slicePullbackCorrespondence e).IsAssociatedRight g) :
    ∃ P : SlicePullback (edgeEndpointPoint e 0) (edgeEndpointPoint e 1) e, P.functor = g ∧
      P.square = (Exists.choose hg).hom ≫ pullback.fst (arrowEndpoint C 1) e := by
  let M := slicePullbackCorrespondence e
  let : (simplicialOvercategory (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have pb := IsPullback.of_hasPullback (arrowEndpoint C 1) e
  have hcart : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback pb hC
  have hcocart : IsCocartesianFibration M.projection :=
    (hC.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback).1
      (isCocartesianFibration_arrowEndpoint_one C) e
  obtain ⟨f, hf⟩ := M.exists_isAssociatedLeft hcocart
  let G := Exists.choose hg
  have hG := Exists.choose_spec hg
  let H : simplicialOvercategory (edgeEndpointPoint e 1) ⊗ (Δ[1] : SSet.{u}) ⟶
    pullback (arrowEndpoint C 1) e := G.hom
  have hsnd : H ≫ pullback.snd (arrowEndpoint C 1) e = snd _ _ := G.over
  have harrow (i : Fin 2) : (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e i) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e i).inv ≫
        pullback.fst _ _) ≫ pullback.fst _ _ = overcategoryArrow (edgeEndpointPoint e i) := by
    simp only [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc]
  have h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ H = g ≫
      overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 0) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e 0).inv ≫
        pullback.fst _ _ := G.atSource.trans (congrArg (g ≫ ·) (Category.assoc _ _ _))
  have h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ H =
      overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 1) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e 1).inv ≫
        pullback.fst _ _ := G.atTarget.trans (Category.assoc _ _ _)
  refine ⟨⟨g, H ≫ pullback.fst _ _, ?_, ?_, ?_, fun x ↦ ?_, f, ⟨M, inferInstance, inferInstance,
    hcart, hcocart⟩, hf, hg⟩, rfl, rfl⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hsnd]
  · change IntervalCorrespondence.intervalFace _ 0 ≫ _ = _
    rw [← Category.assoc, h₀, Category.assoc, harrow]
  · change IntervalCorrespondence.intervalFace _ 1 ≫ _ = _
    rw [← Category.assoc, h₁, harrow]
  · rw [← Category.assoc]
    exact (hC.isCartesianEdge_iff_of_isPullback pb _).1 (hG x)

private theorem nonempty_slicePullback_edgeEndpointPoint {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (e : (Δ[1] : SSet.{u}) ⟶ C) :
    Nonempty (SlicePullback (edgeEndpointPoint e 0) (edgeEndpointPoint e 1) e) := by
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hC e
  obtain ⟨P, _, _⟩ := fixedSquarePullback hC e g hg
  exact ⟨P⟩

/-- **Pullback functors on slices.** In a quasicategory with pullbacks, every edge `e : t ⟶ z` has a
pullback functor `C_{/z} ⟶ C_{/t}` with its natural family of pullback squares. -/
theorem nonempty_slicePullback {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {t z : C _⦋0⦌} (e : Edge t z) :
    Nonempty (SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge)) := by
  have key {p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ C} {e : (Δ[1] : SSet.{u}) ⟶ C}
      (h₀ : p₀ = edgeEndpointPoint e 0) (h₁ : p₁ = edgeEndpointPoint e 1) :
      Nonempty (SlicePullback p₀ p₁ e) := by
    subst h₀ h₁
    exact nonempty_slicePullback_edgeEndpointPoint hC e
  refine key ?_ ?_
  · rw [edgeEndpointPoint_zero, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [edgeEndpointPoint_one, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-! ### Pullback squares in the homotopy category -/

/-- `exists_hom_to_pullback` with the sides of the square given up to equations. -/
private theorem exists_hom_to_pullback_ofEq {C : SSet.{u}} [C.Quasicategory]
    {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v₀ v₁)
    (hF : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F.edge)) {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hxa : xa.edge = (arrowVertexEdge v₀).edge) (hxb : xb.edge = (F.map (arrowEndpoint C 0)).edge)
    (hac : ac.edge = (F.map (arrowEndpoint C 1)).edge) (hbc : bc.edge = (arrowVertexEdge v₁).edge)
    {w : C _⦋0⦌} (φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk a)
    (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk b) (h : φ ≫ homMk ac = ψ ≫ homMk bc) :
    ∃ χ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x, χ ≫ homMk xa = φ ∧ χ ≫ homMk xb = ψ := by
  obtain rfl : x = _ := xa.src_eq.symm.trans
    ((congrArg (C.δ 1) hxa).trans (arrowVertexEdge v₀).src_eq)
  obtain rfl : a = _ := xa.tgt_eq.symm.trans
    ((congrArg (C.δ 0) hxa).trans (arrowVertexEdge v₀).tgt_eq)
  obtain rfl : b = _ := bc.src_eq.symm.trans
    ((congrArg (C.δ 1) hbc).trans (arrowVertexEdge v₁).src_eq)
  obtain rfl : c = _ := bc.tgt_eq.symm.trans
    ((congrArg (C.δ 0) hbc).trans (arrowVertexEdge v₁).tgt_eq)
  rw [Edge.ext hac, Edge.ext hbc, arrowVertexEdge_eq_evaluatedEdge] at h
  rw [Edge.ext hxa, Edge.ext hxb, arrowVertexEdge_eq_evaluatedEdge]
  exact exists_hom_to_pullback F hF φ ψ h.symm

/-- The class of the square of an edge of `Fun(Δ¹, C)` commutes, with sides given up to
equations. -/
private theorem comp_eq_comp_ofEq {C : SSet.{u}}
    {v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v₀ v₁) {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hxa : xa.edge = (arrowVertexEdge v₀).edge) (hxb : xb.edge = (F.map (arrowEndpoint C 0)).edge)
    (hac : ac.edge = (F.map (arrowEndpoint C 1)).edge) (hbc : bc.edge = (arrowVertexEdge v₁).edge) :
    homMk xa ≫ homMk ac = homMk xb ≫ homMk bc := by
  obtain rfl : x = _ := xa.src_eq.symm.trans
    ((congrArg (C.δ 1) hxa).trans (arrowVertexEdge v₀).src_eq)
  obtain rfl : a = _ := xa.tgt_eq.symm.trans
    ((congrArg (C.δ 0) hxa).trans (arrowVertexEdge v₀).tgt_eq)
  obtain rfl : b = _ := bc.src_eq.symm.trans
    ((congrArg (C.δ 1) hbc).trans (arrowVertexEdge v₁).src_eq)
  obtain rfl : c = _ := bc.tgt_eq.symm.trans
    ((congrArg (C.δ 0) hbc).trans (arrowVertexEdge v₁).tgt_eq)
  rw [Edge.ext hac, Edge.ext hbc, Edge.ext hxa, Edge.ext hxb, arrowVertexEdge_eq_evaluatedEdge,
    arrowVertexEdge_eq_evaluatedEdge]
  exact (arr_square F).symm

/-- The arrow at an endpoint of an edge `Q` of `Fun(Δ¹, C)` is a side of the square of `Q`. -/
private theorem arrowVertexEdge_edge_of_eq {C : SSet.{u}}
    (Q : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : (Δ[1] : SSet.{u}) _⦋0⦌)
    {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (hv : SSet.yonedaEquiv.symm v = SSet.const i ≫ Q) :
    (arrowVertexEdge v).edge = SSet.yonedaEquiv (lift (𝟙 _) (SSet.const i) ≫ uncurry Q) := by
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    uncurry (SSet.yonedaEquiv.symm v)) = _
  rw [hv, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]

/-- A square `s : Δ¹ ⊗ Δ¹ ⟶ C` with prescribed sides, as an edge of `Fun(Δ¹, C)`. -/
private theorem exists_edge_of_square {C : SSet.{u}} {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hxa : SSet.yonedaEquiv.symm xa.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s)
    (hxb : SSet.yonedaEquiv.symm xb.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s)
    (hac : SSet.yonedaEquiv.symm ac.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s)
    (hbc : SSet.yonedaEquiv.symm bc.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s) :
    ∃ (v₀ v₁ : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (F : Edge v₀ v₁),
      SSet.yonedaEquiv.symm F.edge = curry s ∧ xa.edge = (arrowVertexEdge v₀).edge ∧
        xb.edge = (F.map (arrowEndpoint C 0)).edge ∧
          ac.edge = (F.map (arrowEndpoint C 1)).edge ∧ bc.edge = (arrowVertexEdge v₁).edge := by
  let Q : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry s
  let F : Edge _ _ := Edge.mk' (SSet.yonedaEquiv Q)
  have hQ : SSet.yonedaEquiv.symm F.edge = Q := Equiv.symm_apply_apply _ _
  have hside (i : Fin 2) : (F.map (arrowEndpoint C i)).edge =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ s) := by
    change (arrowEndpoint C i).app _ (SSet.yonedaEquiv Q) = _
    rw [← SSet.yonedaEquiv_comp, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    rfl
  have hvert {i : Fin 2} {v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
      (hv : SSet.yonedaEquiv.symm v = SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ Q) :
      (arrowVertexEdge v).edge =
        SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s) := by
    rw [arrowVertexEdge_edge_of_eq Q _ hv, uncurry_curry]
  refine ⟨_, _, F, hQ, ?_, ?_, ?_, ?_⟩
  · rw [hvert (i := 0), ← hxa, Equiv.apply_symm_apply]
    rw [← stdSimplex.δ_one_eq_const, ← F.δ_one_yonedaEquiv_symm, hQ]
  · rw [hside, ← hxb, Equiv.apply_symm_apply]
  · rw [hside, ← hac, Equiv.apply_symm_apply]
  · rw [hvert (i := 1), ← hbc, Equiv.apply_symm_apply]
    rw [← stdSimplex.δ_zero_eq_const, ← F.δ_zero_yonedaEquiv_symm, hQ]

/-- **Morphisms into a pullback.** A pullback square has the weak universal property of a pullback
in the homotopy category. The four sides of the square `s` are given as edges
`a ⟵ x ⟶ b` and `a ⟶ c ⟵ b`. -/
theorem IsPullbackSquare.exists_hom {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hxa : SSet.yonedaEquiv.symm xa.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s)
    (hxb : SSet.yonedaEquiv.symm xb.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s)
    (hac : SSet.yonedaEquiv.symm ac.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s)
    (hbc : SSet.yonedaEquiv.symm bc.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s) {w : C _⦋0⦌}
    (φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk a)
    (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk b) (h : φ ≫ homMk ac = ψ ≫ homMk bc) :
    ∃ χ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk x, χ ≫ homMk xa = φ ∧ χ ≫ homMk xb = ψ := by
  obtain ⟨_, _, F, hF, h₁, h₂, h₃, h₄⟩ := exists_edge_of_square hxa hxb hac hbc
  refine exists_hom_to_pullback_ofEq F ?_ h₁ h₂ h₃ h₄ φ ψ h
  rw [hF, isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
  exact hs

/-- The four sides of a square `Δ¹ ⊗ Δ¹ ⟶ C` commute in the homotopy category. -/
theorem homMk_comp_eq_of_square {C : SSet.{u}} {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hxa : SSet.yonedaEquiv.symm xa.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s)
    (hxb : SSet.yonedaEquiv.symm xb.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s)
    (hac : SSet.yonedaEquiv.symm ac.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s)
    (hbc : SSet.yonedaEquiv.symm bc.edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s) :
    homMk xa ≫ homMk ac = homMk xb ≫ homMk bc := by
  obtain ⟨_, _, F, -, h₁, h₂, h₃, h₄⟩ := exists_edge_of_square hxa hxb hac hbc
  exact comp_eq_comp_ofEq F h₁ h₂ h₃ h₄

namespace SlicePullback

variable {C : SSet.{u}} {p₀ p₁ : (Δ[0] : SSet.{u}) ⟶ C} {e : (Δ[1] : SSet.{u}) ⟶ C}
  (P : SlicePullback p₀ p₁ e)

/-- The projections `t ×_z x ⟶ x` of the pullbacks, as a natural transformation. -/
def projection : simplicialOvercategory p₁ ⊗ Δ[1] ⟶ C :=
  P.square ≫ arrowEndpoint C 0

/-- The projections start at the source of the pullback functor. -/
theorem ι₀_projection :
    SSet.ι₀ ≫ P.projection = P.functor ≫ simplicialOvercategoryProjection p₀ := by
  rw [projection, ← Category.assoc, P.square_zero, Category.assoc, overcategoryArrow_source]

/-- The projections end at the source of the given objects over `z`. -/
theorem ι₁_projection : SSet.ι₁ ≫ P.projection = simplicialOvercategoryProjection p₁ := by
  rw [projection, ← Category.assoc, P.square_one, overcategoryArrow_source]

/-- The square of a morphism `σ` of the slice over `z`: its sides are the projections of the
pullbacks of the source and the target of `σ`, the morphism `σ` and its pullback. -/
def morphismSquare (σ : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p₁) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  lift (snd _ _ ≫ σ) (fst _ _) ≫ P.projection

/-- The sides of `morphismSquare σ` in the first direction are the projections. -/
theorem morphismSquare_fst (σ : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p₁) (i : Fin 2) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ P.morphismSquare σ =
      IntervalCorrespondence.intervalEdge (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ≫
        P.projection := by
  rw [morphismSquare, ← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]

/-- One side of `morphismSquare σ` is the pullback of `σ`. -/
theorem morphismSquare_zero (σ : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p₁) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ P.morphismSquare σ =
      σ ≫ P.functor ≫ simplicialOvercategoryProjection p₀ := by
  rw [morphismSquare, ← ι₀_projection, ← Category.assoc, ← Category.assoc]
  congr 1

/-- One side of `morphismSquare σ` is the morphism of `C` underlying `σ`. -/
theorem morphismSquare_one (σ : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p₁) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ P.morphismSquare σ =
      σ ≫ simplicialOvercategoryProjection p₁ := by
  rw [morphismSquare, ← ι₁_projection, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The square `t ⟶ z`, constant in the other direction, is a pullback square. -/
private theorem isPullbackSquare_fst [C.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ C) :
    IsPullbackSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) := by
  let w : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry (fst _ _ ≫ e)
  have h : curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) = SSet.const (SSet.yonedaEquiv w) := by
    have h₁ : curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ w := by
      rw [← curry_natural_left]
      simp
    rw [h₁, ← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})),
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← uncurry_curry (fst (Δ[1] : SSet.{u}) Δ[1] ≫ e),
    ← isCartesianEdge_arrowTarget_iff_isPullbackSquare, h]
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  exact isPCartesianEdge_const _ _

/-- **Pullback is Cartesian.** For every morphism of the slice over `z`, the square formed by its
pullback along `e : t ⟶ z` and the projections is a pullback square in `C`. -/
theorem isPullbackSquare_morphismSquare [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory p₁) :
    IsPullbackSquare (P.morphismSquare σ) := by
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    lift (snd _ _ ≫ σ) (fst _ _) ≫ P.square
  have h := isPullbackSquare_source_of_isCartesianEdge_sides (s := s) (fun b ↦ ?_) ?_
  · rwa [Category.assoc] at h
  · have hb : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm b)) ≫ s =
        IntervalCorrespondence.intervalEdge
          (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b)) ≫ P.square := by
      rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
    rw [hb]
    exact P.isCartesianEdge_square _
  · rw [Category.assoc, P.square_target, lift_snd_assoc]
    exact isPullbackSquare_fst e

private theorem δ_one_intervalEdge {K : SSet.{u}} (x : K _⦋0⦌) :
    stdSimplex.δ 1 ≫ IntervalCorrespondence.intervalEdge x =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, SSet.ι₀_fst, Category.comp_id]
  · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, SSet.ι₀_snd, SSet.comp_const,
      stdSimplex.δ_one_eq_const]

private theorem δ_zero_intervalEdge {K : SSet.{u}} (x : K _⦋0⦌) :
    stdSimplex.δ 0 ≫ IntervalCorrespondence.intervalEdge x =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, SSet.ι₁_fst, Category.comp_id]
  · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, SSet.ι₁_snd, SSet.comp_const,
      stdSimplex.δ_zero_eq_const]

private theorem edge_app_zero {K : SSet.{u}} {a b : K _⦋0⦌} (σ : Edge a b) :
    (SSet.yonedaEquiv.symm σ.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = a := by
  have h := σ.δ_one_yonedaEquiv_symm
  rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

private theorem edge_app_one {K : SSet.{u}} {a b : K _⦋0⦌} (σ : Edge a b) :
    (SSet.yonedaEquiv.symm σ.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = b := by
  have h := σ.δ_zero_yonedaEquiv_symm
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

section Edges

/-- The projection `t ×_z x ⟶ x` of the pullback of an object `x` of the slice over `z`. -/
def edge (x : (simplicialOvercategory p₁) _⦋0⦌) :
    Edge ((simplicialOvercategoryProjection p₀).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) x))
      ((simplicialOvercategoryProjection p₁).app (op ⦋0⦌) x) :=
  Edge.mk (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge x ≫ P.projection)) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_intervalEdge, Category.assoc,
      ι₀_projection, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl) (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_intervalEdge, Category.assoc,
      ι₁_projection, SSet.const_comp, SSet.yonedaEquiv_const])

/-- The projection of `t ×_z x` as a map from the interval. -/
theorem yonedaEquiv_symm_edge (x : (simplicialOvercategory p₁) _⦋0⦌) :
    SSet.yonedaEquiv.symm (P.edge x).edge =
      IntervalCorrespondence.intervalEdge x ≫ P.projection := by
  exact Equiv.symm_apply_apply _ _

section Sides

variable {a b : (simplicialOvercategory p₁) _⦋0⦌} (σ : Edge a b)

/-- The side `t ×_z a ⟶ a` of the square of `σ : a ⟶ b`. -/
theorem yonedaEquiv_symm_edge_source :
    SSet.yonedaEquiv.symm (P.edge a).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        P.morphismSquare (SSet.yonedaEquiv.symm σ.edge) := by
  rw [morphismSquare_fst, yonedaEquiv_symm_edge, edge_app_zero]

/-- The side `t ×_z b ⟶ b` of the square of `σ : a ⟶ b`. -/
theorem yonedaEquiv_symm_edge_target :
    SSet.yonedaEquiv.symm (P.edge b).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        P.morphismSquare (SSet.yonedaEquiv.symm σ.edge) := by
  rw [morphismSquare_fst, yonedaEquiv_symm_edge, edge_app_one]

/-- The side `t ×_z a ⟶ t ×_z b` of the square of `σ : a ⟶ b`. -/
theorem yonedaEquiv_symm_map_functor :
    SSet.yonedaEquiv.symm ((σ.map P.functor).map (simplicialOvercategoryProjection p₀)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        P.morphismSquare (SSet.yonedaEquiv.symm σ.edge) := by
  rw [morphismSquare_zero, SSet.yonedaEquiv_symm_comp]
  rfl

/-- The side `a ⟶ b` of the square of `σ : a ⟶ b`. -/
theorem yonedaEquiv_symm_map_projection :
    SSet.yonedaEquiv.symm (σ.map (simplicialOvercategoryProjection p₁)).edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        P.morphismSquare (SSet.yonedaEquiv.symm σ.edge) := by
  rw [morphismSquare_one, SSet.yonedaEquiv_symm_comp]
  rfl

end Sides

/-- The projections of the pullbacks are natural in the homotopy category. -/
theorem homMk_edge_naturality {a b : (simplicialOvercategory p₁) _⦋0⦌} (σ : Edge a b) :
    homMk (P.edge a) ≫ homMk (σ.map (simplicialOvercategoryProjection p₁)) =
      homMk ((σ.map P.functor).map (simplicialOvercategoryProjection p₀)) ≫ homMk (P.edge b) :=
  homMk_comp_eq_of_square (P.yonedaEquiv_symm_edge_source σ) (P.yonedaEquiv_symm_map_functor σ)
    (P.yonedaEquiv_symm_map_projection σ) (P.yonedaEquiv_symm_edge_target σ)

/-- **Morphisms into the pullback of a morphism.** Let `σ : a ⟶ b` be a morphism of the slice over
`z`. Morphisms `w ⟶ a` and `w ⟶ t ×_z b` with the same composite `w ⟶ b` come from a morphism
`w ⟶ t ×_z a`. -/
theorem exists_hom [C.Quasicategory] {a b : (simplicialOvercategory p₁) _⦋0⦌} (σ : Edge a b)
    {w : C _⦋0⦌}
    (φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk
      ((simplicialOvercategoryProjection p₁).app (op ⦋0⦌) a))
    (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk
      ((simplicialOvercategoryProjection p₀).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) b)))
    (h : φ ≫ homMk (σ.map (simplicialOvercategoryProjection p₁)) = ψ ≫ homMk (P.edge b)) :
    ∃ χ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk
        ((simplicialOvercategoryProjection p₀).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a)),
      χ ≫ homMk (P.edge a) = φ ∧
        χ ≫ homMk ((σ.map P.functor).map (simplicialOvercategoryProjection p₀)) = ψ :=
  (P.isPullbackSquare_morphismSquare (SSet.yonedaEquiv.symm σ.edge)).exists_hom
    (P.yonedaEquiv_symm_edge_source σ) (P.yonedaEquiv_symm_map_functor σ)
    (P.yonedaEquiv_symm_map_projection σ) (P.yonedaEquiv_symm_edge_target σ) φ ψ h

end Edges

/-! ### Limits -/

/-- **Pullback functors preserve limits.** In particular the functor carries a cotensor of an object
of the slice over `z`, with its evaluations and constant sections, to one over `t`. -/
theorem isLimitDiagram_comp_functor {K : SSet.{u}}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p₁} (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ P.functor) :=
  P.exists_leftAdjoint.choose_spec.isLimitDiagram_comp q hq

/-- **Pullback of a constant section.** Let `κ : Δ¹ ⋆ K ⟶ C_{/z}` be a morphism from the constant
cone at `a` to a limit cone on the constant diagram at `a`, that is, the constant section of the
cotensor of `a` by `K`. Its image under the pullback functor is the constant section of the cotensor
of `t ×_z a` by `K`. -/
theorem constantSection_comp_functor {K : SSet.{u}} {a : (simplicialOvercategory p₁) _⦋0⦌}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ simplicialOvercategory p₁}
    (hK : simplicialJoinInr _ _ ≫ κ = SSet.const a)
    (h₀ : simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ κ = SSet.const a)
    (h₁ : IsLimitDiagram (simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ κ)) :
    simplicialJoinInr _ _ ≫ κ ≫ P.functor = SSet.const (P.functor.app (op ⦋0⦌) a) ∧
      simplicialJoinBifunctor.map (stdSimplex.δ 1 ×ₘ 𝟙 K) ≫ κ ≫ P.functor =
        SSet.const (P.functor.app (op ⦋0⦌) a) ∧
      IsLimitDiagram
        (simplicialJoinBifunctor.map (stdSimplex.δ 0 ×ₘ 𝟙 K) ≫ κ ≫ P.functor) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, hK, SSet.const_comp]
  · rw [← Category.assoc, h₀, SSet.const_comp]
  · rw [← Category.assoc]
    exact P.isLimitDiagram_comp_functor h₁

/-- If `t` is a final object, then the slice over `t` is equivalent to `C`, and pullback along
`t ⟶ z` followed by the projection to `C` preserves limits. -/
theorem isLimitDiagram_comp_functor_projection [C.Quasicategory] {t : C _⦋0⦌}
    (P : SlicePullback (SSet.const t) p₁ e) (ht : LeanFormalizations.Quasicategories.IsFinal C t)
    {K : SSet.{u}} {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p₁}
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ P.functor ≫ simplicialOvercategoryProjection (SSet.const t)) := by
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  rw [← Category.assoc]
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms h) _).2 (P.isLimitDiagram_comp_functor hq)

/-! ### The pullback of an object -/

/-- The pullback square of an object `x` of the slice over `z`: its sides are the structure maps of
`t ×_z x` and `x` and the projections. -/
def objectSquare (x : (simplicialOvercategory p₁) _⦋0⦌) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  uncurry (IntervalCorrespondence.intervalEdge x ≫ P.square)

/-- The square defining `t ×_z x` is a pullback square. -/
theorem isPullbackSquare_objectSquare [C.Quasicategory] (x : (simplicialOvercategory p₁) _⦋0⦌) :
    IsPullbackSquare (P.objectSquare x) :=
  (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 (P.isCartesianEdge_square x)

/-- The side of `objectSquare x` between the sources of the structure maps is the projection
`t ×_z x ⟶ x`. -/
theorem objectSquare_zero (x : (simplicialOvercategory p₁) _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ P.objectSquare x =
      SSet.yonedaEquiv.symm (P.edge x).edge := by
  rw [yonedaEquiv_symm_edge, projection, ← Category.assoc, ← curry_uncurry (_ ≫ P.square),
    LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  rfl

/-- The side of `objectSquare x` between the targets of the structure maps is `t ⟶ z`. -/
theorem objectSquare_one (x : (simplicialOvercategory p₁) _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ P.objectSquare x =
      e := by
  have h : (IntervalCorrespondence.intervalEdge x ≫ P.square) ≫ arrowEndpoint C 1 = e := by
    rw [Category.assoc, P.square_target, lift_snd_assoc, Category.id_comp]
  rw [← curry_uncurry (_ ≫ P.square), LeanFormalizations.Quasicategories.curry_arrowEndpoint] at h
  exact h

/-- A side of `objectSquare x` is the arrow underlying the pullback of `x`. -/
theorem objectSquare_fst_zero (x : (simplicialOvercategory p₁) _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ P.objectSquare x =
      SSet.yonedaEquiv.symm (arrowVertexEdge
        ((overcategoryArrow p₀).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) x))).edge := by
  rw [arrowVertexEdge_edge_of_eq (IntervalCorrespondence.intervalEdge x ≫ P.square)
    (stdSimplex.obj₀Equiv.symm 0), Equiv.symm_apply_apply]
  · rfl
  · rw [← stdSimplex.δ_one_eq_const, ← Category.assoc, δ_one_intervalEdge, Category.assoc,
      P.square_zero, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    rfl

/-- A side of `objectSquare x` is the arrow underlying `x`. -/
theorem objectSquare_fst_one (x : (simplicialOvercategory p₁) _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ P.objectSquare x =
      SSet.yonedaEquiv.symm (arrowVertexEdge
        ((overcategoryArrow p₁).app (op ⦋0⦌) x)).edge := by
  rw [arrowVertexEdge_edge_of_eq (IntervalCorrespondence.intervalEdge x ≫ P.square)
    (stdSimplex.obj₀Equiv.symm 1), Equiv.symm_apply_apply]
  · rfl
  · rw [← stdSimplex.δ_zero_eq_const, ← Category.assoc, δ_zero_intervalEdge, Category.assoc,
      P.square_one, SSet.const_comp, SSet.yonedaEquiv_symm_zero]

section Points

variable {t z : C _⦋0⦌} {h : Edge t z}
  (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm h.edge))
  (x : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)

/-- The side `t ×_z x ⟶ t` of the pullback square of `x`. -/
theorem yonedaEquiv_symm_overVertexEdgeStruct_functor :
    SSet.yonedaEquiv.symm (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) x)).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ P.objectSquare x := by
  rw [objectSquare_fst_zero, arrowVertexEdge_overcategoryArrow]

/-- The side `x ⟶ z` of the pullback square of `x`. -/
theorem yonedaEquiv_symm_overVertexEdgeStruct :
    SSet.yonedaEquiv.symm (overVertexEdgeStruct z x).edge =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ P.objectSquare x := by
  rw [objectSquare_fst_one, arrowVertexEdge_overcategoryArrow]

/-- **Morphisms into the pullback of an object.** Morphisms `φ : w ⟶ t` and `ψ : w ⟶ x` with the
same composite `w ⟶ z` come from a morphism `w ⟶ t ×_z x`. -/
theorem exists_hom_object [C.Quasicategory] {w : C _⦋0⦌}
    (φ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk t)
    (ψ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌) x))
    (hφψ : φ ≫ homMk h = ψ ≫ homMk (overVertexEdgeStruct z x)) :
    ∃ χ : HomotopyCategory.mk w ⟶ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌)
          (P.functor.app (op ⦋0⦌) x)),
      χ ≫ homMk (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) x)) = φ ∧
        χ ≫ homMk (P.edge x) = ψ :=
  (P.isPullbackSquare_objectSquare x).exists_hom
    (P.yonedaEquiv_symm_overVertexEdgeStruct_functor x) (P.objectSquare_zero x).symm
    (P.objectSquare_one x).symm (P.yonedaEquiv_symm_overVertexEdgeStruct x) φ ψ hφψ

end Points

end SlicePullback

end

end HigherToposTheory
