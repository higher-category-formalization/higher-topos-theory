module

public import HigherToposTheory.Chapter6.CechDegeneracyConnectivity
public import HigherToposTheory.Chapter6.ConstantConeTruncation
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
import all HigherToposTheory.Chapter6.ConnectiveMorphisms
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.Idempotents

/-!
# Connective morphisms and truncated objects

Let `C` be a quasicategory with the exactness properties of `ConnectivityAmbient`, for example an
∞-topos. We show that `(n + 1)`-connective morphisms are orthogonal to `n`-truncated objects:

- `ConnectivityAmbient.isIso_nativePrecomposition`: if `g : α ⟶ β` is `(n + 1)`-connective and `w`
  is `n`-truncated, then `Map(β, w) ⟶ Map(α, w)` is an equivalence.
- `ConnectivityAmbient.isIso_nativePrecomposition_overcategory`: the same in a slice `C_{/y}`.
- `ConnectivityAmbient.isIso_nativePrecomposition_overcategoryVertex`: one direction of
  [HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680).
- `ConnectivityAmbient.mem_hypercompletion_of_isTruncatedObject`: truncated objects are
  hypercomplete, [HTT Lemma 6.5.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=687).

Here `n` is any integer, and `connectivityDegreeOfInt` turns integers into degrees of connectivity.

## Proof

HTT deduces 6.5.1.14 from the truncation functors. We use an induction on `n` and Čech nerves
instead. The statement is proved for all right fibrations `ρ : E ⟶ C` such that `E` has colimits of
simplicial objects and `ρ` reflects them, for the morphisms of `E` whose image in `C` is
`(n + 1)`-connective. This class is closed under slices of `E`, which need not have finite limits.

1. By the boundary test, it is enough to extend single morphisms `α ⟶ w` along `g`. The test passes
   to slices over constant spheres at `w`, where the constant cone at `w` is `(n - 1)`-truncated.
2. Lift the Čech nerve of `ρ(g)` to `E`, with augmentation `g`. The lift is a simplicial resolution.
   So it is enough to prove the statement for the degeneracies `V₀ ⟶ Vₘ` in place of `g`.
3. A degeneracy has a retraction `Vₘ ⟶ V₀` whose image is `(n + 1)`-connective. Thus the image of
   the degeneracy is `n`-connective, and a morphism `V₀ ⟶ w` extends along it by the retraction. The
   other extensions in the boundary test are given by the induction hypothesis.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal boundaryLastVertex)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open AugmentedSimplicialObjectIn

/-- A right fibration `ρ : E ⟶ C` such that `E` has colimits of simplicial objects and `ρ` reflects
them. The induction below runs over all such `ρ` at the same time. -/
private structure HasReflectedRealizations {E C : SSet.{u}} (ρ : E ⟶ C) : Prop where
  isRightFibration : IsRightFibration ρ
  exists_isInfinityColimit (p : (simplexCategoryNerve.{u}).op ⟶ E) : ∃ c, IsInfinityColimit p c
  isColimitDiagram (q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ E) :
    IsColimitDiagram (q ≫ ρ) → IsColimitDiagram q

private theorem hasReflectedRealizations_id {C : SSet.{u}}
    (hC : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c) :
    HasReflectedRealizations (𝟙 C) where
  isRightFibration := (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.id_mem _ _)
  exists_isInfinityColimit := hC
  isColimitDiagram q hq := by rwa [Category.comp_id] at hq

private theorem HasReflectedRealizations.slice {E C K : SSet.{u}} [E.Quasicategory] {ρ : E ⟶ C}
    (h : HasReflectedRealizations ρ) (d : K ⟶ E) :
    HasReflectedRealizations (simplicialOvercategoryProjection d ≫ ρ) where
  isRightFibration := (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.comp_mem _ _ _
    ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection d))
    ((isRightFibration_iff_rightFibrations _).1 h.isRightFibration))
  exists_isInfinityColimit p := by
    obtain ⟨c, hc, -⟩ := exists_isInfinityColimit_of_exists_isInfinityColimit_postcomp d p
      (h.exists_isInfinityColimit _)
    exact ⟨c, hc⟩
  isColimitDiagram q hq :=
    (isColimitDiagram_iff_isColimitDiagram_comp_projection d q (h.exists_isInfinityColimit _)).2
      (h.isColimitDiagram _ (by rwa [Category.assoc]))

/-- Morphisms which are `(k - 1)`-connective over `C` have the extension property for
`(k - 2)`-truncated objects. -/
private def ExtensionProperty (C : SSet.{u}) (k : ℕ) : Prop :=
  ∀ ⦃E : SSet.{u}⦄ [E.Quasicategory] ⦃ρ : E ⟶ C⦄, HasReflectedRealizations ρ →
    ∀ ⦃α β : E _⦋0⦌⦄ (g : Edge α β), IsNConnective (ConnectivityAmbient.shiftedDegree k) (g.map ρ) →
      ∀ ⦃w : E _⦋0⦌⦄, IsTruncatedObject ((k : ℤ) - 2) w →
        ∀ u : HomotopyCategory.mk α ⟶ HomotopyCategory.mk w, ∃ v, homMk g ≫ v = u

variable {C : SSet.{u}}

private theorem extensionProperty_zero : ExtensionProperty C 0 := by
  intro E _ ρ _ α β g _ w hw u
  have hfin : IsFinal E w := (isTruncatedObject_neg_two_iff_isFinal w).1 (by simpa using hw)
  obtain ⟨t⟩ := ((SimplicialMap.isHFinal_iff_isFinal w).2 hfin).isTerminal_homotopyCategory
  exact ⟨t.from _, t.hom_ext _ _⟩

/-- The extension property in the slices over constant spheres gives the whole mapping space. -/
private theorem isIso_nativePrecomposition_of_extensionProperty [C.Quasicategory] {k : ℕ}
    (hS : ∀ j ≤ k, ExtensionProperty C j) {E : SSet.{u}} [E.Quasicategory] {ρ : E ⟶ C}
    (h : HasReflectedRealizations ρ) {α β : E _⦋0⦌} (g : Edge α β)
    (hg : IsNConnective (ConnectivityAmbient.shiftedDegree k) (g.map ρ)) {w : E _⦋0⦌}
    (hw : IsTruncatedObject ((k : ℤ) - 2) w) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm g.edge)) := by
  refine isIso_nativePrecomposition_of_boundary g (hS k le_rfl h g hg hw)
    fun n A B e he u ↦ ?_
  let : (simplicialOvercategory (SSet.const w : (∂Δ[n + 1] : SSet.{u}) ⟶ E)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have heg : (e.map (simplicialOvercategoryProjection _ ≫ ρ)).edge = (g.map ρ).edge :=
    congrArg (ρ.app (op ⦋1⦌)) he
  cases k with
  | zero =>
    have hw' := isTruncatedObject_constantConeVertex
      (hw.mono (show ((0 : ℕ) : ℤ) - 2 ≤ -1 by norm_num)) (boundaryLastVertex.{u} n)
    exact hS 0 le_rfl (h.slice _) e trivial (by simpa using hw') u
  | succ j =>
    refine hS j j.le_succ (h.slice _) e
      ((isNConnective_iff_of_edge_eq heg _).2
        (hg.mono (ConnectivityAmbient.shiftedDegree_le_succ j))) ?_ u
    have := isTruncatedObject_constantConeVertex hw (boundaryLastVertex.{u} n)
    convert this using 1
    push_cast
    ring

private theorem extensionProperty_succ (hC : ConnectivityAmbient C) {k : ℕ}
    (hk : ExtensionProperty C k) : ExtensionProperty C (k + 1) := by
  let := hC.quasicategory
  intro E _ ρ h α β g hg w hw u
  obtain ⟨V, hV, hres⟩ := ConnectivityAmbient.isEffectiveEpimorphism_of_shiftedDegree hg
  -- Lift the Čech nerve to `E`.
  have sq : CommSq (SSet.yonedaEquiv.symm g.edge) augmentationEdgeMap ρ V := ⟨by
    rw [augmentationEdgeMap_comp, hV.2, SSet.yonedaEquiv_symm_comp]
    rfl⟩
  have := (rightAnodyneExtensions_augmentationEdgeMap ρ
    ((isRightFibration_iff_rightFibrations ρ).1 h.isRightFibration)).sq_hasLift sq
  let V' : AugmentedSimplicialObjectIn E := sq.lift
  have hV'ρ : V' ≫ ρ = V := sq.fac_right
  have hV'g : augmentationEdgeMap ≫ V' = SSet.yonedaEquiv.symm g.edge := sq.fac_left
  have hres' : IsSimplicialResolution V' := by
    unfold IsSimplicialResolution at hres ⊢
    rw [augmentedSimplicialObjectConeEquiv_apply] at hres ⊢
    exact h.isColimitDiagram _ (by rwa [Category.assoc, hV'ρ])
  refine exists_homMk_comp_eq_of_isIso_nativePrecomposition g ?_ u
  rw [← hV'g]
  refine isIso_nativePrecomposition_augmentation h.exists_isInfinityColimit hres' w fun n ↦ ?_
  -- The degeneracy `x₀ ⟶ xₙ` has a retraction which is a composition of face maps.
  let δ : augmentedZero.{u} ⟶ augmentedOrdinal n := augmentedZeroIsInitial.to _
  obtain ⟨r, hr⟩ := hC.exists_isNConnective_structureEdge hV hg n
  have hδr : δ ≫ r = 𝟙 _ := augmentedZeroIsInitial.hom_ext _ _
  have hδ : IsNConnective (ConnectivityAmbient.shiftedDegree k) (V.structureEdge δ) := by
    have hcomp := (homMk_structureEdge_comp V δ r)
    have hid : IsIso (homMk (V.structureEdge (δ ≫ r))) := by
      rw [hδr, homMk_structureEdge_id]; infer_instance
    cases k with
    | zero => trivial
    | succ j => exact hC.isNConnective_of_comp_of_succ hcomp hr (isNConnective_of_isIso _ hid _)
  have hs : augmentedEdgeFromZero (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫ V' =
      SSet.yonedaEquiv.symm (V'.structureEdge δ).edge :=
    (yonedaEquiv_symm_structureEdge V' δ).symm
  rw [hs]
  refine isIso_nativePrecomposition_of_boundary (V'.structureEdge δ) (fun u ↦ ?_)
    fun m A B e he u ↦ ?_
  · refine ⟨homMk (V'.structureEdge r) ≫ u, ?_⟩
    rw [← Category.assoc, homMk_structureEdge_comp, hδr, homMk_structureEdge_id, Category.id_comp]
  · let : (simplicialOvercategory (SSet.const w : (∂Δ[m + 1] : SSet.{u}) ⟶ E)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    refine hk (h.slice _) e ((isNConnective_iff_of_edge_eq ?_ _).1 hδ) ?_ u
    · refine Eq.trans ?_ (congrArg (ρ.app (op ⦋1⦌)) he).symm
      rw [← hV'ρ]
      rfl
    · have := isTruncatedObject_constantConeVertex hw (boundaryLastVertex.{u} m)
      convert this using 1
      push_cast
      ring

private theorem extensionProperty (hC : ConnectivityAmbient C) (k : ℕ) : ExtensionProperty C k := by
  induction k with
  | zero => exact extensionProperty_zero
  | succ k ih => exact extensionProperty_succ hC ih

/-! ### Degrees -/

/-- The connectivity degree of an integer `n`. It is `n` for `n ≥ 0`. All negative integers go to
the degree `-1`, because every morphism is `(-1)`-connective. -/
@[expose] def connectivityDegreeOfInt (n : ℤ) : WithBot (WithTop ℕ) :=
  if 0 ≤ n then ((n.toNat : WithTop ℕ) : WithBot (WithTop ℕ)) else ⊥

/-- The connectivity degree of a natural number is that number. -/
@[simp]
theorem connectivityDegreeOfInt_natCast (n : ℕ) :
    connectivityDegreeOfInt n = ((n : WithTop ℕ) : WithBot (WithTop ℕ)) := by
  simp [connectivityDegreeOfInt]

/-- The connectivity degree of a negative integer is the degree `-1` of all morphisms. -/
theorem connectivityDegreeOfInt_of_neg {n : ℤ} (hn : n < 0) : connectivityDegreeOfInt n = ⊥ :=
  ite_eq_right (not_le.2 hn)

private theorem connectivityDegreeOfInt_le_top (n : ℤ) : connectivityDegreeOfInt n ≤ ⊤ := by
  unfold connectivityDegreeOfInt
  split_ifs
  · exact WithBot.coe_le_coe.2 le_top
  · exact bot_le

private theorem connectivityDegreeOfInt_eq_shiftedDegree (n : ℤ) :
    connectivityDegreeOfInt (n + 1) = ConnectivityAmbient.shiftedDegree (n + 2).toNat := by
  rcases lt_or_ge n (-1) with hn | hn
  · rw [connectivityDegreeOfInt_of_neg (by omega), show (n + 2).toNat = 0 by omega]
    rfl
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m - 1 := ⟨(n + 1).toNat, by omega⟩
    rw [show (m : ℤ) - 1 + 1 = m by ring, connectivityDegreeOfInt_natCast,
      show ((m : ℤ) - 1 + 2).toNat = m + 1 by omega]
    rfl

private theorem isTruncatedObject_shift {E : SSet.{u}} [E.Quasicategory] {n : ℤ} {w : E _⦋0⦌}
    (hw : IsTruncatedObject n w) : IsTruncatedObject (((n + 2).toNat : ℤ) - 2) w :=
  hw.mono (by omega)

/-! ### Mapping spaces from connective morphisms to truncated objects -/

namespace ConnectivityAmbient

/-- **Connective morphisms and truncated objects.** Let `g : α ⟶ β` be `(n + 1)`-connective and
let `w` be `n`-truncated. Then precomposition with `g` is an equivalence
`Map(β, w) ⟶ Map(α, w)`. -/
theorem isIso_nativePrecomposition [C.Quasicategory] (hC : ConnectivityAmbient C) {n : ℤ}
    {α β : C _⦋0⦌} (g : Edge α β)
    (hg : IsNConnective (connectivityDegreeOfInt (n + 1)) g) {w : C _⦋0⦌}
    (hw : IsTruncatedObject n w) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm g.edge)) :=
  isIso_nativePrecomposition_of_extensionProperty (fun k _ ↦ extensionProperty hC k)
    (hasReflectedRealizations_id hC.exists_isInfinityColimit) g
    (by rw [← connectivityDegreeOfInt_eq_shiftedDegree]; exact hg) (isTruncatedObject_shift hw)

/-- **Connective morphisms and truncated objects over a base.** Let `g : α ⟶ β` be a morphism of
the slice `C_{/y}` whose image in `C` is `(n + 1)`-connective, and let `w` be an `n`-truncated
object of `C_{/y}`. Then precomposition with `g` is an equivalence
`Map_{/y}(β, w) ⟶ Map_{/y}(α, w)`. -/
theorem isIso_nativePrecomposition_overcategory [C.Quasicategory] (hC : ConnectivityAmbient C)
    {n : ℤ} {y : C _⦋0⦌}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory]
    {α β : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (g : Edge α β)
    (hg : IsNConnective (connectivityDegreeOfInt (n + 1))
      (g.map (simplicialOvercategoryProjection _)))
    {w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hw : IsTruncatedObject n w) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm g.edge)) :=
  isIso_nativePrecomposition_of_extensionProperty (fun k _ ↦ extensionProperty hC k)
    ((hasReflectedRealizations_id hC.exists_isInfinityColimit).slice _) g
    (by rw [← connectivityDegreeOfInt_eq_shiftedDegree, Category.comp_id]; exact hg)
    (isTruncatedObject_shift hw)

/-- Let `e` be a morphism from `f : x ⟶ y` to the identity of `y` in the slice `C_{/y}`. The image
of `e` in `C` is `n`-connective if and only if `f` is, since the two agree up to homotopy. -/
theorem _root_.HigherToposTheory.isNConnective_map_overcategoryProjection_iff [C.Quasicategory]
    {x y : C _⦋0⦌} {f : Edge x y} (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    (n : WithBot (WithTop ℕ)) :
    IsNConnective n (e.map (simplicialOvercategoryProjection _)) ↔ IsNConnective n f := by
  let a := overVertexEdgeStruct y (overcategoryVertex f)
  let b := overVertexEdgeStruct y (overcategoryVertex (Edge.id y))
  have hb : IsIso (homMk b) :=
    isIso_homMk_of_edge_eq (Edge.id y) b (overVertexEdgeStruct_overcategoryVertex _).symm
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
  refine Iff.trans ?_ (isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex f) n)
  refine isNConnective_iff_of_commSq (Iso.refl _) (asIso (homMk b)) ?_ n
  exact (overEdge_comp_homMk y e).trans (Category.id_comp _).symm

/-- **HTT Corollary 6.5.1.14**, one direction. Let `f : x ⟶ y` be `(n + 1)`-connective and let `w`
be an `n`-truncated object of the slice `C_{/y}`. Then the map
`Map_{/y}(id_y, w) ⟶ Map_{/y}(f, w)` is an equivalence. The map is precomposition with a morphism
`e` from `f` to the final object `id_y` of `C_{/y}`. -/
theorem isIso_nativePrecomposition_overcategoryVertex [C.Quasicategory]
    (hC : ConnectivityAmbient C) {n : ℤ} {x y : C _⦋0⦌}
    [(simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory] {f : Edge x y}
    (hf : IsNConnective (connectivityDegreeOfInt (n + 1)) f)
    (e : Edge (overcategoryVertex f) (overcategoryVertex (Edge.id y)))
    {w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hw : IsTruncatedObject n w) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm e.edge)) :=
  hC.isIso_nativePrecomposition_overcategory e
    ((isNConnective_map_overcategoryProjection_iff e _).2 hf) hw

/-- **HTT Lemma 6.5.2.9.** Truncated objects are hypercomplete. -/
theorem mem_hypercompletion_of_isTruncatedObject [C.Quasicategory] (hC : ConnectivityAmbient C)
    {n : ℤ} {x : C _⦋0⦌} (hx : IsTruncatedObject n x) :
    x ∈ (hypercompletion C).obj (op ⦋0⦌) := by
  rw [mem_hypercompletion_vertex_iff_nativePrecomposition]
  intro f hf
  have hf' : IsNConnective ⊤ (Edge.mk' (SSet.yonedaEquiv f)) := hf
  have h := hC.isIso_nativePrecomposition _ (hf'.mono (connectivityDegreeOfInt_le_top (n + 1))) hx
  rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at h

end ConnectivityAmbient

end

end HigherToposTheory
