module

public import HigherToposTheory.Chapter1.RealizationCompactlyGenerated
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

import all HigherToposTheory.Chapter1.RealizedStandardProducts
import HigherToposTheory.Chapter1.RealizedBooleanCube
import HigherToposTheory.Chapter1.WeakHausdorffImages
import Mathlib.Topology.LocalAtTarget

/-!
# The open cells of a simplicial realization

The positive barycentric coordinates in each nondegenerate simplex describe
one open cell of the realized simplicial set. The skeletal pushout separates
these points from the preceding skeleton and records their coordinates.

This supplies an input to the classical CW model of spaces in
[HTT Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
See [Kerodon §1.2.3](https://kerodon.net/tag/001X) for this cell description.
-/

public section

open CategoryTheory Limits Convexity Opposite SSet Topology
open SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u
set_option autoImplicit false

namespace HigherToposTheory

noncomputable section

/-- The points with every barycentric coordinate strictly positive. -/
abbrev PositiveBarycentric (d : ℕ) :=
  {w : StdSimplex ℝ (Fin (d + 1)) // ∀ j, 0 < w.weights j}

private theorem map_positive_of_surjective {p q : ℕ} (f : Fin (p + 1) →o Fin (q + 1))
    (hf : Function.Surjective f) (w : PositiveBarycentric p) :
    ∀ j, 0 < (w.val.map f).weights j := by
  intro j
  obtain ⟨k, rfl⟩ := hf j
  apply lt_of_le_of_ne ((w.val.map f).nonneg _)
  intro h
  have hs : f k ∈ (w.val.map f).weights.support := by
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i ↦ w.val.nonneg i)]
    exact Finset.mem_image.2 ⟨k, Finsupp.mem_support_iff.2 (ne_of_gt (w.property k)), rfl⟩
  exact Finsupp.mem_support_iff.1 hs h.symm

-- Enumerate the support in its inherited order to discard zero coordinates.
private theorem restrict_to_positive_weights {p : ℕ} (w : StdSimplex ℝ (Fin (p + 1))) :
    ∃ (q : ℕ) (f : ⦋q⦌ ⟶ ⦋p⦌) (v : PositiveBarycentric q),
      v.val.map f.toOrderHom = w ∧ (¬ (∀ j, 0 < w.weights j) → q < p) := by
  classical
  let S := w.weights.support
  have hS : S.Nonempty := w.support_weights_nonempty
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hS)
  let e := S.orderIsoOfFin hq
  let f : ⦋q⦌ ⟶ ⦋p⦌ :=
    SimplexCategory.Hom.mk ⟨fun i ↦ (e i).val, fun _ _ hij ↦ e.monotone hij⟩
  have hfr : Set.range f.toOrderHom = (S : Set (Fin (p + 1))) := by
    ext j
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).prop
    · intro hj
      exact ⟨e.symm ⟨j, hj⟩, congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)⟩
  obtain ⟨v, hv⟩ := (StdSimplex.mem_range_map_iff f.toOrderHom w).2 (by
    intro j hj
    rw [hfr] at hj
    exact Finsupp.notMem_support_iff.1 hj)
  have hi : Function.Injective f.toOrderHom := fun a b h ↦ e.injective (Subtype.ext h)
  have hp (j : Fin (q + 1)) : 0 < v.weights j := by
    have hweight : v.weights j = w.weights (f.toOrderHom j) := by
      rw [← hv, StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hi]
    rw [hweight]
    exact lt_of_le_of_ne (w.nonneg _) (Finsupp.mem_support_iff.1 (e j).prop).symm
  refine ⟨q, f, ⟨v, hp⟩, hv, fun h ↦ ?_⟩
  have ht : S ⊂ Finset.univ := Finset.ssubset_univ_iff.2 (by
    intro eq
    apply h
    intro j
    apply lt_of_le_of_ne (w.nonneg j)
    have hj : j ∈ S := by rw [eq]; exact Finset.mem_univ _
    exact (Finsupp.mem_support_iff.1 hj).symm)
  have hcard := Finset.card_lt_card ht
  rw [hq, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Every point of a geometric realization has a presentation on a
nondegenerate simplex with all barycentric coordinates positive. -/
theorem exists_positive_realizationPoint (X : SSet.{u}) (z : |X|) :
    ∃ (s : X.N) (w : PositiveBarycentric s.dim), realizationPoint s.simplex w.val = z := by
  obtain ⟨p, x, v, rfl⟩ := exists_realizationPoint z
  obtain ⟨q, θ, v', hv', _⟩ := restrict_to_positive_weights v
  obtain ⟨d, φ, hφ, ⟨s, hs⟩, eh⟩ := X.exists_nonDegenerate (X.map θ.op x)
  let w : PositiveBarycentric d :=
    ⟨v'.val.map φ.toOrderHom, map_positive_of_surjective _ (SimplexCategory.epi_iff_surjective.1 hφ) v'⟩
  refine ⟨SSet.N.mk s hs, w, ?_⟩
  change realizationPoint s (v'.val.map φ.toOrderHom) = _
  rw [← realizationPoint_map φ, ← eh, realizationPoint_map θ, hv']

private theorem realized_boundary_not_positive (n : ℕ) (z : |(SSet.boundary.{u} n : SSet)|) :
    ¬ (∀ j, 0 < (⦋n⦌.toTopHomeo (toTop.map (SSet.boundary.{u} n).ι z)).weights j) := by
  obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x.val).mp x.property
  rw [realizationPoint_naturality]
  change ¬ (∀ j, 0 < (⦋n⦌.toTopHomeo (realizationPoint x.val w)).weights j)
  rw [realizationPoint_stdSimplex]
  intro h
  exact (ne_of_gt (h j)) (Finsupp.mapDomain_of_notMem_range _ _ hj)

private abbrev emptyInclusion (X : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X :=
  (⊥ : X.Subcomplex).ι

private def cellIndex {X : SSet.{u}} {n : ℕ} (x : X.nonDegenerate n) :
    Cell (emptyInclusion X) n :=
  ⟨x.val, x.property, by
    rintro ⟨⟨_, hx⟩, _⟩
    exact hx⟩

local notation "R" => (toTop ⋙ forget TopCat)

private abbrev CellTag (X : SSet.{u}) (n : ℕ) :=
  Option (Cell (emptyInclusion X) n × PositiveBarycentric n)

private def cellSummandTag (X : SSet.{u}) (n : ℕ) (c : Cell (emptyInclusion X) n) :
    (R).obj (Δ[n] : SSet.{u}) ⟶ CellTag X n := by
  classical
  exact ↾fun z ↦ if h : ∀ j, 0 < (⦋n⦌.toTopHomeo z).weights j then
    some (c, ⟨⦋n⦌.toTopHomeo z, h⟩) else none

private def cellSummandCocone (X : SSet.{u}) (n : ℕ) :
    Cofan (fun _ : Cell (emptyInclusion X) n ↦ (R).obj (Δ[n] : SSet.{u})) :=
  Cofan.mk (CellTag X n) (cellSummandTag X n)

private def realizedCofanColimit (X : SSet.{u}) (n : ℕ) :
    IsColimit (Cofan.mk ((R).obj (sigmaStdSimplex (emptyInclusion X) n))
      (fun c : Cell (emptyInclusion X) n ↦ (R).map c.ιSigmaStdSimplex)) :=
  isColimitCofanMkObjOfIsColimit R
    (fun _ : Cell (emptyInclusion X) n ↦ (Δ[n] : SSet.{u})) _
    (coproductIsCoproduct _)

private def sigmaTag (X : SSet.{u}) (n : ℕ) :
    (R).obj (sigmaStdSimplex (emptyInclusion X) n) ⟶ CellTag X n :=
  (realizedCofanColimit X n).desc (cellSummandCocone X n)

private theorem sigmaTag_on_summand (X : SSet.{u}) (n : ℕ) (c : Cell (emptyInclusion X) n) :
    (R).map c.ιSigmaStdSimplex ≫ sigmaTag X n = cellSummandTag X n c :=
  (realizedCofanColimit X n).fac (cellSummandCocone X n) ⟨c⟩

private def oldStageTag (X : SSet.{u}) (n : ℕ) :
    (R).obj (skeletonOfMono (emptyInclusion X) n : SSet.{u}) ⟶ CellTag X n :=
  ↾fun _ ↦ none

private theorem cellTag_condition (X : SSet.{u}) (n : ℕ) :
    (R).map (t (emptyInclusion X) n) ≫ oldStageTag X n =
      (R).map (l (emptyInclusion X) n) ≫ sigmaTag X n := by
  apply (isColimitCofanMkObjOfIsColimit R
    (fun _ : Cell (emptyInclusion X) n ↦ (SSet.boundary n : SSet.{u})) _
    (coproductIsCoproduct _)).hom_ext
  rintro ⟨c⟩
  change (R).map c.ιSigmaBoundary ≫ _ = (R).map c.ιSigmaBoundary ≫ _
  rw [← Category.assoc ((R).map c.ιSigmaBoundary) ((R).map (l _ n)), ← Functor.map_comp,
    c.ι_l, Functor.map_comp, Category.assoc, sigmaTag_on_summand]
  apply ConcreteCategory.hom_ext
  intro z
  have hz := realized_boundary_not_positive n z
  change none = cellSummandTag X n c (toTop.map (SSet.boundary n).ι z)
  simp [cellSummandTag, dite_eq_right hz]

-- The preceding skeleton is sent to none. A point in a characteristic simplex
-- is tagged only when all of its coordinates are positive, so the two maps
-- agree on the realized boundary.
private def stageTag (X : SSet.{u}) (n : ℕ) :
    (R).obj (skeletonOfMono (emptyInclusion X) (n + 1) : SSet.{u}) ⟶ CellTag X n :=
  ((isPushout (emptyInclusion X) n).map R).desc (oldStageTag X n)
    (sigmaTag X n) (cellTag_condition X n)

private theorem stageTag_old (X : SSet.{u}) (n : ℕ) :
    (R).map (r (emptyInclusion X) n) ≫ stageTag X n = oldStageTag X n :=
  ((isPushout (emptyInclusion X) n).map R).inl_desc _ _ _

private theorem stageTag_new (X : SSet.{u}) (n : ℕ) (c : Cell (emptyInclusion X) n) :
    (R).map (c.ιSigmaStdSimplex ≫ b (emptyInclusion X) n) ≫ stageTag X n =
      cellSummandTag X n c := by
  rw [Functor.map_comp, Category.assoc, show (R).map (b (emptyInclusion X) n) ≫ stageTag X n = sigmaTag X n
    from ((isPushout (emptyInclusion X) n).map R).inr_desc _ _ _, sigmaTag_on_summand]

private theorem stageTag_new_positive (X : SSet.{u}) {n : ℕ}
    (c : Cell (emptyInclusion X) n) (w : PositiveBarycentric n) :
    (stageTag X n) (toTop.map (c.ιSigmaStdSimplex ≫ b (emptyInclusion X) n) (⦋n⦌.toTopHomeo.symm w.val)) =
      some (c, w) := by
  classical
  refine (ConcreteCategory.congr_hom (stageTag_new X n c) (⦋n⦌.toTopHomeo.symm w.val)).trans ?_
  simp only [cellSummandTag, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Homeomorph.apply_symm_apply,
    dite_eq_left w.property]

private theorem positive_realizationPoint_not_lower_stage (X : SSet.{u}) {n : ℕ}
    (x : X.nonDegenerate n) (w : PositiveBarycentric n) :
    realizationPoint x.val w.val ∉ Set.range (toTop.map
      (Subcomplex.ι (skeletonOfMono (emptyInclusion X) n))) := by
  rintro ⟨z, hz⟩
  let c := cellIndex x
  let q := c.ιSigmaStdSimplex ≫ b (emptyInclusion X) n
  let inc := Subcomplex.ι (skeletonOfMono (emptyInclusion X) (n + 1))
  let a := ⦋n⦌.toTopHomeo.symm w.val
  have h1 : toTop.map inc (toTop.map (r (emptyInclusion X) n) z) = toTop.map inc (toTop.map q a) := by
    rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, Subcomplex.homOfLE_ι]
    change _ = toTop.map (c.ιSigmaStdSimplex ≫ b _ n ≫ inc) a
    rw [c.ι_b_ι]
    exact hz
  have h2 := congrArg (fun v ↦ stageTag X n v) (RealizedBooleanCube.injective_realization inc h1)
  have hOld : (stageTag X n) (toTop.map (r (emptyInclusion X) n) z) = none :=
    ConcreteCategory.congr_hom (stageTag_old X n) z
  rw [hOld, stageTag_new_positive X c w] at h2
  cases h2

private theorem realizationPoint_lower_stage (X : SSet.{u}) {m n : ℕ} (h : m < n)
    (x : X _⦋m⦌) (w : StdSimplex ℝ (Fin (m + 1))) :
    realizationPoint x w ∈ Set.range (toTop.map
      (Subcomplex.ι (skeletonOfMono (emptyInclusion X) n))) := by
  let y : (skeletonOfMono (emptyInclusion X) n : SSet.{u}) _⦋m⦌ :=
    ⟨x, by rw [skeletonOfMono_obj_eq_top _ h]; trivial⟩
  exact ⟨realizationPoint y w, realizationPoint_naturality _ y w⟩

private theorem same_dim_positive_realizationPoint (X : SSet.{u}) {n : ℕ}
    (x y : X.nonDegenerate n) (a b' : PositiveBarycentric n)
    (h : realizationPoint x.val a.val = realizationPoint y.val b'.val) :
    (x, a) = (y, b') := by
  let cx := cellIndex x
  let cy := cellIndex y
  let inc := Subcomplex.ι (skeletonOfMono (emptyInclusion X) (n + 1))
  have e : toTop.map inc (toTop.map (cx.ιSigmaStdSimplex ≫ b _ n) (⦋n⦌.toTopHomeo.symm a.val)) =
      toTop.map inc (toTop.map (cy.ιSigmaStdSimplex ≫ b _ n) (⦋n⦌.toTopHomeo.symm b'.val)) := by
    rw [← toTop.map_comp_apply, ← toTop.map_comp_apply]
    change toTop.map (cx.ιSigmaStdSimplex ≫ b _ n ≫ inc) _ =
      toTop.map (cy.ιSigmaStdSimplex ≫ b _ n ≫ inc) _
    rw [cx.ι_b_ι, cy.ι_b_ι]
    exact h
  have e' := congrArg (fun z ↦ stageTag X n z) (RealizedBooleanCube.injective_realization inc e)
  rw [stageTag_new_positive X cx a, stageTag_new_positive X cy b', Option.some.injEq, Prod.mk.injEq] at e'
  exact Prod.ext (Subtype.ext (congrArg Cell.simplex e'.1)) e'.2

/-- The positive interiors of the nondegenerate simplices represent every
realized point uniquely, including its cell and barycentric coordinates. -/
theorem bijective_positive_realizationPoint (X : SSet.{u}) :
    Function.Bijective (fun p : Σ s : X.N, PositiveBarycentric s.dim ↦
      realizationPoint p.1.simplex p.2.val) := by
  refine ⟨?_, fun z ↦ ?_⟩
  · rintro ⟨sx, a⟩ ⟨sy, b'⟩ h
    obtain ⟨n, x, rfl⟩ := sx.mk_surjective
    obtain ⟨m, y, rfl⟩ := sy.mk_surjective
    change realizationPoint x.val a.val = realizationPoint y.val b'.val at h
    have e : n = m := by
      rcases lt_trichotomy n m with hnm | hEq | hmn
      · exact False.elim (positive_realizationPoint_not_lower_stage X y b'
          (h ▸ realizationPoint_lower_stage X hnm x a.val))
      · exact hEq
      · exact False.elim (positive_realizationPoint_not_lower_stage X x a
          (h.symm ▸ realizationPoint_lower_stage X hmn y b'.val))
    subst m
    exact congrArg (fun p : X.nonDegenerate n × PositiveBarycentric n ↦
      (⟨SSet.N.mk p.1.val p.1.property, p.2⟩ : Σ s : X.N, PositiveBarycentric s.dim))
      (same_dim_positive_realizationPoint X x y a b' h)
  · obtain ⟨s, w, hw⟩ := exists_positive_realizationPoint X z
    exact ⟨⟨s, w⟩, hw⟩

private theorem realizationPoint_positive_of_eq {X : SSet.{u}} {n : ℕ}
    (x : X.nonDegenerate n) (v : StdSimplex ℝ (Fin (n + 1))) (w : PositiveBarycentric n)
    (h : realizationPoint x.val v = realizationPoint x.val w.val) :
    ∀ j, 0 < v.weights j := by
  by_contra hv
  obtain ⟨q, θ, v', he, hd⟩ := restrict_to_positive_weights v
  have h' := realizationPoint_lower_stage X (hd hv) (X.map θ.op x.val) v'.val
  rw [realizationPoint_map, he, h] at h'
  exact positive_realizationPoint_not_lower_stage X x w h'

-- Weak Hausdorffness makes images of closed subsets of the compact
-- characteristic simplex closed in the realization.
private theorem isClosedMap_realizationPoint {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) :
    IsClosedMap (realizationPoint x) := by
  let : T2Space (StdSimplex ℝ (Fin (n + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let K : CompHaus.{u} := CompHaus.of (ULift.{u} (StdSimplex ℝ (Fin (n + 1))))
  let f : C(K, |X|) :=
    ⟨fun a ↦ realizationPoint x a.down,
      (continuous_realizationPoint x).comp continuous_uliftDown⟩
  let e : StdSimplex ℝ (Fin (n + 1)) ≃ₜ K := Homeomorph.ulift.symm
  exact ((isWeakHausdorff_realization X).isClosedMap K f).comp e.isClosedMap

/-- The characteristic map of a nondegenerate simplex embeds the positive
barycentric vectors as a subspace of the actual realization. -/
theorem isEmbedding_positive_realizationPoint {X : SSet.{u}} {n : ℕ}
    (x : X.nonDegenerate n) :
    IsEmbedding (fun w : PositiveBarycentric n ↦ realizationPoint x.val w.val) := by
  let f := realizationPoint x.val
  let A := Set.range (fun w : PositiveBarycentric n ↦ f w.val)
  let q := A.restrictPreimage f
  have hpre : f ⁻¹' A = {w | ∀ j, 0 < w.weights j} := by
    ext v
    constructor
    · rintro ⟨w, hw⟩
      exact realizationPoint_positive_of_eq x v w hw.symm
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  have hinj : Function.Injective q := by
    intro v w h
    obtain ⟨v', hv'⟩ := v.property
    obtain ⟨w', hw'⟩ := w.property
    have hv := realizationPoint_positive_of_eq x v.val v' hv'.symm
    have hw := realizationPoint_positive_of_eq x w.val w' hw'.symm
    have he := same_dim_positive_realizationPoint X x x ⟨v.val, hv⟩ ⟨w.val, hw⟩
      (congrArg Subtype.val h)
    have hpos : (⟨v.val, hv⟩ : PositiveBarycentric n) = ⟨w.val, hw⟩ := congrArg Prod.snd he
    exact Subtype.ext (congrArg (fun z : PositiveBarycentric n ↦ z.val) hpos)
  have hemb : IsClosedEmbedding q :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap
      ((continuous_realizationPoint x.val).restrictPreimage) hinj
      ((isClosedMap_realizationPoint x.val).restrictPreimage A)
  exact IsEmbedding.subtypeVal.comp
    (hemb.isEmbedding.comp (Homeomorph.setCongr hpre.symm).isEmbedding)

end
end HigherToposTheory
