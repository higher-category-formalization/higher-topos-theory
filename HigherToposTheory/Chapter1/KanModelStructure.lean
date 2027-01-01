module

public import HigherToposTheory.Chapter1.AllCofibrantLeftProper
public import HigherToposTheory.Chapter1.OrderedSimplex
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.RealizedWhitehead
public import HigherToposTheory.Chapter1.RealizedSimplexBoundaryCoordinates

import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import LeanFormalizations.Quasicategories.KanFibrationAnodyneBaseChange
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.Finset.Sort

/-!
# The original Kan model structure

[HTT Example A.2.7.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=846),
April 2017, printed pp. 828–829. We use the original geometric Kan–Quillen
model, identify the finite ordered horns and its three classes, and prove both
properness statements. The class names are used in HTT Remark A.2.7.4.
-/

public section

open CategoryTheory Category Limits MorphismProperty HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (anodyneExtensions_slicePullback_of_kanFibration)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The horn of an ordered simplex at its specified vertex. A simplex belongs
to it if it misses some vertex other than the specified vertex. -/
@[expose] def orderedHorn {J : Type u} [LinearOrder J] (j : J) : (orderedSimplex J).Subcomplex where
  obj n := {x | ∃ k, k ≠ j ∧ k ∉ Set.range (orderedSimplexEquiv n.unop x)}
  map {n m} f x hx := by
    obtain ⟨k, hkj, hk⟩ := hx
    refine ⟨k, hkj, ?_⟩
    change k ∉ Set.range (orderedSimplexEquiv m.unop ((orderedSimplex J).map f.unop.op x))
    rw [orderedSimplexEquiv_map (J := J) f.unop x]
    rintro ⟨a, ha⟩
    exact hk ⟨f.unop.toOrderHom a, ha⟩

/-- The missing-vertex condition spells out the union-of-images formula
in the source, for the actual ordered simplex. -/
theorem mem_orderedHorn_iff_range_union {J : Type u} [LinearOrder J] (j : J)
    {n : SimplexCategory} (x : (orderedSimplex J).obj (op n)) :
    x ∈ (orderedHorn j).obj (op n) ↔
      {j} ∪ Set.range (orderedSimplexEquiv n x) ≠ Set.univ := by
  classical
  change (∃ k, k ≠ j ∧ k ∉ Set.range (orderedSimplexEquiv n x)) ↔ _
  simp only [ne_eq, Set.eq_univ_iff_forall, not_forall, Set.mem_union,
    Set.mem_singleton_iff, not_or]

namespace KanModelStructure

/-- An increasing bijection gives the map between its actual ordered simplices. -/
@[expose] def orderedSimplexOrderIso {J K : Type u} [LinearOrder J] [LinearOrder K]
    (e : J ≃o K) : orderedSimplex J ≅ orderedSimplex K :=
  nerveFunctor.mapIso (Cat.isoOfEquiv (C := Cat.of J) (D := Cat.of K) e.equivalence e.left_inv e.right_inv
    (fun _ ↦ (Preorder.subsingleton_hom (α := J) _ _).elim _ _)
    (fun _ ↦ (Preorder.subsingleton_hom (α := K) _ _).elim _ _))

/-- In the standard simplex chart the ordered horn is the original simplicial
horn, with the vertex carried by the given increasing bijection. -/
theorem orderedHorn_preimage {J : Type u} [LinearOrder J] {n : ℕ}
    (e : ULift.{u} (Fin (n + 1)) ≃o J) (i : Fin (n + 1)) :
    (orderedHorn (e (ULift.up i))).preimage
      ((stdSimplex.isoNerve n).hom ≫ (orderedSimplexOrderIso e).hom) = horn n i := by
  ext m x
  change (((stdSimplex.isoNerve n).hom ≫ (orderedSimplexOrderIso e).hom).app m x) ∈
    (orderedHorn (e (ULift.up i))).obj m ↔ x ∈ (horn n i).obj m
  let y := ((stdSimplex.isoNerve n).hom ≫ (orderedSimplexOrderIso e).hom).app m x
  change (∃ j, j ≠ e (ULift.up i) ∧ j ∉ Set.range (orderedSimplexEquiv m.unop y)) ↔ _
  have happ (a : Fin (m.unop.len + 1)) :
      orderedSimplexEquiv m.unop y a = e (ULift.up (stdSimplex.asOrderHom x a)) := rfl
  have he : Function.Bijective (fun a : Fin (n + 1) ↦ e (ULift.up a)) :=
    e.toEquiv.bijective.comp Equiv.ulift.symm.bijective
  obtain ⟨d⟩ := m
  obtain ⟨d⟩ := d
  rw [mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨j, hj, hJ⟩
    obtain ⟨a, rfl⟩ := he.2 j
    refine ⟨a, fun ha ↦ hj (congrArg (fun b ↦ e (ULift.up b)) ha), ?_⟩
    rintro ⟨k, hk⟩
    exact hJ ⟨k, (happ k).trans (congrArg (fun b ↦ e (ULift.up b)) hk)⟩
  · rintro ⟨a, ha, hA⟩
    refine ⟨e (ULift.up a), fun hj ↦ ha (he.1 hj), ?_⟩
    rintro ⟨k, hk⟩
    exact hA ⟨k, he.1 ((happ k).symm.trans hk)⟩

/-- Every nonempty finite ordered simplex has a standard chart carrying its
specified horn to the standard horn. -/
theorem exists_standard_orderedHorn_chart {J : Type u} [LinearOrder J] [Finite J] (j : J) :
    ∃ (n : ℕ) (i : Fin (n + 1)) (e : (Δ[n] : SSet.{u}) ≅ orderedSimplex J),
      (orderedHorn j).preimage e.hom = horn n i := by
  let := Fintype.ofFinite J
  have hpos : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card J = n + 1 := ⟨Fintype.card J - 1, by omega⟩
  let e : ULift.{u} (Fin (n + 1)) ≃o J :=
    ULift.orderIso.trans (Fintype.orderIsoFinOfCardEq J hn)
  let i := (e.symm j).down
  refine ⟨n, i, stdSimplex.isoNerve n ≪≫ orderedSimplexOrderIso e, ?_⟩
  have hj : e (ULift.up i) = j := e.apply_symm_apply j
  rw [← hj]
  exact orderedHorn_preimage e i

/-- The geometric horn consists of the points for which a coordinate
other than the one opposite the omitted face vanishes. -/
theorem range_realizedHorn (n : ℕ) (i : Fin (n + 1)) :
    Set.range (toTop.map (horn.{u} n i).ι) =
      ⦋n⦌.toTopHomeo ⁻¹' {w | ∃ j, j ≠ i ∧ w.weights j = 0} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint y
    obtain ⟨j, hji, hj⟩ := (mem_horn_iff_notMem_range x.val i).1 x.property
    change ∃ j, j ≠ i ∧
      (⦋n⦌.toTopHomeo (toTop.map _ (realizationPoint x w))).weights j = 0
    rw [realizationPoint_naturality]
    change ∃ j, j ≠ i ∧
      (⦋n⦌.toTopHomeo (realizationPoint x.val w)).weights j = 0
    rw [realizationPoint_stdSimplex]
    exact ⟨j, hji, Finsupp.mapDomain_of_notMem_range _ _ hj⟩
  · rintro ⟨j, hji, hj⟩
    cases n with
    | zero =>
      let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact (hji (Subsingleton.elim _ _)).elim
    | succ n =>
      have h : z ∈ Set.range (toTop.map (SSet.stdSimplex.δ j)) := by
        rw [RealizedSimplexBoundaryCoordinates.range_coface]
        exact hj
      obtain ⟨y, rfl⟩ := h
      refine ⟨toTop.map (horn.ι i j hji) y, ?_⟩
      rw [← toTop.map_comp_apply, horn.ι_ι]

/-- The realized horn is the stated subspace, via its original inclusion
and the standard ambient simplex chart. -/
def realizedHornHomeo (n : ℕ) (i : Fin (n + 1)) :
    toTop.obj (horn.{u} n i : SSet.{u}) ≃ₜ
      {w : Convexity.StdSimplex ℝ (Fin (n + 1)) // ∃ j, j ≠ i ∧ w.weights j = 0} := by
  let a := (horn.{u} n i).ι
  let e := ⦋n⦌.toTopHomeo.{u}
  let f (y : toTop.obj (horn.{u} n i : SSet.{u})) :
      {w : Convexity.StdSimplex ℝ (Fin (n + 1)) // ∃ j, j ≠ i ∧ w.weights j = 0} :=
    ⟨e (toTop.map a y), by
      change toTop.map a y ∈ e ⁻¹' {w | ∃ j, j ≠ i ∧ w.weights j = 0}
      rw [← range_realizedHorn]
      exact Set.mem_range_self y⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ RealizedBooleanCube.injective_realization a
      (e.injective (congrArg Subtype.val h)), ?_⟩
    intro t
    have ht : e.symm t.val ∈ Set.range (toTop.map a) := by
      rw [range_realizedHorn, Set.mem_preimage, Homeomorph.apply_symm_apply]
      exact t.property
    obtain ⟨y, hy⟩ := ht
    exact ⟨y, Subtype.ext ((congrArg e hy).trans (e.apply_symm_apply _))⟩
  let := compactSpace_realization (horn.{u} n i : SSet.{u})
  let : T2Space (Convexity.StdSimplex ℝ (Fin (n + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((e.continuous.comp (toTop.map a).hom.continuous).subtype_mk _)

/-- This homeomorphism uses the actual inclusion on every realized point. -/
theorem realizedHornHomeo_apply (n : ℕ) (i : Fin (n + 1))
    (z : toTop.obj (horn.{u} n i : SSet.{u})) :
    (realizedHornHomeo n i z).val = ⦋n⦌.toTopHomeo (toTop.map (horn.{u} n i).ι z) := by
  rfl

local instance originalKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- Cofibrations of the original Kan model are exactly the pointwise
injective morphisms. -/
theorem cofibration_iff_injective {A B : SSet.{u}} (f : A ⟶ B) :
    Cofibration f ↔ ∀ n : SimplexCategory, Function.Injective (f.app (op n)) := by
  rw [SSet.modelCategoryQuillen.cofibration_iff, NatTrans.mono_iff_mono_app]
  constructor
  · intro h n
    exact (mono_iff_injective (f.app (op n))).1 (h _)
  · intro h n
    exact (mono_iff_injective (f.app n)).2 (h n.unop)

/-- Fibrations of the original Kan model lift against every positive-dimensional
horn inclusion. -/
theorem fibration_iff_horn {A B : SSet.{u}} (f : A ⟶ B) :
    Fibration f ↔ ∀ (n : ℕ) (j : Fin (n + 2)), HasLiftingProperty (horn (n + 1) j).ι f := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  constructor
  · intro h n j
    exact h _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) j)
  · intro h X Y i hi
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
    obtain ⟨n, ⟨j⟩⟩ := hi
    exact h n j

/-- The weak equivalence criterion holds for the original realization map,
including its actual forward map in the homotopy equivalence. -/
theorem weakEquivalence_iff_realizationHomotopyEquiv {A B : SSet.{u}} (f : A ⟶ B) :
    WeakEquivalence f ↔ ∃ e : ContinuousMap.HomotopyEquiv (toTop.obj A) (toTop.obj B),
      e.toFun = (toTop.map f).hom := by
  rw [HomotopicalAlgebra.weakEquivalence_iff]
  change simplicialGeometricWeakEquivalences f ↔ _
  constructor
  · intro hf
    exact ⟨realizedWhitehead (toTop.map f) hf, realizedWhitehead_toFun _ hf⟩
  · rintro ⟨e, he⟩
    change IsWeakHomotopyEquivalence (toTop.map f).hom
    rw [← he]
    obtain ⟨ha⟩ := e.left_inv
    obtain ⟨hb⟩ := e.right_inv
    exact isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun ha hb

/-- The bounded generating families of the original model exhibit its
combinatoriality. The left classes are the saturations of the actual
boundary inclusions and the actual horns, respectively. -/
theorem combinatorial :
    IsLocallyPresentable.{u} SSet.{u} ∧
      IsSmall.{u} SSet.modelCategoryQuillen.I.{u} ∧ IsSmall.{u} SSet.modelCategoryQuillen.J.{u} ∧
      cofibrations SSet.{u} = weakSaturation.{u} SSet.modelCategoryQuillen.I ∧
      trivialCofibrations SSet.{u} = weakSaturation.{u} SSet.modelCategoryQuillen.J := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} SSet.modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, ← SSet.rlp_monomorphisms,
      ← SSet.modelCategoryQuillen.cofibrations_eq]
    rw [cofibrations_rlp, trivialFibrations_llp]
  · rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable,
      ← SSet.modelCategoryQuillen.fibrations_eq, fibrations_llp]

/-- The original Kan model is left proper. -/
theorem leftProper : IsLeftProper SSet.{u} :=
  isLeftProper_of_all_cofibrant _ fun X ↦
    (SSet.modelCategoryQuillen.cofibration_iff (initial.to X)).2 inferInstance

private theorem weakEquivalence_pullback_snd {A X Y : SSet.{u}} (q : A ⟶ Y) (p : X ⟶ Y)
    [Fibration p] [WeakEquivalence q] : WeakEquivalence (pullback.snd q p) := by
  let d := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) q
  have hi := (mem_trivialCofibrations_iff d.i).1 d.hi
  let : WeakEquivalence d.i := hi.2
  have hr : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  let L := Over.pullback p
  let a : Over.mk q ⟶ Over.mk d.p := Over.homMk d.i d.fac
  let b : Over.mk d.p ⟶ Over.mk (𝟙 Y) := Over.homMk d.p (comp_id _)
  let m : Over.mk q ⟶ Over.mk (𝟙 Y) := Over.homMk q (comp_id _)
  have hm : a ≫ b = m := Over.OverMorphism.ext d.fac
  have ha : anodyneExtensions d.i :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences d.i).2
      ⟨(SSet.modelCategoryQuillen.cofibration_iff _).1 hi.1, (weakEquivalence_iff _).1 hi.2⟩
  have hLa : WeakEquivalence (L.map a).left := (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_slicePullback_of_kanFibration p a ha))
  have hLb : WeakEquivalence (L.map b).left := by
    have hb : trivialFibrations SSet.{u} d.p :=
      (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 d.hp, hr⟩
    have hPb : trivialFibrations SSet.{u} (pullback.snd d.p p) := by
      rw [← cofibrations_rlp] at hb ⊢
      exact (cofibrations SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback d.p p) hb
    apply (weakEquivalence_postcomp_iff (L.map b).left (pullback.snd (𝟙 Y) p)).1
    rw [show (L.map b).left ≫ pullback.snd (𝟙 Y) p = pullback.snd d.p p from Over.w _]
    exact (mem_trivialFibrations_iff _).1 hPb |>.2
  let : WeakEquivalence (L.map a).left := hLa
  let : WeakEquivalence (L.map b).left := hLb
  have hLm : WeakEquivalence (L.map m).left := by
    rw [← hm, L.map_comp, Over.comp_left]
    infer_instance
  let : WeakEquivalence (L.map m).left := hLm
  have hproj : (L.map m).left ≫ pullback.snd (𝟙 Y) p = pullback.snd q p := Over.w _
  rw [← hproj]
  infer_instance

/-- Every base change of a weak equivalence along an original Kan
fibration is a weak equivalence, over arbitrary simplicial bases. -/
theorem rightProper : IsRightProper SSet.{u} := by
  apply (isRightProper_iff _).2
  intro X' Y' X Y p' q' q p sq hp hq
  have : WeakEquivalence (pullback.snd q p) := weakEquivalence_pullback_snd q p
  rw [← sq.isoPullback_hom_snd]
  infer_instance

end KanModelStructure

end

end HigherToposTheory
