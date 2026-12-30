module

public import HigherToposTheory.Chapter5.SimplicialHomotopyAction
public import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
public import HigherToposTheory.Chapter1.RealizationCompactlyGenerated
public import HigherToposTheory.Chapter1.RealizedBooleanCube
public import HigherToposTheory.Chapter1.RelativeKanHomotopy
public import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
public import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import all HigherToposTheory.Chapter1.RealizationCompactlyGenerated
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import HigherToposTheory.Chapter2.SimplicialFactorizations
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Simplicial mapping telescopes of pointed homotopy idempotents

This file constructs the simplicial mapping telescope of an endomorphism `g : Z ⟶ Z`
of a Kan complex `Z`, and proves the two key properties used in the Wall finiteness
obstruction counterexample for [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440):

1. **Retract domination (`retract_rawTelescope_of_pointedIdempotent`):** If `|Z|` is
   path-connected and `g` is a pointed homotopy idempotent (`H : SSet.Homotopy g (g ≫ g)`
   fixed at a vertex `z`), then the sequential colimit `rawTelescope Z g` (which is already
   a Kan complex) is a retract of `Z` in `KanHomotopyCategory`.
2. **Equivariant homology splitting (`coverChainComplex_homology_rawTelescope_iso`):**
   If `α : Z ⟶ BG G` satisfies `g ≫ α = α` strictly and `H` lives over `α`, then `α`
   descends to `α_raw : rawTelescope Z g ⟶ BG G`, and for every `k : ℕ` the `ℤ[G]`-module
   `(coverChainComplex α_raw).homology k` is isomorphic to the image of the induced
   idempotent `HomologicalComplex.homologyMap (coverChainComplexEndo g α hα) k`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial Topology

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Part 1: Closed embeddings and compact factorization for sequential colimits -/

section RealizationClosedEmbedding

/-- Every simplicial realization is T₁ (points are closed). -/
theorem t1Space_realization (X : SSet.{u}) : T1Space |X| := by
  constructor
  intro x
  let K : CompHaus.{u} := CompHaus.of (ULift.{u} PUnit)
  let f : C(K, |X|) := ContinuousMap.const K x
  have hrange : Set.range f = {x} := by
    ext y
    simp only [Set.mem_range, Set.mem_singleton_iff, f, ContinuousMap.const_apply]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨ULift.up PUnit.unit, h.symm⟩⟩
  rw [← hrange]
  exact isWeakHausdorff_realization X K f

/-- The realization of any monomorphism of simplicial sets is a closed embedding. -/
theorem isClosedEmbedding_realization {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Topology.IsClosedEmbedding (toTop.map f).hom := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (toTop.map f).hom.continuous (RealizedBooleanCube.injective_realization f) ?_
  intro C hC
  apply (TopCat.isClosed_iff_of_isColimit _
    (isColimitOfPreserves toTop (denseAtUliftYoneda B)) _).mpr
  intro j
  let s : (Δ[j.left.len] : SSet.{u}) ⟶ B := j.hom
  let R : B.Subcomplex := Subcomplex.range f
  let S : (Δ[j.left.len] : SSet.{u}).Subcomplex := R.preimage s
  have : SSet.Finite (S : SSet.{u}) := inferInstance
  let : CompactSpace |(S : SSet.{u})| := compactSpace_realization (S : SSet.{u})
  have : T2Space (Convexity.StdSimplex ℝ (Fin (j.left.len + 1))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space |(Δ[j.left.len] : SSet.{u})| := j.left.toTopHomeo.symm.t2Space
  have hfac : Subcomplex.range (S.ι ≫ s) ≤ R := by
    intro d x hx
    obtain ⟨u, rfl⟩ := hx
    exact u.2
  have : IsIso (Subcomplex.toRange f) := isIso_of_mono_of_epi _
  let q : (S : SSet.{u}) ⟶ A := Subcomplex.lift (S.ι ≫ s) hfac ≫ inv (Subcomplex.toRange f)
  have hqf : q ≫ f = S.ι ≫ s := by
    dsimp only [q]
    calc (Subcomplex.lift (S.ι ≫ s) hfac ≫ inv (Subcomplex.toRange f)) ≫ f
        = Subcomplex.lift (S.ι ≫ s) hfac ≫ inv (Subcomplex.toRange f) ≫
            Subcomplex.toRange f ≫ R.ι := by
          rw [Category.assoc, Subcomplex.toRange_ι f]
      _ = S.ι ≫ s := by
          rw [IsIso.inv_hom_id_assoc, Subcomplex.lift_ι]
  have hset : (toTop.map s).hom ⁻¹' ((toTop.map f).hom '' C) =
      (toTop.map S.ι).hom '' ((toTop.map q).hom ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨a, haC, hya⟩
      obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint y
      have hya' : toTop.map f a = realizationPoint (s.app (op ⦋m⦌) x) w := by
        change (toTop.map f).hom a = _
        rw [hya]
        exact realizationPoint_naturality s x w
      have hmemR : realizationPoint (s.app (op ⦋m⦌) x) w ∈ Set.range (toTop.map R.ι) := by
        refine ⟨toTop.map (Subcomplex.toRange f) a, ?_⟩
        rw [← toTop.map_comp_apply, Subcomplex.toRange_ι, hya']
      have hnotR : ¬ outsideOnChart R (s.app (op ⦋m⦌) x) w := by
        intro hout
        obtain ⟨r, hr⟩ := hmemR
        obtain ⟨m', rx, w', rfl⟩ := exists_realizationPoint r
        have h1 : realizedOutside R (realizationPoint (s.app (op ⦋m⦌) x) w) ∈ trueLocus :=
          (realizedOutside_realizationPoint R _ w).mpr hout
        rw [← hr, realizationPoint_naturality, realizedOutside_realizationPoint] at h1
        rcases h1 with ⟨k, θ, hnot, _⟩
        exact hnot (R.map θ.op rx.2)
      have hnotS : ¬ outsideOnChart S x w := by
        rintro ⟨k, θ, hnot, hpos⟩
        apply hnotR
        refine ⟨k, θ, ?_, hpos⟩
        intro hmem
        apply hnot
        have hnat := congrArg (fun φ : (Δ[j.left.len] : SSet.{u}).obj (op ⦋m⦌) ⟶
            B.obj (op ⦋k⦌) ↦ φ x) (s.naturality θ.op)
        change ((Δ[j.left.len] : SSet.{u}).map θ.op ≫ s.app (op ⦋k⦌)) x ∈ R.obj (op ⦋k⦌)
        rw [hnat]
        exact hmem
      obtain ⟨u, hu⟩ := range_of_not_outsideOnChart S x w hnotS
      refine ⟨u, ?_, hu⟩
      change toTop.map q u ∈ C
      have hfa : toTop.map f (toTop.map q u) = toTop.map f a := by
        rw [← toTop.map_comp_apply, hqf, toTop.map_comp_apply, hu, hya]
      rw [RealizedBooleanCube.injective_realization f hfa]
      exact haC
    · rintro ⟨u, huC, rfl⟩
      refine ⟨toTop.map q u, huC, ?_⟩
      change toTop.map f (toTop.map q u) = toTop.map s (toTop.map S.ι u)
      rw [← toTop.map_comp_apply, hqf, toTop.map_comp_apply]
  change IsClosed ((toTop.map s).hom ⁻¹' ((toTop.map f).hom '' C))
  rw [hset]
  have hcomp : IsCompact ((toTop.map q).hom ⁻¹' C) :=
    (hC.preimage (toTop.map q).hom.continuous).isCompact
  exact (hcomp.image (toTop.map S.ι).hom.continuous).isClosed

/-- Universe-lifted natural numbers as a small filtered preorder category. -/
structure NatIdx : Type u where
  /-- The underlying natural number. -/
  val : ℕ

instance : LinearOrder NatIdx.{u} :=
  LinearOrder.lift' NatIdx.val (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg NatIdx.mk h)

lemma NatIdx.le_iff (i j : NatIdx.{u}) : i ≤ j ↔ i.val ≤ j.val := Iff.rfl

instance : CategoryTheory.IsFiltered NatIdx.{u} :=
  { cocone_objs := fun i j ↦
      ⟨⟨max i.val j.val⟩,
        homOfLE ((NatIdx.le_iff _ _).2 (le_max_left i.val j.val)),
        homOfLE ((NatIdx.le_iff _ _).2 (le_max_right i.val j.val)), trivial⟩
    cocone_maps := fun _ j _ _ ↦ ⟨j, 𝟙 j, Subsingleton.elim _ _⟩
    nonempty := ⟨⟨0⟩⟩ }

/-- Helper: `d`-step composite `obj i ⟶ obj (i + d)` in a sequential diagram. -/
@[expose] def natSeqStep {C : Type*} [Category C] (obj : ℕ → C)
    (step : ∀ n, obj n ⟶ obj (n + 1)) (i : ℕ) : ∀ d : ℕ, obj i ⟶ obj (i + d) :=
  Nat.rec (motive := fun d ↦ obj i ⟶ obj (i + d)) (𝟙 (obj i))
    (fun d prev ↦ prev ≫ step (i + d))

@[simp]
lemma natSeqStep_zero {C : Type*} [Category C] (obj : ℕ → C)
    (step : ∀ n, obj n ⟶ obj (n + 1)) (i : ℕ) :
    natSeqStep obj step i 0 = 𝟙 (obj i) := by rfl

@[simp]
lemma natSeqStep_succ {C : Type*} [Category C] (obj : ℕ → C)
    (step : ∀ n, obj n ⟶ obj (n + 1)) (i d : ℕ) :
    natSeqStep obj step i (d + 1) = natSeqStep obj step i d ≫ step (i + d) := by rfl

/-- Helper: morphisms in a sequential diagram `ℕ → C`. -/
@[expose] def natSeqMap {C : Type*} [Category C] (obj : ℕ → C) (step : ∀ n, obj n ⟶ obj (n + 1))
    {i j : ℕ} (h : i ≤ j) : obj i ⟶ obj j :=
  natSeqStep obj step i (j - i) ≫ eqToHom (congrArg obj (Nat.add_sub_of_le h))

lemma natSeqMap_eq {C : Type*} [Category C] (obj : ℕ → C) (step : ∀ n, obj n ⟶ obj (n + 1))
    {i j : ℕ} (h : i ≤ j) (d : ℕ) (hd : i + d = j) :
    natSeqMap obj step h = natSeqStep obj step i d ≫ eqToHom (congrArg obj hd) := by
  unfold natSeqMap
  have aux : ∀ {k : ℕ} (hk : i + k = j) (hkeq : k = d),
      natSeqStep obj step i k ≫ eqToHom (congrArg obj hk) =
        natSeqStep obj step i d ≫ eqToHom (congrArg obj hd) := by
    rintro _ _ rfl
    rfl
  exact aux (Nat.add_sub_of_le h) (by omega)

@[simp]
lemma natSeqMap_refl {C : Type*} [Category C] (obj : ℕ → C) (step : ∀ n, obj n ⟶ obj (n + 1))
    (i : ℕ) : natSeqMap obj step (le_refl i) = 𝟙 (obj i) := by
  rw [natSeqMap_eq obj step (le_refl i) 0 (Nat.add_zero i), natSeqStep_zero, eqToHom_refl,
    Category.comp_id]

@[simp]
lemma natSeqMap_succ {C : Type*} [Category C] (obj : ℕ → C) (step : ∀ n, obj n ⟶ obj (n + 1))
    {i j : ℕ} (h : i ≤ j) :
    natSeqMap obj step (Nat.le_succ_of_le h) = natSeqMap obj step h ≫ step j := by
  have hd : i + (j - i) = j := Nat.add_sub_of_le h
  rw [natSeqMap_eq obj step (Nat.le_succ_of_le h) ((j - i) + 1) (by omega),
    natSeqMap_eq obj step h (j - i) hd]
  have aux : ∀ (d : ℕ) (hd' : i + d = j),
      natSeqStep obj step i (d + 1) ≫ eqToHom (congrArg obj (by omega : i + (d + 1) = j + 1)) =
        (natSeqStep obj step i d ≫ eqToHom (congrArg obj hd')) ≫ step j := by
    rintro d rfl
    simp [natSeqStep_succ]
  exact aux (j - i) hd

lemma natSeqMap_comp {C : Type*} [Category C] (obj : ℕ → C) (step : ∀ n, obj n ⟶ obj (n + 1))
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    natSeqMap obj step hij ≫ natSeqMap obj step hjk = natSeqMap obj step (le_trans hij hjk) := by
  induction hjk with
  | refl => simp
  | @step m h' ih =>
    have hm : j ≤ m := h'
    rw [natSeqMap_succ (h := hm), ← Category.assoc, ih, natSeqMap_succ (h := le_trans hij hm)]

/-- Helper: build a sequential diagram `NatIdx.{u} ⥤ C` from objects and successor maps. -/
abbrev natSeqFunctor {C : Type*} [Category C] (obj : ℕ → C)
    (step : ∀ n, obj n ⟶ obj (n + 1)) : NatIdx.{u} ⥤ C where
  obj n := obj n.val
  map {i j} h := natSeqMap obj step ((NatIdx.le_iff i j).1 (leOfHom h))
  map_id i := natSeqMap_refl obj step i.val
  map_comp {i j k} f g :=
    (natSeqMap_comp obj step ((NatIdx.le_iff i j).1 (leOfHom f))
      ((NatIdx.le_iff j k).1 (leOfHom g))).symm

@[simp]
lemma natSeqFunctor_obj {C : Type*} [Category C] (obj : ℕ → C)
    (step : ∀ n, obj n ⟶ obj (n + 1)) (n : ℕ) :
    (natSeqFunctor.{u} obj step).obj ⟨n⟩ = obj n := by rfl

lemma natSeqFunctor_map_succ {C : Type*} [Category C] (obj : ℕ → C)
    (step : ∀ n, obj n ⟶ obj (n + 1)) (n : ℕ) :
    (natSeqFunctor.{u} obj step).map
      (homOfLE (show (⟨n⟩ : NatIdx.{u}) ≤ ⟨n + 1⟩ from Nat.le_succ n)) =
      step n := by
  change natSeqMap obj step (Nat.le_succ n) = step n
  rw [natSeqMap_succ (h := le_refl n), natSeqMap_refl, Category.id_comp]

lemma natSeqMap_mono {C : Type*} [Category C] (obj : ℕ → C)
    (step : ∀ n, obj n ⟶ obj (n + 1)) (hstep : ∀ n, Mono (step n))
    {a b : ℕ} (h : a ≤ b) :
    Mono (natSeqMap obj step h) := by
  induction h with
  | refl => rw [natSeqMap_refl]; infer_instance
  | @step m h' ih =>
    rw [natSeqMap_succ]
    have := ih
    have := hstep m
    exact mono_comp _ _

lemma natSeqFunctor_map_mono {C : Type*} [Category C] (obj : ℕ → C)
    (step : ∀ n, obj n ⟶ obj (n + 1)) (hstep : ∀ n, Mono (step n))
    {i j : NatIdx.{u}} (h : i ⟶ j) :
    Mono ((natSeqFunctor.{u} obj step).map h) :=
  natSeqMap_mono obj step hstep ((NatIdx.le_iff i j).1 (leOfHom h))

/-- In `SSet`, every leg of a sequential colimit of monomorphisms is a monomorphism. -/
theorem mono_colimit_ι_natSeq (obj : ℕ → SSet.{u}) (step : ∀ n, obj n ⟶ obj (n + 1))
    (hstep : ∀ n, Mono (step n)) (n : ℕ) :
    Mono (colimit.ι (natSeqFunctor.{u} obj step) ⟨n⟩) := by
  let F := natSeqFunctor.{u} obj step
  have : ∀ d : SimplexCategoryᵒᵖ, Mono ((colimit.ι F ⟨n⟩).app d) := by
    intro d
    rw [mono_iff_injective]
    intro x y hxy
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    let e : (colimit F).obj d ≅ colimit (F ⋙ ev) := preservesColimitIso ev F
    have hxy' : colimit.ι (F ⋙ ev) ⟨n⟩ x = colimit.ι (F ⋙ ev) ⟨n⟩ y := by
      have h1 := congrArg e.hom hxy
      have hι := ι_preservesColimitIso_hom ev F ⟨n⟩
      change (ev.map (colimit.ι F ⟨n⟩) ≫ e.hom) x = (ev.map (colimit.ι F ⟨n⟩) ≫ e.hom) y at h1
      rwa [hι] at h1
    obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.colimit_eq_iff (F := F ⋙ ev)).1 hxy'
    have hfeq : f = g := Subsingleton.elim _ _
    subst hfeq
    have : Mono (F.map f) := natSeqFunctor_map_mono obj step hstep f
    have hinj : Function.Injective ((F.map f).app d) :=
      (mono_iff_injective _).1 (inferInstance : Mono ((F.map f).app d))
    exact hinj hfg
  exact NatTrans.mono_of_mono_app _

/-- Every continuous map from a compact space into the realization of a sequential
colimit of monomorphisms in `SSet` factors through a finite stage. -/
theorem exists_stage_factorization_of_compact (obj : ℕ → SSet.{u})
    (step : ∀ n, obj n ⟶ obj (n + 1)) (hstep : ∀ n, Mono (step n))
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (φ : C(K, |colimit (natSeqFunctor.{u} obj step)|)) :
    ∃ (N : ℕ) (ψ : C(K, |obj N|)),
      (toTop.map (colimit.ι (natSeqFunctor.{u} obj step) ⟨N⟩)).hom.comp ψ = φ := by
  let F := natSeqFunctor.{u} obj step
  let e : ∀ n : ℕ, C(|obj n|, |colimit F|) :=
    fun n ↦ (toTop.map (colimit.ι F ⟨n⟩)).hom
  have hemb : ∀ n : ℕ, Topology.IsClosedEmbedding (e n) := fun n ↦ by
    have := mono_colimit_ι_natSeq obj step hstep n
    exact isClosedEmbedding_realization (colimit.ι F ⟨n⟩)
  have hmono_range : ∀ {a b : ℕ}, a ≤ b → Set.range (e a) ⊆ Set.range (e b) := by
    intro a b hab y hy
    obtain ⟨x, rfl⟩ := hy
    let f : (⟨a⟩ : NatIdx.{u}) ⟶ ⟨b⟩ := homOfLE ((NatIdx.le_iff.{u} ⟨a⟩ ⟨b⟩).2 hab)
    refine ⟨toTop.map (F.map f) x, ?_⟩
    change toTop.map (colimit.ι F ⟨b⟩) (toTop.map (F.map f) x) =
      toTop.map (colimit.ι F ⟨a⟩) x
    rw [← toTop.map_comp_apply, colimit.w F f]
  have hcolimTop : IsColimit (toTop.mapCocone (colimit.cocone F)) :=
    isColimitOfPreserves toTop (colimit.isColimit F)
  have hcover : ∀ z : |colimit F|, ∃ m : ℕ, z ∈ Set.range (e m) := by
    intro z
    have hcolimType : IsColimit ((forget TopCat.{u}).mapCocone
        (toTop.mapCocone (colimit.cocone F))) :=
      isColimitOfPreserves (forget TopCat.{u}) hcolimTop
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hcolimType z
    exact ⟨j.val, x, hx⟩
  suffices hN : ∃ N : ℕ, Set.range φ ⊆ Set.range (e N) by
    obtain ⟨N, hN⟩ := hN
    have hex : ∀ k : K, ∃ x : |obj N|, e N x = φ k := fun k ↦ hN ⟨k, rfl⟩
    choose ψfun hψfun using hex
    have hcont : Continuous ψfun := by
      rw [(hemb N).isInducing.continuous_iff]
      convert φ.continuous using 1
      funext k
      exact hψfun k
    exact ⟨N, ⟨ψfun, hcont⟩, ContinuousMap.ext hψfun⟩
  by_contra hno
  push Not at hno
  have hstep_pick : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∃ k : K, φ k ∉ Set.range (e n) ∧ φ k ∈ Set.range (e m) := by
    intro n
    obtain ⟨_, ⟨k, rfl⟩, hnot⟩ := Set.not_subset.1 (hno n)
    obtain ⟨m, hm⟩ := hcover (φ k)
    have hlt : n < m := by
      by_contra hle
      exact hnot (hmono_range (Nat.le_of_not_lt hle) hm)
    exact ⟨m, hlt, k, hnot, hm⟩
  -- Build a strictly increasing sequence `n : ℕ → ℕ` and points `y j = φ (k j) ∈ im(n (j+1)) \ im(n j)`.
  let build : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ (hstep_pick prev).choose)
  have hlt_build : ∀ j : ℕ, build j < build (j + 1) := fun j ↦ (hstep_pick (build j)).choose_spec.1
  have hge_id : ∀ j : ℕ, j ≤ build j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hlt_build j))
  have hmono_build : Monotone build := monotone_nat_of_le_succ fun j ↦ le_of_lt (hlt_build j)
  let kseq : ℕ → K := fun j ↦ (hstep_pick (build j)).choose_spec.2.choose
  let y : ℕ → |colimit F| := fun j ↦ φ (kseq j)
  have hy_not : ∀ j : ℕ, y j ∉ Set.range (e (build j)) :=
    fun j ↦ (hstep_pick (build j)).choose_spec.2.choose_spec.1
  have hy_mem : ∀ j : ℕ, y j ∈ Set.range (e (build (j + 1))) :=
    fun j ↦ (hstep_pick (build j)).choose_spec.2.choose_spec.2
  have hy_inj : Function.Injective y := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have h1 : y i ∈ Set.range (e (build j)) :=
        hmono_range (hmono_build (Nat.succ_le_of_lt hlt)) (hy_mem i)
      rw [hij] at h1
      exact hy_not j h1
    · rfl
    · exfalso
      have h1 : y j ∈ Set.range (e (build i)) :=
        hmono_range (hmono_build (Nat.succ_le_of_lt hgt)) (hy_mem j)
      rw [← hij] at h1
      exact hy_not i h1
  -- Every subset of `Set.range y` is closed in `|colimit F|`.
  have hclosed_sub : ∀ S : Set |colimit F|, S ⊆ Set.range y → IsClosed S := by
    intro S hS
    apply (TopCat.isClosed_iff_of_isColimit _ hcolimTop S).mpr
    intro m
    let : T1Space |obj m.val| := t1Space_realization (obj m.val)
    have hfin : (e m.val ⁻¹' S).Finite := by
      have hsub : e m.val ⁻¹' S ⊆ e m.val ⁻¹' (y '' (Finset.range m.val : Set ℕ)) := by
        intro x hx
        obtain ⟨j, hj⟩ := hS hx
        have hlt : j < m.val := by
          by_contra hge
          have hle : m.val ≤ build j := le_trans (Nat.le_of_not_lt hge) (hge_id j)
          exact hy_not j (hmono_range hle ⟨x, hj.symm⟩)
        exact ⟨j, Finset.mem_range.2 hlt, hj⟩
      exact ((Finset.finite_toSet _).image y).preimage (hemb m.val).injective.injOn |>.subset hsub
    exact hfin.isClosed
  -- `Set.range y` is a closed subset of the compact set `Set.range φ`, hence compact,
  -- yet covered by disjoint open sets `(Set.range y \ {y j})ᶜ`.
  have hcomp_y : IsCompact (Set.range y) :=
    (isCompact_range φ.continuous).of_isClosed_subset
      (hclosed_sub (Set.range y) subset_rfl)
      (by rintro _ ⟨j, rfl⟩; exact ⟨kseq j, rfl⟩)
  let U : ℕ → Set |colimit F| := fun j ↦ (Set.range y \ {y j})ᶜ
  have hUopen : ∀ j, IsOpen (U j) := fun j ↦
    (hclosed_sub _ Set.sdiff_subset).isOpen_compl
  have hUcov : Set.range y ⊆ ⋃ j, U j := by
    rintro _ ⟨j, rfl⟩
    exact Set.mem_iUnion.2 ⟨j, fun h ↦ h.2 rfl⟩
  obtain ⟨t, ht⟩ := hcomp_y.elim_finite_subcover U hUopen hUcov
  let N : ℕ := t.sup id + 1
  have hmemN : y N ∈ ⋃ j ∈ t, U j := ht ⟨N, rfl⟩
  simp only [Set.mem_iUnion, exists_prop] at hmemN
  obtain ⟨j, hj, hU⟩ := hmemN
  have hne : y N ≠ y j := fun h ↦ by
    have heq : N = j := hy_inj h
    have hle : j ≤ t.sup id := Finset.le_sup (f := id) hj
    omega
  exact hU ⟨⟨N, rfl⟩, hne⟩

end RealizationClosedEmbedding

/-! ### Part 2: Mapping cylinder and finite telescope stages -/

section MappingCylinder

variable {Z Y : SSet.{u}} (g : Z ⟶ Y)

/-- The mapping cylinder of `g : Z ⟶ Y`, gluing `Z ⊗ Δ[1]` to `Y` along `ι₁` via `g`. -/
def mappingCylinder : SSet.{u} :=
  pushout (SSet.ι₁ (X := Z)) g

/-- Inclusion of the cylinder `Z ⊗ Δ[1]` into `mappingCylinder g`. -/
def cylInl : Z ⊗ Δ[1] ⟶ mappingCylinder g :=
  pushout.inl (SSet.ι₁ (X := Z)) g

/-- Inclusion of the target copy `Y` into `mappingCylinder g`. -/
def cylInr : Y ⟶ mappingCylinder g :=
  pushout.inr (SSet.ι₁ (X := Z)) g

/-- Inclusion of the source copy `Z` at `0` into `mappingCylinder g`. -/
def cylLeft : Z ⟶ mappingCylinder g :=
  SSet.ι₀ ≫ cylInl g

/-- The time-one pushout square defining the simplicial mapping cylinder. -/
theorem mappingCylinder_isPushout :
    IsPushout (SSet.ι₁ (X := Z)) g (cylInl g) (cylInr g) := by
  exact IsPushout.of_hasPushout (SSet.ι₁ (X := Z)) g

@[reassoc]
theorem ι₀_comp_cylInl : SSet.ι₀ ≫ cylInl g = cylLeft g := by
  unfold cylLeft
  rfl

/-- Canonical projection `mappingCylinder g ⟶ Y`. -/
def cylProj : mappingCylinder g ⟶ Y :=
  pushout.desc (fst Z Δ[1] ≫ g) (𝟙 Y) (by rw [SSet.ι₁_fst_assoc, Category.comp_id])

@[reassoc (attr := simp)]
lemma cylInl_comp_proj : cylInl g ≫ cylProj g = fst Z Δ[1] ≫ g :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma cylInr_comp_proj : cylInr g ≫ cylProj g = 𝟙 Y :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
lemma cylLeft_comp_proj : cylLeft g ≫ cylProj g = g := by
  unfold cylLeft
  rw [Category.assoc, cylInl_comp_proj, SSet.ι₀_fst_assoc]

/-- The cylinder inclusion gives a simplicial homotopy from `cylLeft g` to `g ≫ cylInr g`. -/
def cylHomotopy : SSet.Homotopy (cylLeft g) (g ≫ cylInr g) where
  h := cylInl g
  h₀ := rfl
  h₁ := pushout.condition
  rel := by ext d ⟨x, _⟩; exact x.2.elim

/-- `cylInr g` is an anodyne extension (pushout of the anodyne inclusion `ι₁`). -/
lemma anodyneExtensions_cylInr : SSet.anodyneExtensions (cylInr g) := by
  let s1 : (Δ[1] : SSet.{u}).Subcomplex :=
    Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)
  let hhom : (Δ[0] : SSet.{u}) ⟶ (s1 : SSet.{u}) :=
    Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
      intro d x hx
      obtain ⟨y, rfl⟩ := hx
      rw [Subcomplex.mem_ofSimplex_obj_iff]
      refine ⟨SimplexCategory.const d.unop ⦋0⦌ 0, ?_⟩
      apply stdSimplex.objEquiv.injective; ext k
      have hy : stdSimplex.asOrderHom y k = 0 := Fin.eq_zero _
      change 1 = (Fin.succAbove (0 : Fin 2) (stdSimplex.asOrderHom y k)).val
      rw [hy]; rfl)
  have hhom_ι : hhom ≫ s1.ι = stdSimplex.δ (0 : Fin 2) := Subcomplex.lift_ι _ _
  let e1 : (Δ[0] : SSet.{u}) ≅ (s1 : SSet.{u}) :=
    { hom := hhom
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        rw [← cancel_mono s1.ι, Category.id_comp, Category.assoc, hhom_ι]
        ext d x
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ x.1).1 x.2
        change (stdSimplex.isTerminalObj₀.from (s1 : SSet.{u}) ≫ stdSimplex.δ (0 : Fin 2)).app d x = x.1
        rw [← hφ]; apply stdSimplex.objEquiv.injective; ext k
        have hy : stdSimplex.asOrderHom ((stdSimplex.isTerminalObj₀.from (s1 : SSet.{u})).app d x) k = 0 :=
          Fin.eq_zero _
        change (Fin.succAbove (0 : Fin 2)
          (stdSimplex.asOrderHom ((stdSimplex.isTerminalObj₀.from (s1 : SSet.{u})).app d x) k)).val = 1
        rw [hy]; rfl }
  have he1 : e1.hom ≫ s1.ι = stdSimplex.δ (0 : Fin 2) := hhom_ι
  have hι₁ : SSet.anodyneExtensions (SSet.ι₁ (X := Z)) := by
    have h0 : SSet.anodyneExtensions s1.ι := by
      have hδ : SSet.anodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2)) := by
        have hhorn := SSet.anodyneExtensions.horn_ι (n := 1) (i := 1)
        let hhornHom : (Δ[0] : SSet.{u}) ⟶ (SSet.horn.{u} 1 1 : SSet.{u}) :=
          Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
            intro d x hx
            obtain ⟨y, rfl⟩ := hx
            change _ ∈ (SSet.horn.{u} 1 1).obj d
            rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
            exact ⟨⟨0, by decide⟩, by
              rw [stdSimplex.mem_face_iff]; intro k
              simp only [Finset.mem_compl, Finset.mem_singleton]
              exact Fin.succAbove_ne (0 : Fin 2) _⟩)
        have hhornHom_ι : hhornHom ≫ (SSet.horn.{u} 1 1).ι = stdSimplex.δ (0 : Fin 2) :=
          Subcomplex.lift_ι _ _
        let eH : (Δ[0] : SSet.{u}) ≅ (SSet.horn.{u} 1 1 : SSet.{u}) :=
          { hom := hhornHom
            inv := stdSimplex.isTerminalObj₀.from _
            hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
            inv_hom_id := by
              rw [← cancel_mono (SSet.horn.{u} 1 1).ι, Category.id_comp, Category.assoc, hhornHom_ι]
              ext d x
              let y : (Δ[1] : SSet.{u}).obj d := x.1
              have hx : y ∈ (SSet.horn.{u} 1 1).obj d := x.2
              rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
              rcases hx with ⟨⟨j, hj⟩, hmem⟩
              rw [stdSimplex.mem_face_iff] at hmem
              fin_cases j
              · apply stdSimplex.objEquiv.injective; ext k
                have hk := hmem k; simp only [Finset.mem_compl, Finset.mem_singleton] at hk
                have hlt := (stdSimplex.asOrderHom y k).isLt
                have hne : (stdSimplex.asOrderHom y k).val ≠ 0 := fun h ↦ hk (Fin.ext h)
                have hy : stdSimplex.asOrderHom
                    ((stdSimplex.isTerminalObj₀.from (SSet.horn.{u} 1 1 : SSet.{u})).app d x) k = 0 :=
                  Fin.eq_zero _
                change (Fin.succAbove (0 : Fin 2) (stdSimplex.asOrderHom
                  ((stdSimplex.isTerminalObj₀.from (SSet.horn.{u} 1 1 : SSet.{u})).app d x) k)).val =
                  (stdSimplex.asOrderHom y k).val
                rw [hy]; change 1 = (stdSimplex.asOrderHom y k).val; omega
              · exact absurd rfl hj }
        have hfac : eH.hom ≫ (SSet.horn.{u} 1 1).ι = stdSimplex.δ (0 : Fin 2) := hhornHom_ι
        have : IsIso eH.hom := Iso.isIso_hom eH
        rw [← hfac]
        exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hhorn
      have : IsIso e1.hom := Iso.isIso_hom e1
      rw [← he1] at hδ
      exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).1 hδ
    have hw := SSet.anodyneExtensions.whiskerLeft h0 Z
    let e0 : (𝟙_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) :=
      CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
    let e : Z ≅ Z ⊗ (s1 : SSet.{u}) :=
      (ρ_ Z).symm ≪≫ MonoidalCategory.whiskerLeftIso Z (e0 ≪≫ e1)
    have : IsIso e.hom := Iso.isIso_hom e
    have he : e.hom ≫ (Z ◁ s1.ι) = SSet.ι₁ (X := Z) := by
      apply CartesianMonoidalCategory.hom_ext
      · ext d x; rfl
      · have h1 : (e.hom ≫ (Z ◁ s1.ι)) ≫ snd Z Δ[1] =
            (stdSimplex.isTerminalObj₀.from Z) ≫ stdSimplex.δ (0 : Fin 2) := by
          dsimp only [e]
          calc ((ρ_ Z).symm ≪≫ MonoidalCategory.whiskerLeftIso Z (e0 ≪≫ e1)).hom ≫
                (Z ◁ s1.ι) ≫ snd Z Δ[1]
              = (ρ_ Z).inv ≫ (Z ◁ (e0.hom ≫ e1.hom)) ≫ snd Z (s1 : SSet.{u}) ≫ s1.ι := by
                simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeftIso_hom,
                  Category.assoc, whiskerLeft_snd]
            _ = ((ρ_ Z).inv ≫ snd Z (𝟙_ SSet.{u}) ≫ e0.hom) ≫ e1.hom ≫ s1.ι := by
                rw [whiskerLeft_snd_assoc, Category.assoc, Category.assoc, Category.assoc]
            _ = (stdSimplex.isTerminalObj₀.from Z) ≫ stdSimplex.δ (0 : Fin 2) := by
                rw [he1]
                congr 1
        have h2 : SSet.ι₁ (X := Z) ≫ snd Z Δ[1] =
            (stdSimplex.isTerminalObj₀.from Z) ≫ stdSimplex.δ (0 : Fin 2) := by
          ext d x; apply stdSimplex.objEquiv.injective; ext k
          have hy : stdSimplex.asOrderHom ((stdSimplex.isTerminalObj₀.from Z).app d x) k = 0 :=
            Fin.eq_zero _
          have hL : (stdSimplex.asOrderHom (((SSet.ι₁ (X := Z) ≫ snd Z Δ[1]).app d) x) k).val = 1 :=
            rfl
          have hR : (stdSimplex.asOrderHom
              (((stdSimplex.isTerminalObj₀.from Z ≫ stdSimplex.δ (0 : Fin 2)).app d) x) k).val =
              (Fin.succAbove (0 : Fin 2)
                (stdSimplex.asOrderHom ((stdSimplex.isTerminalObj₀.from Z).app d x) k)).val := rfl
          exact hL.trans ((by rw [hy]; rfl : (1 : ℕ) = _).trans hR.symm)
        exact h1.trans h2.symm
    rw [← he]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hw
  exact MorphismProperty.of_isPushout (IsPushout.of_hasPushout (SSet.ι₁ (X := Z)) g).flip hι₁

/-- `cylLeft g` is a monomorphism in `SSet`. -/
instance mono_cylLeft : Mono (cylLeft g) := by
  have : ∀ d : SimplexCategoryᵒᵖ, Mono ((cylLeft g).app d) := by
    intro d
    rw [mono_iff_injective]
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    have hpush : IsPushout (ev.map (SSet.ι₁ (X := Z))) (ev.map g)
        (ev.map (cylInl g)) (ev.map (cylInr g)) :=
      (IsPushout.of_hasPushout (SSet.ι₁ (X := Z)) g).map ev
    let zero1 : (Δ[1] : SSet.{u}).obj d :=
      stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0)
    let probeL : ((Z ⊗ Δ[1]).obj d) ⟶ Option (Z.obj d) :=
      TypeCat.ofHom fun p ↦ if p.2 = zero1 then some p.1 else none
    let probeR : Y.obj d ⟶ Option (Z.obj d) :=
      TypeCat.ofHom fun _ ↦ none
    have hw : ev.map (SSet.ι₁ (X := Z)) ≫ probeL = ev.map g ≫ probeR := by
      apply ConcreteCategory.hom_ext
      intro x
      change (if stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) = zero1
        then some x else none) = none
      have hne : stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) ≠ zero1 := by
        intro h
        have h0 := congrArg (fun s : (Δ[1] : SSet.{u}).obj d ↦ (stdSimplex.asOrderHom s 0).val) h
        exact (by decide : (1 : ℕ) ≠ 0) h0
      simp only [hne, ↓reduceIte]
    let probe : (mappingCylinder g).obj d ⟶ Option (Z.obj d) :=
      hpush.isColimit.desc (PushoutCocone.mk probeL probeR hw)
    have hcomp : ∀ x : Z.obj d, probe ((cylLeft g).app d x) = some x := by
      intro x
      have h1 := congrArg (fun φ : (Z ⊗ Δ[1]).obj d ⟶ Option (Z.obj d) ↦ φ (x, zero1))
        (hpush.isColimit.fac (PushoutCocone.mk probeL probeR hw) WalkingSpan.left)
      change probe ((cylInl g).app d (x, zero1)) = some x
      exact h1.trans (by change (if zero1 = zero1 then some x else none) = some x; simp)
    intro x y hxy
    have := (hcomp x).symm.trans ((congrArg probe hxy).trans (hcomp y))
    exact Option.some.inj this
  exact NatTrans.mono_of_mono_app _

end MappingCylinder

section TelescopeStages

variable {Z : SSet.{u}} (g : Z ⟶ Z)

/-- In `SSet`, pushouts preserve monomorphisms. -/
lemma mono_pushout_inl_sset {A B C : SSet.{u}} (f : A ⟶ B) (k : A ⟶ C) [Mono k] :
    Mono (pushout.inl f k) := by
  have : ∀ d : SimplexCategoryᵒᵖ, Mono ((pushout.inl f k).app d) := by
    intro d
    let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    have hpush : IsPushout (ev.map f) (ev.map k) (ev.map (pushout.inl f k)) (ev.map (pushout.inr f k)) :=
      (IsPushout.of_hasPushout f k).map ev
    have : Mono (ev.map k) := inferInstance
    let e : (pushout f k).obj d ≅ pushout (ev.map f) (ev.map k) :=
      hpush.isColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    have he : ev.map (pushout.inl f k) ≫ e.hom = pushout.inl (ev.map f) (ev.map k) :=
      hpush.isColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) WalkingSpan.left
    have : Mono (pushout.inl (ev.map f) (ev.map k)) := inferInstance
    have : Mono (ev.map (pushout.inl f k) ≫ e.hom) := by rw [he]; infer_instance
    exact mono_of_mono (ev.map (pushout.inl f k)) e.hom
  exact NatTrans.mono_of_mono_app _

/-- Finite stages `telStage g n` of the mapping telescope of `g : Z ⟶ Z`,
packaged together with the right-end inclusion `telStageJ g n : Z ⟶ telStage g n`. -/
@[expose] def telStageData : ℕ → Σ T : SSet.{u}, (Z ⟶ T) :=
  Nat.rec ⟨Z, 𝟙 Z⟩ (fun _ prev ↦ ⟨pushout prev.2 (cylLeft g), cylInr g ≫ pushout.inr prev.2 (cylLeft g)⟩)

/-- The `n`-th finite stage of the mapping telescope of `g : Z ⟶ Z`. -/
@[expose] def telStage (n : ℕ) : SSet.{u} := (telStageData g n).1

/-- The right-end inclusion `Z ⟶ telStage g n`. -/
@[expose] def telStageJ (n : ℕ) : Z ⟶ telStage g n := (telStageData g n).2

/-- The stage inclusion `telStage g n ⟶ telStage g (n + 1)`. -/
def telStageIncl (n : ℕ) : telStage g n ⟶ telStage g (n + 1) :=
  pushout.inl (telStageJ g n) (cylLeft g)

/-- Inclusion of the `n`-th mapping cylinder into `telStage g (n + 1)`. -/
def telStageCyl (n : ℕ) : mappingCylinder g ⟶ telStage g (n + 1) :=
  pushout.inr (telStageJ g n) (cylLeft g)

@[reassoc]
lemma telStage_condition (n : ℕ) :
    telStageJ g n ≫ telStageIncl g n = cylLeft g ≫ telStageCyl g n :=
  pushout.condition

instance mono_telStageIncl (n : ℕ) : Mono (telStageIncl g n) :=
  mono_pushout_inl_sset (telStageJ g n) (cylLeft g)

/-- Each right-end inclusion `telStageJ g n : Z ⟶ telStage g n` is anodyne. -/
theorem anodyneExtensions_telStageJ (n : ℕ) : SSet.anodyneExtensions (telStageJ g n) := by
  induction n with
  | zero => exact MorphismProperty.id_mem _ _
  | succ n ih =>
    have hpush : SSet.anodyneExtensions (telStageCyl g n) :=
      MorphismProperty.of_isPushout
        (IsPushout.of_hasPushout (telStageJ g n) (cylLeft g)).flip ih
    exact MorphismProperty.comp_mem _ _ _ (anodyneExtensions_cylInr g) hpush

private def telStageQData : ∀ n : ℕ, { q : telStage g n ⟶ Z // telStageJ g n ≫ q = 𝟙 Z } :=
  Nat.rec (motive := fun n ↦ { q : telStage g n ⟶ Z // telStageJ g n ≫ q = 𝟙 Z })
    ⟨𝟙 Z, Category.id_comp _⟩ fun n prev ↦
      ⟨pushout.desc (prev.1 ≫ g) (cylProj g) (by
          change telStageJ g n ≫ prev.1 ≫ g = cylLeft g ≫ cylProj g
          rw [← Category.assoc, prev.2, Category.id_comp, cylLeft_comp_proj]),
        by
          change (cylInr g ≫ pushout.inr _ _) ≫ pushout.desc _ _ _ = 𝟙 Z
          rw [Category.assoc, pushout.inr_desc, cylInr_comp_proj]⟩

/-- Projection `telStageQ g n : telStage g n ⟶ Z` with `telStageJ g n ≫ telStageQ g n = 𝟙 Z`. -/
def telStageQ (n : ℕ) : telStage g n ⟶ Z := (telStageQData g n).1

@[reassoc (attr := simp)]
lemma telStageJ_comp_Q (n : ℕ) : telStageJ g n ≫ telStageQ g n = 𝟙 Z :=
  (telStageQData g n).2

@[reassoc (attr := simp)]
lemma telStageIncl_comp_Q (n : ℕ) : telStageIncl g n ≫ telStageQ g (n + 1) = telStageQ g n ≫ g :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma telStageCyl_comp_Q (n : ℕ) : telStageCyl g n ≫ telStageQ g (n + 1) = cylProj g :=
  pushout.inr_desc _ _ _

/-- Each stage projection `telStageQ g n` is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_telStageQ (n : ℕ) :
    simplicialGeometricWeakEquivalences (telStageQ g n) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  have : IsIso (toKanHomotopyCategory.map (telStageJ g n)) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_telStageJ g n)
  have hcomp : IsIso (toKanHomotopyCategory.map (telStageJ g n) ≫
      toKanHomotopyCategory.map (telStageQ g n)) := by
    rw [← Functor.map_comp, telStageJ_comp_Q, CategoryTheory.Functor.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map (telStageJ g n)) _

/-- The sequential diagram of finite mapping telescope stages. -/
abbrev telDiag : NatIdx.{u} ⥤ SSet.{u} :=
  natSeqFunctor.{u} (telStage g) (telStageIncl g)

/-- The raw sequential diagram `Z --g--> Z --g--> ...`. -/
abbrev seqDiag : NatIdx.{u} ⥤ SSet.{u} :=
  natSeqFunctor.{u} (fun _ ↦ Z) (fun _ ↦ g)

/-- The mapping telescope `colimit (telDiag g)`. -/
abbrev mappingTelescope : SSet.{u} := colimit (telDiag g)

/-- The raw sequential colimit `colimit (seqDiag g)` (already a Kan complex when `Z` is Kan). -/
abbrev rawTelescope : SSet.{u} := colimit (seqDiag g)

instance kanComplex_rawTelescope [Z.KanComplex] : (rawTelescope g).KanComplex :=
  kanComplex_colimit_of_filtered (seqDiag g) (fun _ ↦ (inferInstance : Z.KanComplex))

/-- Natural transformation `telDiag g ⟶ seqDiag g` given by `telStageQ g n`. -/
def telToSeq : telDiag g ⟶ seqDiag g where
  app n := telStageQ g n.val
  naturality {i j} h := by
    have hnat : ∀ {a b : ℕ} (hab : a ≤ b),
        natSeqMap (telStage g) (telStageIncl g) hab ≫ telStageQ g b =
          telStageQ g a ≫ natSeqMap (fun _ ↦ Z) (fun _ ↦ g) hab := by
      intro a b hab
      induction hab with
      | refl => simp
      | @step m h' ih =>
        have hm : a ≤ m := h'
        rw [natSeqMap_succ (h := hm), natSeqMap_succ (h := hm), Category.assoc, telStageIncl_comp_Q,
          ← Category.assoc, ih, Category.assoc]
    exact hnat ((NatIdx.le_iff i j).1 (leOfHom h))

/-- The canonical projection `mappingTelescope g ⟶ rawTelescope g`. -/
def telescopeProj : mappingTelescope g ⟶ rawTelescope g :=
  colimMap (telToSeq g)

/-- `telescopeProj g` is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_telescopeProj :
    simplicialGeometricWeakEquivalences (telescopeProj g) :=
  simplicialGeometricWeakEquivalences_colimMap_of_filtered (telToSeq g)
    (fun j ↦ simplicialGeometricWeakEquivalences_telStageQ g j.val)

/-- Helper: leg compatibility in `rawTelescope g` for `n → n + 1`. -/
@[reassoc]
lemma g_comp_rawTelescope_ι (n : ℕ) :
    g ≫ colimit.ι (seqDiag g) ⟨n + 1⟩ = colimit.ι (seqDiag g) ⟨n⟩ := by
  have h := colimit.w (seqDiag g)
    (homOfLE (show (⟨n⟩ : NatIdx.{u}) ≤ ⟨n + 1⟩ from Nat.le_succ n))
  rwa [seqDiag, natSeqFunctor_map_succ] at h

/-- Helper: `telStageIncl g n` commutes with colimit legs of `mappingTelescope g`. -/
@[reassoc]
lemma telStageIncl_comp_mappingTelescope_ι (n : ℕ) :
    telStageIncl g n ≫ colimit.ι (telDiag g) ⟨n + 1⟩ =
      colimit.ι (telDiag g) ⟨n⟩ := by
  have h := colimit.w (telDiag g)
    (homOfLE (show (⟨n⟩ : NatIdx.{u}) ≤ ⟨n + 1⟩ from Nat.le_succ n))
  rwa [telDiag, natSeqFunctor_map_succ] at h

end TelescopeStages

/-! ### Part 3: Retraction from a pointed homotopy idempotent -/

section PointedIdempotentRetract

/-- Pointed symmetry of simplicial homotopies into a Kan complex. -/
lemma exists_pointed_homotopy_symm {A X : SSet.{u}} [X.KanComplex]
    {a : A _⦋0⦌} {x : X _⦋0⦌} {f₁ f₂ : A ⟶ X}
    (H : SSet.Homotopy f₁ f₂)
    (hH : ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u})) ≫ H.h = SSet.const x) :
    ∃ K : SSet.Homotopy f₂ f₁,
      ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u})) ≫ K.h = SSet.const x := by
  let ptA : A.Subcomplex := Subcomplex.ofSimplex a
  let H2 : (Δ[2] : SSet.{u}).Subcomplex := SSet.horn.{u} 2 0
  have hH2 : SSet.anodyneExtensions H2.ι := SSet.anodyneExtensions.horn_ι (n := 2) (i := 0)
  have hhorn : ∀ {d : SimplexCategoryᵒᵖ} (s : (H2 : SSet.{u}).obj d),
      (∀ k, stdSimplex.asOrderHom s.1 k ≤ 1) ∨ (∀ k, stdSimplex.asOrderHom s.1 k ≠ 1) := by
    intro d s
    have hs : s.1 ∈ (SSet.horn.{u} 2 0).obj d := s.2
    rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hs
    rcases hs with ⟨⟨j, hj⟩, hmem⟩
    rw [stdSimplex.mem_face_iff] at hmem
    fin_cases j
    · exact absurd rfl hj
    · right; intro k
      have hk := hmem k; simp only [Finset.mem_compl, Finset.mem_singleton] at hk; exact hk
    · left; intro k
      have hk := hmem k; simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      have hne : (stdSimplex.asOrderHom s.1 k).val ≠ 2 := fun h ↦ hk (Fin.ext h)
      have hlt := (stdSimplex.asOrderHom s.1 k).isLt
      change (stdSimplex.asOrderHom s.1 k).val ≤ 1; omega
  let shrink : ∀ {d : SimplexCategoryᵒᵖ} (s : (Δ[2] : SSet.{u}).obj d),
      (∀ k, stdSimplex.asOrderHom s k ≤ 1) → (Δ[1] : SSet.{u}).obj d :=
    fun s h ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun k ↦ ⟨(stdSimplex.asOrderHom s k).val, Nat.lt_succ_of_le (h k)⟩,
        fun _ _ hkl ↦ (stdSimplex.asOrderHom s).monotone hkl⟩)
  let f₁_map : (ptA : SSet.{u}) ⊗ Δ[2] ⟶ X := SSet.const x
  have hH_const : ∀ {d : SimplexCategoryᵒᵖ} (p : (ptA : SSet.{u}).obj d)
      (t : (Δ[1] : SSet.{u}).obj d), H.h.app d (p.1, t) = (SSet.const x : Δ[1] ⟶ X).app d t := by
    intro d p t
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff a p.1).1 p.2
    have hpt : p.1 = (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
      rw [← hφ]
      exact congrArg (fun ψ : d.unop ⟶ ⦋0⦌ ↦ A.map ψ.op a) (Subsingleton.elim _ _)
    rw [hpt]
    exact congrArg (fun ψ : ((Δ[0] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ X.obj d ↦
      ψ (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0), t))
      (NatTrans.congr_app hH d)
  have hf₁_pt : ∀ {d : SimplexCategoryᵒᵖ} (p : (ptA : SSet.{u}).obj d),
      f₁.app d p.1 = (SSet.const x : (ptA : SSet.{u}) ⟶ X).app d p := by
    intro d p
    have h0 := congrArg (fun ψ : A.obj d ⟶ X.obj d ↦ ψ p.1) (NatTrans.congr_app H.h₀ d)
    exact h0.symm.trans (hH_const p _)
  let f₂_map : A ⊗ (H2 : SSet.{u}) ⟶ X :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨y, s⟩ ↦
        if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
          H.h.app d (y, shrink s.1 h)
        else
          f₁.app d y
      naturality := fun d e θ ↦ by
        ext ⟨y, s⟩
        change (if h : ∀ k, stdSimplex.asOrderHom ((H2 : SSet.{u}).map θ s).1 k ≤ 1 then
            H.h.app e (A.map θ y, shrink ((H2 : SSet.{u}).map θ s).1 h) else f₁.app e (A.map θ y)) =
          X.map θ (if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
            H.h.app d (y, shrink s.1 h) else f₁.app d y)
        by_cases h1 : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1
        · have h1θ : ∀ k, stdSimplex.asOrderHom ((H2 : SSet.{u}).map θ s).1 k ≤ 1 :=
            fun k ↦ h1 (θ.unop.toOrderHom k)
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1θ)]
          exact congrArg (fun ψ : (A ⊗ Δ[1]).obj d ⟶ X.obj e ↦ ψ (y, shrink s.1 h1))
            (H.h.naturality θ)
        · have hne1 : ∀ k, stdSimplex.asOrderHom s.1 k ≠ 1 := (hhorn s).resolve_left h1
          rw [dite_eq_right_of_eq_false (eq_false h1)]
          by_cases h1θ : ∀ k, stdSimplex.asOrderHom ((H2 : SSet.{u}).map θ s).1 k ≤ 1
          · rw [dite_eq_left_of_eq_true (eq_true h1θ)]
            have h0 : shrink ((H2 : SSet.{u}).map θ s).1 h1θ =
                stdSimplex.objEquiv.symm (SimplexCategory.const e.unop ⦋1⦌ 0) := by
              apply stdSimplex.objEquiv.injective; ext k
              have hle : (stdSimplex.asOrderHom s.1 (θ.unop.toOrderHom k)).val ≤ 1 := h1θ k
              have hne : (stdSimplex.asOrderHom s.1 (θ.unop.toOrderHom k)).val ≠ 1 :=
                fun h ↦ hne1 (θ.unop.toOrderHom k) (Fin.ext h)
              change (stdSimplex.asOrderHom s.1 (θ.unop.toOrderHom k)).val = 0; omega
            rw [h0]
            have hH0 := congrArg (fun ψ : A.obj e ⟶ X.obj e ↦ ψ (A.map θ y))
              (NatTrans.congr_app H.h₀ e)
            have hfnat := congrArg (fun ψ : A.obj d ⟶ X.obj e ↦ ψ y) (f₁.naturality θ)
            exact hH0.trans hfnat
          · rw [dite_eq_right_of_eq_false (eq_false h1θ)]
            exact congrArg (fun ψ : A.obj d ⟶ X.obj e ↦ ψ y) (f₁.naturality θ) }
  have hw : (ptA.ι ▷ (H2 : SSet.{u})) ≫ f₂_map = ((ptA : SSet.{u}) ◁ H2.ι) ≫ f₁_map := by
    ext d ⟨p, s⟩
    change (if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
      H.h.app d (p.1, shrink s.1 h) else f₁.app d p.1) = _
    split_ifs with h
    · exact hH_const p (shrink s.1 h)
    · exact hf₁_pt p
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_lift_unionProd_right ptA H2 hH2 f₁_map f₂_map hw
  refine ⟨{
    h := (A ◁ stdSimplex.δ (0 : Fin 3)) ≫ Ψ
    h₀ := by
      ext d y
      let v1 : (H2 : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋2⦌ 1), by
          change _ ∈ (SSet.horn.{u} 2 0).obj d
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨2, by decide⟩, by
            rw [stdSimplex.mem_face_iff]; intro k
            simp only [Finset.mem_compl, Finset.mem_singleton]
            exact (by decide : (1 : Fin 3) ≠ 2)⟩⟩
      have hv1 : (A ◁ stdSimplex.δ (0 : Fin 3)).app d
          (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0)) = (y, v1.1) := by
        refine Prod.ext rfl ?_; apply stdSimplex.objEquiv.injective; ext k; rfl
      change Ψ.app d ((A ◁ stdSimplex.δ (0 : Fin 3)).app d
        (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0))) = f₂.app d y
      rw [hv1]
      have h2 := congrArg (fun ψ : (A ⊗ (H2 : SSet.{u})).obj d ⟶ X.obj d ↦ ψ (y, v1))
        (NatTrans.congr_app hΨ₂ d)
      change ((A ◁ H2.ι) ≫ Ψ).app d (y, v1) = _
      rw [h2]
      have hle : ∀ k, stdSimplex.asOrderHom v1.1 k ≤ 1 := fun _ ↦ (by decide : (1 : Fin 3) ≤ 1)
      change (if h : ∀ k, stdSimplex.asOrderHom v1.1 k ≤ 1 then
        H.h.app d (y, shrink v1.1 h) else f₁.app d y) = f₂.app d y
      rw [dite_eq_left_of_eq_true (eq_true hle)]
      have hs1 : shrink v1.1 hle = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) := by
        apply stdSimplex.objEquiv.injective; ext k; rfl
      rw [hs1]
      exact congrArg (fun ψ : A.obj d ⟶ X.obj d ↦ ψ y) (NatTrans.congr_app H.h₁ d)
    h₁ := by
      ext d y
      let v2 : (H2 : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋2⦌ 2), by
          change _ ∈ (SSet.horn.{u} 2 0).obj d
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨1, by decide⟩, by
            rw [stdSimplex.mem_face_iff]; intro k
            simp only [Finset.mem_compl, Finset.mem_singleton]
            exact (by decide : (2 : Fin 3) ≠ 1)⟩⟩
      have hv2 : (A ◁ stdSimplex.δ (0 : Fin 3)).app d
          (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) = (y, v2.1) := by
        refine Prod.ext rfl ?_; apply stdSimplex.objEquiv.injective; ext k; rfl
      change Ψ.app d ((A ◁ stdSimplex.δ (0 : Fin 3)).app d
        (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))) = f₁.app d y
      rw [hv2]
      have h2 := congrArg (fun ψ : (A ⊗ (H2 : SSet.{u})).obj d ⟶ X.obj d ↦ ψ (y, v2))
        (NatTrans.congr_app hΨ₂ d)
      change ((A ◁ H2.ι) ≫ Ψ).app d (y, v2) = _
      rw [h2]
      have hnot : ¬ ∀ k, stdSimplex.asOrderHom v2.1 k ≤ 1 :=
        fun h ↦ (by decide : ¬ ((2 : Fin 3) ≤ 1)) (h 0)
      change (if h : ∀ k, stdSimplex.asOrderHom v2.1 k ≤ 1 then
        H.h.app d (y, shrink v2.1 h) else f₁.app d y) = f₁.app d y
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
    rel := by ext d ⟨x, _⟩; exact x.2.elim }, ?_⟩
  ext d ⟨u, t⟩
  let p : (ptA : SSet.{u}).obj d :=
    ⟨(SSet.const a : (Δ[0] : SSet.{u}) ⟶ A).app d u, by
      rw [Subcomplex.mem_ofSimplex_obj_iff]
      exact ⟨SimplexCategory.const d.unop ⦋0⦌ 0, rfl⟩⟩
  have h1 := congrArg (fun ψ : ((ptA : SSet.{u}) ⊗ Δ[2]).obj d ⟶ X.obj d ↦
    ψ (p, (stdSimplex.{u}.δ (0 : Fin 3)).app d t)) (NatTrans.congr_app hΨ₁ d)
  exact h1

/-- Pointed transitivity of simplicial homotopies into a Kan complex. -/
lemma exists_pointed_homotopy_trans {A X : SSet.{u}} [X.KanComplex]
    {a : A _⦋0⦌} {x : X _⦋0⦌} {f₁ f₂ f₃ : A ⟶ X}
    (H₁ : SSet.Homotopy f₁ f₂) (H₂ : SSet.Homotopy f₂ f₃)
    (hH₁ : ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u})) ≫ H₁.h = SSet.const x)
    (hH₂ : ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u})) ≫ H₂.h = SSet.const x) :
    ∃ K : SSet.Homotopy f₁ f₃,
      ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u})) ≫ K.h = SSet.const x := by
  let ptA : A.Subcomplex := Subcomplex.ofSimplex a
  let H2 : (Δ[2] : SSet.{u}).Subcomplex := SSet.horn.{u} 2 1
  have hH2 : SSet.anodyneExtensions H2.ι := SSet.anodyneExtensions.horn_ι (n := 2) (i := 1)
  have hhorn : ∀ {d : SimplexCategoryᵒᵖ} (s : (H2 : SSet.{u}).obj d),
      (∀ k, stdSimplex.asOrderHom s.1 k ≤ 1) ∨ (∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom s.1 k) := by
    intro d s
    have hs : s.1 ∈ (SSet.horn.{u} 2 1).obj d := s.2
    rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hs
    rcases hs with ⟨⟨j, hj⟩, hmem⟩
    rw [stdSimplex.mem_face_iff] at hmem
    fin_cases j
    · right; intro k
      have hk := hmem k; simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      have hlt := (stdSimplex.asOrderHom s.1 k).isLt
      have hne : (stdSimplex.asOrderHom s.1 k).val ≠ 0 := fun h ↦ hk (Fin.ext h)
      change 1 ≤ (stdSimplex.asOrderHom s.1 k).val; omega
    · exact absurd rfl hj
    · left; intro k
      have hk := hmem k; simp only [Finset.mem_compl, Finset.mem_singleton] at hk
      have hne : (stdSimplex.asOrderHom s.1 k).val ≠ 2 := fun h ↦ hk (Fin.ext h)
      have hlt := (stdSimplex.asOrderHom s.1 k).isLt
      change (stdSimplex.asOrderHom s.1 k).val ≤ 1; omega
  let shrink : ∀ {d : SimplexCategoryᵒᵖ} (s : (Δ[2] : SSet.{u}).obj d),
      (∀ k, stdSimplex.asOrderHom s k ≤ 1) → (Δ[1] : SSet.{u}).obj d :=
    fun s h ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun k ↦ ⟨(stdSimplex.asOrderHom s k).val, Nat.lt_succ_of_le (h k)⟩,
        fun _ _ hkl ↦ (stdSimplex.asOrderHom s).monotone hkl⟩)
  let shift : ∀ {d : SimplexCategoryᵒᵖ} (s : (Δ[2] : SSet.{u}).obj d), (Δ[1] : SSet.{u}).obj d :=
    fun s ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun k ↦ ⟨(stdSimplex.asOrderHom s k).val - 1, by
        have := (stdSimplex.asOrderHom s k).isLt
        change (stdSimplex.asOrderHom s k).val - 1 < 2; omega⟩,
        fun _ _ hkl ↦ Nat.sub_le_sub_right ((stdSimplex.asOrderHom s).monotone hkl) 1⟩)
  let f₁_map : (ptA : SSet.{u}) ⊗ Δ[2] ⟶ X := SSet.const x
  have hconst_of : ∀ {g₁ g₂ : A ⟶ X} (H : SSet.Homotopy g₁ g₂)
      (_ : ((SSet.const a : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u})) ≫ H.h = SSet.const x)
      {d : SimplexCategoryᵒᵖ} (p : (ptA : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      H.h.app d (p.1, t) = (SSet.const x : Δ[1] ⟶ X).app d t := by
    intro g₁ g₂ H hH d p t
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff a p.1).1 p.2
    have hpt : p.1 = (SSet.const a : (Δ[0] : SSet.{u}) ⟶ A).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := by
      rw [← hφ]
      exact congrArg (fun ψ : d.unop ⟶ ⦋0⦌ ↦ A.map ψ.op a) (Subsingleton.elim _ _)
    rw [hpt]
    exact congrArg (fun ψ : ((Δ[0] : SSet.{u}) ⊗ Δ[1]).obj d ⟶ X.obj d ↦
      ψ (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0), t))
      (NatTrans.congr_app hH d)
  let f₂_map : A ⊗ (H2 : SSet.{u}) ⟶ X :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨y, s⟩ ↦
        if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
          H₁.h.app d (y, shrink s.1 h)
        else
          H₂.h.app d (y, shift s.1)
      naturality := fun d e θ ↦ by
        ext ⟨y, s⟩
        change (if h : ∀ k, stdSimplex.asOrderHom ((H2 : SSet.{u}).map θ s).1 k ≤ 1 then
            H₁.h.app e (A.map θ y, shrink ((H2 : SSet.{u}).map θ s).1 h)
          else H₂.h.app e (A.map θ y, shift ((H2 : SSet.{u}).map θ s).1)) =
          X.map θ (if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
            H₁.h.app d (y, shrink s.1 h) else H₂.h.app d (y, shift s.1))
        by_cases h1 : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1
        · have h1θ : ∀ k, stdSimplex.asOrderHom ((H2 : SSet.{u}).map θ s).1 k ≤ 1 :=
            fun k ↦ h1 (θ.unop.toOrderHom k)
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1θ)]
          exact congrArg (fun ψ : (A ⊗ Δ[1]).obj d ⟶ X.obj e ↦ ψ (y, shrink s.1 h1))
            (H₁.h.naturality θ)
        · have h2 : ∀ k, (1 : Fin 3) ≤ stdSimplex.asOrderHom s.1 k := (hhorn s).resolve_left h1
          rw [dite_eq_right_of_eq_false (eq_false h1)]
          by_cases h1θ : ∀ k, stdSimplex.asOrderHom ((H2 : SSet.{u}).map θ s).1 k ≤ 1
          · rw [dite_eq_left_of_eq_true (eq_true h1θ)]
            have heq1 : ∀ k, stdSimplex.asOrderHom ((H2 : SSet.{u}).map θ s).1 k = 1 :=
              fun k ↦ le_antisymm (h1θ k) (h2 (θ.unop.toOrderHom k))
            have hnat2 : H₂.h.app e (A.map θ y, (Δ[1] : SSet.{u}).map θ (shift s.1)) =
                X.map θ (H₂.h.app d (y, shift s.1)) :=
              congrArg (fun ψ : (A ⊗ Δ[1]).obj d ⟶ X.obj e ↦ ψ (y, shift s.1))
                (H₂.h.naturality θ)
            rw [← hnat2]
            have hs1 : shrink ((H2 : SSet.{u}).map θ s).1 h1θ =
                stdSimplex.objEquiv.symm (SimplexCategory.const e.unop ⦋1⦌ 1) := by
              apply stdSimplex.objEquiv.injective; ext k
              have hk : (stdSimplex.asOrderHom ((H2 : SSet.{u}).map θ s).1 k).val = 1 :=
                congrArg Fin.val (heq1 k)
              exact hk
            have hs0 : (Δ[1] : SSet.{u}).map θ (shift s.1) =
                stdSimplex.objEquiv.symm (SimplexCategory.const e.unop ⦋1⦌ 0) := by
              apply stdSimplex.objEquiv.injective; ext k
              have hk : (stdSimplex.asOrderHom s.1 (θ.unop.toOrderHom k)).val = 1 :=
                congrArg Fin.val (heq1 k)
              change (stdSimplex.asOrderHom s.1 (θ.unop.toOrderHom k)).val - 1 = 0; omega
            rw [hs1, hs0]
            have hq1 := congrArg (fun ψ : A.obj e ⟶ X.obj e ↦ ψ (A.map θ y))
              (NatTrans.congr_app H₁.h₁ e)
            have hq2 := congrArg (fun ψ : A.obj e ⟶ X.obj e ↦ ψ (A.map θ y))
              (NatTrans.congr_app H₂.h₀ e)
            exact hq1.trans hq2.symm
          · rw [dite_eq_right_of_eq_false (eq_false h1θ)]
            exact congrArg (fun ψ : (A ⊗ Δ[1]).obj d ⟶ X.obj e ↦ ψ (y, shift s.1))
              (H₂.h.naturality θ) }
  have hw : (ptA.ι ▷ (H2 : SSet.{u})) ≫ f₂_map = ((ptA : SSet.{u}) ◁ H2.ι) ≫ f₁_map := by
    ext d ⟨p, s⟩
    change (if h : ∀ k, stdSimplex.asOrderHom s.1 k ≤ 1 then
      H₁.h.app d (p.1, shrink s.1 h) else H₂.h.app d (p.1, shift s.1)) = _
    split_ifs with h
    · exact hconst_of H₁ hH₁ p (shrink s.1 h)
    · exact hconst_of H₂ hH₂ p (shift s.1)
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_lift_unionProd_right ptA H2 hH2 f₁_map f₂_map hw
  refine ⟨{
    h := (A ◁ stdSimplex.δ (1 : Fin 3)) ≫ Ψ
    h₀ := by
      ext d y
      let v0 : (H2 : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋2⦌ 0), by
          change _ ∈ (SSet.horn.{u} 2 1).obj d
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨2, by decide⟩, by
            rw [stdSimplex.mem_face_iff]; intro k
            simp only [Finset.mem_compl, Finset.mem_singleton]
            exact (by decide : (0 : Fin 3) ≠ 2)⟩⟩
      have hv0 : (A ◁ stdSimplex.δ (1 : Fin 3)).app d
          (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0)) = (y, v0.1) := by
        refine Prod.ext rfl ?_; apply stdSimplex.objEquiv.injective; ext k; rfl
      change Ψ.app d ((A ◁ stdSimplex.δ (1 : Fin 3)).app d
        (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0))) = f₁.app d y
      rw [hv0]
      have h2 := congrArg (fun ψ : (A ⊗ (H2 : SSet.{u})).obj d ⟶ X.obj d ↦ ψ (y, v0))
        (NatTrans.congr_app hΨ₂ d)
      change ((A ◁ H2.ι) ≫ Ψ).app d (y, v0) = _
      rw [h2]
      have hle : ∀ k, stdSimplex.asOrderHom v0.1 k ≤ 1 := fun _ ↦ (by decide : (0 : Fin 3) ≤ 1)
      change (if h : ∀ k, stdSimplex.asOrderHom v0.1 k ≤ 1 then
        H₁.h.app d (y, shrink v0.1 h) else H₂.h.app d (y, shift v0.1)) = f₁.app d y
      rw [dite_eq_left_of_eq_true (eq_true hle)]
      exact congrArg (fun ψ : A.obj d ⟶ X.obj d ↦ ψ y) (NatTrans.congr_app H₁.h₀ d)
    h₁ := by
      ext d y
      let v2 : (H2 : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋2⦌ 2), by
          change _ ∈ (SSet.horn.{u} 2 1).obj d
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
          exact ⟨⟨0, by decide⟩, by
            rw [stdSimplex.mem_face_iff]; intro k
            simp only [Finset.mem_compl, Finset.mem_singleton]
            exact (by decide : (2 : Fin 3) ≠ 0)⟩⟩
      have hv2 : (A ◁ stdSimplex.δ (1 : Fin 3)).app d
          (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) = (y, v2.1) := by
        refine Prod.ext rfl ?_; apply stdSimplex.objEquiv.injective; ext k; rfl
      change Ψ.app d ((A ◁ stdSimplex.δ (1 : Fin 3)).app d
        (y, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1))) = f₃.app d y
      rw [hv2]
      have h2 := congrArg (fun ψ : (A ⊗ (H2 : SSet.{u})).obj d ⟶ X.obj d ↦ ψ (y, v2))
        (NatTrans.congr_app hΨ₂ d)
      change ((A ◁ H2.ι) ≫ Ψ).app d (y, v2) = _
      rw [h2]
      have hnot : ¬ ∀ k, stdSimplex.asOrderHom v2.1 k ≤ 1 :=
        fun h ↦ (by decide : ¬ ((2 : Fin 3) ≤ 1)) (h 0)
      change (if h : ∀ k, stdSimplex.asOrderHom v2.1 k ≤ 1 then
        H₁.h.app d (y, shrink v2.1 h) else H₂.h.app d (y, shift v2.1)) = f₃.app d y
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      exact congrArg (fun ψ : A.obj d ⟶ X.obj d ↦ ψ y) (NatTrans.congr_app H₂.h₁ d)
    rel := by ext d ⟨x, _⟩; exact x.2.elim }, ?_⟩
  ext d ⟨u, t⟩
  let p : (ptA : SSet.{u}).obj d :=
    ⟨(SSet.const a : (Δ[0] : SSet.{u}) ⟶ A).app d u, by
      rw [Subcomplex.mem_ofSimplex_obj_iff]
      exact ⟨SimplexCategory.const d.unop ⦋0⦌ 0, rfl⟩⟩
  exact congrArg (fun ψ : ((ptA : SSet.{u}) ⊗ Δ[2]).obj d ⟶ X.obj d ↦
    ψ (p, (stdSimplex.{u}.δ (1 : Fin 3)).app d t)) (NatTrans.congr_app hΨ₁ d)

/-- Extend a simplicial homotopy along an anodyne extension `i : A ⟶ B` into a Kan complex `X`. -/
lemma exists_homotopy_extend_anodyne {A B X : SSet.{u}} [X.KanComplex]
    (i : A ⟶ B) (hi : SSet.anodyneExtensions i) {f₁ f₂ : B ⟶ X}
    (H₀ : SSet.Homotopy (i ≫ f₁) (i ≫ f₂)) :
    ∃ H : SSet.Homotopy f₁ f₂, (i ▷ (Δ[1] : SSet.{u})) ≫ H.h = H₀.h := by
  have : Mono i := anodyneExtensions_le_monomorphisms i hi
  let Im : B.Subcomplex := Subcomplex.range i
  have : IsIso (Subcomplex.toRange i) := isIso_of_mono_of_epi _
  have hIm : SSet.anodyneExtensions Im.ι := by
    have : Subcomplex.toRange i ≫ Im.ι = i := Subcomplex.toRange_ι i
    rw [← this] at hi
    exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).1 hi
  let H₀' : (Im : SSet.{u}) ⊗ Δ[1] ⟶ X := (inv (Subcomplex.toRange i) ▷ Δ[1]) ≫ H₀.h
  let Bdy : (Δ[1] : SSet.{u}).Subcomplex := SSet.boundary.{u} 1
  let f₂_map : B ⊗ (Bdy : SSet.{u}) ⟶ X :=
    { app := fun d ↦ TypeCat.ofHom fun ⟨b, t⟩ ↦
        if stdSimplex.asOrderHom t.1 0 = 0 then f₁.app d b else f₂.app d b
      naturality := fun d e θ ↦ by
        ext ⟨b, t⟩
        have hconst : ∀ k : Fin (d.unop.len + 1),
            stdSimplex.asOrderHom t.1 k = stdSimplex.asOrderHom t.1 0 := by
          intro k
          obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range t.1).1 t.2
          have hne (c : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 c ≠ j :=
            fun hc ↦ hj ⟨c, hc⟩
          fin_cases j
          · have h1 (c : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 c = 1 := by
              have hlt := (stdSimplex.asOrderHom t.1 c).isLt
              have hne' : (stdSimplex.asOrderHom t.1 c).val ≠ 0 := fun h ↦ hne c (Fin.ext h)
              exact Fin.ext (by change (stdSimplex.asOrderHom t.1 c).val = 1; omega)
            rw [h1 k, h1 0]
          · have h0 (c : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 c = 0 := by
              have hlt := (stdSimplex.asOrderHom t.1 c).isLt
              have hne' : (stdSimplex.asOrderHom t.1 c).val ≠ 1 := fun h ↦ hne c (Fin.ext h)
              exact Fin.ext (by change (stdSimplex.asOrderHom t.1 c).val = 0; omega)
            rw [h0 k, h0 0]
        have htθ : stdSimplex.asOrderHom ((Bdy : SSet.{u}).map θ t).1 0 =
            stdSimplex.asOrderHom t.1 0 := hconst (θ.unop.toOrderHom 0)
        change (if stdSimplex.asOrderHom ((Bdy : SSet.{u}).map θ t).1 0 = 0 then _ else _) =
          X.map θ (if stdSimplex.asOrderHom t.1 0 = 0 then _ else _)
        rw [htθ]
        split_ifs
        · exact congrArg (fun ψ : B.obj d ⟶ X.obj e ↦ ψ b) (f₁.naturality θ)
        · exact congrArg (fun ψ : B.obj d ⟶ X.obj e ↦ ψ b) (f₂.naturality θ) }
  have hw : (Im.ι ▷ (Bdy : SSet.{u})) ≫ f₂_map = ((Im : SSet.{u}) ◁ Bdy.ι) ≫ H₀' := by
    ext d ⟨b, t⟩
    let a : A.obj d := (inv (Subcomplex.toRange i)).app d b
    have ha : i.app d a = b.1 := by
      have hfac : inv (Subcomplex.toRange i) ≫ i = Im.ι := by
        calc inv (Subcomplex.toRange i) ≫ i
            = inv (Subcomplex.toRange i) ≫ Subcomplex.toRange i ≫ Im.ι := by
              rw [Subcomplex.toRange_ι i]
          _ = Im.ι := IsIso.inv_hom_id_assoc _ _
      exact congrArg (fun ψ : (Im : SSet.{u}).obj d ⟶ B.obj d ↦ ψ b) (NatTrans.congr_app hfac d)
    change (if stdSimplex.asOrderHom t.1 0 = 0 then f₁.app d b.1 else f₂.app d b.1) =
      H₀.h.app d (a, t.1)
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range t.1).1 t.2
    have hne (c : Fin (d.unop.len + 1)) : stdSimplex.asOrderHom t.1 c ≠ j :=
      fun hc ↦ hj ⟨c, hc⟩
    fin_cases j
    · have ht1 : t.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) := by
        apply stdSimplex.objEquiv.injective; ext c
        have hlt := (stdSimplex.asOrderHom t.1 c).isLt
        have hne' : (stdSimplex.asOrderHom t.1 c).val ≠ 0 := fun h ↦ hne c (Fin.ext h)
        change (stdSimplex.asOrderHom t.1 c).val = 1; omega
      have h01 : stdSimplex.asOrderHom t.1 0 = 1 := by rw [ht1]; rfl
      simp only [h01, one_ne_zero, ↓reduceIte]
      rw [← ha, ht1]
      exact (congrArg (fun ψ : A.obj d ⟶ X.obj d ↦ ψ a) (NatTrans.congr_app H₀.h₁ d)).symm
    · have ht0 : t.1 = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0) := by
        apply stdSimplex.objEquiv.injective; ext c
        have hlt := (stdSimplex.asOrderHom t.1 c).isLt
        have hne' : (stdSimplex.asOrderHom t.1 c).val ≠ 1 := fun h ↦ hne c (Fin.ext h)
        change (stdSimplex.asOrderHom t.1 c).val = 0; omega
      have h00 : stdSimplex.asOrderHom t.1 0 = 0 := by rw [ht0]; rfl
      simp only [h00, ↓reduceIte]
      rw [← ha, ht0]
      exact (congrArg (fun ψ : A.obj d ⟶ X.obj d ↦ ψ a) (NatTrans.congr_app H₀.h₀ d)).symm
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := exists_lift_unionProd_left Im Bdy hIm H₀' f₂_map hw
  refine ⟨{
    h := Ψ
    h₀ := by
      ext d b
      let t0 : (Bdy : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0), by
          rw [SSet.mem_boundary_iff_notMem_range]
          exact ⟨1, by rintro ⟨k, hk⟩; exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val hk)⟩⟩
      have h2 := congrArg (fun ψ : (B ⊗ (Bdy : SSet.{u})).obj d ⟶ X.obj d ↦ ψ (b, t0))
        (NatTrans.congr_app hΨ₂ d)
      exact h2
    h₁ := by
      ext d b
      let t1 : (Bdy : SSet.{u}).obj d :=
        ⟨stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1), by
          rw [SSet.mem_boundary_iff_notMem_range]
          exact ⟨0, by rintro ⟨k, hk⟩; exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val hk)⟩⟩
      have h2 := congrArg (fun ψ : (B ⊗ (Bdy : SSet.{u})).obj d ⟶ X.obj d ↦ ψ (b, t1))
        (NatTrans.congr_app hΨ₂ d)
      exact h2
    rel := by ext d ⟨x, _⟩; exact x.2.elim }, ?_⟩
  calc (i ▷ (Δ[1] : SSet.{u})) ≫ Ψ
      = ((Subcomplex.toRange i ≫ Im.ι) ▷ (Δ[1] : SSet.{u})) ≫ Ψ := by rw [Subcomplex.toRange_ι i]
    _ = (Subcomplex.toRange i ▷ (Δ[1] : SSet.{u})) ≫ (Im.ι ▷ (Δ[1] : SSet.{u})) ≫ Ψ := by
        rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (Subcomplex.toRange i ▷ (Δ[1] : SSet.{u})) ≫ H₀' := by rw [hΨ₁]
    _ = H₀.h := by
        dsimp only [H₀']
        rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, IsIso.hom_inv_id,
          MonoidalCategory.id_whiskerRight, Category.id_comp]

variable {Z : SSet.{u}} (g : Z ⟶ Z)

/-- The retraction on a single mapping cylinder built from `H : SSet.Homotopy g (g ≫ g)`. -/
def cylRetract (H : SSet.Homotopy g (g ≫ g)) : mappingCylinder g ⟶ Z :=
  pushout.desc H.h g (by rw [H.h₁])

@[reassoc (attr := simp)]
lemma cylInl_comp_retract (H : SSet.Homotopy g (g ≫ g)) :
    cylInl g ≫ cylRetract g H = H.h :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma cylInr_comp_retract (H : SSet.Homotopy g (g ≫ g)) :
    cylInr g ≫ cylRetract g H = g :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
lemma cylLeft_comp_retract (H : SSet.Homotopy g (g ≫ g)) :
    cylLeft g ≫ cylRetract g H = g := by
  unfold cylLeft
  rw [Category.assoc, cylInl_comp_retract, H.h₀]

private def telStageRetractData (H : SSet.Homotopy g (g ≫ g)) :
    ∀ n : ℕ, { r : telStage g n ⟶ Z // telStageJ g n ≫ r = g } :=
  Nat.rec (motive := fun n ↦ { r : telStage g n ⟶ Z // telStageJ g n ≫ r = g })
    ⟨g, Category.id_comp _⟩ fun n prev ↦
      let r' : pushout (telStageJ g n) (cylLeft g) ⟶ Z :=
        pushout.desc prev.1 (cylRetract g H) (by rw [prev.2, cylLeft_comp_retract])
      ⟨r', by
        have h : (cylInr g ≫ pushout.inr (telStageJ g n) (cylLeft g)) ≫ r' = g := by
          rw [Category.assoc, pushout.inr_desc, cylInr_comp_retract]
        exact h⟩

/-- Stagewise retraction `telStage g n ⟶ Z`. -/
def telStageRetract (H : SSet.Homotopy g (g ≫ g)) (n : ℕ) : telStage g n ⟶ Z :=
  (telStageRetractData g H n).1

@[reassoc (attr := simp)]
lemma telStageJ_comp_retract (H : SSet.Homotopy g (g ≫ g)) (n : ℕ) :
    telStageJ g n ≫ telStageRetract g H n = g :=
  (telStageRetractData g H n).2

@[reassoc (attr := simp)]
lemma telStageIncl_comp_retract (H : SSet.Homotopy g (g ≫ g)) (n : ℕ) :
    telStageIncl g n ≫ telStageRetract g H (n + 1) = telStageRetract g H n :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma telStageCyl_comp_retract (H : SSet.Homotopy g (g ≫ g)) (n : ℕ) :
    telStageCyl g n ≫ telStageRetract g H (n + 1) = cylRetract g H :=
  pushout.inr_desc _ _ _

/-- The retraction `mappingTelescope g ⟶ Z` induced by `H : SSet.Homotopy g (g ≫ g)`. -/
def telescopeRetract (H : SSet.Homotopy g (g ≫ g)) : mappingTelescope g ⟶ Z :=
  colimit.desc (telDiag g)
    { pt := Z
      ι :=
        { app := fun n ↦ telStageRetract g H n.val
          naturality := fun {i j} h ↦ by
            have hnat : ∀ {a b : ℕ} (hab : a ≤ b),
                natSeqMap (telStage g) (telStageIncl g) hab ≫ telStageRetract g H b =
                  telStageRetract g H a := by
              intro a b hab
              induction hab with
              | refl => simp
              | @step m h' ih =>
                have hm : a ≤ m := h'
                rw [natSeqMap_succ (h := hm), Category.assoc, telStageIncl_comp_retract, ih]
            change natSeqMap (telStage g) (telStageIncl g) ((NatIdx.le_iff i j).1 (leOfHom h)) ≫
              telStageRetract g H j.val = telStageRetract g H i.val ≫ 𝟙 Z
            rw [Category.comp_id]
            exact hnat ((NatIdx.le_iff i j).1 (leOfHom h)) } }

@[reassoc (attr := simp)]
lemma ι_telescopeRetract (H : SSet.Homotopy g (g ≫ g)) (n : ℕ) :
    colimit.ι (telDiag g) ⟨n⟩ ≫ telescopeRetract g H = telStageRetract g H n :=
  colimit.ι_desc _ (⟨n⟩ : NatIdx.{u})

/-- The unique point of `StdSimplex ℝ (Fin 1)`. -/
private def stdSimplexPt0 : Convexity.StdSimplex ℝ (Fin 1) :=
  ⟨Finsupp.single 0 1, fun i ↦ by fin_cases i; norm_num, by simp⟩

/-- Canonical point `|z|` in `|A|` associated to a vertex `z : A _⦋0⦌`. -/
def toTopVertex {A : SSet.{u}} (z : A _⦋0⦌) : |A| :=
  toTop.map (SSet.const z : (Δ[0] : SSet.{u}) ⟶ A) (⦋0⦌.toTopHomeo.symm stdSimplexPt0)

lemma toTop_map_toTopVertex {A B : SSet.{u}} (f : A ⟶ B) (z : A _⦋0⦌) :
    toTop.map f (toTopVertex z) = toTopVertex (f.app (op ⦋0⦌) z) := by
  unfold toTopVertex
  rw [← toTop.map_comp_apply, SSet.const_comp]

/-- Two continuous maps that are homotopic relative to `{x}` induce the same map on `π_{n+1}`
at `x`. -/
lemma homotopyGroupMap_eq_of_homotopyRel {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f g : C(A, B)} {x : A} (H : ContinuousMap.HomotopyRel f g {x}) (n : ℕ)
    {y : B} (hf : f x = y) (hg : g x = y) (a : π_ (n + 1) A x) :
    Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z) (homotopyGroupMap f x n a) hf =
      Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z) (homotopyGroupMap g x n a) hg := by
  induction a using Quotient.inductionOn with
  | h p =>
    have hrec : ∀ {y₁ y₂ : B} (h₁ : y₁ = y) (h₂ : y₂ = y)
        (q₁ : GenLoop (Fin (n + 1)) B y₁) (q₂ : GenLoop (Fin (n + 1)) B y₂)
        (hh : ContinuousMap.HomotopyRel q₁.val q₂.val (Cube.boundary (Fin (n + 1)))),
        Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z) (⟦q₁⟧ : π_ (n + 1) B y₁) h₁ =
        Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z) (⟦q₂⟧ : π_ (n + 1) B y₂) h₂ := by
      rintro _ _ rfl rfl q₁ q₂ hh
      exact Quotient.sound ⟨hh⟩
    refine hrec hf hg (postcomposeGenLoop f p) (postcomposeGenLoop g p) ?_
    exact
      { toFun := fun ⟨t, z⟩ ↦ H (t, p z)
        continuous_toFun := H.continuous.comp
          (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
        map_zero_left := fun z ↦ H.map_zero_left (p z)
        map_one_left := fun z ↦ H.map_one_left (p z)
        prop' := fun t z hz ↦ by
          change H (t, p z) = f (p z)
          rw [_root_.GenLoop.boundary p z hz]
          exact H.prop t x rfl }

/-- If two maps send a path `γ : Path x y` constantly to `b` and agree on `π_{n+1}` after
transporting along `γ`, then they already agree on `π_{n+1}` at `x`. -/
lemma homotopyGroupMap_eq_of_equivOfPath_const {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (F₁ F₂ : C(A, B)) {x y : A} (γ : Path x y) {b : B}
    (hγ₁ : ∀ t : unitInterval, F₁ (γ t) = b) (hγ₂ : ∀ t : unitInterval, F₂ (γ t) = b)
    (n : ℕ) (a : π_ (n + 1) A x)
    (hEq : Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z)
        (homotopyGroupMap F₁ y n (homotopyGroupEquivOfPath γ a))
        (show F₁ y = b by rw [← γ.target]; exact hγ₁ 1) =
      Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z)
        (homotopyGroupMap F₂ y n (homotopyGroupEquivOfPath γ a))
        (show F₂ y = b by rw [← γ.target]; exact hγ₂ 1)) :
    Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z)
        (homotopyGroupMap F₁ x n a) (show F₁ x = b by rw [← γ.source]; exact hγ₁ 0) =
      Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z)
        (homotopyGroupMap F₂ x n a) (show F₂ x = b by rw [← γ.source]; exact hγ₂ 0) := by
  have haux : ∀ {b₀ b₁ c₀ c₁ : B}
      (hb₀ : b₀ = b) (hb₁ : b₁ = b) (hc₀ : c₀ = b) (hc₁ : c₁ = b)
      (δ₁ : Path b₀ b₁) (hδ₁ : ∀ t : unitInterval, δ₁ t = b)
      (δ₂ : Path c₀ c₁) (hδ₂ : ∀ t : unitInterval, δ₂ t = b)
      (u₁ : π_ (n + 1) B b₀) (u₂ : π_ (n + 1) B c₀),
      Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z) (homotopyGroupEquivOfPath δ₁ u₁) hb₁ =
        Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z) (homotopyGroupEquivOfPath δ₂ u₂) hc₁ →
      Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z) u₁ hb₀ =
        Eq.ndrec (motive := fun z ↦ π_ (n + 1) B z) u₂ hc₀ := by
    rintro _ _ _ _ rfl rfl rfl rfl δ₁ hδ₁ δ₂ hδ₂ u₁ u₂ h
    have h1 : δ₁ = Path.refl _ := by ext t; exact hδ₁ t
    have h2 : δ₂ = Path.refl _ := by ext t; exact hδ₂ t
    rw [h1, h2] at h
    exact (homotopyGroupEquivOfPath (Path.refl _)).injective h
  rw [homotopyGroupMap_equivOfPath F₁ γ n a, homotopyGroupMap_equivOfPath F₂ γ n a] at hEq
  exact haux (by rw [← γ.source]; exact hγ₁ 0) (by rw [← γ.target]; exact hγ₁ 1)
    (by rw [← γ.source]; exact hγ₂ 0) (by rw [← γ.target]; exact hγ₂ 1)
    (γ.map F₁.continuous) hγ₁ (γ.map F₂.continuous) hγ₂
    (homotopyGroupMap F₁ x n a) (homotopyGroupMap F₂ x n a) hEq

/-- Main Retract Theorem: for a path-connected Kan complex `Z` and a pointed homotopy
idempotent `g : Z ⟶ Z`, the composite `telescopeRetract g H ≫ colimit.ι (seqDiag g) 0` is a
geometric weak equivalence, exhibiting `rawTelescope g` as a retract of `Z` in
`KanHomotopyCategory`. -/
theorem simplicialGeometricWeakEquivalences_telescopeRetract_comp_ι0
    [Z.KanComplex] [PathConnectedSpace |Z|]
    {z : Z _⦋0⦌} (hg : g.app (op ⦋0⦌) z = z)
    (H : SSet.Homotopy g (g ≫ g))
    (hHz : ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫ H.h = SSet.const z) :
    simplicialGeometricWeakEquivalences
      (telescopeRetract g H ≫ colimit.ι (seqDiag g) ⟨0⟩) := by
  let X := rawTelescope g
  let : X.KanComplex := kanComplex_rawTelescope g
  let T := mappingTelescope g
  let ι0 : Z ⟶ X := colimit.ι (seqDiag g) ⟨0⟩
  let r : T ⟶ Z := telescopeRetract g H
  let π : T ⟶ X := telescopeProj g
  let x₀ : X _⦋0⦌ := ι0.app (op ⦋0⦌) z
  let Hh : Z ⊗ (Δ[1] : SSet.{u}) ⟶ Z := H.h
  have hH0 : SSet.ι₀ ≫ Hh = g := H.h₀
  have hH1 : SSet.ι₁ ≫ Hh = g ≫ g := H.h₁
  have hHh_z : ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫ Hh = SSet.const z := hHz
  have hι_z : ∀ n : ℕ, (colimit.ι (seqDiag g) ⟨n⟩).app (op ⦋0⦌) z = x₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hw := congrArg (fun φ : Z _⦋0⦌ ⟶ X _⦋0⦌ ↦ φ z)
        (NatTrans.congr_app (g_comp_rawTelescope_ι g n) (op ⦋0⦌))
      change (colimit.ι (seqDiag g) ⟨n + 1⟩).app (op ⦋0⦌) (g.app (op ⦋0⦌) z) =
        (colimit.ι (seqDiag g) ⟨n⟩).app (op ⦋0⦌) z at hw
      rw [hg] at hw
      exact hw.trans ih
  -- Step 1: For every `n`, build a pointed simplicial homotopy `g ≫ ι0 ≃ colimit.ι (seqDiag g) n` on `Z`.
  have hbase_homotopy : ∀ n : ℕ,
      ∃ K : SSet.Homotopy (g ≫ ι0) (colimit.ι (seqDiag g) ⟨n⟩),
        ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫ K.h = SSet.const x₀ := by
    intro n
    induction n with
    | zero =>
      let H1 : SSet.Homotopy ι0 (g ≫ ι0) :=
        { h := Hh ≫ colimit.ι (seqDiag g) ⟨1⟩
          h₀ := by rw [← Category.assoc, hH0, g_comp_rawTelescope_ι]; rfl
          h₁ := by rw [← Category.assoc, hH1, Category.assoc, g_comp_rawTelescope_ι]; rfl
          rel := by ext d ⟨x, _⟩; exact x.2.elim }
      have hH1 : ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫ H1.h = SSet.const x₀ := by
        change ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫
          Hh ≫ colimit.ι (seqDiag g) ⟨1⟩ = SSet.const x₀
        rw [← Category.assoc, hHh_z, SSet.const_comp, hι_z 1]
      exact exists_pointed_homotopy_symm H1 hH1
    | succ n ih =>
      obtain ⟨Kprev, hKprev⟩ := ih
      let Hstep : SSet.Homotopy (colimit.ι (seqDiag g) ⟨n + 1⟩)
          (colimit.ι (seqDiag g) ⟨n⟩) :=
        { h := Hh ≫ colimit.ι (seqDiag g) ⟨n + 2⟩
          h₀ := by change SSet.ι₀ ≫ Hh ≫ _ = _; rw [← Category.assoc, hH0, g_comp_rawTelescope_ι]; rfl
          h₁ := by
            change SSet.ι₁ ≫ Hh ≫ _ = _
            rw [← Category.assoc, hH1, Category.assoc, g_comp_rawTelescope_ι,
              g_comp_rawTelescope_ι]; rfl
          rel := by ext d ⟨x, _⟩; exact x.2.elim }
      have hHstep : ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫ Hstep.h = SSet.const x₀ := by
        change ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫
          Hh ≫ colimit.ι (seqDiag g) ⟨n + 2⟩ = SSet.const x₀
        rw [← Category.assoc, hHh_z, SSet.const_comp, hι_z (n + 2)]
      obtain ⟨Hstep_symm, hHstep_symm⟩ := exists_pointed_homotopy_symm Hstep hHstep
      exact exists_pointed_homotopy_trans Kprev Hstep_symm hKprev hHstep_symm
  -- Step 2: Extend to stagewise homotopies `K_n : colimit.ι (telDiag g) n ≫ r ≫ ι0 ≃ colimit.ι (telDiag g) n ≫ π`
  -- fixed at `telStageJ g n z`.
  have hstage_homotopy : ∀ n : ℕ,
      ∃ K : SSet.Homotopy
          (colimit.ι (telDiag g) ⟨n⟩ ≫ r ≫ ι0)
          (colimit.ι (telDiag g) ⟨n⟩ ≫ π),
        (((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ≫ telStageJ g n) ▷ (Δ[1] : SSet.{u})) ≫ K.h = SSet.const x₀ := by
    intro n
    obtain ⟨K0, hK0⟩ := hbase_homotopy n
    have ha : telStageJ g n ≫ colimit.ι (telDiag g) ⟨n⟩ ≫ r ≫ ι0 = g ≫ ι0 := by
      dsimp only [r]
      rw [← Category.assoc (colimit.ι (telDiag g) ⟨n⟩), ι_telescopeRetract,
        ← Category.assoc, telStageJ_comp_retract]
    have hb : telStageJ g n ≫ colimit.ι (telDiag g) ⟨n⟩ ≫ π =
        colimit.ι (seqDiag g) ⟨n⟩ := by
      dsimp only [π, telescopeProj]
      rw [ι_colimMap, ← Category.assoc]
      change (telStageJ g n ≫ telStageQ g n) ≫ colimit.ι (seqDiag g) ⟨n⟩ = _
      rw [telStageJ_comp_Q, Category.id_comp]
    let K0' : SSet.Homotopy
        (telStageJ g n ≫ colimit.ι (telDiag g) ⟨n⟩ ≫ r ≫ ι0)
        (telStageJ g n ≫ colimit.ι (telDiag g) ⟨n⟩ ≫ π) :=
      { h := K0.h
        h₀ := K0.h₀.trans ha.symm
        h₁ := K0.h₁.trans hb.symm
        rel := by ext d ⟨x, _⟩; exact x.2.elim }
    obtain ⟨K, hK⟩ := exists_homotopy_extend_anodyne (telStageJ g n)
      (anodyneExtensions_telStageJ g n) K0'
    refine ⟨K, ?_⟩
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hK]
    exact hK0
  -- Step 3: Basepoint path in `|telStage g n|` from stage-0 vertex `|stage0_to_n z|` to `|telStageJ g n z|`
  -- which projects to constant `|x₀|` under BOTH `|r ≫ ι0|` and `|π|`.
  let stage0Map : ∀ n : ℕ, Z ⟶ telStage g n := fun n ↦
    (telDiag g).map (homOfLE ((NatIdx.le_iff ⟨0⟩ ⟨n⟩).2 (Nat.zero_le n)))
  have hstage0_succ : ∀ n : ℕ, stage0Map (n + 1) = stage0Map n ≫ telStageIncl g n := by
    intro n
    change natSeqMap (telStage g) (telStageIncl g) (Nat.le_succ_of_le (Nat.zero_le n)) = _
    rw [natSeqMap_succ (h := Nat.zero_le n)]
    rfl
  let F : C(|T|, |X|) := (toTop.map (r ≫ ι0)).hom
  let P : C(|T|, |X|) := (toTop.map π).hom
  have hbasePath : ∀ n : ℕ,
      ∃ γ : Path (toTopVertex ((stage0Map n).app (op ⦋0⦌) z))
          (toTopVertex ((telStageJ g n).app (op ⦋0⦌) z)),
        (∀ t : unitInterval, F (toTop.map (colimit.ι (telDiag g) ⟨n⟩) (γ t)) = toTopVertex x₀) ∧
        (∀ t : unitInterval, P (toTop.map (colimit.ι (telDiag g) ⟨n⟩) (γ t)) = toTopVertex x₀) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Path.refl _, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · have h0 : colimit.ι (telDiag g) ⟨0⟩ ≫ r ≫ ι0 = g ≫ ι0 := by
          dsimp only [r]
          rw [← Category.assoc, ι_telescopeRetract]; rfl
        change toTop.map (r ≫ ι0) (toTop.map (colimit.ι (telDiag g) ⟨0⟩)
          (toTopVertex (z : (telStage g 0) _⦋0⦌))) = toTopVertex x₀
        rw [← toTop.map_comp_apply, h0]
        change toTop.map (g ≫ ι0) (toTopVertex z) = toTopVertex x₀
        rw [toTop_map_toTopVertex]
        change toTopVertex (ι0.app (op ⦋0⦌) (g.app (op ⦋0⦌) z)) = toTopVertex x₀
        rw [hg]
      · have h0 : colimit.ι (telDiag g) ⟨0⟩ ≫ π = ι0 := by
          dsimp only [π, telescopeProj]
          rw [ι_colimMap]; exact Category.id_comp _
        change toTop.map π (toTop.map (colimit.ι (telDiag g) ⟨0⟩)
          (toTopVertex (z : (telStage g 0) _⦋0⦌))) = toTopVertex x₀
        rw [← toTop.map_comp_apply, h0]
        exact toTop_map_toTopVertex ι0 z
    | succ n ih =>
      obtain ⟨γprev, hFprev, hPprev⟩ := ih
      let γ1 := γprev.map (toTop.map (telStageIncl g n)).hom.continuous
      -- Cylinder path from `|cylLeft g z|` to `|cylInr g z|` in `|mappingCylinder g|`.
      let p0 : |(Δ[0] : SSet.{u})| := ⦋0⦌.toTopHomeo.symm stdSimplexPt0
      let cylPt : unitInterval → |mappingCylinder g| := fun t ↦
        toTop.map ((β_ Z (Δ[1] : SSet.{u})).inv ≫ cylInl g)
          ((RealizedPrism.homeo Z).symm (t, toTopVertex z))
      have hcylPt_eq : ∀ t : unitInterval,
          (RealizedPrism.homeo Z).symm (t, toTopVertex z) =
            toTop.map ((Δ[1] : SSet.{u}) ◁ (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z))
              ((RealizedPrism.homeo (Δ[0] : SSet.{u})).symm (t, p0)) := by
        intro t
        apply (RealizedPrism.homeo Z).injective
        rw [Homeomorph.apply_symm_apply]
        have hnat := RealizedPrism.homeo_naturality (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z)
          ((RealizedPrism.homeo (Δ[0] : SSet.{u})).symm (t, p0))
        rw [Homeomorph.apply_symm_apply] at hnat
        exact hnat.symm
      have hcylPt0 : cylPt 0 = toTopVertex ((cylLeft g).app (op ⦋0⦌) z) := by
        dsimp only [cylPt]
        have hf := RealizedPrism.homeo_face false (toTopVertex z)
        change RealizedPrism.homeo Z (toTop.map (RealizedPrism.face Z false) (toTopVertex z)) =
          (0, toTopVertex z) at hf
        rw [← hf, Homeomorph.symm_apply_apply, ← toTop.map_comp_apply, ← Category.assoc,
          RealizedPrism.face_comp_braiding_inv]
        change toTop.map (cylLeft g) (toTopVertex z) = _
        exact toTop_map_toTopVertex (cylLeft g) z
      have hcylPt1 : cylPt 1 = toTopVertex ((cylInr g).app (op ⦋0⦌) z) := by
        dsimp only [cylPt]
        have hf := RealizedPrism.homeo_face true (toTopVertex z)
        change RealizedPrism.homeo Z (toTop.map (RealizedPrism.face Z true) (toTopVertex z)) =
          (1, toTopVertex z) at hf
        rw [← hf, Homeomorph.symm_apply_apply, ← toTop.map_comp_apply, ← Category.assoc,
          RealizedPrism.face_comp_braiding_inv]
        change toTop.map (SSet.ι₁ ≫ cylInl g) (toTopVertex z) = _
        have hcond : SSet.ι₁ ≫ cylInl g = g ≫ cylInr g := pushout.condition
        rw [hcond, toTop_map_toTopVertex]
        change toTopVertex ((cylInr g).app (op ⦋0⦌) (g.app (op ⦋0⦌) z)) = _
        rw [hg]
      let γcylRaw : Path (toTopVertex ((cylLeft g).app (op ⦋0⦌) z))
          (toTopVertex ((cylInr g).app (op ⦋0⦌) z)) :=
        { toFun := cylPt
          continuous_toFun := (toTop.map _).hom.continuous.comp
            ((RealizedPrism.homeo Z).symm.continuous.comp (continuous_id.prodMk continuous_const))
          source' := hcylPt0
          target' := hcylPt1 }
      let γ2raw := γcylRaw.map (toTop.map (telStageCyl g n)).hom.continuous
      have hsrc1 : toTop.map (telStageIncl g n) (toTopVertex ((stage0Map n).app (op ⦋0⦌) z)) =
          toTopVertex ((stage0Map (n + 1)).app (op ⦋0⦌) z) := by
        rw [toTop_map_toTopVertex, hstage0_succ]; rfl
      have hmid : toTop.map (telStageIncl g n) (toTopVertex ((telStageJ g n).app (op ⦋0⦌) z)) =
          toTop.map (telStageCyl g n) (toTopVertex ((cylLeft g).app (op ⦋0⦌) z)) := by
        rw [toTop_map_toTopVertex, toTop_map_toTopVertex]
        exact congrArg toTopVertex (congrArg (fun φ : Z _⦋0⦌ ⟶ _ ↦ φ z)
          (NatTrans.congr_app (telStage_condition g n) (op ⦋0⦌)))
      have htgt2 : toTop.map (telStageCyl g n) (toTopVertex ((cylInr g).app (op ⦋0⦌) z)) =
          toTopVertex ((telStageJ g (n + 1)).app (op ⦋0⦌) z) := by
        rw [toTop_map_toTopVertex]; rfl
      let γ : Path (toTopVertex ((stage0Map (n + 1)).app (op ⦋0⦌) z))
          (toTopVertex ((telStageJ g (n + 1)).app (op ⦋0⦌) z)) :=
        (γ1.cast hsrc1.symm rfl).trans (γ2raw.cast hmid htgt2.symm)
      -- Check constancy of `cylRetract g H` and `cylProj g` along `γcylRaw`.
      have hconst_map : ∀ (f : mappingCylinder g ⟶ Z),
          ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫ cylInl g ≫ f =
            SSet.const z →
          ∀ t : unitInterval, toTop.map f (γcylRaw t) = toTopVertex z := by
        intro f hf t
        change toTop.map f (toTop.map ((β_ Z (Δ[1] : SSet.{u})).inv ≫ cylInl g)
          ((RealizedPrism.homeo Z).symm (t, toTopVertex z))) = toTopVertex z
        rw [hcylPt_eq t, ← toTop.map_comp_apply, ← toTop.map_comp_apply]
        have hcomp : ((Δ[1] : SSet.{u}) ◁ (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z)) ≫
            ((β_ Z (Δ[1] : SSet.{u})).inv ≫ cylInl g) ≫ f =
            snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) := by
          rw [Category.assoc, ← Category.assoc ((Δ[1] : SSet.{u}) ◁ _),
            BraidedCategory.braiding_inv_naturality_right, Category.assoc, hf,
            SSet.comp_const, SSet.comp_const]
        rw [hcomp, toTop.map_comp_apply]
        have hpt : toTop.map (snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}))
            ((RealizedPrism.homeo (Δ[0] : SSet.{u})).symm (t, p0)) = p0 := by
          have : Subsingleton |(Δ[0] : SSet.{u})| :=
            Equiv.subsingleton ⦋0⦌.toTopHomeo.toEquiv
          exact Subsingleton.elim _ _
        rw [hpt]
        rfl
      have hcylRet : ∀ t : unitInterval, toTop.map (cylRetract g H) (γcylRaw t) = toTopVertex z :=
        hconst_map (cylRetract g H) (by rw [cylInl_comp_retract]; exact hHh_z)
      have hcylPrj : ∀ t : unitInterval, toTop.map (cylProj g) (γcylRaw t) = toTopVertex z :=
        hconst_map (cylProj g) (by
          rw [cylInl_comp_proj, ← Category.assoc, whiskerRight_fst, Category.assoc,
            SSet.const_comp, hg, SSet.comp_const])
      refine ⟨γ, fun t ↦ ?_, fun t ↦ ?_⟩
      · simp only [γ, Path.trans_apply, Path.cast_coe]
        split_ifs with ht
        · change F (toTop.map (colimit.ι (telDiag g) ⟨n + 1⟩)
            (toTop.map (telStageIncl g n) (γprev _))) = toTopVertex x₀
          rw [← toTop.map_comp_apply (telStageIncl g n), telStageIncl_comp_mappingTelescope_ι]
          exact hFprev _
        · have hmap : telStageCyl g n ≫ colimit.ι (telDiag g) ⟨n + 1⟩ ≫ r ≫ ι0 =
              cylRetract g H ≫ ι0 := by
            dsimp only [r]
            rw [← Category.assoc (colimit.ι (telDiag g) ⟨n + 1⟩), ι_telescopeRetract,
              ← Category.assoc, telStageCyl_comp_retract]
          change toTop.map (r ≫ ι0) (toTop.map (colimit.ι (telDiag g) ⟨n + 1⟩)
            (toTop.map (telStageCyl g n) (γcylRaw _))) = toTopVertex x₀
          rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, hmap,
            toTop.map_comp_apply, hcylRet, toTop_map_toTopVertex]
      · simp only [γ, Path.trans_apply, Path.cast_coe]
        split_ifs with ht
        · change P (toTop.map (colimit.ι (telDiag g) ⟨n + 1⟩)
            (toTop.map (telStageIncl g n) (γprev _))) = toTopVertex x₀
          rw [← toTop.map_comp_apply (telStageIncl g n), telStageIncl_comp_mappingTelescope_ι]
          exact hPprev _
        · have hmap : telStageCyl g n ≫ colimit.ι (telDiag g) ⟨n + 1⟩ ≫ π =
              cylProj g ≫ colimit.ι (seqDiag g) ⟨n + 1⟩ := by
            dsimp only [π, telescopeProj]
            rw [ι_colimMap, ← Category.assoc]
            change (telStageCyl g n ≫ telStageQ g (n + 1)) ≫ colimit.ι (seqDiag g) ⟨n + 1⟩ = _
            rw [telStageCyl_comp_Q]
          change toTop.map π (toTop.map (colimit.ι (telDiag g) ⟨n + 1⟩)
            (toTop.map (telStageCyl g n) (γcylRaw _))) = toTopVertex x₀
          rw [← toTop.map_comp_apply, ← toTop.map_comp_apply, hmap,
            toTop.map_comp_apply, hcylPrj, toTop_map_toTopVertex, hι_z (n + 1)]
  -- Step 4: Verify `IsWeakHomotopyEquivalence F` by comparing with `P` (already a weak equivalence).
  have hP : IsWeakHomotopyEquivalence P := simplicialGeometricWeakEquivalences_telescopeProj g
  -- (4a) `zerothHomotopyMap F = zerothHomotopyMap P`, hence bijective!
  have hπ₀ : zerothHomotopyMap F = zerothHomotopyMap P := by
    funext a
    induction a with
    | mk t =>
      obtain ⟨N, ψ, hψ⟩ := exists_stage_factorization_of_compact (telStage g) (telStageIncl g)
        (fun n ↦ mono_telStageIncl g n) (ContinuousMap.const (ULift.{u, 0} PUnit) t)
      let tN : |telStage g N| := ψ (ULift.up PUnit.unit)
      have htN : toTop.map (colimit.ι (telDiag g) ⟨N⟩) tN = t :=
        congrArg (fun f : C(ULift.{u, 0} PUnit, |T|) ↦ f (ULift.up PUnit.unit)) hψ
      obtain ⟨KN, _⟩ := hstage_homotopy N
      let HK := realizeHomotopy KN
      let γ : Path (F t) (P t) :=
        { toFun := fun s ↦ HK (s, tN)
          continuous_toFun := HK.continuous.comp (continuous_id.prodMk continuous_const)
          source' := by
            change HK.toFun (0, tN) = F t
            rw [HK.map_zero_left]
            change toTop.map (colimit.ι (telDiag g) ⟨N⟩ ≫ r ≫ ι0) tN = F t
            rw [toTop.map_comp_apply, htN]
          target' := by
            change HK.toFun (1, tN) = P t
            rw [HK.map_one_left]
            change toTop.map (colimit.ι (telDiag g) ⟨N⟩ ≫ π) tN = P t
            rw [toTop.map_comp_apply, htN] }
      exact ZerothHomotopy.sound γ
  -- (4b) `|T|` is path-connected (every point joins `t₀ := |colimit.ι 0 z|`).
  let z0 : (telStage g 0) _⦋0⦌ := z
  let t₀ : |T| := toTop.map (colimit.ι (telDiag g) ⟨0⟩) (toTopVertex z0)
  have hPt₀ : P t₀ = toTopVertex x₀ := by
    have h0 : colimit.ι (telDiag g) ⟨0⟩ ≫ π = ι0 := by
      dsimp only [π, telescopeProj]
      rw [ι_colimMap]; exact Category.id_comp _
    change toTop.map π (toTop.map (colimit.ι (telDiag g) ⟨0⟩) (toTopVertex z0)) = _
    rw [← toTop.map_comp_apply, h0]
    exact toTop_map_toTopVertex ι0 z
  have hT_conn : ∀ t : |T|, Joined t₀ t := by
    intro t
    have hX_conn : ∀ y : |X|, Joined (toTopVertex x₀) y := by
      intro y
      have hcolimX : IsColimit ((forget TopCat.{u}).mapCocone
          (toTop.mapCocone (colimit.cocone (seqDiag g)))) :=
        isColimitOfPreserves (forget TopCat.{u})
          (isColimitOfPreserves toTop (colimit.isColimit (seqDiag g)))
      obtain ⟨j, z', hz'⟩ := Types.jointly_surjective_of_isColimit hcolimX y
      have hjoinZ : Joined (toTopVertex z) z' := PathConnectedSpace.joined _ _
      obtain ⟨γZ⟩ := hjoinZ
      have hsrc : toTop.map (colimit.ι (seqDiag g) j) (toTopVertex z) = toTopVertex x₀ := by
        rw [toTop_map_toTopVertex, hι_z j.val]
      exact ⟨(γZ.map (toTop.map (colimit.ι (seqDiag g) j)).hom.continuous).cast hsrc.symm hz'.symm⟩
    have heq : zerothHomotopyMap P (ZerothHomotopy.mk t₀) =
        zerothHomotopyMap P (ZerothHomotopy.mk t) := by
      rw [zerothHomotopyMap_mk, zerothHomotopyMap_mk, hPt₀]
      exact Quotient.sound (hX_conn (P t))
    exact Quotient.exact (hP.1.injective heq)
  -- (4c) At `t₀`, `homotopyGroupMap F t₀ k = homotopyGroupMap P t₀ k`!
  have hFt₀ : F t₀ = toTopVertex x₀ := by
    have h0 : colimit.ι (telDiag g) ⟨0⟩ ≫ r ≫ ι0 = g ≫ ι0 := by
      dsimp only [r]
      rw [← Category.assoc, ι_telescopeRetract]; rfl
    change toTop.map (r ≫ ι0) (toTop.map (colimit.ι (telDiag g) ⟨0⟩) (toTopVertex z0)) = _
    rw [← toTop.map_comp_apply, h0]
    change toTop.map (g ≫ ι0) (toTopVertex z) = toTopVertex x₀
    rw [toTop_map_toTopVertex]
    change toTopVertex (ι0.app (op ⦋0⦌) (g.app (op ⦋0⦌) z)) = _
    rw [hg]
  have hbij_t₀ : ∀ k : ℕ, Function.Bijective (homotopyGroupMap F t₀ k) := by
    intro k
    have heq_map : ∀ a : π_ (k + 1) |T| t₀,
        Eq.ndrec (motive := fun y ↦ π_ (k + 1) |X| y) (homotopyGroupMap F t₀ k a) hFt₀ =
        Eq.ndrec (motive := fun y ↦ π_ (k + 1) |X| y) (homotopyGroupMap P t₀ k a) hPt₀ := by
      intro a
      induction a using Quotient.inductionOn with
      | h p =>
        obtain ⟨N, ψ, hψ⟩ := exists_stage_factorization_of_compact (telStage g) (telStageIncl g)
          (fun n ↦ mono_telStageIncl g n) p.val
        let t0N : |telStage g N| := toTopVertex ((stage0Map N).app (op ⦋0⦌) z)
        have ht0N : toTop.map (colimit.ι (telDiag g) ⟨N⟩) t0N = t₀ := by
          have hw : stage0Map N ≫ colimit.ι (telDiag g) ⟨N⟩ = colimit.ι (telDiag g) ⟨0⟩ :=
            colimit.w (telDiag g) (homOfLE ((NatIdx.le_iff ⟨0⟩ ⟨N⟩).2 (Nat.zero_le N)))
          dsimp only [t0N, t₀]
          rw [← toTop_map_toTopVertex (stage0Map N) z0, ← toTop.map_comp_apply, hw]
          rfl
        have := mono_colimit_ι_natSeq (telStage g) (telStageIncl g) (fun n ↦ mono_telStageIncl g n) N
        have hinjN : Function.Injective (toTop.map (colimit.ι (telDiag g) ⟨N⟩)) :=
          RealizedBooleanCube.injective_realization _
        let pN : GenLoop (Fin (k + 1)) |telStage g N| t0N :=
          ⟨ψ, fun u hu ↦ hinjN (by
            have h1 := congrArg (fun f : C(Fin (k + 1) → unitInterval, |T|) ↦ f u) hψ
            exact h1.trans ((_root_.GenLoop.boundary p u hu).trans ht0N.symm))⟩
        let iN : C(|telStage g N|, |T|) := (toTop.map (colimit.ι (telDiag g) ⟨N⟩)).hom
        have hcomp_aux : ∀ (G : C(|T|, |X|)) {y : |X|} (hG : G t₀ = y)
            {t' : |T|} (ht' : t' = t₀) (q : GenLoop (Fin (k + 1)) |telStage g N| t0N)
            (hi : iN t0N = t') (hpq : ∀ u, iN (q u) = p u),
            Eq.ndrec (motive := fun w ↦ π_ (k + 1) |X| w) (homotopyGroupMap G t₀ k ⟦p⟧) hG =
              Eq.ndrec (motive := fun w ↦ π_ (k + 1) |X| w)
                (homotopyGroupMap (G.comp iN) t0N k ⟦q⟧)
                (show G (iN t0N) = y by rw [hi, ht', hG]) := by
          intro G y hG t' ht' q hi hpq
          subst ht'
          have hsub : ∀ {s : |T|} (hs : s = t₀) (hGs : G s = y) (r : GenLoop (Fin (k + 1)) |T| s)
              (hr : ∀ u, r u = p u),
              Eq.ndrec (motive := fun w ↦ π_ (k + 1) |X| w) (homotopyGroupMap G t₀ k ⟦p⟧) hG =
                Eq.ndrec (motive := fun w ↦ π_ (k + 1) |X| w) (homotopyGroupMap G s k ⟦r⟧) hGs := by
            rintro _ rfl hGs r hr
            have : r = p := by ext u; exact hr u
            subst this; rfl
          exact hsub hi (by rw [hi, hG]) (postcomposeGenLoop iN q) hpq
        have hF_comp := hcomp_aux F hFt₀ rfl pN ht0N
          (fun u ↦ congrArg (fun f : C(Fin (k + 1) → unitInterval, |T|) ↦ f u) hψ)
        have hP_comp := hcomp_aux P hPt₀ rfl pN ht0N
          (fun u ↦ congrArg (fun f : C(Fin (k + 1) → unitInterval, |T|) ↦ f u) hψ)
        rw [hF_comp, hP_comp]
        obtain ⟨γN, hFγ, hPγ⟩ := hbasePath N
        refine homotopyGroupMap_eq_of_equivOfPath_const (F.comp iN) (P.comp iN) γN hFγ hPγ k ⟦pN⟧ ?_
        obtain ⟨KN, hKN⟩ := hstage_homotopy N
        have hrel := realizeHomotopyRelative ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ≫ telStageJ g N) KN (by
          rw [hKN]
          have ha : ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ≫ telStageJ g N) ≫
              colimit.ι (telDiag g) ⟨N⟩ ≫ r ≫ ι0 = SSet.const x₀ := by
            dsimp only [r]
            rw [Category.assoc, ← Category.assoc (colimit.ι (telDiag g) ⟨N⟩), ι_telescopeRetract,
              ← Category.assoc (telStageJ g N), telStageJ_comp_retract, SSet.const_comp]
            change SSet.const (ι0.app (op ⦋0⦌) (g.app (op ⦋0⦌) z)) = SSet.const x₀
            rw [hg]
          rw [ha, SSet.comp_const])
        let tN : |telStage g N| := toTopVertex ((telStageJ g N).app (op ⦋0⦌) z)
        have htN_mem : tN ∈ Set.range (toTop.map ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ≫ telStageJ g N)) :=
          ⟨⦋0⦌.toTopHomeo.symm stdSimplexPt0, by
            rw [toTop.map_comp_apply]
            exact toTop_map_toTopVertex (telStageJ g N) z⟩
        let HrelPt : ContinuousMap.HomotopyRel (F.comp iN) (P.comp iN) {tN} :=
          { toFun := fun q ↦ hrel q
            continuous_toFun := hrel.continuous
            map_zero_left := fun y ↦ by
              have h0 := hrel.map_zero_left y
              change hrel.toFun (0, y) = F (iN y)
              rw [h0]; exact toTop.map_comp_apply _ _ _
            map_one_left := fun y ↦ by
              have h1 := hrel.map_one_left y
              change hrel.toFun (1, y) = P (iN y)
              rw [h1]; exact toTop.map_comp_apply _ _ _
            prop' := fun s y hy ↦ by
              rw [Set.mem_singleton_iff.1 hy]
              have hp := hrel.prop s tN htN_mem
              exact hp.trans (toTop.map_comp_apply _ _ _) }
        exact homotopyGroupMap_eq_of_homotopyRel HrelPt k
          (by simpa using hFγ 1) (by simpa using hPγ 1) (homotopyGroupEquivOfPath γN ⟦pN⟧)
    have hPbij := hP.2 t₀ k
    have hbij_from : ∀ {b₁ b₂ : |X|} (h₁ : b₁ = toTopVertex x₀) (h₂ : b₂ = toTopVertex x₀)
        (φ₁ : π_ (k + 1) |T| t₀ → π_ (k + 1) |X| b₁)
        (φ₂ : π_ (k + 1) |T| t₀ → π_ (k + 1) |X| b₂),
        (∀ a, Eq.ndrec (motive := fun w ↦ π_ (k + 1) |X| w) (φ₁ a) h₁ =
              Eq.ndrec (motive := fun w ↦ π_ (k + 1) |X| w) (φ₂ a) h₂) →
        Function.Bijective φ₂ → Function.Bijective φ₁ := by
      rintro _ _ rfl rfl φ₁ φ₂ hφ h2
      convert h2 using 1
      funext a; exact hφ a
    exact hbij_from hFt₀ hPt₀ (homotopyGroupMap F t₀ k) (homotopyGroupMap P t₀ k) heq_map hPbij
  refine ⟨by rw [hπ₀]; exact hP.1, fun t k ↦ ?_⟩
  obtain ⟨γ⟩ := hT_conn t
  exact ⟨(homotopyGroupMap_injective_iff_of_path F γ k).1 (hbij_t₀ k).1,
    (homotopyGroupMap_surjective_iff_of_path F γ k).1 (hbij_t₀ k).2⟩

/-- Retract theorem in `KanHomotopyCategory`: `rawTelescope g` is a retract of `Z`. -/
theorem retract_rawTelescope_of_pointedIdempotent
    [Z.KanComplex] [PathConnectedSpace |Z|]
    {z : Z _⦋0⦌} (hg : g.app (op ⦋0⦌) z = z)
    (H : SSet.Homotopy g (g ≫ g))
    (hHz : ((SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ▷ (Δ[1] : SSet.{u})) ≫ H.h = SSet.const z) :
    Nonempty (Retract (toKanHomotopyCategory.obj (rawTelescope g))
      (toKanHomotopyCategory.obj Z)) := by
  have : IsIso (toKanHomotopyCategory.map
      (telescopeRetract g H ≫ colimit.ι (seqDiag g) ⟨0⟩)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_telescopeRetract_comp_ι0 g hg H hHz)
  let e := asIso (toKanHomotopyCategory.map
    (telescopeRetract g H ≫ colimit.ι (seqDiag g) ⟨0⟩))
  refine ⟨{
    i := e.inv ≫ toKanHomotopyCategory.map (telescopeRetract g H)
    r := toKanHomotopyCategory.map (colimit.ι (seqDiag g) ⟨0⟩)
    retract := by
      rw [Category.assoc, ← Functor.map_comp]
      exact e.inv_hom_id }⟩

end PointedIdempotentRetract

/-! ### Part 4: Equivariant covering homology of the raw mapping telescope -/

section TelescopeHomology

variable {G : Type u} [CommGroup G] {Z : SSet.{u}} (g : Z ⟶ Z) (α : Z ⟶ BG G)

/-- Direct `G`-equivariant map `simplicialCover α ⟶ simplicialCover β` induced by a map
`f : S ⟶ T` satisfying `f ≫ β = α` strictly (avoiding `eqToIso`). -/
private def simplicialCoverMapOfEq {S T : SSet.{u}} (f : S ⟶ T)
    (αS : S ⟶ BG G) (βT : T ⟶ BG G) (h : f ≫ βT = αS) :
    simplicialCover αS ⟶ simplicialCover βT where
  app d := TypeCat.ofHom fun p ↦ (f.app d p.1, p.2)
  naturality _ _ θ := by
    ext ⟨σ, x⟩
    refine Prod.ext
      (congrArg (fun φ : S.obj _ ⟶ T.obj _ ↦ φ σ) (f.naturality θ)) ?_
    change x * (simplexOriginEdge αS σ (θ.unop.toOrderHom 0))⁻¹ =
      x * (simplexOriginEdge βT (f.app _ σ) (θ.unop.toOrderHom 0))⁻¹
    rw [← simplexOriginEdge_comp f βT σ, h]

private lemma mulLeft_simplicialCoverMapOfEq {S T : SSet.{u}} (f : S ⟶ T)
    (αS : S ⟶ BG G) (βT : T ⟶ BG G) (h : f ≫ βT = αS) (x : G) :
    simplicialCover.mulLeft αS x ≫ simplicialCoverMapOfEq f αS βT h =
      simplicialCoverMapOfEq f αS βT h ≫ simplicialCover.mulLeft βT x := by
  ext _ ⟨_, _⟩; rfl

/-- Given `g ≫ α = α`, the endomorphism `coverChainComplex α ⟶ coverChainComplex α`
induced by `g`. -/
def coverChainComplexEndo (hα : g ≫ α = α) :
    coverChainComplex α ⟶ coverChainComplex α :=
  liftChainMap (SSet.chainComplexMap (simplicialCoverMapOfEq g α α hα) coeffInt.{u})
    (fun x ↦ by
      rw [← Functor.map_comp, ← Functor.map_comp, mulLeft_simplicialCoverMapOfEq])

/-- Given `g ≫ α = α`, the endomorphism `coverNormalizedChainComplex α ⟶
coverNormalizedChainComplex α` induced by `g`. -/
def coverNormalizedChainComplexEndo (hα : g ≫ α = α) :
    coverNormalizedChainComplex α ⟶ coverNormalizedChainComplex α :=
  liftChainMap (SSet.normalizedChainComplexMap (simplicialCoverMapOfEq g α α hα) coeffInt.{u})
    (fun x ↦ by
      change ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _) =
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _) ≫
        ((SSet.normalizedChainComplexFunctorObj coeffInt.{u}).map _)
      rw [← Functor.map_comp, mulLeft_simplicialCoverMapOfEq, Functor.map_comp])

/-- Given `g ≫ α = α`, `α` descends to a classifying map `rawTelescope g ⟶ BG G`. -/
def rawTelescopeAlpha (hα : g ≫ α = α) : rawTelescope g ⟶ BG G :=
  colimit.desc (seqDiag g)
    { pt := BG G
      ι :=
        { app := fun _ ↦ α
          naturality := fun {i j} h ↦ by
            have hnat : ∀ {a b : ℕ} (hab : a ≤ b),
                natSeqMap (fun _ ↦ Z) (fun _ ↦ g) hab ≫ α = α := by
              intro a b hab
              induction hab with
              | refl => simp
              | @step m h' ih =>
                have hm : a ≤ m := h'
                rw [natSeqMap_succ (h := hm), Category.assoc, hα, ih]
            change natSeqMap (fun _ ↦ Z) (fun _ ↦ g) ((NatIdx.le_iff i j).1 (leOfHom h)) ≫ α =
              α ≫ 𝟙 (BG G)
            rw [Category.comp_id]
            exact hnat ((NatIdx.le_iff i j).1 (leOfHom h)) } }

@[reassoc (attr := simp)]
lemma ι_rawTelescopeAlpha (hα : g ≫ α = α) (n : ℕ) :
    (colimit.ι (seqDiag g) ⟨n⟩ : Z ⟶ rawTelescope g) ≫ rawTelescopeAlpha g α hα = α :=
  colimit.ι_desc _ (⟨n⟩ : NatIdx.{u})

/-- The canonical chain map `coverChainComplex α ⟶ coverChainComplex (rawTelescopeAlpha g α hα)`
induced by the `n`-th colimit leg. -/
def coverChainComplexLeg (hα : g ≫ α = α) (n : ℕ) :
    coverChainComplex α ⟶ coverChainComplex (rawTelescopeAlpha g α hα) :=
  liftChainMap
    (SSet.chainComplexMap
      (simplicialCoverMapOfEq (colimit.ι (seqDiag g) ⟨n⟩ : Z ⟶ rawTelescope g) α
        (rawTelescopeAlpha g α hα) (ι_rawTelescopeAlpha g α hα n)) coeffInt.{u})
    (fun x ↦ by
      rw [← Functor.map_comp, ← Functor.map_comp, mulLeft_simplicialCoverMapOfEq])

lemma coverChainComplexEndo_comp_leg (hα : g ≫ α = α) (n : ℕ) :
    coverChainComplexEndo g α hα ≫ coverChainComplexLeg g α hα (n + 1) =
      coverChainComplexLeg g α hα n := by
  have hcov : simplicialCoverMapOfEq g α α hα ≫
      simplicialCoverMapOfEq (colimit.ι (seqDiag g) ⟨n + 1⟩ : Z ⟶ rawTelescope g) α
        (rawTelescopeAlpha g α hα) (ι_rawTelescopeAlpha g α hα (n + 1)) =
      simplicialCoverMapOfEq (colimit.ι (seqDiag g) ⟨n⟩ : Z ⟶ rawTelescope g) α
        (rawTelescopeAlpha g α hα) (ι_rawTelescopeAlpha g α hα n) := by
    ext d ⟨s, y⟩
    refine Prod.ext ?_ rfl
    exact congrArg (fun φ : Z.obj d ⟶ (rawTelescope g).obj d ↦ φ s)
      (NatTrans.congr_app (g_comp_rawTelescope_ι g n) d)
  ext m x
  have hmap := congrArg (fun ψ : (simplicialCover α).chainComplex coeffInt.{u} ⟶
      (simplicialCover (rawTelescopeAlpha g α hα)).chainComplex coeffInt.{u} ↦ ψ.f m x)
    (congrArg ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj coeffInt.{u}).map hcov)
  rw [Functor.map_comp] at hmap
  exact hmap

/-- If `H : SSet.Homotopy g (g ≫ g)` lies strictly over `α`, then `coverChainComplexEndo g α hα`
is idempotent on every homology group `H_k`. -/
theorem homologyMap_coverChainComplexEndo_idempotent (hα : g ≫ α = α)
    (H : SSet.Homotopy g (g ≫ g)) (hHα : H.h ≫ α = fst Z Δ[1] ≫ α) (k : ℕ) :
    HomologicalComplex.homologyMap (coverChainComplexEndo g α hα) k ≫
      HomologicalComplex.homologyMap (coverChainComplexEndo g α hα) k =
      HomologicalComplex.homologyMap (coverChainComplexEndo g α hα) k := by
  let Hα := simplicialCover.homotopyPostcomp H α
  have hlab : ∀ v : Z _⦋0⦌, simplicialCover.homotopyVertexLabel Hα v = 1 := by
    intro v
    unfold simplicialCover.homotopyVertexLabel
    have h1 : Hα.h.app (op ⦋1⦌) (Z.σ 0 v, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        α.app (op ⦋1⦌) (Z.σ 0 v) :=
      congrArg (fun ψ : (Z ⊗ Δ[1]) _⦋1⦌ ⟶ (BG G) _⦋1⦌ ↦
        ψ (Z.σ 0 v, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) (NatTrans.congr_app hHα (op ⦋1⦌))
    change (Hα.h.app (op ⦋1⦌) (Z.σ 0 v, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).hom = 1
    rw [h1]
    have hdeg : α.app (op ⦋1⦌) (Z.σ 0 v) = (BG G).σ 0 (α.app (op ⦋0⦌) v) :=
      congrArg (fun ψ : Z _⦋0⦌ ⟶ (BG G) _⦋1⦌ ↦ ψ v)
        (α.naturality (SimplexCategory.σ (0 : Fin 1)).op)
    rw [hdeg]
    change (α.app (op ⦋0⦌) v).map (𝟙 0) = 1
    exact (α.app (op ⦋0⦌) v).map_id 0
  let Hcov := simplicialCover.liftHomotopy α H
  have hHhom := SSet.Homotopy.congr_homologyMap Hcov coeffInt.{u} k
  let e1 : simplicialCover α ⟶ simplicialCover (g ≫ α) :=
    simplicialCoverMapOfEq (𝟙 Z) α (g ≫ α) (by rw [Category.id_comp, hα])
  have hcov1 : e1 ≫ simplicialCover.map g α = simplicialCoverMapOfEq g α α hα := by
    ext _ ⟨_, _⟩; rfl
  have hcov2 : e1 ≫ (simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (g ≫ g) α =
      simplicialCoverMapOfEq g α α hα ≫ simplicialCoverMapOfEq g α α hα := by
    ext d ⟨σ, x⟩
    refine Prod.ext rfl ?_
    change x * (simplicialCover.homotopyVertexLabel Hα _)⁻¹ = x
    rw [hlab, inv_one, mul_one]
  let U := forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}
  rw [← HomologicalComplex.homologyMap_comp]
  apply U.map_injective
  let φ₁ := coverChainComplexEndo g α hα
  let φ₂ := φ₁ ≫ φ₁
  have hU1 : HomologicalComplex.homologyMap ((U.mapHomologicalComplex _).map φ₁) k ≫
      (((coverChainComplex α).sc k).mapHomologyIso U).hom =
      (((coverChainComplex α).sc k).mapHomologyIso U).hom ≫
        U.map (HomologicalComplex.homologyMap φ₁ k) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ k).map φ₁) U
  have hU2 : HomologicalComplex.homologyMap ((U.mapHomologicalComplex _).map φ₂) k ≫
      (((coverChainComplex α).sc k).mapHomologyIso U).hom =
      (((coverChainComplex α).sc k).mapHomologyIso U).hom ≫
        U.map (HomologicalComplex.homologyMap φ₂ k) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ _ k).map φ₂) U
  let e : (U.mapHomologicalComplex _).obj (coverChainComplex α) ≅
      (simplicialCover α).chainComplex coeffInt.{u} :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by ext x; rfl)
  have hφ1U : (U.mapHomologicalComplex _).map φ₁ =
      e.hom ≫ SSet.chainComplexMap (e1 ≫ simplicialCover.map g α) coeffInt.{u} ≫ e.inv := by
    rw [hcov1]; ext _ _; rfl
  have hφ2U : (U.mapHomologicalComplex _).map φ₂ =
      e.hom ≫ SSet.chainComplexMap
        (e1 ≫ (simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (g ≫ g) α) coeffInt.{u} ≫
        e.inv := by
    rw [hcov2, Functor.map_comp, hφ1U, hcov1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    rw [← Category.assoc (SSet.chainComplexMap _ _)]
    congr 1
    exact (CategoryTheory.Functor.map_comp
      ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj coeffInt.{u})
      (simplicialCoverMapOfEq g α α hα) (simplicialCoverMapOfEq g α α hα)).symm
  have hmap_eq : HomologicalComplex.homologyMap ((U.mapHomologicalComplex _).map φ₂) k =
      HomologicalComplex.homologyMap ((U.mapHomologicalComplex _).map φ₁) k := by
    rw [hφ1U, hφ2U]
    simp only [HomologicalComplex.homologyMap_comp]
    congr 2
    have hmc1 := ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj coeffInt.{u}).map_comp
      e1 ((simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (g ≫ g) α)
    have hmc2 := ((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj coeffInt.{u}).map_comp
      e1 (simplicialCover.map g α)
    change HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj coeffInt.{u}).map
          (e1 ≫ (simplicialCover.homotopyIso Hα).hom ≫ simplicialCover.map (g ≫ g) α)) k =
      HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor AddCommGrpCat.{u}).obj coeffInt.{u}).map
          (e1 ≫ simplicialCover.map g α)) k
    rw [hmc1, hmc2, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
    congr 1
    exact hHhom.symm
  rw [← cancel_epi (((coverChainComplex α).sc k).mapHomologyIso U).hom, ← hU1, ← hU2, hmap_eq]

/-- Explicit isomorphism between `(∐ fun (_ : I) ↦ coeffInt.{u})` and `I →₀ ULift.{u} ℤ`. -/
private def coprodCoeffIntIso (I : Type u) :
    (∐ fun (_ : I) ↦ coeffInt.{u}) ≅ AddCommGrpCat.of (I →₀ ULift.{u} ℤ) where
  hom := Sigma.desc fun i ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom i)
  inv := AddCommGrpCat.ofHom (Finsupp.liftAddHom fun i ↦
    (Sigma.ι (fun (_ : I) ↦ coeffInt.{u}) i).hom)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    ext ⟨a⟩
    simp
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y ihx ihy =>
      change (Sigma.desc fun i ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom i))
          ((Finsupp.liftAddHom fun i ↦ (Sigma.ι (fun _ : I ↦ coeffInt.{u}) i).hom) (x + y)) =
        x + y
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) ihx ihy
    | single i a => simp

private lemma coprodCoeffIntIso_naturality {I J : Type u} (f : I → J) :
    Sigma.map' f (fun _ ↦ 𝟙 coeffInt.{u}) ≫ (coprodCoeffIntIso J).hom =
      (coprodCoeffIntIso I).hom ≫ AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom f) := by
  apply Sigma.hom_ext
  intro i
  ext ⟨a⟩
  simp [coprodCoeffIntIso]

/-- Helper: every `m`-chain in `coverChainComplex (rawTelescopeAlpha g α hα)` lifts to some stage `N`. -/
private lemma exists_chain_lift_rawTelescope (hα : g ≫ α = α) (m : ℕ)
    (c : (coverChainComplex (rawTelescopeAlpha g α hα)).X m) :
    ∃ (N : ℕ) (cN : (coverChainComplex α).X m),
      (coverChainComplexLeg g α hα N).f m cN = c := by
  classical
  let αX := rawTelescopeAlpha g α hα
  let eZ := coprodCoeffIntIso (Z _⦋m⦌ × G)
  let eX := coprodCoeffIntIso ((rawTelescope g) _⦋m⦌ × G)
  let fc : ((rawTelescope g) _⦋m⦌ × G) →₀ ULift.{u} ℤ := eX.hom c
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋m⦌)
  have hcolimType : IsColimit (ev.mapCocone (colimit.cocone (seqDiag g))) :=
    isColimitOfPreserves ev (colimit.isColimit (seqDiag g))
  have hsurj : ∀ p : (rawTelescope g) _⦋m⦌ × G, ∃ (n : ℕ) (τ : Z _⦋m⦌),
      (colimit.ι (seqDiag g) ⟨n⟩).app (op ⦋m⦌) τ = p.1 := fun p ↦ by
    obtain ⟨j, τ, hτ⟩ := Types.jointly_surjective_of_isColimit hcolimType p.1
    exact ⟨j.val, τ, hτ⟩
  choose stageOf preOf hpreOf using hsurj
  let N : ℕ := fc.support.sup stageOf
  let liftPt : ((rawTelescope g) _⦋m⦌ × G) → (Z _⦋m⦌ × G) := fun p ↦
    if hp : p ∈ fc.support then
      (((seqDiag g).map (homOfLE ((NatIdx.le_iff ⟨stageOf p⟩ ⟨N⟩).2
        (Finset.le_sup (f := stageOf) hp)))).app (op ⦋m⦌) (preOf p), p.2)
    else
      (preOf p, p.2)
  let fcN : (Z _⦋m⦌ × G) →₀ ULift.{u} ℤ := Finsupp.mapDomain liftPt fc
  let cN : (coverChainComplex α).X m := eZ.inv fcN
  refine ⟨N, cN, ?_⟩
  let ιN : (Z _⦋m⦌ × G) → ((rawTelescope g) _⦋m⦌ × G) :=
    fun q ↦ ((colimit.ι (seqDiag g) ⟨N⟩).app (op ⦋m⦌) q.1, q.2)
  have hleg_eq : ∀ z : (coverChainComplex α).X m,
      eX.hom ((coverChainComplexLeg g α hα N).f m z) = Finsupp.mapDomain ιN (eZ.hom z) := fun z ↦
    congrArg (fun φ : (∐ fun _ : Z _⦋m⦌ × G ↦ coeffInt.{u}) ⟶
      AddCommGrpCat.of (((rawTelescope g) _⦋m⦌ × G) →₀ ULift.{u} ℤ) ↦ φ z)
      (coprodCoeffIntIso_naturality ιN)
  apply (ConcreteCategory.bijective_of_isIso eX.hom).1
  rw [hleg_eq cN]
  have hinv : eZ.hom cN = fcN :=
    congrArg (fun φ : AddCommGrpCat.of ((Z _⦋m⦌ × G) →₀ ULift.{u} ℤ) ⟶
      AddCommGrpCat.of ((Z _⦋m⦌ × G) →₀ ULift.{u} ℤ) ↦ φ fcN) eZ.inv_hom_id
  rw [hinv]
  dsimp only [fcN]
  rw [← Finsupp.mapDomain_comp]
  have hcomp_id : ∀ p ∈ fc.support, (ιN ∘ liftPt) p = p := by
    intro p hp
    dsimp only [Function.comp_apply, ιN, liftPt]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    refine Prod.ext ?_ rfl
    have hw := congrArg (fun φ : Z _⦋m⦌ ⟶ (rawTelescope g) _⦋m⦌ ↦ φ (preOf p))
      (NatTrans.congr_app (colimit.w (seqDiag g)
        (homOfLE ((NatIdx.le_iff ⟨stageOf p⟩ ⟨N⟩).2
          (Finset.le_sup (f := stageOf) hp)))) (op ⦋m⦌))
    exact hw.trans (hpreOf p)
  calc Finsupp.mapDomain (ιN ∘ liftPt) fc
      = Finsupp.mapDomain id fc := Finsupp.mapDomain_congr hcomp_id
    _ = fc := Finsupp.mapDomain_id

/-- Helper: if an `m`-chain at stage `N` maps to `0` in `coverChainComplex (rawTelescopeAlpha g α hα)`,
then it already vanishes after finitely many iterates of `coverChainComplexEndo g α hα`. -/
private lemma exists_iterate_eq_zero_of_leg_eq_zero (hα : g ≫ α = α) (m : ℕ) (N : ℕ)
    (c : (coverChainComplex α).X m)
    (hc : (coverChainComplexLeg g α hα N).f m c = 0) :
    ∃ d : ℕ, ((coverChainComplexEndo g α hα).f m)^[d] c = 0 := by
  classical
  let αX := rawTelescopeAlpha g α hα
  let eZ := coprodCoeffIntIso (Z _⦋m⦌ × G)
  let eX := coprodCoeffIntIso ((rawTelescope g) _⦋m⦌ × G)
  let fc : (Z _⦋m⦌ × G) →₀ ULift.{u} ℤ := eZ.hom c
  let ιN : (Z _⦋m⦌ × G) → ((rawTelescope g) _⦋m⦌ × G) :=
    fun q ↦ ((colimit.ι (seqDiag g) ⟨N⟩).app (op ⦋m⦌) q.1, q.2)
  have hleg_zero : Finsupp.mapDomain ιN fc = 0 := by
    have hleg_eq : eX.hom ((coverChainComplexLeg g α hα N).f m c) = Finsupp.mapDomain ιN fc :=
      congrArg (fun φ : (∐ fun _ : Z _⦋m⦌ × G ↦ coeffInt.{u}) ⟶
        AddCommGrpCat.of (((rawTelescope g) _⦋m⦌ × G) →₀ ULift.{u} ℤ) ↦ φ c)
        (coprodCoeffIntIso_naturality ιN)
    rw [← hleg_eq, hc]
    exact map_zero eX.hom.hom
  -- For every pair `p₁, p₂ ∈ fc.support` with `ιN p₁ = ιN p₂`, find `k` where `(g^[k]) p₁.1 = (g^[k]) p₂.1`.
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋m⦌)
  have hpair : ∀ p : (Z _⦋m⦌ × G) × (Z _⦋m⦌ × G),
      ∃ d : ℕ, ιN p.1 = ιN p.2 →
        (g.app (op ⦋m⦌))^[d] p.1.1 = (g.app (op ⦋m⦌))^[d] p.2.1 := by
    intro ⟨p₁, p₂⟩
    by_cases heq : ιN p₁ = ιN p₂
    · have h1 : (colimit.ι (seqDiag g) ⟨N⟩).app (op ⦋m⦌) p₁.1 =
          (colimit.ι (seqDiag g) ⟨N⟩).app (op ⦋m⦌) p₂.1 := congrArg Prod.fst heq
      let eEv : (rawTelescope g).obj (op ⦋m⦌) ≅ colimit (seqDiag g ⋙ ev) :=
        preservesColimitIso ev (seqDiag g)
      have h1' : colimit.ι (seqDiag g ⋙ ev) ⟨N⟩ p₁.1 =
          colimit.ι (seqDiag g ⋙ ev) ⟨N⟩ p₂.1 := by
        have h2 := congrArg eEv.hom h1
        have hι := ι_preservesColimitIso_hom ev (seqDiag g) ⟨N⟩
        change (ev.map (colimit.ι (seqDiag g) ⟨N⟩) ≫ eEv.hom) p₁.1 =
          (ev.map (colimit.ι (seqDiag g) ⟨N⟩) ≫ eEv.hom) p₂.1 at h2
        rwa [hι] at h2
      obtain ⟨k, f₁, f₂, hfk⟩ := (Types.FilteredColimit.colimit_eq_iff (F := seqDiag g ⋙ ev)).1 h1'
      have hfeq : f₁ = f₂ := Subsingleton.elim _ _
      subst hfeq
      have hle : N ≤ k.val := (NatIdx.le_iff ⟨N⟩ k).1 (leOfHom f₁)
      have hiter : ∀ (a b : ℕ) (hab : a ≤ b) (τ : Z _⦋m⦌),
          ((seqDiag g).map (homOfLE ((NatIdx.le_iff ⟨a⟩ ⟨b⟩).2 hab))).app
            (op ⦋m⦌) τ = (g.app (op ⦋m⦌))^[b - a] τ := by
        intro a b hab τ
        induction hab with
        | refl => simp [seqDiag, natSeqFunctor]
        | @step b' hab' ih =>
          have hm : a ≤ b' := hab'
          have hsub : b' + 1 - a = (b' - a) + 1 := Nat.succ_sub hm
          rw [hsub, Function.iterate_succ_apply']
          change (natSeqMap (fun _ ↦ Z) (fun _ ↦ g) (Nat.le_succ_of_le hm)).app (op ⦋m⦌) τ = _
          rw [natSeqMap_succ (h := hm)]
          exact congrArg (g.app (op ⦋m⦌)) ih
      refine ⟨k.val - N, fun _ ↦ ?_⟩
      have hfk' : ((seqDiag g).map (homOfLE ((NatIdx.le_iff ⟨N⟩ k).2 hle))).app
          (op ⦋m⦌) p₁.1 =
          ((seqDiag g).map (homOfLE ((NatIdx.le_iff ⟨N⟩ k).2 hle))).app
            (op ⦋m⦌) p₂.1 := hfk
      rwa [hiter N k.val hle p₁.1, hiter N k.val hle p₂.1] at hfk'
    · exact ⟨0, fun h ↦ absurd h heq⟩
  choose dOf hdOf using hpair
  let d : ℕ := (fc.support ×ˢ fc.support).sup dOf
  refine ⟨d, ?_⟩
  let gStep : (Z _⦋m⦌ × G) → (Z _⦋m⦌ × G) := fun q ↦ (g.app (op ⦋m⦌) q.1, q.2)
  let gd : (Z _⦋m⦌ × G) → (Z _⦋m⦌ × G) := fun q ↦ ((g.app (op ⦋m⦌))^[d] q.1, q.2)
  have hendo_step : ∀ z : (coverChainComplex α).X m,
      eZ.hom ((coverChainComplexEndo g α hα).f m z) =
        Finsupp.mapDomain gStep (eZ.hom z) := fun z ↦
    congrArg (fun φ : (∐ fun _ : Z _⦋m⦌ × G ↦ coeffInt.{u}) ⟶
      AddCommGrpCat.of ((Z _⦋m⦌ × G) →₀ ULift.{u} ℤ) ↦ φ z)
      (coprodCoeffIntIso_naturality gStep)
  have hendo_iter : ∀ n : ℕ, eZ.hom (((coverChainComplexEndo g α hα).f m)^[n] c) =
      Finsupp.mapDomain (fun q : Z _⦋m⦌ × G ↦ ((g.app (op ⦋m⦌))^[n] q.1, q.2)) fc := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply]
      change fc = Finsupp.mapDomain id fc
      exact Finsupp.mapDomain_id.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', hendo_step, ih, ← Finsupp.mapDomain_comp]
      congr 1; funext q
      exact Prod.ext (Function.iterate_succ_apply' _ _ _).symm rfl
  apply (ConcreteCategory.bijective_of_isIso eZ.hom).1
  rw [hendo_iter d]
  change Finsupp.mapDomain gd fc = eZ.hom.hom 0
  rw [map_zero]
  apply Finsupp.ext
  intro y
  simp only [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.zero_apply]
  by_cases hex : ∃ q₀ ∈ fc.support, gd q₀ = y
  · obtain ⟨q₀, hq₀, rfl⟩ := hex
    have hfib : fc.support.filter (fun q ↦ gd q = gd q₀) =
        fc.support.filter (fun q ↦ ιN q = ιN q₀) := by
      ext q
      simp only [Finset.mem_filter]
      refine and_congr_right fun hq ↦ ⟨fun hgd ↦ ?_, fun hι ↦ ?_⟩
      · have hgd1 : (g.app (op ⦋m⦌))^[d] q.1 = (g.app (op ⦋m⦌))^[d] q₀.1 := congrArg Prod.fst hgd
        have hgd2 : q.2 = q₀.2 := by have := congrArg Prod.snd hgd; exact this
        refine Prod.ext ?_ hgd2
        have hι_iter : ∀ (n : ℕ) (τ : Z _⦋m⦌),
            (colimit.ι (seqDiag g) ⟨N + n⟩).app (op ⦋m⦌) ((g.app (op ⦋m⦌))^[n] τ) =
              (colimit.ι (seqDiag g) ⟨N⟩).app (op ⦋m⦌) τ := by
          intro n τ
          induction n with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            have hw := congrArg (fun φ : Z _⦋m⦌ ⟶ (rawTelescope g) _⦋m⦌ ↦
              φ ((g.app (op ⦋m⦌))^[n] τ))
              (NatTrans.congr_app (g_comp_rawTelescope_ι g (N + n)) (op ⦋m⦌))
            exact hw.trans ih
        change (colimit.ι (seqDiag g) ⟨N⟩).app (op ⦋m⦌) q.1 =
          (colimit.ι (seqDiag g) ⟨N⟩).app (op ⦋m⦌) q₀.1
        rw [← hι_iter d q.1, ← hι_iter d q₀.1, hgd1]
      · have hι2 : q.2 = q₀.2 := by have := congrArg Prod.snd hι; exact this
        refine Prod.ext ?_ hι2
        have hmem : (q, q₀) ∈ fc.support ×ˢ fc.support := Finset.mem_product.2 ⟨hq, hq₀⟩
        have hle : dOf (q, q₀) ≤ d := Finset.le_sup (f := dOf) hmem
        have hbase := hdOf (q, q₀) hι
        change ((g.app (op ⦋m⦌))^[d] q.1) = ((g.app (op ⦋m⦌))^[d] q₀.1)
        rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, Function.iterate_add_apply, hbase]
    have hsum : (∑ q ∈ fc.support.filter (fun q ↦ ιN q = ιN q₀), fc q) = 0 := by
      have h0 := congrArg (fun f : (((rawTelescope g) _⦋m⦌ × G) →₀ ULift.{u} ℤ) ↦ f (ιN q₀)) hleg_zero
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.zero_apply] at h0
      simpa only [Finsupp.sum, Finsupp.single_apply, Finset.sum_filter] using h0
    have hsum' : (∑ q ∈ fc.support.filter (fun q ↦ gd q = gd q₀), fc q) = 0 := by
      rw [hfib]; exact hsum
    simpa only [Finsupp.sum, Finsupp.single_apply, Finset.sum_filter] using hsum'
  · push Not at hex
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro q hq
    simp [hex q hq]

/-- For an idempotent homology map `e` induced by `g` (over `α`), the `0`-th colimit leg
restricts to a bijection from `LinearMap.range e.hom` onto
`(coverChainComplex (rawTelescopeAlpha g α hα)).homology k`. -/
theorem bijective_coverChainComplexLeg_zero_range (hα : g ≫ α = α)
    (H : SSet.Homotopy g (g ≫ g)) (hHα : H.h ≫ α = fst Z Δ[1] ≫ α) (k : ℕ) :
    let e := HomologicalComplex.homologyMap (coverChainComplexEndo g α hα) k
    Function.Bijective
      ((HomologicalComplex.homologyMap (coverChainComplexLeg g α hα 0) k).hom.comp
        (Submodule.subtype (LinearMap.range e.hom))) := by
  intro e
  let φ := coverChainComplexEndo g α hα
  let αX := rawTelescopeAlpha g α hα
  let C_Z := coverChainComplex α
  let C_X := coverChainComplex αX
  let p : C_Z.homology k ⟶ C_X.homology k :=
    HomologicalComplex.homologyMap (coverChainComplexLeg g α hα 0) k
  have he_idem : e ≫ e = e := homologyMap_coverChainComplexEndo_idempotent g α hα H hHα k
  have he_apply : ∀ x, e (e x) = e x := fun x ↦
    congrArg (fun f : C_Z.homology k ⟶ C_Z.homology k ↦ f x) he_idem
  have hleg_comp : ∀ n : ℕ, e ≫ HomologicalComplex.homologyMap (coverChainComplexLeg g α hα (n + 1)) k =
      HomologicalComplex.homologyMap (coverChainComplexLeg g α hα n) k := fun n ↦ by
    rw [← HomologicalComplex.homologyMap_comp, coverChainComplexEndo_comp_leg]
  have hleg_iter : ∀ (n : ℕ) (x : C_Z.homology k),
      HomologicalComplex.homologyMap (coverChainComplexLeg g α hα n) k (e x) = p (e x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      have h2 := congrArg (fun f : C_Z.homology k ⟶ C_X.homology k ↦ f (e x)) (hleg_comp n)
      change HomologicalComplex.homologyMap (coverChainComplexLeg g α hα (n + 1)) k (e (e x)) =
        HomologicalComplex.homologyMap (coverChainComplexLeg g α hα n) k (e x) at h2
      rw [he_apply] at h2
      exact h2.trans ih
  have hprev : (ComplexShape.down ℕ).prev k = k + 1 := by simp
  have hnext : (ComplexShape.down ℕ).next k = k - 1 := by cases k <;> simp
  -- Helper: map any `k`-cycle `z` in `C` to `C.homology k`.
  let mkH : ∀ (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (z : C.X k),
      C.d k (k - 1) z = 0 → C.homology k := fun C z hz ↦
    (C.homologyIsoSc' (k + 1) k (k - 1) hprev hnext).inv
      ((C.sc' (k + 1) k (k - 1)).homologyπ
        ((C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.inv ⟨z, LinearMap.mem_ker.2 hz⟩))
  have hmkH_nat : ∀ {C D : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      (ψ : C ⟶ D) (z : C.X k) (hz : C.d k (k - 1) z = 0),
      HomologicalComplex.homologyMap ψ k (mkH C z hz) =
        mkH D (ψ.f k z) (by
          have hcomm := congrArg (fun f : C.X k ⟶ D.X (k - 1) ↦ f z) (ψ.comm k (k - 1))
          change D.d k (k - 1) (ψ.f k z) = ψ.f (k - 1) (C.d k (k - 1) z) at hcomm
          rw [hcomm, hz, map_zero]) := by
    intro C D ψ z hz
    dsimp only [mkH]
    have hnat' : (C.homologyIsoSc' (k + 1) k (k - 1) hprev hnext).inv ≫
        HomologicalComplex.homologyMap ψ k =
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor'
          (ModuleCat.{u} (MonoidAlgebra ℤ G)) (ComplexShape.down ℕ) (k + 1) k (k - 1)).map ψ) ≫
        (D.homologyIsoSc' (k + 1) k (k - 1) hprev hnext).inv :=
      ((HomologicalComplex.homologyFunctorIso' (ModuleCat.{u} (MonoidAlgebra ℤ G))
        (ComplexShape.down ℕ) (k + 1) k (k - 1) hprev hnext).inv.naturality ψ).symm
    rw [← ConcreteCategory.comp_apply, hnat', ConcreteCategory.comp_apply]
    congr 1
    rw [← ConcreteCategory.comp_apply, ShortComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
    congr 1
    apply (ModuleCat.mono_iff_injective (D.sc' (k + 1) k (k - 1)).iCycles).1 inferInstance
    rw [← ConcreteCategory.comp_apply, ShortComplex.cyclesMap_i, ConcreteCategory.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]
    rfl
  have hmkH_surj : ∀ (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ) (y : C.homology k),
      ∃ (z : C.X k) (hz : C.d k (k - 1) z = 0), mkH C z hz = y := by
    intro C y
    let y' := (C.homologyIsoSc' (k + 1) k (k - 1) hprev hnext).hom y
    obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (C.sc' (k + 1) k (k - 1)).homologyπ).1
      inferInstance y'
    let zpair := (C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.hom c
    refine ⟨zpair.1, LinearMap.mem_ker.1 zpair.2, ?_⟩
    dsimp only [mkH]
    have hinv : (C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.inv
        ⟨zpair.1, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 zpair.2)⟩ = c :=
      congrArg (fun f : (C.sc' (k + 1) k (k - 1)).cycles ⟶ (C.sc' (k + 1) k (k - 1)).cycles ↦ f c)
        (C.sc' (k + 1) k (k - 1)).moduleCatCyclesIso.hom_inv_id
    rw [hinv, hc]
    exact congrArg (fun f : C.homology k ⟶ C.homology k ↦ f y)
      (C.homologyIsoSc' (k + 1) k (k - 1) hprev hnext).hom_inv_id
  have hmkH_eq_zero_iff : ∀ (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
      (z : C.X k) (hz : C.d k (k - 1) z = 0),
      mkH C z hz = 0 ↔ ∃ b : C.X (k + 1), C.d (k + 1) k b = z := by
    intro C z hz
    let SC := C.sc' (k + 1) k (k - 1)
    constructor
    · intro h0
      have hπ0 : SC.homologyπ (SC.moduleCatCyclesIso.inv ⟨z, LinearMap.mem_ker.2 hz⟩) = 0 := by
        apply (ModuleCat.mono_iff_injective (C.homologyIsoSc' (k + 1) k (k - 1) hprev hnext).inv).1
          inferInstance
        exact h0.trans (map_zero _).symm
      have hexact : (ShortComplex.mk SC.toCycles SC.homologyπ SC.toCycles_comp_homologyπ).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ SC.homologyIsCokernel
      obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).1 hexact
        (LinearMap.mem_ker.2 hπ0)
      refine ⟨b, ?_⟩
      have hb' := congrArg SC.moduleCatCyclesIso.hom hb
      rw [← ConcreteCategory.comp_apply, ShortComplex.toCycles_moduleCatCyclesIso_hom,
        ← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply] at hb'
      exact congrArg Subtype.val hb'
    · rintro ⟨b, hb⟩
      dsimp only [mkH]
      have h1 : SC.moduleCatCyclesIso.inv ⟨z, LinearMap.mem_ker.2 hz⟩ = SC.toCycles b := by
        apply (ModuleCat.mono_iff_injective SC.moduleCatCyclesIso.hom).1 inferInstance
        rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply,
          ← ConcreteCategory.comp_apply, ShortComplex.toCycles_moduleCatCyclesIso_hom]
        exact Subtype.ext hb.symm
      rw [h1]
      change (C.homologyIsoSc' (k + 1) k (k - 1) hprev hnext).inv
        ((SC.toCycles ≫ SC.homologyπ) b) = 0
      rw [ShortComplex.toCycles_comp_homologyπ]; simp
  -- Restrict `p.hom` to `LinearMap.range e.hom`.
  let f : LinearMap.range e.hom →ₗ[MonoidAlgebra ℤ G] C_X.homology k :=
    p.hom.comp (Submodule.subtype (LinearMap.range e.hom))
  have hiter_comm : ∀ (d : ℕ) (i j : ℕ) (z : C_Z.X i),
      C_Z.d i j (((φ.f i)^[d]) z) = ((φ.f j)^[d]) (C_Z.d i j z) := by
    intro d i j z
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hcomm := congrArg (fun f : C_Z.X i ⟶ C_Z.X j ↦ f (((φ.f i)^[d]) z)) (φ.comm i j)
      change C_Z.d i j (φ.f i (((φ.f i)^[d]) z)) = φ.f j (C_Z.d i j (((φ.f i)^[d]) z)) at hcomm
      rw [hcomm, ih]
  have hiter_leg : ∀ (n d : ℕ) (m : ℕ) (z : C_Z.X m),
      (coverChainComplexLeg g α hα (n + d)).f m (((φ.f m)^[d]) z) =
        (coverChainComplexLeg g α hα n).f m z := by
    intro n d m z
    induction d generalizing n z with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply, show n + (d + 1) = (n + 1) + d from by omega,
        ih (n + 1) (φ.f m z)]
      have h1 := congrArg (fun ψ : C_Z ⟶ C_X ↦ ψ.f m z) (coverChainComplexEndo_comp_leg g α hα n)
      exact h1
  have hmkH_congr : ∀ {C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ}
      {z₁ z₂ : C.X k} (h₁ : C.d k (k - 1) z₁ = 0) (h₂ : C.d k (k - 1) z₂ = 0),
      z₁ = z₂ → mkH C z₁ h₁ = mkH C z₂ h₂ := by
    rintro _ _ _ _ _ rfl; rfl
  have hiter_hom : ∀ (d : ℕ) (z : C_Z.X k) (hz : C_Z.d k (k - 1) z = 0),
      (e^[d]) (mkH C_Z z hz) =
        mkH C_Z (((φ.f k)^[d]) z) (by rw [hiter_comm, hz, Function.iterate_fixed (map_zero _)]) := by
    intro d z hz
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih,
        hmkH_nat φ (((φ.f k)^[d]) z) (by rw [hiter_comm, hz, Function.iterate_fixed (map_zero _)])]
      have heq : (φ.f k) (((φ.f k)^[d]) z) = ((φ.f k)^[d + 1]) z :=
        (Function.iterate_succ_apply' _ d z).symm
      exact hmkH_congr
        (by rw [heq, hiter_comm, hz, Function.iterate_fixed (map_zero _)])
        (by rw [hiter_comm, hz, Function.iterate_fixed (map_zero _)]) heq
  -- Surjectivity of `f`:
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨c, hc_cyc, rfl⟩ := hmkH_surj C_X y
    obtain ⟨N, cN, hcN⟩ := exists_chain_lift_rawTelescope g α hα k c
    have hd0 : (coverChainComplexLeg g α hα N).f (k - 1) (C_Z.d k (k - 1) cN) = 0 := by
      have hcomm := congrArg (fun ψ : C_Z.X k ⟶ C_X.X (k - 1) ↦ ψ cN)
        ((coverChainComplexLeg g α hα N).comm k (k - 1))
      change C_X.d k (k - 1) ((coverChainComplexLeg g α hα N).f k cN) =
        (coverChainComplexLeg g α hα N).f (k - 1) (C_Z.d k (k - 1) cN) at hcomm
      rw [← hcomm, hcN, hc_cyc]
    obtain ⟨d, hd⟩ := exists_iterate_eq_zero_of_leg_eq_zero g α hα (k - 1) N (C_Z.d k (k - 1) cN) hd0
    let cM : C_Z.X k := ((φ.f k)^[d]) cN
    have hcM_cyc : C_Z.d k (k - 1) cM = 0 := by
      dsimp only [cM]; rw [hiter_comm, hd]
    let xM : C_Z.homology k := mkH C_Z cM hcM_cyc
    refine ⟨⟨e xM, xM, rfl⟩, ?_⟩
    change p (e xM) = mkH C_X c hc_cyc
    have h1 := congrArg (fun f : C_Z.homology k ⟶ C_X.homology k ↦ f xM) (hleg_comp (N + d))
    change HomologicalComplex.homologyMap (coverChainComplexLeg g α hα (N + d + 1)) k (e xM) =
      HomologicalComplex.homologyMap (coverChainComplexLeg g α hα (N + d)) k xM at h1
    rw [hleg_iter (N + d + 1) xM] at h1
    rw [h1]
    dsimp only [xM]
    rw [hmkH_nat (coverChainComplexLeg g α hα (N + d)) cM hcM_cyc]
    have heq : (coverChainComplexLeg g α hα (N + d)).f k cM = c := by
      dsimp only [cM]; rw [hiter_leg N d k cN, hcN]
    exact hmkH_congr (by rw [heq]; exact hc_cyc) hc_cyc heq
  -- Injectivity of `f`:
  have hf_inj : Function.Injective f := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    suffices h0 : ∀ x : C_Z.homology k, x ∈ LinearMap.range e.hom → p x = 0 → x = 0 by
      apply Subtype.ext
      exact sub_eq_zero.1 (h0 (a - b) (Submodule.sub_mem _ ha hb) (by
        rw [map_sub]; exact sub_eq_zero.2 hab))
    intro x ⟨u, hu⟩ hpx
    have hex : e x = x := by rw [← hu]; exact he_apply u
    obtain ⟨z, hz_cyc, rfl⟩ := hmkH_surj C_Z x
    rw [hmkH_nat (coverChainComplexLeg g α hα 0) z hz_cyc] at hpx
    have hzX : C_X.d k (k - 1) ((coverChainComplexLeg g α hα 0).f k z) = 0 := by
      have hcomm := congrArg (fun ψ : C_Z.X k ⟶ C_X.X (k - 1) ↦ ψ z)
        ((coverChainComplexLeg g α hα 0).comm k (k - 1))
      change C_X.d k (k - 1) ((coverChainComplexLeg g α hα 0).f k z) =
        (coverChainComplexLeg g α hα 0).f (k - 1) (C_Z.d k (k - 1) z) at hcomm
      rw [hcomm, hz_cyc, map_zero]
    obtain ⟨bX, hbX⟩ := (hmkH_eq_zero_iff C_X _ hzX).1 hpx
    obtain ⟨N, bN, hbN⟩ := exists_chain_lift_rawTelescope g α hα (k + 1) bX
    let diff : C_Z.X k := ((φ.f k)^[N]) z - C_Z.d (k + 1) k bN
    have hdiff0 : (coverChainComplexLeg g α hα N).f k diff = 0 := by
      dsimp only [diff]
      rw [map_sub, show (coverChainComplexLeg g α hα N).f k (((φ.f k)^[N]) z) =
          (coverChainComplexLeg g α hα 0).f k z from by
        have h := hiter_leg 0 N k z; rwa [Nat.zero_add] at h]
      have hcomm := congrArg (fun ψ : C_Z.X (k + 1) ⟶ C_X.X k ↦ ψ bN)
        ((coverChainComplexLeg g α hα N).comm (k + 1) k)
      change C_X.d (k + 1) k ((coverChainComplexLeg g α hα N).f (k + 1) bN) =
        (coverChainComplexLeg g α hα N).f k (C_Z.d (k + 1) k bN) at hcomm
      rw [← hcomm, hbN, hbX, sub_self]
    obtain ⟨d, hd⟩ := exists_iterate_eq_zero_of_leg_eq_zero g α hα k N diff hdiff0
    have hbdry : C_Z.d (k + 1) k (((φ.f (k + 1))^[d]) bN) = ((φ.f k)^[d + N]) z := by
      rw [hiter_comm, Function.iterate_add_apply]
      have hsub : ((φ.f k)^[d]) (((φ.f k)^[N]) z) - ((φ.f k)^[d]) (C_Z.d (k + 1) k bN) = 0 := by
        have hlin : ∀ (n : ℕ) (v w : C_Z.X k),
            ((φ.f k)^[n]) (v - w) = ((φ.f k)^[n]) v - ((φ.f k)^[n]) w := by
          intro n v w
          induction n with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply', ih, map_sub]
        rw [← hlin]; exact hd
      exact (sub_eq_zero.1 hsub).symm
    have hiter0 : (e^[d + N]) (mkH C_Z z hz_cyc) = 0 := by
      rw [hiter_hom (d + N) z hz_cyc]
      exact (hmkH_eq_zero_iff C_Z _
        (by rw [hiter_comm, hz_cyc, Function.iterate_fixed (map_zero _)])).2
        ⟨((φ.f (k + 1))^[d]) bN, hbdry⟩
    have he_iter : ∀ n : ℕ, (e^[n]) (mkH C_Z z hz_cyc) = mkH C_Z z hz_cyc := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hex]
    rw [he_iter (d + N)] at hiter0
    exact hiter0
  exact ⟨hf_inj, hf_surj⟩

/-- For an idempotent homology map `e` induced by `g` (over `α`), the `0`-th colimit leg
maps `LinearMap.range e.hom` isomorphically onto `(coverChainComplex (rawTelescopeAlpha g α hα)).homology k`. -/
theorem coverChainComplex_homology_rawTelescope_iso (hα : g ≫ α = α)
    (H : SSet.Homotopy g (g ≫ g)) (hHα : H.h ≫ α = fst Z Δ[1] ≫ α) (k : ℕ) :
    let e := HomologicalComplex.homologyMap (coverChainComplexEndo g α hα) k
    Nonempty (LinearMap.range e.hom ≃ₗ[MonoidAlgebra ℤ G]
      (coverChainComplex (rawTelescopeAlpha g α hα)).homology k) :=
  ⟨LinearEquiv.ofBijective _ (bijective_coverChainComplexLeg_zero_range g α hα H hHα k)⟩

end TelescopeHomology

end

end HigherToposTheory
