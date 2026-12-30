module

public import HigherToposTheory.Chapter1.ClosedPartial
public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.WeakHausdorffImages
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Topology.Category.CompactlyGenerated
public import Mathlib.Topology.CompactOpen

import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The right adjoint to base change of k-spaces over a weakly Hausdorff base

Let `K = CompactlyGenerated.{u, u}` be Mathlib's category of k-spaces, with no separation
condition. For a map `f : A ⟶ B` in `K` with `B` weakly Hausdorff, pullback
`Over.pullback f : Over B ⥤ Over A` has an explicit right adjoint
`KSpaceDependentProduct.piFunctor`, with no separation condition on `A` or on total spaces
(`KSpaceDependentProduct.piAdj`). This supplies the positive model asked for in
[HTT Remark 7.1.5.4, printed p. 707](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725):
k-space total spaces over a weakly Hausdorff base, in which base change commutes with
colimits.

The construction follows May–Sigurdsson, *Parametrized Homotopy Theory*,
[§1.3, Definitions 1.3.6–1.3.7 and (1.3.9)](https://ncatlab.org/nlab/files/MaySigurdsson_ParametrizedHomotopyTheory.pdf#page=29),
forming the dependent product directly with closed partial maps:

* `kProd`, `kFunction`, `kFunctionHomEquiv`: the k-ified product and compact-open function
  space, with the exponential bijection on all k-spaces. The proofs adapt the separation-free
  arguments of `HigherToposTheory.cgFunctionAdjunction`.
* `partObj`: the closed-partial-map classifier `ClosedPartial.PartialClassifier W` is a k-space
  (`partialK`).
* `domain_closed`: over a weakly Hausdorff base the equal-value locus in `A ×ₖ T` is closed;
  `closedConeIsLimit` shows it is a pullback in `K`.
* `piFunctor`: `Π_f W` is the pullback of `kPostcomp (partMap W.hom)` along the transpose
  `lambda : B ⟶ [A, PartialClassifier A]ₖ` of the partial map `(a, b) ↦ a` defined on the
  graph of `f`.
* `piHomEquiv`, `explicitPiAdj`, `piAdj`: the adjunction, with pointwise unit and counit
  (`explicitPiAdj_unit_fn_in`, `explicitPiAdj_counit_apply`); `preservesColimits_pullback`.
* `pullbackProdIso`: `f^*(X ×ₖ S) ≅ (f^* X) ×ₖ S`, the coordinate isomorphism on the
  generating cells of a relative realization.

The pullback instance `kHasPullbacks` is scoped to this namespace. The base must be weakly
Hausdorff; concrete witnesses that `Π_f W` and colimits in `K/I` need not be weakly Hausdorff
are in `Examples/KSpaceDependentProduct.lean`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set Topology
open scoped Topology

universe u

namespace HigherToposTheory.KSpaceDependentProduct

noncomputable section

/-- A continuous map as a morphism of k-spaces. -/
abbrev kHom {X Y : CompactlyGenerated.{u, u}} (f : C(X, Y)) : X ⟶ Y :=
  ConcreteCategory.ofHom (C := CompactlyGenerated.{u, u}) f

/-- The continuous map underlying a morphism of k-spaces. -/
abbrev kMap {X Y : CompactlyGenerated.{u, u}} (f : X ⟶ Y) : C(X, Y) :=
  ConcreteCategory.hom f

theorem kHom_ext {X Y : CompactlyGenerated.{u, u}} {f g : X ⟶ Y}
    (h : ∀ x, kMap f x = kMap g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-- The k-ification of a topological space: the same type with the compactly generated
topology. -/
def kGen (E : Type u) [TopologicalSpace E] : CompactlyGenerated.{u, u} :=
  { toTop := @TopCat.of E (TopologicalSpace.compactlyGenerated.{u} E)
    is_compactly_generated := compactGeneration_isCompactlyGenerated E }

/-- The identity function `kGen E → E` is continuous. -/
def kVal (E : Type u) [TopologicalSpace E] : C(kGen E, E) where
  toFun x := x
  continuous_toFun := by
    have h := continuous_le_dom (compactGeneration_refines E) (continuous_id (X := E))
    exact h

/-- A continuous map from a k-space into `E` is continuous into `kGen E`. -/
def kLift {T : CompactlyGenerated.{u, u}} {E : Type u} [TopologicalSpace E] (g : C(T, E)) : T ⟶ kGen E :=
  kHom ⟨g, continuous_into_compactGeneration g⟩

/-! ### Products and the exponential -/

/-- The product of k-spaces: the k-ification of the product topology. -/
abbrev kProd (X Y : CompactlyGenerated.{u, u}) : CompactlyGenerated.{u, u} := kGen (X × Y)

/-- The first projection from the k-product. -/
def kFst (X Y : CompactlyGenerated.{u, u}) : kProd X Y ⟶ X :=
  kHom (ContinuousMap.fst.comp (kVal (X × Y)))

/-- The second projection from the k-product. -/
def kSnd (X Y : CompactlyGenerated.{u, u}) : kProd X Y ⟶ Y :=
  kHom (ContinuousMap.snd.comp (kVal (X × Y)))

/-- The pairing of two maps into the k-product. -/
def kPair {T X Y : CompactlyGenerated.{u, u}} (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ kProd X Y :=
  kLift ((kMap f).prodMk (kMap g))

@[simp] theorem kPair_fst {T X Y : CompactlyGenerated.{u, u}} (f : T ⟶ X) (g : T ⟶ Y) :
    kPair f g ≫ kFst X Y = f := kHom_ext fun _ => rfl

@[simp] theorem kPair_snd {T X Y : CompactlyGenerated.{u, u}} (f : T ⟶ X) (g : T ⟶ Y) :
    kPair f g ≫ kSnd X Y = g := kHom_ext fun _ => rfl

/-- The k-product with its projections is a categorical product in `K`. -/
def kProdLimit (X Y : CompactlyGenerated.{u, u}) : IsLimit (BinaryFan.mk (kFst X Y) (kSnd X Y)) :=
  BinaryFan.IsLimit.mk _ kPair (fun _ _ => kPair_fst _ _) (fun _ _ => kPair_snd _ _)
    (by
      intro T f g m h₁ h₂
      apply kHom_ext
      intro t
      exact Prod.ext (congrArg (fun a => kMap a t) h₁) (congrArg (fun a => kMap a t) h₂))

/-- The function space of k-spaces: the k-ification of the compact-open topology. -/
abbrev kFunction (X Y : CompactlyGenerated.{u, u}) : CompactlyGenerated.{u, u} := kGen C(X, Y)

/-- A point of `[X, Y]ₖ` as a continuous map; this is continuous into the compact-open
topology. -/
abbrev toCM {X Y : CompactlyGenerated.{u, u}} : C(kFunction X Y, C(X, Y)) := kVal C(X, Y)

/-- Evaluation `X ×ₖ [X, Y]ₖ → Y`. -/
def kEvaluate (X Y : CompactlyGenerated.{u, u}) : kProd X (kFunction X Y) ⟶ Y :=
  kHom ⟨fun p => toCM (kMap (kSnd X (kFunction X Y)) p) (kMap (kFst X (kFunction X Y)) p), by
    apply continuous_from_uCompactlyGeneratedSpace
    intro L g
    let x : C(L, X) := (kMap (kFst X (kFunction X Y))).comp g
    let h : C(L, C(X, Y)) := toCM.comp ((kMap (kSnd X (kFunction X Y))).comp g)
    have hc : Continuous (fun l : L => (h l).comp x) :=
      (ContinuousMap.continuous_precomp x).comp h.continuous
    exact hc.eval continuous_id⟩

/-- The transpose `Z → [X, Y]ₖ` of a map `X ×ₖ Z → Y`. -/
def kCurry {X Z Y : CompactlyGenerated.{u, u}} (f : kProd X Z ⟶ Y) : Z ⟶ kFunction X Y :=
  let transpose : C(Z, C(X, Y)) :=
    ⟨fun z => (kMap f).comp (kMap (kPair (𝟙 X) (kHom (ContinuousMap.const X z)))), by
      apply continuous_from_uCompactlyGeneratedSpace
      intro L g
      let : UCompactlyGeneratedSpace.{u} (L × X) :=
        compactlyGenerated_prod_of_compactHausdorff L X
      let p : C(L × X, X × Z) :=
        ⟨fun w => (w.2, g w.1), continuous_snd.prodMk (g.continuous.comp continuous_fst)⟩
      let q : C(L × X, kProd X Z) := ⟨p, continuous_into_compactGeneration p⟩
      exact (ContinuousMap.curry ((kMap f).comp q)).continuous⟩
  kLift transpose

/-- The inverse transpose of a map `Z → [X, Y]ₖ`. -/
def kUncurry {X Z Y : CompactlyGenerated.{u, u}} (h : Z ⟶ kFunction X Y) : kProd X Z ⟶ Y :=
  kPair (kFst X Z) (kSnd X Z ≫ h) ≫ kEvaluate X Y

theorem kCurry_apply {X Z Y : CompactlyGenerated.{u, u}} (f : kProd X Z ⟶ Y) (z : Z) (x : X) :
    toCM (kMap (kCurry f) z) x = kMap f ((x, z) : X × Z) := rfl

theorem kUncurry_apply {X Z Y : CompactlyGenerated.{u, u}} (h : Z ⟶ kFunction X Y) (x : X) (z : Z) :
    kMap (kUncurry h) ((x, z) : X × Z) = toCM (kMap h z) x := rfl

/-- Postcomposition `[X, Y]ₖ → [X, Y']ₖ`. -/
def kPostcomp {X Y Y' : CompactlyGenerated.{u, u}} (f : Y ⟶ Y') : kFunction X Y ⟶ kFunction X Y' :=
  let c : C(kFunction X Y, C(X, Y')) :=
    ⟨fun g => (kMap f).comp (toCM g),
      (ContinuousMap.continuous_postcomp _).comp toCM.continuous⟩
  kLift c

theorem kPostcomp_apply {X Y Y' : CompactlyGenerated.{u, u}} (f : Y ⟶ Y') (g : kFunction X Y) (x : X) :
    toCM (kMap (kPostcomp f) g) x = kMap f (toCM g x) := rfl

theorem toCM_ext {X Y : CompactlyGenerated.{u, u}} {g h : kFunction X Y}
    (e : ∀ x, toCM g x = toCM h x) : g = h :=
  ContinuousMap.ext e

/-- The functor `X ×ₖ -`. -/
def kProdFunctor (X : CompactlyGenerated.{u, u}) : CompactlyGenerated.{u, u} ⥤ CompactlyGenerated.{u, u} where
  obj Z := kProd X Z
  map f := kPair (kFst X _) (kSnd X _ ≫ f)
  map_id _ := kHom_ext fun _ => rfl
  map_comp _ _ := kHom_ext fun _ => rfl

/-- The functor `[X, -]ₖ`. -/
def kFunctionFunctor (X : CompactlyGenerated.{u, u}) : CompactlyGenerated.{u, u} ⥤ CompactlyGenerated.{u, u} where
  obj Y := kFunction X Y
  map f := kPostcomp f
  map_id _ := kHom_ext fun _ => toCM_ext fun _ => rfl
  map_comp _ _ := kHom_ext fun _ => toCM_ext fun _ => rfl

/-- The exponential bijection for arbitrary k-spaces, with no separation condition. -/
def kFunctionHomEquiv (X Z Y : CompactlyGenerated.{u, u}) : (kProd X Z ⟶ Y) ≃ (Z ⟶ kFunction X Y) where
  toFun := kCurry
  invFun := kUncurry
  left_inv _ := kHom_ext fun _ => rfl
  right_inv _ := kHom_ext fun _ => toCM_ext fun _ => rfl

/-- `X ×ₖ -` is left adjoint to `[X, -]ₖ` on all k-spaces. -/
def kFunctionAdj (X : CompactlyGenerated.{u, u}) : kProdFunctor X ⊣ kFunctionFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z Y => kFunctionHomEquiv X Z Y
      homEquiv_naturality_left_symm := fun _ _ => kHom_ext fun _ => rfl
      homEquiv_naturality_right := fun _ _ => kHom_ext fun _ => toCM_ext fun _ => rfl }

/-! ### Subspaces and the partial-map classifier -/

/-- A closed subspace of a k-space is a k-space; no separation condition is needed. -/
theorem closedSubtypeK {E : Type u} [TopologicalSpace E]
    [UCompactlyGeneratedSpace.{u} E] {s : Set E} (hs : IsClosed s) :
    UCompactlyGeneratedSpace.{u} s := by
  apply uCompactlyGeneratedSpace_of_isClosed
  intro t ht
  have hc : IsClosed ((Subtype.val : s → E) '' t) := by
    apply UCompactlyGeneratedSpace.isClosed
    intro L g
    let d : Set L := g ⁻¹' s
    have hd : IsClosed d := hs.preimage g.continuous
    have : CompactSpace d := isCompact_iff_compactSpace.1 hd.isCompact
    let L' := CompHaus.of d
    let g' : C(L', s) := ⟨fun l => ⟨g l.val, l.prop⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have h' := ht L' g'
    have heq : g ⁻¹' ((Subtype.val : s → E) '' t) =
        (Subtype.val : d → L) '' (g' ⁻¹' t) := by
      ext l
      constructor
      · rintro ⟨x, hx, he⟩
        have hls : g l ∈ s := he ▸ x.prop
        refine ⟨⟨l, hls⟩, ?_, rfl⟩
        change (⟨g l, hls⟩ : s) ∈ t
        exact (Subtype.ext he : x = ⟨g l, hls⟩) ▸ hx
      · rintro ⟨l', hl', rfl⟩
        exact ⟨g' l', hl', rfl⟩
    rw [heq]
    exact hd.isClosedEmbedding_subtypeVal.isClosedMap _ h'
  have hpre := hc.preimage (continuous_subtype_val : Continuous (Subtype.val : s → E))
  rwa [preimage_image_eq _ Subtype.val_injective] at hpre

/-- An open subspace of a k-space is a k-space; no separation condition is needed. -/
theorem openSubtypeK {E : Type u} [TopologicalSpace E]
    [UCompactlyGeneratedSpace.{u} E] {s : Set E} (hs : IsOpen s) :
    UCompactlyGeneratedSpace.{u} s := by
  apply uCompactlyGeneratedSpace_of_isOpen
  intro t ht
  have hc : IsOpen ((Subtype.val : s → E) '' t) := by
    apply UCompactlyGeneratedSpace.isOpen
    intro L g
    rw [isOpen_iff_forall_mem_open]
    rintro l ⟨x, hx, hxl⟩
    have hls : g l ∈ s := hxl ▸ x.prop
    -- A compact neighbourhood of `l` inside the open preimage of `s`.
    obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds
      ((hs.preimage g.continuous).mem_nhds hls)
    have : CompactSpace N := isCompact_iff_compactSpace.1 hNc
    let L' := CompHaus.of N
    let g' : C(L', s) := ⟨fun n => ⟨g n.val, hNs n.prop⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have h' : IsOpen (g' ⁻¹' t) := ht L' g'
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 h'
    refine ⟨O ∩ interior N, ?_, hO.inter isOpen_interior, ?_, mem_interior_iff_mem_nhds.2 hN⟩
    · rintro m ⟨hmO, hmN⟩
      have hm : (⟨m, interior_subset hmN⟩ : N) ∈ g' ⁻¹' t := by
        rw [← hOeq]; exact hmO
      exact ⟨_, hm, rfl⟩
    · have hl : (⟨l, mem_of_mem_nhds hN⟩ : N) ∈ g' ⁻¹' t := by
        change (⟨g l, _⟩ : s) ∈ t
        exact (Subtype.ext hxl : x = ⟨g l, _⟩) ▸ hx
      rw [← hOeq] at hl
      exact hl
  have hpre := hc.preimage (continuous_subtype_val : Continuous (Subtype.val : s → E))
  rwa [preimage_image_eq _ Subtype.val_injective] at hpre

/-- The closed-partial-map classifier of a k-space is a k-space, with its original topology.
The test map is the one-point compactification of `ℕ` sending `∞` into `W` and every finite
point to `outside`. -/
theorem partialK {W : Type u} [TopologicalSpace W]
    [UCompactlyGeneratedSpace.{u} W] :
    UCompactlyGeneratedSpace.{u} (ClosedPartial.PartialClassifier W) := by
  apply uCompactlyGeneratedSpace_of_isClosed
  intro S hS
  have hW : IsClosed (ClosedPartial.incl ⁻¹' S) := by
    apply UCompactlyGeneratedSpace.isClosed
    intro L f
    exact hS L ((ClosedPartial.inclMap W).comp f)
  apply (ClosedPartial.isClosed_iff S).2
  by_cases hout : (ClosedPartial.outside : ClosedPartial.PartialClassifier W) ∈ S
  · left
    apply eq_univ_of_forall
    intro z
    rcases ClosedPartial.cases_point z with hz | ⟨w, rfl⟩
    · rwa [hz]
    · by_contra hw
      let L := CompHaus.of (ULift.{u} (OnePoint ℕ))
      let zInf : L := ULift.up OnePoint.infty
      let d : Set L := {zInf}
      let c : C(d, W) := ContinuousMap.const _ w
      let g : C(L, ClosedPartial.PartialClassifier W) :=
        ClosedPartial.extension isClosed_singleton c
      have hclosed := (hS L g).preimage
        (continuous_uliftUp : Continuous (ULift.up : OnePoint ℕ → ULift.{u} (OnePoint ℕ)))
      have hpre : (ULift.up : OnePoint ℕ → ULift.{u} (OnePoint ℕ)) ⁻¹' (g ⁻¹' S) =
          ({OnePoint.infty} : Set (OnePoint ℕ))ᶜ := by
        ext x
        by_cases hx : x = OnePoint.infty
        · subst x
          change ClosedPartial.extend c zInf ∈ S ↔
            OnePoint.infty ∈ ({OnePoint.infty} : Set (OnePoint ℕ))ᶜ
          rw [ClosedPartial.extend_mem c (mem_singleton zInf)]
          change ClosedPartial.incl w ∈ S ↔ _
          simpa using hw
        · have hx' : (ULift.up x : L) ∉ d := by
            intro h
            exact hx (congrArg ULift.down h)
          change ClosedPartial.extend c (ULift.up x) ∈ S ↔
            x ∈ ({OnePoint.infty} : Set (OnePoint ℕ))ᶜ
          rw [ClosedPartial.extend_notMem c hx']
          simp [hout, hx]
      rw [hpre, OnePoint.compl_infty] at hclosed
      have heq : Set.range ((↑) : ℕ → OnePoint ℕ) = univ := by
        have h := (OnePoint.denseRange_coe (X := ℕ)).closure_eq
        rwa [hclosed.closure_eq] at h
      exact OnePoint.infty_notMem_range_coe (by rw [heq]; exact mem_univ _)
  · exact Or.inr ⟨hout, hW⟩

/-- The closed-partial-map classifier `W⁺` as a k-space. -/
abbrev partObj (W : CompactlyGenerated.{u, u}) : CompactlyGenerated.{u, u} :=
  have : UCompactlyGeneratedSpace.{u} (ClosedPartial.PartialClassifier W) := partialK
  CompactlyGenerated.of (ClosedPartial.PartialClassifier W)

/-- The map `W⁺ → V⁺` induced by `W → V`. -/
def partMap {W V : CompactlyGenerated.{u, u}} (f : W ⟶ V) : partObj W ⟶ partObj V :=
  kHom (ClosedPartial.mapPart (kMap f))

/-! ### Closed equal-value loci over a weakly Hausdorff base -/

/-- Two maps from a compact Hausdorff space into a weakly Hausdorff space agree on a closed
set. -/
theorem equalOnProbe {B : Type u} [TopologicalSpace B] (hB : IsWeakHausdorff B)
    (L : CompHaus.{u}) (f g : C(L, B)) : IsClosed {x : L | f x = g x} := by
  let M := CompHaus.of (L ⊕ L)
  let h : C(M, B) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have : T2Space (Set.range h) := hB.t2Space_range M h
  let f' : C(L, Set.range h) := ⟨fun x => ⟨f x, ⟨Sum.inl x, rfl⟩⟩, f.continuous.subtype_mk _⟩
  let g' : C(L, Set.range h) := ⟨fun x => ⟨g x, ⟨Sum.inr x, rfl⟩⟩, g.continuous.subtype_mk _⟩
  convert isClosed_eq f'.continuous g'.continuous using 1
  ext x
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Two maps from a k-space into a weakly Hausdorff space agree on a closed set. -/
theorem kClosedEq {E B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f g : E ⟶ B) :
    IsClosed {x : E | kMap f x = kMap g x} := by
  apply UCompactlyGeneratedSpace.isClosed
  intro L h
  exact equalOnProbe hB L ((kMap f).comp h) ((kMap g).comp h)

/-- The equal-value locus `{(a, t) | f a = q t}` in `A ×ₖ T`. -/
def domain {A B T : CompactlyGenerated.{u, u}} (f : A ⟶ B) (q : T ⟶ B) : Set (kProd A T) :=
  {p | kMap f (p : A × T).1 = kMap q (p : A × T).2}

theorem domain_closed {A B T : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    (f : A ⟶ B) (q : T ⟶ B) : IsClosed (domain f q) :=
  kClosedEq hB (kFst A T ≫ f) (kSnd A T ≫ q)

/-- The pullback `A ×_B T` as the closed equal-value subspace of `A ×ₖ T`. -/
abbrev closedPB {A B T : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B) (q : T ⟶ B) : CompactlyGenerated.{u, u} :=
  have : UCompactlyGeneratedSpace.{u} (domain f q) := closedSubtypeK (domain_closed hB f q)
  CompactlyGenerated.of (domain f q)

/-- The projection `A ×_B T → A`. -/
def closedFst {A B T : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B) (q : T ⟶ B) :
    closedPB hB f q ⟶ A :=
  kHom ⟨fun p => (p.val : A × T).1, (kMap (kFst A T)).continuous.comp continuous_subtype_val⟩

/-- The projection `A ×_B T → T`. -/
def closedSnd {A B T : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B) (q : T ⟶ B) :
    closedPB hB f q ⟶ T :=
  kHom ⟨fun p => (p.val : A × T).2, (kMap (kSnd A T)).continuous.comp continuous_subtype_val⟩

/-- The lift into `A ×_B T` of a pair of maps agreeing in `B`. -/
def closedLift {A B T L : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    {f : A ⟶ B} {q : T ⟶ B} (a : L ⟶ A) (t : L ⟶ T) (h : a ≫ f = t ≫ q) :
    L ⟶ closedPB hB f q :=
  kHom ⟨fun l => ⟨((kMap a l, kMap t l) : A × T), congrArg (fun g => kMap g l) h⟩,
    (kMap (kPair a t)).continuous.subtype_mk _⟩

theorem closedLift_fst {A B T L : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    {f : A ⟶ B} {q : T ⟶ B} (a : L ⟶ A) (t : L ⟶ T) (h : a ≫ f = t ≫ q) :
    closedLift hB a t h ≫ closedFst hB f q = a := kHom_ext fun _ => rfl

theorem closedLift_snd {A B T L : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    {f : A ⟶ B} {q : T ⟶ B} (a : L ⟶ A) (t : L ⟶ T) (h : a ≫ f = t ≫ q) :
    closedLift hB a t h ≫ closedSnd hB f q = t := kHom_ext fun _ => rfl

theorem closedPB_hom_ext {A B T L : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    {f : A ⟶ B} {q : T ⟶ B} {m m' : L ⟶ closedPB hB f q}
    (h₁ : m ≫ closedFst hB f q = m' ≫ closedFst hB f q)
    (h₂ : m ≫ closedSnd hB f q = m' ≫ closedSnd hB f q) : m = m' := by
  apply kHom_ext
  intro l
  apply Subtype.ext
  exact Prod.ext (congrArg (fun g => kMap g l) h₁) (congrArg (fun g => kMap g l) h₂)

/-- The closed equal-value square. -/
def closedCone {A B T : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B) (q : T ⟶ B) :
    PullbackCone f q :=
  PullbackCone.mk (closedFst hB f q) (closedSnd hB f q) (kHom_ext fun p => p.prop)

/-- Over a weakly Hausdorff base the closed equal-value subspace is a pullback in `K`. -/
def closedConeIsLimit {A B T : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B) (q : T ⟶ B) :
    IsLimit (closedCone hB f q) :=
  PullbackCone.isLimitAux' _ fun S =>
    ⟨closedLift hB S.fst S.snd S.condition, closedLift_fst _ _ _ _, closedLift_snd _ _ _ _,
      fun h₁ h₂ => closedPB_hom_ext hB (h₁.trans (closedLift_fst _ _ _ _).symm)
        (h₂.trans (closedLift_snd _ _ _ _).symm)⟩

/-! ### Pullbacks over an arbitrary base -/

/-- The pullback in `K` over an arbitrary base: the k-ification of the ordinary pullback. -/
abbrev kPB {X Y Z : CompactlyGenerated.{u, u}} (f : X ⟶ Z) (g : Y ⟶ Z) : CompactlyGenerated.{u, u} :=
  kGen {p : X × Y // kMap f p.1 = kMap g p.2}

/-- The first projection of `kPB`. -/
def kPBFst {X Y Z : CompactlyGenerated.{u, u}} (f : X ⟶ Z) (g : Y ⟶ Z) : kPB f g ⟶ X :=
  kHom ((ContinuousMap.fst.comp ⟨Subtype.val, continuous_subtype_val⟩).comp (kVal _))

/-- The second projection of `kPB`. -/
def kPBSnd {X Y Z : CompactlyGenerated.{u, u}} (f : X ⟶ Z) (g : Y ⟶ Z) : kPB f g ⟶ Y :=
  kHom ((ContinuousMap.snd.comp ⟨Subtype.val, continuous_subtype_val⟩).comp (kVal _))

/-- The lift into `kPB`. -/
def kPBLift {X Y Z T : CompactlyGenerated.{u, u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    (x : T ⟶ X) (y : T ⟶ Y) (h : x ≫ f = y ≫ g) : T ⟶ kPB f g :=
  kLift (E := {p : X × Y // kMap f p.1 = kMap g p.2})
    ⟨fun t => ⟨(kMap x t, kMap y t), congrArg (fun a => kMap a t) h⟩,
      ((kMap x).continuous.prodMk (kMap y).continuous).subtype_mk _⟩

theorem kPB_hom_ext {X Y Z T : CompactlyGenerated.{u, u}} {f : X ⟶ Z} {g : Y ⟶ Z} {m m' : T ⟶ kPB f g}
    (h₁ : m ≫ kPBFst f g = m' ≫ kPBFst f g) (h₂ : m ≫ kPBSnd f g = m' ≫ kPBSnd f g) :
    m = m' := by
  apply kHom_ext
  intro l
  exact Subtype.ext (Prod.ext (congrArg (fun a => kMap a l) h₁)
    (congrArg (fun a => kMap a l) h₂))

/-- The pullback square of `kPB`. -/
def kPBCone {X Y Z : CompactlyGenerated.{u, u}} (f : X ⟶ Z) (g : Y ⟶ Z) : PullbackCone f g :=
  PullbackCone.mk (kPBFst f g) (kPBSnd f g) (kHom_ext fun p =>
    (p : {p : X × Y // kMap f p.1 = kMap g p.2}).prop)

/-- `kPB` is a pullback in `K`, over any base. -/
def kPBConeIsLimit {X Y Z : CompactlyGenerated.{u, u}} (f : X ⟶ Z) (g : Y ⟶ Z) : IsLimit (kPBCone f g) :=
  PullbackCone.isLimitAux' _ fun S =>
    ⟨kPBLift S.fst S.snd S.condition, kHom_ext fun _ => rfl, kHom_ext fun _ => rfl,
      fun h₁ h₂ => kPB_hom_ext (h₁.trans (kHom_ext fun _ => rfl))
        (h₂.trans (kHom_ext fun _ => rfl))⟩

/-- `K` has pullbacks. Scoped, so that the choice of global instance is left open. -/
scoped instance kHasPullbacks : HasPullbacks CompactlyGenerated.{u, u} :=
  @hasPullbacks_of_hasLimit_cospan CompactlyGenerated.{u, u} _ fun {_ _ _ f g} =>
    ⟨⟨⟨kPBCone f g, kPBConeIsLimit f g⟩⟩⟩

/-! ### The closed base-change functor -/

/-- Base change `Over B ⥤ Over A` modelled by closed equal-value subspaces. -/
def closedBaseChange {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B) :
    Over B ⥤ Over A where
  obj T := Over.mk (closedFst hB f T.hom)
  map {T T'} g := Over.homMk
    (closedLift hB (closedFst hB f T.hom) (closedSnd hB f T.hom ≫ g.left)
      (by
        rw [Category.assoc, Over.w g]
        exact (closedCone hB f T.hom).condition))
    (kHom_ext fun _ => rfl)
  map_id T := Over.OverMorphism.ext (kHom_ext fun _ => rfl)
  map_comp g h := Over.OverMorphism.ext (kHom_ext fun _ => rfl)

/-- The comparison map from the closed equal-value model to Mathlib's chosen pullback. -/
def toPullback {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B)
    (T : Over B) : closedPB hB f T.hom ⟶ pullback T.hom f :=
  pullback.lift (closedSnd hB f T.hom) (closedFst hB f T.hom) (kHom_ext fun p => p.prop.symm)

theorem toPullback_fst {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B)
    (T : Over B) : toPullback hB f T ≫ pullback.fst T.hom f = closedSnd hB f T.hom :=
  pullback.lift_fst _ _ _

theorem toPullback_snd {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B)
    (T : Over B) : toPullback hB f T ≫ pullback.snd T.hom f = closedFst hB f T.hom :=
  pullback.lift_snd _ _ _

/-- The inverse comparison map. -/
def ofPullback {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B)
    (T : Over B) : pullback T.hom f ⟶ closedPB hB f T.hom :=
  closedLift hB (pullback.snd T.hom f) (pullback.fst T.hom f) pullback.condition.symm

/-- The closed equal-value model is isomorphic to Mathlib's chosen pullback, compatibly with
both projections. -/
def closedPBIso {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B)
    (T : Over B) : closedPB hB f T.hom ≅ pullback T.hom f where
  hom := toPullback hB f T
  inv := ofPullback hB f T
  hom_inv_id := by
    apply closedPB_hom_ext hB
    · rw [Category.assoc, ofPullback, closedLift_fst, Category.id_comp]
      exact pullback.lift_snd _ _ _
    · rw [Category.assoc, ofPullback, closedLift_snd, Category.id_comp]
      exact pullback.lift_fst _ _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, toPullback_fst, Category.id_comp]
      exact closedLift_snd _ _ _ _
    · rw [Category.assoc, toPullback_snd, Category.id_comp]
      exact closedLift_fst _ _ _ _

/-- The closed model of base change agrees with Mathlib's `Over.pullback`. -/
def closedBaseChangeIso {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    (f : A ⟶ B) : closedBaseChange hB f ≅ Over.pullback f :=
  NatIso.ofComponents
    (fun T => Over.isoMk (closedPBIso hB f T) (toPullback_snd hB f T))
    (by
      intro T T' g
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_fst]
        change _ ≫ toPullback hB f T' ≫ _ = (toPullback hB f T ≫ _) ≫ _
        rw [toPullback_fst, Category.assoc]
        exact (kHom_ext fun _ => rfl : _ = closedSnd hB f T.hom ≫ g.left).trans
          (by rw [← Category.assoc, toPullback_fst])
      · simp only [Over.comp_left, Over.pullback_map_left, Category.assoc, pullback.lift_snd]
        change _ ≫ toPullback hB f T' ≫ _ = toPullback hB f T ≫ _
        rw [toPullback_snd, toPullback_snd]
        exact kHom_ext fun _ => rfl)

/-- **Generator isomorphism.** Base change commutes with k-product by a k-space `S`:
`f^*(X ×ₖ S) ≅ (f^* X) ×ₖ S` over `A`, by the coordinate maps `(a, (x, s)) ↦ ((a, x), s)`.
For `X` an open `U ⊆ B` and `S = |Δⁿ|`, this identifies the pulled-back cells
`f^*(U ×ₖ |Δⁿ|)` of a relative realization with `f⁻¹ U ×ₖ |Δⁿ|`. -/
def pullbackProdIso {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B)
    (X S : CompactlyGenerated.{u, u}) (p : X ⟶ B) :
    (closedBaseChange hB f).obj (Over.mk (kFst X S ≫ p)) ≅
      Over.mk (kFst (closedPB hB f p) S ≫ closedFst hB f p) :=
  Over.isoMk
    { hom := kPair
        (closedLift hB (closedFst hB f _) (closedSnd hB f _ ≫ kFst X S)
          (kHom_ext fun q => q.property))
        (closedSnd hB f _ ≫ kSnd X S)
      inv := closedLift hB (kFst _ S ≫ closedFst hB f p)
        (kPair (kFst _ S ≫ closedSnd hB f p) (kSnd _ S))
        (kHom_ext fun q => (q : closedPB hB f p × S).1.property)
      hom_inv_id := kHom_ext fun _ => rfl
      inv_hom_id := kHom_ext fun _ => rfl }
    (kHom_ext fun _ => rfl)

theorem pullbackProdIso_hom_apply {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    (f : A ⟶ B) (X S : CompactlyGenerated.{u, u}) (p : X ⟶ B)
    (q : closedPB hB f (kFst X S ≫ p)) :
    kMap (pullbackProdIso hB f X S p).hom.left q =
      ((⟨((q.val : A × kProd X S).1, ((q.val : A × kProd X S).2 : X × S).1), q.property⟩,
        ((q.val : A × kProd X S).2 : X × S).2) : closedPB hB f p × S) :=
  rfl

/-! ### The dependent product -/

section DependentProduct

variable {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B)

/-- The partial map `A ×ₖ B → A⁺` sending `(a, b)` to `a` on the graph of `f` and to
`outside` elsewhere. -/
def graphExtension : kProd A B ⟶ partObj A :=
  kHom (ClosedPartial.extension (domain_closed hB f (𝟙 B)) (kMap (closedFst hB f (𝟙 B))))

/-- The transpose `λ : B → [A, A⁺]ₖ` of `graphExtension`: `λ b` is the partial identity of
`A` defined on the fibre over `b`. -/
def lambda : B ⟶ kFunction A (partObj A) := kCurry (graphExtension hB f)

theorem lambda_in (a : A) (b : B) (h : kMap f a = b) :
    toCM (kMap (lambda hB f) b) a = ClosedPartial.incl a := by
  change ClosedPartial.extend (kMap (closedFst hB f (𝟙 B))) ((a, b) : A × B) = _
  exact ClosedPartial.extend_mem _ h

theorem lambda_out (a : A) (b : B) (h : kMap f a ≠ b) :
    toCM (kMap (lambda hB f) b) a = ClosedPartial.outside := by
  change ClosedPartial.extend (kMap (closedFst hB f (𝟙 B))) ((a, b) : A × B) = _
  exact ClosedPartial.extend_notMem _ h

/-- The total space of `Π_f W`: the pullback of `(r⁺)_* : [A, W⁺]ₖ → [A, A⁺]ₖ` along `λ`. -/
abbrev piTotal (W : Over A) : CompactlyGenerated.{u, u} :=
  kPB (lambda hB f) (kPostcomp (X := A) (partMap W.hom))

/-- The projection `Π_f W → B`. -/
def piPr (W : Over A) : piTotal hB f W ⟶ B := kPBFst _ _

/-- The stored partial section `Π_f W → [A, W⁺]ₖ`. -/
def piFn (W : Over A) : piTotal hB f W ⟶ kFunction A (partObj W.left) := kPBSnd _ _

theorem piFn_spec (W : Over A) (p : piTotal hB f W) (a : A) :
    ClosedPartial.mapFun (kMap W.hom) (toCM (kMap (piFn hB f W) p) a) =
      toCM (kMap (lambda hB f) (kMap (piPr hB f W) p)) a :=
  (congrArg (fun h : kFunction A (partObj A) => toCM h a)
    (Subtype.prop (p : Subtype fun _ : B × kFunction A (partObj W.left) => _))).symm

/-- `Π_f` on morphisms: postcomposition of stored partial sections. -/
def piMap {W V : Over A} (g : W ⟶ V) : piTotal hB f W ⟶ piTotal hB f V :=
  kPBLift (piPr hB f W) (piFn hB f W ≫ kPostcomp (partMap g.left))
    (by
      apply kHom_ext
      intro p
      apply toCM_ext
      intro a
      change toCM (kMap (lambda hB f) (kMap (piPr hB f W) p)) a =
        ClosedPartial.mapFun (kMap V.hom)
          (ClosedPartial.mapFun (kMap g.left) (toCM (kMap (piFn hB f W) p) a))
      rw [← piFn_spec]
      generalize toCM (kMap (piFn hB f W) p) a = z
      rcases ClosedPartial.cases_point (W := W.left) z with rfl | ⟨w, rfl⟩
      · rfl
      · exact congrArg ClosedPartial.incl (congrArg (fun j => kMap j w) (Over.w g)).symm)

/-- The dependent product `Π_f : Over A ⥤ Over B`. -/
def piFunctor : Over A ⥤ Over B where
  obj W := Over.mk (piPr hB f W)
  map g := Over.homMk (piMap hB f g) (kHom_ext fun _ => rfl)
  map_id W := by
    apply Over.OverMorphism.ext
    apply kPB_hom_ext
    · exact kHom_ext fun _ => rfl
    · apply kHom_ext
      intro p
      apply toCM_ext
      intro a
      exact ClosedPartial.mapFun_id _
  map_comp g h := by
    apply Over.OverMorphism.ext
    apply kPB_hom_ext
    · exact kHom_ext fun _ => rfl
    · apply kHom_ext
      intro p
      apply toCM_ext
      intro a
      exact ClosedPartial.mapFun_comp _ _ _

variable {hB f} {T : Over B} {W : Over A}

/-- The extension by `outside` of a map `A ×_B T → W` to `A ×ₖ T → W⁺`. -/
def extendSection (h : (closedBaseChange hB f).obj T ⟶ W) :
    kProd A T.left ⟶ partObj W.left :=
  kHom (ClosedPartial.extension (domain_closed hB f T.hom) (kMap h.left))

theorem extendSection_in (h : (closedBaseChange hB f).obj T ⟶ W)
    (a : A) (t : T.left) (p : kMap f a = kMap T.hom t) :
    kMap (extendSection h) ((a, t) : A × T.left) =
      ClosedPartial.incl (kMap h.left ⟨((a, t) : A × T.left), p⟩) :=
  ClosedPartial.extend_mem _ p

theorem extendSection_out (h : (closedBaseChange hB f).obj T ⟶ W)
    (a : A) (t : T.left) (p : kMap f a ≠ kMap T.hom t) :
    kMap (extendSection h) ((a, t) : A × T.left) = ClosedPartial.outside :=
  ClosedPartial.extend_notMem _ p

/-- The transpose `T → Π_f W` of a map `f^* T → W` over `A`. -/
def transpose (h : (closedBaseChange hB f).obj T ⟶ W) : T ⟶ (piFunctor hB f).obj W :=
  Over.homMk (kPBLift T.hom (kCurry (extendSection h)) (by
    apply kHom_ext
    intro t
    apply toCM_ext
    intro a
    change toCM (kMap (lambda hB f) (kMap T.hom t)) a =
      ClosedPartial.mapFun (kMap W.hom) (kMap (extendSection h) ((a, t) : A × T.left))
    by_cases p : kMap f a = kMap T.hom t
    · rw [lambda_in hB f a _ p, extendSection_in h a t p, ClosedPartial.mapFun_incl]
      have hw := ConcreteCategory.congr_hom (Over.w h)
        (show ((closedBaseChange hB f).obj T).left from Subtype.mk ((a, t) : A × T.left) p)
      exact congrArg ClosedPartial.incl hw.symm
    · rw [lambda_out hB f a _ p, extendSection_out h a t p, ClosedPartial.mapFun_outside]))
    (kHom_ext fun _ => rfl)

/-- The uncurried partial map `A ×ₖ T → W⁺` of a map `T → Π_f W`. -/
def uncurried (g : T ⟶ (piFunctor hB f).obj W) : kProd A T.left ⟶ partObj W.left :=
  kUncurry (g.left ≫ piFn hB f W)

theorem uncurried_at (g : T ⟶ (piFunctor hB f).obj W) (a : A) (t : T.left) :
    ClosedPartial.mapFun (kMap W.hom) (kMap (uncurried g) ((a, t) : A × T.left)) =
      toCM (kMap (lambda hB f) (kMap T.hom t)) a := by
  have ht : kMap (piPr hB f W) (kMap g.left t) = kMap T.hom t :=
    congrArg (fun j => kMap j t) (Over.w g)
  rw [← ht]
  exact piFn_spec hB f W (kMap g.left t) a

theorem uncurried_out (g : T ⟶ (piFunctor hB f).obj W) (a : A) (t : T.left)
    (p : kMap f a ≠ kMap T.hom t) :
    kMap (uncurried g) ((a, t) : A × T.left) = ClosedPartial.outside := by
  rcases ClosedPartial.cases_point (kMap (uncurried g) ((a, t) : A × T.left)) with ho | ⟨w, hw⟩
  · exact ho
  · have h := uncurried_at g a t
    rw [← hw, ClosedPartial.mapFun_incl, lambda_out hB f a _ p] at h
    exact False.elim (ClosedPartial.incl_ne_outside _ h)

/-- The domain of the uncurried partial map is exactly the equal-value locus. -/
theorem uncurried_domain (g : T ⟶ (piFunctor hB f).obj W) :
    ClosedPartial.domain (kMap (uncurried g)) = domain f T.hom := by
  ext ⟨a, t⟩
  change kMap (uncurried g) ((a, t) : A × T.left) ∈ Set.range ClosedPartial.incl ↔
    kMap f a = kMap T.hom t
  by_cases p : kMap f a = kMap T.hom t
  · refine ⟨fun _ => p, fun _ => ?_⟩
    have h := uncurried_at g a t
    rw [lambda_in hB f a _ p] at h
    rcases ClosedPartial.cases_point (kMap (uncurried g) ((a, t) : A × T.left)) with
      ho | ⟨w, hw⟩
    · rw [ho, ClosedPartial.mapFun_outside] at h
      exact False.elim (ClosedPartial.incl_ne_outside _ h.symm)
    · exact ⟨w, hw⟩
  · refine ⟨?_, fun e => False.elim (p e)⟩
    rw [uncurried_out g a t p]
    rintro ⟨w, hw⟩
    exact False.elim (ClosedPartial.incl_ne_outside w hw)

/-- Points of the equal-value locus lie in the domain of the uncurried map. -/
def domainTransport (g : T ⟶ (piFunctor hB f).obj W) :
    C(closedPB hB f T.hom, ClosedPartial.domain (kMap (uncurried g))) :=
  ⟨fun p : closedPB hB f T.hom =>
      (⟨(p.val : kProd A T.left), (Set.ext_iff.1 (uncurried_domain g) _).2 p.prop⟩ :
        ClosedPartial.domain (kMap (uncurried g))),
    continuous_subtype_val.subtype_mk _⟩

theorem untranspose_w (g : T ⟶ (piFunctor hB f).obj W) (p : closedPB hB f T.hom) :
    kMap W.hom (ClosedPartial.restrictFun (kMap (uncurried g)) (domainTransport g p)) =
      (p.val : A × T.left).1 := by
  apply ClosedPartial.incl_injective
  have h := ClosedPartial.incl_restrictFun (kMap (uncurried g)) (domainTransport g p)
  have hu := uncurried_at g (p.val : A × T.left).1 (p.val : A × T.left).2
  rw [lambda_in hB f _ _ p.prop] at hu
  exact (congrArg (ClosedPartial.mapFun (kMap W.hom)) h).trans hu

/-- The inverse transpose `f^* T → W` of a map `T → Π_f W`: restrict the uncurried partial map
to its domain `A ×_B T`. -/
def untranspose (g : T ⟶ (piFunctor hB f).obj W) : (closedBaseChange hB f).obj T ⟶ W :=
  Over.homMk
    (kHom ((ClosedPartial.restriction (kMap (uncurried g))).comp (domainTransport g)))
    (kHom_ext fun p => untranspose_w g p)

theorem incl_untranspose (g : T ⟶ (piFunctor hB f).obj W) (p : closedPB hB f T.hom) :
    ClosedPartial.incl (kMap (untranspose g).left p) = kMap (uncurried g) p.val :=
  ClosedPartial.incl_restrictFun _ (domainTransport g p)

theorem untranspose_transpose (h : (closedBaseChange hB f).obj T ⟶ W) :
    untranspose (transpose h) = h := by
  apply Over.OverMorphism.ext
  apply kHom_ext
  intro p
  apply ClosedPartial.incl_injective
  refine (incl_untranspose _ p).trans ?_
  exact extendSection_in h (p.val : A × T.left).1 (p.val : A × T.left).2 p.prop

theorem transpose_untranspose (g : T ⟶ (piFunctor hB f).obj W) :
    transpose (untranspose g) = g := by
  apply Over.OverMorphism.ext
  apply kPB_hom_ext
  · exact (Over.w g).symm
  · apply kHom_ext
    intro t
    apply toCM_ext
    intro a
    change kMap (extendSection (untranspose g)) ((a, t) : A × T.left) =
      kMap (uncurried g) ((a, t) : A × T.left)
    by_cases p : kMap f a = kMap T.hom t
    · rw [extendSection_in _ a t p]
      exact incl_untranspose g (Subtype.mk ((a, t) : A × T.left) p : domain f T.hom)
    · rw [extendSection_out _ a t p, uncurried_out g a t p]

variable (hB f) in
/-- The natural bijection `Hom_{/A}(f^* T, W) ≃ Hom_{/B}(T, Π_f W)`. -/
def piHomEquiv (T : Over B) (W : Over A) :
    ((closedBaseChange hB f).obj T ⟶ W) ≃ (T ⟶ (piFunctor hB f).obj W) where
  toFun := transpose
  invFun := untranspose
  left_inv := untranspose_transpose
  right_inv := transpose_untranspose

variable (hB f) in
/-- Closed base change is left adjoint to `Π_f`. -/
def explicitPiAdj : closedBaseChange hB f ⊣ piFunctor hB f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := piHomEquiv hB f
      homEquiv_naturality_left_symm := by
        intro T' T W v g
        apply Over.OverMorphism.ext
        apply kHom_ext
        intro p
        apply ClosedPartial.incl_injective
        change ClosedPartial.incl (kMap (untranspose (v ≫ g)).left p) =
          ClosedPartial.incl
            (kMap (untranspose g).left (kMap ((closedBaseChange hB f).map v).left p))
        exact (incl_untranspose (v ≫ g) p).trans
          (incl_untranspose g (kMap ((closedBaseChange hB f).map v).left p)).symm
      homEquiv_naturality_right := by
        intro T W V h v
        apply Over.OverMorphism.ext
        apply kPB_hom_ext
        · exact kHom_ext fun _ => rfl
        · apply kHom_ext
          intro t
          apply toCM_ext
          intro a
          change kMap (extendSection (h ≫ v)) ((a, t) : A × T.left) =
            ClosedPartial.mapFun (kMap v.left) (kMap (extendSection h) ((a, t) : A × T.left))
          by_cases p : kMap f a = kMap T.hom t
          · rw [extendSection_in _ a t p, extendSection_in h a t p, ClosedPartial.mapFun_incl]
            rfl
          · rw [extendSection_out _ a t p, extendSection_out h a t p,
              ClosedPartial.mapFun_outside] }

/-- The counit `f^* Π_f W → W` evaluates the stored partial section at the `A`-coordinate. -/
theorem explicitPiAdj_counit_apply (W : Over A)
    (p : closedPB hB f ((piFunctor hB f).obj W).hom) :
    ClosedPartial.incl (kMap ((explicitPiAdj hB f).counit.app W).left p) =
      toCM (kMap (piFn hB f W) (p.val : A × piTotal hB f W).2) (p.val : A × piTotal hB f W).1 :=
  incl_untranspose (𝟙 _) p

/-- The unit `T → Π_f f^* T` lies over the projection of `T`. -/
theorem explicitPiAdj_unit_pr (T : Over B) (t : T.left) :
    kMap (piPr hB f _) (kMap ((explicitPiAdj hB f).unit.app T).left t) = kMap T.hom t :=
  rfl

/-- On the fibre over `q t`, the partial section stored by the unit at `t` is `a ↦ (a, t)`. -/
theorem explicitPiAdj_unit_fn_in (T : Over B) (t : T.left) (a : A)
    (h : kMap f a = kMap T.hom t) :
    toCM (kMap (piFn hB f _) (kMap ((explicitPiAdj hB f).unit.app T).left t)) a =
      ClosedPartial.incl (Subtype.mk ((a, t) : A × T.left) h : closedPB hB f T.hom) :=
  extendSection_in (𝟙 ((closedBaseChange hB f).obj T)) a t h

/-- Off the fibre over `q t`, the partial section stored by the unit at `t` is undefined. -/
theorem explicitPiAdj_unit_fn_out (T : Over B) (t : T.left) (a : A)
    (h : kMap f a ≠ kMap T.hom t) :
    toCM (kMap (piFn hB f _) (kMap ((explicitPiAdj hB f).unit.app T).left t)) a =
      ClosedPartial.outside :=
  extendSection_out (𝟙 ((closedBaseChange hB f).obj T)) a t h

variable (hB f) in
/-- **The right adjoint to base change.** For a map `f : A ⟶ B` of k-spaces with `B` weakly
Hausdorff, Mathlib's `Over.pullback f` is left adjoint to `piFunctor hB f`. No separation
condition is imposed on `A` or on total spaces. -/
def piAdj : Over.pullback f ⊣ piFunctor hB f :=
  (explicitPiAdj hB f).ofNatIsoLeft (closedBaseChangeIso hB f)

end DependentProduct

/-- Over a weakly Hausdorff base, base change of k-spaces is a left adjoint, and so preserves
all colimits. -/
theorem isLeftAdjoint_pullback {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    (f : A ⟶ B) : (Over.pullback f).IsLeftAdjoint :=
  (piAdj hB f).isLeftAdjoint

/-- Over a weakly Hausdorff base, base change of k-spaces preserves all small colimits. -/
theorem preservesColimits_pullback {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B)
    (f : A ⟶ B) : PreservesColimitsOfSize.{u, u} (Over.pullback f) :=
  (piAdj hB f).leftAdjoint_preservesColimits

end

end HigherToposTheory.KSpaceDependentProduct
