module

public import HigherToposTheory.Chapter1.CompactlyGeneratedProducts
public import HigherToposTheory.Chapter1.CompactlyGeneratedWeakHausdorff
public import HigherToposTheory.Chapter1.StrictOvercategory
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.UnitInterval

import HigherToposTheory.Chapter1.WeakHausdorffImages

/-!
# Base change in compactly generated weakly Hausdorff spaces

[HTT Remark 7.1.5.4, printed p. 707](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725)
(April 2017) notes that one may work in a suitable category of compactly generated topological
spaces in which the base-change functor `Z ↦ X ×_Y Z` admits a right adjoint and therefore
commutes with all colimits.

This module distinguishes the Book's enriching category `CompactlyGeneratedWeakHausdorff.{0}`
(where total spaces over a base are required to be weakly Hausdorff) from parametrized models
that allow `k`-space total spaces over a weak Hausdorff base (May–Sigurdsson, *Parametrized
Homotopy Theory*, §§1.3, 1.5, 2.1). This does not refute HTT Remark 7.1.5.4, Theorem 7.1.0.1, or
cartesian closedness of `CompactlyGeneratedWeakHausdorff` (`cgMonoidalClosed`, which handles base
change over the terminal base `Y = *`).

Specifically, let `I = [0, 1]` and `U = I \ {0}`:

* Any two continuous maps `I → X` into a weakly Hausdorff space `X` (without assuming `X` is
  Hausdorff) that agree on `U` are equal (`eq_of_comp_puncturedIntervalIncl`), by applying
  `IsWeakHausdorff.t2Space_range` to the compact Hausdorff test space `I ⊕ I` and density of `U`.
* Consequently `U ↪ I` is an epimorphism in `CompactlyGeneratedWeakHausdorff.{0}`, so the two
  identical copies of `U ↪ I` in `Over cgUnitInterval` have pushout `I` with both legs the
  identity (`isPushout_cgPuncturedIntervalSlice`).
* Base change along the closed endpoint inclusion `0 : * ⟶ I` is realized globally on
  `Over cgUnitInterval` by the closed-fiber functor `endpointFiberFunctor`
  (`isPullback_endpointFiberFunctor`, `endpointFiberFunctor_map_proj`), which sends `U → I` to
  `∅ → *` and `id : I → I` to `id : * → *`.
* In `Over cgPoint`, the cocone on `∅ → *, ∅ → *` with vertex `*` and identity legs is not a
  pushout (two distinct constant sections into `Fin 2 → *` cannot factor together). Hence
  `endpointFiberFunctor` — and indeed any functor realizing pullbacks along `0 : * ⟶ I` — fails
  to preserve this pushout and admits no right adjoint
  (`not_preservesColimit_endpointFiberFunctor`, `not_isLeftAdjoint_endpointFiberFunctor`,
  `not_isLeftAdjoint_of_isPullback`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open scoped unitInterval Topology

set_option autoImplicit false

namespace HigherToposTheory.CompactlyGeneratedBaseChange

/-! ### Weak Hausdorff density on the punctured unit interval -/

/-- The punctured unit interval `I \ {0}` with its subspace topology. -/
abbrev PuncturedInterval : Type := {t : I // t ≠ 0}

/-- The open inclusion `I \ {0} ↪ I`. -/
def puncturedIntervalIncl : C(PuncturedInterval, I) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Two continuous maps from the unit interval into any weakly Hausdorff space that agree on
`I \ {0}` are equal. The target `X` is not assumed Hausdorff: we test `IsWeakHausdorff X` on
the compact Hausdorff disjoint union `I ⊕ I` via `IsWeakHausdorff.t2Space_range`. -/
theorem eq_of_comp_puncturedIntervalIncl {X : Type} [TopologicalSpace X]
    (hX : IsWeakHausdorff X) {f g : C(I, X)}
    (h : f.comp puncturedIntervalIncl = g.comp puncturedIntervalIncl) :
    f = g := by
  let K : CompHaus.{0} := CompHaus.of (I ⊕ I)
  let both : C(K, X) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  let : T2Space (↥(Set.range both)) := hX.t2Space_range K both
  let ff : I → Set.range both := fun t ↦ ⟨f t, ⟨Sum.inl t, rfl⟩⟩
  let gg : I → Set.range both := fun t ↦ ⟨g t, ⟨Sum.inr t, rfl⟩⟩
  have hd : DenseRange (Subtype.val : PuncturedInterval → I) :=
    denseRange_subtype_val.mpr (dense_compl_singleton 0)
  have hh : ff = gg :=
    hd.equalizer (f.continuous.subtype_mk _) (g.continuous.subtype_mk _)
      (funext fun u ↦ Subtype.ext (DFunLike.congr_fun h u))
  ext t
  exact congrArg Subtype.val (congrFun hh t)

/-! ### Objects, morphisms, and the original pushout in `Over cgUnitInterval` -/

/-- Every weakly locally compact Hausdorff space is compactly generated. -/
theorem compactlyGeneratedSpace_of_weaklyLocallyCompact (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [WeaklyLocallyCompactSpace Y] :
    CompactlyGeneratedSpace Y := by
  refine uCompactlyGeneratedSpace_of_isOpen fun A h ↦ ?_
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds y
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let k : C(CompHaus.of K, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let z : K := ⟨y, mem_of_mem_nhds hyK⟩
  have hm := (h (CompHaus.of K) k).mem_nhds (x := z) hy
  exact (nhdsWithin_eq_nhds.2 hyK) ▸ (preimage_coe_mem_nhds_subtype.mp hm)

/-- The unit interval `I = [0, 1]` in `CompactlyGeneratedWeakHausdorff.{0}`. -/
def cgUnitInterval : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of I, isWeakHausdorff_of_t2 I⟩

/-- The punctured interval `I \ {0}` in `CompactlyGeneratedWeakHausdorff.{0}`. -/
def cgPuncturedInterval : CompactlyGeneratedWeakHausdorff.{0} :=
  letI : LocallyCompactSpace PuncturedInterval :=
    (isClosed_singleton (x := (0 : I))).isOpen_compl.locallyCompactSpace
  letI : CompactlyGeneratedSpace PuncturedInterval :=
    compactlyGeneratedSpace_of_weaklyLocallyCompact PuncturedInterval
  ⟨CompactlyGenerated.of PuncturedInterval, isWeakHausdorff_of_t2 PuncturedInterval⟩

/-- The one-point space in `CompactlyGeneratedWeakHausdorff.{0}`. -/
def cgPoint : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of PUnit.{1}, isWeakHausdorff_of_t2 PUnit.{1}⟩

/-- The empty space in `CompactlyGeneratedWeakHausdorff.{0}`. -/
def cgEmpty : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of PEmpty.{1}, isWeakHausdorff_of_t2 PEmpty.{1}⟩

/-- The discrete two-point space in `CompactlyGeneratedWeakHausdorff.{0}`. -/
def cgTwoPoint : CompactlyGeneratedWeakHausdorff.{0} :=
  ⟨CompactlyGenerated.of (Fin 2), isWeakHausdorff_of_t2 (Fin 2)⟩

/-- The inclusion `I \ {0} ↪ I` as a morphism in `CompactlyGeneratedWeakHausdorff.{0}`. -/
def cgPuncturedIntervalIncl : cgPuncturedInterval ⟶ cgUnitInterval :=
  cgHom puncturedIntervalIncl

/-- The zero-endpoint inclusion `* ⟶ I` in `CompactlyGeneratedWeakHausdorff.{0}`. -/
def cgZeroEndpoint : cgPoint ⟶ cgUnitInterval :=
  cgHom (ContinuousMap.const PUnit.{1} (0 : I))

/-- The unique continuous map from `∅` to any object of `CompactlyGeneratedWeakHausdorff.{0}`. -/
def cgEmptyTo (A : CompactlyGeneratedWeakHausdorff.{0}) : cgEmpty ⟶ A :=
  cgHom (⟨PEmpty.elim, continuous_of_discreteTopology⟩ : C(PEmpty.{1}, A.obj))

/-- The inclusion `I \ {0} ↪ I` viewed as a morphism in `Over cgUnitInterval`. -/
def cgPuncturedIntervalSlice :
    Over.mk cgPuncturedIntervalIncl ⟶ Over.mk (𝟙 cgUnitInterval) :=
  Over.homMk cgPuncturedIntervalIncl (by simp)

/-- The inclusion `∅ ⟶ *` viewed as a morphism in `Over cgPoint`. -/
def cgEmptyToPointSlice :
    Over.mk (cgEmptyTo cgPoint) ⟶ Over.mk (𝟙 cgPoint) :=
  Over.homMk (cgEmptyTo cgPoint) (by simp)

/-- The inclusion `I \ {0} ↪ I` is an epimorphism in `CompactlyGeneratedWeakHausdorff.{0}`. -/
theorem epi_cgPuncturedIntervalIncl : Epi cgPuncturedIntervalIncl where
  left_cancellation {Z} f g he := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    have hcomp : (StrictOvercategory.value f).comp puncturedIntervalIncl =
        (StrictOvercategory.value g).comp puncturedIntervalIncl := by
      ext u
      exact congrArg (fun q ↦ StrictOvercategory.value q u) he
    exact fun x ↦ DFunLike.congr_fun
      (eq_of_comp_puncturedIntervalIncl Z.property hcomp) x

/-- In `Over cgUnitInterval`, the two identical copies of `I \ {0} ↪ I` have pushout `I` with
both legs the identity. -/
theorem isPushout_cgPuncturedIntervalSlice :
    IsPushout cgPuncturedIntervalSlice cgPuncturedIntervalSlice
      (𝟙 (Over.mk (𝟙 cgUnitInterval))) (𝟙 (Over.mk (𝟙 cgUnitInterval))) := by
  let : Epi cgPuncturedIntervalSlice :=
    Over.epi_of_epi_left _ (hk := epi_cgPuncturedIntervalIncl)
  exact IsPushout.of_horiz_isIso_epi ⟨rfl⟩

/-! ### Explicit pullback faces and non-pushout in the fiber over `0` -/

/-- The pullback of `I \ {0} ↪ I` along `0 : * ⟶ I` in `CompactlyGeneratedWeakHausdorff.{0}`
is `∅ ⟶ *`. -/
theorem isPullback_cgEmpty_cgPuncturedIntervalIncl :
    IsPullback (cgEmptyTo cgPuncturedInterval) (cgEmptyTo cgPoint)
      cgPuncturedIntervalIncl cgZeroEndpoint := by
  have hcomm : cgEmptyTo cgPuncturedInterval ≫ cgPuncturedIntervalIncl =
      cgEmptyTo cgPoint ≫ cgZeroEndpoint := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact x.elim
  refine IsPullback.of_isLimit' ⟨hcomm⟩ (PullbackCone.IsLimit.mk hcomm ?_ ?_ ?_ ?_)
  · intro s
    have hEmpty (x : s.pt.obj) : False :=
      (StrictOvercategory.value s.fst x).property
        (congrArg (fun q ↦ StrictOvercategory.value q x) s.condition)
    letI : IsEmpty s.pt.obj := ⟨hEmpty⟩
    exact cgHom ⟨fun x ↦ (hEmpty x).elim, continuous_of_const fun x _ ↦ (hEmpty x).elim⟩
  · intro s
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact ((StrictOvercategory.value s.fst x).property
      (congrArg (fun q ↦ StrictOvercategory.value q x) s.condition)).elim
  · intro s
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  · intro s m _ _
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact (StrictOvercategory.value m x).elim

/-- The pullback of `𝟙 I` along `0 : * ⟶ I` in `CompactlyGeneratedWeakHausdorff.{0}` is `𝟙 *`. -/
theorem isPullback_cgPoint_id :
    IsPullback cgZeroEndpoint (𝟙 cgPoint) (𝟙 cgUnitInterval) cgZeroEndpoint :=
  IsPullback.of_vert_isIso_mono ⟨by simp⟩

/-- In `Over cgPoint`, the cocone on `∅ ⟶ *, ∅ ⟶ *` with vertex `*` and identity legs is not a
pushout, because the two distinct constant sections `* ⟶ Fin 2` over `*` agree on `∅` but cannot
factor through a single map `* ⟶ Fin 2`. -/
theorem not_isPushout_cgEmptyToPointSlice :
    ¬ IsPushout cgEmptyToPointSlice cgEmptyToPointSlice
      (𝟙 (Over.mk (𝟙 cgPoint))) (𝟙 (Over.mk (𝟙 cgPoint))) := by
  intro h
  let q : cgTwoPoint ⟶ cgPoint := cgHom (ContinuousMap.const (Fin 2) PUnit.unit)
  let c (b : Fin 2) : Over.mk (𝟙 cgPoint) ⟶ Over.mk q :=
    Over.homMk (cgHom (ContinuousMap.const PUnit.{1} b)) (by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro _
      rfl)
  have heq : cgEmptyToPointSlice ≫ c 0 = cgEmptyToPointSlice ≫ c 1 := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact x.elim
  obtain ⟨_, hL, hR⟩ := h.exists_desc (c 0) (c 1) heq
  have hcontra := congrArg
    (fun (f : Over.mk (𝟙 cgPoint) ⟶ Over.mk q) ↦ StrictOvercategory.value f.left PUnit.unit)
    (hL.symm.trans hR)
  exact (by decide : (0 : Fin 2) ≠ 1) hcontra

/-! ### The actual endpoint base-change functor on `Over cgUnitInterval` -/

/-- The zero-endpoint fiber subset of an object over `I` in `CG`. -/
def zeroFiberSet (W : Over cgUnitInterval) : Set W.left.obj :=
  (StrictOvercategory.value W.hom) ⁻¹' {(0 : I)}

/-- The zero-endpoint fiber is closed in the total space. -/
theorem isClosed_zeroFiberSet (W : Over cgUnitInterval) : IsClosed (zeroFiberSet W) :=
  (isClosed_singleton (x := (0 : I))).preimage (StrictOvercategory.value W.hom).continuous

/-- The zero-endpoint fiber as an object of `CompactlyGeneratedWeakHausdorff.{0}`, carrying its
subspace topology. -/
def zeroFiber (W : Over cgUnitInterval) : CompactlyGeneratedWeakHausdorff.{0} :=
  letI : CompactlyGeneratedSpace (zeroFiberSet W) :=
    compactlyGeneratedSpace_closedSubspace (isClosed_zeroFiberSet W)
  ⟨CompactlyGenerated.of (zeroFiberSet W), W.left.property.subspace _⟩

/-- The continuous map induced on zero-endpoint fibers by a morphism in `Over cgUnitInterval`. -/
def onZeroFiber {W V : Over cgUnitInterval} (f : W ⟶ V) :
    C((zeroFiber W).obj, (zeroFiber V).obj) where
  toFun x :=
    ⟨StrictOvercategory.value f.left x.val,
      (congrArg (fun q ↦ StrictOvercategory.value q x.val) (Over.w f)).trans x.property⟩
  continuous_toFun :=
    ((StrictOvercategory.value f.left).continuous.comp continuous_subtype_val).subtype_mk _

/-- The literal base-change functor along `0 : * ⟶ I` on `Over cgUnitInterval`. -/
def endpointFiberFunctor : Over cgUnitInterval ⥤ Over cgPoint where
  obj W := Over.mk (cgHom (X := zeroFiber W) (Y := cgPoint) (ContinuousMap.const _ PUnit.unit))
  map f := Over.homMk (cgHom (onZeroFiber f)) (by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl)
  map_id W := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp f g := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl

/-- The canonical closed-subspace projection from the zero-endpoint fiber to the total space. -/
def endpointFiberProj (W : Over cgUnitInterval) :
    (endpointFiberFunctor.obj W).left ⟶ W.left :=
  cgHom ⟨Subtype.val, continuous_subtype_val⟩

/-- For every object `W` over `I`, the square defining `endpointFiberFunctor.obj W` is cartesian
in `CompactlyGeneratedWeakHausdorff.{0}`. -/
theorem isPullback_endpointFiberFunctor (W : Over cgUnitInterval) :
    IsPullback (endpointFiberProj W) (endpointFiberFunctor.obj W).hom W.hom cgZeroEndpoint := by
  have hcomm : endpointFiberProj W ≫ W.hom = (endpointFiberFunctor.obj W).hom ≫ cgZeroEndpoint := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact x.property
  let lift (s : PullbackCone W.hom cgZeroEndpoint) : s.pt ⟶ (endpointFiberFunctor.obj W).left :=
    cgHom ⟨fun x ↦ ⟨StrictOvercategory.value s.fst x,
        congrArg (fun q ↦ StrictOvercategory.value q x) s.condition⟩,
      (StrictOvercategory.value s.fst).continuous.subtype_mk _⟩
  refine IsPullback.of_isLimit' ⟨hcomm⟩ (PullbackCone.IsLimit.mk hcomm lift ?_ ?_ ?_)
  · intro s
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  · intro s
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  · intro s m hm _
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun q ↦ StrictOvercategory.value q x) hm)

/-- Naturality of the fiber projections with respect to `endpointFiberFunctor`. -/
@[simp]
theorem endpointFiberFunctor_map_proj {W V : Over cgUnitInterval} (f : W ⟶ V) :
    (endpointFiberFunctor.map f).left ≫ endpointFiberProj V = endpointFiberProj W ≫ f.left :=
  rfl

/-! ### Failure of pushout preservation and nonexistence of a right adjoint -/

/-- The image of the punctured-interval pushout square under `endpointFiberFunctor` is not a
pushout in `Over cgPoint`. -/
theorem not_isPushout_endpointFiberFunctor_puncturedInterval :
    ¬ IsPushout
      (endpointFiberFunctor.map cgPuncturedIntervalSlice)
      (endpointFiberFunctor.map cgPuncturedIntervalSlice)
      (endpointFiberFunctor.map (𝟙 (Over.mk (𝟙 cgUnitInterval))))
      (endpointFiberFunctor.map (𝟙 (Over.mk (𝟙 cgUnitInterval)))) := by
  intro h
  let q : cgTwoPoint ⟶ cgPoint := cgHom (ContinuousMap.const (Fin 2) PUnit.unit)
  let c (b : Fin 2) : endpointFiberFunctor.obj (Over.mk (𝟙 cgUnitInterval)) ⟶ Over.mk q :=
    Over.homMk (cgHom (ContinuousMap.const _ b)) (by
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro _
      rfl)
  have heq : endpointFiberFunctor.map cgPuncturedIntervalSlice ≫ c 0 =
      endpointFiberFunctor.map cgPuncturedIntervalSlice ≫ c 1 := by
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    exact (x.val.property x.property).elim
  obtain ⟨_, h0, h1⟩ := h.exists_desc (c 0) (c 1) heq
  let z : (endpointFiberFunctor.obj (Over.mk (𝟙 cgUnitInterval))).left.obj := ⟨(0 : I), rfl⟩
  have hcontra := congrArg
    (fun (e : endpointFiberFunctor.obj (Over.mk (𝟙 cgUnitInterval)) ⟶ Over.mk q) ↦
      StrictOvercategory.value e.left z)
    (h0.symm.trans h1)
  exact (by decide : (0 : Fin 2) ≠ 1) hcontra

/-- The endpoint base-change functor does not preserve the punctured-interval pushout in
`Over cgUnitInterval`. -/
theorem not_preservesColimit_endpointFiberFunctor :
    ¬ PreservesColimit (span cgPuncturedIntervalSlice cgPuncturedIntervalSlice)
      endpointFiberFunctor :=
  fun _ ↦ not_isPushout_endpointFiberFunctor_puncturedInterval
    (isPushout_cgPuncturedIntervalSlice.map endpointFiberFunctor)

/-- The endpoint base-change functor in `CompactlyGeneratedWeakHausdorff.{0}` admits no right
adjoint. -/
theorem not_isLeftAdjoint_endpointFiberFunctor : ¬ endpointFiberFunctor.IsLeftAdjoint :=
  fun _ ↦ not_preservesColimit_endpointFiberFunctor inferInstance

/-- Any functor `Over cgUnitInterval ⥤ Over cgPoint` equipped with a natural family of pullback
squares along `cgZeroEndpoint` is naturally isomorphic to `endpointFiberFunctor`. -/
noncomputable def isoEndpointFiberFunctor_of_isPullback
    (F : Over cgUnitInterval ⥤ Over cgPoint)
    (proj : ∀ W : Over cgUnitInterval, (F.obj W).left ⟶ W.left)
    (hproj : ∀ {W V : Over cgUnitInterval} (f : W ⟶ V),
      (F.map f).left ≫ proj V = proj W ≫ f.left)
    (hpb : ∀ W : Over cgUnitInterval,
      IsPullback (proj W) (F.obj W).hom W.hom cgZeroEndpoint) :
    F ≅ endpointFiberFunctor :=
  NatIso.ofComponents
    (fun W ↦
      Over.isoMk
        ((hpb W).isoIsPullback _ _ (isPullback_endpointFiberFunctor W))
        (IsPullback.isoIsPullback_hom_snd _ _ _ _))
    (fun {W V} f ↦ by
      apply CostructuredArrow.hom_ext
      apply (isPullback_endpointFiberFunctor V).hom_ext
      · simp only [Over.comp_left, Category.assoc, Over.isoMk_hom_left,
          endpointFiberFunctor_map_proj, IsPullback.isoIsPullback_hom_fst,
          IsPullback.isoIsPullback_hom_fst_assoc, hproj]
      · apply ObjectProperty.hom_ext
        apply ConcreteCategory.hom_ext
        intro _
        rfl)

/-- Every functor realizing base change along `0 : * ⟶ I` in
`CompactlyGeneratedWeakHausdorff.{0}` fails to preserve the punctured-interval pushout. -/
theorem not_preservesColimit_of_isPullback
    (F : Over cgUnitInterval ⥤ Over cgPoint)
    (proj : ∀ W : Over cgUnitInterval, (F.obj W).left ⟶ W.left)
    (hproj : ∀ {W V : Over cgUnitInterval} (f : W ⟶ V),
      (F.map f).left ≫ proj V = proj W ≫ f.left)
    (hpb : ∀ W : Over cgUnitInterval,
      IsPullback (proj W) (F.obj W).hom W.hom cgZeroEndpoint) :
    ¬ PreservesColimit (span cgPuncturedIntervalSlice cgPuncturedIntervalSlice) F := by
  intro _
  have : PreservesColimit (span cgPuncturedIntervalSlice cgPuncturedIntervalSlice)
      endpointFiberFunctor :=
    preservesColimit_of_natIso _ (isoEndpointFiberFunctor_of_isPullback F proj hproj hpb)
  exact not_preservesColimit_endpointFiberFunctor this

/-- Every functor realizing base change along `0 : * ⟶ I` in
`CompactlyGeneratedWeakHausdorff.{0}` admits no right adjoint. -/
theorem not_isLeftAdjoint_of_isPullback
    (F : Over cgUnitInterval ⥤ Over cgPoint)
    (proj : ∀ W : Over cgUnitInterval, (F.obj W).left ⟶ W.left)
    (hproj : ∀ {W V : Over cgUnitInterval} (f : W ⟶ V),
      (F.map f).left ≫ proj V = proj W ≫ f.left)
    (hpb : ∀ W : Over cgUnitInterval,
      IsPullback (proj W) (F.obj W).hom W.hom cgZeroEndpoint) :
    ¬ F.IsLeftAdjoint :=
  fun _ ↦ not_preservesColimit_of_isPullback F proj hproj hpb inferInstance

/-! ### Non-vacuous fiber examples -/

-- The zero-endpoint fiber of `I \ {0} ↪ I` is empty.
example : IsEmpty ((endpointFiberFunctor.obj (Over.mk cgPuncturedIntervalIncl)).left.obj) :=
  ⟨fun x ↦ x.val.property x.property⟩

-- The zero-endpoint fiber of `𝟙 I` has a unique point, namely `0 : I`.
example : Unique ((endpointFiberFunctor.obj (Over.mk (𝟙 cgUnitInterval))).left.obj) where
  default := ⟨(0 : I), rfl⟩
  uniq x := Subtype.ext x.property

end HigherToposTheory.CompactlyGeneratedBaseChange
