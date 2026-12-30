module

public import HigherToposTheory.Chapter7.BaseChangeRealization
public import HigherToposTheory.Chapter7.KSpaceDependentProduct
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Topology.Compactness.Paracompact

import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.RealizationHausdorff
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter7.SpacesOverBaseModel

/-!
# K-space relative realization and base-change comparison (HTT Remark 7.1.5.4)

This module completes the compactly generated relative-realization comparison described in
[HTT Remark 7.1.5.4, printed p. 707](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=725)
(April 9, 2017), building directly on `HigherToposTheory.KSpaceDependentProduct` and
`HigherToposTheory.BaseChangeRealization`.

## Main results

1. **K-space stability and tensor–product homeomorphism**:
   - `uCompactlyGeneratedSpace_of_isQuotientMap`, `uCompactlyGeneratedSpace_sigma`,
     `uCompactlyGeneratedSpace_prod_stdSimplex`, `uCompactlyGeneratedSpace_overTensor`,
     `uCompactlyGeneratedSpace_relativeRealization`, and `uCompactlyGeneratedSpace_toTop`:
     geometric realization `|K|`, the relative tensor `p ⊗ K`, and relative realization `|F|_B`
     remain k-spaces whenever the base (or `p.left`) is a k-space.
   - `kTensorProdIso` and `kTensorProdHomeo`: for any k-space `X` and any simplicial set `K`
     (with no finiteness assumption on `K`), the canonical bijection `X ⊗ K → X ×ₖ |K|` is an
     isomorphism in `CompactlyGenerated.{u, u}` (a homeomorphism onto the k-product).

2. **K-space relative realization adjunction and strict base-change isomorphism**:
   - `kRelativeRealization` and `kRelativeSingular`, with adjunction `kRelativeRealizationAdj`
     over any k-space `B` and any collection of opens `ℬ : Set (Opens B)`.
   - `kRelativeSingularPiIso`: for a map `f : A ⟶ B` of k-spaces with `B` weakly Hausdorff,
     `kRelativeSingular B ℬ_B (Π_f W) ≅ q_* (kRelativeSingular A ℬ_A W)` naturally in `W : Over A`.
   - `kBaseChangeRealizationIso` and `kBaseChangeRealizationPullbackIso`: by uniqueness of left
     adjoints, `|q^* F|_A ≅ f^*(|F|_B)` is a natural isomorphism in `Over A` (a homeomorphism over
     `A`) for *every* simplicial presheaf `F` — without projective cofibrancy or paracompactness.

3. **Comparison with `BaseChangeRealization.baseChangeComparison` (HTT Proposition 7.1.5.1 in the
   compactly generated case)**:
   - `kPullbackToTopPullback_isIso_relativeSingularPostcomp`: for a k-space `A` and weakly
     Hausdorff k-space `B`, the canonical comparison `Z ×^k_B A ⟶ Z ×_B A` induces an isomorphism
     on `relativeSingularSet _ U` for every open `U ⊆ A`.
   - `isIso_relativeSingularPostcomp_baseChangeComparison_of_compactlyGenerated` and
     `isWeakEquivalence_baseChangeComparison_of_compactlyGenerated`:
     `BaseChangeRealization.baseChangeComparison f F` induces an isomorphism on
     `relativeSingularSet _ U` for every open `U ⊆ A` and is therefore a weak equivalence in
     `spacesOverBaseModelCategory A (paracompactOpens A)` for *every* simplicial presheaf `F`.
   - `globalSectionsProdRealizationIso`: for a k-space `A` and simplicial set `K`, the global
     sections `Sing_A(A × |K|)(⊤)` are isomorphic to `Sing([A, |K|]ₖ)`.

4. **Scope boundary (paracompact Hausdorff spaces need not be compactly generated)**:
   - `ArensFort`: the Arens–Fort space on `ℕ × ℕ`, proved to be `T2Space`, `ParacompactSpace`,
     and `¬ UCompactlyGeneratedSpace.{0} ArensFort`, witnessing why the k-space approach of
     Remark 7.1.5.4 applies only when `X` itself is compactly generated.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Convexity Opposite SSet TopologicalSpace Topology
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.BaseChangeRealization
open HigherToposTheory.KSpaceDependentProduct
open scoped Simplicial

universe u

set_option autoImplicit false

namespace HigherToposTheory.KSpaceRelativeRealization

noncomputable section

/-! ### Section 1: Closure of k-spaces under quotients, sums, realizations, and tensors -/

/-- A quotient of a k-space is a k-space (with no separation condition). -/
theorem uCompactlyGeneratedSpace_of_isQuotientMap {E Q : Type u}
    [TopologicalSpace E] [TopologicalSpace Q] [UCompactlyGeneratedSpace.{u} E]
    {q : E → Q} (hq : Topology.IsQuotientMap q) : UCompactlyGeneratedSpace.{u} Q := by
  apply uCompactlyGeneratedSpace_of_isOpen
  intro s hs
  rw [← hq.isOpen_preimage]
  apply UCompactlyGeneratedSpace.isOpen
  intro L g
  exact hs L ⟨q ∘ g, hq.continuous.comp g.continuous⟩

/-- A disjoint union (sigma type) of k-spaces is a k-space. -/
theorem uCompactlyGeneratedSpace_sigma {ι : Type u} {E : ι → Type u}
    [∀ i, TopologicalSpace (E i)] [∀ i, UCompactlyGeneratedSpace.{u} (E i)] :
    UCompactlyGeneratedSpace.{u} (Σ i, E i) := by
  apply uCompactlyGeneratedSpace_of_isOpen
  intro s hs
  rw [isOpen_sigma_iff]
  intro i
  apply UCompactlyGeneratedSpace.isOpen
  intro L g
  exact hs L ⟨Sigma.mk i ∘ g, continuous_sigmaMk.comp g.continuous⟩

/-- Being a k-space transfers across a homeomorphism. -/
theorem uCompactlyGeneratedSpace_of_homeomorph {E E' : Type u}
    [TopologicalSpace E] [TopologicalSpace E'] [UCompactlyGeneratedSpace.{u} E]
    (e : E ≃ₜ E') : UCompactlyGeneratedSpace.{u} E' :=
  uCompactlyGeneratedSpace_of_isQuotientMap e.isQuotientMap

/-- The universe-lifted standard topological `n`-simplex as a compact Hausdorff k-space in
`CompactlyGenerated.{u, u}`. -/
abbrev kStdSimplex (n : SimplexCategory) : CompactlyGenerated.{u, u} :=
  have : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have : CompactSpace (ULift.{u, 0} (StdSimplex ℝ (Fin (n.len + 1)))) :=
    (Homeomorph.ulift.{u, 0} (X := StdSimplex ℝ (Fin (n.len + 1)))).symm.compactSpace
  have : T2Space (ULift.{u, 0} (StdSimplex ℝ (Fin (n.len + 1)))) :=
    (Homeomorph.ulift.{u, 0} (X := StdSimplex ℝ (Fin (n.len + 1)))).symm.t2Space
  CompactlyGenerated.of (ULift.{u, 0} (StdSimplex ℝ (Fin (n.len + 1))))

/-- If `E : Type u` is a k-space, then its ordinary product `E × |Δⁿ|` with a standard topological
simplex is a k-space. -/
theorem uCompactlyGeneratedSpace_prod_stdSimplex {E : Type u} [TopologicalSpace E]
    [UCompactlyGeneratedSpace.{u} E] (n : SimplexCategory) :
    UCompactlyGeneratedSpace.{u} (E × StdSimplex ℝ (Fin (n.len + 1))) := by
  let S := ULift.{u, 0} (StdSimplex ℝ (Fin (n.len + 1)))
  have : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  have : CompactSpace S :=
    (Homeomorph.ulift.{u, 0} (X := StdSimplex ℝ (Fin (n.len + 1)))).symm.compactSpace
  have : T2Space S :=
    (Homeomorph.ulift.{u, 0} (X := StdSimplex ℝ (Fin (n.len + 1)))).symm.t2Space
  have : UCompactlyGeneratedSpace.{u} (S × E) := compactlyGenerated_prod_of_compactHausdorff S E
  let e : S × E ≃ₜ E × StdSimplex ℝ (Fin (n.len + 1)) :=
    (Homeomorph.prodComm S E).trans ((Homeomorph.refl E).prodCongr Homeomorph.ulift.{u, 0})
  exact uCompactlyGeneratedSpace_of_homeomorph e

/-- For any object `p : Over X` whose total space `p.left` is a k-space and any simplicial set `K`,
the relative tensor `OverTensor.Space p K` is a k-space. -/
theorem uCompactlyGeneratedSpace_overTensor {X : TopCat.{u}} (p : Over X)
    [UCompactlyGeneratedSpace.{u} p.left] (K : SSet.{u}) :
    UCompactlyGeneratedSpace.{u} (OverTensor.Space p K) := by
  have : ∀ i : (Σ n : SimplexCategory, K.obj (op n)),
      UCompactlyGeneratedSpace.{u} (p.left × StdSimplex ℝ (Fin (i.1.len + 1))) :=
    fun i ↦ uCompactlyGeneratedSpace_prod_stdSimplex i.1
  have : UCompactlyGeneratedSpace.{u} (OverTensor.Cells p K) := uCompactlyGeneratedSpace_sigma
  exact uCompactlyGeneratedSpace_of_isQuotientMap isQuotientMap_quot_mk

/-- For any k-space `X`, open family `B : Set (Opens X)`, and simplicial presheaf `F : Bᵒᵖ ⥤ SSet`,
the relative geometric realization `RelativeRealization.Space F` is a k-space. -/
theorem uCompactlyGeneratedSpace_relativeRealization {X : TopCat.{u}}
    [UCompactlyGeneratedSpace.{u} X] {B : Set (Opens X)} (F : Bᵒᵖ ⥤ SSet.{u}) :
    UCompactlyGeneratedSpace.{u} (RelativeRealization.Space F) := by
  have hopen (V : B) : UCompactlyGeneratedSpace.{u} ↥V.1 :=
    openSubtypeK V.1.isOpen
  have : ∀ i : RelativeRealization.Index F,
      UCompactlyGeneratedSpace.{u} (↥i.1.1 × StdSimplex ℝ (Fin (i.2.1.len + 1))) :=
    fun i ↦ @uCompactlyGeneratedSpace_prod_stdSimplex _ _ (hopen i.1) i.2.1
  have : UCompactlyGeneratedSpace.{u} (RelativeRealization.Cells F) :=
    uCompactlyGeneratedSpace_sigma
  exact uCompactlyGeneratedSpace_of_isQuotientMap isQuotientMap_quot_mk

/-- The geometric realization `|K| = SSet.toTop.obj K` of any simplicial set `K : SSet.{u}` is a
k-space. -/
theorem uCompactlyGeneratedSpace_toTop (K : SSet.{u}) :
    UCompactlyGeneratedSpace.{u} (SSet.toTop.obj K) := by
  let kK : TopCat.{u} := (kGen (SSet.toTop.obj K)).toTop
  let mapAt (n : SimplexCategory) (a : K.obj (op n)) :
      C(StdSimplex ℝ (Fin (n.len + 1)), kK) :=
    ⟨fun t ↦ realizationPoint a t, by
      have : UCompactlyGeneratedSpace.{u} (kStdSimplex.{u} n) :=
        (kStdSimplex.{u} n).is_compactly_generated
      have hc : Continuous (fun t : kStdSimplex.{u} n ↦ realizationPoint a t.down) :=
        (continuous_realizationPoint a).comp continuous_uliftDown
      have hc' : Continuous[inferInstance, kK.str]
          (fun t : kStdSimplex.{u} n ↦ realizationPoint a t.down) :=
        continuous_into_compactGeneration (W := kStdSimplex.{u} n) (Z := SSet.toTop.obj K) ⟨_, hc⟩
      exact hc'.comp continuous_uliftUp⟩
  have hmap : ∃ g : SSet.toTop.obj K ⟶ kK, ∀ z, g z = z := by
    let α : K ⟶ TopCat.toSSet.obj kK :=
      { app := fun n ↦ TypeCat.ofHom fun a ↦ (kK.toSSetObjEquiv n).symm (mapAt n.unop a)
        naturality := fun {m n} k ↦ by
          rcases m with ⟨m⟩; rcases n with ⟨n⟩
          apply ConcreteCategory.hom_ext; intro a
          apply (kK.toSSetObjEquiv (op n)).injective
          change (kK.toSSetObjEquiv (op n)) ((kK.toSSetObjEquiv (op n)).symm (mapAt n (K.map k a))) =
            (kK.toSSetObjEquiv (op n)) ((TopCat.toSSet.obj kK).map k
              ((kK.toSSetObjEquiv (op m)).symm (mapAt m a)))
          rw [Equiv.apply_symm_apply]
          ext t
          have h := TopCat.toSSetObjEquiv_naturality_apply (X := kK) k.unop
            ((kK.toSSetObjEquiv (op m)).symm (mapAt m a)) t
          have h2 : ((kK.toSSetObjEquiv (op n)) ((TopCat.toSSet.obj kK).map k
              ((kK.toSSetObjEquiv (op m)).symm (mapAt m a)))) t =
              mapAt m a (t.map k.unop.toOrderHom) := by
            refine h.trans ?_
            rw [Equiv.apply_symm_apply]
            rfl
          exact (realizationPoint_map k.unop a t).trans h2.symm }
    refine ⟨(sSetTopAdj.homEquiv K kK).symm α, fun z ↦ ?_⟩
    obtain ⟨d, a, t, rfl⟩ := exists_realizationPoint z
    rw [realizationPoint_homEquiv_apply, Equiv.apply_symm_apply]
    change (kK.toSSetObjEquiv (op ⦋d⦌) ((kK.toSSetObjEquiv (op ⦋d⦌)).symm (mapAt ⦋d⦌ a))) t = _
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨g, hg⟩ := hmap
  have hid : Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} (SSet.toTop.obj K)] id := by
    have : (id : SSet.toTop.obj K → SSet.toTop.obj K) = g := funext fun z ↦ (hg z).symm
    rw [this]
    exact g.hom.continuous
  exact ⟨continuous_id_iff_le.1 hid⟩

/-- Geometric realization of `K : SSet.{u}` as an object of `CompactlyGenerated.{u, u}` (with its
original CW topology). -/
abbrev kToTop (K : SSet.{u}) : CompactlyGenerated.{u, u} :=
  letI := uCompactlyGeneratedSpace_toTop K
  CompactlyGenerated.of (SSet.toTop.obj K)

/-! ### Section 2: The k-space tensor–product homeomorphism `X ⊗ K ≃ₜ X ×ₖ |K|` -/

/-- The tensor `X ⊗ K` of a k-space `X` with a simplicial set `K` as an object of
`CompactlyGenerated.{u, u}` (with its original quotient topology `OverTensor.Space`). -/
def kOverTensor (X : CompactlyGenerated.{u, u}) (K : SSet.{u}) : CompactlyGenerated.{u, u} :=
  letI : UCompactlyGeneratedSpace.{u} (Over.mk (𝟙 X.toTop)).left := X.is_compactly_generated
  letI := uCompactlyGeneratedSpace_overTensor (Over.mk (𝟙 X.toTop)) K
  CompactlyGenerated.of (OverTensor.Space (Over.mk (𝟙 X.toTop)) K)

/-- The canonical morphism `X ⊗ K ⟶ X ×ₖ |K|` in `CompactlyGenerated.{u, u}`. -/
def kTensorToProd (X : CompactlyGenerated.{u, u}) (K : SSet.{u}) :
    kOverTensor X K ⟶ kProd X (kToTop K) := by
  let p := Over.mk (𝟙 X.toTop)
  refine kLift (T := kOverTensor X K) (E := X × kToTop K)
    ⟨Quot.lift (fun z : OverTensor.Cells p K ↦ (z.2.1, realizationPoint z.1.2 z.2.2)) (by
      rintro _ _ ⟨f, a, y, t⟩
      exact Prod.ext rfl (realizationPoint_map f a t)),
     isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sigma fun i ↦
       continuous_fst.prodMk ((continuous_realizationPoint i.2).comp continuous_snd))⟩

/-- Curried simplex cell `|Δⁿ| → [X, X ⊗ K]ₖ` for `a ∈ K_n`. -/
def kProdToTensorCell (X : CompactlyGenerated.{u, u}) (K : SSet.{u})
    (n : SimplexCategory) (a : K.obj (op n)) :
    kStdSimplex.{u} n ⟶ kFunction X (kOverTensor X K) :=
  let p := Over.mk (𝟙 X.toTop)
  let c : C(X × kStdSimplex.{u} n, kOverTensor X K) :=
    ⟨fun q ↦ OverTensor.ι p K n a (q.1, q.2.down),
      (OverTensor.ι p K n a).continuous.comp
        (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))⟩
  kCurry (X := X) (Z := kStdSimplex.{u} n) (Y := kOverTensor X K)
    (kHom (X := kProd X (kStdSimplex.{u} n)) (Y := kOverTensor X K)
      (c.comp (kVal (X × kStdSimplex.{u} n))))

/-- The canonical inverse `X ×ₖ |K| ⟶ X ⊗ K` in `CompactlyGenerated.{u, u}`, constructed via the
exponential adjunction `kFunctionAdj X` and `sSetTopAdj` (with no finiteness assumption on `K`). -/
def kProdToTensor (X : CompactlyGenerated.{u, u}) (K : SSet.{u}) :
    kProd X (kToTop K) ⟶ kOverTensor X K := by
  let p := Over.mk (𝟙 X.toTop)
  let T := kOverTensor X K
  let α : K ⟶ TopCat.toSSet.obj (kFunction X T).toTop :=
    { app := fun n ↦ TypeCat.ofHom fun a ↦
        ((kFunction X T).toTop.toSSetObjEquiv n).symm
          ⟨fun t ↦ kMap (kProdToTensorCell X K n.unop a) (ULift.up t),
            (kMap (kProdToTensorCell X K n.unop a)).continuous.comp continuous_uliftUp⟩
      naturality := fun {m n} k ↦ by
        rcases m with ⟨m⟩; rcases n with ⟨n⟩
        apply ConcreteCategory.hom_ext; intro a
        apply ((kFunction X T).toTop.toSSetObjEquiv (op n)).injective
        change ((kFunction X T).toTop.toSSetObjEquiv (op n))
            (((kFunction X T).toTop.toSSetObjEquiv (op n)).symm _) =
          ((kFunction X T).toTop.toSSetObjEquiv (op n))
            ((TopCat.toSSet.obj (kFunction X T).toTop).map k
              (((kFunction X T).toTop.toSSetObjEquiv (op m)).symm _))
        rw [Equiv.apply_symm_apply]
        ext t
        let f₀ : C(StdSimplex ℝ (Fin (m.len + 1)), (kFunction X T).toTop) :=
          ⟨fun s ↦ kMap (kProdToTensorCell X K m a) (ULift.up s),
            (kMap (kProdToTensorCell X K m a)).continuous.comp continuous_uliftUp⟩
        have h := TopCat.toSSetObjEquiv_naturality_apply (X := (kFunction X T).toTop) k.unop
          (((kFunction X T).toTop.toSSetObjEquiv (op m)).symm f₀) t
        have h2 : (((kFunction X T).toTop.toSSetObjEquiv (op n))
            ((TopCat.toSSet.obj (kFunction X T).toTop).map k
              (((kFunction X T).toTop.toSSetObjEquiv (op m)).symm f₀))) t =
            kMap (kProdToTensorCell X K m a) (ULift.up (t.map k.unop.toOrderHom)) := by
          refine h.trans ?_
          rw [Equiv.apply_symm_apply]
          rfl
        refine Eq.trans ?_ h2.symm
        apply toCM_ext
        intro x
        exact OverTensor.ι_simplex p K k.unop a x t }
  let h : kToTop K ⟶ kFunction X T :=
    kHom ((sSetTopAdj.homEquiv K (kFunction X T).toTop).symm α).hom
  exact kUncurry h

theorem kProdToTensor_apply (X : CompactlyGenerated.{u, u}) (K : SSet.{u})
    (x : X) {d : ℕ} (a : K _⦋d⦌) (t : StdSimplex ℝ (Fin (d + 1))) :
    kMap (kProdToTensor X K) ((x, realizationPoint a t) : X × kToTop K) =
      OverTensor.ι (Over.mk (𝟙 X.toTop)) K ⦋d⦌ a (x, t) := by
  dsimp only [kProdToTensor]
  rw [kUncurry_apply]
  change toCM (((sSetTopAdj.homEquiv K _).symm _) (realizationPoint a t)) x = _
  rw [realizationPoint_homEquiv_apply, Equiv.apply_symm_apply]
  change toCM (((kFunction X (kOverTensor X K)).toTop.toSSetObjEquiv (op ⦋d⦌)
    (((kFunction X (kOverTensor X K)).toTop.toSSetObjEquiv (op ⦋d⦌)).symm _)) t) x = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **HTT Remark 7.1.5.4 (tensor–product isomorphism in k-spaces).** For every k-space `X` and
every simplicial set `K` (not necessarily finite), the canonical bijection `X ⊗ K ⟶ X ×ₖ |K|`
is an isomorphism in `CompactlyGenerated.{u, u}`. -/
def kTensorProdIso (X : CompactlyGenerated.{u, u}) (K : SSet.{u}) :
    kOverTensor X K ≅ kProd X (kToTop K) where
  hom := kTensorToProd X K
  inv := kProdToTensor X K
  hom_inv_id := by
    apply kHom_ext
    intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with ⟨⟨⟨d⟩, a⟩, ⟨x, t⟩⟩
      exact kProdToTensor_apply X K x a t
  inv_hom_id := by
    apply kHom_ext
    rintro ⟨x, w⟩
    obtain ⟨d, a, t, rfl⟩ := exists_realizationPoint w
    change kMap (kTensorToProd X K)
      (kMap (kProdToTensor X K) ((x, realizationPoint a t) : X × kToTop K)) = _
    rw [kProdToTensor_apply X K x a t]
    rfl

/-- The homeomorphism `OverTensor.Space (Over.mk (𝟙 X.toTop)) K ≃ₜ kProd X (kToTop K)`. -/
def kTensorProdHomeo (X : CompactlyGenerated.{u, u}) (K : SSet.{u}) :
    OverTensor.Space (Over.mk (𝟙 X.toTop)) K ≃ₜ kProd X (kToTop K) where
  toFun := kMap (kTensorProdIso X K).hom
  invFun := kMap (kTensorProdIso X K).inv
  left_inv z := ConcreteCategory.congr_hom (kTensorProdIso X K).hom_inv_id z
  right_inv z := ConcreteCategory.congr_hom (kTensorProdIso X K).inv_hom_id z
  continuous_toFun := (kMap (kTensorProdIso X K).hom).continuous
  continuous_invFun := (kMap (kTensorProdIso X K).inv).continuous

/-! ### Section 3: K-space relative realization and relative singular adjunction -/

/-- Forget the k-space condition on total spaces over a k-space `B`. -/
def kOverToTopOver (B : CompactlyGenerated.{u, u}) : Over B ⥤ Over B.toTop where
  obj W := Over.mk (TopCat.ofHom (kMap W.hom))
  map f := Over.homMk (TopCat.ofHom (kMap f.left)) (by
    ext x; exact ConcreteCategory.congr_hom (Over.w f) x)
  map_id _ := Over.OverMorphism.ext rfl
  map_comp _ _ := Over.OverMorphism.ext rfl

/-- The k-space relative singular functor `kSing_B|_ℬ : Over B ⥤ (ℬᵒᵖ ⥤ SSet.{u})`. -/
def kRelativeSingular (B : CompactlyGenerated.{u, u}) (ℬ : Set (Opens B.toTop)) :
    Over B ⥤ (ℬᵒᵖ ⥤ SSet.{u}) where
  obj W := relativeSingularBasisPresheaf ℬ ((kOverToTopOver B).obj W)
  map f :=
    { app := fun U ↦ relativeSingularPostcomp ((kOverToTopOver B).map f) U.unop.1
      naturality := fun _ _ _ ↦ by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; ext z; rfl }
  map_id _ := by
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext; ext z; rfl
  map_comp _ _ := by
    apply NatTrans.ext; funext U; apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext; ext z; rfl

/-- The k-space relative realization of a simplicial presheaf `F : ℬᵒᵖ ⥤ SSet.{u}` over a k-space
`B`, with the exact same underlying topological space as `RelativeRealization.obj F`. -/
def kRelativeRealizationObj (B : CompactlyGenerated.{u, u}) (ℬ : Set (Opens B.toTop))
    (F : ℬᵒᵖ ⥤ SSet.{u}) : Over B :=
  letI : UCompactlyGeneratedSpace.{u} B.toTop := B.is_compactly_generated
  let objK : CompactlyGenerated.{u, u} :=
    { toTop := (RelativeRealization.obj F).left
      is_compactly_generated := uCompactlyGeneratedSpace_relativeRealization F }
  Over.mk (kHom (X := objK) (Y := B) (RelativeRealization.base F))

/-- The k-space relative realization functor `kR_B : (ℬᵒᵖ ⥤ SSet.{u}) ⥤ Over B`. -/
def kRelativeRealization (B : CompactlyGenerated.{u, u}) (ℬ : Set (Opens B.toTop)) :
    (ℬᵒᵖ ⥤ SSet.{u}) ⥤ Over B where
  obj F := kRelativeRealizationObj B ℬ F
  map {F G} η :=
    let m := (relativeRealizationFunctor B.toTop ℬ).map η
    Over.homMk (kHom m.left.hom) (kHom_ext fun x ↦ ConcreteCategory.congr_hom (Over.w m) x)
  map_id F := by
    apply Over.OverMorphism.ext; apply kHom_ext; intro x
    exact ConcreteCategory.congr_hom
      (congrArg CommaMorphism.left ((relativeRealizationFunctor B.toTop ℬ).map_id F)) x
  map_comp f g := by
    apply Over.OverMorphism.ext; apply kHom_ext; intro x
    exact ConcreteCategory.congr_hom
      (congrArg CommaMorphism.left ((relativeRealizationFunctor B.toTop ℬ).map_comp f g)) x

/-- The underlying `Over B.toTop` object of `kRelativeRealization B ℬ` is literally
`relativeRealizationFunctor B.toTop ℬ`. -/
def kRelativeRealizationForgetIso (B : CompactlyGenerated.{u, u}) (ℬ : Set (Opens B.toTop)) :
    kRelativeRealization B ℬ ⋙ kOverToTopOver B ≅ relativeRealizationFunctor B.toTop ℬ :=
  NatIso.ofComponents
    (fun F ↦ Over.isoMk (Iso.refl _) (by ext x; rfl))
    (fun _ ↦ Over.OverMorphism.ext (by ext x; rfl))

/-- The k-space relative realization adjunction `kR_B ⊣ kSing_B|_ℬ`. -/
def kRelativeRealizationAdj (B : CompactlyGenerated.{u, u}) (ℬ : Set (Opens B.toTop)) :
    kRelativeRealization B ℬ ⊣ kRelativeSingular B ℬ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F W ↦
        { toFun := fun g ↦ RelativeRealization.homEquiv F ((kOverToTopOver B).obj W)
            ((kOverToTopOver B).map g)
          invFun := fun η ↦
            let m := (RelativeRealization.homEquiv F ((kOverToTopOver B).obj W)).symm η
            Over.homMk (kHom m.left.hom) (kHom_ext fun x ↦ ConcreteCategory.congr_hom (Over.w m) x)
          left_inv := fun g ↦ by
            apply Over.OverMorphism.ext; apply kHom_ext; intro x
            have h := (RelativeRealization.homEquiv F ((kOverToTopOver B).obj W)).left_inv
              ((kOverToTopOver B).map g)
            exact ConcreteCategory.congr_hom (congrArg CommaMorphism.left h) x
          right_inv := fun η ↦
            (RelativeRealization.homEquiv F ((kOverToTopOver B).obj W)).right_inv η }
      homEquiv_naturality_left_symm := fun {F G W} f η ↦ by
        apply Over.OverMorphism.ext; apply kHom_ext; intro x
        have hnat : (RelativeRealization.homEquiv F ((kOverToTopOver B).obj W)).symm (f ≫ η) =
            (relativeRealizationFunctor B.toTop ℬ).map f ≫
              (RelativeRealization.homEquiv G ((kOverToTopOver B).obj W)).symm η := by
          apply (RelativeRealization.homEquiv F ((kOverToTopOver B).obj W)).injective
          rw [Equiv.apply_symm_apply]
          apply NatTrans.ext; funext U; rcases U with ⟨U⟩
          apply NatTrans.ext; funext m; rcases m with ⟨m⟩
          apply ConcreteCategory.hom_ext; intro b
          apply Subtype.ext; ext w
          have h1 := RelativeRealization.homEquiv_apply F ((kOverToTopOver B).obj W)
            ((relativeRealizationFunctor B.toTop ℬ).map f ≫
              (RelativeRealization.homEquiv G ((kOverToTopOver B).obj W)).symm η) U m b w
          have hf : ((relativeRealizationFunctor B.toTop ℬ).map f).left
              (RelativeRealization.ι F U m b w) =
              RelativeRealization.ι G U m ((f.app (op U)).app (op m) b) w := by
            have hEq := congrArg (fun ξ : F ⟶ relativeSingularBasisPresheaf ℬ (RelativeRealization.obj G) ↦
                ((ξ.app (op U)).app (op m) b).val w)
              ((RelativeRealization.homEquiv F (RelativeRealization.obj G)).apply_symm_apply
                (f ≫ RelativeRealization.homEquiv G (RelativeRealization.obj G)
                  (𝟙 (RelativeRealization.obj G))))
            exact (RelativeRealization.homEquiv_apply F (RelativeRealization.obj G)
              ((relativeRealizationFunctor B.toTop ℬ).map f) U m b w).symm.trans
              (hEq.trans (RelativeRealization.homEquiv_apply G (RelativeRealization.obj G)
                (𝟙 (RelativeRealization.obj G)) U m ((f.app (op U)).app (op m) b) w))
          have hg := congrArg (fun ξ : G ⟶ relativeSingularBasisPresheaf ℬ ((kOverToTopOver B).obj W) ↦
              ((ξ.app (op U)).app (op m) ((f.app (op U)).app (op m) b)).val w)
            ((RelativeRealization.homEquiv G ((kOverToTopOver B).obj W)).apply_symm_apply η)
          exact (h1.trans ((congrArg ((RelativeRealization.homEquiv G ((kOverToTopOver B).obj W)).symm η).left hf).trans
            ((RelativeRealization.homEquiv_apply G ((kOverToTopOver B).obj W)
              ((RelativeRealization.homEquiv G ((kOverToTopOver B).obj W)).symm η) U m
              ((f.app (op U)).app (op m) b) w).symm.trans hg))).symm
        exact ConcreteCategory.congr_hom (congrArg CommaMorphism.left hnat) x
      homEquiv_naturality_right := fun {F W V} g h ↦ by
        apply NatTrans.ext; funext U; rcases U with ⟨U⟩
        apply NatTrans.ext; funext n; rcases n with ⟨n⟩
        apply ConcreteCategory.hom_ext; intro a
        apply Subtype.ext; ext z
        exact (RelativeRealization.homEquiv_apply F ((kOverToTopOver B).obj V)
          ((kOverToTopOver B).map (g ≫ h)) U n a z).trans
          (congrArg (kMap h.left)
            (RelativeRealization.homEquiv_apply F ((kOverToTopOver B).obj W)
              ((kOverToTopOver B).map g) U n a z).symm) }

/-! ### Section 4: Strict base-change isomorphism `kR_A (q^* F) ≅ f^* (kR_B F)` -/

section BaseChange

variable {A B : CompactlyGenerated.{u, u}} (hB : IsWeakHausdorff B) (f : A ⟶ B)

/-- An open subset `U` of `B` times `|Δⁿ|` as an object of `Over B` in `CompactlyGenerated.{u, u}`. -/
abbrev kOpenSimplexOver (B : CompactlyGenerated.{u, u}) (U : Opens B.toTop) (n : SimplexCategory) :
    Over B :=
  letI : UCompactlyGeneratedSpace.{u} ↥U := openSubtypeK U.isOpen
  letI : UCompactlyGeneratedSpace.{u} (↥U × StdSimplex ℝ (Fin (n.len + 1))) :=
    uCompactlyGeneratedSpace_prod_stdSimplex n
  Over.mk (kHom (X := CompactlyGenerated.of (↥U × StdSimplex ℝ (Fin (n.len + 1))))
    (Y := B) ⟨fun z ↦ (z.1 : B), continuous_subtype_val.comp continuous_fst⟩)

/-- A relative singular simplex over `U` is literally a morphism `kOpenSimplexOver B U n ⟶ W`
in `Over B`. -/
def kOpenSimplexOverHomEquiv (B : CompactlyGenerated.{u, u}) (U : Opens B.toTop)
    (n : SimplexCategory) (W : Over B) :
    RelativeSingularSimplex ((kOverToTopOver B).obj W) U n ≃ (kOpenSimplexOver B U n ⟶ W) where
  toFun s := Over.homMk (kHom s.val) (kHom_ext fun z ↦ s.property z)
  invFun g := ⟨kMap g.left, fun z ↦ ConcreteCategory.congr_hom (Over.w g) z⟩
  left_inv _ := rfl
  right_inv _ := Over.OverMorphism.ext (kHom_ext fun _ ↦ rfl)

/-- Base change along `f : A ⟶ B` pulls back `U × |Δⁿ|` over `B` isomorphically to
`f⁻¹(U) × |Δⁿ|` over `A`. -/
def closedBaseChangeOpenSimplexIso (U : Opens B.toTop) (n : SimplexCategory) :
    (closedBaseChange hB f).obj (kOpenSimplexOver B U n) ≅
      kOpenSimplexOver A (Opens.comap (kMap f) U) n :=
  Over.isoMk
    { hom := kHom
        ⟨fun q ↦
            (⟨(q.val : A × (↥U × StdSimplex ℝ (Fin (n.len + 1)))).1,
              (q.property.symm ▸ (q.val : A × (↥U × StdSimplex ℝ (Fin (n.len + 1)))).2.1.2 :
                kMap f (q.val : A × (↥U × StdSimplex ℝ (Fin (n.len + 1)))).1 ∈ U)⟩,
              (q.val : A × (↥U × StdSimplex ℝ (Fin (n.len + 1)))).2.2),
          ((kMap (closedFst hB f _)).continuous.subtype_mk _).prodMk
            (continuous_snd.comp (kMap (closedSnd hB f _)).continuous)⟩
      inv := closedLift hB
        (kHom (X := (kOpenSimplexOver A (Opens.comap (kMap f) U) n).left) (Y := A)
          ⟨fun z ↦ (z.1 : A), continuous_subtype_val.comp continuous_fst⟩)
        (kHom (X := (kOpenSimplexOver A (Opens.comap (kMap f) U) n).left)
          (Y := (kOpenSimplexOver B U n).left)
          ⟨fun z ↦ (⟨kMap f z.1.1, z.1.2⟩, z.2),
            (((kMap f).continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
              continuous_snd⟩)
        (kHom_ext fun _ ↦ rfl)
      hom_inv_id := kHom_ext fun q ↦ by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact Subtype.ext q.property
          · rfl
      inv_hom_id := kHom_ext fun _ ↦ rfl }
    (kHom_ext fun _ ↦ rfl)

/-- Natural isomorphism on right adjoints:
`kSing_B (Π_f W)(U) ≅ kSing_A(W)(f⁻¹ U)` for every `W : Over A` and `U : Opens B`. -/
def kRelativeSingularPiObjIso (W : Over A) (U : Opens B.toTop) :
    relativeSingularSet ((kOverToTopOver B).obj ((piFunctor hB f).obj W)) U ≅
      relativeSingularSet ((kOverToTopOver A).obj W) (Opens.comap (kMap f) U) where
  hom :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        (kOpenSimplexOverHomEquiv A (Opens.comap (kMap f) U) n.unop W).symm
          ((closedBaseChangeOpenSimplexIso hB f U n.unop).inv ≫
            (piHomEquiv hB f _ W).symm
              ((kOpenSimplexOverHomEquiv B U n.unop ((piFunctor hB f).obj W)) s))
      naturality := fun {m n} k ↦ by
        apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; ext ⟨a, t⟩
        apply ClosedPartial.incl_injective
        let g₁ := (kOpenSimplexOverHomEquiv B U n.unop ((piFunctor hB f).obj W))
          ((relativeSingularSet ((kOverToTopOver B).obj ((piFunctor hB f).obj W)) U).map k s)
        let g₂ := (kOpenSimplexOverHomEquiv B U m.unop ((piFunctor hB f).obj W)) s
        let p₁ : closedPB hB f (kOpenSimplexOver B U n.unop).hom :=
          ⟨((a.1, (⟨kMap f a.1, a.2⟩, t)) : A × (kOpenSimplexOver B U n.unop).left), rfl⟩
        let p₂ : closedPB hB f (kOpenSimplexOver B U m.unop).hom :=
          ⟨((a.1, (⟨kMap f a.1, a.2⟩, t.map k.unop.toOrderHom)) :
            A × (kOpenSimplexOver B U m.unop).left), rfl⟩
        exact (incl_untranspose g₁ p₁).trans (incl_untranspose g₂ p₂).symm }
  inv :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        (kOpenSimplexOverHomEquiv B U n.unop ((piFunctor hB f).obj W)).symm
          ((piHomEquiv hB f _ W)
            ((closedBaseChangeOpenSimplexIso hB f U n.unop).hom ≫
              (kOpenSimplexOverHomEquiv A (Opens.comap (kMap f) U) n.unop W) s))
      naturality := fun {m n} k ↦ by
        apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; ext ⟨b, t⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply toCM_ext; intro a
          let h₁ : (closedBaseChange hB f).obj (kOpenSimplexOver B U n.unop) ⟶ W :=
            (closedBaseChangeOpenSimplexIso hB f U n.unop).hom ≫
              (kOpenSimplexOverHomEquiv A (Opens.comap (kMap f) U) n.unop W)
                ((relativeSingularSet ((kOverToTopOver A).obj W) (Opens.comap (kMap f) U)).map k s)
          let h₂ : (closedBaseChange hB f).obj (kOpenSimplexOver B U m.unop) ⟶ W :=
            (closedBaseChangeOpenSimplexIso hB f U m.unop).hom ≫
              (kOpenSimplexOverHomEquiv A (Opens.comap (kMap f) U) m.unop W) s
          let z₁ : (kOpenSimplexOver B U n.unop).left := (b, t)
          let z₂ : (kOpenSimplexOver B U m.unop).left := (b, t.map k.unop.toOrderHom)
          by_cases p : kMap f a = (b : B)
          · exact (extendSection_in h₁ a z₁ p).trans (extendSection_in h₂ a z₂ p).symm
          · exact (extendSection_out h₁ a z₁ p).trans (extendSection_out h₂ a z₂ p).symm }
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    change (kOpenSimplexOverHomEquiv B U n.unop _).symm
      (piHomEquiv hB f _ W ((closedBaseChangeOpenSimplexIso hB f U n.unop).hom ≫
        (kOpenSimplexOverHomEquiv A _ n.unop W) ((kOpenSimplexOverHomEquiv A _ n.unop W).symm
          ((closedBaseChangeOpenSimplexIso hB f U n.unop).inv ≫
            (piHomEquiv hB f _ W).symm ((kOpenSimplexOverHomEquiv B U n.unop _) s))))) = s
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    change (kOpenSimplexOverHomEquiv A _ n.unop W).symm
      ((closedBaseChangeOpenSimplexIso hB f U n.unop).inv ≫
        (piHomEquiv hB f _ W).symm ((kOpenSimplexOverHomEquiv B U n.unop _)
          ((kOpenSimplexOverHomEquiv B U n.unop _).symm (piHomEquiv hB f _ W
            ((closedBaseChangeOpenSimplexIso hB f U n.unop).hom ≫
              (kOpenSimplexOverHomEquiv A _ n.unop W) s))))) = s
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc, Equiv.symm_apply_apply]

/-- Helper for evaluating `eqToIso` on `relativeSingularSet`. -/
private theorem eqToIso_relativeSingularSet_apply (W : Over A) {O₁ O₂ : Opens A.toTop}
    (heq : O₁ = O₂) (n : SimplexCategoryᵒᵖ)
    (r : RelativeSingularSimplex ((kOverToTopOver A).obj W) O₁ n.unop)
    (x : ↥O₂) (t : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    ((eqToIso (congrArg (relativeSingularSet ((kOverToTopOver A).obj W)) heq)).hom.app n r).val (x, t) =
      r.val (⟨x.1, heq ▸ x.2⟩, t) := by
  subst heq; rfl

/-- For any open bases `ℬ_A, ℬ_B` with `f⁻¹(U) ∈ ℬ_A` for all `U ∈ ℬ_B`, `kSing_B ∘ Π_f` is
naturally isomorphic to `q_* ∘ kSing_A`. -/
def kRelativeSingularPiIso {ℬ_A : Set (Opens A.toTop)} {ℬ_B : Set (Opens B.toTop)}
    (q : ℬ_Bᵒᵖ ⥤ ℬ_Aᵒᵖ) (hq : ∀ U : ℬ_B, (q.obj (op U)).unop.1 = Opens.comap (kMap f) U.1) :
    piFunctor hB f ⋙ kRelativeSingular B ℬ_B ≅
      kRelativeSingular A ℬ_A ⋙ (Functor.whiskeringLeft _ _ _).obj q :=
  NatIso.ofComponents
    (fun W ↦ NatIso.ofComponents
      (fun U ↦ kRelativeSingularPiObjIso hB f W U.unop.1 ≪≫
        eqToIso (congrArg (relativeSingularSet ((kOverToTopOver A).obj W)) (hq U.unop).symm))
      (fun {U V} g ↦ by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; ext ⟨a, t⟩
        let s' : RelativeSingularSimplex ((kOverToTopOver B).obj ((piFunctor hB f).obj W)) U.unop.1 n.unop := s
        have hLHS : ((eqToIso (congrArg (relativeSingularSet ((kOverToTopOver A).obj W)) (hq V.unop).symm)).hom.app n
            ((kRelativeSingularPiObjIso hB f W V.unop.1).hom.app n
              ((relativeSingularRestrict ((kOverToTopOver B).obj ((piFunctor hB f).obj W)) g.unop).app n s'))).val (a, t) =
            ((kRelativeSingularPiObjIso hB f W V.unop.1).hom.app n
              ((relativeSingularRestrict ((kOverToTopOver B).obj ((piFunctor hB f).obj W)) g.unop).app n s')).val
              (⟨a.1, (hq V.unop).symm ▸ a.2⟩, t) :=
          eqToIso_relativeSingularSet_apply W (hq V.unop).symm n _ a t
        have hRHS : ((eqToIso (congrArg (relativeSingularSet ((kOverToTopOver A).obj W)) (hq U.unop).symm)).hom.app n
            ((kRelativeSingularPiObjIso hB f W U.unop.1).hom.app n s')).val
              (⟨a.1, leOfHom (q.map g).unop a.2⟩, t) =
            ((kRelativeSingularPiObjIso hB f W U.unop.1).hom.app n s').val
              (⟨a.1, (hq U.unop).symm ▸ leOfHom (q.map g).unop a.2⟩, t) :=
          eqToIso_relativeSingularSet_apply W (hq U.unop).symm n _ ⟨a.1, leOfHom (q.map g).unop a.2⟩ t
        change ((eqToIso (congrArg (relativeSingularSet ((kOverToTopOver A).obj W)) (hq V.unop).symm)).hom.app n
            ((kRelativeSingularPiObjIso hB f W V.unop.1).hom.app n
              ((relativeSingularRestrict ((kOverToTopOver B).obj ((piFunctor hB f).obj W)) g.unop).app n s'))).val (a, t) =
          ((eqToIso (congrArg (relativeSingularSet ((kOverToTopOver A).obj W)) (hq U.unop).symm)).hom.app n
            ((kRelativeSingularPiObjIso hB f W U.unop.1).hom.app n s')).val
              (⟨a.1, leOfHom (q.map g).unop a.2⟩, t)
        rw [hLHS, hRHS]
        apply ClosedPartial.incl_injective
        let g₁ := (kOpenSimplexOverHomEquiv B V.unop.1 n.unop ((piFunctor hB f).obj W))
          ((relativeSingularRestrict ((kOverToTopOver B).obj ((piFunctor hB f).obj W)) g.unop).app n s')
        let g₂ := (kOpenSimplexOverHomEquiv B U.unop.1 n.unop ((piFunctor hB f).obj W)) s'
        let p₁ : closedPB hB f (kOpenSimplexOver B V.unop.1 n.unop).hom :=
          ⟨((a.1, (⟨kMap f a.1, show a.1 ∈ Opens.comap (kMap f) V.unop.1 from
              (hq V.unop) ▸ a.2⟩, t)) :
            A × (kOpenSimplexOver B V.unop.1 n.unop).left), rfl⟩
        let p₂ : closedPB hB f (kOpenSimplexOver B U.unop.1 n.unop).hom :=
          ⟨((a.1, (⟨kMap f a.1, show a.1 ∈ Opens.comap (kMap f) U.unop.1 from
              (hq U.unop) ▸ leOfHom (q.map g).unop a.2⟩, t)) :
            A × (kOpenSimplexOver B U.unop.1 n.unop).left), rfl⟩
        exact (incl_untranspose g₁ p₁).trans (incl_untranspose g₂ p₂).symm))
    (fun {W V} g ↦ by
      apply NatTrans.ext; funext U; apply NatTrans.ext; funext n
      apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext ⟨a, t⟩
      let s' : RelativeSingularSimplex ((kOverToTopOver B).obj ((piFunctor hB f).obj W)) U.unop.1 n.unop := s
      have hLHS := eqToIso_relativeSingularSet_apply V (hq U.unop).symm n
        ((kRelativeSingularPiObjIso hB f V U.unop.1).hom.app n
          ((relativeSingularPostcomp ((kOverToTopOver B).map ((piFunctor hB f).map g)) U.unop.1).app n s')) a t
      have hRHS := eqToIso_relativeSingularSet_apply W (hq U.unop).symm n
        ((kRelativeSingularPiObjIso hB f W U.unop.1).hom.app n s') a t
      change ((eqToIso (congrArg (relativeSingularSet ((kOverToTopOver A).obj V)) (hq U.unop).symm)).hom.app n
          ((kRelativeSingularPiObjIso hB f V U.unop.1).hom.app n
            ((relativeSingularPostcomp ((kOverToTopOver B).map ((piFunctor hB f).map g)) U.unop.1).app n s'))).val (a, t) =
        kMap g.left (((eqToIso (congrArg (relativeSingularSet ((kOverToTopOver A).obj W)) (hq U.unop).symm)).hom.app n
          ((kRelativeSingularPiObjIso hB f W U.unop.1).hom.app n s')).val (a, t))
      rw [hLHS, hRHS]
      apply ClosedPartial.incl_injective
      rw [← ClosedPartial.mapFun_incl]
      let g₁ := (kOpenSimplexOverHomEquiv B U.unop.1 n.unop ((piFunctor hB f).obj V))
        ((relativeSingularPostcomp ((kOverToTopOver B).map ((piFunctor hB f).map g)) U.unop.1).app n s')
      let g₂ := (kOpenSimplexOverHomEquiv B U.unop.1 n.unop ((piFunctor hB f).obj W)) s'
      let p₀ : closedPB hB f (kOpenSimplexOver B U.unop.1 n.unop).hom :=
        ⟨((a.1, (⟨kMap f a.1, show a.1 ∈ Opens.comap (kMap f) U.unop.1 from
            (hq U.unop) ▸ a.2⟩, t)) :
          A × (kOpenSimplexOver B U.unop.1 n.unop).left), rfl⟩
      exact (incl_untranspose g₁ p₀).trans (congrArg (ClosedPartial.mapFun (kMap g.left)) (incl_untranspose g₂ p₀).symm))

/-- **HTT Remark 7.1.5.4 (strict base-change isomorphism for k-space relative realization).**
For any morphism `f : A ⟶ B` of k-spaces with `B` weakly Hausdorff and any open families
`ℬ_A, ℬ_B` with preimage functor `q : ℬ_Bᵒᵖ ⥤ ℬ_Aᵒᵖ`, relative realization commutes with base
change *strictly up to natural isomorphism* (homeomorphism over `A`) for every simplicial presheaf
`F`, with no projective cofibrancy or paracompactness assumption:
`kR_A (q^* F) ≅ f^* (kR_B F)`. -/
def kBaseChangeRealizationIso {ℬ_A : Set (Opens A.toTop)} {ℬ_B : Set (Opens B.toTop)}
    (q : ℬ_Bᵒᵖ ⥤ ℬ_Aᵒᵖ) (hq : ∀ U : ℬ_B, (q.obj (op U)).unop.1 = Opens.comap (kMap f) U.1) :
    q.lan ⋙ kRelativeRealization A ℬ_A ≅
      kRelativeRealization B ℬ_B ⋙ closedBaseChange hB f :=
  let adj₁ : q.lan ⋙ kRelativeRealization A ℬ_A ⊣
      kRelativeSingular A ℬ_A ⋙ (Functor.whiskeringLeft _ _ _).obj q :=
    (q.lanAdjunction SSet.{u}).comp (kRelativeRealizationAdj A ℬ_A)
  let adj₂ : kRelativeRealization B ℬ_B ⋙ closedBaseChange hB f ⊣
      piFunctor hB f ⋙ kRelativeSingular B ℬ_B :=
    (kRelativeRealizationAdj B ℬ_B).comp (explicitPiAdj hB f)
  Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight (kRelativeSingularPiIso hB f q hq))

/-- General adjunction identity: `a₁.homEquiv` sends the canonical isomorphism
`Adjunction.leftAdjointUniq a₁ a₂` to `a₂.unit`. -/
private theorem homEquiv_leftAdjointUniq {C D : Type*} [Category C] [Category D]
    {F F' : C ⥤ D} {G : D ⥤ C} (a₁ : F ⊣ G) (a₂ : F' ⊣ G) (X : C) :
    a₁.homEquiv X (F'.obj X) ((Adjunction.leftAdjointUniq a₁ a₂).hom.app X) = a₂.unit.app X := by
  rw [Adjunction.homEquiv_unit]
  exact Adjunction.unit_leftAdjointUniq_hom_app a₁ a₂ X

/-- Standalone lemma for `Adjunction.comp` + `Adjunction.ofNatIsoRight` on the unit. -/
private theorem unit_comp_ofNatIsoRight {C D E : Type*} [Category C] [Category D] [Category E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} {R' : E ⥤ C}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (e : R₂ ⋙ R₁ ≅ R') (X : C) :
    ((a₁.comp a₂).ofNatIsoRight e).unit.app X =
      a₁.unit.app X ≫ R₁.map (a₂.unit.app (L₁.obj X)) ≫ e.hom.app (L₂.obj (L₁.obj X)) := by
  simp [Adjunction.ofNatIsoRight, Adjunction.comp]

/-- Adjoint formula for `kBaseChangeRealizationIso`: under the composite adjunction
`(q.lan ⋙ kR_A) ⊣ (kSing_A ⋙ q_*)`, `kBaseChangeRealizationIso` corresponds to the composite
of the `kR_B` unit, the `Π_f` unit, and `kRelativeSingularPiIso`. -/
theorem kBaseChangeRealizationIso_homEquiv {ℬ_A : Set (Opens A.toTop)} {ℬ_B : Set (Opens B.toTop)}
    (q : ℬ_Bᵒᵖ ⥤ ℬ_Aᵒᵖ) (hq : ∀ U : ℬ_B, (q.obj (op U)).unop.1 = Opens.comap (kMap f) U.1)
    (F : ℬ_Bᵒᵖ ⥤ SSet.{u}) :
    ((q.lanAdjunction SSet.{u}).comp (kRelativeRealizationAdj A ℬ_A)).homEquiv F
      ((closedBaseChange hB f).obj ((kRelativeRealization B ℬ_B).obj F))
      ((kBaseChangeRealizationIso hB f q hq).hom.app F) =
      (kRelativeRealizationAdj B ℬ_B).unit.app F ≫
        (kRelativeSingular B ℬ_B).map
          ((explicitPiAdj hB f).unit.app ((kRelativeRealization B ℬ_B).obj F)) ≫
        (kRelativeSingularPiIso hB f q hq).hom.app
          ((closedBaseChange hB f).obj ((kRelativeRealization B ℬ_B).obj F)) :=
  (homEquiv_leftAdjointUniq
    ((q.lanAdjunction SSet.{u}).comp (kRelativeRealizationAdj A ℬ_A))
    (((kRelativeRealizationAdj B ℬ_B).comp (explicitPiAdj hB f)).ofNatIsoRight
      (kRelativeSingularPiIso hB f q hq)) F).trans
    (unit_comp_ofNatIsoRight (kRelativeRealizationAdj B ℬ_B) (explicitPiAdj hB f)
      (kRelativeSingularPiIso hB f q hq) F)

/-- The same strict base-change isomorphism expressed with Mathlib's `Over.pullback f`. -/
def kBaseChangeRealizationPullbackIso {ℬ_A : Set (Opens A.toTop)} {ℬ_B : Set (Opens B.toTop)}
    (q : ℬ_Bᵒᵖ ⥤ ℬ_Aᵒᵖ) (hq : ∀ U : ℬ_B, (q.obj (op U)).unop.1 = Opens.comap (kMap f) U.1) :
    q.lan ⋙ kRelativeRealization A ℬ_A ≅
      kRelativeRealization B ℬ_B ⋙ Over.pullback f :=
  kBaseChangeRealizationIso hB f q hq ≪≫
    Functor.isoWhiskerLeft (kRelativeRealization B ℬ_B) (closedBaseChangeIso hB f)

/-! ### Section 5: Comparison with `BaseChangeRealization.baseChangeComparison` (HTT Prop 7.1.5.1) -/

/-- Canonical comparison map `Z ×^k_B A ⟶ Z ×_B A` in `Over A.toTop` from the k-space closed
pullback to the ordinary topological pullback `BaseChangeRealization.pullbackOver`. -/
def kPullbackToTopPullback (Z : Over B) :
    (kOverToTopOver A).obj ((closedBaseChange hB f).obj Z) ⟶
      (pullbackOver (TopCat.ofHom (kMap f))).obj ((kOverToTopOver B).obj Z) :=
  Over.homMk (TopCat.ofHom
    ⟨fun q ↦ ⟨((q.val : A × Z.left).2, (q.val : A × Z.left).1), q.property.symm⟩,
      Continuous.subtype_mk
        ((kMap (closedSnd hB f Z.hom)).continuous.prodMk (kMap (closedFst hB f Z.hom)).continuous)
        _⟩)
    (by ext _; rfl)

/-- Because `U × |Δⁿ|` is already a k-space whenever `A` is a k-space, the canonical map
`Z ×^k_B A ⟶ Z ×_B A` induces an *isomorphism* on `relativeSingularSet _ U` for every open
`U ⊆ A`. -/
def kPullbackToTopPullback_relativeSingularIso (Z : Over B) (U : Opens A.toTop) :
    relativeSingularSet ((kOverToTopOver A).obj ((closedBaseChange hB f).obj Z)) U ≅
      relativeSingularSet
        ((pullbackOver (TopCat.ofHom (kMap f))).obj ((kOverToTopOver B).obj Z)) U where
  hom := relativeSingularPostcomp (kPullbackToTopPullback hB f Z) U
  inv :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        ⟨⟨fun z ↦ ⟨((s.val z).1.2, (s.val z).1.1), (s.val z).2.symm⟩, by
            have : UCompactlyGeneratedSpace.{u} ↥U := openSubtypeK U.isOpen
            have : UCompactlyGeneratedSpace.{u} (↥U × StdSimplex ℝ (Fin (n.unop.len + 1))) :=
              uCompactlyGeneratedSpace_prod_stdSimplex n.unop
            let T := CompactlyGenerated.of (↥U × StdSimplex ℝ (Fin (n.unop.len + 1)))
            let gA : T ⟶ A := kHom ((pullbackOverSnd (TopCat.ofHom (kMap f)) ((kOverToTopOver B).obj Z)).comp s.val)
            let gZ : T ⟶ Z.left := kHom ((pullbackOverFst (TopCat.ofHom (kMap f)) ((kOverToTopOver B).obj Z)).comp s.val)
            have hcond : gA ≫ f = gZ ≫ Z.hom := kHom_ext fun z ↦ (s.val z).2.symm
            exact (kMap (closedLift hB gA gZ hcond)).continuous⟩,
          fun z ↦ s.property z⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro s; apply Subtype.ext; ext z; rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z; apply Subtype.ext; rfl
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext z; apply Subtype.ext; rfl

theorem kPullbackToTopPullback_isIso_relativeSingularPostcomp (Z : Over B) (U : Opens A.toTop) :
    IsIso (relativeSingularPostcomp (kPullbackToTopPullback hB f Z) U) :=
  ⟨(kPullbackToTopPullback_relativeSingularIso hB f Z U).inv,
    (kPullbackToTopPullback_relativeSingularIso hB f Z U).hom_inv_id,
    (kPullbackToTopPullback_relativeSingularIso hB f Z U).inv_hom_id⟩

/-- On the open `F_σ` bases, `openFσPreimageOp (TopCat.ofHom (kMap f))` acts on underlying opens
by `Opens.comap (kMap f)`. -/
theorem openFσPreimageOp_eq (U : paracompactOpens B.toTop) :
    ((openFσPreimageOp (TopCat.ofHom (kMap f))).obj (op U)).unop.1 = Opens.comap (kMap f) U.1 :=
  rfl

/-- Postcomposition naturality of `RelativeRealization.homEquiv` as a standalone lemma on
arbitrary `G`, `g`, `h` (avoiding unfolding large presheaf expressions). -/
private theorem relativeRealization_homEquiv_comp {X : TopCat.{u}} {ℬ : Set (Opens X)}
    (G : ℬᵒᵖ ⥤ SSet.{u}) {Y Z : Over X} (g : RelativeRealization.obj G ⟶ Y) (h : Y ⟶ Z) :
    RelativeRealization.homEquiv G Z (g ≫ h) =
      RelativeRealization.homEquiv G Y g ≫
        ({ app := fun V ↦ relativeSingularPostcomp h V.unop.1
           naturality := fun _ _ _ ↦ by
             apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s
             apply Subtype.ext; ext z; rfl } :
          relativeSingularBasisPresheaf ℬ Y ⟶ relativeSingularBasisPresheaf ℬ Z) := by
  apply NatTrans.ext; funext V; rcases V with ⟨V⟩
  apply NatTrans.ext; funext m; rcases m with ⟨m⟩
  apply ConcreteCategory.hom_ext; intro b
  apply Subtype.ext; ext z
  exact (RelativeRealization.homEquiv_apply G Z (g ≫ h) V m b z).trans
    (congrArg h.left (RelativeRealization.homEquiv_apply G Y g V m b z).symm)

/-- General functoriality of `relativeSingularPostcomp` on compositions. -/
private theorem relativeSingularPostcomp_comp {X : TopCat.{u}} {P Q R : Over X}
    (g : P ⟶ Q) (h : Q ⟶ R) (U : Opens X) :
    relativeSingularPostcomp (g ≫ h) U =
      relativeSingularPostcomp g U ≫ relativeSingularPostcomp h U := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
  apply Subtype.ext; ext z; rfl

/-- Standalone lemma identifying `RelativeRealization.homEquiv` precomposed with
`(kRelativeRealizationForgetIso X ℬ).inv` with `(kRelativeRealizationAdj X ℬ).homEquiv`. -/
private theorem relativeRealization_homEquiv_forgetIso_inv {X : CompactlyGenerated.{u, u}}
    {ℬ : Set (Opens X.toTop)} (G : ℬᵒᵖ ⥤ SSet.{u}) {W : Over X}
    (g : (kRelativeRealization X ℬ).obj G ⟶ W) :
    RelativeRealization.homEquiv G ((kOverToTopOver X).obj W)
        ((kRelativeRealizationForgetIso X ℬ).inv.app G ≫ (kOverToTopOver X).map g) =
      (kRelativeRealizationAdj X ℬ).homEquiv G W g := by
  apply NatTrans.ext; funext V; rcases V with ⟨V⟩
  apply NatTrans.ext; funext m; rcases m with ⟨m⟩
  apply ConcreteCategory.hom_ext; intro b
  apply Subtype.ext; ext z
  exact (RelativeRealization.homEquiv_apply G ((kOverToTopOver X).obj W)
    ((kRelativeRealizationForgetIso X ℬ).inv.app G ≫ (kOverToTopOver X).map g) V m b z).trans
    (RelativeRealization.homEquiv_apply G ((kOverToTopOver X).obj W)
      ((kOverToTopOver X).map g) V m b z).symm

/-- Standalone evaluation of the composite adjunction's `homEquiv`. -/
private theorem comp_homEquiv_apply {C D E : Type*} [Category C] [Category D] [Category E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) {X : C} {Z : E} (f : L₂.obj (L₁.obj X) ⟶ Z) :
    (a₁.comp a₂).homEquiv X Z f = a₁.homEquiv X (R₂.obj Z) (a₂.homEquiv (L₁.obj X) Z f) := by
  simp [Adjunction.homEquiv_unit]

/-- On the open `F_σ` bases, the composite of `kBaseChangeRealizationIso` and
`kPullbackToTopPullback` (transported along `kRelativeRealizationForgetIso`) agrees with
`BaseChangeRealization.baseChangeComparison`. -/
theorem kBaseChangeRealizationIso_comp_kPullbackToTopPullback_eq
    (F : (paracompactOpens B.toTop)ᵒᵖ ⥤ SSet.{u}) :
    let p : A.toTop ⟶ B.toTop := TopCat.ofHom (kMap f)
    (kRelativeRealizationForgetIso A (paracompactOpens A.toTop)).inv.app
        ((pullbackPresheaf p).obj F) ≫
      (kOverToTopOver A).map
        ((kBaseChangeRealizationIso hB f (openFσPreimageOp p) (openFσPreimageOp_eq f)).hom.app F) ≫
      kPullbackToTopPullback hB f ((kRelativeRealization B (paracompactOpens B.toTop)).obj F) ≫
      (pullbackOver p).map ((kRelativeRealizationForgetIso B (paracompactOpens B.toTop)).hom.app F) =
      baseChangeComparison p F := by
  let p : A.toTop ⟶ B.toTop := TopCat.ofHom (kMap f)
  let q := openFσPreimageOp p
  let lanAdj := q.lanAdjunction SSet.{u}
  let R_B := (kRelativeRealization B (paracompactOpens B.toTop)).obj F
  let W : Over A.toTop :=
    (pullbackOver p).obj ((relativeRealizationFunctor B.toTop (paracompactOpens B.toTop)).obj F)
  let eAinv := (kRelativeRealizationForgetIso A (paracompactOpens A.toTop)).inv.app
    ((pullbackPresheaf p).obj F)
  let isoHom : (kRelativeRealization A (paracompactOpens A.toTop)).obj ((pullbackPresheaf p).obj F) ⟶
      (closedBaseChange hB f).obj R_B :=
    (kBaseChangeRealizationIso hB f q (openFσPreimageOp_eq f)).hom.app F
  let kPull : (kOverToTopOver A).obj ((closedBaseChange hB f).obj R_B) ⟶ W :=
    kPullbackToTopPullback hB f R_B ≫
      (pullbackOver p).map ((kRelativeRealizationForgetIso B (paracompactOpens B.toTop)).hom.app F)
  let kPullPost :
      relativeSingularBasisPresheaf (paracompactOpens A.toTop)
          ((kOverToTopOver A).obj ((closedBaseChange hB f).obj R_B)) ⟶
        relativeSingularBasisPresheaf (paracompactOpens A.toTop) W :=
    { app := fun V ↦ relativeSingularPostcomp kPull V.unop.1
      naturality := fun _ _ _ ↦ by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; ext z; rfl }
  apply (RelativeRealization.homEquiv ((pullbackPresheaf p).obj F) W).injective
  apply (lanAdj.homEquiv F (relativeSingularBasisPresheaf (paracompactOpens A.toTop) W)).injective
  rw [← Category.assoc]
  have hL :
      lanAdj.homEquiv F (relativeSingularBasisPresheaf (paracompactOpens A.toTop) W)
        (RelativeRealization.homEquiv ((pullbackPresheaf p).obj F) W
          ((eAinv ≫ (kOverToTopOver A).map isoHom) ≫ kPull)) =
      ((kRelativeRealizationAdj B (paracompactOpens B.toTop)).unit.app F ≫
        (kRelativeSingular B (paracompactOpens B.toTop)).map ((explicitPiAdj hB f).unit.app R_B) ≫
        (kRelativeSingularPiIso hB f q (openFσPreimageOp_eq f)).hom.app
          ((closedBaseChange hB f).obj R_B)) ≫
        ((Functor.whiskeringLeft _ _ _).obj q).map kPullPost := by
    have h1 : RelativeRealization.homEquiv ((pullbackPresheaf p).obj F) W
        ((eAinv ≫ (kOverToTopOver A).map isoHom) ≫ kPull) =
        RelativeRealization.homEquiv ((pullbackPresheaf p).obj F)
          ((kOverToTopOver A).obj ((closedBaseChange hB f).obj R_B))
          (eAinv ≫ (kOverToTopOver A).map isoHom) ≫ kPullPost :=
      relativeRealization_homEquiv_comp ((pullbackPresheaf p).obj F)
        (eAinv ≫ (kOverToTopOver A).map isoHom) kPull
    have h2 : RelativeRealization.homEquiv ((pullbackPresheaf p).obj F)
        ((kOverToTopOver A).obj ((closedBaseChange hB f).obj R_B))
        (eAinv ≫ (kOverToTopOver A).map isoHom) =
        (kRelativeRealizationAdj A (paracompactOpens A.toTop)).homEquiv
          ((pullbackPresheaf p).obj F) ((closedBaseChange hB f).obj R_B) isoHom :=
      relativeRealization_homEquiv_forgetIso_inv ((pullbackPresheaf p).obj F) isoHom
    have h3 : lanAdj.homEquiv F (relativeSingularBasisPresheaf (paracompactOpens A.toTop) W)
        ((kRelativeRealizationAdj A (paracompactOpens A.toTop)).homEquiv
          ((pullbackPresheaf p).obj F) ((closedBaseChange hB f).obj R_B) isoHom ≫ kPullPost) =
        lanAdj.homEquiv F
          ((kRelativeSingular A (paracompactOpens A.toTop)).obj ((closedBaseChange hB f).obj R_B))
          ((kRelativeRealizationAdj A (paracompactOpens A.toTop)).homEquiv
            ((pullbackPresheaf p).obj F) ((closedBaseChange hB f).obj R_B) isoHom) ≫
          ((Functor.whiskeringLeft _ _ _).obj q).map kPullPost :=
      lanAdj.homEquiv_naturality_right
        ((kRelativeRealizationAdj A (paracompactOpens A.toTop)).homEquiv
          ((pullbackPresheaf p).obj F) ((closedBaseChange hB f).obj R_B) isoHom)
        kPullPost
    have h4 : lanAdj.homEquiv F
        ((kRelativeSingular A (paracompactOpens A.toTop)).obj ((closedBaseChange hB f).obj R_B))
        ((kRelativeRealizationAdj A (paracompactOpens A.toTop)).homEquiv
          ((pullbackPresheaf p).obj F) ((closedBaseChange hB f).obj R_B) isoHom) =
        (kRelativeRealizationAdj B (paracompactOpens B.toTop)).unit.app F ≫
          (kRelativeSingular B (paracompactOpens B.toTop)).map ((explicitPiAdj hB f).unit.app R_B) ≫
          (kRelativeSingularPiIso hB f q (openFσPreimageOp_eq f)).hom.app
            ((closedBaseChange hB f).obj R_B) :=
      (comp_homEquiv_apply lanAdj
        (kRelativeRealizationAdj A (paracompactOpens A.toTop)) isoHom).symm.trans
        (kBaseChangeRealizationIso_homEquiv hB f q (openFσPreimageOp_eq f) F)
    exact (congrArg (lanAdj.homEquiv F _)
      (h1.trans (congrArg (· ≫ kPullPost) h2))).trans
      (h3.trans (congrArg (· ≫ ((Functor.whiskeringLeft _ _ _).obj q).map kPullPost) h4))
  change lanAdj.homEquiv F (relativeSingularBasisPresheaf (paracompactOpens A.toTop) W)
      (RelativeRealization.homEquiv ((pullbackPresheaf p).obj F) W
        ((eAinv ≫ (kOverToTopOver A).map isoHom) ≫ kPull)) = _
  refine hL.trans ?_
  apply NatTrans.ext; funext U; rcases U with ⟨U⟩
  apply NatTrans.ext; funext n; rcases n with ⟨n⟩
  apply ConcreteCategory.hom_ext; intro a
  apply Subtype.ext; ext ⟨x, t⟩
  apply Subtype.ext; apply Prod.ext
  · -- First coordinate (`|F|_B`): evaluate LHS via `explicitPiAdj_unit_fn_in`, RHS via `baseChangeComparison_ι_lanUnit`.
    let s₀ : RelativeSingularSimplex ((kOverToTopOver B).obj R_B) U.1 n :=
      (((RelativeRealization.homEquiv F ((kOverToTopOver B).obj R_B) (𝟙 _)).app (op U)).app (op n)) a
    have hs₀ : s₀.val (⟨kMap f x.1, x.2⟩, t) =
        RelativeRealization.ι F U n a (⟨kMap f x.1, x.2⟩, t) :=
      RelativeRealization.homEquiv_apply F ((kOverToTopOver B).obj R_B) (𝟙 _) U n a
        (⟨kMap f x.1, x.2⟩, t)
    have h_adj2 :
        ((((kRelativeRealizationAdj B (paracompactOpens B.toTop)).unit.app F ≫
          (kRelativeSingular B (paracompactOpens B.toTop)).map ((explicitPiAdj hB f).unit.app R_B) ≫
          (kRelativeSingularPiIso hB f q (openFσPreimageOp_eq f)).hom.app
            ((closedBaseChange hB f).obj R_B)).app (op U)).app (op n) a).val (x, t) =
        ⟨((x.1, RelativeRealization.ι F U n a (⟨kMap f x.1, x.2⟩, t)) :
          A × RelativeRealization.Space F), rfl⟩ := by
      let s₁ := (relativeSingularPostcomp
        ((kOverToTopOver B).map ((explicitPiAdj hB f).unit.app R_B)) U.1).app (op n) s₀
      have hval :
          ((((kRelativeRealizationAdj B (paracompactOpens B.toTop)).unit.app F ≫
            (kRelativeSingular B (paracompactOpens B.toTop)).map ((explicitPiAdj hB f).unit.app R_B) ≫
            (kRelativeSingularPiIso hB f q (openFσPreimageOp_eq f)).hom.app
              ((closedBaseChange hB f).obj R_B)).app (op U)).app (op n) a).val (x, t) =
          ((kRelativeSingularPiObjIso hB f ((closedBaseChange hB f).obj R_B) U.1).hom.app (op n) s₁).val
            (x, t) := rfl
      rw [hval]
      apply ClosedPartial.incl_injective
      let g₁ := (kOpenSimplexOverHomEquiv B U.1 n ((piFunctor hB f).obj ((closedBaseChange hB f).obj R_B))) s₁
      let p₀ : closedPB hB f (kOpenSimplexOver B U.1 n).hom :=
        ⟨((x.1, (⟨kMap f x.1, x.2⟩, t)) : A × (kOpenSimplexOver B U.1 n).left), rfl⟩
      refine (incl_untranspose g₁ p₀).trans ?_
      change toCM (kMap (piFn hB f ((closedBaseChange hB f).obj R_B))
          (kMap ((explicitPiAdj hB f).unit.app R_B).left (s₀.val (⟨kMap f x.1, x.2⟩, t)))) x.1 = _
      rw [explicitPiAdj_unit_fn_in R_B (s₀.val (⟨kMap f x.1, x.2⟩, t)) x.1
        (s₀.property (⟨kMap f x.1, x.2⟩, t)).symm]
      exact congrArg ClosedPartial.incl (Subtype.ext (Prod.ext rfl hs₀))
    have hLHS :
        ((((((kRelativeRealizationAdj B (paracompactOpens B.toTop)).unit.app F ≫
          (kRelativeSingular B (paracompactOpens B.toTop)).map ((explicitPiAdj hB f).unit.app R_B) ≫
          (kRelativeSingularPiIso hB f q (openFσPreimageOp_eq f)).hom.app
            ((closedBaseChange hB f).obj R_B)) ≫
          ((Functor.whiskeringLeft _ _ _).obj q).map kPullPost).app (op U)).app (op n) a).val (x, t)).1.1 =
        RelativeRealization.ι F U n a (⟨kMap f x.1, x.2⟩, t) := by
      change (kPull.left (((((kRelativeRealizationAdj B (paracompactOpens B.toTop)).unit.app F ≫
          (kRelativeSingular B (paracompactOpens B.toTop)).map ((explicitPiAdj hB f).unit.app R_B) ≫
          (kRelativeSingularPiIso hB f q (openFσPreimageOp_eq f)).hom.app
            ((closedBaseChange hB f).obj R_B)).app (op U)).app (op n) a).val (x, t))).1.1 = _
      rw [h_adj2]
      rfl
    have hRHS :
        (((lanAdj.homEquiv F _
          (RelativeRealization.homEquiv ((pullbackPresheaf p).obj F) W
            (baseChangeComparison p F))).app (op U)).app (op n) a |>.val (x, t)).1.1 =
        RelativeRealization.ι F U n a (⟨kMap f x.1, x.2⟩, t) := by
      let α : (pullbackPresheaf p).obj F ⟶
          relativeSingularBasisPresheaf (paracompactOpens A.toTop) W :=
        RelativeRealization.homEquiv ((pullbackPresheaf p).obj F) W (baseChangeComparison p F)
      have hunit : lanAdj.homEquiv F (relativeSingularBasisPresheaf (paracompactOpens A.toTop) W) α =
          lanAdj.unit.app F ≫ ((Functor.whiskeringLeft _ _ _).obj q).map α :=
        lanAdj.homEquiv_unit F (relativeSingularBasisPresheaf (paracompactOpens A.toTop) W) α
      have h1 : (((lanAdj.unit.app F ≫
          ((Functor.whiskeringLeft _ _ _).obj q).map α).app (op U)).app (op n) a).val (x, t) =
          (baseChangeComparison p F).left
            (RelativeRealization.ι ((pullbackPresheaf p).obj F) (openFσPreimage p U) n
              ((((openFσPreimageOp p).lanUnit.app F).app (op U)).app (op n) a) (x, t)) :=
        RelativeRealization.homEquiv_apply ((pullbackPresheaf p).obj F) W
          (baseChangeComparison p F) (openFσPreimage p U) n
          ((((openFσPreimageOp p).lanUnit.app F).app (op U)).app (op n) a) (x, t)
      have h0 := congrArg
        (fun τ : F ⟶ ((Functor.whiskeringLeft _ _ _).obj q).obj
            (relativeSingularBasisPresheaf (paracompactOpens A.toTop) W) ↦
          (((τ.app (op U)).app (op n) a).val (x, t)).1.1)
        hunit
      exact h0.trans ((congrArg (fun v ↦ v.1.1) h1).trans
        (baseChangeComparison_ι_lanUnit p F U n a x t))
    exact hLHS.trans hRHS.symm
  · -- Second coordinate (`A`): both are `RelativeSingularSimplex` over `W`, whose `.hom` is `.1.2`.
    let sL : RelativeSingularSimplex W (openFσPreimage p U).1 n :=
      ((((((kRelativeRealizationAdj B (paracompactOpens B.toTop)).unit.app F ≫
          (kRelativeSingular B (paracompactOpens B.toTop)).map ((explicitPiAdj hB f).unit.app R_B) ≫
          (kRelativeSingularPiIso hB f q (openFσPreimageOp_eq f)).hom.app
            ((closedBaseChange hB f).obj R_B)) ≫
          ((Functor.whiskeringLeft _ _ _).obj q).map kPullPost).app (op U)).app (op n)) a)
    let sR : RelativeSingularSimplex W (openFσPreimage p U).1 n :=
      (((lanAdj.homEquiv F (relativeSingularBasisPresheaf (paracompactOpens A.toTop) W)
          (RelativeRealization.homEquiv ((pullbackPresheaf p).obj F) W
            (baseChangeComparison p F))).app (op U)).app (op n)) a
    exact (sL.property (x, t)).trans (sR.property (x, t)).symm

include hB in
/-- **HTT Remark 7.1.5.4 (simplicial isomorphism on relative singular presheaves).**
For any morphism `f : A ⟶ B` of k-spaces with `B` weakly Hausdorff and *any* simplicial presheaf
`F : (paracompactOpens B)ᵒᵖ ⥤ SSet.{u}` (without projective cofibrancy or paracompactness),
`BaseChangeRealization.baseChangeComparison f F : |q^* F|_A ⟶ |F|_B ×_B A` induces an *isomorphism*
on `relativeSingularSet _ U` for every open `U ⊆ A`. -/
theorem isIso_relativeSingularPostcomp_baseChangeComparison_of_compactlyGenerated
    (F : (paracompactOpens B.toTop)ᵒᵖ ⥤ SSet.{u}) (U : Opens A.toTop) :
    IsIso (relativeSingularPostcomp (baseChangeComparison (TopCat.ofHom (kMap f)) F) U) := by
  let p : A.toTop ⟶ B.toTop := TopCat.ofHom (kMap f)
  rw [← kBaseChangeRealizationIso_comp_kPullbackToTopPullback_eq hB f F,
    relativeSingularPostcomp_comp, relativeSingularPostcomp_comp, relativeSingularPostcomp_comp]
  have isIso_of_overIso : ∀ {P Q : Over A.toTop} (e : P ≅ Q),
      IsIso (relativeSingularPostcomp e.hom U) := fun e ↦
    ⟨relativeSingularPostcomp e.inv U, by
      rw [← relativeSingularPostcomp_comp, e.hom_inv_id]
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext z; rfl, by
      rw [← relativeSingularPostcomp_comp, e.inv_hom_id]
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext z; rfl⟩
  have h0 : IsIso (relativeSingularPostcomp
      ((kRelativeRealizationForgetIso A (paracompactOpens A.toTop)).inv.app
        ((pullbackPresheaf p).obj F)) U) :=
    isIso_of_overIso ((kRelativeRealizationForgetIso A (paracompactOpens A.toTop)).symm.app
      ((pullbackPresheaf p).obj F))
  have h1 : IsIso (relativeSingularPostcomp
      ((kOverToTopOver A).map
        ((kBaseChangeRealizationIso hB f (openFσPreimageOp p) (openFσPreimageOp_eq f)).hom.app F)) U) :=
    isIso_of_overIso ((kOverToTopOver A).mapIso
      ((kBaseChangeRealizationIso hB f (openFσPreimageOp p) (openFσPreimageOp_eq f)).app F))
  have h2 : IsIso (relativeSingularPostcomp
      (kPullbackToTopPullback hB f ((kRelativeRealization B (paracompactOpens B.toTop)).obj F)) U) :=
    kPullbackToTopPullback_isIso_relativeSingularPostcomp hB f
      ((kRelativeRealization B (paracompactOpens B.toTop)).obj F) U
  have h3 : IsIso (relativeSingularPostcomp
      ((pullbackOver p).map ((kRelativeRealizationForgetIso B (paracompactOpens B.toTop)).hom.app F)) U) :=
    isIso_of_overIso ((pullbackOver p).mapIso
      ((kRelativeRealizationForgetIso B (paracompactOpens B.toTop)).app F))
  have h23 : IsIso (relativeSingularPostcomp
      (kPullbackToTopPullback hB f ((kRelativeRealization B (paracompactOpens B.toTop)).obj F)) U ≫
      relativeSingularPostcomp
        ((pullbackOver p).map ((kRelativeRealizationForgetIso B (paracompactOpens B.toTop)).hom.app F)) U) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3
  have h123 : IsIso (relativeSingularPostcomp
      ((kOverToTopOver A).map
        ((kBaseChangeRealizationIso hB f (openFσPreimageOp p) (openFσPreimageOp_eq f)).hom.app F)) U ≫
      (relativeSingularPostcomp
        (kPullbackToTopPullback hB f ((kRelativeRealization B (paracompactOpens B.toTop)).obj F)) U ≫
        relativeSingularPostcomp
          ((pullbackOver p).map ((kRelativeRealizationForgetIso B (paracompactOpens B.toTop)).hom.app F)) U)) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h23
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h0 h123

include hB in
/-- **HTT Remark 7.1.5.4 (Proposition 7.1.5.1 in the compactly generated case).**
For any morphism `f : A ⟶ B` of k-spaces with `B` weakly Hausdorff and *any* simplicial presheaf
`F : (paracompactOpens B)ᵒᵖ ⥤ SSet.{u}`, `BaseChangeRealization.baseChangeComparison f F` is a
weak equivalence in `spacesOverBaseModelCategory A (paracompactOpens A)` — without assuming
projective cofibrancy of `F` or paracompactness of `A` or `B`. -/
theorem isWeakEquivalence_baseChangeComparison_of_compactlyGenerated
    (F : (paracompactOpens B.toTop)ᵒᵖ ⥤ SSet.{u}) :
    letI := spacesOverBaseModelCategory A.toTop (paracompactOpens A.toTop)
    HomotopicalAlgebra.WeakEquivalence (baseChangeComparison (TopCat.ofHom (kMap f)) F) := by
  let _ := spacesOverBaseModelCategory A.toTop (paracompactOpens A.toTop)
  rw [HomotopicalAlgebra.weakEquivalence_iff, spacesOverBaseModelCategory_weakEquivalences]
  intro U
  have := isIso_relativeSingularPostcomp_baseChangeComparison_of_compactlyGenerated hB f F U.1
  exact simplicialGeometricWeakEquivalences.of_isIso _

end BaseChange

/-! ### Section 6: Specialization to `B = *` and the mapping space `Map_Top(A, |K|)` -/

/-- The one-point k-space `*` in `CompactlyGenerated.{u, u}`. -/
def kPoint : CompactlyGenerated.{u, u} := CompactlyGenerated.of PUnit.{u + 1}

theorem isWeakHausdorff_kPoint : IsWeakHausdorff (kPoint.{u}) :=
  isWeakHausdorff_of_t2 PUnit.{u + 1}

/-- The unique map `A ⟶ *` in `CompactlyGenerated.{u, u}`. -/
def kToPoint (A : CompactlyGenerated.{u, u}) : A ⟶ kPoint.{u} :=
  kHom (ContinuousMap.const A PUnit.unit)

/-- Curried simplex map `kStdSimplex n ⟶ kFunction A (kToTop K)` for a global section of
`A × |K| → A`. -/
def globalSectionToFuncSimplex (A : CompactlyGenerated.{u, u}) (K : SSet.{u})
    (n : SimplexCategory)
    (s : RelativeSingularSimplex
      (Over.mk (TopCat.ofHom (ContinuousMap.fst : C(A.toTop × SSet.toTop.obj K, A.toTop)))) ⊤ n) :
    kStdSimplex.{u} n ⟶ kFunction A (kToTop K) :=
  let c : C(A × kStdSimplex.{u} n, kToTop K) :=
    ⟨fun q ↦ (s.val (⟨q.1, trivial⟩, q.2.down)).2,
      continuous_snd.comp (s.val.continuous.comp
        ((continuous_fst.subtype_mk _).prodMk (continuous_uliftDown.comp continuous_snd)))⟩
  kCurry (X := A) (Z := kStdSimplex.{u} n) (Y := kToTop K)
    (kHom (X := kProd A (kStdSimplex.{u} n)) (Y := kToTop K)
      (c.comp (kVal (A × kStdSimplex.{u} n))))

/-- For a k-space `A` and simplicial set `K`, the global sections `Sing_A(A × |K|)(⊤)` are
isomorphic to the singular complex of the k-function space `[A, |K|]ₖ`, whose `n`-simplices are
continuous maps `A × |Δⁿ| → |K|`. -/
def globalSectionsProdRealizationIso (A : CompactlyGenerated.{u, u}) (K : SSet.{u}) :
    relativeSingularSet
      (Over.mk (TopCat.ofHom (ContinuousMap.fst : C(A.toTop × SSet.toTop.obj K, A.toTop)))) ⊤ ≅
    TopCat.toSSet.obj (kFunction A (kToTop K)).toTop where
  hom :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        ((kFunction A (kToTop K)).toTop.toSSetObjEquiv n).symm
          ⟨fun t ↦ kMap (globalSectionToFuncSimplex A K n.unop s) (ULift.up t),
            (kMap (globalSectionToFuncSimplex A K n.unop s)).continuous.comp continuous_uliftUp⟩
      naturality := fun {m n} k ↦ by
        rcases m with ⟨m⟩; rcases n with ⟨n⟩
        apply ConcreteCategory.hom_ext; intro s
        apply ((kFunction A (kToTop K)).toTop.toSSetObjEquiv (op n)).injective
        change ((kFunction A (kToTop K)).toTop.toSSetObjEquiv (op n))
            (((kFunction A (kToTop K)).toTop.toSSetObjEquiv (op n)).symm _) =
          ((kFunction A (kToTop K)).toTop.toSSetObjEquiv (op n))
            ((TopCat.toSSet.obj (kFunction A (kToTop K)).toTop).map k
              (((kFunction A (kToTop K)).toTop.toSSetObjEquiv (op m)).symm _))
        rw [Equiv.apply_symm_apply]
        ext t
        let f₀ : C(StdSimplex ℝ (Fin (m.len + 1)), (kFunction A (kToTop K)).toTop) :=
          ⟨fun r ↦ kMap (globalSectionToFuncSimplex A K m s) (ULift.up r),
            (kMap (globalSectionToFuncSimplex A K m s)).continuous.comp continuous_uliftUp⟩
        have h := TopCat.toSSetObjEquiv_naturality_apply (X := (kFunction A (kToTop K)).toTop) k.unop
          (((kFunction A (kToTop K)).toTop.toSSetObjEquiv (op m)).symm f₀) t
        have h2 : (((kFunction A (kToTop K)).toTop.toSSetObjEquiv (op n))
            ((TopCat.toSSet.obj (kFunction A (kToTop K)).toTop).map k
              (((kFunction A (kToTop K)).toTop.toSSetObjEquiv (op m)).symm f₀))) t =
            kMap (globalSectionToFuncSimplex A K m s) (ULift.up (t.map k.unop.toOrderHom)) := by
          refine h.trans ?_
          rw [Equiv.apply_symm_apply]
          rfl
        refine Eq.trans ?_ h2.symm
        apply toCM_ext; intro a; rfl }
  inv :=
    { app := fun n ↦ TypeCat.ofHom fun g ↦
        ⟨⟨fun z ↦ (z.1.1, toCM (((kFunction A (kToTop K)).toTop.toSSetObjEquiv n g) z.2) z.1.1), by
            let h : kStdSimplex.{u} n.unop ⟶ kFunction A (kToTop K) :=
              kHom ⟨fun t : kStdSimplex.{u} n.unop ↦
                ((kFunction A (kToTop K)).toTop.toSSetObjEquiv n g) t.down,
                ((kFunction A (kToTop K)).toTop.toSSetObjEquiv n g).continuous.comp
                  continuous_uliftDown⟩
            have h2 : Continuous[(kProd A (kStdSimplex.{u} n.unop)).toTop.str, inferInstance]
                (kMap (kUncurry h)) := (kMap (kUncurry h)).continuous
            have : UCompactlyGeneratedSpace.{u} ↥(⊤ : Opens A.toTop) :=
              openSubtypeK (⊤ : Opens A.toTop).isOpen
            have : UCompactlyGeneratedSpace.{u}
                (↥(⊤ : Opens A.toTop) × StdSimplex ℝ (Fin (n.unop.len + 1))) :=
              uCompactlyGeneratedSpace_prod_stdSimplex n.unop
            have hp : Continuous[inferInstance, (kProd A (kStdSimplex.{u} n.unop)).toTop.str]
                (fun z : ↥(⊤ : Opens A.toTop) × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
                  ((z.1.1, ULift.up z.2) : A × kStdSimplex.{u} n.unop)) :=
              continuous_into_compactGeneration (W := ↥(⊤ : Opens A.toTop) × StdSimplex ℝ (Fin (n.unop.len + 1)))
                (Z := A × kStdSimplex.{u} n.unop)
                ⟨fun z ↦ (z.1.1, ULift.up z.2),
                  (continuous_subtype_val.comp continuous_fst).prodMk
                    (continuous_uliftUp.comp continuous_snd)⟩
            exact (continuous_subtype_val.comp continuous_fst).prodMk (h2.comp hp)⟩,
          fun _ ↦ rfl⟩
      naturality := fun {m n} k ↦ by
        rcases m with ⟨m⟩; rcases n with ⟨n⟩
        apply ConcreteCategory.hom_ext; intro g
        apply Subtype.ext; ext ⟨a, t⟩
        refine Prod.ext rfl ?_
        have h := TopCat.toSSetObjEquiv_naturality_apply (X := (kFunction A (kToTop K)).toTop)
          k.unop g t
        exact congrArg (fun u ↦ toCM u a.1) h }
  hom_inv_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
    apply Subtype.ext; ext ⟨a, t⟩
    change (a.1, toCM ((((kFunction A (kToTop K)).toTop.toSSetObjEquiv n)
      (((kFunction A (kToTop K)).toTop.toSSetObjEquiv n).symm _)) t) a.1) = s.val (a, t)
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (s.property (a, t)).symm rfl
  inv_hom_id := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro g
    apply ((kFunction A (kToTop K)).toTop.toSSetObjEquiv n).injective
    change ((kFunction A (kToTop K)).toTop.toSSetObjEquiv n)
      (((kFunction A (kToTop K)).toTop.toSSetObjEquiv n).symm _) =
      ((kFunction A (kToTop K)).toTop.toSSetObjEquiv n) g
    rw [Equiv.apply_symm_apply]
    ext t
    apply toCM_ext; intro a; rfl

/-! ### Section 7: Scope boundary — the Arens–Fort space is paracompact Hausdorff, not k-space -/

/-- The Arens–Fort space on `ℕ × ℕ`: every point other than `(0, 0)` is isolated, and a subset
containing `(0, 0)` is open iff for all but finitely many columns `m`, it contains all but finitely
many points `(m, n)`. -/
def ArensFort : Type := ℕ × ℕ

namespace ArensFort

/-- A subset of `ℕ × ℕ` is cofinite in all but finitely many columns. -/
def IsArensFortNbhd (s : Set (ℕ × ℕ)) : Prop :=
  Set.Finite (Set.ofPred fun m : ℕ ↦ Set.Infinite (Set.ofPred fun n : ℕ ↦ (m, n) ∉ s))

theorem isArensFortNbhd_univ : IsArensFortNbhd Set.univ :=
  Set.finite_empty.subset fun _ hm ↦ hm (Set.finite_empty.subset fun _ hn ↦ hn (Set.mem_univ _))

theorem isArensFortNbhd_inter {s t : Set (ℕ × ℕ)}
    (hs : IsArensFortNbhd s) (ht : IsArensFortNbhd t) : IsArensFortNbhd (s ∩ t) := by
  refine (hs.union ht).subset ?_
  intro m hm
  by_contra h
  rw [Set.mem_union, not_or] at h
  have h1 : Set.Finite (Set.ofPred fun n : ℕ ↦ (m, n) ∉ s) := Set.not_infinite.mp h.1
  have h2 : Set.Finite (Set.ofPred fun n : ℕ ↦ (m, n) ∉ t) := Set.not_infinite.mp h.2
  have hsub : (Set.ofPred fun n : ℕ ↦ (m, n) ∉ s ∩ t) ⊆
      (Set.ofPred fun n : ℕ ↦ (m, n) ∉ s) ∪ (Set.ofPred fun n : ℕ ↦ (m, n) ∉ t) := by
    intro n hn
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    exact hn ⟨not_not.mp hc.1, not_not.mp hc.2⟩
  exact hm ((h1.union h2).subset hsub)

theorem isArensFortNbhd_mono {s t : Set (ℕ × ℕ)} (hst : s ⊆ t) (hs : IsArensFortNbhd s) :
    IsArensFortNbhd t :=
  hs.subset fun _ hm hfin ↦ hm (hfin.subset fun _ hn hts ↦ hn (hst hts))

instance : TopologicalSpace ArensFort where
  IsOpen s := (0, 0) ∈ s → IsArensFortNbhd s
  isOpen_univ _ := isArensFortNbhd_univ
  isOpen_inter _ _ hs ht h0 := isArensFortNbhd_inter (hs h0.1) (ht h0.2)
  isOpen_sUnion S hS h0 := by
    obtain ⟨t, htS, h0t⟩ := h0
    exact isArensFortNbhd_mono (Set.subset_sUnion_of_mem htS) (hS t htS h0t)

/-- Every singleton other than `{(0, 0)}` is open in `ArensFort`. -/
theorem isOpen_singleton_of_ne {x : ArensFort} (hx : x ≠ (0, 0)) : IsOpen ({x} : Set ArensFort) :=
  fun h0 ↦ (hx h0.symm).elim

/-- Every singleton other than `{(0, 0)}` is closed in `ArensFort`. -/
theorem isClosed_singleton_of_ne {x : ArensFort} (_hx : x ≠ (0, 0)) : IsClosed ({x} : Set ArensFort) := by
  rw [← isOpen_compl_iff]
  intro _
  refine (Set.finite_singleton x.1).subset ?_
  intro m hm
  by_contra hne
  apply hm
  refine Set.finite_empty.subset ?_
  intro n hn
  have hEq : (m, n) = x := Set.mem_singleton_iff.mp (not_not.mp hn)
  exact hne (congrArg Prod.fst hEq)

theorem isClosed_singleton_zero : IsClosed ({((0, 0) : ArensFort)} : Set ArensFort) := by
  rw [← isOpen_compl_iff]
  intro h0
  exact (h0 rfl).elim

/-- The Arens–Fort space is Hausdorff (`T2Space`). -/
instance : T2Space ArensFort where
  t2 x y hxy := by
    by_cases hx : x = (0, 0)
    · subst hx
      exact ⟨{y}ᶜ, {y}, (isClosed_singleton_of_ne hxy.symm).isOpen_compl,
        isOpen_singleton_of_ne hxy.symm, hxy, rfl, disjoint_compl_left⟩
    · exact ⟨{x}, {x}ᶜ, isOpen_singleton_of_ne hx,
        (isClosed_singleton_of_ne hx).isOpen_compl, rfl, hxy.symm, disjoint_compl_right⟩

/-- Every open cover of `ArensFort` admits a locally finite open refinement (in fact a
pairwise-disjoint clopen refinement), so `ArensFort` is paracompact. -/
instance : ParacompactSpace ArensFort where
  locallyFinite_refinement α s hs hcov := by
    classical
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ ((0, 0) : ArensFort))
    have hch : ∀ x : ArensFort, ∃ a : α, x ∈ s a :=
      fun x ↦ Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    let choice : ArensFort → α := fun x ↦ (hch x).choose
    let u : α → Set ArensFort := fun a ↦
      if a = i₀ then s i₀ else Set.ofPred fun x : ArensFort ↦ x ∉ s i₀ ∧ choice x = a
    refine ⟨α, u, ?_, ?_, ?_, ?_⟩
    · intro a
      dsimp only [u]
      split_ifs with h
      · exact hs i₀
      · intro h0
        exact (h0.1 hi₀).elim
    · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
      by_cases hx : x ∈ s i₀
      · exact ⟨i₀, by simp [u, hx]⟩
      · refine ⟨choice x, ?_⟩
        dsimp only [u]
        split_ifs with h
        · exact (hx (h ▸ (hch x).choose_spec)).elim
        · exact ⟨hx, rfl⟩
    · intro x
      by_cases hx : x ∈ s i₀
      · refine ⟨s i₀, (hs i₀).mem_nhds hx, (Set.finite_singleton i₀).subset ?_⟩
        intro a ha
        obtain ⟨y, hyu, hys⟩ := ha
        by_contra hne
        have hne' : a ≠ i₀ := fun h ↦ hne (Set.mem_singleton_iff.mpr h)
        have hyu' : y ∈ u a := hyu
        simp only [u, hne', ↓reduceIte] at hyu'
        exact hyu'.1 hys
      · refine ⟨{x}, (isOpen_singleton_of_ne (fun (h : x = (0, 0)) ↦ hx (h.symm ▸ hi₀))).mem_nhds rfl,
          (Set.finite_singleton (choice x)).subset ?_⟩
        intro a ha
        obtain ⟨y, hyu, hyx⟩ := ha
        rw [Set.mem_singleton_iff] at hyx
        subst hyx
        have hyu' : y ∈ u a := hyu
        by_cases h : a = i₀
        · subst h; simp only [u, ↓reduceIte] at hyu'; exact (hx hyu').elim
        · simp only [u, h, ↓reduceIte] at hyu'
          exact hyu'.2.symm
    · intro a
      refine ⟨a, fun x hx ↦ ?_⟩
      dsimp only [u] at hx
      split_ifs at hx with h
      · exact h ▸ hx
      · exact hx.2 ▸ (hch x).choose_spec

/-- Every compact subset of `ArensFort` is finite. -/
theorem finite_of_isCompact {K : Set ArensFort} (hK : IsCompact K) : K.Finite := by
  classical
  by_contra hinf
  have hinfK : K.Infinite := hinf
  have hinf' : (K \ {((0, 0) : ArensFort)}).Infinite := hinfK.sdiff (Set.finite_singleton _)
  have hD : ∃ D : Set ArensFort, D ⊆ K ∧ D.Infinite ∧ IsClosed D ∧ (0, 0) ∉ D := by
    by_cases hcol : ∃ m : ℕ, Set.Infinite (Set.ofPred fun n : ℕ ↦ (m, n) ∈ K \ {((0, 0) : ArensFort)})
    · obtain ⟨m, hm⟩ := hcol
      let D : Set ArensFort := Set.ofPred fun x : ArensFort ↦ x ∈ K \ {((0, 0) : ArensFort)} ∧ x.1 = m
      refine ⟨D, fun x hx ↦ hx.1.1, ?_, ?_, fun h ↦ h.1.2 rfl⟩
      · refine (hm.image (f := fun n : ℕ ↦ ((m, n) : ArensFort))
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)).mono ?_
        rintro _ ⟨n, hn, rfl⟩
        exact ⟨hn, rfl⟩
      · rw [← isOpen_compl_iff]
        intro _
        refine (Set.finite_singleton m).subset ?_
        intro k hk
        by_contra hkm
        apply hk
        refine Set.finite_empty.subset ?_
        intro n hn
        have hmem : ((k, n) : ArensFort) ∈ D := not_not.mp hn
        exact hkm hmem.2
    · push Not at hcol
      let cols : Set ℕ := Set.ofPred fun m : ℕ ↦ ∃ n : ℕ, (m, n) ∈ K \ {((0, 0) : ArensFort)}
      have hcols : cols.Infinite := by
        intro hfin
        apply hinf'
        have hsub : K \ {((0, 0) : ArensFort)} ⊆
            ⋃ m ∈ cols, (fun n : ℕ ↦ ((m, n) : ArensFort)) ''
              (Set.ofPred fun n : ℕ ↦ (m, n) ∈ K \ {((0, 0) : ArensFort)}) := by
          intro x hx
          exact Set.mem_biUnion ⟨x.2, hx⟩ ⟨x.2, hx, rfl⟩
        exact (hfin.biUnion fun m _ ↦ (hcol m).image _).subset hsub
      let D : Set ArensFort :=
        Set.ofPred fun x : ArensFort ↦ ∃ (m : ℕ) (hm : m ∈ cols), x = (m, hm.choose)
      refine ⟨D, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨m, hm, rfl⟩
        exact hm.choose_spec.1
      · refine (hcols.image (f := fun m : ℕ ↦
          if hm : m ∈ cols then ((m, hm.choose) : ArensFort) else (0, 0)) ?_).mono ?_
        · intro m₁ hm₁ m₂ hm₂ heq
          simp only [hm₁, hm₂, ↓reduceDIte] at heq
          exact (Prod.mk.inj heq).1
        · rintro _ ⟨m, hm, rfl⟩
          simp only [hm, ↓reduceDIte]
          exact ⟨m, hm, rfl⟩
      · rw [← isOpen_compl_iff]
        intro _
        refine Set.finite_empty.subset ?_
        intro m hm
        apply hm
        refine (Set.finite_singleton (if h : m ∈ cols then h.choose else 0)).subset ?_
        intro n hn
        have hmem : ((m, n) : ArensFort) ∈ D := not_not.mp hn
        obtain ⟨m', hm', heq⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        simp [hm']
      · rintro ⟨m, hm, heq⟩
        exact hm.choose_spec.2 heq.symm
  obtain ⟨D, hDK, hDinf, hDclosed, hD0⟩ := hD
  have hDcpt : IsCompact D := hK.of_isClosed_subset hDclosed hDK
  obtain ⟨F, hF⟩ := hDcpt.elim_finite_subcover (fun x : D ↦ ({x.1} : Set ArensFort))
    (fun x ↦ isOpen_singleton_of_ne (fun h ↦ hD0 (h ▸ x.2)))
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩)
  exact hDinf ((F.finite_toSet.image Subtype.val).subset fun x hx ↦ by
    obtain ⟨y, hyF, hyx⟩ := Set.mem_iUnion₂.mp (hF hx)
    rw [Set.mem_singleton_iff] at hyx
    exact ⟨y, hyF, hyx.symm⟩)

/-- `ArensFort` is not compactly generated: every compact Hausdorff test map has finite image,
so `{(0, 0)}` has open preimage under every compact Hausdorff test map, yet `{(0, 0)}` is not
open in `ArensFort`. -/
theorem not_uCompactlyGeneratedSpace : ¬ UCompactlyGeneratedSpace.{0} ArensFort := by
  intro hCG
  have hopen : IsOpen ({((0, 0) : ArensFort)} : Set ArensFort) := by
    apply UCompactlyGeneratedSpace.isOpen
    intro L g
    have hfin : (Set.range g).Finite := finite_of_isCompact (isCompact_range g.continuous)
    have heq : g ⁻¹' {((0, 0) : ArensFort)} =
        (⋃ y ∈ Set.range g \ {((0, 0) : ArensFort)}, g ⁻¹' {y})ᶜ := by
      ext l
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_sdiff, not_exists]
      constructor
      · intro h y hy hgy
        exact hy.2 (hgy.symm.trans h)
      · intro h
        by_contra hne
        exact h (g l) ⟨⟨l, rfl⟩, hne⟩ rfl
    rw [heq]
    refine (Set.Finite.isClosed_biUnion hfin.sdiff fun y hy ↦ ?_).isOpen_compl
    exact (isClosed_singleton_of_ne hy.2).preimage g.continuous
  have hnbhd : IsArensFortNbhd ({((0, 0) : ArensFort)} : Set (ℕ × ℕ)) := hopen rfl
  have hall : ∀ m : ℕ,
      Set.Infinite (Set.ofPred fun n : ℕ ↦ (m, n) ∉ ({((0, 0) : ArensFort)} : Set (ℕ × ℕ))) := by
    intro m
    refine (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono ?_
    intro n hn hmem
    exact hn.2 (Prod.mk.inj hmem).2
  have huniv :
      (Set.ofPred fun m : ℕ ↦ Set.Infinite (Set.ofPred fun n : ℕ ↦
        (m, n) ∉ ({((0, 0) : ArensFort)} : Set (ℕ × ℕ)))) = Set.univ :=
    Set.eq_univ_of_forall hall
  rw [IsArensFortNbhd, huniv] at hnbhd
  exact Set.infinite_univ hnbhd

end ArensFort

/-- **HTT Remark 7.1.5.4 (scope limitation witness).** There exists a paracompact Hausdorff space
that is not compactly generated, showing that the k-space approach covers strictly fewer spaces
than general paracompact Hausdorff spaces. -/
theorem exists_paracompact_t2_not_uCompactlyGeneratedSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      ParacompactSpace X ∧ T2Space X ∧ ¬ UCompactlyGeneratedSpace.{0} X :=
  ⟨ArensFort, inferInstance, inferInstance, inferInstance, ArensFort.not_uCompactlyGeneratedSpace⟩

end

end HigherToposTheory.KSpaceRelativeRealization
