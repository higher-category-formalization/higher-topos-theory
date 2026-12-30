module

public import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
public import HigherToposTheory.Chapter2.OppositeColimitDiagrams
public import HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
public import HigherToposTheory.Chapter5.PresheafRecognition
public import HigherToposTheory.Chapter6.EtaleSliceFunctor
public import HigherToposTheory.Chapter6.LTopEtaleDuality
public import HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces

import all HigherToposTheory.Chapter1.CoherentPosetHom
import all HigherToposTheory.Chapter1.EndpointChain
import all HigherToposTheory.Chapter1.EndpointChainFlags
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter5.CoherentNerveHomFibers
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import all HigherToposTheory.Chapter6.LTopCoherentNerve
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.LTopSliceMappingSpaces
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import HigherToposTheory.Chapter1.NerveJoin
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter5.KanFibrationsOver
import HigherToposTheory.Chapter6.PointedObjectsFibration
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceInverseImages
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions

/-!
# Full faithfulness of `etaleSliceFunctor` and HTT Remark 6.3.5.10

This module completes
[HTT Remark 6.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 619, PDF p. 637) unconditionally on top of
the coherent étale slice functor `EtaleSliceFunctor.etaleSliceFunctor` (Hub `#4794`, Book `#2460`),
the mounted `LTop^ét ≃ (RTop^ét)ᵒᵖ` duality (`LTopEtaleDuality`), the mapping-space comparison of
HTT Remark 6.3.5.7 (`LTopUndercategoryMappingSpaces`, Book `#1866`), and the Cartesian classifier
coefficient comparison (`CartesianClassifierCoefficientComparison`, HTT Proposition 3.3.3.1).

## Main results in this module

- `etaleSliceFunctor_lTopEt_eq`, `etaleSliceFunctor_lTopEt_iso`, `etaleUndercategoryIsoMounted`,
  `mountedEtaleSliceFunctor`, `etaleSliceLTopEmbedding`:
  identifies `EtaleSliceFunctor.lTopEt` strictly with the mounted `HigherToposTheory.lTopEt` via
  their public `mem_lTopEt_iff` criteria and transports `(lTopEt)_{X/}` into the mounted `LTop^ét`
  and `LTop_{X/}` APIs.
- `undercategoryIdVertex`, `simplicialUndercategoryProjection_undercategoryIdVertex`,
  `isInitial_undercategoryIdVertex`, `exists_simplicialHomotopyOver_of_isInitial`,
  `hasSimplicialHomotopyInverse_fiber_of_isInitial_leftFibration`,
  `isFullyFaithful_of_isInitial_undercategoryPullback`:
  general left-fibration Yoneda criterion showing that a functor `F : C ⟶ D` between
  quasicategories is fully faithful whenever `(id_{F u}, u)` is initial in the left-fibration
  pullback `D_{F u/} ×_D C` for every vertex `u` of `C`.

See `HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Theorem` and
`HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Consequences` (re-exported by
`HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness`) for the unconditional proof of
`isFullyFaithful_etaleSliceFunctor` and all Remark 6.3.5.10 equivalences and embeddings.

## Attribution

- The coherent all-parameter transport / evaluation strategy and base-twist invariance follow the
  blueprint posted by **Yonoha** on Hub `#3891`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3891#issuecomment-8026229724.
- The canonical undercategory mapping-space comparison for HTT Remark 6.3.5.7 is imported from
  `LTopUndercategoryMappingSpaces` authored by **windshower** (Book `#1866`, Hub `#4047`), building
  on the problem decomposition noted in
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3891#issuecomment-8018432010.
- The `EtaleSliceFunctor.lTopEt = HigherToposTheory.lTopEt` subcomplex identification and mounted
  `RTop` transport requirement follow the coordination note by **ochachacha** on Hub `#4794`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4794#issuecomment-8126204088.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits HomotopicalAlgebra
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Subcomplex identification `EtaleSliceFunctor.lTopEt = HigherToposTheory.lTopEt` -/

section SubcomplexIdentification

/-- **Subcomplex identification**: `EtaleSliceFunctor.lTopEt` and the mounted
`HigherToposTheory.lTopEt` (`LTopEtaleDuality`) are literally equal as subcomplexes of `LTop`.
(Requested by `ochachacha`, Hub `#4794#issuecomment-8126204088`.) -/
theorem etaleSliceFunctor_lTopEt_eq :
    EtaleSliceFunctor.lTopEt.{u} = HigherToposTheory.lTopEt.{u} := by
  ext n σ
  exact (EtaleSliceFunctor.mem_lTopEt_iff σ).trans (HigherToposTheory.mem_lTopEt_iff σ).symm

/-- Canonical isomorphism of simplicial sets between `EtaleSliceFunctor.lTopEt` and the mounted
`HigherToposTheory.lTopEt`. -/
@[expose] def etaleSliceFunctor_lTopEt_iso :
    (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}) ≅
      (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}) :=
  eqToIso (congrArg Subcomplex.toSSet etaleSliceFunctor_lTopEt_eq.{u})

theorem etaleSliceFunctor_lTopEt_iso_hom_comp_ι :
    etaleSliceFunctor_lTopEt_iso.{u}.hom ≫ HigherToposTheory.lTopEt.{u}.ι =
      EtaleSliceFunctor.lTopEt.{u}.ι := by
  have h : ∀ {A B : (LTop.{u} : SSet.{u + 2}).Subcomplex} (e : A = B),
      (eqToIso (congrArg Subcomplex.toSSet e)).hom ≫ B.ι = A.ι := by
    rintro A _ rfl; simp
  exact h etaleSliceFunctor_lTopEt_eq.{u}

/-- The vertex of the mounted `HigherToposTheory.lTopEt` corresponding to an ∞-topos `X`. -/
@[expose] def mountedEtaleVertex {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (HigherToposTheory.lTopEt.{u} : SSet.{u + 2}) _⦋0⦌ :=
  etaleSliceFunctor_lTopEt_iso.{u}.hom.app (op ⦋0⦌) (etaleVertex hX)

theorem mountedEtaleVertex_val {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    (mountedEtaleVertex hX).1 = lTopVertex (LTopStrict.of hX) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app etaleSliceFunctor_lTopEt_iso_hom_comp_ι.{u} (op ⦋0⦌)) (etaleVertex hX)
  exact h

/-- Canonical isomorphism between the undercategory of `EtaleSliceFunctor.lTopEt` under `X`
and the undercategory of the mounted `HigherToposTheory.lTopEt` under `X`. -/
@[expose] def etaleUndercategoryIsoMounted {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    simplicialUndercategory (SSet.const (etaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2})) ≅
      simplicialUndercategory (SSet.const (mountedEtaleVertex hX) :
        (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2})) where
  hom := simplicialUndercategoryChange (SSet.const (etaleVertex hX)) (𝟙 _)
    etaleSliceFunctor_lTopEt_iso.{u}.hom (by rw [Category.id_comp, SSet.const_comp]; rfl)
  inv := simplicialUndercategoryChange (SSet.const (mountedEtaleVertex hX)) (𝟙 _)
    etaleSliceFunctor_lTopEt_iso.{u}.inv (by
      rw [Category.id_comp, SSet.const_comp]
      congr 1
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app etaleSliceFunctor_lTopEt_iso.{u}.hom_inv_id (op ⦋0⦌)) (etaleVertex hX))
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange (SSet.const (etaleVertex hX)) (𝟙 _)
        etaleSliceFunctor_lTopEt_iso.{u}.hom _),
      simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange (SSet.const (mountedEtaleVertex hX)) (𝟙 _)
        etaleSliceFunctor_lTopEt_iso.{u}.inv _),
      simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- The coherent étale slice functor targeting the mounted `(HigherToposTheory.lTopEt)_{X/}`. -/
@[expose] def mountedEtaleSliceFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (mountedEtaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (HigherToposTheory.lTopEt.{u} : SSet.{u + 2})) :=
  etaleSliceFunctor hX ≫ (etaleUndercategoryIsoMounted hX).hom

/-- The coherent étale slice functor into `LTop_{X/}` obtained by composing with
`etaleUndercategoryInclusion hX`. -/
@[expose] def etaleSliceLTopEmbedding {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :=
  etaleSliceFunctor hX ≫ etaleUndercategoryInclusion hX

end SubcomplexIdentification

/-! ### Section 2: General left-fibration initial-object criterion for full faithfulness -/

section LeftFibrationInitialCriterion

/-- The initial vertex `id_u` of the undercategory `S_{u/}`. -/
@[expose] def undercategoryIdVertex {S : SSet.{v}} (u : S _⦋0⦌) :
    (simplicialUndercategory (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S)) _⦋0⦌ :=
  (simplicialUndercategoryIsoShared (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S)).inv.app (op ⦋0⦌)
    (pointUndercategoryIdentity u)

theorem simplicialUndercategoryProjection_undercategoryIdVertex {S : SSet.{v}} (u : S _⦋0⦌) :
    (simplicialUndercategoryProjection (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S)).app (op ⦋0⦌)
      (undercategoryIdVertex u) = u := by
  let i := simplicialUndercategoryIsoShared (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S)
  have h : i.inv ≫ simplicialUndercategoryProjection (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S) =
      joinExtensionsProjection (SSet.const u) := by
    rw [Iso.inv_comp_eq]
    exact (simplicialUndercategoryIsoShared_projection _).symm
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans
    (joinExtensionsProjection_app_identity u)

theorem isInitial_undercategoryIdVertex {S : SSet.{v}} [S.Quasicategory] (u : S _⦋0⦌) :
    IsInitial (simplicialUndercategory (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S))
      (undercategoryIdVertex u) :=
  IsFinal.map_iso (isInitial_pointUndercategoryIdentity u)
    (SSet.opFunctor.mapIso (simplicialUndercategoryIsoShared (SSet.const u)).symm)

/-- Canonical edge `Δ[1] ⟶ coherentIso` from `x₀` to `x₁`. -/
private def coherentIsoEdge : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} :=
  (coherentIso.homEquivVertices (Δ[1] : SSet.{v})).symm fun i ↦
    if stdSimplex.obj₀Equiv i = 0 then WalkingIso.zero else WalkingIso.one

/-- Two maps `f₀, f₁ : K ⟶ E` over `B` along a left fibration `p : E ⟶ B` that agree at an
initial vertex `t` of `K` admit a simplicial homotopy strictly over `B`. -/
theorem exists_simplicialHomotopyOver_of_isInitial {K E B : SSet.{v}}
    {t : K _⦋0⦌} (ht : IsInitial K t) {p : E ⟶ B} (hp : IsLeftFibration p)
    {c : K ⟶ B} {f₀ f₁ : K ⟶ E} (hf₀ : f₀ ≫ p = c) (hf₁ : f₁ ≫ p = c)
    (htEq : f₀.app (op ⦋0⦌) t = f₁.app (op ⦋0⦌) t) :
    ∃ H : SSet.Homotopy f₀ f₁, H.h ≫ p = fst K (Δ[1] : SSet.{v}) ≫ c := by
  let v := f₀.app (op ⦋0⦌) t
  have hconst : (SSet.const v : coherentIso.{v} ⟶ E) ≫ p =
      SSet.const (c.app (op ⦋0⦌) t) := by
    rw [SSet.const_comp]
    congr 1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf₀ (op ⦋0⦌)) t
  obtain ⟨H, hHp, hH0, hH1⟩ := exists_coherentCylinder_leftFibration_lifts_of_isInitial ht hp
    hf₀ hf₁ (SSet.const v) hconst
    (by rw [SSet.comp_const])
    (by rw [SSet.comp_const]; dsimp only [v]; rw [htEq])
  let e : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} := coherentIsoEdge.{v}
  let H' : K ⊗ (Δ[1] : SSet.{v}) ⟶ E := (𝟙 K ⊗ₘ e) ≫ H
  have he0 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ := by
    have h := congrFun ((coherentIso.homEquivVertices (Δ[1] : SSet.{v})).apply_symm_apply
      (fun i ↦ if stdSimplex.obj₀Equiv i = 0 then WalkingIso.zero else WalkingIso.one))
      (stdSimplex.obj₀Equiv.symm 0)
    change (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0 = _ at h
    rw [Equiv.apply_symm_apply, ite_eq_left_iff.2 (fun hne ↦ (hne rfl).elim)] at h
    exact ComposableArrows.ext₀ h
  have he1 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁ := by
    have h := congrFun ((coherentIso.homEquivVertices (Δ[1] : SSet.{v})).apply_symm_apply
      (fun i ↦ if stdSimplex.obj₀Equiv i = 0 then WalkingIso.zero else WalkingIso.one))
      (stdSimplex.obj₀Equiv.symm 1)
    change (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).obj 0 = _ at h
    rw [Equiv.apply_symm_apply, ite_eq_right_iff.2 (fun heq ↦ absurd heq (by decide))] at h
    exact ComposableArrows.ext₀ h
  have hH' : H' ≫ p = fst K (Δ[1] : SSet.{v}) ≫ c := by
    dsimp only [H']
    rw [Category.assoc, hHp, ← Category.assoc, tensorHom_fst, Category.assoc, Category.id_comp]
  refine ⟨⟨H', ?_, ?_, by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
    rintro ⟨⟨_, hx⟩, _⟩; exact hx.elim⟩, hH'⟩
  · have hstep : SSet.ι₀ ≫ (𝟙 K ⊗ₘ e) = lift (𝟙 K) (SSet.const coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [SSet.ι₀, Category.assoc, tensorHom_snd, lift_snd_assoc]
        rw [SSet.const_comp]
        exact congrArg SSet.const he0
    rw [← Category.assoc, hstep, hH0]
    rfl
  · have hstep : SSet.ι₁ ≫ (𝟙 K ⊗ₘ e) = lift (𝟙 K) (SSet.const coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [SSet.ι₁, Category.assoc, tensorHom_snd, lift_snd_assoc]
        rw [SSet.const_comp]
        exact congrArg SSet.const he1
    rw [← Category.assoc, hstep, hH1]
    rfl

/-- **Left-fibration initial-object representability**: if `Φ : S_{u/} ⟶ E` is a map of left
fibrations over a quasicategory `S` such that `e₀ = Φ(id_u)` is initial in `E`, then `Φ` has a
simplicial homotopy inverse strictly over `S`, and hence induces a simplicial homotopy equivalence
on every strict vertex fiber over `v : S _⦋0⦌`. -/
theorem hasSimplicialHomotopyInverse_fiber_of_isInitial_leftFibration
    {S E : SSet.{v}} [S.Quasicategory] (u : S _⦋0⦌) {p : E ⟶ S} (hp : IsLeftFibration p)
    (Φ : simplicialUndercategory (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S) ⟶ E)
    (hΦ : Φ ≫ p = simplicialUndercategoryProjection _)
    (he₀ : IsInitial E (Φ.app (op ⦋0⦌) (undercategoryIdVertex u))) :
    ∀ v : S _⦋0⦌, HasSimplicialHomotopyInverse
      (vertexFiberMap (simplicialUndercategoryProjection _) p Φ hΦ (SSet.const v)) := by
  let q := simplicialUndercategoryProjection (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S)
  have hq : IsLeftFibration q := isLeftFibration_simplicialUndercategoryProjection _
  let id_u := undercategoryIdVertex u
  let e₀ := Φ.app (op ⦋0⦌) id_u
  have hIdInit : IsInitial (simplicialUndercategory (SSet.const u : (Δ[0] : SSet.{v}) ⟶ S)) id_u :=
    isInitial_undercategoryIdVertex u
  have hv_proj : q.app (op ⦋0⦌) id_u = p.app (op ⦋0⦌) e₀ := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) id_u
    exact h.symm
  obtain ⟨Ψ, hΨ, hΨ_e₀⟩ := exists_leftFibration_lift_of_isInitial he₀ hq p id_u hv_proj
  obtain ⟨H₁, hH₁⟩ := exists_simplicialHomotopyOver_of_isInitial hIdInit hq
    (show (Φ ≫ Ψ) ≫ q = q by rw [Category.assoc, hΨ, hΦ]) (Category.id_comp q)
    (by
      change Ψ.app (op ⦋0⦌) (Φ.app (op ⦋0⦌) id_u) = id_u
      exact hΨ_e₀)
  obtain ⟨H₂, hH₂⟩ := exists_simplicialHomotopyOver_of_isInitial he₀ hp
    (show (Ψ ≫ Φ) ≫ p = p by rw [Category.assoc, hΦ, hΨ]) (Category.id_comp p)
    (by
      change Φ.app (op ⦋0⦌) (Ψ.app (op ⦋0⦌) e₀) = e₀
      rw [hΨ_e₀])
  intro v
  let b : (Δ[0] : SSet.{v}) ⟶ S := SSet.const v
  let g := vertexFiberMap p q Ψ hΨ b
  refine ⟨g, ?_, ?_⟩
  · let K := pullback q b
    let cyl : K ⊗ (Δ[1] : SSet.{v}) ⟶ K :=
      pullback.lift ((pullback.fst q b ▷ Δ[1]) ≫ H₁.h) (fst K Δ[1] ≫ pullback.snd q b) (by
        rw [Category.assoc, hH₁, whiskerRight_fst_assoc, pullback.condition, Category.assoc])
    refine ⟨simplicialHomotopyOfCylinder cyl ?_ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, H₁.h₀]
        dsimp only [g, b, q, vertexFiberMap]
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [g, b, q, vertexFiberMap, K]
        simp only [SSet.ι₀, lift_fst_assoc, Category.id_comp, Category.assoc, pullback.lift_snd]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, H₁.h₁]
        simp only [Category.comp_id, Category.id_comp]
        rfl
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [K, b, q]
        simp only [SSet.ι₁, lift_fst_assoc, Category.id_comp]
  · let K := pullback p b
    let cyl : K ⊗ (Δ[1] : SSet.{v}) ⟶ K :=
      pullback.lift ((pullback.fst p b ▷ Δ[1]) ≫ H₂.h) (fst K Δ[1] ≫ pullback.snd p b) (by
        rw [Category.assoc, hH₂, whiskerRight_fst_assoc, pullback.condition, Category.assoc])
    refine ⟨simplicialHomotopyOfCylinder cyl ?_ ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.ι₀_comp_assoc, H₂.h₀]
        dsimp only [g, b, q, vertexFiberMap]
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [g, b, q, vertexFiberMap, K]
        simp only [SSet.ι₀, lift_fst_assoc, Category.id_comp, Category.assoc, pullback.lift_snd]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, SSet.ι₁_comp_assoc, H₂.h₁]
        simp only [Category.comp_id, Category.id_comp]
        rfl
      · rw [Category.assoc, pullback.lift_snd]
        dsimp only [K, b]
        simp only [SSet.ι₁, lift_fst_assoc, Category.id_comp]

/-- **Left-fibration Yoneda criterion for full faithfulness**:
a functor `F : C ⟶ D` between quasicategories is fully faithful if, for every vertex `u` of `C`,
the canonical vertex `(id_{F u}, u)` is initial in the left-fibration pullback
`D_{F u/} ×_D C`. -/
theorem isFullyFaithful_of_isInitial_undercategoryPullback
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hInit : ∀ u : C _⦋0⦌,
      let qD := simplicialUndercategoryProjection
        (SSet.const (F.app (op ⦋0⦌) u) : (Δ[0] : SSet.{v}) ⟶ D)
      let E := pullback qD F
      let Φ : simplicialUndercategory (SSet.const u : (Δ[0] : SSet.{v}) ⟶ C) ⟶ E :=
        pullback.lift
          (simplicialUndercategoryChange (SSet.const u) (𝟙 (Δ[0] : SSet.{v})) F
            (by rw [Category.id_comp, SSet.const_comp]))
          (simplicialUndercategoryProjection _)
          (simplicialUndercategoryChange_projection _ _ _ _)
      IsInitial E (Φ.app (op ⦋0⦌) (undercategoryIdVertex u))) :
    SimplicialMap.IsFullyFaithful F := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp]
  intro u v
  let qC := simplicialUndercategoryProjection (SSet.const u : (Δ[0] : SSet.{v}) ⟶ C)
  let qD := simplicialUndercategoryProjection
    (SSet.const (F.app (op ⦋0⦌) u) : (Δ[0] : SSet.{v}) ⟶ D)
  let E := pullback qD F
  let ch := simplicialUndercategoryChange (SSet.const u) (𝟙 (Δ[0] : SSet.{v})) F
    (by rw [Category.id_comp, SSet.const_comp])
  let Φ : simplicialUndercategory (SSet.const u : (Δ[0] : SSet.{v}) ⟶ C) ⟶ E :=
    pullback.lift ch qC (simplicialUndercategoryChange_projection _ _ _ _)
  have hp : IsLeftFibration (pullback.snd qD F) :=
    (isLeftFibration_iff_leftFibrations _).2
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback qD F)
        ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)))
  have hΦ : Φ ≫ pullback.snd qD F = qC := pullback.lift_snd _ _ _
  have hFib := hasSimplicialHomotopyInverse_fiber_of_isInitial_leftFibration u hp Φ hΦ (hInit u) v
  let bC : (Δ[0] : SSet.{v}) ⟶ C := SSet.const v
  let bD : (Δ[0] : SSet.{v}) ⟶ D := SSet.const (F.app (op ⦋0⦌) v)
  have hb : bC ≫ F = bD := SSet.const_comp _ _
  let hPbPaste := (IsPullback.of_hasPullback (pullback.snd qD F) bC).paste_horiz
    (IsPullback.of_hasPullback qD F)
  have hPb : IsPullback (pullback.fst (pullback.snd qD F) bC ≫ pullback.fst qD F)
      (pullback.snd (pullback.snd qD F) bC) qD bD := by
    rwa [hb] at hPbPaste
  let ePull : pullback (pullback.snd qD F) bC ≅ pullback qD bD := hPb.isoPullback
  rw [← simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace F u v]
  have hMap : simplicialUndercategoryFiberChange
        (r := SSet.const (F.app (op ⦋0⦌) u)) (SSet.const u : (Δ[0] : SSet.{v}) ⟶ C)
        (𝟙 _) F (by rw [Category.id_comp, SSet.const_comp]) (SSet.const v) (SSet.const_comp v F) =
      vertexFiberMap qC (pullback.snd qD F) Φ hΦ bC ≫ ePull.hom := by
    apply pullback.hom_ext
    · rw [simplicialUndercategoryFiberChange_fst]
      dsimp only [ePull, vertexFiberMap, Φ, ch, qC, bC]
      rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst_assoc,
        Category.assoc, pullback.lift_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hMap]
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hFib
  refine ⟨ePull.inv ≫ g, ⟨simplicialHomotopyOfCylinder H₁.h (by
      rw [Category.assoc, Iso.hom_inv_id_assoc]; exact H₁.h₀) H₁.h₁⟩,
    ⟨simplicialHomotopyOfCylinder ((ePull.inv ▷ Δ[1]) ≫ H₂.h ≫ ePull.hom) ?_ ?_⟩⟩
  · rw [SSet.ι₀_comp_assoc, H₂.h₀_assoc, Category.assoc, Category.assoc]
  · rw [SSet.ι₁_comp_assoc, H₂.h₁_assoc, Category.id_comp, Iso.inv_hom_id]

end LeftFibrationInitialCriterion

/-! ### Section 3: Poset cones in coherent nerves and strict naturality -/

section PosetCones

/-- Poset join of two partial orders `A` and `C` (every left element lies below every right
element), separated from `CategoryTheory.Join` to avoid a `Category` instance diamond. -/
private structure PosetJoin (A C : Type v) where
  toSum : A ⊕ C

private abbrev PosetJoin.inl {A C : Type v} (a : A) : PosetJoin A C := ⟨Sum.inl a⟩
private abbrev PosetJoin.inr {A C : Type v} (c : C) : PosetJoin A C := ⟨Sum.inr c⟩

private instance {A C : Type v} [PartialOrder A] [PartialOrder C] :
    PartialOrder (PosetJoin A C) where
  le x y := match x.toSum, y.toSum with
    | .inl a, .inl b => a ≤ b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr i, .inr j => i ≤ j
  le_refl x := by rcases x with ⟨a | i⟩ <;> exact le_refl _
  le_trans x y z h₁ h₂ := by
    rcases x with ⟨a | i⟩ <;> rcases y with ⟨b | j⟩ <;> rcases z with ⟨c | k⟩
    · exact le_trans h₁ h₂
    · exact trivial
    · exact h₂.elim
    · exact trivial
    · exact h₁.elim
    · exact h₁.elim
    · exact h₂.elim
    · exact le_trans h₁ h₂
  le_antisymm x y h₁ h₂ := by
    rcases x with ⟨a | i⟩ <;> rcases y with ⟨b | j⟩
    · exact congrArg PosetJoin.inl (le_antisymm h₁ h₂)
    · exact h₂.elim
    · exact h₁.elim
    · exact congrArg PosetJoin.inr (le_antisymm h₁ h₂)

private def posetJoinToJoin (A C : Type v) [PartialOrder A] [PartialOrder C] :
    PosetJoin A C ⥤ Join A C where
  obj x := match x.toSum with
    | .inl a => Join.left a
    | .inr c => Join.right c
  map {x y} f := by
    rcases x with ⟨a | i⟩ <;> rcases y with ⟨b | j⟩
    · exact (Join.inclLeft A C).map (homOfLE f.le)
    · exact Join.edge a j
    · exact f.le.elim
    · exact (Join.inclRight A C).map (homOfLE f.le)
  map_id x := by
    rcases x with ⟨a | i⟩
    · exact (Join.inclLeft A C).map_id a
    · exact (Join.inclRight A C).map_id i
  map_comp {x y z} f g := by
    rcases x with ⟨a | i⟩ <;> rcases y with ⟨b | j⟩ <;> rcases z with ⟨c | k⟩
    · exact (Join.inclLeft A C).map_comp (homOfLE f.le) (homOfLE g.le)
    · exact Subsingleton.elim _ _
    · exact g.le.elim
    · exact Subsingleton.elim _ _
    · exact f.le.elim
    · exact f.le.elim
    · exact g.le.elim
    · exact (Join.inclRight A C).map_comp (homOfLE f.le) (homOfLE g.le)

private def joinToPosetJoin (A C : Type v) [PartialOrder A] [PartialOrder C] :
    Join A C ⥤ PosetJoin A C :=
  Join.mkFunctor
    (show A →o PosetJoin A C from ⟨PosetJoin.inl, fun _ _ h ↦ h⟩).monotone.functor
    (show C →o PosetJoin A C from ⟨PosetJoin.inr, fun _ _ h ↦ h⟩).monotone.functor
    { app := fun _ ↦ homOfLE trivial
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private theorem posetJoinToJoin_comp_joinToPosetJoin (A C : Type v) [PartialOrder A]
    [PartialOrder C] : posetJoinToJoin A C ⋙ joinToPosetJoin A C = 𝟭 (PosetJoin A C) := by
  refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem joinToPosetJoin_comp_posetJoinToJoin (A C : Type v) [PartialOrder A]
    [PartialOrder C] : joinToPosetJoin A C ⋙ posetJoinToJoin A C = 𝟭 (Join A C) := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) ?_
  intro x y f
  cases x <;> cases y
  · change (Join.inclLeft A C).map (homOfLE _) = _
    simp only [Category.comp_id, Category.id_comp, eqToHom_refl]
    exact congrArg (Join.inclLeft A C).map (Subsingleton.elim _ _)
  · simp only [Category.comp_id, Category.id_comp, eqToHom_refl]
    change Join.edge _ _ = f
    exact Subsingleton.elim _ _
  · exact f.elim
  · change (Join.inclRight A C).map (homOfLE _) = _
    simp only [Category.comp_id, Category.id_comp, eqToHom_refl]
    exact congrArg (Join.inclRight A C).map (Subsingleton.elim _ _)

private def nervePosetJoinIso (A C : Type v) [PartialOrder A] [PartialOrder C] :
    nerve (PosetJoin A C) ≅ simplicialJoin (nerve A) (nerve C) where
  hom := nerveMap (posetJoinToJoin A C) ≫ (nerveJoinIso A C).hom
  inv := (nerveJoinIso A C).inv ≫ nerveMap (joinToPosetJoin A C)
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    have h : nerveMap (posetJoinToJoin A C) ≫ nerveMap (joinToPosetJoin A C) =
        nerveMap (posetJoinToJoin A C ⋙ joinToPosetJoin A C) := rfl
    rw [h, posetJoinToJoin_comp_joinToPosetJoin]
    exact nerveFunctor.map_id (Cat.of (PosetJoin A C))
  inv_hom_id := by
    have h : nerveMap (joinToPosetJoin A C) ≫ nerveMap (posetJoinToJoin A C) = 𝟙 _ := by
      change nerveMap (joinToPosetJoin A C ⋙ posetJoinToJoin A C) = _
      rw [joinToPosetJoin_comp_posetJoinToJoin]
      exact nerveFunctor.map_id (Cat.of (Join A C))
    rw [Category.assoc, ← Category.assoc (nerveMap (joinToPosetJoin A C)), h, Category.id_comp,
      Iso.inv_hom_id]

private def posetJoinMap {A A' C C' : Type v} [PartialOrder A] [PartialOrder A']
    [PartialOrder C] [PartialOrder C'] (f : A →o A') (g : C →o C') :
    PosetJoin A C →o PosetJoin A' C' where
  toFun x := match x.toSum with
    | .inl a => .inl (f a)
    | .inr c => .inr (g c)
  monotone' x y h := by
    rcases x with ⟨a | i⟩ <;> rcases y with ⟨b | j⟩
    · exact f.monotone h
    · exact trivial
    · exact h.elim
    · exact g.monotone h

private theorem nervePosetJoinIso_naturality {A A' C C' : Type v} [PartialOrder A]
    [PartialOrder A'] [PartialOrder C] [PartialOrder C'] (f : A →o A') (g : C →o C') :
    nerveMap (posetJoinMap f g).monotone.functor ≫ (nervePosetJoinIso A' C').hom =
      (nervePosetJoinIso A C).hom ≫
        simplicialJoinBifunctor.map (nerveMap f.monotone.functor ×ₘ nerveMap g.monotone.functor) := by
  have hNat : nerveMap (Join.mapPair f.monotone.functor g.monotone.functor) ≫
        (nerveJoinIso A' C').hom =
      (nerveJoinIso A C).hom ≫
        simplicialJoinBifunctor.map (nerveMap f.monotone.functor ×ₘ nerveMap g.monotone.functor) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_naturality f.monotone.functor g.monotone.functor
  dsimp only [nervePosetJoinIso]
  rw [Category.assoc, ← hNat, ← Category.assoc, ← Category.assoc]
  congr 1
  change nerveMap ((posetJoinMap f g).monotone.functor ⋙ posetJoinToJoin A' C') =
    nerveMap (posetJoinToJoin A C ⋙ Join.mapPair f.monotone.functor g.monotone.functor)
  congr 1
  refine CategoryTheory.Functor.ext (fun x ↦ by rcases x with ⟨_ | _⟩ <;> rfl) ?_
  intro x y h
  rcases x with ⟨a | i⟩ <;> rcases y with ⟨b | j⟩
  · simp only [Category.comp_id, Category.id_comp, eqToHom_refl]
    exact congrArg (Join.inclLeft A' C').map (Subsingleton.elim _ _)
  · simp only [Category.comp_id, Category.id_comp, eqToHom_refl]
    change Join.edge _ _ = Join.edge _ _
    rfl
  · exact h.le.elim
  · simp only [Category.comp_id, Category.id_comp, eqToHom_refl]
    exact congrArg (Join.inclRight A' C').map (Subsingleton.elim _ _)

private theorem nervePosetJoinIso_inl (A C : Type v) [PartialOrder A] [PartialOrder C] :
    simplicialJoinInl (nerve A) (nerve C) ≫ (nervePosetJoinIso A C).inv =
      nerveMap (show A →o PosetJoin A C from ⟨PosetJoin.inl, fun _ _ h ↦ h⟩).monotone.functor := by
  have hInl : simplicialJoinInl (nerve A) (nerve C) ≫ (nerveJoinIso A C).inv =
      nerveMap (Join.inclLeft A C) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl A C
  dsimp only [nervePosetJoinIso]
  rw [← Category.assoc, hInl]
  change nerveMap (Join.inclLeft A C ⋙ joinToPosetJoin A C) = _
  congr 1

private theorem nervePosetJoinIso_inr (A C : Type v) [PartialOrder A] [PartialOrder C] :
    simplicialJoinInr (nerve A) (nerve C) ≫ (nervePosetJoinIso A C).inv =
      nerveMap (show C →o PosetJoin A C from ⟨PosetJoin.inr, fun _ _ h ↦ h⟩).monotone.functor := by
  have hInr : simplicialJoinInr (nerve A) (nerve C) ≫ (nerveJoinIso A C).inv =
      nerveMap (Join.inclRight A C) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inr A C
  dsimp only [nervePosetJoinIso]
  rw [← Category.assoc, hInr]
  change nerveMap (Join.inclRight A C ⋙ joinToPosetJoin A C) = _
  congr 1

/-- The finite set of left-block indices appearing in a chain from `inl a` to `inr i`. -/
private def leftSupport {A C : Type v} [PartialOrder A] [PartialOrder C]
    {a : A} {i : C} (c : EndpointChain (PosetJoin.inl a) (PosetJoin.inr i)) : Finset A :=
  c.chain.finset.filterMap (fun x ↦ Sum.elim some (fun _ ↦ none) x.toSum) (by
    rintro ⟨a₁ | _⟩ ⟨a₂ | _⟩ b h₁ h₂
    · simp only [Sum.elim_inl, Option.mem_def, Option.some.injEq] at h₁ h₂
      exact congrArg PosetJoin.inl (h₁.trans h₂.symm)
    · simp at h₂
    · simp at h₁
    · simp at h₁)

private theorem mem_leftSupport {A C : Type v} [PartialOrder A] [PartialOrder C]
    {a : A} {i : C} (c : EndpointChain (PosetJoin.inl a) (PosetJoin.inr i)) (k : A) :
    k ∈ leftSupport c ↔ PosetJoin.inl k ∈ c.chain.finset := by
  dsimp only [leftSupport]
  rw [Finset.mem_filterMap]
  constructor
  · rintro ⟨⟨x | _⟩, hx, hEq⟩
    · simp only [Sum.elim_inl, Option.some.injEq] at hEq
      subst hEq; exact hx
    · simp at hEq
  · intro hk
    exact ⟨PosetJoin.inl k, hk, rfl⟩

private theorem leftSupport_nonempty {A C : Type v} [PartialOrder A] [PartialOrder C]
    {a : A} {i : C} (c : EndpointChain (PosetJoin.inl a) (PosetJoin.inr i)) :
    (leftSupport c).Nonempty :=
  ⟨a, (mem_leftSupport c a).2 c.left⟩

/-- Maximum left-block vertex of a chain from `inl a` to `inr i` when the left block is linearly
ordered. -/
private def maxLeft {A C : Type v} [LinearOrder A] [PartialOrder C]
    {a : A} {i : C} (c : EndpointChain (PosetJoin.inl a) (PosetJoin.inr i)) : A :=
  (leftSupport c).max' (leftSupport_nonempty c)

private theorem maxLeft_mono {A C : Type v} [LinearOrder A] [PartialOrder C]
    {a : A} {i : C} {c₁ c₂ : EndpointChain (PosetJoin.inl a) (PosetJoin.inr i)} (h : c₁ ≤ c₂) :
    maxLeft c₁ ≤ maxLeft c₂ := by
  apply Finset.max'_le
  intro k hk
  exact Finset.le_max' (leftSupport c₂) k
    ((mem_leftSupport c₂ k).2 (h ((mem_leftSupport c₁ k).1 hk)))

private def maxLeftOrderHom {A C : Type v} [LinearOrder A] [PartialOrder C]
    (a : A) (i : C) : EndpointChain (PosetJoin.inl a) (PosetJoin.inr i) →o A where
  toFun := maxLeft
  monotone' _ _ h := maxLeft_mono h

private theorem maxLeft_comp_left {A C : Type v} [LinearOrder A] [PartialOrder C]
    {a b : A} {i : C} (c₁ : EndpointChain (PosetJoin.inl a) (PosetJoin.inl b))
    (c₂ : EndpointChain (PosetJoin.inl b) (PosetJoin.inr i)) :
    maxLeft (c₁.comp c₂) = maxLeft c₂ := by
  apply le_antisymm
  · apply Finset.max'_le
    intro k hk
    rw [mem_leftSupport, EndpointChain.mem_comp] at hk
    rcases hk with hk | hk
    · have hkb : k ≤ b := (c₁.bounds hk).2
      have hb : b ≤ maxLeft c₂ := Finset.le_max' (leftSupport c₂) b ((mem_leftSupport c₂ b).2 c₂.left)
      exact le_trans hkb hb
    · exact Finset.le_max' (leftSupport c₂) k ((mem_leftSupport c₂ k).2 hk)
  · apply Finset.max'_le
    intro k hk
    exact Finset.le_max' (leftSupport (c₁.comp c₂)) k
      ((mem_leftSupport _ k).2 ((EndpointChain.mem_comp _ _ _).2 (Or.inr ((mem_leftSupport c₂ k).1 hk))))

private theorem maxLeft_comp_right {A C : Type v} [LinearOrder A] [PartialOrder C]
    {a : A} {i j : C} (c₁ : EndpointChain (PosetJoin.inl a) (PosetJoin.inr i))
    (c₂ : EndpointChain (PosetJoin.inr i) (PosetJoin.inr j)) :
    maxLeft (c₁.comp c₂) = maxLeft c₁ := by
  have hSupp : leftSupport (c₁.comp c₂) = leftSupport c₁ := by
    ext k
    rw [mem_leftSupport, mem_leftSupport, EndpointChain.mem_comp]
    constructor
    · rintro (hk | hk)
      · exact hk
      · exact ((c₂.bounds hk).1).elim
    · exact Or.inl
  dsimp only [maxLeft]
  congr 1

private theorem maxLeft_map {A A' C C' : Type v} [LinearOrder A] [LinearOrder A']
    [PartialOrder C] [PartialOrder C'] (f : A →o A') (g : C →o C')
    {a : A} {i : C} (c : EndpointChain (PosetJoin.inl a) (PosetJoin.inr i)) :
    maxLeft (c.map (posetJoinMap f g)) = f (maxLeft c) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro k' hk'
    rw [mem_leftSupport, EndpointChain.mem_map] at hk'
    rcases hk' with ⟨⟨k | _⟩, hx, hfx⟩
    · have hk : f k = k' := Sum.inl.inj (congrArg PosetJoin.toSum hfx)
      rw [← hk]
      exact f.monotone (Finset.le_max' (leftSupport c) k ((mem_leftSupport c k).2 hx))
    · cases congrArg PosetJoin.toSum hfx
  · apply Finset.le_max'
    rw [mem_leftSupport, EndpointChain.mem_map]
    exact ⟨PosetJoin.inl (maxLeft c), (mem_leftSupport c (maxLeft c)).1 (Finset.max'_mem _ _), rfl⟩

/-- Constant map from a simplicial set to a single enriched arrow. -/
private def constToHom {B : SmallSimplicialCategory.{v}} {x y : B}
    (u : 𝟙_ SSet.{v} ⟶ (x ⟶[SSet.{v}] y)) (K : SSet.{v}) : K ⟶ (x ⟶[SSet.{v}] y) :=
  CartesianMonoidalCategory.toUnit K ≫ u

private theorem eId_tensor_eId_comp {B : SmallSimplicialCategory.{v}} (z : B) :
    (λ_ (𝟙_ SSet.{v})).inv ≫ (eId SSet.{v} z ⊗ₘ eId SSet.{v} z) ≫ eComp SSet.{v} z z z =
      eId SSet.{v} z := by
  let z' : ForgetEnrichment SSet.{v} B := ForgetEnrichment.of SSet.{v} z
  have h1 : eHomEquiv SSet.{v} (𝟙 z' ≫ 𝟙 z') =
      (λ_ (𝟙_ SSet.{v})).inv ≫ (eHomEquiv SSet.{v} (𝟙 z') ⊗ₘ eHomEquiv SSet.{v} (𝟙 z')) ≫
        eComp SSet.{v} z z z :=
    eHomEquiv_comp SSet.{v} (𝟙 z') (𝟙 z')
  rw [Category.id_comp, eHomEquiv_id SSet.{v} z'] at h1
  exact h1.symm

private theorem toUnit_eId_tensor_comp {X Y : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    {z w : B} (g : Y ⟶ (z ⟶[SSet.{v}] w)) :
    ((CartesianMonoidalCategory.toUnit X ≫ eId SSet.{v} z) ⊗ₘ g) ≫ eComp SSet.{v} z z w =
      snd X Y ≫ g := by
  have h1 : (CartesianMonoidalCategory.toUnit X ⊗ₘ g) =
      snd X Y ≫ g ≫ (λ_ (z ⟶[SSet.{v}] w)).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · exact CartesianMonoidalCategory.toUnit_unique _ _
    · simp [Category.assoc]
  calc ((CartesianMonoidalCategory.toUnit X ≫ eId SSet.{v} z) ⊗ₘ g) ≫ eComp SSet.{v} z z w
      = ((CartesianMonoidalCategory.toUnit X ≫ eId SSet.{v} z) ⊗ₘ (g ≫ 𝟙 _)) ≫
          eComp SSet.{v} z z w := by rw [Category.comp_id]
    _ = (CartesianMonoidalCategory.toUnit X ⊗ₘ g) ≫ (eId SSet.{v} z ⊗ₘ 𝟙 _) ≫
          eComp SSet.{v} z z w := by rw [tensorHom_comp_tensorHom_assoc]
    _ = snd X Y ≫ g ≫ (λ_ _).inv ≫ (eId SSet.{v} z ▷ _) ≫ eComp SSet.{v} z z w := by
          rw [h1, tensorHom_id, Category.assoc, Category.assoc]
    _ = snd X Y ≫ g := by rw [e_id_comp, Category.comp_id]

private theorem tensor_toUnit_eHomEquiv_comp {X Y : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    {z x y : B} (g : X ⟶ (z ⟶[SSet.{v}] x))
    (u : ForgetEnrichment.of SSet.{v} x ⟶ ForgetEnrichment.of SSet.{v} y) :
    (g ⊗ₘ (CartesianMonoidalCategory.toUnit Y ≫ eHomEquiv SSet.{v} u)) ≫ eComp SSet.{v} z x y =
      fst X Y ≫ g ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) u := by
  have h1 : (g ⊗ₘ CartesianMonoidalCategory.toUnit Y) =
      fst X Y ≫ g ≫ (ρ_ (z ⟶[SSet.{v}] x)).inv := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · exact CartesianMonoidalCategory.toUnit_unique _ _
  calc (g ⊗ₘ (CartesianMonoidalCategory.toUnit Y ≫ eHomEquiv SSet.{v} u)) ≫ eComp SSet.{v} z x y
      = ((g ≫ 𝟙 _) ⊗ₘ (CartesianMonoidalCategory.toUnit Y ≫ eHomEquiv SSet.{v} u)) ≫
          eComp SSet.{v} z x y := by rw [Category.comp_id]
    _ = (g ⊗ₘ CartesianMonoidalCategory.toUnit Y) ≫ (𝟙 _ ⊗ₘ eHomEquiv SSet.{v} u) ≫
          eComp SSet.{v} z x y := by rw [tensorHom_comp_tensorHom_assoc]
    _ = fst X Y ≫ g ≫ (ρ_ _).inv ≫ (_ ◁ eHomEquiv SSet.{v} u) ≫ eComp SSet.{v} z x y := by
          rw [h1, id_tensorHom, Category.assoc, Category.assoc]
    _ = fst X Y ≫ g ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) u := rfl

private theorem toUnit_tensor_toUnit (X Y : SSet.{v}) :
    CartesianMonoidalCategory.toUnit X ⊗ₘ CartesianMonoidalCategory.toUnit Y =
      CartesianMonoidalCategory.toUnit (X ⊗ Y) ≫ (λ_ (𝟙_ SSet.{v})).inv := by
  apply CartesianMonoidalCategory.hom_ext
  · exact CartesianMonoidalCategory.toUnit_unique _ _
  · exact CartesianMonoidalCategory.toUnit_unique _ _

private theorem constToHom_precomp {B : SmallSimplicialCategory.{v}} {x y : B}
    (u : 𝟙_ SSet.{v} ⟶ (x ⟶[SSet.{v}] y)) {K L : SSet.{v}} (g : K ⟶ L) :
    g ≫ constToHom u L = constToHom u K := by
  dsimp only [constToHom]
  rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique (g ≫ CartesianMonoidalCategory.toUnit L)
    (CartesianMonoidalCategory.toUnit K)]

private def emptyHom {X Y : SSet.{v}} (h : ∀ d, IsEmpty (X.obj d)) : X ⟶ Y where
  app d := TypeCat.ofHom fun x ↦ (h d).elim x
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (h _).elim x

private def posetConeObj {B : SmallSimplicialCategory.{v}} {I : Type v} [PartialOrder I]
    (F : I ⥤ ForgetEnrichment SSet.{v} B) (z : B) {n : ℕ}
    (p : EndpointChain.flagCategory (PosetJoin (ULift.{v} (Fin (n + 1))) I)) : B :=
  Sum.elim (fun _ ↦ z) F.obj p.val.toSum

private def posetConeMap {B : SmallSimplicialCategory.{v}} {I : Type v} [PartialOrder I]
    (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i) (z : B)
    {n : ℕ} (σ : (Δ[n] : SSet.{v}) ⟶ (z ⟶[SSet.{v}] F.obj bot))
    (p q : EndpointChain.flagCategory (PosetJoin (ULift.{v} (Fin (n + 1))) I)) :
    (p ⟶[SSet.{v}] q) ⟶ (posetConeObj F z p ⟶[SSet.{v}] posetConeObj F z q) := by
  rcases p with ⟨⟨a | i⟩⟩ <;> rcases q with ⟨⟨b | j⟩⟩
  · exact constToHom (eId SSet.{v} z) _
  · exact nerveMap (maxLeftOrderHom a j).monotone.functor ≫
      (stdSimplex.isoNerve n).inv ≫ σ ≫
      eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.map (homOfLE (hbot j)))
  · exact emptyHom fun _ ↦ ⟨fun s ↦ False.elim (s.obj 0).le⟩
  · exact if h : i ≤ j then constToHom (eHomEquiv SSet.{v} (F.map (homOfLE h))) _
      else emptyHom fun _ ↦ ⟨fun s ↦ False.elim (h (s.obj 0).le)⟩

/-- **Enriched poset cone functor**: given a poset `I` with least element `bot`, an ordinary functor
`F : I ⥤ ForgetEnrichment SSet B`, an object `z : B`, and an `n`-simplex
`σ : Δ[n] ⟶ (z ⟶[SSet] F.obj bot)`, builds a strict enriched functor
`flagCategory (PosetJoin (ULift (Fin (n + 1))) I) ⟶ B`. -/
private def posetConeFunctor {B : SmallSimplicialCategory.{v}} {I : Type v} [PartialOrder I]
    (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i) (z : B)
    {n : ℕ} (σ : (Δ[n] : SSet.{v}) ⟶ (z ⟶[SSet.{v}] F.obj bot)) :
    EndpointChain.flagCategory (PosetJoin (ULift.{v} (Fin (n + 1))) I) ⟶ B where
  obj := posetConeObj F z
  map := posetConeMap F bot hbot z σ
  map_id p := by
    rcases p with ⟨⟨a | i⟩⟩
    · dsimp only [posetConeMap, posetConeObj, constToHom]
      rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique
        (eId SSet.{v} _ ≫ CartesianMonoidalCategory.toUnit _) (𝟙 (𝟙_ SSet.{v})), Category.id_comp]
      rfl
    · dsimp only [posetConeMap, posetConeObj]
      simp only [le_refl i, ↓reduceDIte]
      dsimp only [constToHom]
      rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique
        (eId SSet.{v} _ ≫ CartesianMonoidalCategory.toUnit _) (𝟙 (𝟙_ SSet.{v})), Category.id_comp]
      have hid : homOfLE (le_refl i) = 𝟙 i := rfl
      rw [hid, F.map_id, eHomEquiv_id]
      rfl
  map_comp p q r := by
    rcases p with ⟨⟨a | i⟩⟩ <;> rcases q with ⟨⟨b | j⟩⟩ <;> rcases r with ⟨⟨c | k⟩⟩
    · -- inl, inl, inl
      dsimp only [posetConeMap, posetConeObj]
      rw [constToHom_precomp]
      dsimp only [constToHom]
      rw [← tensorHom_comp_tensorHom_assoc, toUnit_tensor_toUnit, Category.assoc]
      change _ = _ ≫ (λ_ (𝟙_ SSet.{v})).inv ≫ (eId SSet.{v} z ⊗ₘ eId SSet.{v} z) ≫
        eComp SSet.{v} z z z
      rw [eId_tensor_eId_comp]
    · -- inl, inl, inr
      dsimp only [posetConeMap, posetConeObj, constToHom]
      have hmax : EndpointChain.join (PosetJoin.inl a) (PosetJoin.inl b) (PosetJoin.inr k) ≫
          nerveMap (maxLeftOrderHom a k).monotone.functor =
          snd _ _ ≫ nerveMap (maxLeftOrderHom b k).monotone.functor := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply nerve.ext_of_isThin; funext t
        exact maxLeft_comp_left (s.1.obj t) (s.2.obj t)
      change EndpointChain.join (PosetJoin.inl a) (PosetJoin.inl b) (PosetJoin.inr k) ≫ _ = _
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hmax]
      let g : (nerve (EndpointChain (PosetJoin.inl b) (PosetJoin.inr k))) ⟶ (z ⟶[SSet.{v}] F.obj k) :=
        nerveMap (maxLeftOrderHom b k).monotone.functor ≫ (stdSimplex.isoNerve n).inv ≫
          σ ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.map (homOfLE (hbot k)))
      exact (by simp only [g, Category.assoc] :
        (((snd _ _ ≫ nerveMap (maxLeftOrderHom b k).monotone.functor) ≫ (stdSimplex.isoNerve n).inv) ≫
          σ) ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.map (homOfLE (hbot k))) =
        snd _ _ ≫ g).trans (toUnit_eId_tensor_comp g).symm
    · -- inl, inr, inl (empty!)
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact False.elim (s.2.obj 0).le
    · -- inl, inr, inr
      dsimp only [posetConeMap, posetConeObj, constToHom]
      by_cases hjk : j ≤ k
      · simp only [hjk, ↓reduceDIte]
        have hmax : EndpointChain.join (PosetJoin.inl a) (PosetJoin.inr j) (PosetJoin.inr k) ≫
            nerveMap (maxLeftOrderHom a k).monotone.functor =
            fst _ _ ≫ nerveMap (maxLeftOrderHom a j).monotone.functor := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          apply nerve.ext_of_isThin; funext t
          exact maxLeft_comp_right (s.1.obj t) (s.2.obj t)
        change EndpointChain.join (PosetJoin.inl a) (PosetJoin.inr j) (PosetJoin.inr k) ≫ _ = _
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hmax]
        have hcomp : F.map (homOfLE (hbot k)) = F.map (homOfLE (hbot j)) ≫ F.map (homOfLE hjk) := by
          rw [← F.map_comp]; rfl
        rw [hcomp, eHomWhiskerLeft_comp]
        let g : (nerve (EndpointChain (PosetJoin.inl a) (PosetJoin.inr j))) ⟶
            (z ⟶[SSet.{v}] F.obj j) :=
          nerveMap (maxLeftOrderHom a j).monotone.functor ≫ (stdSimplex.isoNerve n).inv ≫
            σ ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.map (homOfLE (hbot j)))
        exact (by simp only [g, Category.assoc] :
          (((fst _ _ ≫ nerveMap (maxLeftOrderHom a j).monotone.functor) ≫ (stdSimplex.isoNerve n).inv) ≫
            σ) ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.map (homOfLE (hbot j))) ≫
              eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.map (homOfLE hjk)) =
          fst _ _ ≫ g ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
            (F.map (homOfLE hjk))).trans
            (tensor_toUnit_eHomEquiv_comp g (F.map (homOfLE hjk))).symm
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        exact False.elim (hjk (s.2.obj 0).le)
    · -- inr, inl, inl (empty)
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact False.elim (s.1.obj 0).le
    · -- inr, inl, inr (empty)
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact False.elim (s.1.obj 0).le
    · -- inr, inr, inl (empty)
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact False.elim (s.2.obj 0).le
    · -- inr, inr, inr
      dsimp only [posetConeMap, posetConeObj]
      by_cases hij : i ≤ j
      · by_cases hjk : j ≤ k
        · have hik : i ≤ k := le_trans hij hjk
          simp only [hij, hjk, hik, ↓reduceDIte]
          rw [constToHom_precomp]
          dsimp only [constToHom]
          rw [← tensorHom_comp_tensorHom_assoc, toUnit_tensor_toUnit, Category.assoc]
          have hcomp : homOfLE hik = homOfLE hij ≫ homOfLE hjk := rfl
          change _ = _ ≫ (λ_ (𝟙_ SSet.{v})).inv ≫
            (eHomEquiv SSet.{v} (F.map (homOfLE hij)) ⊗ₘ eHomEquiv SSet.{v} (F.map (homOfLE hjk))) ≫
              eComp SSet.{v} (F.obj i) (F.obj j) (F.obj k)
          rw [hcomp, F.map_comp, eHomEquiv_comp]
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          exact False.elim (hjk (s.2.obj 0).le)
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        exact False.elim (hij (s.1.obj 0).le)

/-- Functoriality of `flagCategory` under monotone maps of partial orders. -/
private def flagCategoryMap {A C : Type v} [PartialOrder A] [PartialOrder C] (f : A →o C) :
    EndpointChain.flagCategory A ⟶ EndpointChain.flagCategory C where
  obj p := ⟨f p.val⟩
  map p q := nerveMap (EndpointChain.mapOrderHom f p.val q.val).monotone.functor
  map_id p := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
    apply nerve.ext_of_isThin; funext i
    apply EndpointChain.ext; intro x
    change x ∈ ((EndpointChain.single p.val).map f).chain.finset ↔
      x ∈ (EndpointChain.single (f p.val)).chain.finset
    simp
  map_comp p q r := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply nerve.ext_of_isThin; funext i
    apply EndpointChain.ext; intro x
    change x ∈ (((s.1.obj i).comp (s.2.obj i)).map f).chain.finset ↔
      x ∈ (((s.1.obj i).map f).comp ((s.2.obj i).map f)).chain.finset
    simp only [EndpointChain.mem_map, EndpointChain.mem_comp]
    constructor
    · rintro ⟨y, hy | hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨y, Or.inl hy, rfl⟩
      · exact ⟨y, Or.inr hy, rfl⟩

private theorem stdSimplex_isoNerve_naturality {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    stdSimplex.map θ ≫ (stdSimplex.isoNerve.{v} n).hom =
      (stdSimplex.isoNerve.{v} m).hom ≫ nerveMap θ.toOrderHom.uliftMap.monotone.functor := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply nerve.ext_of_isThin; funext i
  rfl

private theorem flagNerve_naturality {A C : Type v} [PartialOrder A] [PartialOrder C]
    (f : A →o C) :
    nerveMap f.monotone.functor ≫ EndpointChain.flagNerve C =
      EndpointChain.flagNerve A ≫ simplicialNerveFunctor.map (flagCategoryMap f) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun i j ↦ ?_
  simp only [Category.comp_id, eqToHom_refl]
  apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro t
  apply nerve.ext_of_isThin; funext k
  apply EndpointChain.ext; intro x
  change x ∈ ((EndpointChain.ofPath (t.obj k)).map (f.comp (EndpointChain.labels s))).chain.finset ↔
    x ∈ (((EndpointChain.ofPath (t.obj k)).map (EndpointChain.labels s)).map f).chain.finset
  simp only [EndpointChain.mem_map, EndpointChain.mem_ofPath, OrderHom.comp_coe, Function.comp_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨EndpointChain.labels s u, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩

private theorem posetConeFunctor_natural {B : SmallSimplicialCategory.{v}}
    {I J : Type v} [PartialOrder I] [PartialOrder J]
    (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i) (z : B)
    (ι : J →o I) (botJ : J) (hbotJ : ∀ j : J, botJ ≤ j)
    {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (Δ[n] : SSet.{v}) ⟶ (z ⟶[SSet.{v}] F.obj bot)) :
    flagCategoryMap (posetJoinMap θ.toOrderHom.uliftMap ι) ≫ posetConeFunctor F bot hbot z σ =
      posetConeFunctor (ι.monotone.functor ⋙ F) botJ hbotJ z
        (stdSimplex.map θ ≫ σ ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
          (F.map (homOfLE (hbot (ι botJ))))) := by
  refine EnrichedFunctor.ext SSet.{v} (fun p ↦ by rcases p with ⟨⟨_ | _⟩⟩ <;> rfl) fun p q ↦ ?_
  rcases p with ⟨⟨a | i⟩⟩ <;> rcases q with ⟨⟨b | j⟩⟩
  · dsimp only [posetConeFunctor, posetConeMap, flagCategoryMap]
    simp only [Category.comp_id, eqToHom_refl]
    exact constToHom_precomp _ _
  · dsimp only [posetConeFunctor, posetConeMap, flagCategoryMap]
    simp only [Category.comp_id, eqToHom_refl]
    change nerveMap (EndpointChain.mapOrderHom (posetJoinMap θ.toOrderHom.uliftMap ι)
          (PosetJoin.inl a) (PosetJoin.inr j)).monotone.functor ≫
        (nerveMap (maxLeftOrderHom (θ.toOrderHom.uliftMap a) (ι j)).monotone.functor ≫
          (stdSimplex.isoNerve n).inv ≫ σ ≫
            eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.map (homOfLE (hbot (ι j))))) = _
    have hmax : nerveMap (EndpointChain.mapOrderHom (posetJoinMap θ.toOrderHom.uliftMap ι)
          (PosetJoin.inl a) (PosetJoin.inr j)).monotone.functor ≫
        nerveMap (maxLeftOrderHom (θ.toOrderHom.uliftMap a) (ι j)).monotone.functor =
        nerveMap (maxLeftOrderHom a j).monotone.functor ≫
          nerveMap θ.toOrderHom.uliftMap.monotone.functor := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply nerve.ext_of_isThin; funext k
      exact maxLeft_map θ.toOrderHom.uliftMap ι (s.obj k)
    have hiso : nerveMap θ.toOrderHom.uliftMap.monotone.functor ≫ (stdSimplex.isoNerve n).inv =
        (stdSimplex.isoNerve m).inv ≫ stdSimplex.map θ := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (stdSimplex_isoNerve_naturality θ).symm
    have hcomp : F.map (homOfLE (hbot (ι j))) =
        F.map (homOfLE (hbot (ι botJ))) ≫ F.map (homOfLE (ι.monotone (hbotJ j))) := by
      rw [← F.map_comp]; rfl
    rw [← Category.assoc, hmax,
      Category.assoc, ← Category.assoc (nerveMap θ.toOrderHom.uliftMap.monotone.functor), hiso,
      hcomp, eHomWhiskerLeft_comp]
    simp only [Category.assoc]
    rfl
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    exact False.elim (s.obj 0).le
  · dsimp only [posetConeFunctor, posetConeMap, flagCategoryMap]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceDIte, Category.comp_id, eqToHom_refl]
      change nerveMap _ ≫ posetConeMap F bot hbot z σ ⟨PosetJoin.inr (ι i)⟩ ⟨PosetJoin.inr (ι j)⟩ = _
      dsimp only [posetConeMap]
      simp only [ι.monotone hij, ↓reduceDIte]
      exact constToHom_precomp _ _
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact False.elim (hij (s.obj 0).le)

/-- Join simplex `Δ[n] ⋆ nerve I ⟶ N(B)` corresponding to an `n`-simplex of
`(z ⟶[SSet] F.obj bot)`. -/
private def posetConeSimplex {B : SmallSimplicialCategory.{v}} {I : Type v} [PartialOrder I]
    (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i) (z : B)
    {n : ℕ} (σ : (Δ[n] : SSet.{v}) ⟶ (z ⟶[SSet.{v}] F.obj bot)) :
    simplicialJoin (Δ[n] : SSet.{v}) (nerve I) ⟶ simplicialNerveFunctor.obj B :=
  simplicialJoinBifunctor.map ((stdSimplex.isoNerve n).hom ×ₘ 𝟙 (nerve I)) ≫
    (nervePosetJoinIso (ULift.{v} (Fin (n + 1))) I).inv ≫
    EndpointChain.flagNerve (PosetJoin (ULift.{v} (Fin (n + 1))) I) ≫
    simplicialNerveFunctor.map (posetConeFunctor F bot hbot z σ)

private theorem posetConeSimplex_natural {B : SmallSimplicialCategory.{v}}
    {I J : Type v} [PartialOrder I] [PartialOrder J]
    (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i) (z : B)
    (ι : J →o I) (botJ : J) (hbotJ : ∀ j : J, botJ ≤ j)
    {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (Δ[n] : SSet.{v}) ⟶ (z ⟶[SSet.{v}] F.obj bot)) :
    simplicialJoinBifunctor.map (stdSimplex.map θ ×ₘ nerveMap ι.monotone.functor) ≫
        posetConeSimplex F bot hbot z σ =
      posetConeSimplex (ι.monotone.functor ⋙ F) botJ hbotJ z
        (stdSimplex.map θ ≫ σ ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
          (F.map (homOfLE (hbot (ι botJ))))) := by
  unfold posetConeSimplex
  have h1 : simplicialJoinBifunctor.map (stdSimplex.map θ ×ₘ nerveMap ι.monotone.functor) ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve n).hom ×ₘ 𝟙 (nerve I)) =
      simplicialJoinBifunctor.map ((stdSimplex.isoNerve m).hom ×ₘ 𝟙 (nerve J)) ≫
        simplicialJoinBifunctor.map
          (nerveMap θ.toOrderHom.uliftMap.monotone.functor ×ₘ nerveMap ι.monotone.functor) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (stdSimplex_isoNerve_naturality θ) (by simp))
  have h2 : simplicialJoinBifunctor.map
          (nerveMap θ.toOrderHom.uliftMap.monotone.functor ×ₘ nerveMap ι.monotone.functor) ≫
        (nervePosetJoinIso (ULift.{v} (Fin (n + 1))) I).inv =
      (nervePosetJoinIso (ULift.{v} (Fin (m + 1))) J).inv ≫
        nerveMap (posetJoinMap θ.toOrderHom.uliftMap ι).monotone.functor := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (nervePosetJoinIso_naturality θ.toOrderHom.uliftMap ι).symm
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h1,
    Category.assoc (simplicialJoinBifunctor.map ((stdSimplex.isoNerve m).hom ×ₘ 𝟙 (nerve J))),
    h2, Category.assoc, Category.assoc,
    Category.assoc (nervePosetJoinIso (ULift.{v} (Fin (m + 1))) J).inv,
    ← Category.assoc (nerveMap (posetJoinMap θ.toOrderHom.uliftMap ι).monotone.functor),
    flagNerve_naturality, Category.assoc, ← simplicialNerveFunctor.map_comp,
    posetConeFunctor_natural]

private theorem posetConeSimplex_inl {B : SmallSimplicialCategory.{v}} {I : Type v}
    [PartialOrder I] (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i)
    (z : B) {n : ℕ} (σ : (Δ[n] : SSet.{v}) ⟶ (z ⟶[SSet.{v}] F.obj bot)) :
    simplicialJoinInl (Δ[n] : SSet.{v}) (nerve I) ≫ posetConeSimplex F bot hbot z σ =
      SSet.const (coherentNerveVertex z) := by
  unfold posetConeSimplex
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    simplicialJoinInl_naturality, Category.assoc (stdSimplex.isoNerve n).hom,
    nervePosetJoinIso_inl, Category.assoc, Category.assoc,
    ← Category.assoc (nerveMap _), flagNerve_naturality, Category.assoc,
    ← simplicialNerveFunctor.map_comp]
  -- Factor `flagCategoryMap inl ≫ posetConeFunctor` through the terminal poset `ULift (Fin 1)`.
  let c0 : ULift.{v} (Fin (n + 1)) →o ULift.{v} (Fin 1) :=
    ⟨fun _ ↦ ULift.up 0, fun _ _ _ ↦ le_refl _⟩
  let constZ : EndpointChain.flagCategory (ULift.{v} (Fin 1)) ⟶ B :=
    { obj := fun _ ↦ z
      map := fun _ _ ↦ constToHom (eId SSet.{v} z) _
      map_id := fun _ ↦ by
        dsimp only [constToHom]
        rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique
          (eId SSet.{v} _ ≫ CartesianMonoidalCategory.toUnit _) (𝟙 (𝟙_ SSet.{v})), Category.id_comp]
      map_comp := fun _ _ _ ↦ by
        rw [constToHom_precomp]
        dsimp only [constToHom]
        rw [← tensorHom_comp_tensorHom_assoc, toUnit_tensor_toUnit, Category.assoc,
          eId_tensor_eId_comp] }
  have hfac : flagCategoryMap (show ULift.{v} (Fin (n + 1)) →o
        PosetJoin (ULift.{v} (Fin (n + 1))) I from ⟨PosetJoin.inl, fun _ _ h ↦ h⟩) ≫
      posetConeFunctor F bot hbot z σ = flagCategoryMap c0 ≫ constZ := by
    refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun _ _ ↦ ?_
    simp only [Category.comp_id, eqToHom_refl]
    change _ ≫ constToHom (eId SSet.{v} z) _ = _ ≫ constToHom (eId SSet.{v} z) _
    rw [constToHom_precomp, constToHom_precomp]
  rw [hfac, simplicialNerveFunctor.map_comp, ← Category.assoc (EndpointChain.flagNerve _),
    ← flagNerve_naturality, ← Category.assoc, ← Category.assoc]
  let g : (Δ[0] : SSet.{v}) ⟶ simplicialNerveFunctor.obj B :=
    (stdSimplex.isoNerve 0).hom ≫ EndpointChain.flagNerve (ULift.{v} (Fin 1)) ≫
      simplicialNerveFunctor.map constZ
  have hg : SSet.yonedaEquiv g = coherentNerveVertex z := by
    apply (coherentNerveVertexEquiv B).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
    rfl
  have hterm : ((stdSimplex.isoNerve n).hom ≫ nerveMap c0.monotone.functor) ≫
      (stdSimplex.isoNerve 0).inv = stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{v}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hgy : g = SSet.const (coherentNerveVertex z) := by
    apply SSet.yonedaEquiv.injective
    rw [hg, SSet.yonedaEquiv_const]
  calc (((stdSimplex.isoNerve n).hom ≫ nerveMap c0.monotone.functor) ≫
        EndpointChain.flagNerve (ULift.{v} (Fin 1))) ≫ simplicialNerveFunctor.map constZ
      = (((stdSimplex.isoNerve n).hom ≫ nerveMap c0.monotone.functor) ≫
          (stdSimplex.isoNerve 0).inv) ≫ g := by
        dsimp only [g]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{v}) ≫ SSet.const (coherentNerveVertex z) := by
        rw [hterm, hgy]
    _ = SSet.const (coherentNerveVertex z) := SSet.comp_const _ _

private theorem posetConeSimplex_inr {B : SmallSimplicialCategory.{v}} {I : Type v}
    [PartialOrder I] (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i)
    (z : B) {n : ℕ} (σ : (Δ[n] : SSet.{v}) ⟶ (z ⟶[SSet.{v}] F.obj bot)) :
    simplicialJoinInr (Δ[n] : SSet.{v}) (nerve I) ≫ posetConeSimplex F bot hbot z σ =
      nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B) := by
  unfold posetConeSimplex
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp, nervePosetJoinIso_inr,
    Category.assoc, ← Category.assoc (nerveMap _), flagNerve_naturality, Category.assoc,
    ← simplicialNerveFunctor.map_comp]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun i j ↦ ?_
  simp only [Category.comp_id, eqToHom_refl]
  by_cases hij : i.as ≤ j.as
  · have hs : s.obj i.as.down ≤ s.obj j.as.down := s.monotone hij
    change nerveMap _ ≫ nerveMap _ ≫ posetConeMap F bot hbot z σ
        ⟨PosetJoin.inr (s.obj i.as.down)⟩ ⟨PosetJoin.inr (s.obj j.as.down)⟩ =
      (ordinaryChainSimplex ((nerveMap F).app d s)).map i j
    dsimp only [posetConeMap]
    simp only [hs, ↓reduceDIte]
    dsimp only [constToHom, ordinaryChainSimplex, ordinaryChainHomMap]
    split_ifs with h
    · rw [← Category.assoc, ← Category.assoc]
      congr 1
    · exact (h hij).elim
  · apply SSet.hom_ext; intro e; apply ConcreteCategory.hom_ext; intro t
    exact False.elim (hij ((t.obj 0).left_le _ (t.obj 0).right))

/-- **Strict poset cone map** `(z ⟶[SSet] F.obj bot) ⟶ simplicialOvercategoryFiber (nerveMap F ≫ ordinaryToSimplicialNerve) (const (ν z))`. -/
private def posetConeOp {B : SmallSimplicialCategory.{v}} {I : Type v} [PartialOrder I]
    (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i) (z : B) :
    (z ⟶[SSet.{v}] F.obj bot) ⟶
      simplicialOvercategoryFiber (nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B))
        (SSet.const (coherentNerveVertex z)) where
  app d := TypeCat.ofHom fun σ ↦
    SSet.yonedaEquiv ((simplicialOvercategoryFiberHomEquiv _ _ (Δ[d.unop.len] : SSet.{v})).symm
      ⟨posetConeSimplex F bot hbot z (SSet.yonedaEquiv.symm σ),
        (posetConeSimplex_inl F bot hbot z _).trans (SSet.comp_const _ _).symm,
        posetConeSimplex_inr F bot hbot z _⟩)
  naturality d₁ d₂ f := by
    apply ConcreteCategory.hom_ext; intro σ
    let θ := f.unop
    have hMapYoneda : ∀ {X : SSet.{v}} (x : X.obj d₁),
        SSet.yonedaEquiv.symm (X.map f x) = stdSimplex.map θ ≫ SSet.yonedaEquiv.symm x := by
      intro X x
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      have h0 : SSet.yonedaEquiv (stdSimplex.map θ) =
          (stdSimplex.obj d₁.unop).map f (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d₁.unop))) := by
        change ((stdSimplex.map θ).app d₂) (stdSimplex.objEquiv.symm (𝟙 _)) = _
        simp only [θ, stdSimplex]
        apply ULift.ext
        exact (Category.id_comp θ).trans (Category.comp_id θ).symm
      rw [h0]
      have hnat := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm x).naturality f)
        (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d₁.unop)))
      change X.map f x = ((SSet.yonedaEquiv.symm x).app d₂)
        (((stdSimplex.obj d₁.unop).map f) (SSet.yonedaEquiv (𝟙 (stdSimplex.obj d₁.unop))))
      rw [← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply]
      exact congrArg (X.map f) (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) =
      SSet.yonedaEquiv.symm ((simplicialOvercategoryFiber _ _).map f (SSet.yonedaEquiv _))
    rw [Equiv.symm_apply_apply, hMapYoneda, Equiv.symm_apply_apply]
    apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryFiberHomEquiv_naturality, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    have hnat := posetConeSimplex_natural F bot hbot z OrderHom.id bot hbot θ
      (SSet.yonedaEquiv.symm σ)
    have hIdMap : nerveMap (OrderHom.id (α := I)).monotone.functor = 𝟙 (nerve I) :=
      nerveFunctor.map_id (Cat.of I)
    have hWhisk : eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
        (F.map (homOfLE (hbot bot))) = 𝟙 (z ⟶[SSet.{v}] F.obj bot) := by
      have hid : homOfLE (hbot bot) = 𝟙 bot := rfl
      rw [hid, F.map_id, eHomWhiskerLeft_id]
      rfl
    rw [hIdMap, hWhisk, Category.comp_id] at hnat
    have hσ' : SSet.yonedaEquiv.symm ((z ⟶[SSet.{v}] F.obj bot).map f σ) =
        stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ := hMapYoneda σ
    change posetConeSimplex F bot hbot z (SSet.yonedaEquiv.symm ((z ⟶[SSet.{v}] F.obj bot).map f σ)) = _
    rw [hσ']
    exact hnat.symm

/-- **Strict subposet restriction**: restricting `posetConeOp` along any monotone map `ι : J →o I`
with least element `botJ` is literally postcomposition in `B` by `F(bot ≤ ι botJ)` followed by
`posetConeOp` on `J`. -/
private theorem posetConeOp_restrict {B : SmallSimplicialCategory.{v}}
    {I J : Type v} [PartialOrder I] [PartialOrder J]
    (F : I ⥤ ForgetEnrichment SSet.{v} B) (bot : I) (hbot : ∀ i : I, bot ≤ i) (z : B)
    (ι : J →o I) (botJ : J) (hbotJ : ∀ j : J, botJ ≤ j) :
    posetConeOp F bot hbot z ≫
        simplicialOvercategoryFiberRestrict (nerveMap ι.monotone.functor)
          (by rw [← Category.assoc]; rfl) (SSet.const (coherentNerveVertex z)) =
      eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
          (F.map (homOfLE (hbot (ι botJ)))) ≫
        posetConeOp (ι.monotone.functor ⋙ F) botJ hbotJ z := by
  apply SSet.hom_ext; intro d; rcases d with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro σ
  let σHom := SSet.yonedaEquiv.symm σ
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm ((simplicialOvercategoryFiberRestrict (nerveMap ι.monotone.functor)
      (by rw [← Category.assoc]; rfl) (SSet.const (coherentNerveVertex z))).app (op ⦋n⦌)
      (SSet.yonedaEquiv _)) = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
  rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryFiberHomEquiv_restrict]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hnat := posetConeSimplex_natural F bot hbot z ι botJ hbotJ (𝟙 ⦋n⦌) σHom
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at hnat
  have hσ : σHom ≫ eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
        (F.map (homOfLE (hbot (ι botJ)))) =
      SSet.yonedaEquiv.symm ((eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
        (F.map (homOfLE (hbot (ι botJ))))).app (op ⦋n⦌) σ) :=
    SSet.yonedaEquiv_symm_comp _ _
  rw [hσ] at hnat
  exact hnat

/-- Constant functor from the one-element poset `ULift (Fin 1)` to an object `y` of `B`. -/
private def unitPosetFunctor {B : SmallSimplicialCategory.{v}} (y : B) :
    ULift.{v} (Fin 1) ⥤ ForgetEnrichment SSet.{v} B :=
  (CategoryTheory.Functor.const (ULift.{v} (Fin 1))).obj (ForgetEnrichment.of SSet.{v} y)

private theorem unitPosetFunctor_nerve_eq {B : SmallSimplicialCategory.{v}} (y : B) :
    (stdSimplex.isoNerve.{v} 0).hom ≫
        nerveMap (unitPosetFunctor y) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B) =
      SSet.const (coherentNerveVertex y) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply (coherentNerveVertexEquiv B).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  rfl

/-- Canonical isomorphism identifying the `ULift (Fin 1)` overcategory fiber with
`HigherToposTheory.rightMappingSpace (ν z) (ν y)`. -/
private def unitPosetFiberIso {B : SmallSimplicialCategory.{v}} (z y : B) :
    simplicialOvercategoryFiber
        (nerveMap (unitPosetFunctor y) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B))
        (SSet.const (coherentNerveVertex z)) ≅
      HigherToposTheory.rightMappingSpace (coherentNerveVertex z) (coherentNerveVertex y) where
  hom := simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{v} 0).hom
    (unitPosetFunctor_nerve_eq y) (SSet.const (coherentNerveVertex z))
  inv := simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{v} 0).inv
    (by
      rw [Iso.inv_comp_eq]
      exact (unitPosetFunctor_nerve_eq y).symm)
    (SSet.const (coherentNerveVertex z))
  hom_inv_id := by
    apply SSet.hom_ext; intro d; rcases d with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro s
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc,
      simplicialOvercategoryFiberHomEquiv_restrict, simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    simp [Iso.inv_hom_id, ← prod_id, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply SSet.hom_ext; intro d; rcases d with ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro s
    apply SSet.yonedaEquiv.symm.injective
    apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective
    apply Subtype.ext
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc,
      simplicialOvercategoryFiberHomEquiv_restrict, simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    simp [Iso.hom_inv_id, ← prod_id, CategoryTheory.Functor.map_id]

set_option maxHeartbeats 800000 in
/-- On the singleton poset `ULift (Fin 1)`, `posetConeOp` agrees strictly on the nose with
`homToNerve z y` (`CoherentNerveHomFibers`). -/
private theorem posetConeOp_unit_eq_homToNerve {B : SmallSimplicialCategory.{v}} (z y : B) :
    posetConeOp (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z ≫
        (unitPosetFiberIso z y).hom =
      homToNerve z y := by
  let V := coherentRealizationObjectsIso.{v}
  apply (cancel_mono (coherentNerveRightMappingIsoOfObjects z y).hom).1
  apply NatTrans.ext
  funext d
  rcases d with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro σ
  let σHom : (Δ[n] : SSet.{v}) ⟶ (z ⟶[SSet.{v}] y) := SSet.yonedaEquiv.symm σ
  let f : (Δ[n] : SSet.{v}) ⟶
      HigherToposTheory.rightMappingSpace (coherentNerveVertex z) (coherentNerveVertex y) :=
    σHom ≫ posetConeOp (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z ≫
      (unitPosetFiberIso z y).hom
  apply (rightMappingSingularSimplexEquiv V (z ⟶[SSet.{v}] y) ⦋n⦌).injective
  let := epi_weightZeroLeg.{v} n
  apply (cancel_epi (weightZeroLeg.{v} n)).1
  have hL : weightZeroLeg.{v} n ≫ rightMappingSingularSimplexEquiv V (z ⟶[SSet.{v}] y) ⦋n⦌
      (((posetConeOp (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z ≫
          (unitPosetFiberIso z y).hom ≫ (coherentNerveRightMappingIsoOfObjects z y).hom).app
        (op ⦋n⦌)) σ) =
      RightMappingComparison.homMap (coneFunctor z y f) (coneFunctor_zero z y f)
        (coneFunctor_last z y f) := by
    have hf : SSet.yonedaEquiv f =
        ((posetConeOp (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z ≫
          (unitPosetFiberIso z y).hom).app (op ⦋n⦌)) σ := by
      dsimp only [f]
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    change weightZeroLeg.{v} n ≫ rightMappingSingularSimplexEquiv V (z ⟶[SSet.{v}] y) ⦋n⦌
      ((coherentNerveRightMappingIsoOfObjects z y).hom.app (op ⦋n⦌)
        (((posetConeOp (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z ≫
          (unitPosetFiberIso z y).hom).app (op ⦋n⦌)) σ)) = _
    rw [← hf]
    exact coherentNerveRightMappingIsoOfObjects_coneFunctor z y f
  have hR : weightZeroLeg.{v} n ≫ rightMappingSingularSimplexEquiv V (z ⟶[SSet.{v}] y) ⦋n⦌
      (((homToNerve z y ≫ (coherentNerveRightMappingIsoOfObjects z y).hom).app (op ⦋n⦌)) σ) =
      MixedPathQuotient.chain (0 : Fin (n + 1)) ≫ subdivisionLastVertex.app ⦋n⦌ ≫ σHom := by
    have hMate : homToNerve z y ≫ (coherentNerveRightMappingIsoOfObjects z y).hom =
        (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
          (z ⟶[SSet.{v}] y) := by
      unfold homToNerve
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hMate]
    have hProj : rightMappingSingularSimplexEquiv V (z ⟶[SSet.{v}] y) ⦋n⦌
        (((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
          (z ⟶[SSet.{v}] y)).app (op ⦋n⦌) σ) =
        (rightMappingCoherentWeightProjection V coherentRealizationStdSimplexIso
          coherentRightMapping_preserves).app ⦋n⦌ ≫ σHom := by
      have h1 := rightMappingRealizationProjection_generator V coherentRealizationStdSimplexIso
        coherentRightMapping_preserves σHom
      have h2 : rightMappingSingularSimplexEquiv V (z ⟶[SSet.{v}] y) ⦋n⦌
          (((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
            (z ⟶[SSet.{v}] y)).app (op ⦋n⦌) σ) =
          (rightMappingRealizationStdSimplexIso coherentRealization V).inv.app ⦋n⦌ ≫
            rightMappingRealization.map σHom ≫ coherentRightMappingProjection.app (z ⟶[SSet.{v}] y) := by
        rw [← coherentRightMappingCounit_generator, ← SSet.yonedaEquiv_symm_comp,
          CategoryTheory.Functor.map_comp, Category.assoc, projectionMate_counit]
        rfl
      exact h2.trans h1
    exact (congrArg (weightZeroLeg.{v} n ≫ ·) hProj).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ σHom) (rightMappingCoherentWeightProjection_mixed V
        coherentRealizationStdSimplexIso coherentRightMapping_preserves (0 : Fin (n + 1)))))
  refine (Eq.trans ?_ (hL.trans (Eq.trans ?_ hR.symm)))
  · rw [Category.assoc]
  -- Now prove `homMap (coneFunctor z y f) = chain 0 ≫ subdivisionLastVertex ≫ σHom`!
  let ordToJoin : ULift.{v} (Fin (n + 2)) →o
      PosetJoin (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1)) :=
    ⟨fun i ↦ if h : i.down.val < n + 1 then PosetJoin.inl (ULift.up ⟨i.down.val, h⟩)
      else PosetJoin.inr (ULift.up 0), by
      intro i j hij
      dsimp only
      split_ifs with hi hj hj
      · exact hij
      · exact trivial
      · exact absurd (Nat.lt_of_le_of_lt hij hj) hi
      · exact le_refl _⟩
  have hCone : coneFunctor z y f =
      EndpointChain.fromOrdinal ordToJoin ≫
      posetConeFunctor (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z σHom := by
    have hProbe : (coneProbe z y f).val =
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve n).hom ×ₘ (stdSimplex.isoNerve 0).hom) ≫
          (nervePosetJoinIso (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1))).inv ≫
          EndpointChain.flagNerve (PosetJoin (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1))) ≫
          simplicialNerveFunctor.map
            (posetConeFunctor (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z σHom) := by
      dsimp only [coneProbe, f]
      rw [rightMappingSpaceHomEquiv_val]
      change (simplicialOvercategoryFiberHomEquiv _ _ _
        ((σHom ≫ posetConeOp (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z) ≫
          (unitPosetFiberIso z y).hom)).val = _
      dsimp only [unitPosetFiberIso]
      rw [simplicialOvercategoryFiberHomEquiv_restrict]
      have hEval : (simplicialOvercategoryFiberHomEquiv _ _ _
          (σHom ≫ posetConeOp (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z)).val =
          posetConeSimplex (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z σHom := by
        have h1 : σHom ≫ posetConeOp (unitPosetFunctor y) (ULift.up 0)
              (fun i ↦ Fin.zero_le i.down) z =
            SSet.yonedaEquiv.symm ((posetConeOp (unitPosetFunctor y) (ULift.up 0)
              (fun i ↦ Fin.zero_le i.down) z).app (op ⦋n⦌) σ) :=
          SSet.yonedaEquiv_symm_comp _ _
        rw [h1]
        dsimp only [posetConeOp, TypeCat.ofHom_apply]
        rw [Equiv.symm_apply_apply]
        erw [Equiv.apply_symm_apply]
        rfl
      erw [hEval]
      unfold posetConeSimplex
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
      have hProd : ((𝟙 (Δ[n] : SSet.{v}) ×ₘ (stdSimplex.isoNerve.{v} 0).hom) ≫
            ((stdSimplex.isoNerve.{v} n).hom ×ₘ 𝟙 (nerve (ULift.{v} (Fin 1))))) =
          ((stdSimplex.isoNerve.{v} n).hom ×ₘ (stdSimplex.isoNerve.{v} 0).hom) := by
        apply Prod.ext
        · exact Category.id_comp _
        · exact Category.comp_id _
      rw [hProd]
      simp only [Category.assoc]
    dsimp only [coneFunctor, coneNerveSimplex, join₀]
    rw [hProbe]
    have hJoinOrd : (simplicialJoinStdIso.{v} n 0).inv ≫
          simplicialJoinBifunctor.map ((stdSimplex.isoNerve n).hom ×ₘ (stdSimplex.isoNerve 0).hom) ≫
          (nervePosetJoinIso (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1))).inv =
        (stdSimplex.isoNerve (n + 1)).hom ≫ nerveMap ordToJoin.monotone.functor := by
      rw [Iso.inv_comp_eq]
      -- Both sides are maps `simplicialJoin Δ[n] Δ[0] ⟶ nerve (PosetJoin ...)`.
      -- Since `PosetJoin` is a partial order, two maps into `nerve (PosetJoin ...)` agree iff
      -- they agree on 0-simplices (vertices); and `simplicialJoinInl`/`simplicialJoinInr` cover
      -- all 0-simplices of `simplicialJoin Δ[n] Δ[0]`!
      have hVert (f₁ f₂ : simplicialJoin (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) ⟶
            nerve (PosetJoin (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1))))
          (hL : simplicialJoinInl (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ f₁ =
            simplicialJoinInl (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ f₂)
          (hR : simplicialJoinInr (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ f₁ =
            simplicialJoinInr (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) ≫ f₂) : f₁ = f₂ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply nerve.ext_of_isThin; funext i
        -- Reduce vertex `i` of `s` to a 0-simplex `v : (simplicialJoin Δ[n] Δ[0]) _⦋0⦌`
        let α : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop i
        have hObj (g : simplicialJoin (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) ⟶
            nerve (PosetJoin (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1)))) :
            (g.app d s).obj i = (g.app (op ⦋0⦌) ((simplicialJoin Δ[n] Δ[0]).map α.op s)).obj 0 := by
          have hn := ConcreteCategory.congr_hom (g.naturality α.op) s
          exact (congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hn).symm
        rw [hObj f₁, hObj f₂]
        let v := (simplicialJoin (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v})).map α.op s
        -- Every 0-simplex of `simplicialJoin Δ[n] Δ[0]` comes from `inl` or `inr` via `simplicialJoinStdIso`:
        let k := stdSimplex.obj₀Equiv ((simplicialJoinStdIso.{v} n 0).hom.app (op ⦋0⦌) v)
        by_cases hk : k.val < n + 1
        · have hv : v = (simplicialJoinInl (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v})).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm ⟨k.val, hk⟩) := by
            have hEq : (simplicialJoinStdIso.{v} n 0).hom.app (op ⦋0⦌) v =
                (simplicialJoinStdIso.{v} n 0).hom.app (op ⦋0⦌)
                  ((simplicialJoinInl (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v})).app (op ⦋0⦌)
                    (stdSimplex.obj₀Equiv.symm ⟨k.val, hk⟩)) := by
              have hInlApp := ConcreteCategory.congr_hom
                (NatTrans.congr_app (simplicialJoinStdIso_inl (p := n) (q := 0)) (op ⦋0⦌))
                (stdSimplex.obj₀Equiv.symm ⟨k.val, hk⟩)
              change _ = ((simplicialJoinInl (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) ≫
                (simplicialJoinStdIso.{v} n 0).hom).app (op ⦋0⦌))
                (stdSimplex.obj₀Equiv.symm ⟨k.val, hk⟩)
              rw [hInlApp]
              apply stdSimplex.obj₀Equiv.injective
              apply Fin.ext
              rfl
            have hIso := congrArg (fun t ↦ (simplicialJoinStdIso.{v} n 0).inv.app (op ⦋0⦌) t) hEq
            have hCancel (x : (simplicialJoin (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v})) _⦋0⦌) :
                (simplicialJoinStdIso.{v} n 0).inv.app (op ⦋0⦌)
                  ((simplicialJoinStdIso.{v} n 0).hom.app (op ⦋0⦌) x) = x :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (simplicialJoinStdIso.{v} n 0).hom_inv_id (op ⦋0⦌)) x
            rw [hCancel, hCancel] at hIso
            exact hIso
          change (f₁.app (op ⦋0⦌) v).obj 0 = (f₂.app (op ⦋0⦌) v).obj 0
          rw [hv]
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm ⟨k.val, hk⟩)
          exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) h1
        · have hk' : k.val = n + 1 := by omega
          have hv : v = (simplicialJoinInr (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v})).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := by
            have hEq : (simplicialJoinStdIso.{v} n 0).hom.app (op ⦋0⦌) v =
                (simplicialJoinStdIso.{v} n 0).hom.app (op ⦋0⦌)
                  ((simplicialJoinInr (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v})).app (op ⦋0⦌)
                    (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) := by
              have hInrApp := ConcreteCategory.congr_hom
                (NatTrans.congr_app (simplicialJoinStdIso_inr (p := n) (q := 0)) (op ⦋0⦌))
                (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
              change _ = ((simplicialJoinInr (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v}) ≫
                (simplicialJoinStdIso.{v} n 0).hom).app (op ⦋0⦌))
                (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
              rw [hInrApp]
              apply stdSimplex.obj₀Equiv.injective
              apply Fin.ext
              exact hk'
            have hIso := congrArg (fun t ↦ (simplicialJoinStdIso.{v} n 0).inv.app (op ⦋0⦌) t) hEq
            have hCancel (x : (simplicialJoin (Δ[n] : SSet.{v}) (Δ[0] : SSet.{v})) _⦋0⦌) :
                (simplicialJoinStdIso.{v} n 0).inv.app (op ⦋0⦌)
                  ((simplicialJoinStdIso.{v} n 0).hom.app (op ⦋0⦌) x) = x :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (simplicialJoinStdIso.{v} n 0).hom_inv_id (op ⦋0⦌)) x
            rw [hCancel, hCancel] at hIso
            exact hIso
          change (f₁.app (op ⦋0⦌) v).obj 0 = (f₂.app (op ⦋0⦌) v).obj 0
          rw [hv]
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
          exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) h1
      apply hVert
      · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, nervePosetJoinIso_inl,
          ← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inl]
        have hnat := stdSimplex_isoNerve_naturality.{v} (m := n) (n := n + 1)
          (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)
        rw [hnat, Category.assoc]
        congr 1
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply nerve.ext_of_isThin; funext i
        change PosetJoin.inl (s.obj i) =
          ordToJoin (ULift.up ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom (s.obj i).down))
        have hlt : ((AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom (s.obj i).down).val < n + 1 :=
          (s.obj i).down.isLt
        dsimp only [ordToJoin, OrderHom.coe_mk]
        split_ifs with h
        · rfl
        · exact (h hlt).elim
      · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, nervePosetJoinIso_inr,
          ← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inr]
        have hnat := stdSimplex_isoNerve_naturality.{v} (m := 0) (n := n + 1)
          (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)
        rw [hnat, Category.assoc]
        congr 1
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
        apply nerve.ext_of_isThin; funext i
        change PosetJoin.inr (s.obj i) =
          ordToJoin (ULift.up ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom (s.obj i).down))
        have hnlt : ¬ ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom (s.obj i).down).val < n + 1 := by
          change ¬ (n + 1 + ((s.obj i).down).val) < n + 1
          omega
        dsimp only [ordToJoin, OrderHom.coe_mk]
        split_ifs with h
        · exact (hnlt h).elim
        · exact congrArg PosetJoin.inr (ULift.ext (Fin.eq_zero _))
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc (simplicialJoinStdIso.{v} n 0).inv, hJoinOrd,
      Category.assoc, Category.assoc, ← Category.assoc (nerveMap _),
      flagNerve_naturality, Category.assoc, ← simplicialNerveFunctor.map_comp]
    have hOrdId : SSet.yonedaEquiv ((stdSimplex.isoNerve.{v} (n + 1)).hom ≫
          EndpointChain.flagNerve (ULift.{v} (Fin (n + 2))) ≫
          simplicialNerveFunctor.map (flagCategoryMap ordToJoin)) =
        EndpointChain.fromOrdinal ordToJoin := by
      refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun i j ↦ ?_
      simp only [Category.comp_id, eqToHom_refl]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply nerve.ext_of_isThin; funext k
      apply EndpointChain.ext; intro x
      change x ∈ (((EndpointChain.ofPath (s.obj k)).map OrderHom.id).map ordToJoin).chain.finset ↔
        x ∈ ((EndpointChain.ofPath (s.obj k)).map ordToJoin).chain.finset
      simp only [EndpointChain.mem_map, EndpointChain.mem_ofPath, OrderHom.id_coe, _root_.id_eq]
      exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩,
        by rintro ⟨t, ht, rfl⟩; exact ⟨t, ⟨t, ht, rfl⟩, rfl⟩⟩
    rw [simplicialNerveFunctor.map_comp, ← Category.assoc (EndpointChain.flagNerve _),
      ← Category.assoc (stdSimplex.isoNerve (n + 1)).hom, SSet.yonedaEquiv_comp, hOrdId]
    rfl
  have hHomEq : ∀ {G₁ G₂ : cosimplicialThickening.obj ⦋n + 1⦌ ⟶ B} (h : G₁ = G₂)
      (h0 : G₁.obj (ordinalZero (n + 1)) = z) (h1 : G₁.obj (enrichedOrdinalLast (n + 1)) = y),
      RightMappingComparison.homMap G₁ h0 h1 =
        RightMappingComparison.homMap G₂ (h ▸ h0) (h ▸ h1) := by
    rintro _ _ rfl _ _; rfl
  rw [hHomEq hCone]
  have hWhisk : eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
      ((unitPosetFunctor y).map (homOfLE (Fin.zero_le (0 : Fin 1)))) = 𝟙 (z ⟶[SSet.{v}] y) :=
    eHomWhiskerLeft_id SSet.{v} (ForgetEnrichment.of SSet.{v} z) (ForgetEnrichment.of SSet.{v} y)
  have hObj0 : (EndpointChain.fromOrdinal ordToJoin).obj (ordinalZero (n + 1)) =
      ⟨PosetJoin.inl (ULift.up (0 : Fin (n + 1)))⟩ := by
    change EndpointChain.Point.mk (ordToJoin (ULift.up 0)) = _
    simp [ordToJoin]
  have hObj1 : (EndpointChain.fromOrdinal ordToJoin).obj (enrichedOrdinalLast (n + 1)) =
      ⟨PosetJoin.inr (ULift.up (0 : Fin 1))⟩ := by
    change EndpointChain.Point.mk (ordToJoin (ULift.up (Fin.last (n + 1)))) = _
    simp [ordToJoin]
  have hCompMap : RightMappingComparison.homMap
        (EndpointChain.fromOrdinal ordToJoin ≫
          posetConeFunctor (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z σHom)
        (hCone ▸ coneFunctor_zero z y f) (hCone ▸ coneFunctor_last z y f) =
      (EndpointChain.fromOrdinal ordToJoin).map (ordinalZero (n + 1)) (enrichedOrdinalLast (n + 1)) ≫
        eqToHom (by rw [hObj0, hObj1]) ≫
        (posetConeFunctor (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z σHom).map
          ⟨PosetJoin.inl (ULift.up (0 : Fin (n + 1)))⟩ ⟨PosetJoin.inr (ULift.up (0 : Fin 1))⟩ := by
    let F₁ := EndpointChain.fromOrdinal ordToJoin
    let G₁ := posetConeFunctor (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z σHom
    have key : ∀ {p0 p1 : EndpointChain.flagCategory
          (PosetJoin (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1)))}
        (h0 : p0 = ⟨PosetJoin.inl (ULift.up (0 : Fin (n + 1)))⟩)
        (h1 : p1 = ⟨PosetJoin.inr (ULift.up (0 : Fin 1))⟩)
        (hz : G₁.obj p0 = z) (hy : G₁.obj p1 = y),
        G₁.map p0 p1 ≫ eqToHom (by rw [hz, hy]; rfl) =
          eqToHom (by rw [h0, h1]) ≫ G₁.map ⟨PosetJoin.inl (ULift.up (0 : Fin (n + 1)))⟩
            ⟨PosetJoin.inr (ULift.up (0 : Fin 1))⟩ := by
      rintro _ _ rfl rfl hz hy
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    unfold RightMappingComparison.homMap
    change F₁.map _ _ ≫ G₁.map (F₁.obj _) (F₁.obj _) ≫ eqToHom _ = _
    rw [key hObj0 hObj1 (by rw [hObj0]; rfl) (by rw [hObj1]; rfl)]
  rw [hCompMap]
  change (EndpointChain.fromOrdinal ordToJoin).map _ _ ≫ eqToHom _ ≫
      nerveMap (maxLeftOrderHom (ULift.up (0 : Fin (n + 1))) (ULift.up (0 : Fin 1))).monotone.functor ≫
      (stdSimplex.isoNerve n).inv ≫ σHom ≫
      eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
        ((unitPosetFunctor y).map (homOfLE (Fin.zero_le (0 : Fin 1)))) =
    MixedPathQuotient.chain (0 : Fin (n + 1)) ≫ subdivisionLastVertex.app ⦋n⦌ ≫ σHom
  rw [hWhisk, Category.comp_id, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← Category.assoc]
  congr 1
  rw [subdivisionLastVertex, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  apply nerve.ext_of_isThin; funext i
  let eHom : ((EndpointChain.fromOrdinal ordToJoin).obj (ordinalZero (n + 1)) ⟶[SSet.{v}]
      (EndpointChain.fromOrdinal ordToJoin).obj (enrichedOrdinalLast (n + 1))) ⟶
      ((⟨PosetJoin.inl (ULift.up (0 : Fin (n + 1)))⟩ :
        EndpointChain.flagCategory (PosetJoin (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1)))) ⟶[SSet.{v}]
       ⟨PosetJoin.inr (ULift.up (0 : Fin 1))⟩) :=
    eqToHom (by rw [hObj0, hObj1])
  have hmem : ∀ (x), x ∈ ((((EndpointChain.fromOrdinal ordToJoin).map (ordinalZero (n + 1))
        (enrichedOrdinalLast (n + 1)) ≫ eHom).app d s).obj i).chain.finset ↔
      ∃ t ∈ (s.obj i).I, ordToJoin t = x := by
    intro x
    have key : ∀ {a₁ a₂ b₁ b₂ : EndpointChain.flagCategory
          (PosetJoin (ULift.{v} (Fin (n + 1))) (ULift.{v} (Fin 1)))}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (c : (a₁ ⟶[SSet.{v}] b₁).obj d),
        (((eqToHom (by rw [ha, hb]) : (a₁ ⟶[SSet.{v}] b₁) ⟶ (a₂ ⟶[SSet.{v}] b₂)).app d c).obj i).chain.finset =
          (c.obj i).chain.finset := by
      rintro _ _ _ _ rfl rfl c; simp
    change x ∈ ((eHom.app d (((EndpointChain.fromOrdinal ordToJoin).map (ordinalZero (n + 1))
        (enrichedOrdinalLast (n + 1))).app d s)).obj i).chain.finset ↔ _
    rw [key hObj0 hObj1]
    exact EndpointChain.mem_image ordToJoin (ordinalZero (n + 1)) (enrichedOrdinalLast (n + 1))
      (s.obj i) x
  change maxLeft ((((EndpointChain.fromOrdinal ordToJoin).map (ordinalZero (n + 1))
      (enrichedOrdinalLast (n + 1)) ≫ eHom).app d s).obj i) =
    subdivisionMaximum n (MixedPathQuotient.pathPrefix (s.obj i))
  apply le_antisymm
  · change (leftSupport _).max' _ ≤
      (MixedPathQuotient.pathPrefix (s.obj i)).finset.max'
        (MixedPathQuotient.pathPrefix (s.obj i)).nonempty
    apply Finset.max'_le
    intro k hk
    rw [mem_leftSupport, hmem] at hk
    rcases hk with ⟨t, ht, hEq⟩
    dsimp only [ordToJoin, OrderHom.coe_mk] at hEq
    split_ifs at hEq with hlt
    · have hk' : k = ULift.up ⟨t.down.val, hlt⟩ :=
        Sum.inl.inj (congrArg PosetJoin.toSum hEq) |>.symm
      rw [hk']
      apply Finset.le_max'
      rw [MixedPathQuotient.mem_prefix]
      have ht' : ULift.up (⟨t.down.val, hlt⟩ : Fin (n + 1)).castSucc = t := by
        apply ULift.ext; apply Fin.ext; rfl
      rwa [ht']
    · cases congrArg PosetJoin.toSum hEq
  · change (MixedPathQuotient.pathPrefix (s.obj i)).finset.max'
        (MixedPathQuotient.pathPrefix (s.obj i)).nonempty ≤ (leftSupport _).max' _
    apply Finset.max'_le
    intro k hk
    rcases k with ⟨k⟩
    rw [MixedPathQuotient.mem_prefix] at hk
    apply Finset.le_max'
    rw [mem_leftSupport, hmem]
    exact ⟨ULift.up k.castSucc, hk, by simp [ordToJoin]; omega⟩

/-- On the singleton poset `ULift (Fin 1)`, `posetConeOp` is a categorical equivalence whenever
`N(B)` is a quasicategory and `(z ⟶[SSet] y)` is a Kan complex. -/
private theorem categoricalEquivalences_posetConeOp_unit {B : SmallSimplicialCategory.{v}}
    [(simplicialNerveFunctor.obj B).Quasicategory] (z y : B) [(z ⟶[SSet.{v}] y).KanComplex] :
    categoricalEquivalences
      (posetConeOp (unitPosetFunctor y) (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z) := by
  have h := posetConeOp_unit_eq_homToNerve z y
  have hHom : categoricalEquivalences (homToNerve z y) := categoricalEquivalences_homToNerve z y
  rw [← h] at hHom
  have hInv : categoricalEquivalences (unitPosetFiberIso z y).inv :=
    categoricalEquivalences.of_isIso _
  have hComp := categoricalEquivalences.comp_mem _ _ hHom hInv
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hComp

end PosetCones

/-! ### Section 4a: Twisted section-classifying data for `etaleSliceFunctor` -/

section SliceSectionClassifying

open SliceClassification

private theorem isInverseImageFunctor_of_categoricalEquivalences_local {A B : SSet.{u + 1}}
    (hA : IsInfinityTopos.{u, u + 1} A) [B.Quasicategory] {e : A ⟶ B} (he : categoricalEquivalences e) :
    IsInverseImageFunctor e := by
  have := hA.quasicategory_ambient
  exact (isInverseImageFunctor_iff_isLTopMorphism hA e).2 (isLTopMorphism_of_categoricalEquivalence he)

private theorem exists_edge_of_coherentCylinder_app {A B : SSet.{u + 1}} [B.Quasicategory]
    {f g : A ⟶ B} (H : A ⊗ coherentIso.{u + 1} ⟶ B)
    (h₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = f)
    (h₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = g) :
    ∃ (K : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ B)
      (hK0 : SSet.ι₀ ≫ K = f) (hK1 : SSet.ι₁ ≫ K = g),
      ∀ a : A _⦋0⦌,
        let e : Edge (f.app (op ⦋0⦌) a) (g.app (op ⦋0⦌) a) :=
          Edge.mk (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K))
            (by
              rw [delta_yonedaEquiv_local, ← Category.assoc]
              have hpt : stdSimplex.δ (1 : Fin 2) ≫
                  lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const a ≫ SSet.ι₀ := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [SSet.ι₀, SSet.comp_const]
                · simp [SSet.ι₀]
                  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
                  apply stdSimplex.obj₀Equiv.injective; rfl
              rw [hpt, Category.assoc, hK0, SSet.const_comp, SSet.yonedaEquiv_const])
            (by
              rw [delta_yonedaEquiv_local, ← Category.assoc]
              have hpt : stdSimplex.δ (0 : Fin 2) ≫
                  lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const a ≫ SSet.ι₁ := by
                apply CartesianMonoidalCategory.hom_ext
                · simp [SSet.ι₁, SSet.comp_const]
                · simp [SSet.ι₁]
                  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
                  apply stdSimplex.obj₀Equiv.injective; rfl
              rw [hpt, Category.assoc, hK1, SSet.const_comp, SSet.yonedaEquiv_const])
        IsIso (homMk e) := by
  let K : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ B :=
    (A ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H
  have hK0 : SSet.ι₀ ≫ K = f := by
    dsimp only [K]; rw [← Category.assoc]
    have hL : SSet.ι₀ ≫ (A ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) =
        lift (𝟙 A) (SSet.const coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp only [SSet.ι₀, Category.assoc, lift_snd_assoc, whiskerLeft_snd,
          SSet.const_comp, lift_snd]
        have h1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge =
            SSet.const coherentIso.x₀ := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
          exact coherentIso.hom.src_eq
        have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hδ1, SSet.const_comp] at h1
        have hv : (SSet.yonedaEquiv.symm coherentIso.hom.edge).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ :=
          (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h1).trans
            (SSet.yonedaEquiv_const _))
        exact congrArg SSet.const hv
    rw [hL, h₀]
  have hK1 : SSet.ι₁ ≫ K = g := by
    dsimp only [K]; rw [← Category.assoc]
    have hL : SSet.ι₁ ≫ (A ◁ SSet.yonedaEquiv.symm coherentIso.hom.edge) =
        lift (𝟙 A) (SSet.const coherentIso.x₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp only [SSet.ι₁, Category.assoc, lift_snd_assoc, whiskerLeft_snd,
          SSet.const_comp, lift_snd]
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge =
            SSet.const coherentIso.x₁ := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const, ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]
          exact coherentIso.hom.tgt_eq
        have hδ0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hδ0, SSet.const_comp] at h1
        have hv : (SSet.yonedaEquiv.symm coherentIso.hom.edge).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁ :=
          (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h1).trans
            (SSet.yonedaEquiv_const _))
        exact congrArg SSet.const hv
    rw [hL, h₁]
  refine ⟨K, hK0, hK1, fun a ↦ ?_⟩
  dsimp only
  have : coherentIso.{u + 1}.KanComplex := coherentIso_kanComplex
  have hIsoCoh : IsIso (homMk coherentIso.hom.{u + 1}) :=
    (homotopyCategory_isGroupoid_of_kanComplex (X := coherentIso.{u + 1})).all_isIso _
  let m : coherentIso.{u + 1} ⟶ B := lift (SSet.const a) (𝟙 _) ≫ H
  have hm : SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ m =
      lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K := by
    dsimp only [m, K]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have hImg : IsIso (homMk (coherentIso.hom.map m)) :=
    inferInstanceAs (IsIso ((mapHomotopyCategory m).map (homMk coherentIso.hom.{u + 1})))
  have hEdgeEq : (coherentIso.hom.map m).edge =
      SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K) := by
    change m.app (op ⦋1⦌) coherentIso.hom.edge = _
    rw [← hm, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have key {x y x' y' : B _⦋0⦌} (k : Edge x y) (k' : Edge x' y') (hk : k.edge = k'.edge)
      (hi : IsIso (homMk k)) : IsIso (homMk k') := by
    obtain rfl : x = x' := by rw [← k.src_eq, hk, k'.src_eq]
    obtain rfl : y = y' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
    obtain rfl := Edge.ext hk; exact hi
  exact key _ _ hEdgeEq hImg

set_option maxHeartbeats 600000 in

/-- For every object `U` of `X`, the slice structure map `p_U : X ⟶ C_U` of `etaleSliceFunctor hX`
exhibits `C_U` as a classifying ∞-topos for sections of the twisted object `U' = b_X⁻¹(U)`, in the
exact sense that `lTopSectionEvaluation hp_U δ_U ho_U Z` is a categorical equivalence for every
∞-topos `Z`. -/
private theorem exists_twistedSectionClassifying_etaleSliceFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ (b_X b_X_inv : X ⟶ X),
      categoricalEquivalences b_X ∧ categoricalEquivalences b_X_inv ∧
      AreHomotopic (b_X_inv ≫ b_X) (𝟙 X) ∧ AreHomotopic (b_X ≫ b_X_inv) (𝟙 X) ∧
      ∀ U : X _⦋0⦌,
        let U' := b_X_inv.app (op ⦋0⦌) U
        let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
          (op ⦋0⦌) (sliceBaseOpVertex U))
        let hC_U : IsInfinityTopos.{u, u + 1} C_U.1 :=
          (mem_LTop_vertex_iff _).1 ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι).app
            (op ⦋0⦌) (sliceBaseOpVertex U)).2
        let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
        let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
        have hDomU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1)).1 = X := by
          have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
            congrArg Subtype.val eL_U.src_eq
          exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
            (vertexEquiv_lTopVertex (LTopStrict.of hX)))
        have hCodU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1)).1 = C_U.1 := by
          have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
              (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
          have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1 =
              ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
            congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
          exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
        let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
        ∃ (hp_U : IsInverseImageFunctor p_U) (o_U : C_U.1 _⦋0⦌) (ho_U : IsFinal C_U.1 o_U)
          (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')),
          ∀ Z : LTopStrict.{u},
            categoricalEquivalences (lTopSectionEvaluation (X := LTopStrict.of hX)
              (A := LTopStrict.of hC_U) hp_U δ_U ho_U Z) := by
  have := hX.quasicategory_ambient
  obtain ⟨b_X, hb_X, hSlice⟩ := exists_globalSliceIdentification_etaleSliceFunctor hX
  obtain ⟨b_X_inv, hb_X_inv, hb1, hb2⟩ := exists_homotopyInverse' hb_X
  have hb_inv_L : IsInverseImageFunctor b_X_inv :=
    isInverseImageFunctor_of_categoricalEquivalences_local hX hb_X_inv
  refine ⟨b_X, b_X_inv, hb_X, hb_X_inv, hb2, hb1, fun U ↦ ?_⟩
  dsimp only
  let U' := b_X_inv.app (op ⦋0⦌) U
  let C_U := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
    (op ⦋0⦌) (sliceBaseOpVertex U))
  have hC_U : IsInfinityTopos.{u, u + 1} C_U.1 :=
    (mem_LTop_vertex_iff _).1 ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex U)).2
  have := C_U.2
  let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
  have hDomU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1)).1 = X := by
    have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
      congrArg Subtype.val eL_U.src_eq
    exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
      (vertexEquiv_lTopVertex (LTopStrict.of hX)))
  have hCodU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1)).1 = C_U.1 := by
    have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
        (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
    have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1 =
        ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  let p_U : X ⟶ C_U.1 := eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU
  have hp_U : IsInverseImageFunctor p_U := by
    have hEt : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage eL_U) :=
      (EtaleSliceFunctor.edge_mem_lTopEt_iff eL_U).1 (undercategoryVertexEdge (etaleVertex hX) vU).edge.2
    obtain ⟨φ, hφ_eq, -⟩ := hEt
    have hInvRaw : IsInverseImageFunctor (lTopEdgeInverseImage eL_U) :=
      hφ_eq.symm ▸ IsInverseImageFunctor.of_geometricMorphism φ
    have key : ∀ {A B : SSet.{u + 1}} (hA : A = X) (hB : B = C_U.1) (f : A ⟶ B),
        IsInverseImageFunctor f → IsInverseImageFunctor (eqToHom hA.symm ≫ f ≫ eqToHom hB) := by
      rintro A B rfl rfl f hf; simpa using hf
    exact key hDomU hCodU (lTopEdgeInverseImage eL_U) hInvRaw
  obtain ⟨d_U, π_U, hd_U, hπ_U, hComm⟩ := hSlice U
  have hSl : IsInfinityTopos.{u, u + 1} (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    π_U.sourceTopos
  have := hSl.quasicategory_ambient
  obtain ⟨d_U_inv, hd_U_inv, hd1, hd2⟩ := exists_homotopyInverse' hd_U
  have hd_inv_L : IsInverseImageFunctor d_U_inv :=
    isInverseImageFunctor_of_categoricalEquivalences_local hSl hd_U_inv
  have hEq : AreHomotopic (b_X_inv ≫ p_U) (π_U.inverseImage ≫ d_U_inv) := by
    have h1 : AreHomotopic (b_X_inv ≫ p_U) ((b_X_inv ≫ p_U) ≫ (d_U ≫ d_U_inv)) := by
      have h := hd1.symm.comp_left (b_X_inv ≫ p_U)
      rwa [Category.comp_id] at h
    have h2 : AreHomotopic ((b_X_inv ≫ p_U) ≫ (d_U ≫ d_U_inv))
        ((b_X_inv ≫ b_X) ≫ (π_U.inverseImage ≫ d_U_inv)) := by
      have hA := (hComm.comp_left b_X_inv).comp_right d_U_inv
      simpa only [p_U, Category.assoc] using hA
    have h3 : AreHomotopic ((b_X_inv ≫ b_X) ≫ (π_U.inverseImage ≫ d_U_inv))
        (π_U.inverseImage ≫ d_U_inv) := by
      have h := hb2.comp_right (π_U.inverseImage ≫ d_U_inv)
      rwa [Category.id_comp] at h
    exact h1.trans (h2.trans h3)
  obtain ⟨Hcoh, hH0, hH1⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hEq)
  obtain ⟨K, hK0, hK1, hKIso⟩ := exists_edge_of_coherentCylinder_app Hcoh hH0 hH1
  obtain ⟨η_U, hη_U⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ_U
  let α_U := sliceUnitSection η_U
  let o_U : C_U.1 _⦋0⦌ := d_U_inv.app (op ⦋0⦌) (overcategoryVertex (Edge.id U))
  have ho_U : IsFinal C_U.1 o_U := hd_inv_L.isFinal (isFinal_overcategoryVertex_id U)
  let hU : Edge (p_U.app (op ⦋0⦌) U') (d_U_inv.app (op ⦋0⦌) (π_U.inverseImage.app (op ⦋0⦌) U)) :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const U) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K))
      (by
        rw [delta_yonedaEquiv_local, ← Category.assoc]
        have hpt : stdSimplex.δ (1 : Fin 2) ≫
            lift (SSet.const U) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const U ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₀, SSet.comp_const]
          · simp [SSet.ι₀]
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hpt, Category.assoc, hK0, SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
      (by
        rw [delta_yonedaEquiv_local, ← Category.assoc]
        have hpt : stdSimplex.δ (0 : Fin 2) ≫
            lift (SSet.const U) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const U ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [SSet.ι₁, SSet.comp_const]
          · simp [SSet.ι₁]
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hpt, Category.assoc, hK1, SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
  have hhU_iso : IsIso (homMk hU) := hKIso U
  obtain ⟨δ_U, hδ_U⟩ := exists_edge_of_homotopyCategory_hom
    (homMk (α_U.map d_U_inv) ≫ inv (homMk hU))
  have hRel : homMk δ_U ≫ homMk hU = homMk (Edge.id o_U) ≫ homMk (α_U.map d_U_inv) := by
    rw [hδ_U, Category.assoc, IsIso.inv_hom_id, Category.comp_id, HomotopyCategory.homMk_id,
      Category.id_comp]
  obtain ⟨σ_U, hσ_U⟩ := exists_square_of_comp_eq δ_U (Edge.id o_U) hU (α_U.map d_U_inv) hRel
  refine ⟨hp_U, o_U, ho_U, δ_U, fun Z ↦ ?_⟩
  have hZ := Z.property
  have := hZ.quasicategory_ambient
  have := quasicategory_inverseImageFunctors X Z.val.1
  have := quasicategory_inverseImageFunctors C_U.1 Z.val.1
  have := quasicategory_inverseImageFunctors
    (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) Z.val.1
  have : (sectionPairs U' Z.val.1).Quasicategory := quasicategory_sectionPairs hZ U'
  have : (sectionPairs U Z.val.1).Quasicategory := quasicategory_sectionPairs hZ U
  have hEvU' : inverseImageRestriction hb_inv_L Z.val.1 ≫ inverseImageEvaluation U Z.val.1 =
      inverseImageEvaluation U' Z.val.1 := by
    have hPre : (pre b_X_inv).app Z.val.1 ≫ evalAtVertex U Z.val.1 = evalAtVertex U' Z.val.1 := by
      have h : uncurry ((pre b_X_inv).app Z.val.1) =
          (b_X_inv ▷ ((ihom X).obj Z.val.1)) ≫ (ihom.ev X).app Z.val.1 := by
        rw [← Category.id_comp ((pre b_X_inv).app Z.val.1), uncurry_pre_app, uncurry_id_eq_ev]
      rw [comp_evalAtVertex, h, ← Category.id_comp (evalAtVertex U' Z.val.1),
        comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp, U']
      · simp
    dsimp only [inverseImageEvaluation]
    rw [← Category.assoc, inverseImageRestriction_ι, Category.assoc, hPre]
  let ePairs : sectionPairs U' Z.val.1 ⟶ sectionPairs U Z.val.1 :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ inverseImageRestriction hb_inv_L Z.val.1)
      (by rw [Category.assoc, hEvU', pullback.condition])
  have hePairs_cat : categoricalEquivalences ePairs := by
    have hPb : IsPullback ePairs (pullback.snd _ _) (pullback.snd _ _)
        (inverseImageRestriction hb_inv_L Z.val.1) := by
      refine ⟨⟨pullback.lift_snd _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ pullback.lift (s.fst ≫ pullback.fst _ _) s.snd (by
          rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc,
            hEvU']))
        (fun s ↦ by apply pullback.hom_ext <;> simp [ePairs, s.condition])
        (fun s ↦ pullback.lift_snd _ _ _)
        (fun s m hm1 hm2 ↦ by
          apply pullback.hom_ext
          · rw [pullback.lift_fst, ← hm1, Category.assoc, pullback.lift_fst]
          · rw [pullback.lift_snd, hm2])⟩⟩
    have hLF := isLeftFibration_sectionPairs_snd hZ U
    have hRestr : categoricalEquivalences (inverseImageRestriction hb_inv_L Z.val.1) :=
      categoricalEquivalences_inverseImageRestriction hX hX hb_X_inv hb_inv_L
    rw [← hPb.isoPullback_hom_fst]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (isCategoricalEquivalence_pullback_fst_of_leftFibration hLF
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hRestr)).categoricalEquivalences
  have hSecSlice : categoricalEquivalences (sectionComparison (.of_geometricMorphism π_U)
      α_U (isFinal_overcategoryVertex_id U) Z.val.1) :=
    categoricalEquivalences_sectionComparison_slice hX π_U η_U hη_U α_U rfl
      (isFinal_overcategoryVertex_id U) hZ
  have hRestrD : categoricalEquivalences (inverseImageRestriction hd_inv_L Z.val.1) :=
    categoricalEquivalences_inverseImageRestriction hSl hC_U hd_U_inv hd_inv_L
  have hHomPairs : AreHomotopic
      (sectionComparison hp_U δ_U ho_U Z.val.1 ≫ ePairs)
      (inverseImageRestriction hd_inv_L Z.val.1 ≫
        sectionComparison (.of_geometricMorphism π_U) α_U (isFinal_overcategoryVertex_id U) Z.val.1) := by
    let T := (inverseImageFunctors C_U.1 Z.val.1 : SSet.{u + 1})
    let evT : C_U.1 ⟶ (ihom T).obj Z.val.1 := swapFamily (inverseImageFunctors C_U.1 Z.val.1).ι
    have hSwPre {V : SSet.{u + 1}} (f : V ⟶ C_U.1) :
        (inverseImageFunctors C_U.1 Z.val.1).ι ≫ (pre f).app Z.val.1 = swapFamily (f ≫ evT) := by
      have h1 : swapFamily (f ≫ evT) = swapFamily evT ≫ (pre f).app Z.val.1 :=
        (swapFamily_pre f evT).symm
      rw [h1, show swapFamily evT = (inverseImageFunctors C_U.1 Z.val.1).ι from
        swapFamily_swapFamily _]
    refine areHomotopic_sectionPairs hZ (swapCylinder (K ≫ evT)) (swapCylinder (σ_U ≫ evT))
      ?_ ?_ ?_ ?_ ?_ fun t a ↦ ?_
    · dsimp only [ePairs]
      rw [Category.assoc, Category.assoc, pullback.lift_snd_assoc, Category.assoc,
        inverseImageRestriction_ι, ← Category.assoc (sectionComparison hp_U δ_U ho_U Z.val.1),
        sectionComparison_snd, inverseImageRestriction_ι_assoc, ← NatTrans.comp_app, ← pre_map,
        hSwPre]
      exact (ι₀_swapCylinder (K ≫ evT)).trans (congrArg swapFamily (by rw [← Category.assoc, hK0]))
    · rw [Category.assoc, Category.assoc, sectionComparison_snd_assoc,
        inverseImageRestriction_ι, ← Category.assoc (inverseImageRestriction hd_inv_L Z.val.1),
        inverseImageRestriction_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, hSwPre]
      exact (ι₁_swapCylinder (K ≫ evT)).trans (congrArg swapFamily (by rw [← Category.assoc, hK1]))
    · dsimp only [ePairs]
      rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc,
        ← Category.assoc (sectionComparison hp_U δ_U ho_U Z.val.1), sectionComparison_fst,
        inverseImagePointedEvaluation_ι, hSwPre]
      exact (ι₀_swapCylinder (σ_U ≫ evT)).trans (congrArg swapFamily
        (by rw [← Category.assoc]; exact congrArg (· ≫ evT) hσ_U.left.symm))
    · rw [Category.assoc, Category.assoc, sectionComparison_fst_assoc,
        inverseImagePointedEvaluation_ι, ← Category.assoc (inverseImageRestriction hd_inv_L Z.val.1),
        inverseImageRestriction_ι, Category.assoc, ← NatTrans.comp_app, ← pre_map, hSwPre]
      exact (ι₁_swapCylinder (σ_U ≫ evT)).trans (congrArg swapFamily
        (by rw [← Category.assoc, SSet.yonedaEquiv_symm_comp]; exact congrArg (· ≫ evT) hσ_U.right.symm))
    · refine (swapCylinder_comp_evaluation (σ_U ≫ evT) (stdSimplex.obj₀Equiv.symm 1)).trans
        (Eq.trans ?_ (swapCylinder_comp_evaluation (K ≫ evT) U).symm)
      apply congrArg uncurry
      calc lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ_U ≫ evT
          = (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ_U) ≫ evT :=
            (Category.assoc _ _ _).symm
        _ = (lift (SSet.const U) (𝟙 Δ[1]) ≫ K) ≫ evT :=
            congrArg (· ≫ evT) (hσ_U.bottom.symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _))
        _ = lift (SSet.const U) (𝟙 Δ[1]) ≫ K ≫ evT := Category.assoc _ _ _
    · let ea : Edge ((b_X_inv ≫ p_U).app (op ⦋0⦌) a)
          ((π_U.inverseImage ≫ d_U_inv).app (op ⦋0⦌) a) :=
        Edge.mk (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K))
        (by
          rw [delta_yonedaEquiv_local, ← Category.assoc]
          have hpt : stdSimplex.δ (1 : Fin 2) ≫
              lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const a ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀, SSet.comp_const]
            · simp [SSet.ι₀]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
              apply stdSimplex.obj₀Equiv.injective; rfl
          rw [hpt, Category.assoc, hK0, SSet.const_comp, SSet.yonedaEquiv_const])
        (by
          rw [delta_yonedaEquiv_local, ← Category.assoc]
          have hpt : stdSimplex.δ (0 : Fin 2) ≫
              lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.const a ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁, SSet.comp_const]
            · simp [SSet.ι₁]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
              apply stdSimplex.obj₀Equiv.injective; rfl
          rw [hpt, Category.assoc, hK1, SSet.const_comp, SSet.yonedaEquiv_const])
      have : IsIso (homMk ea) := hKIso a
      let ψ : C_U.1 ⟶ Z.val.1 := evT ≫ evalAtVertex t Z.val.1
      refine ⟨_, _, ea.map ψ, inferInstanceAs (IsIso ((mapHomotopyCategory ψ).map (homMk ea))), ?_⟩
      refine Eq.trans ?_ (swapCylinder_evaluation (K ≫ evT) t a).symm
      rw [show SSet.yonedaEquiv.symm (ea.map ψ).edge = SSet.yonedaEquiv.symm ea.edge ≫ ψ from
        (SSet.yonedaEquiv_symm_comp ea.edge ψ).symm]
      have hea : SSet.yonedaEquiv.symm ea.edge = lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K :=
        Equiv.symm_apply_apply SSet.yonedaEquiv _
      rw [hea]
      simp only [ψ, Category.assoc]
  have hSecU : categoricalEquivalences (sectionComparison hp_U δ_U ho_U Z.val.1) := by
    have hRHS : categoricalEquivalences (inverseImageRestriction hd_inv_L Z.val.1 ≫
        sectionComparison (.of_geometricMorphism π_U) α_U (isFinal_overcategoryVertex_id U) Z.val.1) :=
      categoricalEquivalences.comp_mem _ _ hRestrD hSecSlice
    have hLHS : categoricalEquivalences (sectionComparison hp_U δ_U ho_U Z.val.1 ≫ ePairs) :=
      categoricalEquivalences_of_areHomotopic hHomPairs.symm hRHS
    exact categoricalEquivalences.of_postcomp _ ePairs hePairs_cat hLHS
  have := equivalenceCore_kanComplex (sectionPairs U' Z.val.1)
  have := equivalenceCore_kanComplex (inverseImageFunctors C_U.1 Z.val.1 : SSet.{u + 1})
  have hCore : categoricalEquivalences (equivalenceCoreMap (sectionComparison hp_U δ_U ho_U Z.val.1)) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hSecU)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_uliftFunctor_map hCore)

end SliceSectionClassifying

/-! ### Section 4b: Iterated overcategories and the square poset `SqPoset` -/

section IteratedSliceAndSqPoset

/-- The edge `Δ[1] ⟶ C` represented by a vertex `y` of `C_{/a}` (with target `a`). -/
private abbrev overcategoryVertexEdgeMap {C : SSet.{v}} {a : C _⦋0⦌}
    (y : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    (Δ[1] : SSet.{v}) ⟶ C :=
  (simplicialJoinStdIso.{v} 0 0).inv ≫ (simplicialOvercategoryVertexEquiv (SSet.const a) y).val

private theorem δ_zero_overcategoryVertexEdgeMap {C : SSet.{v}} {a : C _⦋0⦌}
    (y : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ overcategoryVertexEdgeMap y = SSet.const a := by
  dsimp only [overcategoryVertexEdgeMap]
  rw [← Category.assoc]
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    exact congrArg stdSimplex.map (by decide)
  rw [h0]
  exact (simplicialOvercategoryVertexEquiv (SSet.const a) y).property

/-- **Iterated overcategory isomorphism**: `(C_{/a})_{/y} ≅ C_{/e_y}` strictly over `C_{/a}`
(via `simplicialJoinAssocIso` and `simplicialJoinStdIso 0 0`). -/
private def iteratedOvercategoryIso {C : SSet.{v}} {a : C _⦋0⦌}
    (y : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶
      simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C)) ≅
      simplicialOvercategory (overcategoryVertexEdgeMap y) := by
  let e_y := overcategoryVertexEdgeMap y
  let toJoin (T : SSet.{v}) :
      simplicialJoin T (Δ[1] : SSet.{v}) ≅
        simplicialJoin (simplicialJoin T (Δ[0] : SSet.{v})) (Δ[0] : SSet.{v}) :=
    (simplicialJoinBifunctor.mapIso
      (show (T, (Δ[1] : SSet.{v})) ≅ (T, simplicialJoin (Δ[0] : SSet.{v}) Δ[0]) from
        { hom := (𝟙 T, (simplicialJoinStdIso.{v} 0 0).inv)
          inv := (𝟙 T, (simplicialJoinStdIso.{v} 0 0).hom)
          hom_inv_id := Prod.ext (Category.id_comp _) (Iso.inv_hom_id _)
          inv_hom_id := Prod.ext (Category.id_comp _) (Iso.hom_inv_id _) })) ≪≫
      (simplicialJoinAssocIso T (Δ[0] : SSet.{v}) Δ[0]).symm
  have toJoin_nat {T T' : SSet.{v}} (f : T' ⟶ T) :
      simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ (toJoin T).hom =
        (toJoin T').hom ≫
          simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ×ₘ 𝟙 Δ[0]) := by
    dsimp only [toJoin, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    have h1 : (f ×ₘ 𝟙 (Δ[1] : SSet.{v})) ≫ (𝟙 T ×ₘ (simplicialJoinStdIso.{v} 0 0).inv) =
        (𝟙 T' ×ₘ (simplicialJoinStdIso.{v} 0 0).inv) ≫ (f ×ₘ 𝟙 _) := by
      apply Prod.ext <;> simp
    rw [h1, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc]
    have hNat := simplicialJoinAssocIso_naturality f (𝟙 (Δ[0] : SSet.{v})) (𝟙 (Δ[0] : SSet.{v}))
    rw [simplicialJoin_map_id] at hNat
    exact (Iso.eq_inv_comp _).2 hNat.symm
  have toJoin_inr (T : SSet.{v}) :
      simplicialJoinInr T (Δ[1] : SSet.{v}) ≫ (toJoin T).hom =
        (simplicialJoinStdIso.{v} 0 0).inv ≫
          simplicialJoinBifunctor.map (simplicialJoinInr T (Δ[0] : SSet.{v}) ×ₘ 𝟙 Δ[0]) := by
    dsimp only [toJoin, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq]
    exact (mapInr_simplicialJoinAssocIso_hom T Δ[0] Δ[0]).symm
  let eqv (T : SSet.{v}) :
      (T ⟶ simplicialOvercategory (SSet.const y)) ≃ (T ⟶ simplicialOvercategory e_y) :=
    { toFun := fun f ↦
        let g := simplicialOvercategoryHomEquiv (SSet.const y) T f
        let h := simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0]) g.val
        (simplicialOvercategoryHomEquiv e_y T).symm ⟨(toJoin T).hom ≫ h.val, by
          rw [← Category.assoc, toJoin_inr, Category.assoc]
          have hg := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (SSet.const a) Δ[0] k).val)
            g.property
          rw [simplicialOvercategoryHomEquiv_naturality] at hg
          rw [hg]
          have hC : (SSet.const y : (Δ[0] : SSet.{v}) ⟶ _) = SSet.yonedaEquiv.symm y :=
            SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
          rw [hC, ← simplicialOvercategoryVertexEquiv_apply_val]⟩
      invFun := fun f' ↦
        let h' := simplicialOvercategoryHomEquiv e_y T f'
        let h : simplicialJoin (simplicialJoin T (Δ[0] : SSet.{v})) (Δ[0] : SSet.{v}) ⟶ C :=
          (toJoin T).inv ≫ h'.val
        have ha : simplicialJoinInr (simplicialJoin T (Δ[0] : SSet.{v})) Δ[0] ≫ h = SSet.const a := by
          dsimp only [h]
          rw [← Category.assoc]
          have hInr : simplicialJoinInr (simplicialJoin T (Δ[0] : SSet.{v})) Δ[0] ≫ (toJoin T).inv =
              stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr T (Δ[1] : SSet.{v}) := by
            rw [Iso.comp_inv_eq, Category.assoc, toJoin_inr, ← Category.assoc]
            have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
                simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
              rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
              exact congrArg stdSimplex.map (by decide)
            rw [h0, simplicialJoinInr_naturality, Category.id_comp]
          rw [hInr, Category.assoc, h'.property]
          exact δ_zero_overcategoryVertexEdgeMap y
        let g : simplicialJoin T (Δ[0] : SSet.{v}) ⟶ simplicialOvercategory (SSet.const a) :=
          (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])).symm ⟨h, ha⟩
        (simplicialOvercategoryHomEquiv (SSet.const y) T).symm ⟨g, by
          apply (simplicialOvercategoryHomEquiv (SSet.const a) Δ[0]).injective
          apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]
          dsimp only [g]
          rw [Equiv.apply_symm_apply]
          dsimp only [h]
          have hStep : simplicialJoinBifunctor.map (simplicialJoinInr T (Δ[0] : SSet.{v}) ×ₘ 𝟙 Δ[0]) ≫
              (toJoin T).inv = (simplicialJoinStdIso.{v} 0 0).hom ≫ simplicialJoinInr T Δ[1] := by
            rw [Iso.comp_inv_eq, Category.assoc, toJoin_inr, Iso.hom_inv_id_assoc]
          rw [← Category.assoc, hStep, Category.assoc, h'.property]
          have hC : (SSet.const y : (Δ[0] : SSet.{v}) ⟶ _) = SSet.yonedaEquiv.symm y :=
            SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
          rw [hC, ← simplicialOvercategoryVertexEquiv_apply_val]
          dsimp only [e_y, overcategoryVertexEdgeMap]
          rw [Iso.hom_inv_id_assoc]⟩
      left_inv := fun f ↦ by
        apply (simplicialOvercategoryHomEquiv (SSet.const y) T).injective
        apply Subtype.ext
        refine (congrArg Subtype.val (Equiv.apply_symm_apply
          (simplicialOvercategoryHomEquiv (SSet.const y) T) _)).trans ?_
        apply (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])).injective
        apply Subtype.ext
        refine (congrArg Subtype.val (Equiv.apply_symm_apply
          (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])) _)).trans ?_
        have h2 := congrArg Subtype.val (Equiv.apply_symm_apply
          (simplicialOvercategoryHomEquiv e_y T)
          ⟨(toJoin T).hom ≫ (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])
              (simplicialOvercategoryHomEquiv (SSet.const y) T f).val).val, by
            rw [← Category.assoc, toJoin_inr, Category.assoc]
            have hg := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (SSet.const a) Δ[0] k).val)
              (simplicialOvercategoryHomEquiv (SSet.const y) T f).property
            rw [simplicialOvercategoryHomEquiv_naturality] at hg
            rw [hg]
            have hC : (SSet.const y : (Δ[0] : SSet.{v}) ⟶ _) = SSet.yonedaEquiv.symm y :=
              SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply])
            rw [hC, ← simplicialOvercategoryVertexEquiv_apply_val]⟩)
        exact (congrArg ((toJoin T).inv ≫ ·) h2).trans (Iso.inv_hom_id_assoc _ _)
      right_inv := fun f' ↦ by
        apply (simplicialOvercategoryHomEquiv e_y T).injective
        apply Subtype.ext
        dsimp only
        refine (congrArg Subtype.val (Equiv.apply_symm_apply
          (simplicialOvercategoryHomEquiv e_y T) _)).trans ?_
        let h' := simplicialOvercategoryHomEquiv e_y T f'
        let h := (toJoin T).inv ≫ h'.val
        have ha : simplicialJoinInr (simplicialJoin T (Δ[0] : SSet.{v})) Δ[0] ≫ h = SSet.const a := by
          dsimp only [h]
          rw [← Category.assoc]
          have hInr : simplicialJoinInr (simplicialJoin T (Δ[0] : SSet.{v})) Δ[0] ≫ (toJoin T).inv =
              stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr T (Δ[1] : SSet.{v}) := by
            rw [Iso.comp_inv_eq, Category.assoc, toJoin_inr, ← Category.assoc]
            have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
                simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
              rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
              exact congrArg stdSimplex.map (by decide)
            rw [h0, simplicialJoinInr_naturality, Category.id_comp]
          rw [hInr, Category.assoc, h'.property]
          exact δ_zero_overcategoryVertexEdgeMap y
        let g : simplicialJoin T (Δ[0] : SSet.{v}) ⟶ simplicialOvercategory (SSet.const a) :=
          (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])).symm ⟨h, ha⟩
        have h1 (hg : simplicialJoinInr T (Δ[0] : SSet.{v}) ≫ g = SSet.const y) :
            (simplicialOvercategoryHomEquiv (SSet.const y) T
              ((simplicialOvercategoryHomEquiv (SSet.const y) T).symm ⟨g, hg⟩)).val = g :=
          congrArg Subtype.val (Equiv.apply_symm_apply
            (simplicialOvercategoryHomEquiv (SSet.const y) T) ⟨g, hg⟩)
        have h2 : (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0]) g).val = h :=
          congrArg Subtype.val (Equiv.apply_symm_apply
            (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin T Δ[0])) ⟨h, ha⟩)
        exact (congrArg ((toJoin T).hom ≫ ·)
          ((congrArg (fun u ↦ (simplicialOvercategoryHomEquiv (SSet.const a)
            (simplicialJoin T Δ[0]) u).val) (h1 _)).trans h2)).trans (Iso.hom_inv_id_assoc _ _) }
  have eqv_nat : ∀ {T T' : SSet.{v}} (k : T' ⟶ T)
      (f : T ⟶ simplicialOvercategory (SSet.const y)),
      k ≫ eqv T f = eqv T' (k ≫ f) := by
    intro T T' k f
    apply (simplicialOvercategoryHomEquiv e_y T').injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [eqv, Equiv.coe_fn_mk]
    refine (congrArg (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[1]) ≫ ·)
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _))).trans ?_
    refine Eq.trans ?_ (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).symm
    rw [← Category.assoc, toJoin_nat, Category.assoc]
    congr 1
    have h1 := simplicialOvercategoryHomEquiv_naturality (SSet.const y) k f
    have h2 := simplicialOvercategoryHomEquiv_naturality (SSet.const a)
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[0]))
      (simplicialOvercategoryHomEquiv (SSet.const y) T f).val
    rw [← h2, ← h1]
  exact
    { hom := eqv _ (𝟙 _)
      inv := (eqv _).symm (𝟙 _)
      hom_inv_id := by
        apply (eqv _).injective
        rw [← eqv_nat, Equiv.apply_symm_apply, Category.comp_id]
      inv_hom_id := by
        rw [eqv_nat, Category.comp_id, Equiv.apply_symm_apply] }

private theorem iteratedOvercategoryIso_hom_restrict {C : SSet.{v}} {a : C _⦋0⦌}
    (y : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    (iteratedOvercategoryIso y).hom ≫
        simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
          (δ_zero_overcategoryVertexEdgeMap y) =
      simplicialOvercategoryProjection (SSet.const y) := by
  let P := simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{v}) ⟶
    simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C))
  apply (simplicialOvercategoryHomEquiv (SSet.const a) P).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp (simplicialOvercategoryProjection _),
    simplicialOvercategoryProjection_homEquiv, simplicialOvercategoryHomEquiv_naturality]
  have hHom : (simplicialOvercategoryHomEquiv (overcategoryVertexEdgeMap y) P
      (iteratedOvercategoryIso y).hom).val =
      (simplicialJoinBifunctor.map (𝟙 P ×ₘ (simplicialJoinStdIso.{v} 0 0).inv) ≫
        (simplicialJoinAssocIso P (Δ[0] : SSet.{v}) Δ[0]).inv) ≫
        (simplicialOvercategoryHomEquiv (SSet.const a) (simplicialJoin P Δ[0])
          (simplicialOvercategoryHomEquiv (SSet.const y) P (𝟙 P)).val).val := by
    dsimp only [iteratedOvercategoryIso, Equiv.coe_fn_mk]
    exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  rw [hHom, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  congr 1
  have h0 : (𝟙 P ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ (𝟙 P ×ₘ (simplicialJoinStdIso.{v} 0 0).inv) =
      𝟙 P ×ₘ simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
    apply Prod.ext
    · exact Category.id_comp _
    · change stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0]
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
  rw [h0, Iso.comp_inv_eq]
  exact (mapInl_simplicialJoinAssocIso_hom P (Δ[0] : SSet.{v}) Δ[0]).symm

/-- The 4-element square poset `ULift.{v} (Fin 2 × Fin 2)` with least element `(0, 0)`. -/
private abbrev SqPoset : Type v := ULift.{v} (Fin 2 × Fin 2)

private abbrev sqBot : SqPoset.{v} := ULift.up (0, 0)
private abbrev sqTopRight : SqPoset.{v} := ULift.up (0, 1)
private abbrev sqBotLeft : SqPoset.{v} := ULift.up (1, 0)
private abbrev sqTop : SqPoset.{v} := ULift.up (1, 1)

private theorem sqBot_le (p : SqPoset.{v}) : sqBot ≤ p :=
  show (0, 0) ≤ p.down from ⟨Fin.zero_le p.down.1, Fin.zero_le p.down.2⟩

/-- Isomorphism `nerve SqPoset ≅ Δ[1] ⊗ Δ[1]`. -/
private def nerveSqPosetIso : nerve SqPoset.{v} ≅ (Δ[1] : SSet.{v}) ⊗ Δ[1] where
  hom := lift
    (nerveMap (OrderHom.mk (fun p : SqPoset.{v} ↦ ULift.up p.down.1)
      (fun _ _ h ↦ Prod.le_def.1 h |>.1)).monotone.functor ≫ (stdSimplex.isoNerve.{v} 1).inv)
    (nerveMap (OrderHom.mk (fun p : SqPoset.{v} ↦ ULift.up p.down.2)
      (fun _ _ h ↦ Prod.le_def.1 h |>.2)).monotone.functor ≫ (stdSimplex.isoNerve.{v} 1).inv)
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun xy ↦
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up (((stdSimplex.objEquiv xy.1).toOrderHom i),
            ((stdSimplex.objEquiv xy.2).toOrderHom i)))
          (fun i ↦ homOfLE (show ((stdSimplex.objEquiv xy.1).toOrderHom i.castSucc,
              (stdSimplex.objEquiv xy.2).toOrderHom i.castSucc) ≤
              ((stdSimplex.objEquiv xy.1).toOrderHom i.succ,
              (stdSimplex.objEquiv xy.2).toOrderHom i.succ) from
            Prod.le_def.2
              ⟨(stdSimplex.objEquiv xy.1).toOrderHom.monotone (Nat.le_succ i.val),
               (stdSimplex.objEquiv xy.2).toOrderHom.monotone (Nat.le_succ i.val)⟩))
      naturality := fun d₁ d₂ f ↦ by
        ext ⟨x, y⟩ <;> rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply nerve.ext_of_isThin; funext i
    apply ULift.ext; apply Prod.ext <;> rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
      funext i; rfl
    · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
      funext i; rfl

/-- Inclusion of the edge `(0, 0) ≤ (0, 1)` into `SqPoset`. -/
private def sqPosetOrderP : ULift.{v} (Fin 2) →o SqPoset.{v} where
  toFun i := ULift.up (0, i.down)
  monotone' _ _ h := Prod.le_def.2 ⟨le_rfl, h⟩

/-- Inclusion of the edge `(0, 1) ≤ (1, 1)` into `SqPoset`. -/
private def sqPosetOrderU : ULift.{v} (Fin 2) →o SqPoset.{v} where
  toFun i := ULift.up (i.down, 1)
  monotone' _ _ h := Prod.le_def.2 ⟨h, le_rfl⟩

/-- Inclusion of the edge `(1, 0) ≤ (1, 1)` into `SqPoset`. -/
private def sqPosetOrderD : ULift.{v} (Fin 2) →o SqPoset.{v} where
  toFun i := ULift.up (1, i.down)
  monotone' _ _ h := Prod.le_def.2 ⟨le_rfl, h⟩

/-- The simplicial map `Δ[1] ⟶ nerve SqPoset` selecting `(0, 0) → (0, 1)`. -/
private abbrev sqPosetInclP : (Δ[1] : SSet.{v}) ⟶ nerve SqPoset.{v} :=
  (stdSimplex.isoNerve.{v} 1).hom ≫ nerveMap sqPosetOrderP.monotone.functor

/-- The simplicial map `Δ[1] ⟶ nerve SqPoset` selecting `(0, 1) → (1, 1)`. -/
private abbrev sqPosetInclU : (Δ[1] : SSet.{v}) ⟶ nerve SqPoset.{v} :=
  (stdSimplex.isoNerve.{v} 1).hom ≫ nerveMap sqPosetOrderU.monotone.functor

/-- The simplicial map `Δ[1] ⟶ nerve SqPoset` selecting `(1, 0) → (1, 1)`. -/
private abbrev sqPosetInclD : (Δ[1] : SSet.{v}) ⟶ nerve SqPoset.{v} :=
  (stdSimplex.isoNerve.{v} 1).hom ≫ nerveMap sqPosetOrderD.monotone.functor

/-- `sqPosetInclP : Δ[1] ⟶ nerve SqPoset` is left anodyne (it corresponds to `{0} × Δ[1] ↪ Δ[1] × Δ[1]`). -/
private theorem isLeftAnodyne_sqPosetInclP : IsLeftAnodyne (sqPosetInclP.{v}) := by
  rw [isLeftAnodyne_iff_leftAnodyneExtensions]
  let lIso : (Δ[1] : SSet.{v}) ≅ (Δ[0] : SSet.{v}) ⊗ Δ[1] :=
    { hom := lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Δ[1])
      inv := snd (Δ[0] : SSet.{v}) Δ[1]
      hom_inv_id := lift_snd _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp }
  have hFactor : sqPosetInclP.{v} ≫ nerveSqPosetIso.{v}.hom =
      lIso.hom ≫ (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{v})) := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [lIso, nerveSqPosetIso, sqPosetInclP]
      simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
      funext i; rfl
    · dsimp only [lIso, nerveSqPosetIso, sqPosetInclP]
      simp only [Category.assoc, lift_snd, whiskerRight_snd]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
      funext i; rfl
  have hLeft0 : leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
    have hInitN : IsInitial (nerve (ULift.{v} (Fin 2))) (nerveEquiv.symm (ULift.up (0 : Fin 2))) :=
      (isInitial_nerve_iff_nonempty_isInitial (ULift.up (0 : Fin 2))).2
        ⟨Limits.IsInitial.ofUniqueHom (fun x ↦ homOfLE (ULift.up_le.2 (Fin.zero_le x.down)))
          (fun _ _ ↦ Subsingleton.elim _ _)⟩
    have hLN : leftAnodyneExtensions (SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2))) :
        (Δ[0] : SSet.{v}) ⟶ nerve (ULift.{v} (Fin 2))) :=
      hInitN.leftAnodyneExtensions_point
    have hEq : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
        SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2))) ≫ (stdSimplex.isoNerve.{v} 1).inv := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.obj₀Equiv.injective; rfl
    rw [hEq]
    exact leftFibrations.llp.comp_mem _ _ hLN (leftFibrations.llp.of_isIso _)
  have hWhisker : leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{v})) := by
    let sq := Functor.PushoutObjObj.ofIsInitialRight (curriedTensor SSet)
      (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1])
      (initial.to (Δ[1] : SSet.{v})) initialIsInitial
    change leftFibrations.llp _
    refine (leftFibrations.llp.arrow_mk_iso_iff ?_).1
      (leftAnodyneExtensions_cartesianPushoutProduct hLeft0 sq.flipTensor)
    exact Arrow.isoMk (Iso.refl _) (β_ _ _)
  have hComp : leftAnodyneExtensions (sqPosetInclP.{v} ≫ nerveSqPosetIso.{v}.hom) := by
    rw [hFactor]
    have : IsIso lIso.hom := lIso.isIso_hom
    exact leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso _) hWhisker
  have hEq : sqPosetInclP.{v} = (sqPosetInclP.{v} ≫ nerveSqPosetIso.{v}.hom) ≫ nerveSqPosetIso.{v}.inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hEq]
  exact leftFibrations.llp.comp_mem _ _ hComp (leftFibrations.llp.of_isIso _)

/-- The 3-element cospan subposet `{(0,1), (1,0), (1,1)} ⊆ SqPoset`. -/
private abbrev LPoset : Type v := {p : SqPoset.{v} // p ≠ sqBot}

private def lPosetToSq : LPoset.{v} →o SqPoset.{v} where
  toFun p := p.1
  monotone' _ _ h := h

private def lPosetOrderU : ULift.{v} (Fin 2) →o LPoset.{v} where
  toFun i := ⟨ULift.up (i.down, 1), fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun x ↦ x.down.2) h)⟩
  monotone' _ _ h := ⟨h, le_rfl⟩

private def lPosetOrderD : ULift.{v} (Fin 2) →o LPoset.{v} where
  toFun i := ⟨ULift.up (1, i.down), fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun x ↦ x.down.1) h)⟩
  monotone' _ _ h := ⟨le_rfl, h⟩

private abbrev lPosetInclU : (Δ[1] : SSet.{v}) ⟶ nerve LPoset.{v} :=
  (stdSimplex.isoNerve.{v} 1).hom ≫ nerveMap lPosetOrderU.monotone.functor

private abbrev lPosetInclD : (Δ[1] : SSet.{v}) ⟶ nerve LPoset.{v} :=
  (stdSimplex.isoNerve.{v} 1).hom ≫ nerveMap lPosetOrderD.monotone.functor

/-- `nerve LPoset` is the pushout of `Δ[1] ←(δ₀)-- Δ[0] --(δ₀)--> Δ[1]`. -/
private theorem isPushout_nerveLPoset :
    IsPushout (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1])
      (stdSimplex.δ (0 : Fin 2)) lPosetInclU.{v} lPosetInclD.{v} := by
  have hw : stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU.{v} =
      stdSimplex.δ (0 : Fin 2) ≫ lPosetInclD.{v} := by
    apply SSet.yonedaEquiv.injective
    apply nerve.ext_of_isThin; funext i
    apply Subtype.ext; apply ULift.ext; fin_cases i; rfl
  have hDec (d : SimplexCategoryᵒᵖ) (s : (nerve LPoset.{v}).obj d) :
      (∀ i, (s.obj i).1.down.2 = 1) ∨ (∀ i, (s.obj i).1.down.1 = 1) := by
    by_cases h : ∀ i, (s.obj i).1.down.2 = 1
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      have h10 : (s.obj i₀).1.down = (1, 0) := by
        rcases hval : (s.obj i₀).1.down with ⟨a, b⟩
        fin_cases a <;> fin_cases b
        · exact ((s.obj i₀).2 (ULift.ext hval)).elim
        · exact (hi₀ (by rw [hval]; rfl)).elim
        · rfl
        · exact (hi₀ (by rw [hval]; rfl)).elim
      intro j
      rcases le_total i₀ j with hij | hji
      · have hm := (s.monotone hij).1
        have h1 : (1 : Fin 2) ≤ (s.obj j).1.down.1 := by
          change (s.obj i₀).1.down.1 ≤ (s.obj j).1.down.1 at hm
          rw [h10] at hm; exact hm
        exact le_antisymm (Fin.le_last _) h1
      · have hm := (s.monotone hji).2
        have h0 : (s.obj j).1.down.2 ≤ (0 : Fin 2) := by
          change (s.obj j).1.down.2 ≤ (s.obj i₀).1.down.2 at hm
          rw [h10] at hm; exact hm
        rcases hval : (s.obj j).1.down with ⟨a, b⟩
        fin_cases a <;> fin_cases b
        · exact ((s.obj j).2 (ULift.ext hval)).elim
        · rw [hval] at h0; exact (Fin.not_le.2 (by decide) h0).elim
        · rfl
        · rw [hval] at h0; exact (Fin.not_le.2 (by decide) h0).elim
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _ (fun c ↦ ?_) (fun c ↦ ?_) (fun c ↦ ?_) (fun c m hm1 hm2 ↦ ?_)⟩⟩
  · refine
      { app := fun d ↦ TypeCat.ofHom fun s ↦
          if h : ∀ i, (s.obj i).1.down.2 = 1 then
            c.inl.app d (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk ⟨fun i ↦ (s.obj i).1.down.1,
                fun _ _ hij ↦ (s.monotone hij).1⟩))
          else
            c.inr.app d (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk ⟨fun i ↦ (s.obj i).1.down.2,
                fun _ _ hij ↦ (s.monotone hij).2⟩))
        naturality := fun d₁ d₂ f ↦ by
          ext s
          change (if h : ∀ i, (((nerve LPoset.{v}).map f s).obj i).1.down.2 = 1 then _ else _) =
            c.pt.map f (if h : ∀ i, (s.obj i).1.down.2 = 1 then _ else _)
          have hAgree : ∀ (s' : (nerve LPoset.{v}).obj d₂),
              (∀ i, (s'.obj i).1.down.2 = 1) → (∀ i, (s'.obj i).1.down.1 = 1) →
              c.inl.app d₂ (stdSimplex.objEquiv.symm
                (SimplexCategory.Hom.mk ⟨fun i ↦ (s'.obj i).1.down.1,
                  fun _ _ hij ↦ (s'.monotone hij).1⟩)) =
              c.inr.app d₂ (stdSimplex.objEquiv.symm
                (SimplexCategory.Hom.mk ⟨fun i ↦ (s'.obj i).1.down.2,
                  fun _ _ hij ↦ (s'.monotone hij).2⟩)) := by
            intro s' h2 h1
            have hconst1 : stdSimplex.objEquiv.symm
                (SimplexCategory.Hom.mk ⟨fun i ↦ (s'.obj i).1.down.1,
                  fun _ _ hij ↦ (s'.monotone hij).1⟩) =
                (stdSimplex.δ (0 : Fin 2)).app d₂ (stdSimplex.objEquiv.symm
                  (SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩)) := by
              apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
              apply OrderHom.ext; funext i; exact h1 i
            have hconst2 : stdSimplex.objEquiv.symm
                (SimplexCategory.Hom.mk ⟨fun i ↦ (s'.obj i).1.down.2,
                  fun _ _ hij ↦ (s'.monotone hij).2⟩) =
                (stdSimplex.δ (0 : Fin 2)).app d₂ (stdSimplex.objEquiv.symm
                  (SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩)) := by
              apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
              apply OrderHom.ext; funext i; exact h2 i
            rw [hconst1, hconst2]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app c.condition d₂) _
          split_ifs with h1 h2 h2
          · exact NatTrans.naturality_apply c.inl f (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk ⟨fun i ↦ (s.obj i).1.down.1,
                fun _ _ hij ↦ (s.monotone hij).1⟩))
          · have hall1 : ∀ i, (s.obj i).1.down.1 = 1 := (hDec d₁ s).resolve_left h2
            rw [← NatTrans.naturality_apply c.inr f]
            exact hAgree ((nerve LPoset.{v}).map f s) h1 (fun i ↦ hall1 (f.unop.toOrderHom i))
          · exfalso; exact h1 (fun i ↦ h2 (f.unop.toOrderHom i))
          · exact NatTrans.naturality_apply c.inr f (stdSimplex.objEquiv.symm
              (SimplexCategory.Hom.mk ⟨fun i ↦ (s.obj i).1.down.2,
                fun _ _ hij ↦ (s.monotone hij).2⟩)) }
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    change (if h : ∀ i, ((lPosetInclU.{v}.app d x).obj i).1.down.2 = 1 then _ else _) = c.inl.app d x
    split_ifs with h2
    · congr 1; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext i; rfl
    · exact (h2 fun _ ↦ rfl).elim
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    change (if h : ∀ i, ((lPosetInclD.{v}.app d x).obj i).1.down.2 = 1 then _ else _) = c.inr.app d x
    split_ifs with h2
    · let pt0 : (Δ[0] : SSet.{v}).obj d :=
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩)
      have hconst : x = (stdSimplex.δ (0 : Fin 2)).app d pt0 := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; exact h2 i
      have h1 : stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk ⟨fun i ↦ ((lPosetInclD.{v}.app d x).obj i).1.down.1,
            fun _ _ hij ↦ ((lPosetInclD.{v}.app d x).monotone hij).1⟩) =
          (stdSimplex.δ (0 : Fin 2)).app d pt0 := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext i; rfl
      calc c.inl.app d (stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun i ↦ ((lPosetInclD.{v}.app d x).obj i).1.down.1,
              fun _ _ hij ↦ ((lPosetInclD.{v}.app d x).monotone hij).1⟩))
          = c.inl.app d ((stdSimplex.δ (0 : Fin 2)).app d pt0) := congrArg (c.inl.app d) h1
        _ = (stdSimplex.δ (0 : Fin 2) ≫ c.inl).app d pt0 := rfl
        _ = (stdSimplex.δ (0 : Fin 2) ≫ c.inr).app d pt0 :=
            ConcreteCategory.congr_hom (NatTrans.congr_app c.condition d) pt0
        _ = c.inr.app d ((stdSimplex.δ (0 : Fin 2)).app d pt0) := rfl
        _ = c.inr.app d x := congrArg (c.inr.app d) hconst.symm
    · congr 1; apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
      apply OrderHom.ext; funext i; rfl
  · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    change m.app d s = (if h : ∀ i, (s.obj i).1.down.2 = 1 then _ else _)
    split_ifs with h2
    · let x₁ := stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun i ↦ (s.obj i).1.down.1,
          fun _ _ hij ↦ (s.monotone hij).1⟩)
      have hs : s = lPosetInclU.{v}.app d x₁ := by
        apply nerve.ext_of_isThin; funext i; apply Subtype.ext; apply ULift.ext
        exact Prod.ext rfl (h2 i)
      calc m.app d s = m.app d (lPosetInclU.{v}.app d x₁) := congrArg (m.app d) hs
        _ = (lPosetInclU.{v} ≫ m).app d x₁ := rfl
        _ = c.inl.app d x₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hm1 d) x₁
    · have h1 : ∀ i, (s.obj i).1.down.1 = 1 := (hDec d s).resolve_left h2
      let x₂ := stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ⟨fun i ↦ (s.obj i).1.down.2,
          fun _ _ hij ↦ (s.monotone hij).2⟩)
      have hs : s = lPosetInclD.{v}.app d x₂ := by
        apply nerve.ext_of_isThin; funext i; apply Subtype.ext; apply ULift.ext
        exact Prod.ext (h1 i) rfl
      calc m.app d s = m.app d (lPosetInclD.{v}.app d x₂) := congrArg (m.app d) hs
        _ = (lPosetInclD.{v} ≫ m).app d x₂ := rfl
        _ = c.inr.app d x₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hm2 d) x₂

/-- Overcategories of any diagram on `nerve LPoset` decompose strictly as the pullback of the two
edge overcategories over the shared target vertex `(1, 1)`. -/
private def overcategoryLPosetIso {C : SSet.{v}} (q : nerve LPoset.{v} ⟶ C) :
    simplicialOvercategory q ≅
      pullback
        (simplicialOvercategoryRestrict (p := lPosetInclU ≫ q)
          (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
          (Category.assoc _ _ _).symm)
        (simplicialOvercategoryRestrict (p := lPosetInclD ≫ q)
          (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
          (by rw [← Category.assoc, isPushout_nerveLPoset.w])) := by
  let rU := simplicialOvercategoryRestrict (p := q) (r := lPosetInclU ≫ q) lPosetInclU rfl
  let rD := simplicialOvercategoryRestrict (p := q) (r := lPosetInclD ≫ q) lPosetInclD rfl
  have hCond : rU ≫ simplicialOvercategoryRestrict (p := lPosetInclU ≫ q)
      (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
      (Category.assoc _ _ _).symm =
      rD ≫ simplicialOvercategoryRestrict (p := lPosetInclD ≫ q)
      (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
      (by rw [← Category.assoc, isPushout_nerveLPoset.w]) := by
    apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict]
    dsimp only [rU, rD]
    rw [← Category.id_comp (simplicialOvercategoryRestrict (p := q) lPosetInclU rfl),
      ← Category.id_comp (simplicialOvercategoryRestrict (p := q) lPosetInclD rfl),
      simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict,
      ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp]
    congr 2; apply Prod.ext
    · exact (Category.id_comp _).trans (Category.id_comp _).symm
    · exact isPushout_nerveLPoset.w
  have hPb : IsPullback rU rD
      (simplicialOvercategoryRestrict (p := lPosetInclU ≫ q)
        (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
        (Category.assoc _ _ _).symm)
      (simplicialOvercategoryRestrict (p := lPosetInclD ≫ q)
        (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
        (by rw [← Category.assoc, isPushout_nerveLPoset.w])) := by
    refine ⟨⟨hCond⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)⟩⟩
    · have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft s.pt) :=
        simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan s.pt
      let po := (simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}
      let aU := simplicialOvercategoryHomEquiv (lPosetInclU ≫ q) s.pt s.fst
      let aD := simplicialOvercategoryHomEquiv (lPosetInclD ≫ q) s.pt s.snd
      have hAgree : (simplicialJoinFixedLeft s.pt).map (stdSimplex.δ (0 : Fin 2)) ≫ aU.val =
          (simplicialJoinFixedLeft s.pt).map (stdSimplex.δ (0 : Fin 2)) ≫ aD.val := by
        have h := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv _ s.pt k).val) s.condition
        rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_restrict] at h
        exact h
      let desc := po.desc aU.val aD.val hAgree
      have hDesc : simplicialJoinInr s.pt (nerve LPoset.{v}) ≫ desc = q := by
        apply isPushout_nerveLPoset.hom_ext
        · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 s.pt) lPosetInclU,
            Category.assoc]
          change _ ≫ (simplicialJoinFixedLeft s.pt).map lPosetInclU ≫ desc = _
          rw [po.inl_desc]; exact aU.property
        · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 s.pt) lPosetInclD,
            Category.assoc]
          change _ ≫ (simplicialJoinFixedLeft s.pt).map lPosetInclD ≫ desc = _
          rw [po.inr_desc]; exact aD.property
      exact (simplicialOvercategoryHomEquiv q s.pt).symm ⟨desc, hDesc⟩
    · have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft s.pt) :=
        simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan s.pt
      apply (simplicialOvercategoryHomEquiv (lPosetInclU ≫ q) s.pt).injective; apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
      exact ((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).inl_desc _ _ _
    · have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft s.pt) :=
        simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan s.pt
      apply (simplicialOvercategoryHomEquiv (lPosetInclD ≫ q) s.pt).injective; apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, Equiv.apply_symm_apply]
      exact ((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).inr_desc _ _ _
    · have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft s.pt) :=
        simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan s.pt
      apply (simplicialOvercategoryHomEquiv q s.pt).injective; apply Subtype.ext
      rw [Equiv.apply_symm_apply]
      apply ((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).hom_ext
      · rw [((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).inl_desc]
        have h := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (lPosetInclU ≫ q) s.pt k).val) hm1
        rw [simplicialOvercategoryHomEquiv_restrict] at h; exact h
      · rw [((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).inr_desc]
        have h := congrArg (fun k ↦ (simplicialOvercategoryHomEquiv (lPosetInclD ≫ q) s.pt k).val) hm2
        rw [simplicialOvercategoryHomEquiv_restrict] at h; exact h
  exact hPb.isoPullback

end IteratedSliceAndSqPoset

/-! ### Section 4c: Path-component subcomplexes and the square evaluation diagram -/

section ComponentSubcomplex

/-- Full subcomplex of `K` on simplices whose vertices all satisfy an edge-invariant predicate `P`. -/
private def componentSubcomplex (K : SSet.{v}) (P : K _⦋0⦌ → Prop) : K.Subcomplex where
  obj d := match d with
    | Opposite.op m => {σ | ∀ i : Fin (m.len + 1),
        P (K.map (SimplexCategory.const ⦋0⦌ m i).op σ)}
  map {d₁ d₂} f σ hσ := by
    rcases d₁ with ⟨m₁⟩; rcases d₂ with ⟨m₂⟩
    change ∀ i : Fin (m₂.len + 1), P (K.map (SimplexCategory.const ⦋0⦌ m₂ i).op (K.map f σ))
    intro i
    rw [← ConcreteCategory.comp_apply, ← K.map_comp]
    have hc : f ≫ (SimplexCategory.const ⦋0⦌ m₂ i).op =
        (SimplexCategory.const ⦋0⦌ m₁ (f.unop.toOrderHom i)).op := by
      apply Quiver.Hom.unop_inj; ext j; fin_cases j; rfl
    rw [hc]
    exact hσ (f.unop.toOrderHom i)

private theorem mem_componentSubcomplex_iff {K : SSet.{v}} {P : K _⦋0⦌ → Prop}
    {m : SimplexCategory} {σ : K.obj (op m)} :
    σ ∈ (componentSubcomplex K P).obj (op m) ↔
      ∀ i : Fin (m.len + 1), P (K.map (SimplexCategory.const ⦋0⦌ m i).op σ) :=
  Iff.rfl

private theorem range_le_componentSubcomplex_iff {T K : SSet.{v}} {P : K _⦋0⦌ → Prop}
    (f : T ⟶ K) :
    Subcomplex.range f ≤ componentSubcomplex K P ↔
      ∀ t : T _⦋0⦌, P (f.app (op ⦋0⦌) t) := by
  constructor
  · intro h t
    have ht : f.app (op ⦋0⦌) t ∈ (componentSubcomplex K P).obj (op ⦋0⦌) :=
      h (op ⦋0⦌) ⟨t, rfl⟩
    have h0 := (mem_componentSubcomplex_iff.1 ht) 0
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
    rw [hid, op_id, K.map_id] at h0
    exact h0
  · rintro h ⟨m⟩ _ ⟨σ, rfl⟩
    rw [mem_componentSubcomplex_iff]
    intro i
    have hnat := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ m i).op σ
    rw [← hnat]
    exact h _

private theorem componentSubcomplex_lift_mem_of_horn {E : SSet.{v}} {PE : E _⦋0⦌ → Prop}
    (hPE : ∀ {x y : E _⦋0⦌}, Edge x y → (PE x ↔ PE y))
    {n : ℕ} {i : Fin (n + 2)} (g : (Δ[n + 1] : SSet.{v}) ⟶ E)
    (hHorn : Subcomplex.range ((horn (n + 1) i).ι ≫ g) ≤ componentSubcomplex E PE) :
    Subcomplex.range g ≤ componentSubcomplex E PE := by
  rw [range_le_componentSubcomplex_iff] at hHorn ⊢
  let j₀ : Fin (n + 2) := if i = 0 then ⟨1, by omega⟩ else 0
  have hj₀_ne : j₀ ≠ i := by
    dsimp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.ne_of_val_ne (by simp)
    · exact Ne.symm h
  have hi_mem : (stdSimplex.obj₀Equiv.symm i : (Δ[n + 1] : SSet.{v}) _⦋0⦌) ∈
      (horn (n + 1) i).obj (op ⦋0⦌) := by
    rw [horn_obj]
    intro hUniv
    have hj₀_in : j₀ ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm i)) ∪ {i} := by
      rw [hUniv]; trivial
    rcases hj₀_in with ⟨k, hk⟩ | hk
    · exact hj₀_ne hk.symm
    · exact hj₀_ne hk
  have hPi : PE (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) :=
    hHorn ⟨stdSimplex.obj₀Equiv.symm i, hi_mem⟩
  intro t
  let j : Fin (n + 2) := stdSimplex.obj₀Equiv t
  have ht : t = stdSimplex.obj₀Equiv.symm j := (stdSimplex.obj₀Equiv.symm_apply_apply t).symm
  rw [ht]
  have hEdge (a b : Fin (n + 2)) (hab : a ≤ b) :
      Nonempty (Edge (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a))
        (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm b))) := by
    let α : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
      SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then a else b, fun k₁ k₂ hk ↦ by
        fin_cases k₁ <;> fin_cases k₂
        · exact le_rfl
        · exact hab
        · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hk)
        · exact le_rfl⟩
    let e : (Δ[1] : SSet.{v}) ⟶ E := stdSimplex.map α ≫ g
    refine ⟨Edge.mk (SSet.yonedaEquiv e) ?_ ?_⟩
    · rw [delta_yonedaEquiv_local, ← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map α =
          SSet.const (stdSimplex.obj₀Equiv.symm a) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [h1, SSet.const_comp, SSet.yonedaEquiv_const]
    · rw [delta_yonedaEquiv_local, ← Category.assoc]
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map α =
          SSet.const (stdSimplex.obj₀Equiv.symm b) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [h0, SSet.const_comp, SSet.yonedaEquiv_const]
  rcases le_total j i with hji | hij
  · obtain ⟨e⟩ := hEdge j i hji
    exact (hPE e).2 hPi
  · obtain ⟨e⟩ := hEdge i j hij
    exact (hPE e).1 hPi

private theorem kanComplex_componentSubcomplex {K : SSet.{v}} [K.KanComplex]
    {P : K _⦋0⦌ → Prop} (hP : ∀ {x y : K _⦋0⦌}, Edge x y → (P x ↔ P y)) :
    (componentSubcomplex K P : SSet.{v}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  obtain ⟨g, hg⟩ := (kanComplex_iff_hornFilling K).1 inferInstance n i
    (f ≫ (componentSubcomplex K P).ι)
  have hRange : Subcomplex.range g ≤ componentSubcomplex K P :=
    componentSubcomplex_lift_mem_of_horn hP g (by
      rw [hg]; rintro d _ ⟨x, rfl⟩; exact (f.app d x).2)
  refine ⟨Subcomplex.lift g hRange, ?_⟩
  apply (cancel_mono (componentSubcomplex K P).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hg]

/-- Restriction of a map `q : E ⟶ B` to component subcomplexes. -/
private def componentSubcomplexMap {E B : SSet.{v}} (q : E ⟶ B)
    {PE : E _⦋0⦌ → Prop} {PB : B _⦋0⦌ → Prop}
    (hMap : ∀ e : E _⦋0⦌, PE e → PB (q.app (op ⦋0⦌) e)) :
    (componentSubcomplex E PE : SSet.{v}) ⟶ (componentSubcomplex B PB : SSet.{v}) :=
  Subcomplex.lift ((componentSubcomplex E PE).ι ≫ q) (by
    rw [range_le_componentSubcomplex_iff]
    intro e
    have he : PE e.1 := (range_le_componentSubcomplex_iff (componentSubcomplex E PE).ι).1
      (fun _ _ ⟨x, hx⟩ ↦ hx ▸ x.2) e
    exact hMap e.1 he)

@[reassoc]
private theorem componentSubcomplexMap_ι {E B : SSet.{v}} (q : E ⟶ B)
    {PE : E _⦋0⦌ → Prop} {PB : B _⦋0⦌ → Prop}
    (hMap : ∀ e : E _⦋0⦌, PE e → PB (q.app (op ⦋0⦌) e)) :
    componentSubcomplexMap q hMap ≫ (componentSubcomplex B PB).ι =
      (componentSubcomplex E PE).ι ≫ q :=
  Subcomplex.lift_ι _ _

private theorem fibration_componentSubcomplexMap {E B : SSet.{v}} {q : E ⟶ B} [Fibration q]
    {PE : E _⦋0⦌ → Prop} {PB : B _⦋0⦌ → Prop}
    (hPE : ∀ {x y : E _⦋0⦌}, Edge x y → (PE x ↔ PE y))
    (hMap : ∀ e : E _⦋0⦌, PE e → PB (q.app (op ⦋0⦌) e)) :
    Fibration (componentSubcomplexMap q hMap) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A C i hi
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  refine ⟨fun {f b} sq ↦ ?_⟩
  have hSqK : CommSq (f ≫ (componentSubcomplex E PE).ι) (horn (n + 1) j).ι q
      (b ≫ (componentSubcomplex B PB).ι) :=
    ⟨by rw [Category.assoc, ← componentSubcomplexMap_ι q hMap, ← Category.assoc, sq.w, Category.assoc]⟩
  have hLift : HasLiftingProperty (horn (n + 1) j).ι q :=
    (SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) j)
  obtain ⟨l⟩ := (hLift.sq_hasLift hSqK).exists_lift
  have hRange : Subcomplex.range l.l ≤ componentSubcomplex E PE :=
    componentSubcomplex_lift_mem_of_horn hPE l.l (by
      rw [l.fac_left]; rintro d _ ⟨x, rfl⟩; exact (f.app d x).2)
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
  · apply (cancel_mono (componentSubcomplex E PE).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
  · apply (cancel_mono (componentSubcomplex B PB).ι).1
    rw [Category.assoc, componentSubcomplexMap_ι, Subcomplex.lift_ι_assoc, l.fac_right]

private theorem hasSimplicialHomotopyInverse_componentSubcomplexMap {K L : SSet.{v}}
    [K.KanComplex] [L.KanComplex] {f : K ⟶ L} (hf : HasSimplicialHomotopyInverse f)
    {PK : K _⦋0⦌ → Prop} {PL : L _⦋0⦌ → Prop}
    (hPL : ∀ {x y : L _⦋0⦌}, Edge x y → (PL x ↔ PL y))
    (hEquiv : ∀ x : K _⦋0⦌, PK x ↔ PL (f.app (op ⦋0⦌) x)) :
    HasSimplicialHomotopyInverse (componentSubcomplexMap f (fun x hx ↦ (hEquiv x).1 hx)) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  have hH1_0 : SSet.ι₀ ≫ H₁.h = f ≫ g := H₁.h₀
  have hH1_1 : SSet.ι₁ ≫ H₁.h = 𝟙 K := H₁.h₁
  have hH2_0 : SSet.ι₀ ≫ H₂.h = g ≫ f := H₂.h₀
  have hH2_1 : SSet.ι₁ ≫ H₂.h = 𝟙 L := H₂.h₁
  have hgMap : ∀ y : L _⦋0⦌, PL y → PK (g.app (op ⦋0⦌) y) := by
    intro y hy
    rw [hEquiv]
    let e : (Δ[1] : SSet.{v}) ⟶ L := lift (SSet.const y) (𝟙 (Δ[1] : SSet.{v})) ≫ H₂.h
    have hEdge : Edge ((g ≫ f).app (op ⦋0⦌) y) y :=
      Edge.mk (SSet.yonedaEquiv e)
        (by
          rw [delta_yonedaEquiv_local, ← Category.assoc]
          have hpt : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const y) (𝟙 (Δ[1] : SSet.{v})) =
              SSet.const y ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀, SSet.comp_const]
            · simp [SSet.ι₀]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
              apply stdSimplex.obj₀Equiv.injective; rfl
          rw [hpt, Category.assoc, hH2_0, SSet.const_comp, SSet.yonedaEquiv_const])
        (by
          rw [delta_yonedaEquiv_local, ← Category.assoc]
          have hpt : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const y) (𝟙 (Δ[1] : SSet.{v})) =
              SSet.const y ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁, SSet.comp_const]
            · simp [SSet.ι₁]; apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
              apply stdSimplex.obj₀Equiv.injective; rfl
          rw [hpt, Category.assoc, hH2_1, Category.comp_id, SSet.yonedaEquiv_const])
    exact (hPL hEdge).2 hy
  let f' := componentSubcomplexMap f (fun x hx ↦ (hEquiv x).1 hx)
  let g' := componentSubcomplexMap g hgMap
  refine ⟨g', ⟨?_⟩, ⟨?_⟩⟩
  · have hR : Subcomplex.range (((componentSubcomplex K PK).ι ▷ (Δ[1] : SSet.{v})) ≫ H₁.h) ≤
        componentSubcomplex K PK := by
      rw [range_le_componentSubcomplex_iff]
      rintro ⟨x, t⟩
      have hx : PK x.1 := (range_le_componentSubcomplex_iff (componentSubcomplex K PK).ι).1
        (fun _ _ ⟨u, hu⟩ ↦ hu ▸ u.2) x
      generalize ht : stdSimplex.obj₀Equiv t = j
      fin_cases j
      · have ht' : t = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; exact ht
        have hEq : (((componentSubcomplex K PK).ι ▷ (Δ[1] : SSet.{v})) ≫ H₁.h).app (op ⦋0⦌) (x, t) =
            (f ≫ g).app (op ⦋0⦌) x.1 := by
          have h1 := congrArg (fun m ↦ SSet.yonedaEquiv
            ((SSet.const x.1 : (Δ[0] : SSet.{v}) ⟶ K) ≫ m)) hH1_0
          rw [← Category.assoc] at h1
          have hpt : (SSet.const x.1 : (Δ[0] : SSet.{v}) ⟶ K) ≫ SSet.ι₀ = SSet.const (x, t) ≫
              ((componentSubcomplex K PK).ι ▷ (Δ[1] : SSet.{v})) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
            · rw [ht']; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
          rw [hpt, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const,
            SSet.const_comp, SSet.yonedaEquiv_const] at h1
          exact h1
        rw [hEq]
        exact hgMap _ ((hEquiv x.1).1 hx)
      · have ht' : t = stdSimplex.obj₀Equiv.symm 1 := by
          apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; exact ht
        have hEq : (((componentSubcomplex K PK).ι ▷ (Δ[1] : SSet.{v})) ≫ H₁.h).app (op ⦋0⦌) (x, t) =
            x.1 := by
          have h1 := congrArg (fun m ↦ SSet.yonedaEquiv
            ((SSet.const x.1 : (Δ[0] : SSet.{v}) ⟶ K) ≫ m)) hH1_1
          rw [← Category.assoc] at h1
          have hpt : (SSet.const x.1 : (Δ[0] : SSet.{v}) ⟶ K) ≫ SSet.ι₁ = SSet.const (x, t) ≫
              ((componentSubcomplex K PK).ι ▷ (Δ[1] : SSet.{v})) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
            · rw [ht']; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
          rw [hpt, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const,
            Category.comp_id, SSet.yonedaEquiv_const] at h1
          exact h1
        rw [hEq]; exact hx
    exact
      { h := Subcomplex.lift (((componentSubcomplex K PK).ι ▷ (Δ[1] : SSet.{v})) ≫ H₁.h) hR
        h₀ := by
          apply (cancel_mono (componentSubcomplex K PK).ι).1
          change (SSet.ι₀ ≫ Subcomplex.lift _ hR) ≫ (componentSubcomplex K PK).ι =
            (f' ≫ g') ≫ (componentSubcomplex K PK).ι
          rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
            show SSet.ι₀ ≫ ((componentSubcomplex K PK).ι ▷ (Δ[1] : SSet.{v})) =
              (componentSubcomplex K PK).ι ≫ SSet.ι₀ from by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const],
            Category.assoc, hH1_0, Category.assoc, componentSubcomplexMap_ι,
            componentSubcomplexMap_ι_assoc]
        h₁ := by
          apply (cancel_mono (componentSubcomplex K PK).ι).1
          change (SSet.ι₁ ≫ Subcomplex.lift _ hR) ≫ (componentSubcomplex K PK).ι =
            𝟙 _ ≫ (componentSubcomplex K PK).ι
          rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
            show SSet.ι₁ ≫ ((componentSubcomplex K PK).ι ▷ (Δ[1] : SSet.{v})) =
              (componentSubcomplex K PK).ι ≫ SSet.ι₁ from by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const],
            Category.assoc, hH1_1, Category.comp_id, Category.id_comp]
        rel := ((SSet.Subcomplex.isInitialBot (X := (componentSubcomplex K PK : SSet.{v}))).isInitialObj
          (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _ }
  · have hR : Subcomplex.range (((componentSubcomplex L PL).ι ▷ (Δ[1] : SSet.{v})) ≫ H₂.h) ≤
        componentSubcomplex L PL := by
      rw [range_le_componentSubcomplex_iff]
      rintro ⟨y, t⟩
      have hy : PL y.1 := (range_le_componentSubcomplex_iff (componentSubcomplex L PL).ι).1
        (fun _ _ ⟨u, hu⟩ ↦ hu ▸ u.2) y
      generalize ht : stdSimplex.obj₀Equiv t = j
      fin_cases j
      · have ht' : t = stdSimplex.obj₀Equiv.symm 0 := by
          apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; exact ht
        have hEq : (((componentSubcomplex L PL).ι ▷ (Δ[1] : SSet.{v})) ≫ H₂.h).app (op ⦋0⦌) (y, t) =
            (g ≫ f).app (op ⦋0⦌) y.1 := by
          have h1 := congrArg (fun m ↦ SSet.yonedaEquiv
            ((SSet.const y.1 : (Δ[0] : SSet.{v}) ⟶ L) ≫ m)) hH2_0
          rw [← Category.assoc] at h1
          have hpt : (SSet.const y.1 : (Δ[0] : SSet.{v}) ⟶ L) ≫ SSet.ι₀ = SSet.const (y, t) ≫
              ((componentSubcomplex L PL).ι ▷ (Δ[1] : SSet.{v})) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
            · rw [ht']; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
          rw [hpt, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const,
            SSet.const_comp, SSet.yonedaEquiv_const] at h1
          exact h1
        rw [hEq]
        exact (hEquiv _).1 (hgMap y.1 hy)
      · have ht' : t = stdSimplex.obj₀Equiv.symm 1 := by
          apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; exact ht
        have hEq : (((componentSubcomplex L PL).ι ▷ (Δ[1] : SSet.{v})) ≫ H₂.h).app (op ⦋0⦌) (y, t) =
            y.1 := by
          have h1 := congrArg (fun m ↦ SSet.yonedaEquiv
            ((SSet.const y.1 : (Δ[0] : SSet.{v}) ⟶ L) ≫ m)) hH2_1
          rw [← Category.assoc] at h1
          have hpt : (SSet.const y.1 : (Δ[0] : SSet.{v}) ⟶ L) ≫ SSet.ι₁ = SSet.const (y, t) ≫
              ((componentSubcomplex L PL).ι ▷ (Δ[1] : SSet.{v})) := by
            apply CartesianMonoidalCategory.hom_ext
            · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
            · rw [ht']; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
          rw [hpt, Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const,
            Category.comp_id, SSet.yonedaEquiv_const] at h1
          exact h1
        rw [hEq]; exact hy
    exact
      { h := Subcomplex.lift (((componentSubcomplex L PL).ι ▷ (Δ[1] : SSet.{v})) ≫ H₂.h) hR
        h₀ := by
          apply (cancel_mono (componentSubcomplex L PL).ι).1
          change (SSet.ι₀ ≫ Subcomplex.lift _ hR) ≫ (componentSubcomplex L PL).ι =
            (g' ≫ f') ≫ (componentSubcomplex L PL).ι
          rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
            show SSet.ι₀ ≫ ((componentSubcomplex L PL).ι ▷ (Δ[1] : SSet.{v})) =
              (componentSubcomplex L PL).ι ≫ SSet.ι₀ from by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const],
            Category.assoc, hH2_0, Category.assoc, componentSubcomplexMap_ι,
            componentSubcomplexMap_ι_assoc]
        h₁ := by
          apply (cancel_mono (componentSubcomplex L PL).ι).1
          change (SSet.ι₁ ≫ Subcomplex.lift _ hR) ≫ (componentSubcomplex L PL).ι =
            𝟙 _ ≫ (componentSubcomplex L PL).ι
          rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc,
            show SSet.ι₁ ≫ ((componentSubcomplex L PL).ι ▷ (Δ[1] : SSet.{v})) =
              (componentSubcomplex L PL).ι ≫ SSet.ι₁ from by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const],
            Category.assoc, hH2_1, Category.comp_id, Category.id_comp]
        rel := ((SSet.Subcomplex.isInitialBot (X := (componentSubcomplex L PL : SSet.{v}))).isInitialObj
          (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _ }

end ComponentSubcomplex

section SqDiagram

/-- Objects of the 4-element square diagram in `ambientOppositeQuasicategories.{u + 1}`. -/
private def sqObj (X C_U : SmallQuasicategory.{u + 1}) (p : SqPoset.{u + 2}) :
    ambientOppositeQuasicategories.{u + 1} :=
  match p with
  | ⟨(0, 0)⟩ => op C_U
  | ⟨(0, 1)⟩ => op X
  | ⟨(1, 0)⟩ => op ⟨(Δ[1] : SSet.{u + 1}), inferInstance⟩
  | ⟨(1, 1)⟩ => op ⟨(Δ[0] : SSet.{u + 1}), inferInstance⟩

/-- Underlying simplicial maps of the square diagram (contravariant in `SqPoset`). -/
private def sqMap {X C_U : SmallQuasicategory.{u + 1}} (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌)
    {o_U : C_U.1 _⦋0⦌} (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U'))
    (p q : SqPoset.{u + 2}) (h : p ≤ q) :
    (sqObj X C_U q).unop.1 ⟶ (sqObj X C_U p).unop.1 :=
  match p, q, h with
  | ⟨(0, 0)⟩, ⟨(0, 0)⟩, _ => 𝟙 C_U.1
  | ⟨(0, 0)⟩, ⟨(0, 1)⟩, _ => p_U
  | ⟨(0, 0)⟩, ⟨(1, 0)⟩, _ => SSet.yonedaEquiv.symm δ_U.edge
  | ⟨(0, 0)⟩, ⟨(1, 1)⟩, _ => SSet.const (p_U.app (op ⦋0⦌) U')
  | ⟨(0, 1)⟩, ⟨(0, 1)⟩, _ => 𝟙 X.1
  | ⟨(0, 1)⟩, ⟨(1, 1)⟩, _ => SSet.const U'
  | ⟨(1, 0)⟩, ⟨(1, 0)⟩, _ => 𝟙 (Δ[1] : SSet.{u + 1})
  | ⟨(1, 0)⟩, ⟨(1, 1)⟩, _ => stdSimplex.δ (0 : Fin 2)
  | ⟨(1, 1)⟩, ⟨(1, 1)⟩, _ => 𝟙 (Δ[0] : SSet.{u + 1})
  | ⟨(0, 1)⟩, ⟨(0, 0)⟩, h => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 h).2)
  | ⟨(0, 1)⟩, ⟨(1, 0)⟩, h => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 h).2)
  | ⟨(1, 0)⟩, ⟨(0, 0)⟩, h => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 h).1)
  | ⟨(1, 0)⟩, ⟨(0, 1)⟩, h => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 h).1)
  | ⟨(1, 1)⟩, ⟨(0, 0)⟩, h => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 h).1)
  | ⟨(1, 1)⟩, ⟨(0, 1)⟩, h => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 h).1)
  | ⟨(1, 1)⟩, ⟨(1, 0)⟩, h => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 h).2)

private theorem sqMap_id {X C_U : SmallQuasicategory.{u + 1}} (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌)
    {o_U : C_U.1 _⦋0⦌} (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) (p : SqPoset.{u + 2}) :
    sqMap p_U U' δ_U p p le_rfl = 𝟙 (sqObj X C_U p).unop.1 := by
  rcases p with ⟨⟨a, b⟩⟩
  fin_cases a <;> fin_cases b <;> rfl

private theorem sqMap_comp {X C_U : SmallQuasicategory.{u + 1}} (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌)
    {o_U : C_U.1 _⦋0⦌} (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U'))
    {p q r : SqPoset.{u + 2}} (hpq : p ≤ q) (hqr : q ≤ r) :
    sqMap p_U U' δ_U q r hqr ≫ sqMap p_U U' δ_U p q hpq =
      sqMap p_U U' δ_U p r (le_trans hpq hqr) := by
  rcases p with ⟨⟨a₁, b₁⟩⟩; rcases q with ⟨⟨a₂, b₂⟩⟩; rcases r with ⟨⟨a₃, b₃⟩⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> fin_cases a₃ <;> fin_cases b₃
  all_goals first
    | (exfalso; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 hpq).1)
    | (exfalso; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 hpq).2)
    | (exfalso; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 hqr).1)
    | (exfalso; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) (Prod.le_def.1 hqr).2)
    | (dsimp only [sqMap]; exact Category.id_comp _)
    | (dsimp only [sqMap]; exact Category.comp_id _)
    | (dsimp only [sqMap]; exact SSet.const_comp U' p_U)
    | (dsimp only [sqMap]
       apply SSet.yonedaEquiv.injective
       rw [SSet.yonedaEquiv_const, ← delta_yonedaEquiv_local]
       change C_U.1.δ 0 (SSet.yonedaEquiv (SSet.yonedaEquiv.symm δ_U.edge)) = _
       rw [Equiv.apply_symm_apply]
       exact δ_U.tgt_eq)

/-- The strictly commutative square functor `SqPoset ⥤ ForgetEnrichment SSet ambientOppositeQuasicategories`. -/
private def sqFunctor {X C_U : SmallQuasicategory.{u + 1}} (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌)
    {o_U : C_U.1 _⦋0⦌} (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    SqPoset.{u + 2} ⥤ ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1} where
  obj p := ForgetEnrichment.of SSet.{u + 2} (sqObj X C_U p)
  map {p q} f := (eHomEquiv SSet.{u + 2}).symm
    (catInfinity.homPointEquiv (sqObj X C_U q).unop (sqObj X C_U p).unop
      (sqMap p_U U' δ_U p q (leOfHom f)))
  map_id p := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id, sqMap_id, catInfinity.homPointEquiv_id]
    rfl
  map_comp {p q r} f g := by
    apply (eHomEquiv SSet.{u + 2}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← sqMap_comp p_U U' δ_U (leOfHom f) (leOfHom g), catInfinity.homPointEquiv_comp]
    rfl

/-- The square diagram `nerve SqPoset ⟶ ambientOppositeCatInfinity`. -/
private abbrev sqDiagram {X C_U : SmallQuasicategory.{u + 1}} (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌)
    {o_U : C_U.1 _⦋0⦌} (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    nerve SqPoset.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1} :=
  nerveMap (sqFunctor p_U U' δ_U) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1})

/-- Vertex of `(op Z ⟶[SSet] op A)` extracted from a vertex of `rightMappingSpace (op Z) (op A)` in
`ambientOppositeCatInfinity`. -/
private def fiberVertexHom (A Z : SmallQuasicategory.{u + 1})
    (w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌) :
    ((show ambientOppositeQuasicategories.{u + 1} from op Z) ⟶[SSet.{u + 2}] (op A)) _⦋0⦌ :=
  let e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val
  have he0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (coherentNerveVertex (op Z)) := by
    dsimp only [e]; rw [← Category.assoc]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    rw [h1]
    exact (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).property.1
  have he1 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const (coherentNerveVertex (op A)) := by
    dsimp only [e]; rw [← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [h0]
    exact (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).property.2
  coherentNerveEdgeEquiv (show ambientOppositeQuasicategories.{u + 1} from op Z) (op A)
    ⟨e, by rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = stdSimplex.δ 1 from rfl,
        he0, SSet.yonedaEquiv_const]; exact Equiv.apply_symm_apply _ _,
      by rw [show stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = stdSimplex.δ 0 from rfl,
        he1, SSet.yonedaEquiv_const]; exact Equiv.apply_symm_apply _ _⟩

/-- Functor `A.1 ⟶ Z.1` extracted from a vertex of `rightMappingSpace (op Z) (op A)` in
`ambientOppositeCatInfinity`. -/
private abbrev fiberVertexFunctor (A Z : SmallQuasicategory.{u + 1})
    (w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌) :
    A.1 ⟶ Z.1 :=
  catInfinity.homVertexEquiv A Z (fiberVertexHom A Z w)

/-- Generic vertex-hom extraction on any `SmallSimplicialCategory`. -/
private theorem coherentNerveEdgeEquiv_posetConeOp_unit {B : SmallSimplicialCategory.{v}}
    (z y : B) (v : (z ⟶[SSet.{v}] y) _⦋0⦌) :
    (rightMappingSpaceEdgeEquiv (coherentNerveVertex z) (coherentNerveVertex y)
      ((posetConeOp (B := B) (unitPosetFunctor (B := B) y)
        (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z ≫ (unitPosetFiberIso (B := B) z y).hom).app
          (op ⦋0⦌) v)).edge =
      SSet.yonedaEquiv ((coherentNerveEdgeEquiv (C := B) z y).symm v).val := by
  have hEq := posetConeOp_unit_eq_homToNerve (B := B) z y
  have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op ⦋0⦌)) v
  refine (congrArg (fun x ↦ (rightMappingSpaceEdgeEquiv (coherentNerveVertex z)
    (coherentNerveVertex y) x).edge) hApp).trans ?_
  let e : CoherentNerveEdge (C := B) z y := (coherentNerveEdgeEquiv (C := B) z y).symm v
  have hv : coherentNerveEdgeEquiv (C := B) z y e = v := Equiv.apply_symm_apply _ v
  have hEdge := rightMappingSpaceEdgeEquiv_homToNerve (A := B) (a := z) (b := y) e
  rw [hv] at hEdge
  exact hEdge

private theorem rightMappingSpaceEdgeEquiv_edge_eq {C : SSet.{v}} {x y : C _⦋0⦌}
    (w : (HigherToposTheory.rightMappingSpace x y) _⦋0⦌) :
    (rightMappingSpaceEdgeEquiv x y w).edge =
      SSet.yonedaEquiv ((simplicialJoinStdIso.{v} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val) := by
  have h := rightMappingSpaceHomEquiv_vertex w
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  exact (Iso.eq_inv_comp (simplicialJoinStdIso.{v} 0 0)).2 h.symm

/-- `fiberVertexHom` on a vertex coming from `posetConeOp` on `unitPosetFunctor` is the identity. -/
private theorem fiberVertexHom_posetConeOp_unit (A Z : SmallQuasicategory.{u + 1})
    (v : ((show ambientOppositeQuasicategories.{u + 1} from op Z) ⟶[SSet.{u + 2}] (op A)) _⦋0⦌) :
    fiberVertexHom A Z
      ((posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
          (unitPosetFunctor (B := ambientOppositeQuasicategories.{u + 1}) (op A))
          (ULift.up 0) (fun i ↦ Fin.zero_le i.down) (op Z) ≫
        (unitPosetFiberIso (B := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)).hom).app
          (op ⦋0⦌) v) = v := by
  have hEdge : SSet.yonedaEquiv ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm
        ((posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
          (unitPosetFunctor (B := ambientOppositeQuasicategories.{u + 1}) (op A))
          (ULift.up 0) (fun i ↦ Fin.zero_le i.down) (op Z) ≫
        (unitPosetFiberIso (B := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)).hom).app
          (op ⦋0⦌) v))).val) =
      SSet.yonedaEquiv ((coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1})
        (op Z) (op A)).symm v).val :=
    (rightMappingSpaceEdgeEquiv_edge_eq _).symm.trans
      (coherentNerveEdgeEquiv_posetConeOp_unit (B := ambientOppositeQuasicategories.{u + 1})
        (op Z) (op A) v)
  have hVal := SSet.yonedaEquiv.injective hEdge
  have key : ∀ (e₁ e₂ : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)),
      e₁.val = e₂.val →
      coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A) e₁ =
        coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A) e₂ := by
    intro e₁ e₂ h; exact congrArg _ (Subtype.ext h)
  dsimp only [fiberVertexHom]
  exact (key _ _ hVal).trans (Equiv.apply_symm_apply _ v)

/-- `fiberVertexFunctor` on a vertex coming from `posetConeOp` on `unitPosetFunctor` is literally
`catInfinity.homVertexEquiv`. -/
private theorem fiberVertexFunctor_posetConeOp_unit (A Z : SmallQuasicategory.{u + 1})
    (v : ((show ambientOppositeQuasicategories.{u + 1} from op Z) ⟶[SSet.{u + 2}] (op A)) _⦋0⦌) :
    fiberVertexFunctor A Z
      ((posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
          (unitPosetFunctor (B := ambientOppositeQuasicategories.{u + 1}) (op A))
          (ULift.up 0) (fun i ↦ Fin.zero_le i.down) (op Z) ≫
        (unitPosetFiberIso (B := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)).hom).app
          (op ⦋0⦌) v) =
      catInfinity.homVertexEquiv A Z v :=
  congrArg (catInfinity.homVertexEquiv A Z) (fiberVertexHom_posetConeOp_unit A Z v)

/-- Any edge `e : Δ[1] ⟶ ambientOppositeCatInfinity` from `op Z` to `op A` corresponds under
`catInfinity.oppositeIso.inv` to the opposite of `catInfinityEdgeOf (fiberVertexFunctor A Z w)`. -/
private theorem opIso_edge_eq_catInfinityEdgeOf {A Z : SmallQuasicategory.{u + 1}}
    (w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌) :
    (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val) ≫
        catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
    catInfinityEdgeOf (fiberVertexFunctor A Z w) := by
  let F := fiberVertexFunctor A Z w
  let e' : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map (catInfinityEdgeOf F) ≫
      catInfinity.oppositeIso.{u + 1}.hom
  let eW : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val
  have heEq : eW = e' := by
    obtain ⟨hSrc, hTgt, hFun⟩ := ambientOppositeEdgeFunctor_eq_of_catInfinityEdgeOf F
    have hW0 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ eW)) = op Z := by
      dsimp only [eW]; rw [← Category.assoc]
      have h1 : stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
      rw [h1, (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).property.1,
        SSet.comp_const, SSet.yonedaEquiv_const]
      exact Equiv.apply_symm_apply _ _
    have hW1 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ eW)) = op A := by
      dsimp only [eW]; rw [← Category.assoc]
      have h0 : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
      rw [h0, (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).property.2,
        SSet.yonedaEquiv_const]
      exact Equiv.apply_symm_apply _ _
    have hE0 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 1) ≫ e')) = Opposite.op Z := by
      change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e')) = Opposite.op Z
      rw [← edgeEndpointPoint_zero e']
      exact (Opposite.op_unop _).symm.trans (congrArg Opposite.op hSrc)
    have hE1 : (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ 0) ≫ e')) = Opposite.op A := by
      change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1})
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e')) = Opposite.op A
      rw [← edgeEndpointPoint_one e']
      exact (Opposite.op_unop _).symm.trans (congrArg Opposite.op hTgt)
    have hSame : coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)
          ⟨eW, hW0, hW1⟩ =
        coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)
          ⟨e', hE0, hE1⟩ := by
      have hInj := (catInfinity.homVertexEquiv A Z).injective
      apply hInj
      have hL : catInfinity.homVertexEquiv A Z
          (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)
            ⟨eW, hW0, hW1⟩) = F :=
        congrArg (catInfinity.homVertexEquiv A Z)
          (congrArg (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A))
            (Subtype.ext rfl))
      have hR : eqToHom (congrArg Subtype.val hTgt.symm) ≫ ambientOppositeEdgeFunctor e' ≫
          eqToHom (congrArg Subtype.val hSrc) =
          catInfinity.homVertexEquiv A Z
            (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)
              ⟨e', hE0, hE1⟩) := by
        have key : ∀ {C' D' A' Z' : SmallQuasicategory.{u + 1}} (hC : C' = A') (hD : D' = Z')
            (e₁ : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op D') (op C'))
            (e₂ : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op Z') (op A')),
            e₁.val = e₂.val →
            eqToHom (congrArg Subtype.val hC.symm) ≫
              catInfinity.homVertexEquiv C' D' (coherentNerveEdgeEquiv _ _ e₁) ≫
              eqToHom (congrArg Subtype.val hD) =
            catInfinity.homVertexEquiv A' Z' (coherentNerveEdgeEquiv _ _ e₂) := by
          rintro C' D' _ _ rfl rfl e₁ e₂ h
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg (catInfinity.homVertexEquiv C' D')
            (congrArg (coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op D') (op C'))
              (Subtype.ext h))
        exact key hTgt hSrc _ ⟨e', hE0, hE1⟩ rfl
      exact hL.trans (hFun.symm.trans hR)
    exact congrArg Subtype.val
      ((coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)).injective hSame)
  change (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
    SSet.opFunctor.map (eW ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
    (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom = catInfinityEdgeOf F
  rw [heEq]
  dsimp only [e']
  rw [Category.assoc (stdSimplex.opIso.{u + 2} ⦋1⦌).inv,
    Category.assoc (SSet.opFunctor.map (catInfinityEdgeOf F)), Iso.hom_inv_id, Category.comp_id,
    SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc,
    show (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.opIso.{u + 2} ⦋1⦌).inv =
      (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 2})).inv from by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro i; fin_cases i <;> rfl,
    Category.assoc]
  change (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 2})).inv ≫
    (SSet.opFunctor ⋙ SSet.opFunctor).map (catInfinityEdgeOf F) ≫
    (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom = catInfinityEdgeOf F
  have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality (catInfinityEdgeOf F)
  change (SSet.opFunctor ⋙ SSet.opFunctor).map (catInfinityEdgeOf F) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
    (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 2})).hom ≫ catInfinityEdgeOf F at hNat
  rw [hNat, Iso.inv_hom_id_assoc]

/-- `fiberVertexFunctor` is invariant up to `AreHomotopic` along any edge of `rightMappingSpace`. -/
private theorem areHomotopic_fiberVertexFunctor_of_edge {A Z : SmallQuasicategory.{u + 1}}
    {w₁ w₂ : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌}
    (e : Edge w₁ w₂) :
    AreHomotopic (fiberVertexFunctor A Z w₁) (fiberVertexFunctor A Z w₂) := by
  have := Z.2
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[1] (SSet.yonedaEquiv.symm e.edge)).val
  have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const (coherentNerveVertex (op Z)) := by
    dsimp only [σ]; rw [← Category.assoc]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    rw [h2]
    exact (simplicialOvercategoryFiberHomEquiv _ _ Δ[1] (SSet.yonedaEquiv.symm e.edge)).property.1
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w₁)).val := by
    dsimp only [σ]; rw [← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0, show AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (1 : Fin 3) by decide] at hNat
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 1 0).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h1, Category.assoc, ← simplicialOvercategoryFiberHomEquiv_naturality]
    have hEq : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm w₁ := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e.src_eq
    rw [hEq]
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w₂)).val := by
    dsimp only [σ]; rw [← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0, show AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (0 : Fin 3) by decide] at hNat
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 1 0).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h0, Category.assoc, ← simplicialOvercategoryFiberHomEquiv_naturality]
    have hEq : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm w₂ := by
      apply SSet.yonedaEquiv.injective
      rw [← delta_yonedaEquiv_local, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e.tgt_eq
    rw [hEq]
  let σCat : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    (stdSimplex.opIso.{u + 2} ⦋2⦌).inv ≫
      SSet.opFunctor.map (σ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom
  have hOpDelta (k : Fin 3) :
      stdSimplex.δ k ≫ (stdSimplex.opIso.{u + 2} ⦋2⦌).inv =
        (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ k.rev) := by
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    apply stdSimplex.ext; intro i
    fin_cases k <;> fin_cases i <;> rfl
  have h1 : AreHomotopic (fiberVertexFunctor A Z w₁) (fiberVertexFunctor A Z w₂ ≫ 𝟙 Z.1) := by
    refine areHomotopic_catInfinity_twoSimplex σCat ?_ ?_ ?_
    · dsimp only [σCat]
      have hd2 := hOpDelta 2
      rw [show (2 : Fin 3).rev = 0 by decide] at hd2
      rw [← Category.assoc, hd2, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
        ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), hσ₀]
      exact opIso_edge_eq_catInfinityEdgeOf w₂
    · dsimp only [σCat]
      have hd0 := hOpDelta 0
      rw [show (0 : Fin 3).rev = 2 by decide] at hd0
      rw [← Category.assoc, hd0, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
        ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), hσ₂]
      rw [catInfinity_edgeEquiv_symm_id_eq_const (catInfinity.vertexEquiv.symm Z) Z
        (Equiv.apply_symm_apply _ _)]
      have hConst : (SSet.const (coherentNerveVertex (op Z)) : (Δ[1] : SSet.{u + 2}) ⟶ _) ≫
          catInfinity.oppositeIso.{u + 1}.inv =
          SSet.const (opObjEquiv.symm (catInfinity.vertexEquiv.symm Z)) := by
        rw [Iso.comp_inv_eq, SSet.const_comp]
        congr 1
        apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
        rw [Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex, Equiv.apply_symm_apply]
      rw [hConst]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    · dsimp only [σCat]
      have hd1 := hOpDelta 1
      rw [show (1 : Fin 3).rev = 1 by decide] at hd1
      rw [← Category.assoc, hd1, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
        ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (1 : Fin 3)), hσ₁]
      exact opIso_edge_eq_catInfinityEdgeOf w₁
  rwa [Category.comp_id] at h1

/-- Under `catInfinity.homIsoULiftEquivalenceCore`, enriched postcomposition in
`ambientOppositeQuasicategories` (i.e. precomposition in `catInfinitySimplicial`) by a functor
`f : A ⟶ B` is literally `L.map (equivalenceCoreMap ((pre f).app Z))`. -/
private theorem homIsoULiftEquivalenceCore_whisker {A B Z : SmallQuasicategory.{u + 1}}
    (f : A.1 ⟶ B.1) :
    eHomWhiskerLeft SSet.{u + 2}
        (ForgetEnrichment.of SSet.{u + 2} (show ambientOppositeQuasicategories.{u + 1} from op Z))
        ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv A B f)) ≫
      (catInfinity.homIsoULiftEquivalenceCore A Z).hom =
    (catInfinity.homIsoULiftEquivalenceCore B Z).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f).app Z.1)) := by
  have hMono : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCore ((ihom A.1).obj Z.1)).ι ≫
      simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1) := by
    have := catInfinity.homIsoULiftEquivalenceCore_hom_comp A Z
    have hEq : (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom A.1).obj Z.1)).ι ≫
        simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1 =
        (catInfinity.homIsoULiftEquivalenceCore A Z).inv ≫ catInfinity.homInclusion A Z := by
      rw [Iso.eq_inv_comp]; exact this
    rw [hEq]; infer_instance
  apply (cancel_mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
    (equivalenceCore ((ihom A.1).obj Z.1)).ι ≫
    simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1)).1
  rw [Category.assoc, catInfinity.homIsoULiftEquivalenceCore_hom_comp A Z]
  have hR : ((catInfinity.homIsoULiftEquivalenceCore B Z).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f).app Z.1))) ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom A.1).obj Z.1)).ι ≫
      simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1 =
      catInfinity.homInclusion B Z ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).app (catInfinity.lift Z) := by
    calc ((catInfinity.homIsoULiftEquivalenceCore B Z).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f).app Z.1))) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom A.1).obj Z.1)).ι ≫
          simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1
        = (catInfinity.homIsoULiftEquivalenceCore B Z).hom ≫
          ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom B.1).obj Z.1)).ι ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map ((pre f).app Z.1)) ≫
          simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1 := by
            rw [Category.assoc, ← Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map _),
              ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, equivalenceCoreMap_ι,
              (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, Category.assoc]
      _ = ((catInfinity.homIsoULiftEquivalenceCore B Z).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom B.1).obj Z.1)).ι ≫
          simplicialULiftExpComparison.{u + 1, u + 2} B.1 Z.1) ≫
          (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).app (catInfinity.lift Z) := by
            rw [Category.assoc ((SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore _).ι),
              simplicialULiftExpComparison_pre f Z.1]
            simp only [Category.assoc]
      _ = catInfinity.homInclusion B Z ≫
          (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).app (catInfinity.lift Z) :=
            congrArg (· ≫ _) (catInfinity.homIsoULiftEquivalenceCore_hom_comp B Z)
  rw [hR]
  have hL : eHomWhiskerLeft SSet.{u + 2}
        (ForgetEnrichment.of SSet.{u + 2} (show ambientOppositeQuasicategories.{u + 1} from op Z))
        ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv A B f)) =
      (ρ_ (B ⟶[SSet.{u + 2}] Z)).inv ≫
        ((B ⟶[SSet.{u + 2}] Z) ◁ catInfinity.homPointEquiv A B f) ≫
        (β_ (B ⟶[SSet.{u + 2}] Z) (A ⟶[SSet.{u + 2}] B)).hom ≫
        eComp SSet.{u + 2} A B Z := rfl
  rw [hL, Category.assoc, Category.assoc, Category.assoc, catInfinity.eComp_homInclusion A B Z]
  have h1 : (ρ_ (B ⟶[SSet.{u + 2}] Z)).inv ≫
      ((B ⟶[SSet.{u + 2}] Z) ◁ catInfinity.homPointEquiv A B f) ≫
      (β_ (B ⟶[SSet.{u + 2}] Z) (A ⟶[SSet.{u + 2}] B)).hom =
      (λ_ (B ⟶[SSet.{u + 2}] Z)).inv ≫
      (catInfinity.homPointEquiv A B f ▷ (B ⟶[SSet.{u + 2}] Z)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc (ρ_ (B ⟶[SSet.{u + 2}] Z)).inv ≫
        ((B ⟶[SSet.{u + 2}] Z) ◁ catInfinity.homPointEquiv A B f) ≫
        (β_ (B ⟶[SSet.{u + 2}] Z) (A ⟶[SSet.{u + 2}] B)).hom ≫
        (catInfinity.homInclusion A B ⊗ₘ catInfinity.homInclusion B Z) ≫
        MonoidalClosed.comp (catInfinity.lift A) (catInfinity.lift B) (catInfinity.lift Z)
      = ((ρ_ (B ⟶[SSet.{u + 2}] Z)).inv ≫
          ((B ⟶[SSet.{u + 2}] Z) ◁ catInfinity.homPointEquiv A B f) ≫
          (β_ (B ⟶[SSet.{u + 2}] Z) (A ⟶[SSet.{u + 2}] B)).hom) ≫
        (catInfinity.homInclusion A B ⊗ₘ catInfinity.homInclusion B Z) ≫
        MonoidalClosed.comp (catInfinity.lift A) (catInfinity.lift B) (catInfinity.lift Z) := by
          simp only [Category.assoc]
    _ = ((λ_ (B ⟶[SSet.{u + 2}] Z)).inv ≫
          (catInfinity.homPointEquiv A B f ▷ (B ⟶[SSet.{u + 2}] Z))) ≫
        (catInfinity.homInclusion A B ⊗ₘ catInfinity.homInclusion B Z) ≫
        MonoidalClosed.comp (catInfinity.lift A) (catInfinity.lift B) (catInfinity.lift Z) :=
          congrArg (· ≫ _) h1
    _ = catInfinity.homInclusion B Z ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f)).app (catInfinity.lift Z) := by
          rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
            Category.id_comp, catInfinity.homPointEquiv_homInclusion f, tensorHom_def',
            Category.assoc, curry'_whiskerRight_comp, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- Strict vertex fiber version of `overcategoryLPosetIso`: the fiber over `z` of the overcategory
of `q : nerve LPoset ⟶ C` is strictly the pullback of the two edge fibers over the target vertex. -/
private def overcategoryFiberLPosetIso {C : SSet.{v}} (q : nerve LPoset.{v} ⟶ C)
    (z : (Δ[0] : SSet.{v}) ⟶ C) :
    simplicialOvercategoryFiber q z ≅
      pullback
        (simplicialOvercategoryFiberRestrict (p := lPosetInclU ≫ q)
          (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
          (Category.assoc _ _ _).symm z)
        (simplicialOvercategoryFiberRestrict (p := lPosetInclD ≫ q)
          (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
          (by rw [← Category.assoc, isPushout_nerveLPoset.w]) z) := by
  let rU := simplicialOvercategoryFiberRestrict (p := q) (r := lPosetInclU ≫ q) lPosetInclU rfl z
  let rD := simplicialOvercategoryFiberRestrict (p := q) (r := lPosetInclD ≫ q) lPosetInclD rfl z
  have hCond : rU ≫ simplicialOvercategoryFiberRestrict (p := lPosetInclU ≫ q)
      (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
      (Category.assoc _ _ _).symm z =
      rD ≫ simplicialOvercategoryFiberRestrict (p := lPosetInclD ≫ q)
      (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
      (by rw [← Category.assoc, isPushout_nerveLPoset.w]) z := by
    apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective; apply Subtype.ext
    rw [simplicialOvercategoryFiberHomEquiv_restrict, simplicialOvercategoryFiberHomEquiv_restrict]
    dsimp only [rU, rD]
    rw [← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q) lPosetInclU rfl z),
      ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q) lPosetInclD rfl z),
      simplicialOvercategoryFiberHomEquiv_restrict, simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp]
    congr 2; apply Prod.ext
    · exact (Category.id_comp _).trans (Category.id_comp _).symm
    · exact isPushout_nerveLPoset.w
  have hPb : IsPullback rU rD
      (simplicialOvercategoryFiberRestrict (p := lPosetInclU ≫ q)
        (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
        (Category.assoc _ _ _).symm z)
      (simplicialOvercategoryFiberRestrict (p := lPosetInclD ≫ q)
        (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ q) (stdSimplex.δ (0 : Fin 2))
        (by rw [← Category.assoc, isPushout_nerveLPoset.w]) z) := by
    refine ⟨⟨hCond⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)⟩⟩
    · have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft s.pt) :=
        simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan s.pt
      let po := (simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}
      let aU := simplicialOvercategoryFiberHomEquiv (lPosetInclU ≫ q) z s.pt s.fst
      let aD := simplicialOvercategoryFiberHomEquiv (lPosetInclD ≫ q) z s.pt s.snd
      have hAgree : (simplicialJoinFixedLeft s.pt).map (stdSimplex.δ (0 : Fin 2)) ≫ aU.val =
          (simplicialJoinFixedLeft s.pt).map (stdSimplex.δ (0 : Fin 2)) ≫ aD.val := by
        have h := congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv _ z s.pt k).val) s.condition
        rw [simplicialOvercategoryFiberHomEquiv_restrict,
          simplicialOvercategoryFiberHomEquiv_restrict] at h
        exact h
      let desc := po.desc aU.val aD.val hAgree
      have hInl : simplicialJoinInl s.pt (nerve LPoset.{v}) ≫ desc =
          stdSimplex.isTerminalObj₀.from s.pt ≫ z := by
        have h1 : simplicialJoinInl s.pt (Δ[1] : SSet.{v}) ≫
            (simplicialJoinFixedLeft s.pt).map lPosetInclU =
            simplicialJoinInl s.pt (nerve LPoset.{v}) := by
          change simplicialJoinInl s.pt Δ[1] ≫
            simplicialJoinBifunctor.map (𝟙 s.pt ×ₘ lPosetInclU) = _
          rw [simplicialJoinInl_naturality, Category.id_comp]
        calc simplicialJoinInl s.pt (nerve LPoset.{v}) ≫ desc
            = (simplicialJoinInl s.pt Δ[1] ≫ (simplicialJoinFixedLeft s.pt).map lPosetInclU) ≫ desc :=
              congrArg (· ≫ desc) h1.symm
          _ = simplicialJoinInl s.pt Δ[1] ≫ (simplicialJoinFixedLeft s.pt).map lPosetInclU ≫ desc :=
              Category.assoc _ _ _
          _ = simplicialJoinInl s.pt Δ[1] ≫ aU.val :=
              congrArg (simplicialJoinInl s.pt Δ[1] ≫ ·) (po.inl_desc _ _ _)
          _ = stdSimplex.isTerminalObj₀.from s.pt ≫ z := aU.property.1
      have hInr : simplicialJoinInr s.pt (nerve LPoset.{v}) ≫ desc = q := by
        apply isPushout_nerveLPoset.hom_ext
        · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 s.pt) lPosetInclU,
            Category.assoc]
          change _ ≫ (simplicialJoinFixedLeft s.pt).map lPosetInclU ≫ desc = _
          rw [po.inl_desc]; exact aU.property.2
        · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 s.pt) lPosetInclD,
            Category.assoc]
          change _ ≫ (simplicialJoinFixedLeft s.pt).map lPosetInclD ≫ desc = _
          rw [po.inr_desc]; exact aD.property.2
      exact (simplicialOvercategoryFiberHomEquiv q z s.pt).symm ⟨desc, hInl, hInr⟩
    · have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft s.pt) :=
        simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan s.pt
      apply (simplicialOvercategoryFiberHomEquiv (lPosetInclU ≫ q) z s.pt).injective
      apply Subtype.ext
      rw [simplicialOvercategoryFiberHomEquiv_restrict, Equiv.apply_symm_apply]
      exact ((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).inl_desc _ _ _
    · have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft s.pt) :=
        simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan s.pt
      apply (simplicialOvercategoryFiberHomEquiv (lPosetInclD ≫ q) z s.pt).injective
      apply Subtype.ext
      rw [simplicialOvercategoryFiberHomEquiv_restrict, Equiv.apply_symm_apply]
      exact ((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).inr_desc _ _ _
    · have : PreservesColimitsOfShape WalkingSpan (simplicialJoinFixedLeft s.pt) :=
        simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan s.pt
      apply (simplicialOvercategoryFiberHomEquiv q z s.pt).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply]
      apply ((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).hom_ext
      · rw [((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).inl_desc]
        have h := congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv (lPosetInclU ≫ q) z s.pt k).val) hm1
        rw [simplicialOvercategoryFiberHomEquiv_restrict] at h; exact h
      · rw [((simplicialJoinFixedLeft s.pt).map_isPushout isPushout_nerveLPoset.{v}).inr_desc]
        have h := congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv (lPosetInclD ≫ q) z s.pt k).val) hm2
        rw [simplicialOvercategoryFiberHomEquiv_restrict] at h; exact h
  exact hPb.isoPullback

private def edgePosetObj (A B : SmallQuasicategory.{u + 1}) (i : ULift.{u + 2} (Fin 2)) :
    ambientOppositeQuasicategories.{u + 1} :=
  match i with
  | ⟨0⟩ => op B
  | ⟨1⟩ => op A

private def edgePosetMap {A B : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1)
    (i j : ULift.{u + 2} (Fin 2)) (h : i ≤ j) :
    (edgePosetObj A B j).unop.1 ⟶ (edgePosetObj A B i).unop.1 :=
  match i, j, h with
  | ⟨0⟩, ⟨0⟩, _ => 𝟙 B.1
  | ⟨0⟩, ⟨1⟩, _ => f
  | ⟨1⟩, ⟨1⟩, _ => 𝟙 A.1
  | ⟨1⟩, ⟨0⟩, h' => False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) h')

/-- The 2-element poset functor encoding a single morphism `f : A ⟶ B` in
`ambientOppositeQuasicategories.{u + 1}` (as `op B → op A`). -/
private def edgePosetFunctor {A B : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1) :
    ULift.{u + 2} (Fin 2) ⥤ ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1} where
  obj i := ForgetEnrichment.of SSet.{u + 2} (edgePosetObj A B i)
  map {i j} h := (eHomEquiv SSet.{u + 2}).symm
    (catInfinity.homPointEquiv (edgePosetObj A B j).unop (edgePosetObj A B i).unop
      (edgePosetMap f i j (leOfHom h)))
  map_id i := by
    apply (eHomEquiv SSet.{u + 2}).injective
    have hid : edgePosetMap f i i le_rfl = 𝟙 (edgePosetObj A B i).unop.1 := by
      rcases i with ⟨i⟩; fin_cases i <;> rfl
    rw [Equiv.apply_symm_apply, eHomEquiv_id, hid, catInfinity.homPointEquiv_id]; rfl
  map_comp {i j k} u v := by
    apply (eHomEquiv SSet.{u + 2}).injective
    have hcomp : edgePosetMap f j k (leOfHom v) ≫ edgePosetMap f i j (leOfHom u) =
        edgePosetMap f i k (le_trans (leOfHom u) (leOfHom v)) := by
      rcases i with ⟨i⟩; rcases j with ⟨j⟩; rcases k with ⟨k⟩
      have hu : i ≤ j := (leOfHom u : ULift.up i ≤ ULift.up j)
      have hv : j ≤ k := (leOfHom v : ULift.up j ≤ ULift.up k)
      fin_cases i <;> fin_cases j <;> fin_cases k
      · exact Category.id_comp _
      · exact Category.comp_id _
      · exfalso; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hv
      · exact Category.id_comp _
      · exfalso; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hu
      · exfalso; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hu
      · exfalso; exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hv
      · exact Category.id_comp _
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      ← hcomp, catInfinity.homPointEquiv_comp]; rfl

/-- The 1-simplex `Δ[1] ⟶ ambientOppositeCatInfinity` of `edgePosetFunctor f`. -/
private abbrev edgePosetDiagram {A B : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1) :
    (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
  (stdSimplex.isoNerve.{u + 2} 1).hom ≫ nerveMap (edgePosetFunctor f) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1})

private theorem edgePosetDiagram_δ_one {A B : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1) :
    stdSimplex.δ (1 : Fin 2) ≫ edgePosetDiagram f =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op B)) := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl

private theorem edgePosetDiagram_δ_zero {A B : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1) :
    stdSimplex.δ (0 : Fin 2) ≫ edgePosetDiagram f =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A)) := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl

private theorem edgePosetDiagram_eq_opEdge {A B : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1) :
    (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map (edgePosetDiagram f ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
    catInfinityEdgeOf f := by
  let w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op B))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌ :=
    SSet.yonedaEquiv ((simplicialOvercategoryFiberHomEquiv _ _ Δ[0]).symm
      ⟨(simplicialJoinStdIso.{u + 2} 0 0).hom ≫ edgePosetDiagram f,
        by rw [← Category.assoc, simplicialJoinStdIso_inl]
           exact (congrArg (· ≫ edgePosetDiagram f) (congrArg stdSimplex.map (by decide :
             AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 1))).trans
             ((edgePosetDiagram_δ_one f).trans (SSet.comp_const _ _).symm),
        by rw [← Category.assoc, simplicialJoinStdIso_inr]
           exact (congrArg (· ≫ edgePosetDiagram f) (congrArg stdSimplex.map (by decide :
             AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0))).trans
             (edgePosetDiagram_δ_zero f)⟩)
  have heW : (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val =
      edgePosetDiagram f := by
    dsimp only [w]
    rw [Equiv.symm_apply_apply]
    exact (congrArg ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫ ·)
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _))).trans (Iso.inv_hom_id_assoc _ _)
  have hFun : fiberVertexFunctor A B w = f := by
    change catInfinity.homVertexEquiv A B (fiberVertexHom A B w) = f
    have hHom : fiberVertexHom A B w = (catInfinity.homVertexEquiv A B).symm f := by
      have key : ∀ (e₁ e₂ : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op B) (op A)),
          e₁.val = e₂.val →
          coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op B) (op A) e₁ =
            coherentNerveEdgeEquiv (C := ambientOppositeQuasicategories.{u + 1}) (op B) (op A) e₂ := by
        intro e₁ e₂ h; exact congrArg _ (Subtype.ext h)
      let eD : CoherentNerveEdge (C := ambientOppositeQuasicategories.{u + 1}) (op B) (op A) :=
        ⟨edgePosetDiagram f,
          by rw [show stdSimplex.map (SimplexCategory.δ 1) = stdSimplex.δ 1 from rfl,
            edgePosetDiagram_δ_one, SSet.yonedaEquiv_const]; exact Equiv.apply_symm_apply _ _,
          by rw [show stdSimplex.map (SimplexCategory.δ 0) = stdSimplex.δ 0 from rfl,
            edgePosetDiagram_δ_zero, SSet.yonedaEquiv_const]; exact Equiv.apply_symm_apply _ _⟩
      dsimp only [fiberVertexHom]
      refine (key _ eD heW).trans ?_
      have hGen : ∀ {C : SmallSimplicialCategory.{u + 2}}
          (F_e : ULift.{u + 2} (Fin 2) ⥤ ForgetEnrichment SSet.{u + 2} C)
          (e : CoherentNerveEdge (C := C)
            (ForgetEnrichment.to SSet.{u + 2} (F_e.obj ⟨0⟩))
            (ForgetEnrichment.to SSet.{u + 2} (F_e.obj ⟨1⟩))),
          e.val = (stdSimplex.isoNerve.{u + 2} 1).hom ≫ nerveMap F_e ≫
            ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} C) →
          coherentNerveEdgeEquiv (C := C) _ _ e =
            SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 2}
              (F_e.map (homOfLE (show (⟨0⟩ : ULift.{u + 2} (Fin 2)) ≤ ⟨1⟩ by
                exact show (0 : Fin 2) ≤ 1 by decide)))) := by
        intro C F_e e he
        rw [coherentNerveEdgeEquiv_apply]
        have hY : SSet.yonedaEquiv e.val =
            ordinaryChainSimplex ((nerveMap F_e).app (op ⦋1⦌)
              ((stdSimplex.isoNerve.{u + 2} 1).hom.app (op ⦋1⦌)
                (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))))) := by
          rw [he, ← Category.assoc, SSet.yonedaEquiv_comp]
          rfl
        have hHomMap : ∀ {G₁ G₂ : cosimplicialThickening.obj ⦋1⦌ ⟶ C} (h : G₁ = G₂)
            (h0 : G₁.obj (ordinalZero 1) = ForgetEnrichment.to SSet.{u + 2} (F_e.obj ⟨0⟩))
            (h1 : G₁.obj (enrichedOrdinalLast 1) = ForgetEnrichment.to SSet.{u + 2} (F_e.obj ⟨1⟩)),
            RightMappingComparison.homMap G₁ h0 h1 =
              RightMappingComparison.homMap G₂ (h ▸ h0) (h ▸ h1) := by
          rintro _ _ rfl _ _; rfl
        rw [hHomMap hY]
        rfl
      have hRes := hGen (edgePosetFunctor f) eD rfl
      refine hRes.trans ?_
      dsimp only [edgePosetFunctor, edgePosetMap, edgePosetObj]
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hHom, Equiv.apply_symm_apply]
  rw [← heW, ← hFun]
  exact opIso_edge_eq_catInfinityEdgeOf w

/-- Restricting any vertex `w` of `simplicialOvercategoryFiber (edgePosetDiagram f) (const (op Z))`
to its two endpoints `op B` and `op A` gives functors related by `w₁ ≃ f ≫ w₀`. -/
private theorem areHomotopic_fiberVertexFunctor_of_edgeRestrict
    {A B Z : SmallQuasicategory.{u + 1}} (f : A.1 ⟶ B.1)
    (w : (simplicialOvercategoryFiber (edgePosetDiagram f)
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z)))) _⦋0⦌) :
    let w₀ := (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
      (edgePosetDiagram_δ_one f) _).app (op ⦋0⦌) w
    let w₁ := (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
      (edgePosetDiagram_δ_zero f) _).app (op ⦋0⦌) w
    AreHomotopic (fiberVertexFunctor A Z w₁) (f ≫ fiberVertexFunctor B Z w₀) := by
  intro w₀ w₁
  have := Z.2
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 0 1).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = edgePosetDiagram f := by
    dsimp only [σ]; rw [← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[1] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [h0]
    exact (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).property.2
  have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w₀)).val := by
    dsimp only [σ]; rw [← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0, show AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (2 : Fin 3) by decide] at hNat
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 0 1).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h2, Category.assoc]
    congr 1
    have hw₀ : SSet.yonedaEquiv.symm w₀ = SSet.yonedaEquiv.symm w ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) (edgePosetDiagram_δ_one f) _ :=
      (SSet.yonedaEquiv_symm_comp w _).symm
    rw [hw₀, simplicialOvercategoryFiberHomEquiv_restrict]
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w₁)).val := by
    dsimp only [σ]; rw [← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0, show AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 3) by decide] at hNat
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 0 1).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h1, Category.assoc]
    congr 1
    have hw₁ : SSet.yonedaEquiv.symm w₁ = SSet.yonedaEquiv.symm w ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero f) _ :=
      (SSet.yonedaEquiv_symm_comp w _).symm
    rw [hw₁, simplicialOvercategoryFiberHomEquiv_restrict]
  let σCat : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    (stdSimplex.opIso.{u + 2} ⦋2⦌).inv ≫
      SSet.opFunctor.map (σ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom
  have hOpDelta (k : Fin 3) :
      stdSimplex.δ k ≫ (stdSimplex.opIso.{u + 2} ⦋2⦌).inv =
        (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ k.rev) := by
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    apply stdSimplex.ext; intro i
    fin_cases k <;> fin_cases i <;> rfl
  refine areHomotopic_catInfinity_twoSimplex σCat ?_ ?_ ?_
  · dsimp only [σCat]
    have hd2 := hOpDelta 2
    rw [show (2 : Fin 3).rev = 0 by decide] at hd2
    rw [← Category.assoc, hd2, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
      ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), hσ₀]
    exact edgePosetDiagram_eq_opEdge f
  · dsimp only [σCat]
    have hd0 := hOpDelta 0
    rw [show (0 : Fin 3).rev = 2 by decide] at hd0
    rw [← Category.assoc, hd0, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
      ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), hσ₂]
    exact opIso_edge_eq_catInfinityEdgeOf w₀
  · dsimp only [σCat]
    have hd1 := hOpDelta 1
    rw [show (1 : Fin 3).rev = 1 by decide] at hd1
    rw [← Category.assoc, hd1, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
      ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (1 : Fin 3)), hσ₁]
    exact opIso_edge_eq_catInfinityEdgeOf w₁

end SqDiagram

end

end HigherToposTheory.EtaleSliceFullFaithfulness
