module

public import HigherToposTheory.Chapter6.ConnectivityBaseChange
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightExact
import all HigherToposTheory.Chapter6.ConnectivityInvariance
import all HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Images in an ∞-topos

Every morphism `f : a ⟶ b` of an ∞-topos is an effective epimorphism followed by a monomorphism,
that is, by a `(-1)`-truncated morphism. The middle object is the image of `f`.

The book constructs the image as the geometric realization of the Čech nerve of `f`
([HTT §6.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=604)). Here we use a different
description. For a morphism of diagrams of spaces the image is the pullback of a point of the
diagram of sets `x ↦ π₀(b x) / π₀(a x)`, see `Chapter7/InfinityToposConnectivity.lean`. A left exact
localization preserves effective epimorphisms and monomorphisms, and so carries this factorization
to a factorization of the same kind.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Invariance of truncated morphisms -/

private theorem isTruncatedMorphism_iff_of_edge_eq {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'} (h : f.edge = g.edge) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  obtain rfl : x = x' := by rw [← f.src_eq, ← g.src_eq, h]
  obtain rfl : y = y' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  obtain rfl := Edge.ext h
  rfl

/-- **Invariance of truncated morphisms.** Morphisms which are equivalent in `Fun(Δ¹, C)` are
`k`-truncated at the same time. -/
theorem isTruncatedMorphism_iff_of_areHomotopic {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge : (Δ[1] : SSet.{u}) ⟶ C)
      (SSet.yonedaEquiv.symm g.edge)) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  obtain ⟨a, h₀, h₁⟩ := (functionSpaceIsoClass_eq_iff_exists_coherentHomotopy _ _).1
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  let : ((ihom coherentIso.{u}).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  let e := Edge.mk' (SSet.yonedaEquiv a)
  have key (v : coherentIso.{u} _⦋0⦌) := (isRightFibration_of_trivialKanFibrations
    (trivialKanFibrations_coherentIsoEvaluation C v)).isTruncatedMorphism_map_iff k e
  have he (v : coherentIso.{u} _⦋0⦌) : (e.map (coherentIsoEvaluation C v)).edge =
      SSet.yonedaEquiv (a ≫ coherentIsoEvaluation C v) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  refine (isTruncatedMorphism_iff_of_edge_eq ?_).trans
    ((key coherentIso.x₀).symm.trans ((key coherentIso.x₁).trans
      (isTruncatedMorphism_iff_of_edge_eq ?_)))
  · rw [he, h₀, Equiv.apply_symm_apply]
  · rw [he, h₁, Equiv.apply_symm_apply]

/-! ### Images -/

variable {K X : SSet.{u + 1}} [K.Quasicategory] [X.Quasicategory]
  {L : (ihom K).obj spaces.{u} ⟶ X} {R : X ⟶ (ihom K).obj spaces.{u}}

private theorem comp_eq_of_square {D : Type*} [Category* D] {a b a' b' M : D} {i : a' ≅ a}
    {j : b' ≅ b} {f : a ⟶ b} {g : a' ⟶ b'} {p : a' ⟶ M} {m : M ⟶ b'} (h : p ≫ m = g)
    (hi : g ≫ j.hom = i.hom ≫ f) : (i.inv ≫ p) ≫ m ≫ j.hom = f := by
  rw [Category.assoc, reassoc_of% h, hi, Iso.inv_hom_id_assoc]

private theorem exists_image_of_localization
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) {a b : X _⦋0⦌} (f : Edge a b) :
    ∃ (M : X _⦋0⦌) (e : Edge a M) (m : Edge M b), IsEffectiveEpimorphism e ∧
      IsTruncatedMorphism (-1) m ∧ homMk e ≫ homMk m = homMk f := by
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 1}).op := small_simplexCategoryNerve_op
  have hD : IsCartesianFibration (arrowEndpoint D 1) :=
    (functorSpaces_hasSmallUniversalColimits K (simplexCategoryNerve.{u + 1}).op).1
  have hlim : ∀ ⦃J : SSet.{u + 1}⦄, J.Finite → ∀ p : J ⟶ D, ∃ c, IsInfinityLimit p c :=
    fun _ hJ p ↦ presheaves.finiteLimits_functorSpace K hJ p
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let adj := ordinaryAdjunction η hη
  let i (x : X _⦋0⦌) : HomotopyCategory.mk (L.app _ (R.app _ x)) ≅ HomotopyCategory.mk x :=
    @asIso _ _ _ _ (adj.counit.app (HomotopyCategory.mk x))
      (show IsIso (adj.counit.app (HomotopyCategory.mk x)) from inferInstance)
  have hi : homMk ((f.map R).map L) ≫ (i b).hom = (i a).hom ≫ homMk f :=
    adj.counit.naturality (homMk f)
  let g := f.map R
  obtain ⟨T, t, χ, τ, u, ht, hT, hu, hM⟩ := exists_discrete_quotient g
  obtain ⟨M, m, v, hm, hv, hpull, -⟩ := exists_pullback_point hD χ τ ht hT
  obtain ⟨p, hp⟩ := hpull _ _ _ hu
  obtain ⟨p, rfl⟩ := exists_edge_of_homotopyCategory_hom p
  change Edge (R.app _ a) M at p
  have hpL : IsEffectiveEpimorphism (p.map L) :=
    hAdj.isEffectiveEpimorphism_map hL (hM M m v hm hv p hp)
  have hmL := hL.isTruncatedMorphism_map hlim (-1) m hm
  have hpm : homMk (p.map L) ≫ homMk (m.map L) = homMk (g.map L) :=
    ((mapHomotopyCategory L).map_comp (homMk p) (homMk m)).symm.trans
      (congrArg (mapHomotopyCategory L).map hp)
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom ((i a).inv ≫ homMk (p.map L))
  obtain ⟨m', hm'⟩ := exists_edge_of_homotopyCategory_hom (homMk (m.map L) ≫ (i b).hom)
  change Edge a (L.app _ M) at e
  change Edge (L.app _ M) b at m'
  refine ⟨L.app _ M, e, m', ?_, ?_, ?_⟩
  · refine (isEffectiveEpimorphism_iff_of_areHomotopic (areHomotopic_of_commSq (i a)
      (Iso.refl _) ?_)).1 hpL
    exact (Category.comp_id _).trans (((Iso.eq_inv_comp _).1 he).symm)
  · refine (isTruncatedMorphism_iff_of_areHomotopic (areHomotopic_of_commSq (Iso.refl _)
      (i b) ?_)).1 hmL
    exact hm'.symm.trans (Category.id_comp _).symm
  · exact (congrArg₂ (· ≫ ·) he hm').trans (comp_eq_of_square hpm hi)

/-- **Images in an ∞-topos.** Every morphism `f : a ⟶ b` of an ∞-topos factors in the homotopy
category as an effective epimorphism `e : a ⟶ M` followed by a monomorphism `m : M ⟶ b`. -/
theorem IsInfinityTopos.exists_image {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {a b : X _⦋0⦌} (f : Edge a b) :
    ∃ (M : X _⦋0⦌) (e : Edge a M) (m : Edge M b), IsEffectiveEpimorphism e ∧
      IsTruncatedMorphism (-1) m ∧ homMk e ≫ homMk m = homMk f := by
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} _
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : K.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C.op).2 inferInstance
  let D := (ihom K).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  change PresheafAmbient.presheaves.{u, u + 1} C ≅ D at e
  have he : IsLeftExact e.inv := by
    let : D.op.Quasicategory := quasicategory_op
    let : (PresheafAmbient.presheaves.{u, u + 1} C).op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2
      (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map e.inv))
  refine exists_image_of_localization (K := K) (L := e.inv ≫ L) (R := R ≫ e.hom)
    (hAdj.of_endpointIso e.symm (Iso.refl X) (by simp) (by simp)) ?_ (he.comp hL) f
  exact hR.comp ((SimplicialFunctor.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1

end

end HigherToposTheory
