module

public import HigherToposTheory.Chapter7.WielandLoopSpaceSheaf
public import HigherToposTheory.Chapter4.StrictConstantSections
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import all HigherToposTheory.Chapter7.WielandLoopSpaceSheaf
import all HigherToposTheory.Chapter7.WielandLoopSpacePresheaf
import all HigherToposTheory.Chapter7.WielandCoveringSieveLimits
import all HigherToposTheory.Chapter7.WielandDeckRelativeNerveSections
import all HigherToposTheory.Chapter5.ConstantDiagramUndercategories
import all HigherToposTheory.Chapter4.StrictConstantSections
import all HigherToposTheory.Chapter4.StrictCanonicalSections

/-!
# Constant presheaf descent on the Wieland site

For the constant presheaf in Warning 7.2.2.31, the restriction to the deck
groupoid of a period projection is a trivial action. Its limit condition
is precisely the weak equivalence of the diagonal into maps out of the
classifying space of the finite kernel. For a strict period increase this
is the remaining input from the Sullivan theorem and p-completeness.
For identical periods the diagonal is already an isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed
open HigherToposTheory.RelativeNerve HigherToposTheory.FunctorAccessibility
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.WielandProfiniteSite

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]

section DeckGroup

variable {m n : ℕ} (h : n ≤ m)

/-- The finite kernel has the order of the corresponding cyclic p-group. -/
theorem singularCoverGroup_card : Nat.card (singularCoverGroup p h) = p ^ (m - n) := by
  let f := (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ n))).toAddMonoidHom
  have hc : Nat.card f.ker * Nat.card (ZMod (p ^ n)) = Nat.card (ZMod (p ^ m)) :=
    AddSubgroup.card_ker_mul_card_of_surjective (f := f) (ZMod.castHom_surjective (pow_dvd_pow p h))
  rw [Nat.card_zmod, Nat.card_zmod] at hc
  change Nat.card f.ker = _
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n)
  rw [hc, ← pow_add, Nat.sub_add_cancel h]

/-- Identify the actual kernel with the cyclic group indexed by the period difference. -/
def deckCyclicEquiv : singularCoverGroup p h ≃* Multiplicative (ZMod (p ^ (m - n))) := by
  apply mulEquivOfCyclicCardEq
  rw [singularCoverGroup_card]
  exact (Nat.card_zmod _).symm

end DeckGroup

private theorem groupNerveMap_isIso {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    IsIso (nerveMap e.toSingleObjEquiv.functor) := by
  refine ⟨⟨nerveMap e.symm.toSingleObjEquiv.functor, ?_, ?_⟩⟩
  · change nerveMap (e.toSingleObjEquiv.functor ⋙ e.symm.toSingleObjEquiv.functor) = nerveMap (𝟭 _)
    congr 1
    fapply CategoryTheory.Functor.ext
    · intro x
      rfl
    · intro x y f
      change e.symm (e f) = _
      simp
  · change nerveMap (e.symm.toSingleObjEquiv.functor ⋙ e.toSingleObjEquiv.functor) = nerveMap (𝟭 _)
    congr 1
    fapply CategoryTheory.Functor.ext
    · intro x
      rfl
    · intro x y f
      change e (e.symm f) = _
      simp

private theorem constantDiagramMap_pre {B C A : SSet.{0}} (f : B ⟶ C) :
    constantDiagramMap C A ≫ (MonoidalClosed.pre f).app A = constantDiagramMap B A := by
  rw [constantDiagramMap, curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd]
  rfl

local instance : simplicialGeometricWeakEquivalences.{0}.RespectsIso := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- Changing the group by an isomorphism preserves the diagonal test. -/
theorem constantDiagramMap_weak_iff_groupEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (A : SSet.{0}) :
    simplicialGeometricWeakEquivalences (constantDiagramMap (nerve (SingleObj G)) A) ↔
      simplicialGeometricWeakEquivalences (constantDiagramMap (nerve (SingleObj H)) A) := by
  let f := nerveMap e.toSingleObjEquiv.functor
  let : IsIso f := groupNerveMap_isIso e
  let : IsIso ((MonoidalClosed.pre f).app A) := by
    refine ⟨⟨(MonoidalClosed.pre (inv f)).app A, ?_, ?_⟩⟩
    · rw [← NatTrans.comp_app, ← pre_map, IsIso.inv_hom_id, pre_id]
      rfl
    · rw [← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id]
      rfl
  rw [← constantDiagramMap_pre f]
  exact simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _

private theorem groupNerve_subsingleton (G : Type) [Group G] [Subsingleton G]
    (d : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (SingleObj G)).obj d) := by
  refine ⟨fun σ τ => ?_⟩
  fapply CategoryTheory.Functor.ext
  · intro i
    exact Subsingleton.elim _ _
  · intro i j f
    exact Subsingleton.elim (α := G) _ _

omit [Fact p.Prime] in
/-- Over an unchanged period the deck kernel is trivial, so the diagonal
into its classifying-space mapping object is an actual isomorphism. -/
theorem constantDeckDiagonal_isIso_refl (n : ℕ) (A : SSet.{0}) :
    IsIso (constantDiagramMap (nerve (SingleObj (singularCoverGroup p (le_refl n)))) A) := by
  let G := singularCoverGroup p (le_refl n)
  have hG : Subsingleton G := by
    refine ⟨fun a b => ?_⟩
    let x := Multiplicative.toAdd a
    let y := Multiplicative.toAdd b
    have hx : x.val = 0 := by
      have hx' := x.property
      change ZMod.castHom (pow_dvd_pow p (le_refl n)) (ZMod (p ^ n)) x.val = 0 at hx'
      simpa only [ZMod.castHom_self, RingHom.id_apply] using hx'
    have hy : y.val = 0 := by
      have hy' := y.property
      change ZMod.castHom (pow_dvd_pow p (le_refl n)) (ZMod (p ^ n)) y.val = 0 at hy'
      simpa only [ZMod.castHom_self, RingHom.id_apply] using hy'
    exact congrArg Multiplicative.ofAdd (Subtype.ext (hx.trans hy.symm))
  exact constantDiagramMap_isIso_of_subsingleton A (nerveVertex (SingleObj.star G))
    (@groupNerve_subsingleton G _ hG)

variable (K : TopCat.{0})

section DeckCone

variable {m n : ℕ} (h : n ≤ m)

/-- The canonical restriction family of the constant diagram is the
identity family on the actual finite deck groupoid. -/
theorem constantDeckCone_family :
    ordinaryConeFamily (wielandDeckSiteCone p h)
      ((Functor.const (WielandObj p)ᵒᵖ).obj (TopCat.toSSet.obj K)) =
    𝟙 ((Functor.const (SingleObj (singularCoverGroup p h))).obj (TopCat.toSSet.obj K)) := by
  apply NatTrans.ext
  funext x
  rfl

/-- The finite covering test in the original spaces model is precisely the
constant-map diagonal for the nerve of the actual kernel group. -/
theorem constantDeckCone_isLimit_iff :
    IsLimitDiagram (strictKanCone (nerveLeftCone (wielandDeckSiteCone p h))
      ((Functor.const (WielandObj p)ᵒᵖ).obj (TopCat.toSSet.obj K))
      (fun _ => singularSet_kanComplex K)) ↔
    simplicialGeometricWeakEquivalences
      (constantDiagramMap (nerve (SingleObj (singularCoverGroup p h))) (TopCat.toSSet.obj K)) := by
  rw [isLimitDiagram_ordinaryCone_iff_constFamily, constantDeckCone_family,
    ← constantSectionIso_diagonal]
  exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).symm

end DeckCone

/-- The sole remaining input to constant descent is the weak equivalence
of the classifying-space diagonal for every proper period projection. -/
def ConstantDeckDiagonals : Prop :=
  ∀ {m n : ℕ} (h : n < m), simplicialGeometricWeakEquivalences
    (constantDiagramMap (nerve (SingleObj (singularCoverGroup p h.le))) (TopCat.toSSet.obj K))

/-- Equivalently, it suffices to test the diagonal on the standard cyclic
group of order p^d for each positive d. Every such group occurs, already
among the projections to the level-zero quotient. -/
theorem constantDeckDiagonals_iff_cyclic :
    ConstantDeckDiagonals p K ↔ ∀ d : ℕ, 0 < d →
      simplicialGeometricWeakEquivalences
        (constantDiagramMap (nerve (SingleObj (Multiplicative (ZMod (p ^ d)))))
          (TopCat.toSSet.obj K)) := by
  constructor
  · intro hDiag d hd
    have ht := (constantDiagramMap_weak_iff_groupEquiv (deckCyclicEquiv p hd.le) _).1 (hDiag hd)
    simpa only [Nat.sub_zero] using ht
  · intro hDiag m n h
    exact (constantDiagramMap_weak_iff_groupEquiv (deckCyclicEquiv p h.le) _).2
      (hDiag _ (Nat.sub_pos_of_lt h))

/-- The constant singular presheaf is a native sheaf given the finite
cyclic diagonal input of HTT Warning 7.2.2.31. -/
theorem circleConstantSpacePresheaf_mem_wielandInfinitySheaves
    (hDiag : ConstantDeckDiagonals p K) :
    circleConstantSpacePresheaf p K ∈ (wielandInfinitySheaves p).obj (op ⦋0⦌) := by
  apply mem_wielandInfinitySheaves_of_deckLimits
    ((Functor.const (WielandObj p)ᵒᵖ).obj (TopCat.toSSet.obj K))
    (fun _ => singularSet_kanComplex K) _ (Equiv.symm_apply_apply _ _)
  intro m n h
  apply (constantDeckCone_isLimit_iff p K h).2
  rcases h.eq_or_lt with he | hlt
  · subst m
    let := constantDeckDiagonal_isIso_refl p n (TopCat.toSSet.obj K)
    exact simplicialGeometricWeakEquivalences.of_isIso _
  exact hDiag hlt

/-- The constant presheaf as a vertex of the actual sheaf category. -/
def circleConstantSpaceSheaf (hDiag : ConstantDeckDiagonals p K) :
    (wielandInfinitySheaves p : SSet.{1}) _⦋0⦌ :=
  ⟨circleConstantSpacePresheaf p K, circleConstantSpacePresheaf_mem_wielandInfinitySheaves p K hDiag⟩

theorem circleConstantSpaceSheaf_val (hDiag : ConstantDeckDiagonals p K) :
    (circleConstantSpaceSheaf p K hDiag).val = circleConstantSpacePresheaf p K := rfl

/-- The original inclusion of constant loops, restricted to the full
subcategory of sheaves without changing the underlying edge. -/
def circleLoopConstantSheafEdge (L : CompactlyGeneratedWeakHausdorff.{0})
    (hDiag : ConstantDeckDiagonals p (cgForgetToTop.obj L)) :
    Edge (circleConstantSpaceSheaf p (cgForgetToTop.obj L) hDiag) (circleLoopSpaceSheaf p L) := by
  let e := circleLoopConstantEdge p (cgForgetToTop.obj L)
  refine ⟨⟨e.edge, ?_⟩, Subtype.ext e.src_eq, Subtype.ext e.tgt_eq⟩
  unfold wielandInfinitySheaves SiteSheaves.sheavesOnSite
  rw [mem_fullSubcategory_obj]
  intro v
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) from by
          ext j
          fin_cases j
          rfl]
    change LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps (wielandInfinityTopology p))
      ((printedPresheaves (nerve (WielandObj p))).δ 1 e.edge)
    rw [e.src_eq]
    exact (SiteSheaves.mem_sheavesOnSite_iff _ _).1
      (circleConstantSpacePresheaf_mem_wielandInfinitySheaves p _ hDiag)
  · rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) from by
          ext j
          fin_cases j
          rfl]
    change LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps (wielandInfinityTopology p))
      ((printedPresheaves (nerve (WielandObj p))).δ 0 e.edge)
    rw [e.tgt_eq]
    exact (SiteSheaves.mem_sheavesOnSite_iff _ _).1
      (circleLoopSpacePresheaf_mem_wielandInfinitySheaves L)

theorem circleLoopConstantSheafEdge_val (L : CompactlyGeneratedWeakHausdorff.{0})
    (hDiag : ConstantDeckDiagonals p (cgForgetToTop.obj L)) :
    (circleLoopConstantSheafEdge p L hDiag).edge.val =
      (circleLoopConstantEdge p (cgForgetToTop.obj L)).edge := rfl

end HigherToposTheory.WielandProfiniteSite
