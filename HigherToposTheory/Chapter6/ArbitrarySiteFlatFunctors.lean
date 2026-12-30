module

public import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
public import HigherToposTheory.Chapter7.SheafLimitEquivalence
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import HigherToposTheory.Chapter6.GiraudLeftExactness
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter5.SmallLimitsOpposite
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Flat functors on representable cones for arbitrary sites (HTT Remark 6.2.3.21)

[HTT Remark 6.2.3.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=613)
(IAS April 9, 2017, printed p. 595 / PDF p. 613) notes that the essential-image
criterion of Proposition 6.2.3.20 (`HigherToposTheory.SiteSheafUniversalProperty`)
can be generalized to an arbitrary small ∞-category `C` with a Grothendieck topology
`J`, without assuming that `C` admits finite limits.

An exact flatness criterion for presheaves `P(C)` into an arbitrary (not
necessarily hypercomplete) ∞-topos `X` is supplied by G. Raptis and D. Schäppi,
*Flat functors in higher topos theory*
([arXiv:2208.13897](https://arxiv.org/pdf/2208.13897#page=4), Theorem 2.1 and
Corollary 2.5, pp. 4–7). The passage from `P(C)` to an arbitrary Grothendieck
topology `J` on `C` then follows by sheaf localization together with HTT Lemma
6.2.3.19 (generalizing HTT Proposition 6.2.3.20).

## Part I: ∞-topos arbitrary-site flatness and universal property

Let `C` be an arbitrary small ∞-category (no finite limits assumed), `J` a
Grothendieck topology on `C`, `L : P(C) → Shv(C)` a sheafification left adjoint,
and `X` an ∞-topos (or more generally a target satisfying the Giraud axioms).
Composition with `L ∘ j` defines the fully faithful functor
`PresheafAmbient.sheafYonedaRestriction L X : Fun^*(Shv(C), X) → Fun(C, X)`.

- `PreservesRepresentableFiniteLimits`: a functor `L_f : P(C) → X` preserves the
  limit cone in `P(C)` of `j ∘ g` for every finite simplicial set `K` and every
  `g : K → C`.
- `PreservesRepresentableCospansAndTerminal`: the same condition tested only on the
  empty diagram `⊥_ SSet` and representable cospans `g : Λ[2, 2] → C`.
- `preservesRepresentableFiniteLimits_iff_canonicalComparison`: reformulation via
  equivalence of the canonical comparison edge `L_f(lim_K (j ∘ g)) → lim_K (L_f ∘ j ∘ g)`
  (`SheafLimitEquivalence.coneComparisonApexEdge`).
- `isLeftExact_of_preservesRepresentableCospansAndTerminal_of_giraud`,
  `isLeftExact_iff_preservesRepresentableCospansAndTerminal`,
  `isLeftExact_iff_preservesRepresentableFiniteLimits`: **Raptis–Schäppi Theorem 2.1**
  for any small-colimit-preserving `L_f : P(C) → X` into a Giraud target / ∞-topos `X`.
- `IsFlatOnRepresentableCones` and `IsFlatOnRepresentableCospansAndTerminal`: flatness
  of `f : C → X` tested on its unique small-colimit-preserving Yoneda extension
  `L_f : P(C) → X` (proven independent of the chosen extension by
  `isFlatOnRepresentableCones_iff_forall_extension` and
  `isFlatOnRepresentableCospansAndTerminal_iff_forall_extension`).
- `mem_essImage_leftExactYonedaRestriction_arbitrarySource_iff` and
  `mem_essImage_leftExactYonedaRestriction_arbitrarySource_cospan_iff`: **Raptis–Schäppi
  Corollary 2.5** — presheaf flatness essential-image criterion for an arbitrary small
  ∞-category `C` (trivial topology).
- `mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_iff`,
  `mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_cospan_iff`, and
  `sheafYonedaRestriction_universalProperty_arbitrarySite`: **HTT Remark 6.2.3.21** —
  full faithfulness and essential image of `sheafYonedaRestriction L X` for an arbitrary
  site `(C, J)` without finite limits, combining the presheaf flatness criterion
  (Raptis–Schäppi Corollary 2.5) with sheaf localization and HTT Lemma 6.2.3.19.
- `isFlatOnRepresentableCones_and_coveringCondition_yoneda_comp`: `L ∘ j : C → Shv(C)`
  always lies in the essential image and satisfies both conditions for arbitrary `(C, J)`.
- `isFlatOnRepresentableCones_iff_isLeftExact_of_admitsFiniteLimits`: recovers
  HTT Proposition 6.2.3.20 when `C` admits finite limits.

## Part II: Ordinary arbitrary-source weighted extension, Yoneda LKE, and flatness iff

In `HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary`, for any small ordinary
category `C` (with no finite-limit assumption) and covariant `F : C ⥤ Type u`:
- `Ordinary.weight`, `Ordinary.right`, `Ordinary.repNatIso`, `Ordinary.adjunction`:
  the weighted colimit extension `P ↦ colim_{e ∈ (F.Elements)ᵒᵖ} P(π(e))`, its
  representable natural isomorphism `yoneda ⋙ weight F ≅ F`, and its right adjoint.
- `Ordinary.weightPointwiseLan`, `Ordinary.weightIsLan`, `Ordinary.weightLan_leg`,
  `Ordinary.weightCoconeAt_leg`, `Ordinary.weightLan_desc_leg`: identification of
  `weight F` as the pointwise left Kan extension of `F` along `yoneda`, with explicit
  cocone-leg and mediator readback.
- `Ordinary.isCofiltered_elements_of_preservesFiniteLimits`,
  `Ordinary.preservesFiniteLimits_weight`, `Ordinary.weightLimitIso`,
  `Ordinary.weightLimitIso_hom_π`, `Ordinary.weightLimitIso_leg`,
  `Ordinary.preservesFiniteLimits_weight_iff`: the full ordinary arbitrary-source
  flatness characterization `PreservesFiniteLimits (weight F) ↔ IsCofiltered F.Elements`,
  with the canonical projection-tracked finite-limit comparison isomorphism.

## Attribution

The ordinary arbitrary-source weighted extension, representable cocone/adjunction,
cofiltered-elements necessity, pointwise Yoneda left Kan extension readbacks, and
ordinary arbitrary-source flatness iff in `HigherToposTheory.ArbitrarySiteFlatFunctors.Ordinary`
are adapted directly from `@Yonoha` (Keima Akasaka)'s checked native Lean sketches on
Hub issue `#4088`:
- weighted extension, `repNatIso`, and `adjunction`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4088#issuecomment-8030287995
- cofiltered-elements necessity (`termIsTerminal`, `pairIsLimit`, `eqIsLimit`,
  `isCofiltered_elements_of_preservesFiniteLimits`):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4088#issuecomment-8031173699
- pointwise Yoneda left Kan extension and cocone/mediator readback (`weightPointwiseLan`,
  `weightIsLan`, `weightLan_leg`, `weightCoconeAt_leg`, `weightLan_desc_leg`):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4088#issuecomment-8042813063
- ordinary arbitrary-source flatness iff and canonical limit comparison
  (`preservesFiniteLimits_weight`, `weightLimitIso`, `weightLimitIso_hom_π`,
  `weightLimitIso_leg`, `preservesFiniteLimits_weight_iff`):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4088#issuecomment-8043806954

The ∞-topos statement, nonhypercomplete/empty-cover/torsor design notes, and
Raptis–Schäppi Theorem 2.1 / Corollary 2.5 proof architecture follow `@Yonoha`'s
problem specification and mathematical notes on `#4088` (including
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4088#issuecomment-8037565228
and
https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4088#issuecomment-8044344237).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.ArbitrarySiteFlatFunctors

/-! ## Part I: ∞-topos arbitrary-site flatness and universal property -/

section Higher

noncomputable section

open HigherToposTheory HigherToposTheory.PresheafAmbient
open HigherToposTheory.SiteSheafUniversalProperty
open HigherToposTheory.DisjointCoproductPullback
open HigherToposTheory.GroupoidResolution

/-! ### Representable-cone flatness predicates on `P(C) → X` -/

/-- A functor `L : P(C) → X` preserves limits of all representable finite diagrams if for every
finite simplicial set `K`, every diagram `g : K → C`, and every limit cone `q : K◁ → P(C)` over
`j ∘ g`, the postcomposed cone `q ≫ L` is a limit diagram in `X`.

This tests limits in `P(C)` even when `C` itself does not admit finite limits. -/
def PreservesRepresentableFiniteLimits {C : SSet.{u}} {X : SSet.{max (u + 1) w}}
    (L : PresheafAmbient.presheaves.{u, w} C ⟶ X) : Prop :=
  ∀ (K : SSet.{max (u + 1) w}) [K.Finite]
    (g : K ⟶ PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C))
    (q : simplicialLeftCone K ⟶ PresheafAmbient.presheaves.{u, w} C),
    simplicialLeftConeDiagram.app K ≫ q = g ≫ PresheafAmbient.yoneda.{u, w} C →
    IsLimitDiagram q →
    IsLimitDiagram (q ≫ L)

/-- The minimal Raptis–Schäppi Theorem 2.1 flatness test for `L : P(C) → X`: `L` preserves
limit cones over the empty diagram `⊥_ SSet` (final objects of `P(C)`) and limit cones over
representable cospans `g : Λ[2, 2] → C` composed with `j : C → P(C)`. -/
def PreservesRepresentableCospansAndTerminal {C : SSet.{u}} {X : SSet.{max (u + 1) w}}
    (L : PresheafAmbient.presheaves.{u, w} C ⟶ X) : Prop :=
  (∀ (q : simplicialLeftCone (⊥_ SSet.{max (u + 1) w}) ⟶ PresheafAmbient.presheaves.{u, w} C),
    IsLimitDiagram q → IsLimitDiagram (q ≫ L)) ∧
  (∀ (g : (Λ[2, 2] : SSet.{max (u + 1) w}) ⟶
        PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C))
    (q : simplicialLeftCone (Λ[2, 2] : SSet.{max (u + 1) w}) ⟶
        PresheafAmbient.presheaves.{u, w} C),
    simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{max (u + 1) w}) ≫ q =
      g ≫ PresheafAmbient.yoneda.{u, w} C →
    IsLimitDiagram q →
    IsLimitDiagram (q ≫ L))

theorem PreservesRepresentableFiniteLimits.of_areHomotopic {C : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    {L₁ L₂ : PresheafAmbient.presheaves.{u, w} C ⟶ X} (h : AreHomotopic L₁ L₂)
    (hL₁ : PreservesRepresentableFiniteLimits L₁) :
    PreservesRepresentableFiniteLimits L₂ := fun K _ g q hq hLim ↦
  (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hL₁ K g q hq hLim)

theorem PreservesRepresentableCospansAndTerminal.of_areHomotopic {C : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    {L₁ L₂ : PresheafAmbient.presheaves.{u, w} C ⟶ X} (h : AreHomotopic L₁ L₂)
    (hL₁ : PreservesRepresentableCospansAndTerminal L₁) :
    PreservesRepresentableCospansAndTerminal L₂ :=
  ⟨fun q hLim ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hL₁.1 q hLim),
   fun g q hq hLim ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hL₁.2 g q hq hLim)⟩

theorem PreservesRepresentableFiniteLimits.to_cospansAndTerminal {C : SSet.{u}}
    {X : SSet.{max (u + 1) w}} {L : PresheafAmbient.presheaves.{u, w} C ⟶ X}
    (hL : PreservesRepresentableFiniteLimits L) :
    PreservesRepresentableCospansAndTerminal L := by
  refine ⟨fun q hLim ↦ ?_, fun g q hq hLim ↦ ?_⟩
  · let : (⊥_ SSet.{max (u + 1) w}).Finite := inferInstance
    exact hL (⊥_ SSet.{max (u + 1) w}) (initial.to _) q (initial.hom_ext _ _) hLim
  · let : (Λ[2, 2] : SSet.{max (u + 1) w}).Finite :=
      SSet.finite_of_mono (SSet.horn 2 (2 : Fin 3)).ι
    exact hL (Λ[2, 2] : SSet.{max (u + 1) w}) g q hq hLim

/-- Any left exact functor out of `P(C)` preserves limits of all representable finite diagrams. -/
theorem PreservesRepresentableFiniteLimits.of_isLeftExact {C : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    {L : PresheafAmbient.presheaves.{u, w} C ⟶ X} (hL : IsLeftExact L) :
    PreservesRepresentableFiniteLimits L := fun _ _ _ _ _ hLim ↦
  hL.isLimitDiagram_postcomp inferInstance hLim

/-- **Canonical comparison reformulation.** When `X` admits finite limits (for instance any
∞-topos), `L : P(C) → X` preserves limits of representable finite diagrams if and only if for
every finite simplicial set `K`, every `g : K → C`, every limit cone `q` on `g ≫ j` in `P(C)`,
every limit cone `r` on `g ≫ j ≫ L` in `X`, and every cone morphism
`e : coneVertex (q ≫ L) → coneVertex r`, the canonical comparison edge
`coneComparisonApexEdge e : L(lim_K (j ∘ g)) → lim_K (L ∘ j ∘ g)` is an equivalence in `X`. -/
theorem preservesRepresentableFiniteLimits_iff_canonicalComparison {C : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] (hX : AdmitsFiniteColimits X.op)
    (L : PresheafAmbient.presheaves.{u, w} C ⟶ X) :
    PreservesRepresentableFiniteLimits L ↔
      ∀ (K : SSet.{max (u + 1) w}) [K.Finite]
        (g : K ⟶ PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C))
        (q : simplicialLeftCone K ⟶ PresheafAmbient.presheaves.{u, w} C)
        (hq : simplicialLeftConeDiagram.app K ≫ q = g ≫ PresheafAmbient.yoneda.{u, w} C),
        IsLimitDiagram q →
        ∀ (r : simplicialLeftCone K ⟶ X)
          (hr : simplicialLeftConeDiagram.app K ≫ r = g ≫ PresheafAmbient.yoneda.{u, w} C ≫ L),
          IsLimitDiagram r →
          ∀ (e : (simplicialOvercategory (g ≫ PresheafAmbient.yoneda.{u, w} C ≫ L)).Edge
              (coneVertex (q ≫ L) (by rw [← Category.assoc, hq, Category.assoc]))
              (coneVertex r hr)),
            IsIso (SSet.HomotopyCategory.homMk (coneComparisonApexEdge e)) := by
  constructor
  · intro hL K _ g q hq hqLim r hr hrLim e
    exact (isLimitDiagram_iff_isEquivalence_coneComparison hrLim e).1 (hL K g q hq hqLim)
  · intro hComp K _ g q hq hqLim
    obtain ⟨r, hr, hrLim⟩ := exists_finiteLimitDiagram_of_op hX
      (g ≫ PresheafAmbient.yoneda.{u, w} C ≫ L)
    obtain ⟨e⟩ := exists_coneComparisonEdge (q ≫ L) r
      (by rw [← Category.assoc, hq, Category.assoc]) hr hrLim
    exact (isLimitDiagram_iff_isEquivalence_coneComparison hrLim e).2
      (hComp K g q hq hqLim r hr hrLim e)

/-! ### Private cone and homotopy transport helpers -/

set_option backward.isDefEq.respectTransparency false in
private theorem mono_simplicialJoinInr (X Y : SSet.{v}) :
    Mono (LeanFormalizations.Quasicategories.simplicialJoinInr X Y) := by
  let i := initial.to X
  let : Mono i := inferInstanceAs (Mono (initial.to X))
  have : IsIso (LeanFormalizations.Quasicategories.simplicialJoinInr (⊥_ SSet.{v}) Y) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial Y
  have : Mono (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (i ×ₘ 𝟙 Y)) :=
    LeanFormalizations.Quasicategories.simplicialJoin_map_mono i (𝟙 Y)
  have h := LeanFormalizations.Quasicategories.simplicialJoinInr_naturality i (𝟙 Y)
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

private theorem exists_homotopic_extension_local {A B C : SSet.{v}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (q : B ⟶ C) {b : A ⟶ C} (h : AreHomotopic (i ≫ q) b) :
    ∃ q' : B ⟶ C, i ≫ q' = b ∧ AreHomotopic q q' := by
  let j := SSet.coherentIso.{v}
  let : j.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ :=
    (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  obtain ⟨L, hL, hr⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono
    i q H h₀
  let q' := CartesianMonoidalCategory.lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ L
  refine ⟨q', ?_, (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨L, hL, rfl⟩⟩
  have hi : i ≫ CartesianMonoidalCategory.lift (𝟙 B) (SSet.const coherentIso.x₁) =
      CartesianMonoidalCategory.lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ (i ▷ j) := by
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.lift_whiskerRight,
      Category.comp_id, Category.id_comp, SSet.comp_const]
  rw [← Category.assoc, hi, Category.assoc, hr, h₁]

private theorem isLimitDiagram_postcomp_iff_of_same_base_local
    {K C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q r : simplicialLeftCone K ⟶ C} (hq : IsLimitDiagram q) (hr : IsLimitDiagram r)
    (h : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ q =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ r) :
    IsLimitDiagram (q ≫ F) ↔ IsLimitDiagram (r ≫ F) := by
  let i := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) K
  let p := i ≫ q
  let vertex (a : simplicialLeftCone K ⟶ C) (ha : i ≫ a = p) :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨a, ha⟩
  have hTerminal (a : simplicialLeftCone K ⟶ C) (ha : i ≫ a = p) (hA : IsLimitDiagram a) :
      Nonempty (Limits.IsTerminal (SSet.HomotopyCategory.mk (vertex a ha))) := by
    apply SimplicialMap.IsHFinal.isTerminal_homotopyCategory
    rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitDiagram]
    simpa only [vertex, Equiv.apply_symm_apply] using hA
  obtain ⟨hx⟩ := hTerminal q rfl hq
  obtain ⟨hy⟩ := hTerminal r h.symm hr
  let G := simplicialOvercategoryPostcomp p F
  let e : SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (vertex q rfl)) ≅
      SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (vertex r h.symm)) :=
    eqToIso (SSet.mapHomotopyCategory_obj_mk G _).symm ≪≫
      (SSet.mapHomotopyCategory G).mapIso (hx.uniqueUpToIso hy) ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk G _)
  have hMap (a : simplicialLeftCone K ⟶ C) (ha : i ≫ a = p) :
      (simplicialOvercategoryVertexEquiv (p ≫ F) (G.app (op ⦋0⦌) (vertex a ha))).val =
        a ≫ F := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg (fun z => z.val ≫ F) ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  have he := SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e
  rw [← isInfinityLimit_iff_isHFinal, ← isInfinityLimit_iff_isHFinal,
    isInfinityLimit_iff_isLimitDiagram, isInfinityLimit_iff_isLimitDiagram,
    hMap q rfl, hMap r h.symm] at he
  exact he

private theorem isLimitDiagram_postcomp_iff_of_base_homotopy_local
    {K C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q r : simplicialLeftCone K ⟶ C} (hq : IsLimitDiagram q) (hr : IsLimitDiagram r)
    (h : AreHomotopic
      (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ q)
      (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ r)) :
    IsLimitDiagram (q ≫ F) ↔ IsLimitDiagram (r ≫ F) := by
  let i := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) K
  let : Mono i := mono_simplicialJoinInr _ _
  obtain ⟨q', hb, he⟩ := exists_homotopic_extension_local i q h
  exact (isLimitDiagram_iff_of_areHomotopic (he.comp_right F)).trans
    (isLimitDiagram_postcomp_iff_of_same_base_local F
      ((isLimitDiagram_iff_of_areHomotopic he).1 hq) hr hb)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_isInfinityColimit_of_admitsSmallColimits_local
    {C K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (h : PresheafAmbient.AdmitsSmallColimits.{u, v} C) (d : K ⟶ C) :
    ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := h d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hc

private theorem admitsPushouts_of_admitsSmallColimits_local {C : SSet.{v}}
    (h : PresheafAmbient.AdmitsSmallColimits.{u, v} C) : AdmitsPushouts C := by
  let : (Λ[2, 0] : SSet.{v}).Finite := SSet.finite_of_mono (SSet.horn 2 (0 : Fin 3)).ι
  intro p
  let : FunctorToTypes.Small.{u} (Λ[2, 0] : SSet.{v}) := fun _ ↦ inferInstance
  exact h p

private theorem small_nerve_discrete_local (I : Type v) [Small.{u} I] :
    FunctorToTypes.Small.{u} (nerve (Discrete I)) := by
  rintro ⟨⟨n⟩⟩
  change Small.{u} (ComposableArrows (Discrete I) n)
  apply small_of_injective (f := fun f : ComposableArrows (Discrete I) n ↦ (f.obj 0).as)
  intro f g h
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  have hf := Discrete.eq_of_hom (f.map (homOfLE (Fin.zero_le i)))
  have hg := Discrete.eq_of_hom (g.map (homOfLE (Fin.zero_le i)))
  exact Discrete.ext (hf.symm.trans (h.trans hg))

private theorem isFinal_iff_isInitial_op_local {C : SSet.{v}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsInitial C.op (opObjEquiv.symm x) := by
  let e := (opFunctorCompOpFunctorIso.app C).symm
  have h : e.hom.app (op ⦋0⦌) x = opObjEquiv.symm (opObjEquiv.symm x) := rfl
  change IsFinal C x ↔ IsFinal C.op.op (opObjEquiv.symm (opObjEquiv.symm x))
  rw [← h]
  refine ⟨fun hx ↦ hx.map_iso e, fun hx ↦ ?_⟩
  have hx' := hx.map_iso e.symm
  change IsFinal C (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x)) at hx'
  rwa [Iso.hom_inv_id_app_apply] at hx'

set_option backward.isDefEq.respectTransparency false in
private theorem isFinal_iff_isLimitDiagram_empty_local {C : SSet.{v}} (x : C _⦋0⦌) :
    IsFinal C x ↔ IsLimitDiagram (SSet.const (X := simplicialLeftCone (⊥_ SSet.{v})) x) := by
  let O := SSet.opFunctor.{v}
  let : PreservesColimits O := SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  have hE : Limits.IsInitial (O.obj (⊥_ SSet.{v})) :=
    Limits.IsInitial.isInitialObj O _ initialIsInitial
  rw [isFinal_iff_isInitial_op_local, isLimitDiagram_iff_isColimitDiagram_opposite]
  rw [isColimitDiagram_iff_isInitial_of_isInitial hE]
  have hC : oppositeLimitConeDiagram (SSet.const (X := simplicialLeftCone (⊥_ SSet.{v})) x) =
      SSet.const (opObjEquiv.symm x) := by
    unfold oppositeLimitConeDiagram
    have he : O.map (SSet.const (X := simplicialLeftCone (⊥_ SSet.{v})) x) =
        SSet.const (opObjEquiv.symm x) := rfl
    rw [he, SSet.comp_const]
  rw [hC, SSet.comp_const, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private theorem squareCospan_vertices_local (k : (Λ[2, 2] : SSet.{v}) _⦋0⦌) :
    ∃ i j : Fin 2, (i = 1 ∨ j = 1) ∧
      productSquareCospan.app (op ⦋0⦌) k = squareShapeVertex i j := by
  obtain ⟨y, hy⟩ := k
  obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  have hedge (leg : (Δ[1] : SSet.{v}) ⟶ (Λ[2, 2] : SSet.{v})) (j : Fin 2)
      (hj : leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = ⟨stdSimplex.obj₀Equiv.symm l, hy⟩)
      (a b : Fin 2) (hab : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
        leg ≫ productSquareCospan = SSet.const (squareShapeVertex a b)) :
      productSquareCospan.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm l, hy⟩ = squareShapeVertex a b := by
    rw [← hj]
    simp only [SSet.const_comp] at hab
    have hv := congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) hab
    simpa only [SSet.yonedaEquiv_const, NatTrans.comp_app, ConcreteCategory.comp_apply] using hv
  fin_cases l
  · refine ⟨0, 1, Or.inr rfl, hedge SSet.horn₂₂.ι₀₂ 0 rfl 0 1 ?_⟩
    rw [productSquareCospan_first]
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    exact DFunLike.ext _ _ (fun i ↦ by fin_cases i; rfl)
  · refine ⟨1, 0, Or.inl rfl, hedge SSet.horn₂₂.ι₁₂ 0 rfl 1 0 ?_⟩
    rw [productSquareCospan_second]
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    exact DFunLike.ext _ _ (fun i ↦ by fin_cases i; rfl)
  · refine ⟨1, 1, Or.inl rfl, hedge SSet.horn₂₂.ι₀₂ 1 rfl 1 1 ?_⟩
    rw [productSquareCospan_first]
    apply SSet.yonedaEquiv.injective
    apply prodStdSimplex.objEquiv.injective
    exact DFunLike.ext _ _ (fun i ↦ by fin_cases i; rfl)

/-! ### Raptis–Schäppi Theorem 2.1: representable cospans + terminal imply left exactness -/

set_option backward.isDefEq.respectTransparency false in
/-- If `L : P(C) → X` preserves limit cones on representable cospans `g : Λ[2, 2] → C` composed
with `j : C → P(C)`, then `L` preserves every pullback square in `P(C)` whose three cospan
vertices lie in the image of `j`. No finite limits in `C` are assumed. -/
private theorem preserves_pullbackSquare_of_representable_cospan {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ X)
    (hCospan : ∀ (g : (Λ[2, 2] : SSet.{max (u + 1) w}) ⟶
          PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A))
      (q : simplicialLeftCone (Λ[2, 2] : SSet.{max (u + 1) w}) ⟶
          PresheafAmbient.presheaves.{u, w} A),
      simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{max (u + 1) w}) ≫ q =
        g ≫ PresheafAmbient.yoneda.{u, w} A →
      IsLimitDiagram q →
      IsLimitDiagram (q ≫ L))
    (σ : (Δ[1] : SSet.{max (u + 1) w}) ⊗ Δ[1] ⟶ PresheafAmbient.presheaves.{u, w} A)
    (hσ : IsPullbackSquare σ)
    (hAt : σ.app (op ⦋0⦌) (squareShapeVertex 1 1) ∈
      Set.range ((PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌)))
    (hLeft : σ.app (op ⦋0⦌) (squareShapeVertex 0 1) ∈
      Set.range ((PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌)))
    (hRight : σ.app (op ⦋0⦌) (squareShapeVertex 1 0) ∈
      Set.range ((PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌))) :
    IsPullbackSquare (σ ≫ L) := by
  let K : SSet.{max (u + 1) w} := Λ[2, 2]
  let : K.Finite := SSet.finite_of_mono (SSet.horn 2 (2 : Fin 3)).ι
  let : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  let q : simplicialLeftCone K ⟶ PresheafAmbient.presheaves.{u, w} A :=
    cospanConeProductIso.hom ≫ σ
  have hq : IsLimitDiagram q := (isPullbackSquare_iff_isLimitDiagram_cospan σ).1 hσ
  let j := PresheafAmbient.yoneda.{u, w} A
  let E := fullVertexImage j
  let d : K ⟶ PresheafAmbient.presheaves.{u, w} A := simplicialLeftConeDiagram.app K ≫ q
  have hVert : ∀ k : K _⦋0⦌, d.app (op ⦋0⦌) k ∈ Set.range (j.app (op ⦋0⦌)) := by
    intro k
    have hb : d = productSquareCospan ≫ σ := by
      change LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
        (cospanConeProductIso.hom ≫ σ) = _
      rw [← Category.assoc, productSquareCospan_eq]
    rw [hb]
    obtain ⟨i, m, hij, hk⟩ := squareCospan_vertices_local k
    change σ.app (op ⦋0⦌) (productSquareCospan.app (op ⦋0⦌) k) ∈ _
    rw [hk]
    fin_cases i <;> fin_cases m
    · cases hij <;> contradiction
    · exact hLeft
    · exact hRight
    · exact hAt
  let f : K ⟶ (E : SSet.{max (u + 1) w}) := Subcomplex.lift d (range_le_fullSubcategory_of_vertices _ d hVert)
  have hj := categoricalEquivalences_yonedaCorestriction.{u, w} A
  have hA' : (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A)).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff _).2 inferInstance)
  obtain ⟨r, _, hr⟩ := (SSet.categoricalEquivalences_iff_exists_inverse (toFullVertexImage j)).1 hj
  let g := f ≫ r
  obtain ⟨c, hc, hLim⟩ := PresheafAmbient.exists_limitDiagram A (g ≫ j)
  have hId : AreHomotopic (r ≫ toFullVertexImage j) (𝟙 (E : SSet.{max (u + 1) w})) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  have hBase : AreHomotopic (simplicialLeftConeDiagram.app K ≫ c) d := by
    rw [hc]
    have h' := (hId.comp_right E.ι).comp_left f
    have hi : toFullVertexImage j ≫ E.ι = j := toFullVertexImage_ι j
    have hf : f ≫ E.ι = d := Subcomplex.lift_ι _ _
    have hf' : f ≫ 𝟙 (E : SSet.{max (u + 1) w}) ≫ E.ι = d :=
      (congrArg (f ≫ ·) (Category.id_comp E.ι)).trans hf
    simpa only [g, Category.assoc, hi, hf'] using h'
  have hLimL : IsLimitDiagram (q ≫ L) :=
    (isLimitDiagram_postcomp_iff_of_base_homotopy_local L hq hLim hBase.symm).2 (hCospan g c hc hLim)
  apply (isPullbackSquare_iff_isLimitDiagram_cospan (σ ≫ L)).2
  rwa [Category.assoc] at hLimL

set_option backward.isDefEq.respectTransparency false in
/-- **Raptis–Schäppi Theorem 2.1 (Giraud-target form).** Let `C` be an arbitrary small
∞-category (with no finite-limit assumption), `X` an ∞-category satisfying the Giraud axioms
(small colimits, universal small colimits, disjoint coproducts, and effective groupoid objects),
and `L : P(C) → X` a small-colimit-preserving functor. If `L` preserves the limit cone of the
empty diagram and the limit cones of all representable cospans `Λ[2, 2] → C` in `P(C)`, then
`L` is left exact. -/
theorem isLeftExact_of_preservesRepresentableCospansAndTerminal_of_giraud
    {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ X)
    (hL : PreservesSmallColimits.{u} L)
    (hFlat : PreservesRepresentableCospansAndTerminal L) :
    IsLeftExact L := by
  let C := PresheafAmbient.presheaves.{u, w} A
  let hColC : AdmitsSmallColimits.{u} C := presheaves_admitsSmallColimits.{u, w} A
  let hUnivC : HasSmallUniversalColimits.{max (u + 1) w, u} C :=
    presheaves_hasSmallUniversalColimits.{u, w} A
  let hDisC : HasDisjointCoproducts C := PresheafAmbient.hasDisjointCoproducts A
  let hEffC : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U :=
    PresheafAmbient.isEffectiveGroupoid A
  have hFin : AdmitsFiniteColimits C.op := by
    apply (admitsFiniteColimits_iff_exists_isInfinityColimit C.op).2
    intro K hK d
    apply (hasKappaSmallLimits_iff_op_hasKappaSmallColimits C Cardinal.aleph0.{max (u + 1) w}).1 ?_
      ((isKappaSmall_aleph0_iff K).2 hK) d
    intro J hJ p
    let : J.Finite := (isKappaSmall_aleph0_iff J).1 hJ
    let : FunctorToTypes.Small.{u} J := fun _ ↦ inferInstance
    obtain ⟨c, hc, hl⟩ := PresheafAmbient.exists_limitDiagram A p
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hc⟩,
      (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hl
  have hAtYon : ∀ a : (PresheafAmbient.ambientLift.{u, w}.obj
      ((SSet.uliftFunctor.{u + 1, u}).obj A)) _⦋0⦌,
      IsLeftExactAt L ((PresheafAmbient.yoneda.{u, w} A).app (op ⦋0⦌) a) := fun a ↦ by
    apply isLeftExactAt_of_smallDensityCones (PresheafAmbient.yoneda.{u, w} A)
      (hasSmallDensityCones_ambientYoneda A) hColC L hL hUnivC hUnivX
    intro σ hσ hAt hLeft hRight
    exact preserves_pullbackSquare_of_representable_cospan L hFlat.2 σ hσ ⟨a, hAt.symm⟩ hLeft hRight
  have hAll (z : C _⦋0⦌) : IsLeftExactAt L z := by
    apply isLeftExactAt_of_smallDensityCones_and_colimitClosure (PresheafAmbient.yoneda.{u, w} A)
      (hasSmallDensityCones_ambientYoneda A) hColC L hAtYon _ _ z
    · exact stableUnderCoequalizers_of_smallDensityCones (PresheafAmbient.yoneda.{u, w} A)
        (hasSmallDensityCones_ambientYoneda A) hColC (isCompletelyCompact_yoneda A)
        L hL hUnivC hUnivX (hasZeroTruncationLimits A) hEffC hEffX
    · intro I hI
      let : Small.{u} I := hI
      let : FunctorToTypes.Small.{u} (nerve (Discrete I)) := small_nerve_discrete_local I
      apply stableUnderColimitsOfShape_of_cones
      intro q z hq hz hg
      exact isLeftExactAt_coproduct_of_smallDensityCones (PresheafAmbient.yoneda.{u, w} A)
        (hasSmallDensityCones_ambientYoneda A) hColC (isCompletelyCompact_yoneda A)
        L hL hUnivC hUnivX
        (exists_isInfinityColimit_of_admitsSmallColimits_local (K := nerve (Discrete I)) hColC)
        (exists_isInfinityColimit_of_admitsSmallColimits_local (K := nerve (Discrete I)) hColX)
        (hasInitialObject_of_admitsSmallColimits hColC)
        (hasInitialObject_of_admitsSmallColimits hColX)
        (admitsPushouts_of_admitsSmallColimits_local hColC)
        (admitsPushouts_of_admitsSmallColimits_local hColX)
        hDisC hDisX q hq z hz hg
  refine isLeftExact_of_preservesFinalObjects_and_pullbackSquares hFin ?_ ?_
  · intro x hx
    have h := hFlat.1 (SSet.const (X := simplicialLeftCone (⊥_ SSet.{max (u + 1) w})) x)
      ((isFinal_iff_isLimitDiagram_empty_local x).1 hx)
    rw [SSet.const_comp] at h
    exact (isFinal_iff_isLimitDiagram_empty_local _).2 h
  · intro σ hσ
    exact (isLeftExactAt_iff_isPullbackSquare _ _).1
      (hAll (σ.app (op ⦋0⦌) (squareShapeVertex 1 1))) σ hσ rfl

/-- **Raptis–Schäppi Theorem 2.1 (equivalence with cospans + terminal).** For any small-colimit-
preserving functor `L : P(C) → X` into a Giraud target `X`, `L` is left exact if and only if
`L` preserves the empty limit cone and limit cones on representable cospans in `P(C)`. -/
theorem isLeftExact_iff_preservesRepresentableCospansAndTerminal
    {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ X)
    (hL : PreservesSmallColimits.{u} L) :
    IsLeftExact L ↔ PreservesRepresentableCospansAndTerminal L :=
  ⟨fun hLex ↦ (PreservesRepresentableFiniteLimits.of_isLeftExact hLex).to_cospansAndTerminal,
   isLeftExact_of_preservesRepresentableCospansAndTerminal_of_giraud hColX hUnivX hDisX hEffX L hL⟩

/-- **Raptis–Schäppi Theorem 2.1 (equivalence with all finite representable diagrams).** -/
theorem isLeftExact_iff_preservesRepresentableFiniteLimits
    {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ X)
    (hL : PreservesSmallColimits.{u} L) :
    IsLeftExact L ↔ PreservesRepresentableFiniteLimits L :=
  ⟨PreservesRepresentableFiniteLimits.of_isLeftExact,
   fun hFlat ↦ isLeftExact_of_preservesRepresentableCospansAndTerminal_of_giraud
     hColX hUnivX hDisX hEffX L hL hFlat.to_cospansAndTerminal⟩

/-- **Raptis–Schäppi Theorem 2.1 for an arbitrary (not necessarily hypercomplete) ∞-topos `X`.** -/
theorem isLeftExact_of_isInfinityTopos_iff_preservesRepresentableCospansAndTerminal
    {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} (hX : IsInfinityTopos.{u, max (u + 1) w} X)
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ X)
    (hL : PreservesSmallColimits.{u} L) :
    IsLeftExact L ↔ PreservesRepresentableCospansAndTerminal L := by
  let : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨hCol, hUniv, hDis, hEff⟩ := SiteSheafUniversalProperty.giraud hX
  exact isLeftExact_iff_preservesRepresentableCospansAndTerminal hCol hUniv hDis hEff L hL

/-- **Raptis–Schäppi Theorem 2.1 (finite-diagram form) for an arbitrary ∞-topos `X`.** -/
theorem isLeftExact_of_isInfinityTopos_iff_preservesRepresentableFiniteLimits
    {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} (hX : IsInfinityTopos.{u, max (u + 1) w} X)
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ X)
    (hL : PreservesSmallColimits.{u} L) :
    IsLeftExact L ↔ PreservesRepresentableFiniteLimits L := by
  let : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨hCol, hUniv, hDis, hEff⟩ := SiteSheafUniversalProperty.giraud hX
  exact isLeftExact_iff_preservesRepresentableFiniteLimits hCol hUniv hDis hEff L hL

/-! ### Flatness of `f : C → X` on representable cones and uniqueness of `L_f` -/

/-- A functor `f : C → X` from an arbitrary small ∞-category `C` (not assumed to admit finite
limits) is *flat on representable cones* if its small-colimit-preserving Yoneda extension
`L_f : P(C) → X` preserves limits in `P(C)` of all finite representable diagrams `j ∘ g`. -/
def IsFlatOnRepresentableCones {C : SSet.{u}} {X : SSet.{max (u + 1) w}}
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C) ⟶ X) :
    Prop :=
  ∃ L_f : PresheafAmbient.presheaves.{u, w} C ⟶ X,
    PreservesSmallColimits.{u} L_f ∧
    AreHomotopic (PresheafAmbient.yoneda.{u, w} C ≫ L_f) f ∧
    PreservesRepresentableFiniteLimits L_f

/-- The empty-diagram and representable-cospan flatness condition on `f : C → X` via its
small-colimit-preserving Yoneda extension `L_f : P(C) → X`. -/
def IsFlatOnRepresentableCospansAndTerminal {C : SSet.{u}} {X : SSet.{max (u + 1) w}}
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj C) ⟶ X) :
    Prop :=
  ∃ L_f : PresheafAmbient.presheaves.{u, w} C ⟶ X,
    PreservesSmallColimits.{u} L_f ∧
    AreHomotopic (PresheafAmbient.yoneda.{u, w} C ≫ L_f) f ∧
    PreservesRepresentableCospansAndTerminal L_f

/-- Any two small-colimit-preserving extensions of `f : C → X` along `j : C → P(C)` are
homotopic (uniqueness by the presheaf universal property, HTT Theorem 5.1.5.6). -/
theorem areHomotopic_of_yoneda_extensions {A : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] (hColX : AdmitsSmallColimits.{u} X)
    {f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X}
    {L₁ L₂ : PresheafAmbient.presheaves.{u, w} A ⟶ X}
    (hL₁ : PreservesSmallColimits.{u} L₁) (hL₂ : PreservesSmallColimits.{u} L₂)
    (h₁ : AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ L₁) f)
    (h₂ : AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ L₂) f) :
    AreHomotopic L₁ L₂ := by
  let : (functorSimplicialSet (PresheafAmbient.presheaves.{u, w} A) X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let S : ((ihom (PresheafAmbient.presheaves.{u, w} A)).obj X).Subcomplex :=
    fullSubcategory _ (fun x ↦ PreservesSmallColimits.{u}
      ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x)))
  let R := S.ι ≫ (pre (PresheafAmbient.yoneda.{u, w} A)).app X
  have hCatEq : categoricalEquivalences R :=
    PresheafUniversalProperty.categoricalEquivalences_restriction_of_pointwiseLeftKan
      (PresheafAmbient.yoneda.{u, w} A) (categoricalEquivalences_yonedaCorestriction A)
      (PreservesSmallColimits.{u} (C := X))
      (isPointwiseLeftKan_iff_preservesSmallColimits A)
      (hasPointwiseExtensions_representables A hColX)
  have hx₁ : functionSpaceVertexEquiv _ _ L₁ ∈ S.obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero]
    change PreservesSmallColimits.{u}
      ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ L₁))
    rwa [Equiv.symm_apply_apply]
  have hx₂ : functionSpaceVertexEquiv _ _ L₂ ∈ S.obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero]
    change PreservesSmallColimits.{u}
      ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ L₂))
    rwa [Equiv.symm_apply_apply]
  let x₁ : (S : SSet.{max (u + 1) w}) _⦋0⦌ := ⟨functionSpaceVertexEquiv _ _ L₁, hx₁⟩
  let x₂ : (S : SSet.{max (u + 1) w}) _⦋0⦌ := ⟨functionSpaceVertexEquiv _ _ L₂, hx₂⟩
  have hEq := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCatEq)
  obtain ⟨ff⟩ := hEq.1.ordinary
  have hR₁ : (mapHomotopyCategory R).obj (HomotopyCategory.mk x₁) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u, w} A ≫ L₁)) := by
    rw [mapHomotopyCategory_obj_mk]
    change HomotopyCategory.mk (((pre (PresheafAmbient.yoneda.{u, w} A)).app X).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ L₁)) = _
    rw [← functionSpaceVertexEquiv_pre]
  have hR₂ : (mapHomotopyCategory R).obj (HomotopyCategory.mk x₂) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u, w} A ≫ L₂)) := by
    rw [mapHomotopyCategory_obj_mk]
    change HomotopyCategory.mk (((pre (PresheafAmbient.yoneda.{u, w} A)).app X).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ L₂)) = _
    rw [← functionSpaceVertexEquiv_pre]
  obtain ⟨e⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (h₁.trans h₂.symm))
  let eCol : HomotopyCategory.mk x₁ ≅ HomotopyCategory.mk x₂ :=
    ff.preimageIso (eqToIso hR₁ ≪≫ e ≪≫ eqToIso hR₂.symm)
  let eFun := (mapHomotopyCategory S.ι).mapIso eCol
  exact (areHomotopic_iff_functionSpaceIsoClass_eq L₁ L₂).2 (Quotient.sound ⟨eFun⟩)

/-- Every functor `f : C → X` into a `u`-cocomplete ∞-category `X` admits a small-colimit-
preserving Yoneda extension `L_f : P(C) → X` with `j ≫ L_f ≃ f` (HTT Theorem 5.1.5.6). -/
theorem exists_yoneda_extension {A : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] (hColX : AdmitsSmallColimits.{u} X)
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    ∃ L_f : PresheafAmbient.presheaves.{u, w} A ⟶ X,
      PreservesSmallColimits.{u} L_f ∧
      AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ L_f) f := by
  let S : ((ihom (PresheafAmbient.presheaves.{u, w} A)).obj X).Subcomplex :=
    fullSubcategory _ (fun x ↦ PreservesSmallColimits.{u}
      ((functionSpaceVertexEquiv _ _).symm (SSet.HomotopyCategory.objEquiv x)))
  let R := S.ι ≫ (pre (PresheafAmbient.yoneda.{u, w} A)).app X
  have hCatEq : categoricalEquivalences R :=
    PresheafUniversalProperty.categoricalEquivalences_restriction_of_pointwiseLeftKan
      (PresheafAmbient.yoneda.{u, w} A) (categoricalEquivalences_yonedaCorestriction A)
      (PreservesSmallColimits.{u} (C := X))
      (isPointwiseLeftKan_iff_preservesSmallColimits A)
      (hasPointwiseExtensions_representables A hColX)
  have hEq := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCatEq)
  obtain ⟨G, ⟨e⟩⟩ := hEq.2.mem_essImage (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f))
  induction G using HomotopyCategory.rec with
  | mk x =>
    let L_f := (functionSpaceVertexEquiv _ _).symm x.val
    have hL_f : PreservesSmallColimits.{u} L_f := (mem_fullSubcategory_obj_zero _ _).1 x.property
    have hR : (mapHomotopyCategory R).obj (HomotopyCategory.mk x) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u, w} A ≫ L_f)) := by
      rw [mapHomotopyCategory_obj_mk]
      change HomotopyCategory.mk (((pre (PresheafAmbient.yoneda.{u, w} A)).app X).app (op ⦋0⦌) x.val) = _
      rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    exact ⟨L_f, hL_f,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨eqToIso hR.symm ≪≫ e⟩)⟩

/-- `IsFlatOnRepresentableCones f` is independent of the choice of colimit-preserving Yoneda
extension: it holds iff *every* small-colimit-preserving extension `L_f` preserves limits of
representable finite diagrams. -/
theorem isFlatOnRepresentableCones_iff_forall_extension {A : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] (hColX : AdmitsSmallColimits.{u} X)
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    IsFlatOnRepresentableCones f ↔
      ∀ L_f : PresheafAmbient.presheaves.{u, w} A ⟶ X,
        PreservesSmallColimits.{u} L_f →
        AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ L_f) f →
        PreservesRepresentableFiniteLimits L_f := by
  constructor
  · rintro ⟨L₁, hCol₁, h₁, hFlat₁⟩ L₂ hCol₂ h₂
    exact hFlat₁.of_areHomotopic (areHomotopic_of_yoneda_extensions hColX hCol₁ hCol₂ h₁ h₂)
  · intro hAll
    obtain ⟨L_f, hCol, hExt⟩ := exists_yoneda_extension hColX f
    exact ⟨L_f, hCol, hExt, hAll L_f hCol hExt⟩

/-- `IsFlatOnRepresentableCospansAndTerminal f` is independent of the choice of colimit-preserving
Yoneda extension. -/
theorem isFlatOnRepresentableCospansAndTerminal_iff_forall_extension {A : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] (hColX : AdmitsSmallColimits.{u} X)
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    IsFlatOnRepresentableCospansAndTerminal f ↔
      ∀ L_f : PresheafAmbient.presheaves.{u, w} A ⟶ X,
        PreservesSmallColimits.{u} L_f →
        AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ L_f) f →
        PreservesRepresentableCospansAndTerminal L_f := by
  constructor
  · rintro ⟨L₁, hCol₁, h₁, hFlat₁⟩ L₂ hCol₂ h₂
    exact hFlat₁.of_areHomotopic (areHomotopic_of_yoneda_extensions hColX hCol₁ hCol₂ h₁ h₂)
  · intro hAll
    obtain ⟨L_f, hCol, hExt⟩ := exists_yoneda_extension hColX f
    exact ⟨L_f, hCol, hExt, hAll L_f hCol hExt⟩

theorem IsFlatOnRepresentableCones.of_areHomotopic {A : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    {f g : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X}
    (h : AreHomotopic f g) (hf : IsFlatOnRepresentableCones f) :
    IsFlatOnRepresentableCones g := by
  obtain ⟨L_f, hCol, hExt, hFlat⟩ := hf
  exact ⟨L_f, hCol, hExt.trans h, hFlat⟩

theorem IsFlatOnRepresentableCospansAndTerminal.of_areHomotopic {A : SSet.{u}}
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    {f g : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X}
    (h : AreHomotopic f g) (hf : IsFlatOnRepresentableCospansAndTerminal f) :
    IsFlatOnRepresentableCospansAndTerminal g := by
  obtain ⟨L_f, hCol, hExt, hFlat⟩ := hf
  exact ⟨L_f, hCol, hExt.trans h, hFlat⟩

/-- Equivalence of the finite-diagram and empty+cospan flatness conditions on `f : C → X` for
any small ∞-category `C` and any Giraud target `X`. -/
theorem isFlatOnRepresentableCones_iff_cospansAndTerminal {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    IsFlatOnRepresentableCones f ↔ IsFlatOnRepresentableCospansAndTerminal f := by
  constructor
  · rintro ⟨L_f, hCol, hExt, hFlat⟩
    exact ⟨L_f, hCol, hExt, hFlat.to_cospansAndTerminal⟩
  · rintro ⟨L_f, hCol, hExt, hFlat⟩
    have hLex := isLeftExact_of_preservesRepresentableCospansAndTerminal_of_giraud
      hColX hUnivX hDisX hEffX L_f hCol hFlat
    exact ⟨L_f, hCol, hExt, PreservesRepresentableFiniteLimits.of_isLeftExact hLex⟩

/-! ### Essential image of `J` for arbitrary small ∞-categories (trivial and general topologies) -/

/-- **Raptis–Schäppi Corollary 2.5 (presheaf flatness criterion, cospan + terminal form).**
Without assuming `C` admits finite limits, a functor `f : C → X` into a Giraud target `X`
lies in the essential image of `leftExactYonedaRestriction C X : Fun^*(P(C), X) → Fun(C, X)`
if and only if `f` is flat on representable cospans and the terminal presheaf. -/
theorem mem_essImage_leftExactYonedaRestriction_arbitrarySource_cospan_iff
    {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    (mapHomotopyCategory (leftExactYonedaRestriction A X)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔
      IsFlatOnRepresentableCospansAndTerminal f := by
  constructor
  · rintro ⟨G, ⟨e⟩⟩
    induction G using HomotopyCategory.rec with
    | mk x =>
      let L_f := (functionSpaceVertexEquiv _ _).symm x.val
      have hL_f := (mem_fullSubcategory_obj_zero _ _).1 x.property
      have hJ : (mapHomotopyCategory (leftExactYonedaRestriction A X)).obj (HomotopyCategory.mk x) =
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u, w} A ≫ L_f)) := by
        rw [mapHomotopyCategory_obj_mk, leftExactYonedaRestriction_vertex]
      have hExt : AreHomotopic (PresheafAmbient.yoneda.{u, w} A ≫ L_f) f :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨eqToIso hJ.symm ≪≫ e⟩)
      exact ⟨L_f, hL_f.1, hExt,
        (PreservesRepresentableFiniteLimits.of_isLeftExact hL_f.2).to_cospansAndTerminal⟩
  · rintro ⟨L_f, hCol, hExt, hFlat⟩
    have hLex : IsLeftExact L_f :=
      isLeftExact_of_preservesRepresentableCospansAndTerminal_of_giraud
        hColX hUnivX hDisX hEffX L_f hCol hFlat
    let y : (leftExactColimitFunctors.{u} (PresheafAmbient.presheaves.{u, w} A) X :
        SSet.{max (u + 1) w}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv _ _ L_f,
        (mem_leftExactColimitFunctors_iff _ _ _).2 ⟨hCol, hLex⟩⟩
    have hJ : (mapHomotopyCategory (leftExactYonedaRestriction A X)).obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (PresheafAmbient.yoneda.{u, w} A ≫ L_f)) := by
      rw [mapHomotopyCategory_obj_mk, leftExactYonedaRestriction_vertex]
      change HomotopyCategory.mk (functionSpaceVertexEquiv _ _
        (PresheafAmbient.yoneda.{u, w} A ≫
          (functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ L_f))) = _
      rw [Equiv.symm_apply_apply]
    obtain ⟨e⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hExt)
    exact ⟨HomotopyCategory.mk y, ⟨eqToIso hJ ≪≫ e⟩⟩

/-- **Raptis–Schäppi Corollary 2.5 (presheaf flatness criterion, all finite representable
cones).** -/
theorem mem_essImage_leftExactYonedaRestriction_arbitrarySource_iff
    {A : SSet.{u}} [A.Quasicategory]
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    (mapHomotopyCategory (leftExactYonedaRestriction A X)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔
      IsFlatOnRepresentableCones f :=
  (mem_essImage_leftExactYonedaRestriction_arbitrarySource_cospan_iff
    hColX hUnivX hDisX hEffX f).trans
      (isFlatOnRepresentableCones_iff_cospansAndTerminal hColX hUnivX hDisX hEffX f).symm

/-- **HTT Remark 6.2.3.21 (essential image for an arbitrary site `(C, J)`, cospan + terminal
form).** Combining the presheaf flatness criterion (Raptis–Schäppi Corollary 2.5) with sheaf
localization `L : P(C) → Shv(C)` and HTT Lemma 6.2.3.19, let `C` be an arbitrary small
∞-category (with no finite-limit assumption), `J` a Grothendieck topology on `C`,
`L : P(C) → Shv(C)` a sheafification left adjoint, and `X` an arbitrary (not necessarily
hypercomplete) ∞-topos. A functor `f : C → X` lies in the essential image of
`sheafYonedaRestriction L X : Fun^*(Shv(C), X) → Fun(C, X)` if and only if:
1. `f` is flat on representable cospans and the terminal presheaf, and
2. `f` satisfies `SiteSheafUniversalProperty.CoveringCondition J f` (every `J`-covering family
   maps to a jointly effective epimorphic family in `X`, including empty covers). -/
theorem mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_cospan_iff
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (sheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι)
    (f : siteSource C ⟶ X) :
    (mapHomotopyCategory (sheafYonedaRestriction L X)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔
      IsFlatOnRepresentableCospansAndTerminal f ∧ CoveringCondition J f := by
  let : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨hColX, hUnivX, hDisX, hEffX⟩ := SiteSheafUniversalProperty.giraud hX
  have hLexL : IsLeftExact L := isLeftExact_of_isQuasicategoryLeftAdjoint J hL
  have hColL : PreservesSmallColimits.{u} L := fun q hq ↦ hL.isColimitDiagram_comp q hq
  have hReflect : ∀ F : PresheafAmbient.presheaves.{u, u + 1} C ⟶ X,
      PreservesSmallColimits.{u} F → IsLeftExact F →
      ((∃ F' : (sheaves J : SSet.{u + 1}) ⟶ X,
          PreservesSmallColimits.{u} F' ∧ IsLeftExact F' ∧ AreHomotopic (L ≫ F') F) ↔
        CoveringCondition J (PresheafAmbient.yoneda.{u, u + 1} C ≫ F)) :=
    fun F hF hFlex ↦ (exists_factorization_iff J hX hL hF hFlex).trans
      (forall_isEffectiveEpimorphism_iff_coveringCondition J hX hF)
  constructor
  · rintro ⟨H, ⟨e⟩⟩
    induction H using HomotopyCategory.rec with
    | mk x =>
      let F' := (functionSpaceVertexEquiv _ _).symm x.val
      have hF' := (mem_fullSubcategory_obj_zero _ _).1 x.property
      have hCol : PreservesSmallColimits.{u} (L ≫ F') := fun {K} _ q hq ↦
        (congrArg (fun z : simplicialRightCone K ⟶ X ↦ IsColimitDiagram z)
          (Category.assoc q L F')).mp (hF'.1 _ (hColL q hq))
      have hLex : IsLeftExact (L ≫ F') := IsKappaLeftExact.comp hLexL hF'.2
      have hJ : (mapHomotopyCategory (sheafYonedaRestriction L X)).obj (HomotopyCategory.mk x) =
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _
            (PresheafAmbient.yoneda.{u, u + 1} C ≫ L ≫ F')) := by
        rw [mapHomotopyCategory_obj_mk, sheafYonedaRestriction_vertex]
      have hExt : AreHomotopic (PresheafAmbient.yoneda.{u, u + 1} C ≫ (L ≫ F')) f :=
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨eqToIso hJ.symm ≪≫ e⟩)
      exact ⟨⟨L ≫ F', hCol, hExt,
          (PreservesRepresentableFiniteLimits.of_isLeftExact hLex).to_cospansAndTerminal⟩,
        CoveringCondition.of_areHomotopic J hExt
          ((hReflect _ hCol hLex).1 ⟨F', hF'.1, hF'.2, AreHomotopic.refl _⟩)⟩
  · rintro ⟨hFlat, hCov⟩
    obtain ⟨F, hFcol, hFext, hFcospan⟩ := hFlat
    have hFlex : IsLeftExact F :=
      isLeftExact_of_preservesRepresentableCospansAndTerminal_of_giraud
        hColX hUnivX hDisX hEffX F hFcol hFcospan
    obtain ⟨F', hF'col, hF'lex, hLF⟩ :=
      (hReflect F hFcol hFlex).2 (CoveringCondition.of_areHomotopic J hFext.symm hCov)
    let y : (leftExactColimitFunctors.{u} (sheaves J : SSet.{u + 1}) X : SSet.{u + 1}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv _ _ F',
        (mem_leftExactColimitFunctors_iff _ _ _).2 ⟨hF'col, hF'lex⟩⟩
    have hJ : (mapHomotopyCategory (sheafYonedaRestriction L X)).obj (HomotopyCategory.mk y) =
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _
          (PresheafAmbient.yoneda.{u, u + 1} C ≫ L ≫ F')) := by
      rw [mapHomotopyCategory_obj_mk, sheafYonedaRestriction_vertex]
      change HomotopyCategory.mk (functionSpaceVertexEquiv _ _
        (PresheafAmbient.yoneda.{u, u + 1} C ≫ L ≫
          (functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ F'))) = _
      rw [Equiv.symm_apply_apply]
    have hExt : AreHomotopic (PresheafAmbient.yoneda.{u, u + 1} C ≫ L ≫ F') f := by
      rw [← Category.assoc]
      exact (hLF.comp_left (PresheafAmbient.yoneda.{u, u + 1} C)).trans hFext
    obtain ⟨e'⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hExt)
    exact ⟨HomotopyCategory.mk y, ⟨eqToIso hJ ≪≫ e'⟩⟩

/-- **HTT Remark 6.2.3.21 (essential image for an arbitrary site `(C, J)`, all finite
representable cones).** Obtained from the presheaf flatness criterion (Raptis–Schäppi
Corollary 2.5) together with sheaf localization and HTT Lemma 6.2.3.19. -/
theorem mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_iff
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (sheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι)
    (f : siteSource C ⟶ X) :
    (mapHomotopyCategory (sheafYonedaRestriction L X)).essImage
        (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔
      IsFlatOnRepresentableCones f ∧ CoveringCondition J f := by
  let : X.Quasicategory := hX.quasicategory_ambient
  obtain ⟨hColX, hUnivX, hDisX, hEffX⟩ := SiteSheafUniversalProperty.giraud hX
  exact (mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_cospan_iff J hX hL f).trans
    (and_congr (isFlatOnRepresentableCones_iff_cospansAndTerminal hColX hUnivX hDisX hEffX f).symm
      Iff.rfl)

/-- **HTT Remark 6.2.3.21 (full universal property for an arbitrary site `(C, J)` without
finite limits).** Composition with `L ∘ j` defines a fully faithful functor
`Fun^*(Shv(C), X) → Fun(C, X)` whose essential image consists of those `f : C → X` which are
flat on representable cones (presheaf flatness criterion of Raptis–Schäppi Corollary 2.5,
equivalently on the empty diagram and representable cospans) and carry every `J`-covering family
to an effective epimorphism (sheaf localization together with HTT Lemma 6.2.3.19). -/
theorem sheafYonedaRestriction_universalProperty_arbitrarySite
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (sheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι) :
    SimplicialMap.IsFullyFaithful (sheafYonedaRestriction L X) ∧
      ∀ f : siteSource C ⟶ X,
        (mapHomotopyCategory (sheafYonedaRestriction L X)).essImage
            (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ f)) ↔
          IsFlatOnRepresentableCones f ∧ CoveringCondition J f := by
  let : X.Quasicategory := hX.quasicategory_ambient
  exact ⟨isFullyFaithful_sheafYonedaRestriction_sheaves J hL hX,
    mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_iff J hX hL⟩

/-- For any small site `(C, J)` (with no finite-limit assumption on `C`), the sheafified Yoneda
embedding `L ∘ j : C → Shv(C)` is flat on representable cones and satisfies `CoveringCondition J`:
it is the image of `𝟙 Shv(C)`. -/
theorem isFlatOnRepresentableCones_and_coveringCondition_yoneda_comp
    {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    {L : PresheafAmbient.presheaves.{u, u + 1} C ⟶ (sheaves J : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheaves J).ι) :
    IsFlatOnRepresentableCones (PresheafAmbient.yoneda.{u, u + 1} C ≫ L) ∧
      CoveringCondition J (PresheafAmbient.yoneda.{u, u + 1} C ≫ L) := by
  refine (mem_essImage_sheafYonedaRestriction_sheaves_arbitrarySite_iff J
    (isInfinityTopos_sheaves J) hL _).1 ?_
  let x : (leftExactColimitFunctors.{u} (sheaves J : SSet.{u + 1}) (sheaves J : SSet.{u + 1}) :
      SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ (𝟙 _), (mem_leftExactColimitFunctors_iff _ _ _).2
      ⟨fun q hq ↦ (Category.comp_id q).symm ▸ hq, LeftExactInfinityCategories.isLeftExact_id _⟩⟩
  refine ⟨HomotopyCategory.mk x, ⟨eqToIso ?_⟩⟩
  change HomotopyCategory.mk ((sheafYonedaRestriction L _).app _ x) = _
  rw [sheafYonedaRestriction_vertex, Equiv.symm_apply_apply, Category.comp_id]

/-- **Compatibility with HTT Proposition 6.2.3.20.** When `C` admits finite limits and `X`
satisfies the Giraud axioms, `IsFlatOnRepresentableCones f` is equivalent to `IsLeftExact f`. -/
theorem isFlatOnRepresentableCones_iff_isLeftExact_of_admitsFiniteLimits
    {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A.op)
    {X : SSet.{max (u + 1) w}} [X.Quasicategory]
    (hColX : AdmitsSmallColimits.{u} X)
    (hUnivX : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hDisX : HasDisjointCoproducts X)
    (hEffX : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (f : PresheafAmbient.ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ X) :
    IsFlatOnRepresentableCones f ↔ IsLeftExact f :=
  (mem_essImage_leftExactYonedaRestriction_arbitrarySource_iff
    hColX hUnivX hDisX hEffX f).symm.trans
      (mem_essImage_leftExactYonedaRestriction_iff hA hColX hUnivX hDisX hEffX f)

end

end Higher

/-! ## Part II: Ordinary arbitrary-source weighted extension, Yoneda LKE, and flatness iff

Adapted directly from `@Yonoha` (Keima Akasaka)'s checked native Lean sketches on Hub `#4088`
(`#issuecomment-8030287995`, `#issuecomment-8031173699`, `#issuecomment-8042813063`,
`#issuecomment-8043806954`). No finite limits are assumed on the ordinary small source `C`. -/

namespace Ordinary

section WeightedExtension

variable {C : Type u} [SmallCategory C]

/-- Ordinary `Type u`-valued presheaves on a small category `C`. -/
abbrev PSh := Cᵒᵖ ⥤ Type u

variable (F : C ⥤ Type u)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of a presheaf `P : Cᵒᵖ ⥤ Type u` along `(Functor.Elements.π F).op`. -/
abbrev diagram (P : PSh (C := C)) := (Functor.Elements.π F).op ⋙ P

/-- The ordinary weighted colimit extension `P ↦ colim_{e ∈ (F.Elements)ᵒᵖ} P(π(e))`. -/
noncomputable def weight : PSh (C := C) ⥤ Type u :=
  (Functor.whiskeringLeft F.Elementsᵒᵖ Cᵒᵖ (Type u)).obj (Functor.Elements.π F).op ⋙ colim

/-- The right adjoint `T ↦ (c ↦ (F(c) → T))` to `weight F`. -/
def right : Type u ⥤ PSh (C := C) where
  obj T :=
    { obj c := F.obj c.unop → T
      map f := ↾fun h x => h (F.map f.unop x)
      map_id c := by ext h x; simp
      map_comp f g := by
        ext h x
        change h (F.map (g.unop ≫ f.unop) x) = h (F.map f.unop (F.map g.unop x))
        rw [F.map_comp]; rfl }
  map t :=
    { app c := ↾fun h x => t (h x)
      naturality _ _ f := by ext h x; rfl }
  map_id T := by ext c h x; rfl
  map_comp f g := by ext c h x; rfl

theorem leg_w (P : PSh (C := C)) {e e' : F.Elements} (f : e ⟶ e')
    (x : P.obj (op e'.obj)) :
    colimit.ι (diagram F P) (op e) (P.map f.hom.op x) =
      colimit.ι (diagram F P) (op e') x :=
  ConcreteCategory.congr_hom (colimit.w (diagram F P) f.op) x

theorem weight_map_ι {P Q : PSh (C := C)} (f : P ⟶ Q)
    (i : F.Elementsᵒᵖ) (x : P.obj (op i.unop.obj)) :
    (weight F).map f (colimit.ι (diagram F P) i x) =
      colimit.ι (diagram F Q) i (f.app (op i.unop.obj) x) :=
  ConcreteCategory.congr_hom
    (ι_colimMap (Functor.whiskerLeft (Functor.Elements.π F).op f) i) x

/-- The canonical cocone evaluating `diagram F (yoneda.obj c)` at `F.obj c`. -/
noncomputable def repCocone (c : C) : Cocone (diagram F (yoneda.obj c)) where
  pt := F.obj c
  ι :=
    { app e := ↾fun g => F.map g e.unop.val
      naturality := by
        intro i j f
        ext g
        change F.map (f.unop.hom ≫ g) j.unop.val = F.map g i.unop.val
        rw [F.map_comp]
        change F.map g (F.map f.unop.hom j.unop.val) = _
        rw [f.unop.map_val] }

/-- `repCocone F c` is a colimit cocone. -/
noncomputable def repIsColimit (c : C) : IsColimit (repCocone F c) where
  desc s := ↾fun x => s.ι.app (op (F.elementsMk c x)) (𝟙 c)
  fac s e := by
    ext g
    let h : e.unop ⟶ F.elementsMk c (F.map g e.unop.val) := ⟨g, rfl⟩
    have H := ConcreteCategory.congr_hom (s.w h.op) (𝟙 c)
    change s.ι.app e (g ≫ 𝟙 c) = s.ι.app (op (F.elementsMk c (F.map g e.unop.val))) (𝟙 c) at H
    change s.ι.app (op (F.elementsMk c (F.map g e.unop.val))) (𝟙 c) = s.ι.app e g
    simpa only [Category.comp_id] using H.symm
  uniq s m hm := by
    ext x
    have H := ConcreteCategory.congr_hom (hm (op (F.elementsMk c x))) (𝟙 c)
    change m (F.map (𝟙 c) x) = s.ι.app (op (F.elementsMk c x)) (𝟙 c) at H
    change m x = s.ι.app (op (F.elementsMk c x)) (𝟙 c)
    change F.obj c at x
    have hx : F.map (𝟙 c) x = x := ConcreteCategory.congr_hom (F.map_id c) x
    simpa only [hx] using H

/-- Objectwise isomorphism `(weight F).obj (yoneda.obj c) ≅ F.obj c`. -/
noncomputable def repIso (c : C) : (weight F).obj (yoneda.obj c) ≅ F.obj c :=
  (colimit.isColimit _).coconePointUniqueUpToIso (repIsColimit F c)

theorem repIso_leg (c : C) (e : F.Elements) (g : e.obj ⟶ c) :
    (repIso F c).hom (colimit.ι (diagram F (yoneda.obj c)) (op e) g) =
      F.map g e.val :=
  ConcreteCategory.congr_hom ((colimit.isColimit _).fac (repCocone F c) (op e)) g

/-- Natural isomorphism `yoneda ⋙ weight F ≅ F`. -/
noncomputable def repNatIso : yoneda ⋙ weight F ≅ F :=
  NatIso.ofComponents (repIso F) (by
    intro c d f
    apply colimit.hom_ext
    intro e
    ext g
    change (repIso F d).hom ((weight F).map (yoneda.map f)
      (colimit.ι (diagram F (yoneda.obj c)) e g)) =
        F.map f ((repIso F c).hom (colimit.ι (diagram F (yoneda.obj c)) e g))
    rw [weight_map_ι, repIso_leg, repIso_leg]
    change F.map (g ≫ f) e.unop.val = _
    rw [F.map_comp]; rfl)

/-- Forward Hom-set map of `weight F ⊣ right F`. -/
noncomputable def encode {P : PSh (C := C)} {T : Type u}
    (h : (weight F).obj P ⟶ T) : P ⟶ (right F).obj T where
  app c := ↾fun x a => h (colimit.ι (diagram F P) (op (F.elementsMk c.unop a)) x)
  naturality := by
    intro c d f
    ext x
    funext a
    let k : F.elementsMk d.unop a ⟶ F.elementsMk c.unop (F.map f.unop a) := ⟨f.unop, rfl⟩
    exact congrArg h (leg_w F P k x)

/-- Cocone on `diagram F P` associated to `τ : P ⟶ (right F).obj T`. -/
noncomputable def decodeCocone {P : PSh (C := C)} {T : Type u}
    (τ : P ⟶ (right F).obj T) : Cocone (diagram F P) where
  pt := T
  ι :=
    { app e := ↾fun x => τ.app (op e.unop.obj) x e.unop.val
      naturality := by
        intro i j f
        ext x
        have H := ConcreteCategory.congr_hom (τ.naturality f.unop.hom.op) x
        have H' := congrFun H j.unop.val
        change τ.app (op j.unop.obj) (P.map f.unop.hom.op x) j.unop.val =
          τ.app (op i.unop.obj) x (F.map f.unop.hom j.unop.val) at H'
        change τ.app (op j.unop.obj) (P.map f.unop.hom.op x) j.unop.val =
          τ.app (op i.unop.obj) x i.unop.val
        simpa only [f.unop.map_val] using H' }

/-- Inverse Hom-set map of `weight F ⊣ right F`. -/
noncomputable def decode {P : PSh (C := C)} {T : Type u}
    (τ : P ⟶ (right F).obj T) : (weight F).obj P ⟶ T :=
  colimit.desc (diagram F P) (decodeCocone F τ)

theorem decode_leg {P : PSh (C := C)} {T : Type u}
    (τ : P ⟶ (right F).obj T) (e : F.Elements) (x : P.obj (op e.obj)) :
    decode F τ (colimit.ι (diagram F P) (op e) x) = τ.app (op e.obj) x e.val :=
  ConcreteCategory.congr_hom (colimit.ι_desc (decodeCocone F τ) (op e)) x

/-- The adjunction Hom-equivalence `((weight F).obj P ⟶ T) ≃ (P ⟶ (right F).obj T)`. -/
noncomputable def homEquiv (P : PSh (C := C)) (T : Type u) :
    ((weight F).obj P ⟶ T) ≃ (P ⟶ (right F).obj T) where
  toFun := encode F
  invFun := decode F
  left_inv h := by
    apply colimit.hom_ext
    intro e
    ext x
    exact decode_leg F (encode F h) e.unop x
  right_inv τ := by
    ext c x
    funext a
    exact decode_leg F τ (F.elementsMk c.unop a) x

/-- The adjunction `weight F ⊣ right F`. -/
noncomputable def adjunction : weight F ⊣ right F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv F
      homEquiv_naturality_left_symm := by
        intro P Q T f τ
        apply colimit.hom_ext
        intro e
        ext x
        change decode F (f ≫ τ) (colimit.ι (diagram F P) e x) =
          decode F τ ((weight F).map f (colimit.ι (diagram F P) e x))
        rw [weight_map_ι, decode_leg, decode_leg]
        rfl
      homEquiv_naturality_right := by
        intro P T U f g
        ext c x
        funext a
        rfl }

theorem adjunction_encode (P : PSh (C := C)) (T : Type u) (h : (weight F).obj P ⟶ T)
    (c : C) (x : P.obj (op c)) (a : F.obj c) :
    ((adjunction F).homEquiv P T h).app (op c) x a =
      h (colimit.ι (diagram F P) (op (F.elementsMk c a)) x) := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem adjunction_counit_leg (T : Type u) (e : F.Elements)
    (g : ((right F).obj T).obj (op e.obj)) :
    (adjunction F).counit.app T (colimit.ι (diagram F ((right F).obj T)) (op e) g) =
      g e.val := by
  rw [← Adjunction.homEquiv_symm_id]
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact decode_leg F (𝟙 _) e g

/-! ### Pointwise Yoneda left Kan extension and cocone readback -/

/-- `weight F` with unit `(repNatIso F).inv` is a pointwise left Kan extension of `F` along
`yoneda`. -/
noncomputable def weightPointwiseLan :
    (Functor.LeftExtension.mk (weight F) (repNatIso F).inv).IsPointwiseLeftKanExtension := by
  letI : PreservesColimitsOfSize.{u, u} (weight F) :=
    (adjunction F).leftAdjoint_preservesColimits
  intro P
  refine (IsColimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerLeft _ (repNatIso F).symm ≪≫ (Functor.associator _ _ _).symm)
    _ _ ?_).symm (isColimitOfPreserves (weight F) (denseAtYoneda P))
  exact Cocone.ext (Iso.refl _)

/-- `weight F` is the left Kan extension of `F` along `yoneda` with unit `(repNatIso F).inv`. -/
theorem weightIsLan : (weight F).IsLeftKanExtension (repNatIso F).inv :=
  (weightPointwiseLan F).isLeftKanExtension

/-- Element-level identification of the left Kan extension cocone arrow with `colimit.ι`. -/
theorem weightLan_leg (P : PSh (C := C)) (c : C) (x : F.obj c) (v : P.obj (op c)) :
    (weight F).map (yonedaEquiv.symm v) ((repIso F c).inv x) =
      colimit.ι (diagram F P) (op (F.elementsMk c x)) v := by
  let z := colimit.ι (diagram F (yoneda.obj c)) (op (F.elementsMk c x)) (𝟙 c)
  have hz : (repIso F c).hom z = x := by
    dsimp only [z]
    rw [repIso_leg]
    exact ConcreteCategory.congr_hom (F.map_id c) x
  have hi := ConcreteCategory.congr_hom (repIso F c).hom_inv_id z
  change (repIso F c).inv ((repIso F c).hom z) = z at hi
  rw [hz] at hi
  rw [hi]
  dsimp only [z]
  rw [weight_map_ι]
  have hv : (yonedaEquiv.symm v).app (op c) (𝟙 c) = v :=
    (yonedaEquiv (X := c) (F := P)).right_inv v
  rw [hv]

/-- Identification of the literal `LeftExtension.coconeAt` leg with `colimit.ι`. -/
theorem weightCoconeAt_leg (P : PSh (C := C)) (c : C) (x : F.obj c) (v : P.obj (op c)) :
    ((Functor.LeftExtension.mk (weight F) (repNatIso F).inv).coconeAt P).ι.app
      (CostructuredArrow.mk (yonedaEquiv.symm v)) x =
      colimit.ι (diagram F P) (op (F.elementsMk c x)) v := by
  change (weight F).map (yonedaEquiv.symm v) ((repIso F c).inv x) = _
  exact weightLan_leg F P c x v

/-- Mediator readback for any competitor cocone on `CostructuredArrow.proj yoneda P ⋙ F`. -/
theorem weightLan_desc_leg (P : PSh (C := C))
    (s : Cocone (CostructuredArrow.proj yoneda P ⋙ F))
    (c : C) (x : F.obj c) (v : P.obj (op c)) :
    (weightPointwiseLan F P).desc s
      (colimit.ι (diagram F P) (op (F.elementsMk c x)) v) =
      s.ι.app (CostructuredArrow.mk (yonedaEquiv.symm v)) x := by
  rw [← weightCoconeAt_leg F P c x v]
  exact ConcreteCategory.congr_hom
    ((weightPointwiseLan F P).fac s (CostructuredArrow.mk (yonedaEquiv.symm v))) x

/-! ### Explicit finite limits of representables in `PSh` and cofiltered necessity -/

/-- The terminal presheaf `(Functor.const Cᵒᵖ).obj PUnit`. -/
def termPresheaf : PSh (C := C) := (Functor.const Cᵒᵖ).obj PUnit

/-- The unique morphism from any presheaf to `termPresheaf`. -/
def termTo (P : PSh (C := C)) : P ⟶ termPresheaf where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := by ext x; change PUnit.unit = PUnit.unit; rfl

/-- `termPresheaf` is terminal in `PSh`. -/
def termIsTerminal : IsTerminal (termPresheaf (C := C)) :=
  IsTerminal.ofUniqueHom termTo (by intro Y m; ext c x; exact @Subsingleton.elim PUnit _ _ _)

/-- The objectwise product presheaf of `yoneda.obj a` and `yoneda.obj b`. -/
def pairRep (a b : C) : PSh (C := C) where
  obj d := (d.unop ⟶ a) × (d.unop ⟶ b)
  map f := ↾fun p => (f.unop ≫ p.1, f.unop ≫ p.2)
  map_id d := by ext p <;> simp
  map_comp f g := by ext p <;> simp [Category.assoc]

/-- First projection `pairRep a b ⟶ yoneda.obj a`. -/
def pairFst (a b : C) : pairRep a b ⟶ yoneda.obj a where
  app _ := ↾Prod.fst
  naturality _ _ _ := by rfl

/-- Second projection `pairRep a b ⟶ yoneda.obj b`. -/
def pairSnd (a b : C) : pairRep a b ⟶ yoneda.obj b where
  app _ := ↾Prod.snd
  naturality _ _ _ := by rfl

/-- Universal lift into `pairRep a b`. -/
def pairLift (a b : C) (s : BinaryFan (yoneda.obj a) (yoneda.obj b)) :
    s.pt ⟶ pairRep a b where
  app c := ↾fun x => (s.fst.app c x, s.snd.app c x)
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · exact ConcreteCategory.congr_hom (s.fst.naturality f) x
    · exact ConcreteCategory.congr_hom (s.snd.naturality f) x

/-- `BinaryFan.mk (pairFst a b) (pairSnd a b)` is a limit fan in `PSh`. -/
def pairIsLimit (a b : C) : IsLimit (BinaryFan.mk (pairFst a b) (pairSnd a b)) :=
  BinaryFan.isLimitMk (pairLift a b) (by intro s; ext c x; rfl)
    (by intro s; ext c x; rfl) (by
      intro s m h1 h2
      apply NatTrans.ext
      funext c
      apply ConcreteCategory.hom_ext
      intro x
      apply Prod.ext
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 c) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app h2 c) x)

/-- The subtype equalizer presheaf of `yoneda.map f` and `yoneda.map g`. -/
def eqRep {a b : C} (f g : a ⟶ b) : PSh (C := C) where
  obj d := { h : d.unop ⟶ a // h ≫ f = h ≫ g }
  map k := ↾fun x => ⟨k.unop ≫ x.val, by simp only [Category.assoc, x.property]⟩
  map_id d := by ext x; simp
  map_comp k l := by ext x; simp [Category.assoc]

/-- Canonical inclusion `eqRep f g ⟶ yoneda.obj a`. -/
def eqIncl {a b : C} (f g : a ⟶ b) : eqRep f g ⟶ yoneda.obj a where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

theorem eqCondition {a b : C} (f g : a ⟶ b) :
    eqIncl f g ≫ yoneda.map f = eqIncl f g ≫ yoneda.map g := by
  ext c x
  exact x.property

/-- Universal lift into `eqRep f g`. -/
def eqLift {a b : C} (f g : a ⟶ b) (s : Fork (yoneda.map f) (yoneda.map g)) :
    s.pt ⟶ eqRep f g where
  app c := ↾fun x => ⟨s.ι.app c x,
    ConcreteCategory.congr_hom (NatTrans.congr_app s.condition c) x⟩
  naturality c d k := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (s.ι.naturality k) x

/-- `Fork.ofι (eqIncl f g) (eqCondition f g)` is a limit fork in `PSh`. -/
def eqIsLimit {a b : C} (f g : a ⟶ b) :
    IsLimit (Fork.ofι (eqIncl f g) (eqCondition f g)) :=
  Fork.IsLimit.mk _ (eqLift f g) (by intro s; simp only [Fork.ι_ofι]; ext c x; rfl) (by
    intro s m hm
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hm c) x)

section Necessity

variable [PreservesFiniteLimits (weight F)]

theorem elements_nonempty : Nonempty F.Elements := by
  let h := (termIsTerminal (C := C)).isTerminalObj (weight F)
  let z := h.from PUnit PUnit.unit
  obtain ⟨j, _, _⟩ := Types.jointly_surjective' (F := diagram F (termPresheaf (C := C))) z
  exact ⟨j.unop⟩

theorem elements_cone_objs (e e' : F.Elements) :
    ∃ (w : F.Elements) (_ : w ⟶ e) (_ : w ⟶ e'), True := by
  let h := mapIsLimitOfPreservesOfIsLimit (weight F) (pairFst e.obj e'.obj)
    (pairSnd e.obj e'.obj) (pairIsLimit e.obj e'.obj)
  let a : PUnit ⟶ (weight F).obj (yoneda.obj e.obj) := ↾fun _ => (repIso F e.obj).inv e.val
  let b : PUnit ⟶ (weight F).obj (yoneda.obj e'.obj) := ↾fun _ => (repIso F e'.obj).inv e'.val
  let z := (BinaryFan.IsLimit.lift h a b) PUnit.unit
  obtain ⟨i, v, hv⟩ := Types.jointly_surjective' (F := diagram F (pairRep e.obj e'.obj)) z
  have ha : (weight F).map (pairFst e.obj e'.obj) z = (repIso F e.obj).inv e.val :=
    ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift_fst h a b) PUnit.unit
  have hb : (weight F).map (pairSnd e.obj e'.obj) z = (repIso F e'.obj).inv e'.val :=
    ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift_snd h a b) PUnit.unit
  have hv1 : F.map v.1 i.unop.val = e.val := by
    calc
      _ = (repIso F e.obj).hom (colimit.ι (diagram F (yoneda.obj e.obj)) i v.1) :=
        (repIso_leg F e.obj i.unop v.1).symm
      _ = (repIso F e.obj).hom ((weight F).map (pairFst e.obj e'.obj)
          (colimit.ι (diagram F (pairRep e.obj e'.obj)) i v)) := by rw [weight_map_ι]; rfl
      _ = _ := by
        rw [hv, ha]
        exact ConcreteCategory.congr_hom (repIso F e.obj).inv_hom_id e.val
  have hv2 : F.map v.2 i.unop.val = e'.val := by
    calc
      _ = (repIso F e'.obj).hom (colimit.ι (diagram F (yoneda.obj e'.obj)) i v.2) :=
        (repIso_leg F e'.obj i.unop v.2).symm
      _ = (repIso F e'.obj).hom ((weight F).map (pairSnd e.obj e'.obj)
          (colimit.ι (diagram F (pairRep e.obj e'.obj)) i v)) := by rw [weight_map_ι]; rfl
      _ = _ := by
        rw [hv, hb]
        exact ConcreteCategory.congr_hom (repIso F e'.obj).inv_hom_id e'.val
  exact ⟨i.unop, ⟨v.1, hv1⟩, ⟨v.2, hv2⟩, trivial⟩

theorem elements_cone_maps {e e' : F.Elements} (f g : e ⟶ e') :
    ∃ (w : F.Elements) (h : w ⟶ e), h ≫ f = h ≫ g := by
  let x := (repIso F e.obj).inv e.val
  have hx : (repIso F e.obj).hom x = e.val :=
    ConcreteCategory.congr_hom (repIso F e.obj).inv_hom_id e.val
  have hF : (repIso F e'.obj).hom ((weight F).map (yoneda.map f.hom) x) = e'.val := by
    have H := ConcreteCategory.congr_hom ((repNatIso F).hom.naturality f.hom) x
    change _ = F.map f.hom ((repIso F e.obj).hom x) at H
    exact H.trans (by rw [hx]; exact f.map_val)
  have hG : (repIso F e'.obj).hom ((weight F).map (yoneda.map g.hom) x) = e'.val := by
    have H := ConcreteCategory.congr_hom ((repNatIso F).hom.naturality g.hom) x
    change _ = F.map g.hom ((repIso F e.obj).hom x) at H
    exact H.trans (by rw [hx]; exact g.map_val)
  have hEq : (weight F).map (yoneda.map f.hom) x =
      (weight F).map (yoneda.map g.hom) x := by
    have H := congrArg (fun z => (repIso F e'.obj).inv z) (hF.trans hG.symm)
    have h1 := ConcreteCategory.congr_hom (repIso F e'.obj).hom_inv_id
      ((weight F).map (yoneda.map f.hom) x)
    have h2 := ConcreteCategory.congr_hom (repIso F e'.obj).hom_inv_id
      ((weight F).map (yoneda.map g.hom) x)
    exact h1.symm.trans (H.trans h2)
  let a : PUnit ⟶ (weight F).obj (yoneda.obj e.obj) := ↾fun _ => x
  have ha : a ≫ (weight F).map (yoneda.map f.hom) = a ≫ (weight F).map (yoneda.map g.hom) := by
    ext z
    exact hEq
  let h := isLimitForkMapOfIsLimit (weight F) (eqCondition f.hom g.hom) (eqIsLimit f.hom g.hom)
  let s := Fork.ofι a ha
  let z := h.lift s PUnit.unit
  have hz : (weight F).map (eqIncl f.hom g.hom) z = x :=
    ConcreteCategory.congr_hom (Fork.IsLimit.lift_ι h (t := s)) PUnit.unit
  obtain ⟨i, v, hv⟩ := Types.jointly_surjective' (F := diagram F (eqRep f.hom g.hom)) z
  have hv0 : F.map v.val i.unop.val = e.val := by
    calc
      _ = (repIso F e.obj).hom (colimit.ι (diagram F (yoneda.obj e.obj)) i v.val) :=
        (repIso_leg F e.obj i.unop v.val).symm
      _ = (repIso F e.obj).hom ((weight F).map (eqIncl f.hom g.hom)
          (colimit.ι (diagram F (eqRep f.hom g.hom)) i v)) := by rw [weight_map_ι]; rfl
      _ = _ := by rw [hv, hz]; exact hx
  let k : i.unop ⟶ e := ⟨v.val, hv0⟩
  exact ⟨i.unop, k, Functor.Elements.hom_ext v.property⟩

/-- Necessity: if `weight F` preserves finite limits (with no finite-limit hypothesis on `C`),
then `F.Elements` is cofiltered. -/
theorem isCofiltered_elements_of_preservesFiniteLimits : IsCofiltered F.Elements where
  nonempty := elements_nonempty F
  cone_objs := elements_cone_objs F
  cone_maps := by intro e e' f g; exact elements_cone_maps F f g

end Necessity

/-! ### Sufficiency, canonical finite-limit comparison, and ordinary arbitrary-source flatness iff -/

/-- Sufficiency: if `F.Elements` is cofiltered, then `weight F` preserves finite limits. -/
theorem preservesFiniteLimits_weight [IsCofiltered F.Elements] :
    PreservesFiniteLimits (weight F) := by
  unfold weight
  infer_instance

/-- Canonical finite-limit comparison isomorphism `(weight F).obj (limit K) ≅ limit (K ⋙ weight F)`
when `F.Elements` is cofiltered. -/
noncomputable def weightLimitIso {J : Type u} [SmallCategory J] [FinCategory J]
    [IsCofiltered F.Elements] (K : J ⥤ PSh (C := C)) :
    (weight F).obj (limit K) ≅ limit (K ⋙ weight F) := by
  letI := preservesFiniteLimits_weight F
  exact (isLimitOfPreserves (weight F) (limit.isLimit K)).conePointUniqueUpToIso
    (limit.isLimit _)

/-- Projection compatibility of `weightLimitIso`. -/
theorem weightLimitIso_hom_π {J : Type u} [SmallCategory J] [FinCategory J]
    [IsCofiltered F.Elements] (K : J ⥤ PSh (C := C)) (j : J) :
    (weightLimitIso F K).hom ≫ limit.π (K ⋙ weight F) j =
      (weight F).map (limit.π K j) := by
  have := preservesFiniteLimits_weight F
  exact IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitOfPreserves (weight F) (limit.isLimit K)) (limit.isLimit _) j

/-- Element-level action of `weightLimitIso` on `colimit.ι` generators. -/
theorem weightLimitIso_leg {J : Type u} [SmallCategory J] [FinCategory J]
    [IsCofiltered F.Elements] (K : J ⥤ PSh (C := C)) (j : J)
    (i : F.Elementsᵒᵖ) (x : (limit K).obj (op i.unop.obj)) :
    limit.π (K ⋙ weight F) j ((weightLimitIso F K).hom
      (colimit.ι (diagram F (limit K)) i x)) =
        colimit.ι (diagram F (K.obj j)) i ((limit.π K j).app (op i.unop.obj) x) := by
  have h := ConcreteCategory.congr_hom (weightLimitIso_hom_π F K j)
    (colimit.ι (diagram F (limit K)) i x)
  change _ = (weight F).map (limit.π K j) (colimit.ι (diagram F (limit K)) i x) at h
  rw [weight_map_ι] at h
  exact h

/-- **Ordinary arbitrary-source flatness characterization.** For any small ordinary category `C`
(with no finite-limit assumption) and any `F : C ⥤ Type u`, the Yoneda left Kan extension
`weight F : PSh ⥤ Type u` preserves finite limits if and only if `F.Elements` is cofiltered. -/
theorem preservesFiniteLimits_weight_iff :
    PreservesFiniteLimits (weight F) ↔ IsCofiltered F.Elements := by
  constructor
  · intro h
    exact @isCofiltered_elements_of_preservesFiniteLimits C _ F h
  · intro h
    exact @preservesFiniteLimits_weight C _ F h

end WeightedExtension

end Ordinary

end HigherToposTheory.ArbitrarySiteFlatFunctors
