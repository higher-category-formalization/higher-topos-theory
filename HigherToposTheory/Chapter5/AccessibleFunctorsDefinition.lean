module

public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.CompactYonedaInInd

import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.UniversalColimits
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Accessible functors and cardinal monotonicity

[HTT Definition 5.4.2.5 and Remark 5.4.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=443)
(April 9, 2017, printed p. 425).

If `C` is an accessible ∞-category (in the literal sense of HTT Definition 5.4.2.1: there exist a
small regular cardinal `κ : Cardinal.{u}`, a `u`-small ∞-category `C₀ : SSet.{u}`, and a
categorical equivalence `Ind_κ(C₀) → C`), then a functor `F : C ⟶ C'` into an arbitrary
∞-category `C'` is **accessible** if it is `κ`-continuous for some `u`-small regular cardinal
`κ : Cardinal.{u}` (and therefore for all `u`-small regular cardinals `τ ≥ κ`).

Binding the cardinal universe of `κ` to the smallness universe `u` (matching `C₀` and the
`u`-small filtered diagrams) is essential: allowing `κ : Cardinal.{u + 1}` makes `κ`-filtered
`u`-small diagrams have absolute colimits and trivializes continuity. Note also that the locally
scoped predicate `IsAccessible` here is the literal Definition 5.4.2.1 notion, separate from the
compact-generation predicate `IsAccessibleQuasicategory` on `main`; no comparison theorem between
them is proved in this module.

As noted in Remark 5.4.2.6, the definition does not require the target `C'` to be accessible.
We verify cardinal monotonicity, closure under identities, composition, natural equivalence
(`AreHomotopic` and `IsEquivalenceCylinder`), categorical equivalences, constant functors,
canonical `Ind`-inclusions and evaluations, and construct an explicit accessible functor whose
target quasicategory `nerve NoColimitPoset` admits no small `κ`-filtered colimits for any regular
cardinal `κ` and is therefore not accessible.

All declarations are scoped inside `HigherToposTheory.AccessibleFunctorsDefinition` so that no
root-namespace names collide with parallel accessibility developments.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.EquivalenceCylinderBoundaryReduction (IsEquivalenceCylinder
  isEquivalenceCylinder_iff)
open scoped CategoryTheory.Prod Simplicial

universe u v w v'

namespace HigherToposTheory.AccessibleFunctorsDefinition

noncomputable section

/-! ### Section 1: Literal HTT Definition 5.4.2.1 (locally scoped) -/

/-- Literal HTT Definition 5.4.2.1 (April 9, 2017, printed p. 423, PDF p. 441), scoped inside
`HigherToposTheory.AccessibleFunctorsDefinition`: a quasicategory `C : SSet.{u + 1}` is
`κ`-accessible if `κ` is regular and there exists a `u`-small quasicategory `C₀ : SSet.{u}`
together with a categorical equivalence `Ind_κ(C₀) → C`. -/
def IsKappaAccessible (C : SSet.{u + 1}) (κ : Cardinal.{v}) : Prop :=
  C.Quasicategory ∧ κ.IsRegular ∧
    ∃ (C₀ : SSet.{u}), C₀.Quasicategory ∧
      ∃ e : (indObjects C₀ κ : SSet.{u + 1}) ⟶ C, SSet.categoricalEquivalences e

/-- Literal HTT Definition 5.4.2.1: `C : SSet.{u + 1}` is accessible if it is `κ`-accessible
for some `u`-small regular cardinal `κ : Cardinal.{u}`. -/
def IsAccessible (C : SSet.{u + 1}) : Prop :=
  ∃ κ : Cardinal.{u}, IsKappaAccessible.{u, u} C κ

/-- Every `Ind_κ(C₀)` is `κ`-accessible via the identity equivalence. -/
theorem IsKappaAccessible.indObjects (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    IsKappaAccessible.{u, v} (indObjects C₀ κ : SSet.{u + 1}) κ :=
  ⟨inferInstance, hκ, C₀, inferInstance, 𝟙 _, SSet.categoricalEquivalences.id_mem _⟩

/-- Every `Ind_κ(C₀)` (for a `u`-small regular cardinal `κ`) is accessible. -/
theorem IsAccessible.indObjects (C₀ : SSet.{u}) [C₀.Quasicategory] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    IsAccessible.{u} (indObjects C₀ κ : SSet.{u + 1}) :=
  ⟨κ, IsKappaAccessible.indObjects C₀ hκ⟩

/-- `κ`-accessibility is invariant under categorical equivalences of quasicategories. -/
theorem IsKappaAccessible.of_categoricalEquivalences {C D : SSet.{u + 1}} [D.Quasicategory]
    {κ : Cardinal.{v}} {f : C ⟶ D} (hf : SSet.categoricalEquivalences f)
    (hC : IsKappaAccessible.{u, v} C κ) :
    IsKappaAccessible.{u, v} D κ := by
  obtain ⟨_, hκ, C₀, hC₀, e, he⟩ := hC
  exact ⟨inferInstance, hκ, C₀, hC₀, e ≫ f, SSet.categoricalEquivalences.comp_mem _ _ he hf⟩

/-- Accessibility is invariant under categorical equivalences of quasicategories. -/
theorem IsAccessible.of_categoricalEquivalences {C D : SSet.{u + 1}} [D.Quasicategory]
    {f : C ⟶ D} (hf : SSet.categoricalEquivalences f)
    (hC : IsAccessible.{u} C) :
    IsAccessible.{u} D :=
  hC.imp fun _ hκ ↦ hκ.of_categoricalEquivalences hf

/-- Every `κ`-accessible quasicategory unconditionally admits all `u`-small `κ`-filtered
colimits. -/
theorem IsKappaAccessible.hasSmallKappaFilteredColimits {C : SSet.{u + 1}} {κ : Cardinal.{v}}
    (hC : IsKappaAccessible.{u, v} C κ) :
    HasSmallKappaFilteredColimits.{u + 1, v, u} C κ := by
  obtain ⟨hCq, hκ, C₀, hC₀, e, he⟩ := hC
  let : C.Quasicategory := hCq
  let : C₀.Quasicategory := hC₀
  exact hasSmallKappaFilteredColimits_of_categoricalEquivalences he
    (hasSmallKappaFilteredColimits_indObjects C₀ hκ)

/-- Every accessible quasicategory admits `u`-small `κ`-filtered colimits for some `u`-small
regular cardinal `κ`. -/
theorem IsAccessible.exists_hasSmallKappaFilteredColimits {C : SSet.{u + 1}}
    (hC : IsAccessible.{u} C) :
    ∃ κ : Cardinal.{u}, HasSmallKappaFilteredColimits.{u + 1, u, u} C κ :=
  hC.imp fun _ hκ ↦ hκ.hasSmallKappaFilteredColimits

private theorem indObjects_lift_eq (C₀ : SSet.{u}) (κ : Cardinal.{v}) :
    indObjects C₀ (Cardinal.lift.{v'} κ) = indObjects C₀ κ :=
  congrArg (fullSubcategory (printedPresheaves C₀))
    (funext fun _ ↦ propext (isKappaFiltered_lift_iff _ _))

/-- Lifting the universe of the regular cardinal does not change `κ`-accessibility. -/
theorem isKappaAccessible_lift_iff {C : SSet.{u + 1}} {κ : Cardinal.{v}} :
    IsKappaAccessible.{u, max v v'} C (Cardinal.lift.{v'} κ) ↔
      IsKappaAccessible.{u, v} C κ := by
  constructor
  · rintro ⟨hCq, hκ, C₀, hC₀, e, he⟩
    have hEq := indObjects_lift_eq.{u, v, v'} C₀ κ
    refine ⟨hCq, (Cardinal.isRegular_lift_iff.{v', v}).1 hκ, C₀, hC₀, ?_⟩
    exact ⟨eqToHom (congrArg Subcomplex.toSSet hEq.symm) ≫ e,
      SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) he⟩
  · rintro ⟨hCq, hκ, C₀, hC₀, e, he⟩
    have hEq := indObjects_lift_eq.{u, v, v'} C₀ κ
    refine ⟨hCq, hκ.lift, C₀, hC₀, ?_⟩
    exact ⟨eqToHom (congrArg Subcomplex.toSSet hEq) ≫ e,
      SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) he⟩

/-! ### Section 2: Cardinal monotonicity and invariance of `IsSmallKappaContinuous` -/

/-- **Parenthetical assertion of HTT Definition 5.4.2.5**: if a functor `F : C ⟶ C'` is
`κ`-continuous for small diagrams, then `F` is `τ`-continuous for every regular cardinal
`τ ≥ κ`. -/
theorem isSmallKappaContinuous_of_le {C C' : SSet.{u}} {F : C ⟶ C'} {κ τ : Cardinal.{v}}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsSmallKappaContinuous.{u, v, w} F τ where
  domain := hF.domain.of_le hτ h
  codomain := hF.codomain
  preserves_colimit hK c hc := hF.preserves_colimit (hK.of_le hF.domain.isRegular h) c hc

/-- A functor is `κ`-continuous (for regular `κ`) if and only if it is `τ`-continuous for
every regular cardinal `τ ≥ κ`. -/
theorem isSmallKappaContinuous_iff_forall_le {C C' : SSet.{u}} {F : C ⟶ C'} {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    IsSmallKappaContinuous.{u, v, w} F κ ↔
      ∀ τ : Cardinal.{v}, τ.IsRegular → κ ≤ τ → IsSmallKappaContinuous.{u, v, w} F τ :=
  ⟨fun hF _ hτ h ↦ isSmallKappaContinuous_of_le hF hτ h, fun h ↦ h κ hκ le_rfl⟩

/-- The identity functor on a quasicategory with small `κ`-filtered colimits is
`κ`-continuous. -/
theorem isSmallKappaContinuous_id {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} (𝟙 C) κ where
  domain := hC
  codomain := hC.quasicategory
  preserves_colimit {K} _ _ c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

/-- The composite of two `κ`-continuous functors is `κ`-continuous. -/
theorem isSmallKappaContinuous_comp {C D E : SSet.{u}} {κ : Cardinal.{v}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ)
    (hG : IsSmallKappaContinuous.{u, v, w} G κ) :
    IsSmallKappaContinuous.{u, v, w} (F ≫ G) κ where
  domain := hF.domain
  codomain := hG.codomain
  preserves_colimit {K} _ hK c hc :=
    (congrArg (IsColimitDiagram (K := K)) (Category.assoc c F G)).mp
      (hG.preserves_colimit hK _ (hF.preserves_colimit hK c hc))

/-- Functors continuous at regular cardinals `κ` and `τ` compose to a functor continuous at
`max κ τ`. -/
theorem isSmallKappaContinuous_comp_max {C D E : SSet.{u}} {κ τ : Cardinal.{v}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsSmallKappaContinuous.{u, v, w} F κ)
    (hG : IsSmallKappaContinuous.{u, v, w} G τ) :
    IsSmallKappaContinuous.{u, v, w} (F ≫ G) (max κ τ) := by
  rcases le_total κ τ with h | h
  · rw [max_eq_right h]
    exact isSmallKappaContinuous_comp (isSmallKappaContinuous_of_le hF hG.domain.isRegular h) hG
  · rw [max_eq_left h]
    exact isSmallKappaContinuous_comp hF (isSmallKappaContinuous_of_le hG hF.domain.isRegular h)

/-- `κ`-continuity is invariant under natural equivalence (homotopy in `Fun(C, C')`). -/
theorem isSmallKappaContinuous_iff_of_areHomotopic {C C' : SSet.{u}} {F G : C ⟶ C'}
    {κ : Cardinal.{v}} (h : AreHomotopic F G) :
    IsSmallKappaContinuous.{u, v, w} F κ ↔ IsSmallKappaContinuous.{u, v, w} G κ := by
  constructor
  · intro hF
    let : C'.Quasicategory := hF.codomain
    exact ⟨hF.domain, hF.codomain, fun hK c hc ↦
      (isColimitDiagram_comp_iff_of_areHomotopic h c).1 (hF.preserves_colimit hK c hc)⟩
  · intro hG
    let : C'.Quasicategory := hG.codomain
    exact ⟨hG.domain, hG.codomain, fun hK c hc ↦
      (isColimitDiagram_comp_iff_of_areHomotopic h c).2 (hG.preserves_colimit hK c hc)⟩

/-- Forward transport of `κ`-continuity along a natural equivalence. -/
theorem isSmallKappaContinuous_of_areHomotopic {C C' : SSet.{u}} {F G : C ⟶ C'}
    {κ : Cardinal.{v}} (h : AreHomotopic F G)
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) :
    IsSmallKappaContinuous.{u, v, w} G κ :=
  (isSmallKappaContinuous_iff_of_areHomotopic h).1 hF

private theorem areHomotopic_of_isEquivalenceCylinder {C C' : SSet.{u}} [C'.Quasicategory]
    (H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C') (hH : IsEquivalenceCylinder H) :
    AreHomotopic (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) :=
  (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_cylinder H fun t ↦
      (isIso_homMk_iff_nonempty_invStruct _).1 ((isEquivalenceCylinder_iff H).1 hH t))

/-- `κ`-continuity is invariant across an equivalence cylinder `H : C ⊗ Δ[1] ⟶ C'`. -/
theorem isSmallKappaContinuous_iff_of_isEquivalenceCylinder {C C' : SSet.{u}} [C'.Quasicategory]
    {F G : C ⟶ C'} {κ : Cardinal.{v}} (H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C')
    (hH : IsEquivalenceCylinder H) (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = G) :
    IsSmallKappaContinuous.{u, v, w} F κ ↔ IsSmallKappaContinuous.{u, v, w} G κ := by
  subst h₀ h₁
  exact isSmallKappaContinuous_iff_of_areHomotopic (areHomotopic_of_isEquivalenceCylinder H hH)

/-- Forward transport of `κ`-continuity across an equivalence cylinder. -/
theorem isSmallKappaContinuous_of_isEquivalenceCylinder {C C' : SSet.{u}} [C'.Quasicategory]
    {F G : C ⟶ C'} {κ : Cardinal.{v}} (H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C')
    (hH : IsEquivalenceCylinder H) (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = G)
    (hF : IsSmallKappaContinuous.{u, v, w} F κ) :
    IsSmallKappaContinuous.{u, v, w} G κ :=
  (isSmallKappaContinuous_iff_of_isEquivalenceCylinder H hH h₀ h₁).1 hF

/-- Every categorical equivalence out of a quasicategory with small `κ`-filtered colimits
is `κ`-continuous. -/
theorem isSmallKappaContinuous_of_categoricalEquivalences {C C' : SSet.{u}} [C'.Quasicategory]
    {e : C ⟶ C'} (he : SSet.categoricalEquivalences e) {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsSmallKappaContinuous.{u, v, w} e κ where
  domain := hC
  codomain := inferInstance
  preserves_colimit _ c hc := by
    let : C.Quasicategory := hC.quasicategory
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc

/-- Every constant functor from a quasicategory with small `κ`-filtered colimits into an
arbitrary quasicategory `C'` is `κ`-continuous, because every `κ`-filtered simplicial set is
weakly contractible. -/
theorem isSmallKappaContinuous_const {C C' : SSet.{u}} [C'.Quasicategory] {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) (y : C' _⦋0⦌) :
    IsSmallKappaContinuous.{u, v, w} (SSet.const (X := C) y) κ where
  domain := hC
  codomain := inferInstance
  preserves_colimit {K} _ hK c _ :=
    (congrArg (IsColimitDiagram (K := K)) (SSet.comp_const c y)).mpr
      (isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible y)

/-- Lifting the cardinal universe does not change `IsSmallKappaContinuous`. -/
theorem isSmallKappaContinuous_lift_iff {C C' : SSet.{u}} {F : C ⟶ C'} {κ : Cardinal.{v}} :
    IsSmallKappaContinuous.{u, max v v', w} F (Cardinal.lift.{v'} κ) ↔
      IsSmallKappaContinuous.{u, v, w} F κ := by
  constructor
  · intro hF
    refine ⟨hasSmallKappaFilteredColimits_lift_iff.1 hF.domain, hF.codomain, fun hK c hc ↦
      hF.preserves_colimit ((isKappaFiltered_lift_iff _ _).2 hK) c hc⟩
  · intro hF
    refine ⟨hasSmallKappaFilteredColimits_lift_iff.2 hF.domain, hF.codomain, fun hK c hc ↦
      hF.preserves_colimit ((isKappaFiltered_lift_iff _ _).1 hK) c hc⟩

/-! ### Section 3: Eventual small `κ`-continuity (unrestricted domain and codomain) -/

/-- A functor `F : C ⟶ C'` is eventually small-`κ`-continuous (for `w`-small diagrams) if it is
`κ`-continuous for some `w`-small regular cardinal `κ : Cardinal.{w}` (without imposing
accessibility on either `C` or `C'`). The cardinal universe is bound to the diagram smallness
universe `w` so that `κ`-filteredness on `w`-small diagrams remains non-degenerate. -/
def IsEventuallySmallKappaContinuous {C C' : SSet.{u}} (F : C ⟶ C') : Prop :=
  ∃ κ : Cardinal.{w}, IsSmallKappaContinuous.{u, w, w} F κ

/-- Explicit regular-cardinal form of `IsEventuallySmallKappaContinuous`. -/
theorem isEventuallySmallKappaContinuous_iff_exists_regular {C C' : SSet.{u}} (F : C ⟶ C') :
    IsEventuallySmallKappaContinuous.{u, w} F ↔
      ∃ κ : Cardinal.{w}, κ.IsRegular ∧ IsSmallKappaContinuous.{u, w, w} F κ :=
  ⟨fun ⟨κ, hF⟩ ↦ ⟨κ, hF.domain.isRegular, hF⟩, fun ⟨κ, _, hF⟩ ↦ ⟨κ, hF⟩⟩

/-- Eventual small-`κ`-continuity is equivalent to `τ`-continuity for all sufficiently large
`w`-small regular cardinals `τ`. -/
theorem isEventuallySmallKappaContinuous_iff_eventually_forall {C C' : SSet.{u}} (F : C ⟶ C') :
    IsEventuallySmallKappaContinuous.{u, w} F ↔
      ∃ κ : Cardinal.{w}, κ.IsRegular ∧
        ∀ τ : Cardinal.{w}, τ.IsRegular → κ ≤ τ → IsSmallKappaContinuous.{u, w, w} F τ := by
  constructor
  · rintro ⟨κ, hF⟩
    exact ⟨κ, hF.domain.isRegular, fun _ hτ h ↦ isSmallKappaContinuous_of_le hF hτ h⟩
  · rintro ⟨κ, hκ, h⟩
    exact ⟨κ, h κ hκ le_rfl⟩

/-- The identity functor on a quasicategory admitting small `κ`-filtered colimits for some
`w`-small `κ` is eventually small-`κ`-continuous. -/
theorem IsEventuallySmallKappaContinuous.id {C : SSet.{u}} {κ : Cardinal.{w}}
    (hC : HasSmallKappaFilteredColimits.{u, w, w} C κ) :
    IsEventuallySmallKappaContinuous.{u, w} (𝟙 C) :=
  ⟨κ, isSmallKappaContinuous_id hC⟩

/-- Eventual small-`κ`-continuity is closed under composition. -/
theorem IsEventuallySmallKappaContinuous.comp {C D E : SSet.{u}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsEventuallySmallKappaContinuous.{u, w} F)
    (hG : IsEventuallySmallKappaContinuous.{u, w} G) :
    IsEventuallySmallKappaContinuous.{u, w} (F ≫ G) := by
  obtain ⟨κ, hFκ⟩ := hF
  obtain ⟨τ, hGτ⟩ := hG
  exact ⟨max κ τ, isSmallKappaContinuous_comp_max hFκ hGτ⟩

/-- Eventual small-`κ`-continuity is invariant under natural equivalence (`AreHomotopic`). -/
theorem isEventuallySmallKappaContinuous_iff_of_areHomotopic {C C' : SSet.{u}} {F G : C ⟶ C'}
    (h : AreHomotopic F G) :
    IsEventuallySmallKappaContinuous.{u, w} F ↔
      IsEventuallySmallKappaContinuous.{u, w} G :=
  exists_congr fun _ ↦ isSmallKappaContinuous_iff_of_areHomotopic h

/-- Forward transport of eventual small-`κ`-continuity along a natural equivalence. -/
theorem IsEventuallySmallKappaContinuous.of_areHomotopic {C C' : SSet.{u}} {F G : C ⟶ C'}
    (h : AreHomotopic F G) (hF : IsEventuallySmallKappaContinuous.{u, w} F) :
    IsEventuallySmallKappaContinuous.{u, w} G :=
  (isEventuallySmallKappaContinuous_iff_of_areHomotopic h).1 hF

/-- Eventual small-`κ`-continuity is invariant across an equivalence cylinder. -/
theorem isEventuallySmallKappaContinuous_iff_of_isEquivalenceCylinder {C C' : SSet.{u}}
    [C'.Quasicategory] {F G : C ⟶ C'} (H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C')
    (hH : IsEquivalenceCylinder H) (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = G) :
    IsEventuallySmallKappaContinuous.{u, w} F ↔
      IsEventuallySmallKappaContinuous.{u, w} G :=
  exists_congr fun _ ↦ isSmallKappaContinuous_iff_of_isEquivalenceCylinder H hH h₀ h₁

/-- Forward transport of eventual small-`κ`-continuity across an equivalence cylinder. -/
theorem IsEventuallySmallKappaContinuous.of_isEquivalenceCylinder {C C' : SSet.{u}}
    [C'.Quasicategory] {F G : C ⟶ C'} (H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C')
    (hH : IsEquivalenceCylinder H) (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = G)
    (hF : IsEventuallySmallKappaContinuous.{u, w} F) :
    IsEventuallySmallKappaContinuous.{u, w} G :=
  (isEventuallySmallKappaContinuous_iff_of_isEquivalenceCylinder H hH h₀ h₁).1 hF

/-- Every categorical equivalence out of a quasicategory admitting small `κ`-filtered
colimits is eventually small-`κ`-continuous. -/
theorem IsEventuallySmallKappaContinuous.of_categoricalEquivalences {C C' : SSet.{u}}
    [C'.Quasicategory] {e : C ⟶ C'} (he : SSet.categoricalEquivalences e) {κ : Cardinal.{w}}
    (hC : HasSmallKappaFilteredColimits.{u, w, w} C κ) :
    IsEventuallySmallKappaContinuous.{u, w} e :=
  ⟨κ, isSmallKappaContinuous_of_categoricalEquivalences he hC⟩

/-- Every constant functor out of a quasicategory admitting small `κ`-filtered colimits into
an arbitrary quasicategory is eventually small-`κ`-continuous. -/
theorem IsEventuallySmallKappaContinuous.const {C C' : SSet.{u}} [C'.Quasicategory]
    {κ : Cardinal.{w}} (hC : HasSmallKappaFilteredColimits.{u, w, w} C κ) (y : C' _⦋0⦌) :
    IsEventuallySmallKappaContinuous.{u, w} (SSet.const (X := C) y) :=
  ⟨κ, isSmallKappaContinuous_const hC y⟩

/-! ### Section 4: Accessible functors (HTT Definition 5.4.2.5 and Remark 5.4.2.6) -/

/-- **HTT Definition 5.4.2.5 and Remark 5.4.2.6** (April 9, 2017, printed p. 425, PDF p. 443).
If `C : SSet.{u + 1}` is an accessible ∞-category (Definition 5.4.2.1), then a functor
`F : C ⟶ C'` into an arbitrary ∞-category `C' : SSet.{u + 1}` (not required to be accessible,
per Remark 5.4.2.6) is **accessible** if it is `κ`-continuous for some `u`-small regular cardinal
`κ : Cardinal.{u}`. -/
def IsAccessibleFunctor {C C' : SSet.{u + 1}} (F : C ⟶ C') : Prop :=
  IsAccessible.{u} C ∧ IsEventuallySmallKappaContinuous.{u + 1, u} F

/-- Explicit regular-cardinal form of HTT Definition 5.4.2.5. -/
theorem isAccessibleFunctor_iff_exists_regular {C C' : SSet.{u + 1}} (F : C ⟶ C') :
    IsAccessibleFunctor.{u} F ↔
      IsAccessible.{u} C ∧
        ∃ κ : Cardinal.{u}, κ.IsRegular ∧ IsSmallKappaContinuous.{u + 1, u, u} F κ :=
  and_congr_right fun _ ↦ isEventuallySmallKappaContinuous_iff_exists_regular F

/-- **Parenthetical assertion of HTT Definition 5.4.2.5**: `F : C ⟶ C'` is accessible if and
only if `C` is accessible and there exists a `u`-small regular cardinal `κ` such that `F` is
`τ`-continuous for every `u`-small regular cardinal `τ ≥ κ`. -/
theorem isAccessibleFunctor_iff_eventually_forall {C C' : SSet.{u + 1}} (F : C ⟶ C') :
    IsAccessibleFunctor.{u} F ↔
      IsAccessible.{u} C ∧
        ∃ κ : Cardinal.{u}, κ.IsRegular ∧
          ∀ τ : Cardinal.{u}, τ.IsRegular → κ ≤ τ → IsSmallKappaContinuous.{u + 1, u, u} F τ :=
  and_congr_right fun _ ↦ isEventuallySmallKappaContinuous_iff_eventually_forall F

/-- Extracting the cardinal-monotonicity witness from an accessible functor. -/
theorem IsAccessibleFunctor.forall_of_le {C C' : SSet.{u + 1}} {F : C ⟶ C'}
    (hF : IsAccessibleFunctor.{u} F) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      ∀ τ : Cardinal.{u}, τ.IsRegular → κ ≤ τ → IsSmallKappaContinuous.{u + 1, u, u} F τ :=
  ((isAccessibleFunctor_iff_eventually_forall F).1 hF).2

/-- A functor out of a `μ`-accessible quasicategory `C` into an arbitrary quasicategory `C'`
is accessible as soon as it preserves `u`-small `κ`-filtered colimits for some `u`-small regular
cardinal `κ ≥ μ`. -/
theorem IsAccessibleFunctor.of_preserves_colimits {C C' : SSet.{u + 1}} [C'.Quasicategory]
    {μ κ : Cardinal.{u}} (hC : IsKappaAccessible.{u, u} C μ) (hκ : κ.IsRegular) (hμκ : μ ≤ κ)
    {F : C ⟶ C'}
    (hpres : ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c → IsColimitDiagram (c ≫ F)) :
    IsAccessibleFunctor.{u} F :=
  ⟨⟨μ, hC⟩, ⟨κ, ⟨hC.hasSmallKappaFilteredColimits.of_le hκ hμκ, inferInstance,
    fun hK c hc ↦ hpres hK c hc⟩⟩⟩

/-- The identity functor on any accessible ∞-category is accessible. -/
theorem IsAccessibleFunctor.id {C : SSet.{u + 1}} (hC : IsAccessible.{u} C) :
    IsAccessibleFunctor.{u} (𝟙 C) := by
  obtain ⟨κ, hκ⟩ := hC.exists_hasSmallKappaFilteredColimits
  exact ⟨hC, IsEventuallySmallKappaContinuous.id hκ⟩

/-- Remark 5.4.2.6 composition: an accessible functor `F : C ⟶ D` (whose target `D` need not
be accessible) followed by any eventually `κ`-continuous functor `G : D ⟶ E` is accessible. -/
theorem IsAccessibleFunctor.comp_eventuallyContinuous {C D E : SSet.{u + 1}}
    {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsAccessibleFunctor.{u} F)
    (hG : IsEventuallySmallKappaContinuous.{u + 1, u} G) :
    IsAccessibleFunctor.{u} (F ≫ G) :=
  ⟨hF.1, hF.2.comp hG⟩

/-- The composite of two accessible functors is accessible. -/
theorem IsAccessibleFunctor.comp {C D E : SSet.{u + 1}} {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsAccessibleFunctor.{u} F) (hG : IsAccessibleFunctor.{u} G) :
    IsAccessibleFunctor.{u} (F ≫ G) :=
  hF.comp_eventuallyContinuous hG.2

/-- Accessibility of functors is invariant under natural equivalence (`AreHomotopic`). -/
theorem isAccessibleFunctor_iff_of_areHomotopic {C C' : SSet.{u + 1}} {F G : C ⟶ C'}
    (h : AreHomotopic F G) :
    IsAccessibleFunctor.{u} F ↔ IsAccessibleFunctor.{u} G :=
  and_congr_right fun _ ↦ isEventuallySmallKappaContinuous_iff_of_areHomotopic h

/-- Forward transport of functor accessibility along a natural equivalence. -/
theorem IsAccessibleFunctor.of_areHomotopic {C C' : SSet.{u + 1}} {F G : C ⟶ C'}
    (h : AreHomotopic F G) (hF : IsAccessibleFunctor.{u} F) :
    IsAccessibleFunctor.{u} G :=
  (isAccessibleFunctor_iff_of_areHomotopic h).1 hF

/-- Accessibility of functors is invariant across an equivalence cylinder. -/
theorem isAccessibleFunctor_iff_of_isEquivalenceCylinder {C C' : SSet.{u + 1}} [C'.Quasicategory]
    {F G : C ⟶ C'} (H : C ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C') (hH : IsEquivalenceCylinder H)
    (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = G) :
    IsAccessibleFunctor.{u} F ↔ IsAccessibleFunctor.{u} G :=
  and_congr_right fun _ ↦ isEventuallySmallKappaContinuous_iff_of_isEquivalenceCylinder H hH h₀ h₁

/-- Forward transport of functor accessibility across an equivalence cylinder. -/
theorem IsAccessibleFunctor.of_isEquivalenceCylinder {C C' : SSet.{u + 1}} [C'.Quasicategory]
    {F G : C ⟶ C'} (H : C ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C') (hH : IsEquivalenceCylinder H)
    (h₀ : SSet.ι₀ ≫ H = F) (h₁ : SSet.ι₁ ≫ H = G) (hF : IsAccessibleFunctor.{u} F) :
    IsAccessibleFunctor.{u} G :=
  (isAccessibleFunctor_iff_of_isEquivalenceCylinder H hH h₀ h₁).1 hF

/-- Every categorical equivalence out of an accessible ∞-category is an accessible functor. -/
theorem IsAccessibleFunctor.of_categoricalEquivalences {C C' : SSet.{u + 1}} [C'.Quasicategory]
    {e : C ⟶ C'} (he : SSet.categoricalEquivalences e) (hC : IsAccessible.{u} C) :
    IsAccessibleFunctor.{u} e := by
  obtain ⟨κ, hκ⟩ := hC.exists_hasSmallKappaFilteredColimits
  exact ⟨hC, IsEventuallySmallKappaContinuous.of_categoricalEquivalences he hκ⟩

/-- Remark 5.4.2.6: every constant functor from an accessible ∞-category `C` into an arbitrary
quasicategory `C'` (not required to be accessible) is an accessible functor. -/
theorem IsAccessibleFunctor.const {C C' : SSet.{u + 1}} [C'.Quasicategory]
    (hC : IsAccessible.{u} C) (y : C' _⦋0⦌) :
    IsAccessibleFunctor.{u} (SSet.const (X := C) y) := by
  obtain ⟨κ, hκ⟩ := hC.exists_hasSmallKappaFilteredColimits
  exact ⟨hC, IsEventuallySmallKappaContinuous.const hκ y⟩

/-- The canonical inclusion `Ind_κ(C₀) ↪ P(C₀)` (for a `u`-small regular cardinal `κ`) is an
accessible functor. -/
theorem IsAccessibleFunctor.indObjects_inclusion (C₀ : SSet.{u}) [C₀.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsAccessibleFunctor.{u} (indObjects C₀ κ).ι :=
  ⟨IsAccessible.indObjects C₀ hκ,
    ⟨κ, ⟨hasSmallKappaFilteredColimits_indObjects C₀ hκ, inferInstance,
      fun hI c hc ↦ isColimitDiagram_indObjects_inclusion hI c hc⟩⟩⟩

/-- Evaluation of `Ind_κ(C₀)` (for a `u`-small regular cardinal `κ`) at any vertex `x : C₀ _⦋0⦌`
is an accessible functor into `spaces.{u}`. -/
theorem IsAccessibleFunctor.indObjects_evaluation (C₀ : SSet.{u}) [C₀.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (x : C₀ _⦋0⦌) :
    IsAccessibleFunctor.{u} (printedIndEvaluation κ x) :=
  ⟨IsAccessible.indObjects C₀ hκ,
    ⟨κ, ⟨hasSmallKappaFilteredColimits_indObjects C₀ hκ, inferInstance,
      fun hI c hc ↦ isColimitDiagram_printedIndEvaluation hI c hc x⟩⟩⟩

/-! ### Section 5: Remark 5.4.2.6 witness with a provably non-accessible target -/

/-- The poset of `κ`-small subsets of `κ.out`. -/
abbrev SmallSubsets (κ : Cardinal.{u}) : Type u :=
  {S : Set κ.out // HasCardinalLT S κ}

/-- The disjoint union, indexed by all `u`-small regular cardinals `κ`, of the posets of
`κ`-small subsets of `κ.out`. Its nerve is a quasicategory in `SSet.{u + 1}` admitting no
`u`-small `κ`-filtered colimits for any regular cardinal `κ : Cardinal.{u}`. -/
structure NoColimitPoset : Type (u + 1) where
  /-- The indexing regular cardinal component. -/
  rank : {κ : Cardinal.{u} // κ.IsRegular}
  /-- A `rank`-small subset of `rank.1.out`. -/
  subset : SmallSubsets rank.1

/-- The componentwise inclusion order on `NoColimitPoset`. -/
inductive NoColimitLE : NoColimitPoset.{u} → NoColimitPoset.{u} → Prop where
  | mk (κ : {κ : Cardinal.{u} // κ.IsRegular}) {S₁ S₂ : SmallSubsets κ.1}
      (h : S₁.1 ⊆ S₂.1) : NoColimitLE ⟨κ, S₁⟩ ⟨κ, S₂⟩

instance : PartialOrder NoColimitPoset.{u} where
  le := NoColimitLE
  le_refl x := by
    cases x with
    | mk κ S => exact NoColimitLE.mk κ Set.Subset.rfl
  le_trans := by
    rintro _ _ _ (⟨κ, h₁₂⟩) (⟨_, h₂₃⟩)
    exact NoColimitLE.mk κ (h₁₂.trans h₂₃)
  le_antisymm := by
    rintro _ _ (⟨κ, h₁₂⟩) (⟨_, h₂₁⟩)
    exact congrArg (NoColimitPoset.mk κ) (Subtype.ext (Set.Subset.antisymm h₁₂ h₂₁))

private theorem small_nerve_ulift_poset {P : Type u} [PartialOrder P] :
    FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} P)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (ULift.{u + 1} P) n)
    apply small_of_injective (f := fun (x : ComposableArrows (ULift.{u + 1} P) n)
      (i : Fin (n + 1)) ↦ (x.obj i).down)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaFiltered_nerve_smallSubsets {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve (ULift.{u + 1} (SmallSubsets κ))) κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  rw [isKappaFiltered_nerve_iff hκ]
  intro U hU
  let U₀ : Set (SmallSubsets κ) := ULift.down '' U
  have hU₀ : Cardinal.mk U₀ < κ := by
    have hEq : U₀ ≃ U :=
      { toFun := fun x ↦ ⟨⟨x.1⟩, by
          obtain ⟨⟨y⟩, hy, rfl⟩ := x.2
          exact hy⟩
        invFun := fun x ↦ ⟨x.1.down, ⟨x.1, x.2, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hlt : HasCardinalLT U₀ κ := hU.of_injective hEq hEq.injective
    exact (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hlt
  let B : Set κ.out := ⋃ (S : U₀), S.1.1
  have hB : HasCardinalLT B κ := by
    have hEach : ∀ S : U₀, Cardinal.mk S.1.1 < κ :=
      fun S ↦ (hasCardinalLT_iff_cardinal_mk_lt _ _).1 S.1.2
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    exact lt_of_le_of_lt (Cardinal.mk_iUnion_le_sum_mk (f := fun S : U₀ ↦ S.1.1))
      (Cardinal.sum_lt_of_isRegular hκ hU₀ hEach)
  refine ⟨⟨⟨B, hB⟩⟩, fun S hS ↦ ?_⟩
  change S.down.1 ⊆ B
  exact Set.subset_iUnion (fun T : U₀ ↦ T.1.1) ⟨S.down, ⟨S, hS, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem cone_edge_le {A B : Type (u + 1)} [PartialOrder A] [PartialOrder B]
    (F : A ⥤ B) (c : simplicialRightCone (nerve A) ⟶ nerve B)
    (hc : simplicialRightConeDiagram.app (nerve A) ≫ c = nerveMap F) (a : A) :
    F.obj a ≤ nerveEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app (nerve A) ≫ c)) := by
  let a₀ : (nerve A) _⦋0⦌ := nerveEquiv.symm a
  let e : (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone (nerve A) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const a₀ ×ₘ 𝟙 Δ[0])
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ e =
      SSet.const a₀ ≫ simplicialRightConeDiagram.app (nerve A) := by
    dsimp only [e]
    rw [← Category.assoc]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [← cancel_mono (simplicialJoinStdIso 0 0).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    rw [h1, simplicialJoinInl_naturality]
    rfl
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ e = simplicialRightConePoint.app (nerve A) := by
    dsimp only [e]
    rw [← Category.assoc]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [← cancel_mono (simplicialJoinStdIso 0 0).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    rw [h0, simplicialJoinInr_naturality, Category.id_comp]
    rfl
  let edge : (nerve B) _⦋1⦌ := SSet.yonedaEquiv (e ≫ c)
  have hedge0 : edge.obj 0 = F.obj a := by
    have hs := congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ nerve B ↦ nerveEquiv (SSet.yonedaEquiv f))
      (show stdSimplex.δ (1 : Fin 2) ≫ (e ≫ c) =
          SSet.const a₀ ≫ nerveMap F by
        rw [← Category.assoc, hsrc, Category.assoc, hc])
    have hL : nerveEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (e ≫ c))) = edge.obj 0 := by
      rw [stdSimplex.yonedaEquiv_δ_comp]
      rfl
    have hR : nerveEquiv (SSet.yonedaEquiv (SSet.const a₀ ≫ nerveMap F)) =
        F.obj a := by
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      exact congrArg nerveEquiv (nerveMap_app_mk₀ F a)
    exact hL.symm.trans (hs.trans hR)
  have hedge1 : edge.obj 1 =
      nerveEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app (nerve A) ≫ c)) := by
    have ht := congrArg (fun f : (Δ[0] : SSet.{u + 1}) ⟶ nerve B ↦ nerveEquiv (SSet.yonedaEquiv f))
      (show stdSimplex.δ (0 : Fin 2) ≫ (e ≫ c) =
          simplicialRightConePoint.app (nerve A) ≫ c by
        rw [← Category.assoc, htgt])
    have hL : nerveEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (e ≫ c))) = edge.obj 1 := by
      rw [stdSimplex.yonedaEquiv_δ_comp]
      rfl
    exact hL.symm.trans ht
  exact hedge0 ▸ hedge1 ▸ leOfHom (edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

set_option backward.isDefEq.respectTransparency false in
/-- `nerve NoColimitPoset` admits no `u`-small `κ`-filtered colimits for any cardinal
`κ : Cardinal.{u}`. -/
theorem not_hasSmallKappaFilteredColimits_nerve_noColimitPoset (κ : Cardinal.{u}) :
    ¬ HasSmallKappaFilteredColimits.{u + 1, u, u} (nerve NoColimitPoset.{u}) κ := by
  intro hCol
  have hκ : κ.IsRegular := hCol.isRegular
  let I := ULift.{u + 1} (SmallSubsets κ)
  let : FunctorToTypes.Small.{u} (nerve I) := small_nerve_ulift_poset
  have hFilt : IsKappaFiltered (nerve I) κ := isKappaFiltered_nerve_smallSubsets hκ
  let ι : I ⥤ NoColimitPoset.{u} :=
    Monotone.functor (f := fun S : I ↦ (⟨⟨κ, hκ⟩, S.down⟩ : NoColimitPoset.{u}))
      (fun _ _ h ↦ NoColimitLE.mk ⟨κ, hκ⟩ h)
  obtain ⟨c, hc, -⟩ := hCol.exists_colimit hFilt (nerveMap ι)
  let y : NoColimitPoset.{u} :=
    nerveEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app (nerve I) ≫ c))
  have hle : ∀ S : SmallSubsets κ,
      (⟨⟨κ, hκ⟩, S⟩ : NoColimitPoset.{u}) ≤ y :=
    fun S ↦ cone_edge_le ι c hc ⟨S⟩
  have hEmpty : HasCardinalLT (∅ : Set κ.out) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    simpa using lt_of_lt_of_le Cardinal.aleph0_pos hκ.aleph0_le
  generalize hy : y = y' at hle
  cases h0 : hle ⟨∅, hEmpty⟩ with
  | @mk _ _ S' _ =>
    have hUniv : S'.1 = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      have hx : HasCardinalLT ({x} : Set κ.out) κ := by
        rw [hasCardinalLT_iff_cardinal_mk_lt]
        simpa using lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ.aleph0_le
      cases hle ⟨{x}, hx⟩ with
      | mk _ hSub => exact hSub (Set.mem_singleton x)
    have hlt := (hasCardinalLT_iff_cardinal_mk_lt _ _).1 S'.2
    rw [hUniv, Cardinal.mk_univ, Cardinal.mk_out] at hlt
    exact lt_irrefl κ hlt

/-- `nerve NoColimitPoset` is not accessible (in the literal sense of HTT Definition 5.4.2.1). -/
theorem not_isAccessible_nerve_noColimitPoset :
    ¬ IsAccessible.{u} (nerve NoColimitPoset.{u}) := by
  rintro ⟨κ, hκ⟩
  exact not_hasSmallKappaFilteredColimits_nerve_noColimitPoset κ hκ.hasSmallKappaFilteredColimits

/-- **Witness for HTT Remark 5.4.2.6**: there exist an accessible ∞-category `C`, a
quasicategory `C'` that is not accessible, and an accessible functor `F : C ⟶ C'`. -/
theorem exists_accessibleFunctor_to_nonAccessible :
    ∃ (C C' : SSet.{u + 1}) (F : C ⟶ C'),
      IsAccessible.{u} C ∧ C'.Quasicategory ∧ ¬ IsAccessible.{u} C' ∧
        IsAccessibleFunctor.{u} F := by
  let C : SSet.{u + 1} := (indObjects (Δ[0] : SSet.{u}) Cardinal.aleph0.{u} : SSet.{u + 1})
  let C' : SSet.{u + 1} := nerve NoColimitPoset.{u}
  have hEmpty : HasCardinalLT (∅ : Set (Cardinal.aleph0.{u}).out) Cardinal.aleph0.{u} := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    simpa using Cardinal.aleph0_pos
  let y₀ : NoColimitPoset.{u} := ⟨⟨Cardinal.aleph0.{u}, Cardinal.isRegular_aleph0⟩, ⟨∅, hEmpty⟩⟩
  let y₀v : C' _⦋0⦌ := nerveEquiv.symm y₀
  have hC : IsAccessible.{u} C := IsAccessible.indObjects Δ[0] Cardinal.isRegular_aleph0
  exact ⟨C, C', SSet.const y₀v, hC, inferInstance,
    not_isAccessible_nerve_noColimitPoset, IsAccessibleFunctor.const hC y₀v⟩

end

end HigherToposTheory.AccessibleFunctorsDefinition
