module

public import HigherToposTheory.Chapter4.NerveFunctorInvariance
public import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter1.KanComplexes
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import HigherToposTheory.Chapter2.JoyalModelCategory
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import HigherToposTheory.Chapter4.MixedNerveInvariance
import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.IndCanonicalRepresentative
import HigherToposTheory.Chapter5.IndSmallColimitCocompletion
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import HigherToposTheory.Chapter5.SmallIdempotentCompletion
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Equivalence between `Pr^L_κ` and idempotent-complete essentially small `κ`-cocomplete ∞-categories

[HTT Proposition 5.5.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=521)
(April 9, 2017 IAS PDF, printed pp. 503–504, PDF pp. 521–522):

Let `κ` be a regular cardinal, and let
`θ : Pr^L_κ ⟶ \widehat{Cat}_∞^{Rex(κ)}` (`compactObjectsFunctor`)
be the nerve of the simplicial functor `θ^Δ` (`compactObjectsFunctorSimplicial`) which associates
to each `κ`-compactly generated ∞-category `C` the full subcategory `C^κ ⊆ C` spanned by the
`κ`-compact objects of `C`. Then (`proposition_5_5_7_8`):

1. `θ` is fully faithful (`isFullyFaithful_compactObjectsFunctor`).
2. The essential image of `θ` consists precisely of those objects of `\widehat{Cat}_∞^{Rex(κ)}`
   which are essentially small and idempotent complete
   (`mem_essImage_compactObjectsFunctor_iff`,
   `exists_categoricalEquivalence_kappaCompactObjects_iff`).

When `κ > ω`, combining clause (2) with HTT Remark 5.5.7.9
(`IsKappaClosed.essentiallySmall_and_isIdempotentComplete_iff`) removes the idempotent-completeness
condition (`mem_essImage_compactObjectsFunctor_iff_of_aleph0_lt`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.IndCanonicalRepresentative
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.CompactlyGeneratedEquivalence

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: `catRexKappaSimplicial` and Kan-enrichedness -/

private theorem quasicategory_of_iso {C D : SSet.{v}} [C.Quasicategory] (e : C ≅ D) :
    D.Quasicategory where
  hornFilling' _ _ σ₀ h₀ hₙ := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h₀ hₙ (σ₀ ≫ e.inv)
    exact ⟨σ ≫ e.hom, by
      rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

private theorem pre_comp_app {A B C D : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C) :
    (pre (f ≫ g)).app D = (pre g).app D ≫ (pre f).app D := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre, uncurry_pre, comp_whiskerRight_assoc,
    ← uncurry_pre, uncurry_eq, ← whisker_exchange_assoc]

private def retract_of_iso {𝒞 : Type*} [Category 𝒞] {x y : 𝒞} (e : x ≅ y) : Retract x y :=
  ⟨e.hom, e.inv, e.hom_inv_id⟩

/-- `PreservesKappaSmallColimits` for the identity functor. -/
theorem preservesKappaSmallColimits_id (C : SSet.{v}) (κ : Cardinal.{u}) :
    PreservesKappaSmallColimits (𝟙 C) κ :=
  (preservesKappaSmallColimits_iff_isColimitDiagram (𝟙 C) κ).2 fun _ _ c hc ↦ by
    simpa only [Category.comp_id] using hc

/-- `PreservesKappaSmallColimits` is closed under composition. -/
theorem preservesKappaSmallColimits_comp {C D E : SSet.{v}} {κ : Cardinal.{u}}
    {f : C ⟶ D} {g : D ⟶ E}
    (hf : PreservesKappaSmallColimits f κ) (hg : PreservesKappaSmallColimits g κ) :
    PreservesKappaSmallColimits (f ≫ g) κ :=
  (preservesKappaSmallColimits_iff_isColimitDiagram (f ≫ g) κ).2 fun _ hK c hc ↦ by
    rw [← Category.assoc]
    exact (preservesKappaSmallColimits_iff_isColimitDiagram g κ).1 hg hK (c ≫ f)
      ((preservesKappaSmallColimits_iff_isColimitDiagram f κ).1 hf hK c hc)

/-- `PreservesKappaSmallColimits` is invariant under homotopies of functors. -/
theorem preservesKappaSmallColimits_iff_of_areHomotopic {C D : SSet.{v}} [D.Quasicategory]
    {κ : Cardinal.{u}} {f g : C ⟶ D} (h : AreHomotopic f g) :
    PreservesKappaSmallColimits f κ ↔ PreservesKappaSmallColimits g κ := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram,
    preservesKappaSmallColimits_iff_isColimitDiagram]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun c ↦
    imp_congr_right fun _ ↦ ?_
  exact isColimitDiagram_comp_iff_of_areHomotopic h c

/-- The objects and functors of `Cat_∞^{Rex(κ)}` form a simplicial subcategory of
`catInfinitySimplicial.{w}`. -/
theorem catRexKappa_isSimplicialSubcategoryData (κ : Cardinal.{u}) :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{w})
      (fun C ↦ HasKappaSmallColimits C.1 κ)
      (catInfinity.vertexPredicate fun _ _ F ↦ PreservesKappaSmallColimits F κ) :=
  catInfinity.isSimplicialSubcategoryData
    (fun C _ ↦ preservesKappaSmallColimits_id C.1 κ)
    (fun _ _ _ _ _ hf hg ↦ preservesKappaSmallColimits_comp hf hg)

/-- The simplicial subcategory of `catInfinitySimplicial.{w}` underlying `catRexKappa.{u, w} κ`. -/
abbrev catRexKappaSimplicial (κ : Cardinal.{u}) : SmallSimplicialCategory.{w + 1} :=
  (catRexKappa_isSimplicialSubcategoryData.{u, w} κ).simplicialSubcategory

/-- The simplicial nerve of `catRexKappaSimplicial κ` is isomorphic to `catRexKappa κ`, compatibly
with the inclusions into `catInfinity`. -/
def catRexKappaNerveIso (κ : Cardinal.{u}) :
    simplicialNerveFunctor.obj (catRexKappaSimplicial.{u, w} κ) ≅
      (catRexKappa.{u, w} κ : SSet.{w + 1}) :=
  (catRexKappa_isSimplicialSubcategoryData.{u, w} κ).simplicialSubcategoryNerveIso

theorem catRexKappaNerveIso_hom_ι (κ : Cardinal.{u}) :
    (catRexKappaNerveIso.{u, w} κ).hom ≫ (catRexKappa.{u, w} κ).ι =
      simplicialNerveFunctor.map
        (catRexKappa_isSimplicialSubcategoryData.{u, w} κ).simplicialSubcategoryInclusion :=
  (catRexKappa_isSimplicialSubcategoryData.{u, w} κ).simplicialSubcategoryNerveIso_hom_ι

/-- A vertex-spanned subcomplex of a Kan complex whose vertex predicate is invariant under
1-simplices is again a Kan complex (it is a union of connected components). -/
theorem kanComplex_vertexSpannedSubcomplex {K : SSet.{v}} [K.KanComplex]
    {P : K _⦋0⦌ → Prop} (hP : ∀ e : K _⦋1⦌, P (K.δ 1 e) ↔ P (K.δ 0 e)) :
    (vertexSpannedSubcomplex P : SSet.{v}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i σ₀
  let S := vertexSpannedSubcomplex P
  obtain ⟨σ, hσ⟩ := (kanComplex_iff_hornFilling K).1 inferInstance n i (σ₀ ≫ S.ι)
  have hRange : Subcomplex.range σ ≤ S := by
    rw [range_le_vertexSpannedSubcomplex_iff]
    intro v
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    by_cases hn : n = 0
    · subst hn
      let e : K _⦋1⦌ := SSet.yonedaEquiv σ
      have hEval (a : Fin 2) :
          σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a) = K.δ a.rev e := by
        have hδ : stdSimplex.obj₀Equiv.symm a =
            SSet.yonedaEquiv (stdSimplex.δ a.rev : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
          fin_cases a <;> ext x <;> fin_cases x <;> rfl
        rw [hδ, ← SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
      have hPresent : P (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
        have hMem : stdSimplex.obj₀Equiv.symm i ∈
            (Λ[1, i] : (Δ[1] : SSet.{v}).Subcomplex).obj (op ⦋0⦌) := by
          rw [horn_obj]
          intro h
          have hAll : ∀ a : Fin 2,
              a ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm i)) ∪ {i} :=
            fun a ↦ by rw [h]; trivial
          fin_cases i
          · rcases hAll 1 with ⟨k, hk⟩ | hk
            · fin_cases k; exact absurd hk (by decide)
            · exact absurd hk (by decide)
          · rcases hAll 0 with ⟨k, hk⟩ | hk
            · fin_cases k; exact absurd hk (by decide)
            · exact absurd hk (by decide)
        let u : (Λ[1, i] : SSet.{v}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, hMem⟩
        have hEq : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
            (σ₀ ≫ S.ι).app (op ⦋0⦌) u :=
          congrArg (fun φ : (Λ[1, i] : SSet.{v}) ⟶ K ↦ φ.app (op ⦋0⦌) u) hσ
        rw [hEq]
        exact (mem_vertexSpannedSubcomplex_zero_iff P _).1 (σ₀.app (op ⦋0⦌) u).2
      rw [hEval j]
      rw [hEval i] at hPresent
      fin_cases i <;> fin_cases j
      · exact hPresent
      · exact (hP e).1 hPresent
      · exact (hP e).2 hPresent
      · exact hPresent
    · have hMem : stdSimplex.obj₀Equiv.symm j ∈
          (Λ[n + 1, i] : (Δ[n + 1] : SSet.{v}).Subcomplex).obj (op ⦋0⦌) := by
        rw [horn_obj]
        intro hEq
        have hExists : ∃ k : Fin (n + 2), k ≠ i ∧ k ≠ j := by
          by_cases h0 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ i ∧ (⟨0, by omega⟩ : Fin (n + 2)) ≠ j
          · exact ⟨⟨0, by omega⟩, h0⟩
          · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 2)) ≠ i ∧ (⟨1, by omega⟩ : Fin (n + 2)) ≠ j
            · exact ⟨⟨1, by omega⟩, h1⟩
            · refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> intro h2
              · rw [← h2] at h0 h1
                simp only [not_and_or, not_not] at h0 h1
                rcases h0 with h0i | h0j
                · have := congrArg Fin.val h0i; simp at this
                · rcases h1 with h1i | h1j
                  · have := congrArg Fin.val h1i; simp at this
                  · have := congrArg Fin.val (h0j.trans h1j.symm); simp at this
              · rw [← h2] at h0 h1
                simp only [not_and_or, not_not] at h0 h1
                rcases h0 with h0i | h0j
                · rcases h1 with h1i | h1j
                  · have := congrArg Fin.val (h0i.trans h1i.symm); simp at this
                  · have := congrArg Fin.val h1j; simp at this
                · have := congrArg Fin.val h0j; simp at this
        obtain ⟨k, hki, hkj⟩ := hExists
        have hk : k ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm j)) ∪ {i} := by
          rw [hEq]; trivial
        rcases hk with ⟨a, ha⟩ | hki'
        · fin_cases a; exact hkj ha.symm
        · exact hki hki'
      let u : (Λ[n + 1, i] : SSet.{v}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm j, hMem⟩
      have hEq : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = (σ₀ ≫ S.ι).app (op ⦋0⦌) u :=
        congrArg (fun φ : (Λ[n + 1, i] : SSet.{v}) ⟶ K ↦ φ.app (op ⦋0⦌) u) hσ
      rw [hEq]
      exact (mem_vertexSpannedSubcomplex_zero_iff P _).1 (σ₀.app (op ⦋0⦌) u).2
  refine ⟨Subcomplex.lift σ hRange, ?_⟩
  apply (cancel_mono S.ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hσ]

/-- On vertices, `catInfinity.homIsoULiftEquivalenceCore` matches `homVertexEquiv` with
`functionSpaceVertexEquiv`. -/
private theorem homIsoULiftEquivalenceCore_app_zero {C D : SmallQuasicategory.{v}}
    (w : (C ⟶[SSet.{v + 1}] D) _⦋0⦌) :
    (((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) w).down).val =
      (C.1.functionSpaceVertexEquiv D.1) (catInfinity.homVertexEquiv C D w) := by
  let f := catInfinity.homVertexEquiv C D w
  let v : ((ihom C.1).obj D.1) _⦋0⦌ :=
    (((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) w).down).val
  let φ := simplicialULiftExpComparison.{v, v + 1} C.1 D.1
  let : IsIso φ := isIso_simplicialULiftExpComparison.{v, v + 1} C.1 D.1
  have hComp : φ.app (op ⦋0⦌) (ULift.up v) =
      SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{v + 1, v}).map f)) := by
    have h0 := congrArg (fun m : (C ⟶[SSet.{v + 1}] D) ⟶ catInfinity.funSpace C D ↦
      m.app (op ⦋0⦌) w) (catInfinity.homIsoULiftEquivalenceCore_hom_comp C D)
    rw [catInfinity.homInclusion_app_vertex] at h0
    exact h0
  have hRHS : φ.app (op ⦋0⦌) (ULift.up ((C.1.functionSpaceVertexEquiv D.1) f)) =
      SSet.unitHomEquiv (catInfinity.funSpace C D)
        (curry' ((SSet.uliftFunctor.{v + 1, v}).map f)) := by
    let v0 : ((SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1)) _⦋0⦌ :=
      ULift.up ((C.1.functionSpaceVertexEquiv D.1) f)
    apply (SSet.unitHomEquiv (catInfinity.funSpace C D)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    have hUnit : (SSet.unitHomEquiv ((SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1))).symm v0 =
        Functor.LaxMonoidal.ε SSet.uliftFunctor.{v + 1, v} ≫
          (SSet.uliftFunctor.{v + 1, v}).map (curry' f) := by
      ext d x; rfl
    have hComp' : (SSet.unitHomEquiv (catInfinity.funSpace C D)).symm (φ.app (op ⦋0⦌) v0) =
        (SSet.unitHomEquiv ((SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1))).symm v0 ≫
          φ := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change φ.app (op ⦋0⦌) v0 =
        φ.app (op ⦋0⦌) (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm v0))
      rw [Equiv.apply_symm_apply]
    rw [hComp', hUnit, Category.assoc]
    change uncurry (Functor.LaxMonoidal.ε SSet.uliftFunctor.{v + 1, v} ≫
      (SSet.uliftFunctor.{v + 1, v}).map (curry' f) ≫ simplicialULiftExpComparison.{v, v + 1} C.1 D.1) = _
    rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_natural_left, uncurry_curry,
      Functor.LaxMonoidal.μ_natural_right_assoc, ← CategoryTheory.Functor.map_comp,
      ← uncurry_eq, curry', uncurry_curry, curry', uncurry_curry, CategoryTheory.Functor.map_comp,
      ← Category.assoc, ← Category.assoc, Category.assoc (SSet.uliftFunctor.obj C.1 ◁ _),
      ← Functor.LaxMonoidal.right_unitality]
  have hUL : (ULift.up v : ((SSet.uliftFunctor.{v + 1, v}).obj ((ihom C.1).obj D.1)) _⦋0⦌) =
      ULift.up ((C.1.functionSpaceVertexEquiv D.1) f) :=
    (ConcreteCategory.bijective_of_isIso (φ.app (op ⦋0⦌))).1 (hComp.trans hRHS.symm)
  exact congrArg ULift.down hUL

/-- An edge in the enriched hom simplicial set `C ⟶[SSet] D` of `catInfinitySimplicial` gives a
homotopy between the two functors represented by its endpoints. -/
theorem areHomotopic_of_catInfinity_hom_edge {C D : SmallQuasicategory.{v}}
    (e : (C ⟶[SSet.{v + 1}] D) _⦋1⦌) :
    AreHomotopic
      (catInfinity.homVertexEquiv C D ((C ⟶[SSet.{v + 1}] D).δ (1 : Fin 2) e))
      (catInfinity.homVertexEquiv C D ((C ⟶[SSet.{v + 1}] D).δ (0 : Fin 2) e)) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : ((ihom C.1).obj D.1).Quasicategory := functorSimplicialSet_quasicategory C.1 D.1
  let φHom := (catInfinity.homIsoULiftEquivalenceCore C D).hom
  let eCore : (equivalenceCore ((ihom C.1).obj D.1) : SSet.{v}) _⦋1⦌ :=
    (φHom.app (op ⦋1⦌) e).down
  let eFun : ((ihom C.1).obj D.1) _⦋1⦌ := eCore.val
  have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' eFun)) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk (Edge.mk' eFun)).1 eCore.property
  have hSrc : ((ihom C.1).obj D.1).δ (1 : Fin 2) eFun =
      (C.1.functionSpaceVertexEquiv D.1)
        (catInfinity.homVertexEquiv C D ((C ⟶[SSet.{v + 1}] D).δ (1 : Fin 2) e)) := by
    have hNat := ConcreteCategory.congr_hom (φHom.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
    have hEq : ((ihom C.1).obj D.1).δ (1 : Fin 2) eFun =
        ((φHom.app (op ⦋0⦌) ((C ⟶[SSet.{v + 1}] D).δ (1 : Fin 2) e)).down).val :=
      congrArg (fun z ↦ z.down.val) hNat.symm
    exact hEq.trans (homIsoULiftEquivalenceCore_app_zero _)
  have hTgt : ((ihom C.1).obj D.1).δ (0 : Fin 2) eFun =
      (C.1.functionSpaceVertexEquiv D.1)
        (catInfinity.homVertexEquiv C D ((C ⟶[SSet.{v + 1}] D).δ (0 : Fin 2) e)) := by
    have hNat := ConcreteCategory.congr_hom (φHom.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
    have hEq : ((ihom C.1).obj D.1).δ (0 : Fin 2) eFun =
        ((φHom.app (op ⦋0⦌) ((C ⟶[SSet.{v + 1}] D).δ (0 : Fin 2) e)).down).val :=
      congrArg (fun z ↦ z.down.val) hNat.symm
    exact hEq.trans (homIsoULiftEquivalenceCore_app_zero _)
  refine (areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩
  let e' : Edge ((C.1.functionSpaceVertexEquiv D.1)
        (catInfinity.homVertexEquiv C D ((C ⟶[SSet.{v + 1}] D).δ (1 : Fin 2) e)))
      ((C.1.functionSpaceVertexEquiv D.1)
        (catInfinity.homVertexEquiv C D ((C ⟶[SSet.{v + 1}] D).δ (0 : Fin 2) e))) :=
    (Edge.mk' eFun).ofEq hSrc hTgt
  have hIso' : IsIso (HomotopyCategory.homMk e') := by
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' eFun)).1 hIso
    exact (isIso_homMk_iff_nonempty_invStruct e').2 ⟨inv.ofEq rfl⟩
  exact asIso (HomotopyCategory.homMk e')

/-- Homotopic functors send every vertex to isomorphic objects in the homotopy category. -/
theorem homotopyCategory_iso_of_areHomotopic {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) (x : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) x)) := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  obtain ⟨eIso⟩ := (areHomotopic_iff_nonempty_iso f g).1 h
  let ev : (ihom C).obj D ⟶ D := evalAtVertex x D
  have hObj (k : C ⟶ D) :
      (mapHomotopyCategory ev).obj (HomotopyCategory.mk ((C.functionSpaceVertexEquiv D) k)) =
        HomotopyCategory.mk (k.app (op ⦋0⦌) x) := by
    change HomotopyCategory.mk (ev.app (op ⦋0⦌) ((C.functionSpaceVertexEquiv D) k)) = _
    congr 1
    exact evalAtVertex_app_functionSpaceVertexEquiv k x
  exact ⟨(eqToIso (hObj f)).symm ≪≫ (mapHomotopyCategory ev).mapIso eIso ≪≫ eqToIso (hObj g)⟩

/-- Preservation of `κ`-compact objects is invariant under homotopies of functors. -/
theorem preservesKappaCompact_iff_of_areHomotopic {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    {f g : C ⟶ D} (h : AreHomotopic f g) :
    (∀ x, IsKappaCompactObject.{v, u, w} κ x →
        IsKappaCompactObject.{v, u, w} κ (f.app (op ⦋0⦌) x)) ↔
      (∀ x, IsKappaCompactObject.{v, u, w} κ x →
        IsKappaCompactObject.{v, u, w} κ (g.app (op ⦋0⦌) x)) := by
  constructor <;> intro hf x hx
  · obtain ⟨e⟩ := homotopyCategory_iso_of_areHomotopic h x
    exact IsKappaCompactObject.of_retract (retract_of_iso e.symm) (hf x hx)
  · obtain ⟨e⟩ := homotopyCategory_iso_of_areHomotopic h x
    exact IsKappaCompactObject.of_retract (retract_of_iso e) (hf x hx)

/-- Every mapping simplicial set of `prLKappaSimplicial κ` is a Kan complex. -/
instance kanComplex_prLKappaSimplicial_hom (κ : Cardinal.{u})
    (C D : prLKappaSimplicial.{u, v} κ) :
    (C ⟶[SSet.{max u v + 1}] D).KanComplex := by
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : (C.1 ⟶[SSet.{max u v + 1}] D.1).KanComplex := catInfinity.kanComplex_hom C.1 D.1
  refine kanComplex_vertexSpannedSubcomplex fun e ↦ ?_
  have h := areHomotopic_of_catInfinity_hom_edge e
  exact and_congr (preservesSmallColimits_iff_of_areHomotopic h)
    (preservesKappaCompact_iff_of_areHomotopic h)

/-- Every mapping simplicial set of `catRexKappaSimplicial κ` is a Kan complex. -/
instance kanComplex_catRexKappaSimplicial_hom (κ : Cardinal.{u})
    (C D : catRexKappaSimplicial.{u, w} κ) :
    (C ⟶[SSet.{w + 1}] D).KanComplex := by
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : (C.1 ⟶[SSet.{w + 1}] D.1).KanComplex := catInfinity.kanComplex_hom C.1 D.1
  refine kanComplex_vertexSpannedSubcomplex fun e ↦ ?_
  exact preservesKappaSmallColimits_iff_of_areHomotopic (areHomotopic_of_catInfinity_hom_edge e)

/-- `largePrLKappa κ` is a quasicategory. -/
instance quasicategory_largePrLKappa (κ : Cardinal.{u}) :
    (largePrLKappa.{u} κ : SSet.{u + 2}).Quasicategory := by
  let : (simplicialNerveFunctor.obj (prLKappaSimplicial.{u, u + 1} κ)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} (prLKappaSimplicial.{u, u + 1} κ))
      _ _ (kanComplex_prLKappaSimplicial_hom.{u, u + 1} κ)
  exact quasicategory_of_iso (prLKappaNerveIso.{u, u + 1} κ)

/-- `catRexKappa κ` is a quasicategory. -/
instance quasicategory_catRexKappa (κ : Cardinal.{u}) :
    (catRexKappa.{u, w} κ : SSet.{w + 1}).Quasicategory := by
  let : (simplicialNerveFunctor.obj (catRexKappaSimplicial.{u, w} κ)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{w + 1} (catRexKappaSimplicial.{u, w} κ))
      _ _ (kanComplex_catRexKappaSimplicial_hom.{u, w} κ)
  exact quasicategory_of_iso (catRexKappaNerveIso.{u, w} κ)

/-! ### Section 2: Functor-category restriction and full faithfulness of `θ` -/

/-- Full subcomplex of `Fun(C, D)` spanned by functors preserving `u`-small colimits and
`κ`-compact objects. -/
@[expose] def prLKappaFunSubcomplex (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory]
    (κ : Cardinal.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) fun z ↦
    let F := (C.functionSpaceVertexEquiv D).symm (HomotopyCategory.objEquiv z)
    PreservesSmallColimits.{u} F ∧
      ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
        IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x)

/-- Full subcomplex of `Fun(A, B)` spanned by functors preserving `κ`-small colimits. -/
@[expose] def kappaRexFunSubcomplex (A B : SSet.{u + 1}) [A.Quasicategory] [B.Quasicategory]
    (κ : Cardinal.{u}) : ((ihom A).obj B).Subcomplex :=
  fullSubcategory ((ihom A).obj B) fun z ↦
    PreservesKappaSmallColimits ((A.functionSpaceVertexEquiv B).symm (HomotopyCategory.objEquiv z)) κ

/-- Full subcomplex of `Fun(C, D)` spanned by `κ`-continuous functors. -/
@[expose] def kappaContinuousFunSubcomplex (C D : SSet.{u + 1}) [C.Quasicategory] [D.Quasicategory]
    (κ : Cardinal.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcategory ((ihom C).obj D) fun z ↦
    IsSmallKappaContinuous.{u + 1, u, u}
      ((C.functionSpaceVertexEquiv D).symm (HomotopyCategory.objEquiv z)) κ

/-- For a vertex predicate `P` on a quasicategory `X`, the equivalence core of
`fullSubcategory X P` is canonically isomorphic to the vertex-spanned subcomplex of
`equivalenceCore X` cut out by `P`. -/
def equivalenceCoreFullSubcategoryIso {X : SSet.{v}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) :
    (equivalenceCore (fullSubcategory X P : SSet.{v}) : SSet.{v}) ≅
      (vertexSpannedSubcomplex
        (X := (equivalenceCore X : SSet.{v}))
        (fun v ↦ P (HomotopyCategory.mk v.val)) : SSet.{v}) := by
  let : (fullSubcategory X P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  let F := fullSubcategory X P
  let E := equivalenceCore X
  let V := vertexSpannedSubcomplex (X := (E : SSet.{v})) (fun v ↦ P (HomotopyCategory.mk v.val))
  let toV : (equivalenceCore (F : SSet.{v}) : SSet.{v}) ⟶ V :=
    Subcomplex.lift (equivalenceCoreMap F.ι) (by
      rw [range_le_vertexSpannedSubcomplex_iff]
      intro t
      exact (mem_fullSubcategory_obj_zero P _).1 t.val.property)
  have hToV : toV ≫ V.ι ≫ E.ι = (equivalenceCore (F : SSet.{v})).ι ≫ F.ι := by
    rw [← Category.assoc, Subcomplex.lift_ι, equivalenceCoreMap_ι]
  have hRangeF : Subcomplex.range (V.ι ≫ E.ι) ≤ F := by
    refine range_le_fullSubcategory_of_vertices P (V.ι ≫ E.ι) fun t ↦ ?_
    exact (mem_vertexSpannedSubcomplex_zero_iff _ _).1 t.property
  let liftF : (V : SSet.{v}) ⟶ F := Subcomplex.lift (V.ι ≫ E.ι) hRangeF
  have hLiftF : liftF ≫ F.ι = V.ι ≫ E.ι := Subcomplex.lift_ι _ _
  have hRangeEC : Subcomplex.range liftF ≤ equivalenceCore (F : SSet.{v}) := by
    intro d _ ⟨x, hx⟩
    subst hx
    intro θ
    let eF := Edge.mk' ((F : SSet.{v}).map θ.op (liftF.app d x))
    have hMapEdge : (eF.map F.ι).edge = E.ι.app (op ⦋1⦌) (E.toSSet.map θ.op (V.ι.app d x)) := by
      change F.ι.app (op ⦋1⦌) ((F : SSet.{v}).map θ.op (liftF.app d x)) = _
      have h1 := ConcreteCategory.congr_hom (F.ι.naturality θ.op) (liftF.app d x)
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hLiftF d) x
      have h3 := ConcreteCategory.congr_hom (E.ι.naturality θ.op) (V.ι.app d x)
      exact h1.symm.trans ((congrArg (X.map θ.op) h2).trans h3)
    have hIsoX : IsIso (HomotopyCategory.homMk (eF.map F.ι)) := by
      have hMem : (eF.map F.ι).edge ∈ E.obj (op ⦋1⦌) := by
        rw [hMapEdge]
        exact (E.toSSet.map θ.op (V.ι.app d x)).property
      exact (edge_mem_equivalenceCore_iff_isIso_homMk (eF.map F.ι)).1 hMem
    obtain ⟨hFF⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    have hMapIso : IsIso ((mapHomotopyCategory F.ι).map (HomotopyCategory.homMk eF)) := by
      simpa only [mapHomotopyCategory_map_homMk] using hIsoX
    have hIsoF : IsIso (HomotopyCategory.homMk eF) :=
      ⟨hFF.preimage (inv ((mapHomotopyCategory F.ι).map (HomotopyCategory.homMk eF))),
        hFF.map_injective (by simp),
        hFF.map_injective (by simp)⟩
    exact edge_mem_equivalenceCore_iff.1 ((edge_mem_equivalenceCore_iff_isIso_homMk eF).2 hIsoF)
  let fromV : (V : SSet.{v}) ⟶ equivalenceCore (F : SSet.{v}) := Subcomplex.lift liftF hRangeEC
  have hFromV : fromV ≫ (equivalenceCore (F : SSet.{v})).ι ≫ F.ι = V.ι ≫ E.ι := by
    rw [← Category.assoc, Subcomplex.lift_ι, hLiftF]
  refine ⟨toV, fromV, ?_, ?_⟩
  · apply (cancel_mono ((equivalenceCore (F : SSet.{v})).ι ≫ F.ι)).1
    rw [Category.id_comp, Category.assoc, hFromV, hToV]
  · apply (cancel_mono (V.ι ≫ E.ι)).1
    rw [Category.id_comp, Category.assoc, hToV, hFromV]

private theorem equivalenceCoreFullSubcategoryIso_inv_ι {X : SSet.{v}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory) :
    let : (fullSubcategory X P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
    (equivalenceCoreFullSubcategoryIso P).inv ≫
      (equivalenceCore (fullSubcategory X P : SSet.{v})).ι ≫ (fullSubcategory X P).ι =
      (vertexSpannedSubcomplex
        (X := (equivalenceCore X : SSet.{v}))
        (fun v ↦ P (HomotopyCategory.mk v.val))).ι ≫ (equivalenceCore X).ι := by
  ext ⟨n⟩ x
  rfl

private theorem uncurry_app_zero {A X D : SSet.{v}} (f : X ⟶ (ihom A).obj D)
    (a : A _⦋0⦌) (x : X _⦋0⦌) :
    (uncurry f).app (op ⦋0⦌) (a, x) =
      ((A.functionSpaceVertexEquiv D).symm (f.app (op ⦋0⦌) x)).app (op ⦋0⦌) a := by
  let g : A ⟶ D := (A.functionSpaceVertexEquiv D).symm (f.app (op ⦋0⦌) x)
  have hgx : f.app (op ⦋0⦌) x = A.functionSpaceVertexEquiv D g := (Equiv.apply_symm_apply _ _).symm
  have h1 : SSet.yonedaEquiv.symm x ≫ f = SSet.yonedaEquiv.symm (A.functionSpaceVertexEquiv D g) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hgx]
  have h2 := congrArg (fun m : (Δ[0] : SSet.{v}) ⟶ (ihom A).obj D ↦
    (uncurry m).app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 0)) h1
  rw [uncurry_natural_left, uncurry_functionSpaceVertex] at h2
  have h0 : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{v}) _⦋0⦌) = stdSimplex.objMk OrderHom.id := by
    ext t; fin_cases t; rfl
  have hLeft : (A ◁ SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 0) = (a, x) := by
    change (a, (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = (a, x)
    congr 1
    rw [h0]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv x
  have hComp : (uncurry (SSet.yonedaEquiv.symm x ≫ f)).app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 0) =
      (uncurry f).app (op ⦋0⦌) (a, x) := by
    rw [uncurry_natural_left]
    change (uncurry f).app (op ⦋0⦌)
      ((A ◁ SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (a, stdSimplex.obj₀Equiv.symm 0)) = _
    rw [hLeft]
  rw [← uncurry_natural_left] at h2
  rw [hComp] at h2
  exact h2

/-- Restricting a functor in `prLKappaFunSubcomplex C D κ` to `kappaCompactObjects C κ` lifts
uniquely to `kappaRexFunSubcomplex (kappaCompactObjects C κ) (kappaCompactObjects D κ) κ`. -/
def restrictToCompact {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (κ : Cardinal.{u})
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ)
    (hD : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} D κ) :
    (prLKappaFunSubcomplex C D κ : SSet.{u + 1}) ⟶
      (@kappaRexFunSubcomplex.{u}
        (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})
        (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1})
        (quasicategory_kappaCompactObjects.{u, u + 1})
        (quasicategory_kappaCompactObjects.{u, u + 1}) κ : SSet.{u + 1}) := by
  let : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects.{u, u + 1}
  let : (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects.{u, u + 1}
  let A : SSet.{u + 1} := (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})
  let B : SSet.{u + 1} := (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1})
  let iC : A ⟶ C := (kappaCompactObjects.{u + 1, u, u} C κ).ι
  let iD : B ⟶ D := (kappaCompactObjects.{u + 1, u, u} D κ).ι
  let S := prLKappaFunSubcomplex C D κ
  let raw : (S : SSet.{u + 1}) ⟶ (ihom A).obj D := S.ι ≫ (pre iC).app D
  have hRangeB : Subcomplex.range (uncurry raw) ≤ kappaCompactObjects.{u + 1, u, u} D κ := by
    refine range_le_fullSubcategory_of_vertices _ (uncurry raw) ?_
    rintro ⟨a, v⟩
    obtain ⟨F, hF⟩ := (C.functionSpaceVertexEquiv D).surjective v.val
    have hvProp : PreservesSmallColimits.{u} F ∧
        ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x) := by
      have h0 := (mem_fullSubcategory_obj_zero _ _).1 v.property
      change PreservesSmallColimits.{u} ((C.functionSpaceVertexEquiv D).symm v.val) ∧
        ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ
            (((C.functionSpaceVertexEquiv D).symm v.val).app (op ⦋0⦌) x) at h0
      simpa only [← hF, Equiv.symm_apply_apply] using h0
    have hEval : (uncurry raw).app (op ⦋0⦌) (a, v) = F.app (op ⦋0⦌) (iC.app (op ⦋0⦌) a) := by
      rw [uncurry_app_zero]
      have hPre : raw.app (op ⦋0⦌) v = (A.functionSpaceVertexEquiv D) (iC ≫ F) := by
        change ((pre iC).app D).app (op ⦋0⦌) v.val = _
        rw [← hF, functionSpaceVertexEquiv_pre]
      rw [hPre, Equiv.symm_apply_apply]
      rfl
    rw [hEval]
    exact hvProp.2 _ ((mem_kappaCompactObjects_obj_zero _).1 a.property)
  let toB : (S : SSet.{u + 1}) ⟶ (ihom A).obj B := curry (Subcomplex.lift (uncurry raw) hRangeB)
  have hToB : toB ≫ (ihom A).map iD = raw := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  refine Subcomplex.lift toB (range_le_fullSubcategory_of_vertices _ toB fun v ↦ ?_)
  obtain ⟨F, hF⟩ := (C.functionSpaceVertexEquiv D).surjective v.val
  have hvProp : PreservesSmallColimits.{u} F ∧
      ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
        IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x) := by
    have h0 := (mem_fullSubcategory_obj_zero _ _).1 v.property
    change PreservesSmallColimits.{u} ((C.functionSpaceVertexEquiv D).symm v.val) ∧
      ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
        IsKappaCompactObject.{u + 1, u, u} κ
          (((C.functionSpaceVertexEquiv D).symm v.val).app (op ⦋0⦌) x) at h0
    simpa only [← hF, Equiv.symm_apply_apply] using h0
  let g : A ⟶ B := (A.functionSpaceVertexEquiv B).symm (toB.app (op ⦋0⦌) v)
  change PreservesKappaSmallColimits g κ
  have hgiD : g ≫ iD = iC ≫ F := by
    apply (A.functionSpaceVertexEquiv D).injective
    have h1 := congrArg (fun m : (S : SSet.{u + 1}) ⟶ (ihom A).obj D ↦ m.app (op ⦋0⦌) v) hToB
    change ((ihom A).map iD).app (op ⦋0⦌) (toB.app (op ⦋0⦌) v) = ((pre iC).app D).app (op ⦋0⦌) v.val at h1
    have hL : ((ihom A).map iD).app (op ⦋0⦌) (toB.app (op ⦋0⦌) v) =
        (A.functionSpaceVertexEquiv D) (g ≫ iD) := by
      have hg' : toB.app (op ⦋0⦌) v = (A.functionSpaceVertexEquiv B) g :=
        (Equiv.apply_symm_apply _ _).symm
      rw [hg']
      exact functionSpaceVertexEquiv_post g iD
    rw [← hL, h1, ← hF, functionSpaceVertexEquiv_pre]
  have hκ : κ.IsRegular := hC.2.1.isRegular
  refine (preservesKappaSmallColimits_iff_isColimitDiagram g κ).2 fun K hK c hc ↦ ?_
  rw [← isColimitDiagram_comp_kappaCompactObjects_ι_iff.{u, u + 1} hD.1.2 hκ hK (c ≫ g),
    Category.assoc, hgiD, ← Category.assoc]
  have hSmall : FunctorToTypes.Small.{u} K := small_of_isKappaSmall hκ hK
  exact hvProp.1 (c ≫ iC)
    ((isColimitDiagram_comp_kappaCompactObjects_ι_iff.{u, u + 1} hC.1.2 hκ hK c).2 hc)

/-- Defining equation of `restrictToCompact`: postcomposing with `iD` equals precomposing with
`iC`. -/
@[reassoc]
theorem restrictToCompact_ι_post {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (κ : Cardinal.{u})
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ)
    (hD : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} D κ) :
    restrictToCompact κ hC hD ≫
      (@kappaRexFunSubcomplex.{u}
        (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})
        (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1})
        (quasicategory_kappaCompactObjects.{u, u + 1})
        (quasicategory_kappaCompactObjects.{u, u + 1}) κ).ι ≫
      (ihom (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})).map
        (kappaCompactObjects.{u + 1, u, u} D κ).ι =
    (prLKappaFunSubcomplex C D κ).ι ≫
      (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D := by
  dsimp only [restrictToCompact]
  rw [Subcomplex.lift_ι_assoc]
  apply uncurry_injective
  rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]

/-- Every quasicategory with `u`-small `κ`-filtered colimits is idempotent complete (HTT Remark
5.3.1.10). -/
theorem isIdempotentComplete_of_hasSmallKappaFilteredColimits {D : SSet.{u + 1}} [D.Quasicategory]
    {κ : Cardinal.{u}} (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ) :
    IsIdempotentComplete D :=
  HasKappaFilteredColimitsIn.isIdempotentComplete.{u + 1, u, u}
    ⟨hD.quasicategory, hD.isRegular, fun {I} hI p ↦ by
      let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj I) := fun _ ↦
        small_of_injective (f := ULift.down) ULift.down_injective
      exact hD.exists_colimit ((isKappaFiltered_iff_shared _ _).2
        ((isKappaFiltered_ulift_iff I κ).2 ((isKappaFiltered_iff_shared _ _).1 hI))) p⟩

/-- `IsKappaCompactObject` is invariant under categorical equivalences (both directions). -/
theorem isKappaCompactObject_iff_of_categoricalEquivalences {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    {e : C ⟶ D} (he : categoricalEquivalences e) (x : C _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} κ (e.app (op ⦋0⦌) x) ↔
      IsKappaCompactObject.{u + 1, u, u} κ x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ isKappaCompactObject_of_categoricalEquivalences he hx⟩
  obtain ⟨s, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hs1 : AreHomotopic (e ≫ s) (𝟙 C) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h1
  have hsCat : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, h2, h1⟩
  have hx' : IsKappaCompactObject.{u + 1, u, u} κ ((e ≫ s).app (op ⦋0⦌) x) :=
    isKappaCompactObject_of_categoricalEquivalences hsCat hx
  obtain ⟨iso⟩ := homotopyCategory_iso_of_areHomotopic hs1 x
  exact IsKappaCompactObject.of_retract (retract_of_iso iso.symm) hx'

/-- A categorical equivalence `e : C ⟶ D` restricts to a categorical equivalence between the full
subcategories of `κ`-compact objects. -/
theorem exists_kappaCompactObjects_map_of_categoricalEquivalences {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    {e : C ⟶ D} (he : categoricalEquivalences e) :
    ∃ eK : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) ⟶
        (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1}),
      eK ≫ (kappaCompactObjects.{u + 1, u, u} D κ).ι =
        (kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ e ∧
      categoricalEquivalences eK := by
  let eK : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) ⟶
      (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1}) :=
    Subcomplex.lift ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ e)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦
        isKappaCompactObject_of_categoricalEquivalences he
          ((mem_kappaCompactObjects_obj_zero _).1 x.property))
  have comm : eK ≫ (kappaCompactObjects.{u + 1, u, u} D κ).ι =
      (kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ e := Subcomplex.lift_ι _ _
  refine ⟨eK, comm, ?_⟩
  exact categoricalEquivalence_of_fullSubcategory_square _ _ e he eK comm
    (fun x hx ↦ (isKappaCompactObject_iff_of_categoricalEquivalences he x).1 hx)
    (fun iso hy ↦ IsKappaCompactObject.of_retract (retract_of_iso iso) hy)

/-- Restriction from `κ`-continuous functors `C ⟶ D` to all functors `C^κ ⟶ D` is a categorical
equivalence whenever `C` is `κ`-accessible and `D` admits `u`-small `κ`-filtered colimits. -/
theorem categoricalEquivalences_kappaContinuous_restriction_compactObjects
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ)
    (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ) :
    categoricalEquivalences
      ((kappaContinuousFunSubcomplex C D κ).ι ≫
        (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D) := by
  have hκ : κ.IsRegular := hC.1.isRegular
  obtain ⟨_, C₀, hC₀, e, he⟩ := isIndKappaAccessible_iff.2 hC
  let : C₀.Quasicategory := hC₀
  let I : SSet.{u + 1} := (indObjects C₀ κ : SSet.{u + 1})
  let : I.Quasicategory := inferInstance
  let j : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ I := indYonedaEmbedding C₀ κ hκ
  let jK : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ (compactIndObjects C₀ κ : SSet.{u + 1}) :=
    printedCompactIndYoneda C₀ hκ
  have hjFactor : jK ≫ (compactIndObjects C₀ κ).ι = j := by
    rw [printedCompactIndYoneda_ι, ← indYonedaEmbedding_eq_printedIndYoneda]
  have hICont : HasSmallKappaFilteredColimits.{u + 1, u, u} I κ :=
    hasSmallKappaFilteredColimits_indObjects C₀ hκ
  let FCont := functorsPreservingColimits (smallKappaFilteredShapes.{u, u, u + 1} κ) I D
  have hSubEq : FCont = kappaContinuousFunSubcomplex I D κ := by
    ext d x
    have hMem (z : ((ihom I).obj D) _⦋0⦌) :
        z ∈ FCont.obj (op ⦋0⦌) ↔ z ∈ (kappaContinuousFunSubcomplex I D κ).obj (op ⦋0⦌) := by
      obtain ⟨f, rfl⟩ := (I.functionSpaceVertexEquiv D).surjective z
      dsimp only [FCont, kappaContinuousFunSubcomplex]
      rw [functionSpaceVertexEquiv_mem_functorsPreservingColimits,
        mem_fullSubcategory_obj_zero]
      change PreservesColimitsIndexedBy _ f ↔
        IsSmallKappaContinuous.{u + 1, u, u}
          ((I.functionSpaceVertexEquiv D).symm ((I.functionSpaceVertexEquiv D) f)) κ
      rw [Equiv.symm_apply_apply]
      exact preservesColimitsIndexedBy_smallKappaFilteredShapes_iff hICont f
    dsimp only [FCont, kappaContinuousFunSubcomplex, functorsPreservingColimits]
    simp only [mem_fullSubcategory_obj]
    refine forall_congr' fun v ↦ ?_
    have h0 := hMem (((ihom I).obj D).map v.op x)
    dsimp only [FCont, kappaContinuousFunSubcomplex, functorsPreservingColimits] at h0
    rwa [mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero] at h0
  have hResInd : categoricalEquivalences
      ((kappaContinuousFunSubcomplex I D κ).ι ≫ (pre j).app D) := by
    rw [← hSubEq]
    exact categoricalEquivalences_indYonedaRestriction C₀ hκ hD
  have hPreIdem : categoricalEquivalences ((pre jK).app D) := by
    have hIC : IsIdempotentCompletion jK := printedCompactIndYoneda_isIdempotentCompletion C₀ hκ
    let : ((SSet.uliftFunctor.{u + 1, u}).obj C₀).Quasicategory :=
      (quasicategory_ulift_iff C₀).2 inferInstance
    let : (compactIndObjects C₀ κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    exact (isCategoricalEquivalence_pre_idempotentCompletion jK hIC.isFullyFaithful
      hIC.isIdempotentComplete (isIdempotentComplete_of_hasSmallKappaFilteredColimits hD)
      hIC.retractDense).categoricalEquivalences
  have hResIndK : categoricalEquivalences
      ((kappaContinuousFunSubcomplex I D κ).ι ≫ (pre (compactIndObjects C₀ κ).ι).app D) := by
    have hComp : ((kappaContinuousFunSubcomplex I D κ).ι ≫ (pre (compactIndObjects C₀ κ).ι).app D) ≫
        (pre jK).app D = (kappaContinuousFunSubcomplex I D κ).ι ≫ (pre j).app D := by
      rw [Category.assoc, ← pre_comp_app, hjFactor]
    exact categoricalEquivalences.of_postcomp _ _ hPreIdem (hComp.symm ▸ hResInd)
  obtain ⟨eK, heKComm, heK⟩ := exists_kappaCompactObjects_map_of_categoricalEquivalences (κ := κ) he
  have hPreE : categoricalEquivalences ((pre e).app D) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he).functorSimplicialSet_precomp D)
  have hPreEK : categoricalEquivalences ((pre eK).app D) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eK heK).functorSimplicialSet_precomp D)
  have hContPreIff (f : C ⟶ D) :
      IsSmallKappaContinuous.{u + 1, u, u} (e ≫ f) κ ↔ IsSmallKappaContinuous.{u + 1, u, u} f κ := by
    constructor
    · intro hef
      refine ⟨hC.1, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
      obtain ⟨s, hs1, hs2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
      have hs2' : AreHomotopic (s ≫ e) (𝟙 C) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs2
      have hsCat : categoricalEquivalences s :=
        (categoricalEquivalences_iff_exists_inverse s).2 ⟨e, hs2, hs1⟩
      have hcs : IsColimitDiagram (c ≫ s) :=
        (isColimitDiagram_comp_iff_of_categoricalEquivalences hsCat c).2 hc
      have hcs' : IsColimitDiagram ((c ≫ s) ≫ (e ≫ f)) := hef.preserves_colimit hK (c ≫ s) hcs
      have hHom : AreHomotopic ((s ≫ e) ≫ f) f := by
        simpa only [Category.id_comp] using hs2'.comp_right f
      rw [Category.assoc, ← Category.assoc s e f] at hcs'
      exact (isColimitDiagram_comp_iff_of_areHomotopic hHom c).1 hcs'
    · intro hf
      refine ⟨hICont, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
      rw [← Category.assoc]
      exact hf.preserves_colimit hK (c ≫ e)
        ((isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc)
  have hContSat : ∀ {x y : ((ihom I).obj D).HomotopyCategory}, (x ≅ y) →
      IsSmallKappaContinuous.{u + 1, u, u}
        ((I.functionSpaceVertexEquiv D).symm (HomotopyCategory.objEquiv y)) κ →
      IsSmallKappaContinuous.{u + 1, u, u}
        ((I.functionSpaceVertexEquiv D).symm (HomotopyCategory.objEquiv x)) κ := by
    intro x y iso hy
    let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
    obtain ⟨f, hf⟩ := (I.functionSpaceVertexEquiv D).surjective (HomotopyCategory.objEquiv x)
    obtain ⟨g, hg⟩ := (I.functionSpaceVertexEquiv D).surjective (HomotopyCategory.objEquiv y)
    have hHom : AreHomotopic f g := (areHomotopic_iff_nonempty_iso f g).2 ⟨by
      have hx : HomotopyCategory.mk ((I.functionSpaceVertexEquiv D) f) = x := by
        rw [hf]; exact Equiv.symm_apply_apply HomotopyCategory.objEquiv x
      have hy' : HomotopyCategory.mk ((I.functionSpaceVertexEquiv D) g) = y := by
        rw [hg]; exact Equiv.symm_apply_apply HomotopyCategory.objEquiv y
      exact eqToIso hx ≪≫ iso ≪≫ eqToIso hy'.symm⟩
    have hy' : IsSmallKappaContinuous.{u + 1, u, u} g κ := by
      simpa only [← hg, Equiv.symm_apply_apply] using hy
    have hf' : IsSmallKappaContinuous.{u + 1, u, u} f κ :=
      ⟨hy'.domain, hy'.codomain, fun hK c hc ↦
        (isColimitDiagram_comp_iff_of_areHomotopic hHom c).2 (hy'.preserves_colimit hK c hc)⟩
    simpa only [← hf, Equiv.symm_apply_apply] using hf'
  let preCont : (kappaContinuousFunSubcomplex C D κ : SSet.{u + 1}) ⟶
      (kappaContinuousFunSubcomplex I D κ : SSet.{u + 1}) :=
    Subcomplex.lift ((kappaContinuousFunSubcomplex C D κ).ι ≫ (pre e).app D)
      (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
        obtain ⟨f, hf⟩ := (C.functionSpaceVertexEquiv D).surjective v.val
        have hv : IsSmallKappaContinuous.{u + 1, u, u} f κ := by
          have h0 := (mem_fullSubcategory_obj_zero _ _).1 v.property
          change IsSmallKappaContinuous.{u + 1, u, u}
            ((C.functionSpaceVertexEquiv D).symm v.val) κ at h0
          simpa only [← hf, Equiv.symm_apply_apply] using h0
        have hApp : ((pre e).app D).app (op ⦋0⦌) v.val = (I.functionSpaceVertexEquiv D) (e ≫ f) := by
          rw [← hf, functionSpaceVertexEquiv_pre]
        change IsSmallKappaContinuous.{u + 1, u, u}
          ((I.functionSpaceVertexEquiv D).symm (((pre e).app D).app (op ⦋0⦌) v.val)) κ
        rw [hApp, Equiv.symm_apply_apply]
        exact (hContPreIff f).2 hv)
  have hPreContComm : preCont ≫ (kappaContinuousFunSubcomplex I D κ).ι =
      (kappaContinuousFunSubcomplex C D κ).ι ≫ (pre e).app D := Subcomplex.lift_ι _ _
  have hPreContCat : categoricalEquivalences preCont := by
    let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
    let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
    refine categoricalEquivalence_of_fullSubcategory_square _ _ ((pre e).app D) hPreE preCont
      hPreContComm (fun x hx ↦ ?_) hContSat
    obtain ⟨f, rfl⟩ := (C.functionSpaceVertexEquiv D).surjective x
    change IsSmallKappaContinuous.{u + 1, u, u}
      ((C.functionSpaceVertexEquiv D).symm ((C.functionSpaceVertexEquiv D) f)) κ
    rw [Equiv.symm_apply_apply]
    change IsSmallKappaContinuous.{u + 1, u, u}
      ((I.functionSpaceVertexEquiv D).symm (((pre e).app D).app (op ⦋0⦌) ((C.functionSpaceVertexEquiv D) f))) κ at hx
    rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply] at hx
    exact (hContPreIff f).1 hx
  have hSq : ((kappaContinuousFunSubcomplex C D κ).ι ≫
      (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D) ≫ (pre eK).app D =
      preCont ≫ ((kappaContinuousFunSubcomplex I D κ).ι ≫
        (pre (kappaCompactObjects.{u + 1, u, u} I κ).ι).app D) := by
    rw [Category.assoc, ← pre_comp_app, heKComm, pre_comp_app,
      ← Category.assoc, ← hPreContComm, Category.assoc]
  exact categoricalEquivalences.of_postcomp _ _ hPreEK
    (hSq.symm ▸ categoricalEquivalences.comp_mem _ _ hPreContCat hResIndK)

/-- **Core categorical equivalence for HTT Proposition 5.5.7.8(1):**
For `κ`-compactly generated `C, D : SSet.{u + 1}`, restriction to `κ`-compact objects induces a
categorical equivalence `prLKappaFunSubcomplex C D κ ⟶ kappaRexFunSubcomplex C^κ D^κ κ`. -/
theorem categoricalEquivalences_restrictToCompact
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ)
    (hD : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} D κ) :
    categoricalEquivalences (restrictToCompact κ hC hD) := by
  have hκ : κ.IsRegular := hC.2.1.isRegular
  let : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects.{u, u + 1}
  let : (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects.{u, u + 1}
  let A : SSet.{u + 1} := (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})
  let B : SSet.{u + 1} := (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1})
  let iC : A ⟶ C := (kappaCompactObjects.{u + 1, u, u} C κ).ι
  let iD : B ⟶ D := (kappaCompactObjects.{u + 1, u, u} D κ).ι
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : ((ihom A).obj D).Quasicategory := functorSimplicialSet_quasicategory A D
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  let Cont := kappaContinuousFunSubcomplex C D κ
  let : (Cont : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let FRes : (Cont : SSet.{u + 1}) ⟶ (ihom A).obj D := Cont.ι ≫ (pre iC).app D
  have hFRes : categoricalEquivalences FRes :=
    categoricalEquivalences_kappaContinuous_restriction_compactObjects hC.2 hD.2.1
  let Q : ObjectProperty ((ihom A).obj D).HomotopyCategory := fun z ↦
    let g := (A.functionSpaceVertexEquiv D).symm (HomotopyCategory.objEquiv z)
    (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (g.app (op ⦋0⦌) a)) ∧
      PreservesKappaSmallColimits g κ
  let QSub := fullSubcategory ((ihom A).obj D) Q
  let Rex := kappaRexFunSubcomplex A B κ
  have hRexToQRange : Subcomplex.range (Rex.ι ≫ (ihom A).map iD) ≤ QSub := by
    refine range_le_fullSubcategory_of_vertices Q _ fun v ↦ ?_
    obtain ⟨g, hg⟩ := (A.functionSpaceVertexEquiv B).surjective v.val
    have hv : PreservesKappaSmallColimits g κ := by
      have h0 := (mem_fullSubcategory_obj_zero _ _).1 v.property
      change PreservesKappaSmallColimits ((A.functionSpaceVertexEquiv B).symm v.val) κ at h0
      simpa only [← hg, Equiv.symm_apply_apply] using h0
    have hApp : ((ihom A).map iD).app (op ⦋0⦌) v.val = (A.functionSpaceVertexEquiv D) (g ≫ iD) := by
      rw [← hg]; exact functionSpaceVertexEquiv_post g iD
    change (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
        (((A.functionSpaceVertexEquiv D).symm (((ihom A).map iD).app (op ⦋0⦌) v.val)).app (op ⦋0⦌) a)) ∧
      PreservesKappaSmallColimits
        ((A.functionSpaceVertexEquiv D).symm (((ihom A).map iD).app (op ⦋0⦌) v.val)) κ
    rw [hApp, Equiv.symm_apply_apply]
    refine ⟨fun a ↦ (mem_kappaCompactObjects_obj_zero _).1 (g.app (op ⦋0⦌) a).property, ?_⟩
    refine (preservesKappaSmallColimits_iff_isColimitDiagram (g ≫ iD) κ).2 fun K hK c hc ↦ ?_
    rw [← Category.assoc]
    exact (isColimitDiagram_comp_kappaCompactObjects_ι_iff.{u, u + 1} hD.1.2 hκ hK (c ≫ g)).2
      ((preservesKappaSmallColimits_iff_isColimitDiagram g κ).1 hv hK c hc)
  let rexToQ : (Rex : SSet.{u + 1}) ⟶ QSub := Subcomplex.lift (Rex.ι ≫ (ihom A).map iD) hRexToQRange
  have hQToB : Subcomplex.range (uncurry QSub.ι) ≤ kappaCompactObjects.{u + 1, u, u} D κ := by
    refine range_le_fullSubcategory_of_vertices _ (uncurry QSub.ι) ?_
    rintro ⟨a, v⟩
    obtain ⟨g, hg⟩ := (A.functionSpaceVertexEquiv D).surjective v.val
    have hv : (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (g.app (op ⦋0⦌) a)) ∧
        PreservesKappaSmallColimits g κ := by
      have h0 := (mem_fullSubcategory_obj_zero Q _).1 v.property
      change (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
          (((A.functionSpaceVertexEquiv D).symm v.val).app (op ⦋0⦌) a)) ∧
        PreservesKappaSmallColimits ((A.functionSpaceVertexEquiv D).symm v.val) κ at h0
      simpa only [← hg, Equiv.symm_apply_apply] using h0
    have hEval : (uncurry QSub.ι).app (op ⦋0⦌) (a, v) = g.app (op ⦋0⦌) a := by
      rw [uncurry_app_zero]
      change ((A.functionSpaceVertexEquiv D).symm v.val).app (op ⦋0⦌) a = _
      rw [← hg, Equiv.symm_apply_apply]
    rw [hEval]
    exact hv.1 a
  let qToAB : (QSub : SSet.{u + 1}) ⟶ (ihom A).obj B := curry (Subcomplex.lift (uncurry QSub.ι) hQToB)
  have hqToAB : qToAB ≫ (ihom A).map iD = QSub.ι := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  let qToRex : (QSub : SSet.{u + 1}) ⟶ Rex :=
    Subcomplex.lift qToAB (range_le_fullSubcategory_of_vertices _ qToAB fun v ↦ by
      obtain ⟨g, hg⟩ := (A.functionSpaceVertexEquiv D).surjective v.val
      have hv : (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (g.app (op ⦋0⦌) a)) ∧
          PreservesKappaSmallColimits g κ := by
        have h0 := (mem_fullSubcategory_obj_zero Q _).1 v.property
        change (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
            (((A.functionSpaceVertexEquiv D).symm v.val).app (op ⦋0⦌) a)) ∧
          PreservesKappaSmallColimits ((A.functionSpaceVertexEquiv D).symm v.val) κ at h0
        simpa only [← hg, Equiv.symm_apply_apply] using h0
      let gB : A ⟶ B := (A.functionSpaceVertexEquiv B).symm (qToAB.app (op ⦋0⦌) v)
      change PreservesKappaSmallColimits gB κ
      have hgBiD : gB ≫ iD = g := by
        apply (A.functionSpaceVertexEquiv D).injective
        have h1 := congrArg (fun m : (QSub : SSet.{u + 1}) ⟶ (ihom A).obj D ↦ m.app (op ⦋0⦌) v) hqToAB
        have hL : ((ihom A).map iD).app (op ⦋0⦌) (qToAB.app (op ⦋0⦌) v) =
            (A.functionSpaceVertexEquiv D) (gB ≫ iD) := by
          have hg' : qToAB.app (op ⦋0⦌) v = (A.functionSpaceVertexEquiv B) gB :=
            (Equiv.apply_symm_apply _ _).symm
          rw [hg']
          exact functionSpaceVertexEquiv_post gB iD
        exact hL.symm.trans (h1.trans hg.symm)
      refine (preservesKappaSmallColimits_iff_isColimitDiagram gB κ).2 fun K hK c hc ↦ ?_
      rw [← isColimitDiagram_comp_kappaCompactObjects_ι_iff.{u, u + 1} hD.1.2 hκ hK (c ≫ gB),
        Category.assoc, hgBiD]
      exact (preservesKappaSmallColimits_iff_isColimitDiagram g κ).1 hv.2 hK c hc)
  have hIsoRexQ : IsIso rexToQ := by
    refine ⟨qToRex, ?_, ?_⟩
    · apply (cancel_mono (Rex.ι ≫ (ihom A).map iD)).1
      rw [Category.id_comp, Category.assoc, ← Category.assoc qToRex, Subcomplex.lift_ι, hqToAB,
        Subcomplex.lift_ι]
    · apply (cancel_mono QSub.ι).1
      rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
        hqToAB]
  let P : ObjectProperty (Cont : SSet.{u + 1}).HomotopyCategory := fun z ↦
    Q (HomotopyCategory.mk (FRes.app (op ⦋0⦌) (HomotopyCategory.objEquiv z)))
  let PSub := fullSubcategory (Cont : SSet.{u + 1}) P
  have hQSat : ∀ {x y : ((ihom A).obj D).HomotopyCategory}, (x ≅ y) → Q y → Q x := by
    intro x y iso hy
    obtain ⟨f, hf⟩ := (A.functionSpaceVertexEquiv D).surjective (HomotopyCategory.objEquiv x)
    obtain ⟨g, hg⟩ := (A.functionSpaceVertexEquiv D).surjective (HomotopyCategory.objEquiv y)
    have hHom : AreHomotopic f g := (areHomotopic_iff_nonempty_iso f g).2 ⟨by
      have hx : HomotopyCategory.mk ((A.functionSpaceVertexEquiv D) f) = x := by
        rw [hf]; exact Equiv.symm_apply_apply HomotopyCategory.objEquiv x
      have hy' : HomotopyCategory.mk ((A.functionSpaceVertexEquiv D) g) = y := by
        rw [hg]; exact Equiv.symm_apply_apply HomotopyCategory.objEquiv y
      exact eqToIso hx ≪≫ iso ≪≫ eqToIso hy'.symm⟩
    have hy' : (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (g.app (op ⦋0⦌) a)) ∧
        PreservesKappaSmallColimits g κ := by
      simpa only [Q, ← hg, Equiv.symm_apply_apply] using hy
    have hf' : (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) a)) ∧
        PreservesKappaSmallColimits f κ :=
      ⟨fun a ↦ by
          obtain ⟨e⟩ := homotopyCategory_iso_of_areHomotopic hHom a
          exact IsKappaCompactObject.of_retract (retract_of_iso e) (hy'.1 a),
        (preservesKappaSmallColimits_iff_of_areHomotopic hHom).2 hy'.2⟩
    simpa only [Q, ← hf, Equiv.symm_apply_apply] using hf'
  let pToQ : (PSub : SSet.{u + 1}) ⟶ QSub :=
    Subcomplex.lift (PSub.ι ≫ FRes)
      (range_le_fullSubcategory_of_vertices Q _ fun v ↦
        (mem_fullSubcategory_obj_zero P _).1 v.property)
  have hPToQCat : categoricalEquivalences pToQ :=
    categoricalEquivalence_of_fullSubcategory_square P Q FRes hFRes pToQ
      (Subcomplex.lift_ι _ _) (fun _ hx ↦ hx) hQSat
  let LSub := prLKappaFunSubcomplex C D κ
  have hPChar (F : C ⟶ D) :
      (IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
        (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ ((iC ≫ F).app (op ⦋0⦌) a)) ∧
        PreservesKappaSmallColimits (iC ≫ F) κ) ↔
      (PreservesSmallColimits.{u} F ∧
        ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x)) := by
    rw [hC.1.preservesSmallColimits_iff.{u, u + 1} hC.2 F]
    constructor
    · rintro ⟨hCont, hComp, hRex⟩
      refine ⟨⟨hCont, hRex⟩, fun x hx ↦ hComp ⟨x, (mem_kappaCompactObjects_obj_zero _).2 hx⟩⟩
    · rintro ⟨⟨hCont, hRex⟩, hComp⟩
      exact ⟨hCont, fun a ↦ hComp a.val ((mem_kappaCompactObjects_obj_zero _).1 a.property), hRex⟩
  have hLInCont : Subcomplex.range LSub.ι ≤ Cont :=
    range_le_fullSubcategory_of_vertices _ LSub.ι fun v ↦ by
      obtain ⟨F, hf⟩ := (C.functionSpaceVertexEquiv D).surjective v.val
      have hv : PreservesSmallColimits.{u} ((C.functionSpaceVertexEquiv D).symm v.val) ∧
          ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
            IsKappaCompactObject.{u + 1, u, u} κ
              (((C.functionSpaceVertexEquiv D).symm v.val).app (op ⦋0⦌) x) :=
        (mem_fullSubcategory_obj_zero _ _).1 v.property
      have hv' : PreservesSmallColimits.{u} F ∧
          ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
            IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x) := by
        simpa only [← hf, Equiv.symm_apply_apply] using hv
      have hContF : IsSmallKappaContinuous.{u + 1, u, u} F κ := ((hPChar F).2 hv').1
      change IsSmallKappaContinuous.{u + 1, u, u} ((C.functionSpaceVertexEquiv D).symm v.val) κ
      simpa only [← hf, Equiv.symm_apply_apply] using hContF
  let lToCont : (LSub : SSet.{u + 1}) ⟶ Cont := Subcomplex.lift LSub.ι hLInCont
  let lToP : (LSub : SSet.{u + 1}) ⟶ PSub :=
    Subcomplex.lift lToCont (range_le_fullSubcategory_of_vertices P lToCont fun v ↦ by
      obtain ⟨F, hf⟩ := (C.functionSpaceVertexEquiv D).surjective v.val
      have hv : PreservesSmallColimits.{u} ((C.functionSpaceVertexEquiv D).symm v.val) ∧
          ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
            IsKappaCompactObject.{u + 1, u, u} κ
              (((C.functionSpaceVertexEquiv D).symm v.val).app (op ⦋0⦌) x) :=
        (mem_fullSubcategory_obj_zero _ _).1 v.property
      have hv' : PreservesSmallColimits.{u} F ∧
          ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
            IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x) := by
        simpa only [← hf, Equiv.symm_apply_apply] using hv
      have hQ' := ((hPChar F).2 hv').2
      have hApp : FRes.app (op ⦋0⦌) (lToCont.app (op ⦋0⦌) v) =
          (A.functionSpaceVertexEquiv D) (iC ≫ F) := by
        change ((pre iC).app D).app (op ⦋0⦌) v.val = _
        rw [← hf, functionSpaceVertexEquiv_pre]
      change (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
          (((A.functionSpaceVertexEquiv D).symm (FRes.app (op ⦋0⦌) (lToCont.app (op ⦋0⦌) v))).app (op ⦋0⦌) a)) ∧
        PreservesKappaSmallColimits
          ((A.functionSpaceVertexEquiv D).symm (FRes.app (op ⦋0⦌) (lToCont.app (op ⦋0⦌) v))) κ
      rw [hApp, Equiv.symm_apply_apply]
      exact hQ')
  let pToL : (PSub : SSet.{u + 1}) ⟶ LSub :=
    Subcomplex.lift (PSub.ι ≫ Cont.ι) (range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      obtain ⟨F, hf⟩ := (C.functionSpaceVertexEquiv D).surjective v.val.val
      have hContF : IsSmallKappaContinuous.{u + 1, u, u} F κ := by
        have h0 : IsSmallKappaContinuous.{u + 1, u, u} ((C.functionSpaceVertexEquiv D).symm v.val.val) κ :=
          (mem_fullSubcategory_obj_zero _ _).1 v.val.property
        simpa only [← hf, Equiv.symm_apply_apply] using h0
      have hQF : (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ ((iC ≫ F).app (op ⦋0⦌) a)) ∧
          PreservesKappaSmallColimits (iC ≫ F) κ := by
        have h0 : (∀ a : A _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ
            (((A.functionSpaceVertexEquiv D).symm (FRes.app (op ⦋0⦌) v.val)).app (op ⦋0⦌) a)) ∧
          PreservesKappaSmallColimits ((A.functionSpaceVertexEquiv D).symm (FRes.app (op ⦋0⦌) v.val)) κ :=
          (mem_fullSubcategory_obj_zero P _).1 v.property
        have hApp : FRes.app (op ⦋0⦌) v.val = (A.functionSpaceVertexEquiv D) (iC ≫ F) := by
          change ((pre iC).app D).app (op ⦋0⦌) v.val.val = _
          rw [← hf, functionSpaceVertexEquiv_pre]
        rw [hApp, Equiv.symm_apply_apply] at h0
        exact h0
      have hvL := (hPChar F).1 ⟨hContF, hQF⟩
      change PreservesSmallColimits.{u} ((C.functionSpaceVertexEquiv D).symm v.val.val) ∧
        ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ
            (((C.functionSpaceVertexEquiv D).symm v.val.val).app (op ⦋0⦌) x)
      simpa only [← hf, Equiv.symm_apply_apply] using hvL)
  have hIsoLP : IsIso lToP := by
    refine ⟨pToL, ?_, ?_⟩
    · apply (cancel_mono LSub.ι).1
      rw [Category.id_comp, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
        Subcomplex.lift_ι]
    · apply (cancel_mono (PSub.ι ≫ Cont.ι)).1
      rw [Category.id_comp, Category.assoc, ← Category.assoc lToP, Subcomplex.lift_ι,
        Subcomplex.lift_ι, Subcomplex.lift_ι]
  have hFactor : restrictToCompact κ hC hD ≫ rexToQ = lToP ≫ pToQ := by
    apply (cancel_mono QSub.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι,
      restrictToCompact_ι_post, ← Category.assoc, ← Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι]
  exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences.of_isIso rexToQ)
    (hFactor.symm ▸ categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso lToP) hPToQCat)

/-! ### Section 3: The simplicial functor `θ^Δ`, its nerve `θ`, and Clause (1) -/

private def vertexSpannedSubcomplexIsoOfIso {X Y : SSet.{v}} (e : X ≅ Y)
    {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop}
    (h : ∀ x, P x ↔ Q (e.hom.app (op ⦋0⦌) x)) :
    (vertexSpannedSubcomplex P : SSet.{v}) ≅ (vertexSpannedSubcomplex Q : SSet.{v}) := by
  let f : (vertexSpannedSubcomplex P : SSet.{v}) ⟶ (vertexSpannedSubcomplex Q : SSet.{v}) :=
    Subcomplex.lift ((vertexSpannedSubcomplex P).ι ≫ e.hom)
      ((range_le_vertexSpannedSubcomplex_iff Q _).2 fun x ↦
        (h x.val).1 ((mem_vertexSpannedSubcomplex_zero_iff P _).1 x.2))
  let g : (vertexSpannedSubcomplex Q : SSet.{v}) ⟶ (vertexSpannedSubcomplex P : SSet.{v}) :=
    Subcomplex.lift ((vertexSpannedSubcomplex Q).ι ≫ e.inv)
      ((range_le_vertexSpannedSubcomplex_iff P _).2 fun y ↦ (h _).2 (by
        change Q ((e.inv ≫ e.hom).app (op ⦋0⦌) y.val)
        rw [e.inv_hom_id]
        exact (mem_vertexSpannedSubcomplex_zero_iff Q _).1 y.2))
  exact ⟨f, g,
    (cancel_mono ((vertexSpannedSubcomplex P).ι ≫ e.hom)).1 (by
      rw [Category.id_comp, Category.assoc, ← Category.assoc g, Subcomplex.lift_ι,
        Category.assoc, e.inv_hom_id, Category.comp_id, Subcomplex.lift_ι]),
    (cancel_mono ((vertexSpannedSubcomplex Q).ι ≫ e.inv)).1 (by
      rw [Category.id_comp, Category.assoc, ← Category.assoc f, Subcomplex.lift_ι,
        Category.assoc, e.hom_inv_id, Category.comp_id, Subcomplex.lift_ι])⟩

private theorem vertexSpannedSubcomplexIsoOfIso_hom_ι {X Y : SSet.{v}} (e : X ≅ Y)
    {P : X _⦋0⦌ → Prop} {Q : Y _⦋0⦌ → Prop}
    (h : ∀ x, P x ↔ Q (e.hom.app (op ⦋0⦌) x)) :
    (vertexSpannedSubcomplexIsoOfIso e h).hom ≫ (vertexSpannedSubcomplex Q).ι =
      (vertexSpannedSubcomplex P).ι ≫ e.hom := by
  ext ⟨n⟩ x
  rfl

private def uliftVertexSpannedSubcomplexIso {Y : SSet.{v}} (Q : Y _⦋0⦌ → Prop) :
    (vertexSpannedSubcomplex (X := (SSet.uliftFunctor.{v + 1, v}).obj Y)
      (fun u : ((SSet.uliftFunctor.{v + 1, v}).obj Y) _⦋0⦌ ↦ Q u.down) : SSet.{v + 1}) ≅
    (SSet.uliftFunctor.{v + 1, v}).obj (vertexSpannedSubcomplex Q : SSet.{v}) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ ULift.up ⟨x.val.down, fun i ↦ x.property i⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun y ↦ ⟨ULift.up y.down.val, fun i ↦ y.down.property i⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Generic isomorphism identifying a vertex-spanned subcomplex of `C ⟶[SSet] D` (in
`catInfinitySimplicial`) with `ulift (equivalenceCore (fullSubcategory Fun(C, D) P))`. -/
private def catInfinityHomSubcomplexIso {C D : SmallQuasicategory.{v}}
    [C.1.Quasicategory] [D.1.Quasicategory]
    (R : (C.1 ⟶ D.1) → Prop) :
    (vertexSpannedSubcomplex
      (X := (C ⟶[SSet.{v + 1}] D))
      (fun w ↦ R (catInfinity.homVertexEquiv C D w)) : SSet.{v + 1}) ≅
      (SSet.uliftFunctor.{v + 1, v}).obj
        (equivalenceCore
          (fullSubcategory ((ihom C.1).obj D.1)
            (fun z ↦ R ((C.1.functionSpaceVertexEquiv D.1).symm (HomotopyCategory.objEquiv z))) : SSet.{v}) : SSet.{v}) := by
  letI : ((ihom C.1).obj D.1).Quasicategory := functorSimplicialSet_quasicategory C.1 D.1
  let P : ObjectProperty ((ihom C.1).obj D.1).HomotopyCategory := fun z ↦
    R ((C.1.functionSpaceVertexEquiv D.1).symm (HomotopyCategory.objEquiv z))
  let φ := catInfinity.homIsoULiftEquivalenceCore C D
  have hMatch (w : (C ⟶[SSet.{v + 1}] D) _⦋0⦌) :
      R (catInfinity.homVertexEquiv C D w) ↔ P (HomotopyCategory.mk ((φ.hom.app (op ⦋0⦌) w).down).val) := by
    rw [homIsoULiftEquivalenceCore_app_zero]
    change _ ↔ R ((C.1.functionSpaceVertexEquiv D.1).symm ((C.1.functionSpaceVertexEquiv D.1) _))
    rw [Equiv.symm_apply_apply]
  exact vertexSpannedSubcomplexIsoOfIso φ hMatch ≪≫
    uliftVertexSpannedSubcomplexIso
      (fun v : (equivalenceCore ((ihom C.1).obj D.1) : SSet.{v}) _⦋0⦌ ↦ P (HomotopyCategory.mk v.val)) ≪≫
    (SSet.uliftFunctor.{v + 1, v}).mapIso (equivalenceCoreFullSubcategoryIso P).symm

/-- The hom object of `prLKappaSimplicial κ` is canonically isomorphic to the universe lift of
the equivalence core of `prLKappaFunSubcomplex`. -/
def prLKappaHomIso (κ : Cardinal.{u}) (C D : prLKappaSimplicial.{u, u + 1} κ) :
    letI : C.1.1.Quasicategory := C.1.2
    letI : D.1.1.Quasicategory := D.1.2
    (C ⟶[SSet.{u + 2}] D) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (prLKappaFunSubcomplex C.1.1 D.1.1 κ : SSet.{u + 1}) : SSet.{u + 1}) :=
  letI : C.1.1.Quasicategory := C.1.2
  letI : D.1.1.Quasicategory := D.1.2
  catInfinityHomSubcomplexIso (C := C.1) (D := D.1)
    (fun F ↦ PreservesSmallColimits.{u} F ∧
      ∀ x, IsKappaCompactObject.{u + 1, u, u} κ x →
        IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x))

/-- The hom object of `catRexKappaSimplicial κ` is canonically isomorphic to the universe lift of
the equivalence core of `kappaRexFunSubcomplex`. -/
def catRexKappaHomIso (κ : Cardinal.{u}) (A B : catRexKappaSimplicial.{u, u + 1} κ) :
    letI : A.1.1.Quasicategory := A.1.2
    letI : B.1.1.Quasicategory := B.1.2
    (A ⟶[SSet.{u + 2}] B) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (kappaRexFunSubcomplex A.1.1 B.1.1 κ : SSet.{u + 1}) : SSet.{u + 1}) :=
  letI : A.1.1.Quasicategory := A.1.2
  letI : B.1.1.Quasicategory := B.1.2
  catInfinityHomSubcomplexIso (C := A.1) (D := B.1)
    (fun F ↦ PreservesKappaSmallColimits F κ)

/-- Object map of the simplicial functor `θ^Δ : prLKappaSimplicial κ ⟶ catRexKappaSimplicial κ`:
assigns to a `κ`-compactly generated quasicategory `C` its full subcategory `C^κ` of `κ`-compact
objects. -/
@[expose] def compactObjectsObj (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C : prLKappaSimplicial.{u, u + 1} κ) : catRexKappaSimplicial.{u, u + 1} κ :=
  let : C.1.1.Quasicategory := C.1.2
  ⟨⟨(kappaCompactObjects.{u + 1, u, u} C.1.1 κ : SSet.{u + 1}),
      quasicategory_kappaCompactObjects.{u, u + 1}⟩,
    ((isKappaClosed_iff_shared _ κ).1
      (isKappaClosed_kappaCompactObjects.{u, u + 1} C.2.1.2 hκ)).2.2⟩

/-- The underlying quasicategory of `compactObjectsObj κ hκ C` is `C^κ`. -/
@[simp]
theorem compactObjectsObj_obj (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C : prLKappaSimplicial.{u, u + 1} κ) :
    (compactObjectsObj κ hκ C).1.1 = (kappaCompactObjects.{u + 1, u, u} C.1.1 κ : SSet.{u + 1}) :=
  rfl

private theorem catInfinityHomSubcomplexIso_hom_comp {C D : SmallQuasicategory.{v}}
    [C.1.Quasicategory] [D.1.Quasicategory]
    (R : (C.1 ⟶ D.1) → Prop) :
    letI : ((ihom C.1).obj D.1).Quasicategory := functorSimplicialSet_quasicategory C.1 D.1
    let P : ObjectProperty ((ihom C.1).obj D.1).HomotopyCategory := fun z ↦
      R ((C.1.functionSpaceVertexEquiv D.1).symm (HomotopyCategory.objEquiv z))
    (catInfinityHomSubcomplexIso R).hom ≫
      (SSet.uliftFunctor.{v + 1, v}).map
        ((equivalenceCore (fullSubcategory ((ihom C.1).obj D.1) P : SSet.{v})).ι ≫
          (fullSubcategory ((ihom C.1).obj D.1) P).ι) ≫
      simplicialULiftExpComparison.{v, v + 1} C.1 D.1 =
    (vertexSpannedSubcomplex
      (X := (C ⟶[SSet.{v + 1}] D))
      (fun w ↦ R (catInfinity.homVertexEquiv C D w))).ι ≫
      catInfinity.homInclusion C D := by
  let : ((ihom C.1).obj D.1).Quasicategory := functorSimplicialSet_quasicategory C.1 D.1
  let P : ObjectProperty ((ihom C.1).obj D.1).HomotopyCategory := fun z ↦
    R ((C.1.functionSpaceVertexEquiv D.1).symm (HomotopyCategory.objEquiv z))
  let φ := catInfinity.homIsoULiftEquivalenceCore C D
  let V := vertexSpannedSubcomplex
    (X := (equivalenceCore ((ihom C.1).obj D.1) : SSet.{v}))
    (fun v ↦ P (HomotopyCategory.mk v.val))
  have hInv : (equivalenceCoreFullSubcategoryIso P).inv ≫
      (equivalenceCore (fullSubcategory ((ihom C.1).obj D.1) P : SSet.{v})).ι ≫
        (fullSubcategory ((ihom C.1).obj D.1) P).ι =
      V.ι ≫ (equivalenceCore ((ihom C.1).obj D.1)).ι :=
    equivalenceCoreFullSubcategoryIso_inv_ι P
  have hUL : (uliftVertexSpannedSubcomplexIso
      (fun v : (equivalenceCore ((ihom C.1).obj D.1) : SSet.{v}) _⦋0⦌ ↦
        P (HomotopyCategory.mk v.val))).hom ≫
      (SSet.uliftFunctor.{v + 1, v}).map V.ι =
      (vertexSpannedSubcomplex
        (X := (SSet.uliftFunctor.{v + 1, v}).obj (equivalenceCore ((ihom C.1).obj D.1) : SSet.{v}))
        (fun u ↦ P (HomotopyCategory.mk u.down.val))).ι := rfl
  have hStep : (catInfinityHomSubcomplexIso R).hom ≫
      (SSet.uliftFunctor.{v + 1, v}).map
        ((equivalenceCore (fullSubcategory ((ihom C.1).obj D.1) P : SSet.{v})).ι ≫
          (fullSubcategory ((ihom C.1).obj D.1) P).ι) =
      (vertexSpannedSubcomplex
        (X := (C ⟶[SSet.{v + 1}] D))
        (fun w ↦ R (catInfinity.homVertexEquiv C D w))).ι ≫
        φ.hom ≫ (SSet.uliftFunctor.{v + 1, v}).map (equivalenceCore ((ihom C.1).obj D.1)).ι := by
    dsimp only [catInfinityHomSubcomplexIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hInv, Functor.map_comp,
      ← Category.assoc _ ((SSet.uliftFunctor.{v + 1, v}).map V.ι), hUL, ← Category.assoc,
      vertexSpannedSubcomplexIsoOfIso_hom_ι]
    rw [Category.assoc]
  dsimp only
  rw [← Category.assoc, hStep, Category.assoc, Category.assoc,
    catInfinity.homIsoULiftEquivalenceCore_hom_comp C D]

private theorem prLKappaHomIso_hom_comp (κ : Cardinal.{u})
    (C D : prLKappaSimplicial.{u, u + 1} κ) :
    letI : C.1.1.Quasicategory := C.1.2
    letI : D.1.1.Quasicategory := D.1.2
    (prLKappaHomIso κ C D).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        ((equivalenceCore (prLKappaFunSubcomplex C.1.1 D.1.1 κ : SSet.{u + 1})).ι ≫
          (prLKappaFunSubcomplex C.1.1 D.1.1 κ).ι) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} C.1.1 D.1.1 =
    (prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map C D ≫
      catInfinity.homInclusion C.1 D.1 :=
  letI : C.1.1.Quasicategory := C.1.2
  letI : D.1.1.Quasicategory := D.1.2
  catInfinityHomSubcomplexIso_hom_comp (C := C.1) (D := D.1) _

private theorem catRexKappaHomIso_hom_comp (κ : Cardinal.{u})
    (A B : catRexKappaSimplicial.{u, u + 1} κ) :
    letI : A.1.1.Quasicategory := A.1.2
    letI : B.1.1.Quasicategory := B.1.2
    (catRexKappaHomIso κ A B).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        ((equivalenceCore (kappaRexFunSubcomplex A.1.1 B.1.1 κ : SSet.{u + 1})).ι ≫
          (kappaRexFunSubcomplex A.1.1 B.1.1 κ).ι) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} A.1.1 B.1.1 =
    (catRexKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map A B ≫
      catInfinity.homInclusion A.1 B.1 :=
  letI : A.1.1.Quasicategory := A.1.2
  letI : B.1.1.Quasicategory := B.1.2
  catInfinityHomSubcomplexIso_hom_comp (C := A.1) (D := B.1) _

/-- Naturality of `simplicialULiftExpComparison` in the contravariant (left) variable. -/
private theorem simplicialULiftExpComparison_naturality_left {A B C : SSet.{v}} (f : A ⟶ B) :
    (SSet.uliftFunctor.{v + 1, v}).map ((pre f).app C) ≫
        simplicialULiftExpComparison.{v, v + 1} A C =
      simplicialULiftExpComparison.{v, v + 1} B C ≫
        (pre ((SSet.uliftFunctor.{v + 1, v}).map f)).app ((SSet.uliftFunctor.{v + 1, v}).obj C) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  apply uncurry_injective
  calc
    uncurry (L.map ((pre f).app C) ≫ simplicialULiftExpComparison.{v, v + 1} A C)
      = (L.obj A ◁ L.map ((pre f).app C)) ≫
          Functor.LaxMonoidal.μ L A ((ihom A).obj C) ≫ L.map ((ihom.ev A).app C) := by
        rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry]
    _ = Functor.LaxMonoidal.μ L A ((ihom B).obj C) ≫
          L.map (A ◁ (pre f).app C) ≫ L.map ((ihom.ev A).app C) := by
        rw [← Category.assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc]
    _ = Functor.LaxMonoidal.μ L A ((ihom B).obj C) ≫
          L.map ((f ▷ (ihom B).obj C) ≫ (ihom.ev B).app C) := by
        rw [← Functor.map_comp, ← uncurry_eq, uncurry_pre]
    _ = (L.map f ▷ L.obj ((ihom B).obj C)) ≫
          Functor.LaxMonoidal.μ L B ((ihom B).obj C) ≫ L.map ((ihom.ev B).app C) := by
        rw [Functor.map_comp, ← Category.assoc, ← Functor.LaxMonoidal.μ_natural_left, Category.assoc]
    _ = (L.map f ▷ L.obj ((ihom B).obj C)) ≫
          (L.obj B ◁ simplicialULiftExpComparison.{v, v + 1} B C) ≫
          (ihom.ev (L.obj B)).app (L.obj C) := by
        rw [← uncurry_curry (Functor.LaxMonoidal.μ L B ((ihom B).obj C) ≫ L.map ((ihom.ev B).app C)),
          ← simplicialULiftExpComparison, uncurry_eq]
        rfl
    _ = uncurry (simplicialULiftExpComparison.{v, v + 1} B C ≫ (pre (L.map f)).app (L.obj C)) := by
        rw [uncurry_natural_left, uncurry_pre, ← whisker_exchange_assoc]

/-- Naturality of `simplicialULiftExpComparison` in the covariant (right) variable. -/
private theorem simplicialULiftExpComparison_naturality_right {A B C : SSet.{v}} (f : B ⟶ C) :
    (SSet.uliftFunctor.{v + 1, v}).map ((ihom A).map f) ≫
        simplicialULiftExpComparison.{v, v + 1} A C =
      simplicialULiftExpComparison.{v, v + 1} A B ≫
        (ihom ((SSet.uliftFunctor.{v + 1, v}).obj A)).map ((SSet.uliftFunctor.{v + 1, v}).map f) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  apply uncurry_injective
  calc
    uncurry (L.map ((ihom A).map f) ≫ simplicialULiftExpComparison.{v, v + 1} A C)
      = (L.obj A ◁ L.map ((ihom A).map f)) ≫
          Functor.LaxMonoidal.μ L A ((ihom A).obj C) ≫ L.map ((ihom.ev A).app C) := by
        rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry]
    _ = Functor.LaxMonoidal.μ L A ((ihom A).obj B) ≫
          L.map (A ◁ (ihom A).map f) ≫ L.map ((ihom.ev A).app C) := by
        rw [← Category.assoc, Functor.LaxMonoidal.μ_natural_right, Category.assoc]
    _ = Functor.LaxMonoidal.μ L A ((ihom A).obj B) ≫
          L.map ((ihom.ev A).app B ≫ f) := by
        rw [← Functor.map_comp, ← uncurry_eq, ← Category.id_comp ((ihom A).map f),
          uncurry_natural_right, uncurry_id_eq_ev]
    _ = (Functor.LaxMonoidal.μ L A ((ihom A).obj B) ≫ L.map ((ihom.ev A).app B)) ≫ L.map f := by
        rw [Functor.map_comp, Category.assoc]
    _ = uncurry (simplicialULiftExpComparison.{v, v + 1} A B ≫ (ihom (L.obj A)).map (L.map f)) := by
        rw [uncurry_natural_right, simplicialULiftExpComparison, uncurry_curry]

private theorem compactObjectsMap_post (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (X Y : prLKappaSimplicial.{u, u + 1} κ) :
    letI : X.1.1.Quasicategory := X.1.2
    letI : Y.1.1.Quasicategory := Y.1.2
    let θX := compactObjectsObj κ hκ X
    let θY := compactObjectsObj κ hκ Y
    let iX := (kappaCompactObjects.{u + 1, u, u} X.1.1 κ).ι
    let iY := (kappaCompactObjects.{u + 1, u, u} Y.1.1 κ).ι
    ((prLKappaHomIso κ X Y).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (restrictToCompact κ X.2 Y.2)) ≫
      (catRexKappaHomIso κ θX θY).inv) ≫
    (catRexKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map θX θY ≫
      catInfinity.homInclusion θX.1 θY.1 ≫
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θX.1.1)).map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map iY) =
    (prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map X Y ≫
      catInfinity.homInclusion X.1 Y.1 ≫
      (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map iX)).app
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.1.1) := by
  let : X.1.1.Quasicategory := X.1.2
  let : Y.1.1.Quasicategory := Y.1.2
  let θX := compactObjectsObj κ hκ X
  let θY := compactObjectsObj κ hκ Y
  let iX := (kappaCompactObjects.{u + 1, u, u} X.1.1 κ).ι
  let iY := (kappaCompactObjects.{u + 1, u, u} Y.1.1 κ).ι
  have hRex := catRexKappaHomIso_hom_comp κ θX θY
  have hPrL := prLKappaHomIso_hom_comp κ X Y
  change ((prLKappaHomIso κ X Y).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (restrictToCompact κ X.2 Y.2)) ≫
      (catRexKappaHomIso κ θX θY).inv) ≫
    ((catRexKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map θX θY ≫
      catInfinity.homInclusion θX.1 θY.1) ≫
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θX.1.1)).map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map iY) =
    ((prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion.map X Y ≫
      catInfinity.homInclusion X.1 Y.1) ≫
      (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map iX)).app
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj Y.1.1)
  rw [← hRex, ← hPrL]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  dsimp only [θX, θY, compactObjectsObj]
  rw [← simplicialULiftExpComparison_naturality_right iY,
    ← simplicialULiftExpComparison_naturality_left iX]
  simp only [Category.assoc, ← Functor.map_comp_assoc, equivalenceCoreMap_ι_assoc]
  dsimp only [iX, iY]
  rw [restrictToCompact_ι_post]

/-- **HTT Proposition 5.5.7.8 (simplicial functor `θ^Δ`).**
The enriched functor `prLKappaSimplicial κ ⟶ catRexKappaSimplicial κ` sending each
`κ`-compactly generated quasicategory `C` to `C^κ` and each mapping space by restriction. -/
def compactObjectsFunctorSimplicial (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    prLKappaSimplicial.{u, u + 1} κ ⟶ catRexKappaSimplicial.{u, u + 1} κ where
  obj C := compactObjectsObj κ hκ C
  map C D :=
    letI : C.1.1.Quasicategory := C.1.2
    letI : D.1.1.Quasicategory := D.1.2
    (prLKappaHomIso κ C D).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (restrictToCompact κ C.2 D.2)) ≫
      (catRexKappaHomIso κ (compactObjectsObj κ hκ C) (compactObjectsObj κ hκ D)).inv
  map_id C := by
    let : C.1.1.Quasicategory := C.1.2
    let θC := compactObjectsObj κ hκ C
    let iC := (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι
    let incPrL := (prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion
    let incRex := (catRexKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion
    let m := incRex.map θC θC ≫ catInfinity.homInclusion θC.1 θC.1 ≫
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θC.1.1)).map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map iC)
    have hMono : Mono m := by
      have : Mono (incRex.map θC θC) := inferInstance
      have : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map iC) := inferInstance
      have : Mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θC.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map iC)) := inferInstance
      have : Mono (catInfinity.homInclusion θC.1 θC.1 ≫
          (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θC.1.1)).map
            ((SSet.uliftFunctor.{u + 2, u + 1}).map iC)) := mono_comp _ _
      exact mono_comp _ _
    apply (cancel_mono m).1
    dsimp only [m]
    rw [Category.assoc, compactObjectsMap_post κ hκ C C]
    have hIdL : (eId SSet.{u + 2} C ≫ incPrL.map C C) ≫ catInfinity.homInclusion C.1 C.1 =
        MonoidalClosed.id (catInfinity.lift C.1) := by
      rw [EnrichedFunctor.map_id]
      exact catInfinity.eId_homInclusion C.1
    have hIdR : (eId SSet.{u + 2} θC ≫ incRex.map θC θC) ≫ catInfinity.homInclusion θC.1 θC.1 =
        MonoidalClosed.id (catInfinity.lift θC.1) := by
      rw [EnrichedFunctor.map_id]
      exact catInfinity.eId_homInclusion θC.1
    change eId SSet.{u + 2} C ≫ incPrL.map C C ≫ catInfinity.homInclusion C.1 C.1 ≫ _ =
      eId SSet.{u + 2} θC ≫ incRex.map θC θC ≫ catInfinity.homInclusion θC.1 θC.1 ≫ _
    rw [← Category.assoc (eId SSet.{u + 2} C), ← Category.assoc (eId SSet.{u + 2} C ≫ _), hIdL,
      ← Category.assoc (eId SSet.{u + 2} θC), ← Category.assoc (eId SSet.{u + 2} θC ≫ _), hIdR]
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
      ← uncurry_eq]
    simp only [MonoidalClosed.id, uncurry_curry]
    exact MonoidalCategory.rightUnitor_naturality _
  map_comp C D E := by
    let : C.1.1.Quasicategory := C.1.2
    let : D.1.1.Quasicategory := D.1.2
    let : E.1.1.Quasicategory := E.1.2
    let θC := compactObjectsObj κ hκ C
    let θD := compactObjectsObj κ hκ D
    let θE := compactObjectsObj κ hκ E
    let iC := (kappaCompactObjects.{u + 1, u, u} C.1.1 κ).ι
    let iD := (kappaCompactObjects.{u + 1, u, u} D.1.1 κ).ι
    let iE := (kappaCompactObjects.{u + 1, u, u} E.1.1 κ).ι
    let incPrL := (prLKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion
    let incRex := (catRexKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion
    let fCD := (prLKappaHomIso κ C D).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (restrictToCompact κ C.2 D.2)) ≫
      (catRexKappaHomIso κ θC θD).inv
    let fDE := (prLKappaHomIso κ D E).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (restrictToCompact κ D.2 E.2)) ≫
      (catRexKappaHomIso κ θD θE).inv
    let fCE := (prLKappaHomIso κ C E).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (restrictToCompact κ C.2 E.2)) ≫
      (catRexKappaHomIso κ θC θE).inv
    let m := incRex.map θC θE ≫ catInfinity.homInclusion θC.1 θE.1 ≫
      (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θC.1.1)).map
        ((SSet.uliftFunctor.{u + 2, u + 1}).map iE)
    have hMono : Mono m := by
      have : Mono (incRex.map θC θE) := inferInstance
      have : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map iE) := inferInstance
      have : Mono ((ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θC.1.1)).map
          ((SSet.uliftFunctor.{u + 2, u + 1}).map iE)) := inferInstance
      have : Mono (catInfinity.homInclusion θC.1 θE.1 ≫
          (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θC.1.1)).map
            ((SSet.uliftFunctor.{u + 2, u + 1}).map iE)) := mono_comp _ _
      exact mono_comp _ _
    apply (cancel_mono m).1
    change eComp SSet.{u + 2} C D E ≫ fCE ≫ m = (fCD ⊗ₘ fDE) ≫ eComp SSet.{u + 2} θC θD θE ≫ m
    have hCompL : (eComp SSet.{u + 2} C D E ≫ incPrL.map C E) ≫ catInfinity.homInclusion C.1 E.1 =
        ((incPrL.map C D ≫ catInfinity.homInclusion C.1 D.1) ⊗ₘ
          (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1)) ≫
        MonoidalClosed.comp (catInfinity.lift C.1) (catInfinity.lift D.1) (catInfinity.lift E.1) := by
      rw [EnrichedFunctor.map_comp, Category.assoc]
      change (incPrL.map C D ⊗ₘ incPrL.map D E) ≫
        eComp SSet.{u + 2} C.1 D.1 E.1 ≫ catInfinity.homInclusion C.1 E.1 = _
      rw [catInfinity.eComp_homInclusion, tensorHom_comp_tensorHom_assoc]
    have hCompR : (eComp SSet.{u + 2} θC θD θE ≫ incRex.map θC θE) ≫ catInfinity.homInclusion θC.1 θE.1 =
        ((incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1) ⊗ₘ
          (incRex.map θD θE ≫ catInfinity.homInclusion θD.1 θE.1)) ≫
        MonoidalClosed.comp (catInfinity.lift θC.1) (catInfinity.lift θD.1) (catInfinity.lift θE.1) := by
      rw [EnrichedFunctor.map_comp, Category.assoc]
      change (incRex.map θC θD ⊗ₘ incRex.map θD θE) ≫
        eComp SSet.{u + 2} θC.1 θD.1 θE.1 ≫ catInfinity.homInclusion θC.1 θE.1 = _
      rw [catInfinity.eComp_homInclusion, tensorHom_comp_tensorHom_assoc]
    dsimp only [m]
    rw [compactObjectsMap_post κ hκ C E]
    change eComp SSet.{u + 2} C D E ≫ incPrL.map C E ≫ catInfinity.homInclusion C.1 E.1 ≫ _ =
      (fCD ⊗ₘ fDE) ≫ eComp SSet.{u + 2} θC θD θE ≫ incRex.map θC θE ≫ catInfinity.homInclusion θC.1 θE.1 ≫ _
    rw [← Category.assoc (eComp SSet.{u + 2} C D E), ← Category.assoc (eComp SSet.{u + 2} C D E ≫ _),
      hCompL, ← Category.assoc (eComp SSet.{u + 2} θC θD θE),
      ← Category.assoc (eComp SSet.{u + 2} θC θD θE ≫ _), hCompR]
    apply uncurry_injective
    have hCD : uncurry (fCD ≫ incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map iD =
        ((SSet.uliftFunctor.{u + 2, u + 1}).map iC ▷ _) ≫
          uncurry (incPrL.map C D ≫ catInfinity.homInclusion C.1 D.1) := by
      have h0 := congrArg uncurry (compactObjectsMap_post κ hκ C D)
      have hL : uncurry (((prLKappaHomIso κ C D).hom ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (restrictToCompact κ C.2 D.2)) ≫
            (catRexKappaHomIso κ θC θD).inv) ≫
          incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1 ≫
            (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θC.1.1)).map
              ((SSet.uliftFunctor.{u + 2, u + 1}).map iD)) =
          uncurry (fCD ≫ incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map iD := by
        rw [← Category.assoc, ← Category.assoc, uncurry_natural_right]
        rfl
      have hR : uncurry (incPrL.map C D ≫ catInfinity.homInclusion C.1 D.1 ≫
            (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map iC)).app
              ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.1)) =
          ((SSet.uliftFunctor.{u + 2, u + 1}).map iC ▷ _) ≫
            uncurry (incPrL.map C D ≫ catInfinity.homInclusion C.1 D.1) := by
        rw [← Category.assoc, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq]
      exact hL.symm.trans (h0.trans hR)
    have hDE : uncurry (fDE ≫ incRex.map θD θE ≫ catInfinity.homInclusion θD.1 θE.1) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map iE =
        ((SSet.uliftFunctor.{u + 2, u + 1}).map iD ▷ _) ≫
          uncurry (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1) := by
      have h0 := congrArg uncurry (compactObjectsMap_post κ hκ D E)
      have hL : uncurry (((prLKappaHomIso κ D E).hom ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (restrictToCompact κ D.2 E.2)) ≫
            (catRexKappaHomIso κ θD θE).inv) ≫
          incRex.map θD θE ≫ catInfinity.homInclusion θD.1 θE.1 ≫
            (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θD.1.1)).map
              ((SSet.uliftFunctor.{u + 2, u + 1}).map iE)) =
          uncurry (fDE ≫ incRex.map θD θE ≫ catInfinity.homInclusion θD.1 θE.1) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map iE := by
        rw [← Category.assoc, ← Category.assoc, uncurry_natural_right]
        rfl
      have hR : uncurry (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1 ≫
            (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map iD)).app
              ((SSet.uliftFunctor.{u + 2, u + 1}).obj E.1.1)) =
          ((SSet.uliftFunctor.{u + 2, u + 1}).map iD ▷ _) ≫
            uncurry (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1) := by
        rw [← Category.assoc, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq]
      exact hL.symm.trans (h0.trans hR)
    have hLHS :
        uncurry ((((incPrL.map C D ≫ catInfinity.homInclusion C.1 D.1) ⊗ₘ
            (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1)) ≫
          MonoidalClosed.comp (catInfinity.lift C.1) (catInfinity.lift D.1) (catInfinity.lift E.1)) ≫
            (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map iC)).app
              ((SSet.uliftFunctor.{u + 2, u + 1}).obj E.1.1)) =
        (α_ (catInfinity.lift θC.1) _ _).inv ≫
          ((((SSet.uliftFunctor.{u + 2, u + 1}).map iC ▷ _) ≫
              uncurry (incPrL.map C D ≫ catInfinity.homInclusion C.1 D.1)) ▷ _) ≫
          uncurry (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1) := by
      rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
        uncurry_natural_left, MonoidalClosed.comp, uncurry_curry, compTranspose]
      simp only [uncurry_eq, ← whisker_exchange_assoc,
        MonoidalCategory.associator_inv_naturality_left_assoc,
        ← comp_whiskerRight_assoc]
      rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.associator_inv_naturality_middle_assoc,
        MonoidalCategory.associator_inv_naturality_right_assoc,
        ← comp_whiskerRight_assoc]
      rfl
    have hRHS :
        uncurry ((fCD ⊗ₘ fDE) ≫
          (((incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1) ⊗ₘ
            (incRex.map θD θE ≫ catInfinity.homInclusion θD.1 θE.1)) ≫
          MonoidalClosed.comp (catInfinity.lift θC.1) (catInfinity.lift θD.1) (catInfinity.lift θE.1)) ≫
            (ihom ((SSet.uliftFunctor.{u + 2, u + 1}).obj θC.1.1)).map
              ((SSet.uliftFunctor.{u + 2, u + 1}).map iE)) =
        (α_ (catInfinity.lift θC.1) _ _).inv ≫
          ((uncurry (fCD ≫ incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1)) ▷ _) ≫
          (uncurry (fDE ≫ incRex.map θD θE ≫ catInfinity.homInclusion θD.1 θE.1) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map iE) := by
      rw [← Category.assoc, ← Category.assoc, uncurry_natural_right,
        tensorHom_comp_tensorHom, uncurry_natural_left, MonoidalClosed.comp, uncurry_curry,
        compTranspose]
      simp only [uncurry_eq, Category.assoc]
      rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.associator_inv_naturality_middle_assoc,
        MonoidalCategory.associator_inv_naturality_right_assoc,
        ← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
    calc
      _ = (α_ (catInfinity.lift θC.1) _ _).inv ≫
            ((((SSet.uliftFunctor.{u + 2, u + 1}).map iC ▷ _) ≫
                uncurry (incPrL.map C D ≫ catInfinity.homInclusion C.1 D.1)) ▷ _) ≫
            uncurry (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1) := hLHS
      _ = (α_ (catInfinity.lift θC.1) _ _).inv ≫
            ((uncurry (fCD ≫ incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1) ≫
                (SSet.uliftFunctor.{u + 2, u + 1}).map iD) ▷ _) ≫
            uncurry (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1) := by
          rw [hCD]
      _ = (α_ (catInfinity.lift θC.1) _ _).inv ≫
            (uncurry (fCD ≫ incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1) ▷ _) ≫
            (((SSet.uliftFunctor.{u + 2, u + 1}).map iD ▷ _) ≫
              uncurry (incPrL.map D E ≫ catInfinity.homInclusion D.1 E.1)) := by
          rw [comp_whiskerRight_assoc]
      _ = (α_ (catInfinity.lift θC.1) _ _).inv ≫
            (uncurry (fCD ≫ incRex.map θC θD ≫ catInfinity.homInclusion θC.1 θD.1) ▷ _) ≫
            (uncurry (fDE ≫ incRex.map θD θE ≫ catInfinity.homInclusion θD.1 θE.1) ≫
              (SSet.uliftFunctor.{u + 2, u + 1}).map iE) := by
          rw [← hDE]
      _ = _ := hRHS.symm

/-- **HTT Proposition 5.5.7.8 (the nerve functor `θ : Pr^L_κ ⟶ \widehat{Cat}_∞^{Rex(κ)}`).** -/
def compactObjectsFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (largePrLKappa.{u} κ : SSet.{u + 2}) ⟶ (catRexKappa.{u, u + 1} κ : SSet.{u + 2}) :=
  (prLKappaNerveIso.{u, u + 1} κ).inv ≫
    simplicialNerveFunctor.map (compactObjectsFunctorSimplicial κ hκ) ≫
    (catRexKappaNerveIso.{u, u + 1} κ).hom

/-- **HTT Proposition 5.5.7.8(1), simplicial level:** `θ^Δ` is fully faithful as a simplicial
functor (every map of mapping Kan complexes is a weak homotopy equivalence). -/
theorem isFullyFaithful_compactObjectsFunctorSimplicial (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    SimplicialFunctor.IsFullyFaithful (compactObjectsFunctorSimplicial κ hκ) := by
  rw [SimplicialFunctor.isFullyFaithful_iff_weakEquivalence]
  intro C D
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : (kappaCompactObjects.{u + 1, u, u} C.1.1 κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects.{u, u + 1}
  let : (kappaCompactObjects.{u + 1, u, u} D.1.1 κ : SSet.{u + 1}).Quasicategory :=
    quasicategory_kappaCompactObjects.{u, u + 1}
  let : (prLKappaFunSubcomplex C.1.1 D.1.1 κ : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (@kappaRexFunSubcomplex.{u}
      (kappaCompactObjects.{u + 1, u, u} C.1.1 κ : SSet.{u + 1})
      (kappaCompactObjects.{u + 1, u, u} D.1.1 κ : SSet.{u + 1})
      (quasicategory_kappaCompactObjects.{u, u + 1})
      (quasicategory_kappaCompactObjects.{u, u + 1}) κ : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hWeak : simplicialGeometricWeakEquivalences
      (equivalenceCoreMap (restrictToCompact κ C.2 D.2)) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        (categoricalEquivalences_restrictToCompact C.2 D.2))
  have hWeakUL : simplicialGeometricWeakEquivalences
      ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap (restrictToCompact κ C.2 D.2))) :=
    (simplicialGeometricWeakEquivalences_ulift_iff _).2 hWeak
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hWeakUL
      (simplicialGeometricWeakEquivalences.of_isIso _))

/-- **HTT Proposition 5.5.7.8(1).** For every regular cardinal `κ`, the functor
`θ : Pr^L_κ ⟶ \widehat{Cat}_∞^{Rex(κ)}` is fully faithful. -/
theorem isFullyFaithful_compactObjectsFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (compactObjectsFunctor κ hκ) := by
  have hNerve : SimplicialMap.IsFullyFaithful
      (simplicialNerveFunctor.map (compactObjectsFunctorSimplicial κ hκ)) :=
    (SimplicialFunctor.isFullyFaithful_iff_coherentNerve
      (compactObjectsFunctorSimplicial κ hκ)).1
      (isFullyFaithful_compactObjectsFunctorSimplicial κ hκ)
  have hPost := (SimplicialMap.postcomp_geometricEquivalence_iff
    (simplicialNerveFunctor.map (compactObjectsFunctorSimplicial κ hκ))
    (catRexKappaNerveIso.{u, u + 1} κ).hom
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1.2 hNerve
  exact (SimplicialMap.precomp_geometricEquivalence_iff
    (prLKappaNerveIso.{u, u + 1} κ).inv
    (simplicialNerveFunctor.map (compactObjectsFunctorSimplicial κ hκ) ≫
      (catRexKappaNerveIso.{u, u + 1} κ).hom)
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).1.2 hPost

/-! ### Section 4: Clause (2) — Essential image of `θ` (and Remark 5.5.7.9 corollary) -/

/-- `IsIdempotentComplete` is invariant under categorical equivalences. -/
theorem isIdempotentComplete_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : categoricalEquivalences f) (hC : IsIdempotentComplete C) :
    IsIdempotentComplete D := by
  obtain ⟨g, _, h2⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have h2' : AreHomotopic (g ≫ f) (𝟙 D) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h2
  intro I
  obtain ⟨R, hR⟩ := hC (I ≫ g)
  have hIsoClass : functionSpaceIsoClass (idemToIdemPlus ≫ R ≫ f) = functionSpaceIsoClass I := by
    rw [← Category.assoc, hR, Category.assoc]
    have hHom : AreHomotopic (I ≫ g ≫ f) I := by
      simpa only [Category.comp_id] using h2'.comp_left I
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom
  exact exists_extension_of_functionSpaceIsoClass_eq idemToIdemPlus (R ≫ f) I hIsoClass

/-- `IsEssentiallySmallQuasicategory` is invariant under categorical equivalences. -/
theorem isEssentiallySmallQuasicategory_of_categoricalEquivalences {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : categoricalEquivalences f) (hC : IsEssentiallySmallQuasicategory.{u} C) :
    IsEssentiallySmallQuasicategory.{u} D := by
  obtain ⟨A, hAs, hAq, g, hg⟩ := hC
  exact ⟨A, hAs, hAq, g ≫ f, categoricalEquivalences.comp_mem _ _ hg hf⟩

/-- Every idempotent completion of an already idempotent-complete quasicategory is a categorical
equivalence. -/
theorem categoricalEquivalences_of_isIdempotentCompletion_of_isIdempotentComplete {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D}
    (hf : IsIdempotentCompletion f) (hC : IsIdempotentComplete C) :
    categoricalEquivalences f := by
  have hId : IsIdempotentCompletion (𝟙 C) :=
    ⟨(SimplicialMap.isGeometricEquivalence_iff (𝟙 C)).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 C)) |>.1,
      hC, fun x ↦ ⟨x, ⟨Retract.refl _⟩⟩⟩
  obtain ⟨g, hg, hfg⟩ := hf.exists_comparison hId
  have hComp : categoricalEquivalences (f ≫ g) :=
    (categoricalEquivalences_iff_exists_inverse (f ≫ g)).2
      ⟨𝟙 C, by simpa only [Category.comp_id] using hfg,
        by simpa only [Category.id_comp] using hfg⟩
  exact categoricalEquivalences.of_postcomp f g hg hComp

/-- Lifting `IsKappaClosed` downward along `SSet.uliftFunctor.{u + 1, u}`. -/
private theorem isKappaClosed_of_ulift {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular)
    (hLift : HasKappaSmallColimits ((SSet.uliftFunctor.{u + 1, u}).obj C) κ) :
    IsKappaClosed C κ := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have hClosedLift : IsKappaClosed (L.obj C) κ :=
    (isKappaClosed_iff_shared (L.obj C) κ).2 ⟨inferInstance, hκ, hLift⟩
  refine ⟨inferInstance, hκ, fun {K} hK p ↦ ?_⟩
  have hKL : HasCardinalLT (L.obj K).N κ :=
    (isKappaSmall_ulift_iff K κ).2 hK
  obtain ⟨cL, hcLBase, hcLCol⟩ := hClosedLift.exists_colimitDiagram hKL (L.map p)
  let c : simplicialRightCone K ⟶ C := IndAmbient.descendCone.{u, u + 1} cL
  have hBase : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c = p := by
    apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
    have h1 := IndAmbient.liftCone_diagram.{u, u + 1} (K := K) c
    rw [IndAmbient.liftCone_descendCone] at h1
    exact h1.symm.trans hcLBase
  have hCol : IsColimitDiagram c :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).1
      (by rwa [IndAmbient.liftCone_descendCone])
  refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hBase⟩,
    (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **HTT Proposition 5.5.7.8(2), object-level equivalence form:**
A quasicategory `E : SSet.{u + 1}` admitting `κ`-small colimits is categorically equivalent to
`C^κ` for some `κ`-compactly generated quasicategory `C : SSet.{u + 1}` if and only if `E` is
essentially `u`-small and idempotent complete. -/
theorem exists_categoricalEquivalence_kappaCompactObjects_iff
    {E : SSet.{u + 1}} [E.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hE : HasKappaSmallColimits E κ) :
    (∃ (C : SSet.{u + 1}) (_ : C.Quasicategory),
        IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ ∧
        ∃ e : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) ⟶ E,
          categoricalEquivalences e) ↔
      IsEssentiallySmallQuasicategory.{u} E ∧ IsIdempotentComplete E := by
  constructor
  · rintro ⟨C, hCq, hC, e, he⟩
    let : C.Quasicategory := hCq
    let : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}).Quasicategory :=
      quasicategory_kappaCompactObjects.{u, u + 1}
    obtain ⟨_, C₀, hC₀, f, hf⟩ := isIndKappaAccessible_iff.2 hC.2
    let : C₀.Quasicategory := hC₀
    let : (kappaCompactObjects.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ : SSet.{u + 1}).Quasicategory :=
      quasicategory_kappaCompactObjects.{u, u + 1}
    obtain ⟨fK, -, hfK⟩ := exists_kappaCompactObjects_map_of_categoricalEquivalences (κ := κ) hf
    have hComp : categoricalEquivalences (fK ≫ e) := categoricalEquivalences.comp_mem _ _ hfK he
    have hSmallInd : IsEssentiallySmallQuasicategory.{u} (compactIndObjects C₀ κ : SSet.{u + 1}) :=
      compactIndObjects_essentiallySmall C₀ hκ
    have hIdemInd : IsIdempotentComplete (compactIndObjects C₀ κ : SSet.{u + 1}) :=
      isIdempotentComplete_compactIndObjects C₀ hκ
    exact ⟨isEssentiallySmallQuasicategory_of_categoricalEquivalences.{u, u + 1} hComp hSmallInd,
      isIdempotentComplete_of_categoricalEquivalences hComp hIdemInd⟩
  · rintro ⟨hSmall, hIdem⟩
    obtain ⟨D₀, hD₀, e, he⟩ := isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 hSmall
    let : D₀.Quasicategory := hD₀
    let L := SSet.uliftFunctor.{u + 1, u}
    let : (L.obj D₀).Quasicategory := (quasicategory_ulift_iff D₀).2 inferInstance
    obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
    have heInv : categoricalEquivalences eInv :=
      (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
    have hClosedE : IsKappaClosed E κ := (isKappaClosed_iff_shared E κ).2 ⟨inferInstance, hκ, hE⟩
    have hClosedLift : IsKappaClosed (L.obj D₀) κ := hClosedE.of_categoricalEquivalences heInv
    have hClosedD₀ : IsKappaClosed D₀ κ :=
      isKappaClosed_of_ulift hκ ((isKappaClosed_iff_shared _ κ).1 hClosedLift).2.2
    let C : SSet.{u + 1} := (indObjects D₀ κ : SSet.{u + 1})
    have hIndAcc : IsIndKappaAccessible.{u} C κ :=
      ⟨hκ, D₀, inferInstance, 𝟙 C, categoricalEquivalences.id_mem C⟩
    have hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ :=
      isIndKappaAccessible_iff.1 hIndAcc
    have hSmallCol : AdmitsSmallColimits.{u} C := fun {K} hK d ↦
      admitsColimitsIndexedBy_smallShapes_indObjects hClosedD₀ hK d
    have hPres : IsPresentableQuasicategory.{u, u + 1} C :=
      isPresentableQuasicategory_iff_isIndAccessible.2 ⟨⟨κ, hIndAcc⟩, hSmallCol⟩
    have hCG : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ := ⟨hPres, hAcc⟩
    have hIdemLift : IsIdempotentComplete (L.obj D₀) :=
      isIdempotentComplete_of_categoricalEquivalences heInv hIdem
    have hjCat : categoricalEquivalences (printedCompactIndYoneda D₀ hκ) :=
      categoricalEquivalences_of_isIdempotentCompletion_of_isIdempotentComplete
        (printedCompactIndYoneda_isIdempotentCompletion D₀ hκ) hIdemLift
    obtain ⟨jInv, hj1, hj2⟩ := (categoricalEquivalences_iff_exists_inverse _).1 hjCat
    have hjInv : categoricalEquivalences jInv :=
      (categoricalEquivalences_iff_exists_inverse jInv).2 ⟨_, hj2, hj1⟩
    exact ⟨C, inferInstance, hCG, jInv ≫ e, categoricalEquivalences.comp_mem _ _ hjInv he⟩

/-- Two objects of `catRexKappaSimplicial κ` are isomorphic in the homotopy category of
`catRexKappa κ` if and only if they are categorically equivalent as quasicategories. -/
theorem nonempty_iso_catRexKappa_iff_exists_categoricalEquivalence (κ : Cardinal.{u})
    (A B : catRexKappaSimplicial.{u, u + 1} κ) :
    Nonempty
        (HomotopyCategory.mk ((catRexKappaNerveIso.{u, u + 1} κ).hom.app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u + 2}
            (catRexKappaSimplicial.{u, u + 1} κ))).symm A)) ≅
        HomotopyCategory.mk ((catRexKappaNerveIso.{u, u + 1} κ).hom.app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u + 2}
            (catRexKappaSimplicial.{u, u + 1} κ))).symm B))) ↔
      ∃ f : A.1.1 ⟶ B.1.1, categoricalEquivalences f := by
  let : A.1.1.Quasicategory := A.1.2
  let : B.1.1.Quasicategory := B.1.2
  let Ccat := ForgetEnrichment SSet.{u + 2} (catRexKappaSimplicial.{u, u + 1} κ)
  let Dcat := ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}
  let eN := catRexKappaNerveIso.{u, u + 1} κ
  let : (simplicialNerveFunctor.obj (catRexKappaSimplicial.{u, u + 1} κ)).Quasicategory :=
    quasicategory_of_iso eN.symm
  let P := nerveHomotopyCategoryToComponents (C := Ccat)
  have hIsoNerve :
      Nonempty (HomotopyCategory.mk (eN.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Ccat).symm A)) ≅
        HomotopyCategory.mk (eN.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Ccat).symm B))) ↔
      Nonempty (of.{u + 2} (A : Ccat) ≅ of.{u + 2} (B : Ccat)) := by
    let : (mapHomotopyCategory eN.hom).IsEquivalence :=
      isEquivalence_hoFunctor_map_of_categoricalEquivalences (categoricalEquivalences.of_isIso eN.hom)
    let : P.IsEquivalence := inferInstance
    have hObjA : P.obj (HomotopyCategory.mk ((simplicialNerveVertexEquiv Ccat).symm A)) =
        of.{u + 2} (A : Ccat) := by
      rw [nerveHomotopyCategoryToComponents_obj, Equiv.apply_symm_apply]
    have hObjB : P.obj (HomotopyCategory.mk ((simplicialNerveVertexEquiv Ccat).symm B)) =
        of.{u + 2} (B : Ccat) := by
      rw [nerveHomotopyCategoryToComponents_obj, Equiv.apply_symm_apply]
    constructor
    · rintro ⟨iso⟩
      let iso' : (mapHomotopyCategory eN.hom).obj
            (HomotopyCategory.mk ((simplicialNerveVertexEquiv Ccat).symm A)) ≅
          (mapHomotopyCategory eN.hom).obj
            (HomotopyCategory.mk ((simplicialNerveVertexEquiv Ccat).symm B)) := iso
      exact ⟨(eqToIso hObjA).symm ≪≫
        P.mapIso ((mapHomotopyCategory eN.hom).preimageIso iso') ≪≫ eqToIso hObjB⟩
    · rintro ⟨iso⟩
      exact ⟨(mapHomotopyCategory eN.hom).mapIso
        (P.preimageIso (eqToIso hObjA ≪≫ iso ≪≫ (eqToIso hObjB).symm))⟩
  rw [hIsoNerve]
  constructor
  · rintro ⟨iso⟩
    let inc := (catRexKappa_isSimplicialSubcategoryData.{u, u + 1} κ).simplicialSubcategoryInclusion
    let isoCat : of.{u + 2} (A.1 : Dcat) ≅ of.{u + 2} (B.1 : Dcat) :=
      (componentFunctor (C := Ccat) (D := Dcat) inc).mapIso iso
    obtain ⟨fV, hfV⟩ := homMk_surjective (C := Dcat) A.1 B.1 isoCat.hom
    obtain ⟨gV, hgV⟩ := homMk_surjective (C := Dcat) B.1 A.1 isoCat.inv
    let f : A.1.1 ⟶ B.1.1 := catInfinity.homVertexEquiv A.1 B.1 fV
    let g : B.1.1 ⟶ A.1.1 := catInfinity.homVertexEquiv B.1 A.1 gV
    have hCompHom (X Y : SmallQuasicategory.{u + 1})
        (u v : (X ⟶[SSet.{u + 2}] Y) _⦋0⦌)
        (hEq : (homMk (C := Dcat) u : of.{u + 2} (X : Dcat) ⟶ of.{u + 2} (Y : Dcat)) =
          homMk (C := Dcat) v) :
        AreHomotopic (catInfinity.homVertexEquiv X Y u) (catInfinity.homVertexEquiv X Y v) := by
      let : X.1.Quasicategory := X.2
      let : Y.1.Quasicategory := Y.2
      let fCls : π₀ (X ⟶[SSet.{u + 2}] Y) → _ :=
        π₀.lift (fun w : (X ⟶[SSet.{u + 2}] Y) _⦋0⦌ ↦
            functionSpaceIsoClass (catInfinity.homVertexEquiv X Y w))
          (fun a b e ↦ (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (by
            have h1 : (X ⟶[SSet.{u + 2}] Y).δ (1 : Fin 2) e.edge = a := e.src_eq
            have h0 : (X ⟶[SSet.{u + 2}] Y).δ (0 : Fin 2) e.edge = b := e.tgt_eq
            have h := areHomotopic_of_catInfinity_hom_edge e.edge
            rwa [h1, h0] at h))
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (congrArg fCls hEq)
    have hfg : AreHomotopic (f ≫ g) (𝟙 A.1.1) := by
      have hEq : (homMk (C := Dcat) ((catInfinity.homVertexEquiv A.1 A.1).symm (f ≫ g)) :
          of.{u + 2} (A.1 : Dcat) ⟶ of.{u + 2} (A.1 : Dcat)) =
          homMk (C := Dcat) ((catInfinity.homVertexEquiv A.1 A.1).symm (𝟙 A.1.1)) := by
        have hCompV : (catInfinity.homVertexEquiv A.1 A.1).symm (f ≫ g) =
            (eComp SSet.{u + 2} (A.1 : Dcat) (B.1 : Dcat) (A.1 : Dcat)).app (op ⦋0⦌) (fV, gV) := by
          rw [← catInfinity.homVertexEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        have hIdV : (catInfinity.homVertexEquiv A.1 A.1).symm (𝟙 A.1.1) =
            (eId SSet.{u + 2} (A.1 : Dcat)).app (op ⦋0⦌) PUnit.unit := by
          rw [← catInfinity.homVertexEquiv_idVertex, Equiv.symm_apply_apply]
          rfl
        rw [hCompV, hIdV, ← homMk_comp, homMk_id, hfV, hgV, isoCat.hom_inv_id]
      have := hCompHom A.1 A.1 _ _ hEq
      simpa only [Equiv.apply_symm_apply] using this
    have hgf : AreHomotopic (g ≫ f) (𝟙 B.1.1) := by
      have hEq : (homMk (C := Dcat) ((catInfinity.homVertexEquiv B.1 B.1).symm (g ≫ f)) :
          of.{u + 2} (B.1 : Dcat) ⟶ of.{u + 2} (B.1 : Dcat)) =
          homMk (C := Dcat) ((catInfinity.homVertexEquiv B.1 B.1).symm (𝟙 B.1.1)) := by
        have hCompV : (catInfinity.homVertexEquiv B.1 B.1).symm (g ≫ f) =
            (eComp SSet.{u + 2} (B.1 : Dcat) (A.1 : Dcat) (B.1 : Dcat)).app (op ⦋0⦌) (gV, fV) := by
          rw [← catInfinity.homVertexEquiv_symm_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        have hIdV : (catInfinity.homVertexEquiv B.1 B.1).symm (𝟙 B.1.1) =
            (eId SSet.{u + 2} (B.1 : Dcat)).app (op ⦋0⦌) PUnit.unit := by
          rw [← catInfinity.homVertexEquiv_idVertex, Equiv.symm_apply_apply]
          rfl
        rw [hCompV, hIdV, ← homMk_comp, homMk_id, hgV, hfV, isoCat.inv_hom_id]
      have := hCompHom B.1 B.1 _ _ hEq
      simpa only [Equiv.apply_symm_apply] using this
    exact ⟨f, (categoricalEquivalences_iff_exists_inverse f).2
      ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfg,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hgf⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
    have hg : categoricalEquivalences g :=
      (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
    have hfRex : PreservesKappaSmallColimits f κ :=
      (preservesKappaSmallColimits_iff_isColimitDiagram f κ).2 fun _ _ c hc ↦
        (isColimitDiagram_comp_iff_of_categoricalEquivalences hf c).2 hc
    have hgRex : PreservesKappaSmallColimits g κ :=
      (preservesKappaSmallColimits_iff_isColimitDiagram g κ).2 fun _ _ c hc ↦
        (isColimitDiagram_comp_iff_of_categoricalEquivalences hg c).2 hc
    let fV : (A ⟶[SSet.{u + 2}] B) _⦋0⦌ :=
      ⟨(catInfinity.homVertexEquiv A.1 B.1).symm f,
        (mem_vertexSpannedSubcomplex_zero_iff _ _).2 (by
          simpa only [catInfinity.vertexPredicate, Equiv.apply_symm_apply] using hfRex)⟩
    let gV : (B ⟶[SSet.{u + 2}] A) _⦋0⦌ :=
      ⟨(catInfinity.homVertexEquiv B.1 A.1).symm g,
        (mem_vertexSpannedSubcomplex_zero_iff _ _).2 (by
          simpa only [catInfinity.vertexPredicate, Equiv.apply_symm_apply] using hgRex)⟩
    have hHomToEq (X : catRexKappaSimplicial.{u, u + 1} κ) {u v : X.1.1 ⟶ X.1.1}
        (hu : PreservesKappaSmallColimits u κ) (hv : PreservesKappaSmallColimits v κ)
        (huv : AreHomotopic u v) :
        let uV : (X ⟶[SSet.{u + 2}] X) _⦋0⦌ :=
          ⟨(catInfinity.homVertexEquiv X.1 X.1).symm u,
            (mem_vertexSpannedSubcomplex_zero_iff _ _).2 (by
              simpa only [catInfinity.vertexPredicate, Equiv.apply_symm_apply] using hu)⟩
        let vV : (X ⟶[SSet.{u + 2}] X) _⦋0⦌ :=
          ⟨(catInfinity.homVertexEquiv X.1 X.1).symm v,
            (mem_vertexSpannedSubcomplex_zero_iff _ _).2 (by
              simpa only [catInfinity.vertexPredicate, Equiv.apply_symm_apply] using hv)⟩
        (homMk (C := Ccat) uV : of.{u + 2} (X : Ccat) ⟶ of.{u + 2} (X : Ccat)) =
          homMk (C := Ccat) vV := by
      intro uV vV
      let : X.1.1.Quasicategory := X.1.2
      let : ((ihom X.1.1).obj X.1.1).Quasicategory := functorSimplicialSet_quasicategory X.1.1 X.1.1
      obtain ⟨eIso⟩ := (areHomotopic_iff_nonempty_iso u v).1 huv
      obtain ⟨eDown, heDown⟩ := exists_edge_of_homotopyCategory_hom eIso.hom
      have hIsoDown : IsIso (HomotopyCategory.homMk eDown) := by rw [heDown]; infer_instance
      have hMemCore : eDown.edge ∈ (equivalenceCore ((ihom X.1.1).obj X.1.1)).obj (op ⦋1⦌) :=
        (edge_mem_equivalenceCore_iff_isIso_homMk eDown).2 hIsoDown
      let φ := catInfinity.homIsoULiftEquivalenceCore X.1 X.1
      let eCat : (X.1 ⟶[SSet.{u + 2}] X.1) _⦋1⦌ :=
        φ.inv.app (op ⦋1⦌) (ULift.up ⟨eDown.edge, hMemCore⟩)
      have hEndEq (k : X.1.1 ⟶ X.1.1) :
          φ.inv.app (op ⦋0⦌) (ULift.up ⟨(X.1.1.functionSpaceVertexEquiv X.1.1) k,
            vertex_mem_equivalenceCore _⟩) =
            (catInfinity.homVertexEquiv X.1 X.1).symm k := by
        have hInj : Function.Injective (φ.hom.app (op ⦋0⦌)) := fun a b hab ↦ by
          have ha := congrArg (fun m ↦ m a) (NatTrans.congr_app φ.hom_inv_id (op ⦋0⦌))
          have hb := congrArg (fun m ↦ m b) (NatTrans.congr_app φ.hom_inv_id (op ⦋0⦌))
          exact ha.symm.trans ((congrArg (φ.inv.app (op ⦋0⦌)) hab).trans hb)
        apply hInj
        have hL : φ.hom.app (op ⦋0⦌) (φ.inv.app (op ⦋0⦌)
            (ULift.up ⟨(X.1.1.functionSpaceVertexEquiv X.1.1) k, vertex_mem_equivalenceCore _⟩)) =
            ULift.up ⟨(X.1.1.functionSpaceVertexEquiv X.1.1) k, vertex_mem_equivalenceCore _⟩ :=
          congrArg (fun m ↦ m (ULift.up ⟨(X.1.1.functionSpaceVertexEquiv X.1.1) k,
            vertex_mem_equivalenceCore _⟩)) (NatTrans.congr_app φ.inv_hom_id (op ⦋0⦌))
        rw [hL]
        apply ULift.ext; apply Subtype.ext
        have hApp := homIsoULiftEquivalenceCore_app_zero ((catInfinity.homVertexEquiv X.1 X.1).symm k)
        rw [Equiv.apply_symm_apply] at hApp
        exact hApp.symm
      have hd1 : (X.1 ⟶[SSet.{u + 2}] X.1).δ (1 : Fin 2) eCat = uV.val := by
        have hNat : (X.1 ⟶[SSet.{u + 2}] X.1).map (SimplexCategory.δ (1 : Fin 2)).op
            (φ.inv.app (op ⦋1⦌) (ULift.up ⟨eDown.edge, hMemCore⟩)) =
            φ.inv.app (op ⦋0⦌) (ULift.up
              ((equivalenceCore ((ihom X.1.1).obj X.1.1)).toSSet.map (SimplexCategory.δ (1 : Fin 2)).op
                ⟨eDown.edge, hMemCore⟩)) :=
          (congrArg (fun m ↦ m (ULift.up ⟨eDown.edge, hMemCore⟩))
            (φ.inv.naturality (SimplexCategory.δ (1 : Fin 2)).op)).symm
        change (X.1 ⟶[SSet.{u + 2}] X.1).map (SimplexCategory.δ (1 : Fin 2)).op _ = _
        rw [hNat]
        have hSrc : (equivalenceCore ((ihom X.1.1).obj X.1.1)).toSSet.map (SimplexCategory.δ (1 : Fin 2)).op
            ⟨eDown.edge, hMemCore⟩ =
            ⟨(X.1.1.functionSpaceVertexEquiv X.1.1) u, vertex_mem_equivalenceCore _⟩ :=
          Subtype.ext eDown.src_eq
        rw [hSrc]
        exact hEndEq u
      have hd0 : (X.1 ⟶[SSet.{u + 2}] X.1).δ (0 : Fin 2) eCat = vV.val := by
        have hNat : (X.1 ⟶[SSet.{u + 2}] X.1).map (SimplexCategory.δ (0 : Fin 2)).op
            (φ.inv.app (op ⦋1⦌) (ULift.up ⟨eDown.edge, hMemCore⟩)) =
            φ.inv.app (op ⦋0⦌) (ULift.up
              ((equivalenceCore ((ihom X.1.1).obj X.1.1)).toSSet.map (SimplexCategory.δ (0 : Fin 2)).op
                ⟨eDown.edge, hMemCore⟩)) :=
          (congrArg (fun m ↦ m (ULift.up ⟨eDown.edge, hMemCore⟩))
            (φ.inv.naturality (SimplexCategory.δ (0 : Fin 2)).op)).symm
        change (X.1 ⟶[SSet.{u + 2}] X.1).map (SimplexCategory.δ (0 : Fin 2)).op _ = _
        rw [hNat]
        have hTgt : (equivalenceCore ((ihom X.1.1).obj X.1.1)).toSSet.map (SimplexCategory.δ (0 : Fin 2)).op
            ⟨eDown.edge, hMemCore⟩ =
            ⟨(X.1.1.functionSpaceVertexEquiv X.1.1) v, vertex_mem_equivalenceCore _⟩ :=
          Subtype.ext eDown.tgt_eq
        rw [hTgt]
        exact hEndEq v
      have heMem : eCat ∈ (vertexSpannedSubcomplex
          (catInfinity.vertexPredicate (fun _ _ F ↦ PreservesKappaSmallColimits F κ) X.1 X.1)).obj (op ⦋1⦌) := by
        intro i
        rcases zero_to_one_cases i with rfl | rfl
        · change catInfinity.vertexPredicate _ X.1 X.1 ((X.1 ⟶[SSet.{u + 2}] X.1).δ (1 : Fin 2) eCat)
          rw [hd1]
          exact (mem_vertexSpannedSubcomplex_zero_iff _ _).1 uV.property
        · change catInfinity.vertexPredicate _ X.1 X.1 ((X.1 ⟶[SSet.{u + 2}] X.1).δ (0 : Fin 2) eCat)
          rw [hd0]
          exact (mem_vertexSpannedSubcomplex_zero_iff _ _).1 vV.property
      exact π₀.sound (Edge.mk ⟨eCat, heMem⟩ (Subtype.ext hd1) (Subtype.ext hd0))
    refine ⟨{
      hom := homMk (C := Ccat) fV
      inv := homMk (C := Ccat) gV
      hom_inv_id := by
        have hComp : (eComp SSet.{u + 2} (A : Ccat) (B : Ccat) (A : Ccat)).app (op ⦋0⦌) (fV, gV) =
            ⟨(catInfinity.homVertexEquiv A.1 A.1).symm (f ≫ g),
              (mem_vertexSpannedSubcomplex_zero_iff _ _).2 (by
                simpa only [catInfinity.vertexPredicate, Equiv.apply_symm_apply] using
                  preservesKappaSmallColimits_comp hfRex hgRex)⟩ := by
          apply Subtype.ext
          exact catInfinity.homVertexEquiv_symm_comp f g
        have hId : (eId SSet.{u + 2} (A : Ccat)).app (op ⦋0⦌) PUnit.unit =
            ⟨(catInfinity.homVertexEquiv A.1 A.1).symm (𝟙 A.1.1),
              (mem_vertexSpannedSubcomplex_zero_iff _ _).2 (by
                simpa only [catInfinity.vertexPredicate, Equiv.apply_symm_apply] using
                  preservesKappaSmallColimits_id A.1.1 κ)⟩ := by
          apply Subtype.ext
          change idVertex (C := catInfinitySimplicial.{u + 1}) A.1 =
            (catInfinity.homVertexEquiv A.1 A.1).symm (𝟙 A.1.1)
          exact ((catInfinity.homVertexEquiv A.1 A.1).symm_apply_eq.2
            (catInfinity.homVertexEquiv_idVertex A.1).symm).symm
        rw [homMk_comp, ← homMk_id, hComp, hId]
        exact hHomToEq A (preservesKappaSmallColimits_comp hfRex hgRex)
          (preservesKappaSmallColimits_id A.1.1 κ)
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg)
      inv_hom_id := by
        have hComp : (eComp SSet.{u + 2} (B : Ccat) (A : Ccat) (B : Ccat)).app (op ⦋0⦌) (gV, fV) =
            ⟨(catInfinity.homVertexEquiv B.1 B.1).symm (g ≫ f),
              (mem_vertexSpannedSubcomplex_zero_iff _ _).2 (by
                simpa only [catInfinity.vertexPredicate, Equiv.apply_symm_apply] using
                  preservesKappaSmallColimits_comp hgRex hfRex)⟩ := by
          apply Subtype.ext
          exact catInfinity.homVertexEquiv_symm_comp g f
        have hId : (eId SSet.{u + 2} (B : Ccat)).app (op ⦋0⦌) PUnit.unit =
            ⟨(catInfinity.homVertexEquiv B.1 B.1).symm (𝟙 B.1.1),
              (mem_vertexSpannedSubcomplex_zero_iff _ _).2 (by
                simpa only [catInfinity.vertexPredicate, Equiv.apply_symm_apply] using
                  preservesKappaSmallColimits_id B.1.1 κ)⟩ := by
          apply Subtype.ext
          change idVertex (C := catInfinitySimplicial.{u + 1}) B.1 =
            (catInfinity.homVertexEquiv B.1 B.1).symm (𝟙 B.1.1)
          exact ((catInfinity.homVertexEquiv B.1 B.1).symm_apply_eq.2
            (catInfinity.homVertexEquiv_idVertex B.1).symm).symm
        rw [homMk_comp, ← homMk_id, hComp, hId]
        exact hHomToEq B (preservesKappaSmallColimits_comp hgRex hfRex)
          (preservesKappaSmallColimits_id B.1.1 κ)
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf) }⟩
where
  zero_to_one_cases (i : ⦋0⦌ ⟶ ⦋1⦌) :
      i = SimplexCategory.δ 1 ∨ i = SimplexCategory.δ 0 := by
    rw [SimplexCategory.eq_const_of_zero i]
    generalize i.toOrderHom 0 = a
    fin_cases a
    · left; ext x; fin_cases x; rfl
    · right; ext x; fin_cases x; rfl

/-- **HTT Proposition 5.5.7.8(2).** An object `E` of `\widehat{Cat}_∞^{Rex(κ)}` belongs to the
essential image of `θ : Pr^L_κ ⟶ \widehat{Cat}_∞^{Rex(κ)}` if and only if its underlying
quasicategory is essentially `u`-small and idempotent complete. -/
theorem mem_essImage_compactObjectsFunctor_iff (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (E : (catRexKappa.{u, u + 1} κ : SSet.{u + 2}).HomotopyCategory) :
    (mapHomotopyCategory (compactObjectsFunctor.{u} κ hκ)).essImage E ↔
      IsEssentiallySmallQuasicategory.{u}
          (catInfinity.vertexEquiv
            ((catRexKappa.{u, u + 1} κ).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E))).1 ∧
        IsIdempotentComplete
          (catInfinity.vertexEquiv
            ((catRexKappa.{u, u + 1} κ).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E))).1 := by
  let Ccat := ForgetEnrichment SSet.{u + 2} (catRexKappaSimplicial.{u, u + 1} κ)
  let Pcat := ForgetEnrichment SSet.{u + 2} (prLKappaSimplicial.{u, u + 1} κ)
  let eRex := catRexKappaNerveIso.{u, u + 1} κ
  let ePrL := prLKappaNerveIso.{u, u + 1} κ
  let B : catRexKappaSimplicial.{u, u + 1} κ :=
    simplicialNerveVertexEquiv Ccat (eRex.inv.app (op ⦋0⦌) (HomotopyCategory.objEquiv E))
  have hBVertex : eRex.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Ccat).symm B) =
      HomotopyCategory.objEquiv E := by
    have h1 : (simplicialNerveVertexEquiv Ccat).symm B =
        eRex.inv.app (op ⦋0⦌) (HomotopyCategory.objEquiv E) :=
      Equiv.symm_apply_apply _ _
    rw [h1]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eRex.inv_hom_id (op ⦋0⦌)) _
  have hBEq : catInfinity.vertexEquiv
      ((catRexKappa.{u, u + 1} κ).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E)) = B.1 := by
    rw [← hBVertex]
    have hNat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (catRexKappaNerveIso_hom_ι.{u, u + 1} κ) (op ⦋0⦌))
      ((simplicialNerveVertexEquiv Ccat).symm B)
    change catInfinity.vertexEquiv (((eRex.hom ≫ (catRexKappa.{u, u + 1} κ).ι).app (op ⦋0⦌))
      ((simplicialNerveVertexEquiv Ccat).symm B)) = B.1
    rw [hNat]
    exact (coherentNerveVertexEquiv_eval _).trans rfl
  rw [hBEq]
  let : B.1.1.Quasicategory := B.1.2
  have hEObj : E = HomotopyCategory.mk (eRex.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Ccat).symm B)) := by
    rw [hBVertex]
    exact (Equiv.symm_apply_apply HomotopyCategory.objEquiv E).symm
  rw [← exists_categoricalEquivalence_kappaCompactObjects_iff hκ B.2]
  constructor
  · rintro ⟨X, ⟨iso⟩⟩
    let C : prLKappaSimplicial.{u, u + 1} κ :=
      simplicialNerveVertexEquiv Pcat (ePrL.inv.app (op ⦋0⦌) (HomotopyCategory.objEquiv X))
    have hθX : (mapHomotopyCategory (compactObjectsFunctor.{u} κ hκ)).obj X =
        HomotopyCategory.mk (eRex.hom.app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv Ccat).symm (compactObjectsObj κ hκ C))) := by
      change HomotopyCategory.mk ((compactObjectsFunctor.{u} κ hκ).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv X)) = _
      congr 1
      dsimp only [compactObjectsFunctor]
      have h1 : (simplicialNerveVertexEquiv Pcat).symm C =
          ePrL.inv.app (op ⦋0⦌) (HomotopyCategory.objEquiv X) :=
        Equiv.symm_apply_apply _ _
      change eRex.hom.app (op ⦋0⦌)
        ((simplicialNerveFunctor.map (compactObjectsFunctorSimplicial κ hκ)).app (op ⦋0⦌)
          (ePrL.inv.app (op ⦋0⦌) (HomotopyCategory.objEquiv X))) = _
      rw [← h1]
      congr 1
      apply (simplicialNerveVertexEquiv Ccat).injective
      rw [Equiv.apply_symm_apply]
      rfl
    have hIso' : Nonempty (HomotopyCategory.mk (eRex.hom.app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv Ccat).symm (compactObjectsObj κ hκ C))) ≅
        HomotopyCategory.mk (eRex.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Ccat).symm B))) :=
      ⟨(eqToIso hθX).symm ≪≫ iso ≪≫ eqToIso hEObj⟩
    obtain ⟨e, he⟩ := (nonempty_iso_catRexKappa_iff_exists_categoricalEquivalence κ
      (compactObjectsObj κ hκ C) B).1 hIso'
    exact ⟨C.1.1, C.1.2, C.2, e, he⟩
  · rintro ⟨C, hCq, hCG, e, he⟩
    let Cobj : prLKappaSimplicial.{u, u + 1} κ := ⟨⟨C, hCq⟩, hCG⟩
    obtain ⟨iso⟩ := (nonempty_iso_catRexKappa_iff_exists_categoricalEquivalence κ
      (compactObjectsObj κ hκ Cobj) B).2 ⟨e, he⟩
    refine ⟨HomotopyCategory.mk (ePrL.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Pcat).symm Cobj)), ⟨?_⟩⟩
    have hObj : (mapHomotopyCategory (compactObjectsFunctor.{u} κ hκ)).obj
        (HomotopyCategory.mk (ePrL.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Pcat).symm Cobj))) =
        HomotopyCategory.mk (eRex.hom.app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv Ccat).symm (compactObjectsObj κ hκ Cobj))) := by
      change HomotopyCategory.mk ((compactObjectsFunctor.{u} κ hκ).app (op ⦋0⦌)
        (ePrL.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Pcat).symm Cobj))) = _
      congr 1
      dsimp only [compactObjectsFunctor]
      have hCancel : ePrL.inv.app (op ⦋0⦌) (ePrL.hom.app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv Pcat).symm Cobj)) =
          (simplicialNerveVertexEquiv Pcat).symm Cobj :=
        ConcreteCategory.congr_hom (NatTrans.congr_app ePrL.hom_inv_id (op ⦋0⦌))
          ((simplicialNerveVertexEquiv Pcat).symm Cobj)
      change eRex.hom.app (op ⦋0⦌)
        ((simplicialNerveFunctor.map (compactObjectsFunctorSimplicial κ hκ)).app (op ⦋0⦌)
          (ePrL.inv.app (op ⦋0⦌) (ePrL.hom.app (op ⦋0⦌) ((simplicialNerveVertexEquiv Pcat).symm Cobj)))) = _
      rw [hCancel]
      congr 1
      apply (simplicialNerveVertexEquiv Ccat).injective
      rw [Equiv.apply_symm_apply]
      rfl
    exact eqToIso hObj ≪≫ iso ≪≫ (eqToIso hEObj).symm

/-- **HTT Proposition 5.5.7.8 (combined statement).** For any regular cardinal `κ`, the nerve
`θ : Pr^L_κ ⟶ \widehat{Cat}_∞^{Rex(κ)}` of the simplicial `κ`-compact-objects functor is fully
faithful, and its essential image consists precisely of the essentially small idempotent-complete
objects of `\widehat{Cat}_∞^{Rex(κ)}`. -/
theorem proposition_5_5_7_8 (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (compactObjectsFunctor.{u} κ hκ) ∧
      ∀ E : (catRexKappa.{u, u + 1} κ : SSet.{u + 2}).HomotopyCategory,
        (mapHomotopyCategory (compactObjectsFunctor.{u} κ hκ)).essImage E ↔
          IsEssentiallySmallQuasicategory.{u}
              (catInfinity.vertexEquiv
                ((catRexKappa.{u, u + 1} κ).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E))).1 ∧
            IsIdempotentComplete
              (catInfinity.vertexEquiv
                ((catRexKappa.{u, u + 1} κ).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E))).1 :=
  ⟨isFullyFaithful_compactObjectsFunctor κ hκ, mem_essImage_compactObjectsFunctor_iff κ hκ⟩

/-- **HTT Proposition 5.5.7.8 + Remark 5.5.7.9 (`κ > ω`).** When `κ` is an uncountable regular
cardinal, idempotent completeness in clause (2) is superfluous: an object of
`\widehat{Cat}_∞^{Rex(κ)}` lies in the essential image of `θ` if and only if it is essentially
`u`-small. -/
theorem mem_essImage_compactObjectsFunctor_iff_of_aleph0_lt (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (hω : Cardinal.aleph0.{u} < κ)
    (E : (catRexKappa.{u, u + 1} κ : SSet.{u + 2}).HomotopyCategory) :
    (mapHomotopyCategory (compactObjectsFunctor.{u} κ hκ)).essImage E ↔
      IsEssentiallySmallQuasicategory.{u}
        (catInfinity.vertexEquiv
          ((catRexKappa.{u, u + 1} κ).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E))).1 := by
  rw [mem_essImage_compactObjectsFunctor_iff κ hκ E]
  let V := catInfinity.vertexEquiv
    ((catRexKappa.{u, u + 1} κ).ι.app (op ⦋0⦌) (HomotopyCategory.objEquiv E))
  have hHas : HasKappaSmallColimits V.1 κ :=
    (mem_catInfinitySubcategory_zero_iff
      (fun C _ ↦ preservesKappaSmallColimits_id C.1 κ) _).1
      (HomotopyCategory.objEquiv E).property
  have hClosed : IsKappaClosed V.1 κ := (isKappaClosed_iff_shared V.1 κ).2 ⟨V.2, hκ, hHas⟩
  exact hClosed.essentiallySmall_and_isIdempotentComplete_iff hω

end

end HigherToposTheory.CompactlyGeneratedEquivalence
