module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories

/-!
# Limits in `Pr^R_κ` (HTT Proposition 5.5.7.6) from its cited inputs

[HTT §5.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=521) (April 9, 2017, printed
p. 503). Proposition 5.5.7.6 says that `Pr^R_κ` admits small limits and that the inclusion
`Pr^R_κ ⊆ \widehat{Cat}_∞` preserves them.

## Definition 5.5.3.1

`prRSubcategory` and `prLSubcategory` are the subcategories of `catInfinity.{max u v}` on the presentable
quasicategories whose morphisms are the accessible limit-preserving functors, respectively the
colimit-preserving functors. Accessibility of a functor (HTT Definition 5.4.2.5) is
`κ`-continuity for some `u`-small regular cardinal `κ`, written out in place. `prLOp` in
`Chapter6.UniversalColimitsClassification` is the opposite form of `prLSubcategory`.

## The cited inputs

The printed proof reduces Proposition 5.5.7.6 to results that are not in the Book. They enter
as explicit hypotheses, each stating a printed result for subcategories of `\widehat{Cat}_∞`:

* `LargeCatInfinityHasSmallLimits`: `\widehat{Cat}_∞` admits small limits (HTT §3.3.3 with
  Corollary 4.2.4.8).
* `IsClosedUnderSmallLimitDiagrams largePrR`: Theorem 5.5.3.18 in the form its printed proof
  establishes. A limit diagram in `\widehat{Cat}_∞` of a small diagram in `Pr^R` lies in
  `Pr^R`, and a functor from a presentable ∞-category into the limit whose composites with the
  projections are in `Pr^R` is in `Pr^R`.
* `IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered κ)`: Remark 5.4.7.13, first case,
  for the class of small `κ`-filtered simplicial sets. The subcategory of ∞-categories with
  small `κ`-filtered colimits and `κ`-continuous functors is closed under small limits in
  `\widehat{Cat}_∞`; in particular `κ`-filtered colimits in a limit are computed pointwise.
  This is the citation for pointwise `κ`-filtered colimits. Proposition 5.5.3.13 concerns
  limits in `Pr^L` and does not apply.
* `LimitOfPrRKappaIsKappaAccessible κ`: the step of the printed proof deduced from Lemma 6.3.3.7
  and Proposition 5.5.7.2. The limit of a small diagram in `Pr^R_κ` is `κ`-accessible.

## Proposition 5.5.7.6

From these inputs, `prRKappa_isClosedUnderSmallLimitDiagrams` proves that `Pr^R_κ` is closed
under small limit diagrams in `\widehat{Cat}_∞` in the same sense. Then
`exists_isLimitDiagram_largePrRKappa` proves that every small diagram in `Pr^R_κ` has a limit
in `Pr^R_κ` whose image in `\widehat{Cat}_∞` is a limit. The transfer goes through
`isLimitDiagram_of_isEdgeDeterminedSubcomplex`, because `Pr^R_κ` is edge-determined.

For the second half, `preservesSmallLimitDiagrams_largePrRKappa_ι` proves that the inclusion
carries every small limit diagram of `Pr^R_κ` to a limit diagram. Any limit of a diagram in
`Pr^R_κ` and the limit constructed above are both final in the overcategory, so they are joined
by an invertible edge there. Its image in the quasicategory `\widehat{Cat}_∞` is an invertible
edge into a limit, so its source is a limit too. `largePrRKappa_hasSmallLimits_and_preserves` combines the two halves.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Definition 5.5.3.1 -/

set_option linter.checkUnivs false in
/-- **HTT Definition 5.5.3.1 (`Pr^R`).** The subcategory of `catInfinity.{max u v}` whose
objects are the presentable quasicategories and whose morphisms are the accessible functors
(`κ`-continuous for some `u`-small regular `κ`, HTT Definition 5.4.2.5) preserving `u`-small
limits. At `v = u + 1` it is `Pr^R ⊆ \widehat{Cat}_∞` (`largePrR`). -/
@[expose] def prRSubcategory : (catInfinity.{max u v}).Subcomplex :=
  catInfinitySubcategory.{max u v}
    (fun C ↦ IsPresentableQuasicategory.{u, max u v} C.1)
    (fun _ _ G ↦ (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max u v, u, u} G κ) ∧
      PreservesSmallLimitDiagrams.{u} G)

/-- **HTT Definition 5.5.3.1** `Pr^R ⊆ \widehat{Cat}_∞`. -/
abbrev largePrR : (largeCatInfinity.{u}).Subcomplex := prRSubcategory.{u, u + 1}

set_option linter.checkUnivs false in
/-- **HTT Definition 5.5.3.1 (`Pr^L`).** The subcategory of `catInfinity.{max u v}` whose
objects are the presentable quasicategories and whose morphisms are the functors preserving
`u`-small colimits. -/
@[expose] def prLSubcategory : (catInfinity.{max u v}).Subcomplex :=
  catInfinitySubcategory.{max u v}
    (fun C ↦ IsPresentableQuasicategory.{u, max u v} C.1)
    (fun _ _ F ↦ PresheafAmbient.PreservesSmallColimits.{u} F)

/-- **HTT Definition 5.5.3.1** `Pr^L ⊆ \widehat{Cat}_∞`. -/
abbrev largePrL : (largeCatInfinity.{u}).Subcomplex := prLSubcategory.{u, u + 1}

/-- The subcategory of `catInfinity.{max u v}` of quasicategories admitting `u`-small
`κ`-filtered colimits and `κ`-continuous functors (HTT Remark 5.4.7.13, first case, for the
small `κ`-filtered simplicial sets). -/
@[expose] def catKappaFiltered (κ : Cardinal.{u}) : (catInfinity.{max u v}).Subcomplex :=
  catInfinitySubcategory.{max u v}
    (fun C ↦ HasSmallKappaFilteredColimits.{max u v, u, u} C.1 κ)
    (fun _ _ G ↦ IsSmallKappaContinuous.{max u v, u, u} G κ)

/-- The subcategory of `\widehat{Cat}_∞` of ∞-categories admitting small `κ`-filtered colimits
and `κ`-continuous functors. -/
abbrev largeCatKappaFiltered (κ : Cardinal.{u}) : (largeCatInfinity.{u}).Subcomplex :=
  catKappaFiltered.{u, u + 1} κ

/-- Enlarging the predicates enlarges the subcategory. -/
theorem catInfinitySubcategory_mono {P P' : SmallQuasicategory.{u} → Prop}
    {R R' : ∀ C D : SmallQuasicategory.{u}, (C.1 ⟶ D.1) → Prop} (hP : ∀ C, P C → P' C)
    (hR : ∀ C D G, R C D G → R' C D G) :
    catInfinitySubcategory P R ≤ catInfinitySubcategory P' R' :=
  fun _ _ hσ ↦ ⟨fun i ↦ hP _ (hσ.1 i), fun θ C D f hf ↦ hR _ _ _ (hσ.2 θ C D f hf)⟩

theorem prRKappa_le_prR (κ : Cardinal.{u}) : prRKappa.{u, v} κ ≤ prRSubcategory.{u, v} :=
  catInfinitySubcategory_mono (fun _ h ↦ h.1) (fun _ _ _ h ↦ ⟨⟨κ, h.1⟩, h.2⟩)

theorem prRKappa_le_catKappaFiltered (κ : Cardinal.{u}) :
    prRKappa.{u, v} κ ≤ catKappaFiltered.{u, v} κ :=
  catInfinitySubcategory_mono (fun _ h ↦ h.2.1) (fun _ _ _ h ↦ h.1)

/-- A map into `Cat∞` factors through `Pr^R_κ` when it factors through `Pr^R` and through the
subcategory of `κ`-filtered colimits and `κ`-continuous functors, and its vertices are
`κ`-accessible. -/
theorem range_le_prRKappa {T : SSet.{max u v + 1}} {κ : Cardinal.{u}}
    (χ : T ⟶ catInfinity.{max u v}) (hR : Subcomplex.range χ ≤ prRSubcategory.{u, v})
    (hK : Subcomplex.range χ ≤ catKappaFiltered.{u, v} κ)
    (hacc : ∀ x : T _⦋0⦌, IsKappaAccessibleQuasicategory.{max u v, u, u}
      (catInfinity.vertexEquiv (χ.app _ x)).1 κ) :
    Subcomplex.range χ ≤ prRKappa.{u, v} κ := by
  rw [prRSubcategory, range_le_catInfinitySubcategory_iff] at hR
  rw [catKappaFiltered, range_le_catInfinitySubcategory_iff] at hK
  rw [prRKappa, range_le_catInfinitySubcategory_iff]
  exact ⟨fun x ↦ ⟨hR.1 x, hacc x⟩, fun e C D f hf ↦ ⟨hK.2 e C D f hf, (hR.2 e C D f hf).2⟩⟩

private theorem isKappaAccessible_of_mem {κ : Cardinal.{u}} {x : catInfinity.{max u v} _⦋0⦌}
    (hx : x ∈ (prRKappa.{u, v} κ).obj (op ⦋0⦌)) :
    IsKappaAccessibleQuasicategory.{max u v, u, u} (catInfinity.vertexEquiv x).1 κ := by
  have h := hx.1 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at h
  exact h.2

/-! ### The cited inputs -/

/-- `\widehat{Cat}_∞` admits small limits (HTT §3.3.3 with Corollary 4.2.4.8): every diagram
of `u`-small shape has a limit diagram. -/
@[expose] def LargeCatInfinityHasSmallLimits : Prop :=
  ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (p : K ⟶ largeCatInfinity.{u}),
    ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u},
      simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c

/-- A subcategory `D ⊆ \widehat{Cat}_∞` is closed under small limit diagrams if every limit
diagram in `\widehat{Cat}_∞` of a `u`-small diagram in `D` lies in `D`, and every edge of the
overcategory from a cone in `D` to it has its apex edge in `D`: a functor into the limit whose
composites with the projections are morphisms of `D` is a morphism of `D`. -/
@[expose] def IsClosedUnderSmallLimitDiagrams (D : (largeCatInfinity.{u}).Subcomplex) : Prop :=
  ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u}),
    Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ D → IsLimitDiagram c →
      Subcomplex.range c ≤ D ∧
        ∀ F : simplicialJoin (Δ[1] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u},
          simplicialJoinInr _ K ≫ F = simplicialJoinInr _ K ≫ c →
          Subcomplex.range
              (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K) ≫ F) ≤ D →
          simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F = c →
          Subcomplex.range (simplicialJoinInl _ K ≫ F) ≤ D

/-- The step of the printed proof of HTT Proposition 5.5.7.6 deduced from Lemma 6.3.3.7 and
Proposition 5.5.7.2: the limit in `\widehat{Cat}_∞` of a small diagram in `Pr^R_κ` is
`κ`-accessible. -/
@[expose] def LimitOfPrRKappaIsKappaAccessible (κ : Cardinal.{u}) : Prop :=
  ∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ largeCatInfinity.{u}),
    Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ largePrRKappa.{u} κ → IsLimitDiagram c →
      ∀ x : (Δ[0] : SSet.{u + 2}) _⦋0⦌, IsKappaAccessibleQuasicategory.{u + 1, u, u}
        (catInfinity.vertexEquiv ((simplicialJoinInl _ K ≫ c).app _ x)).1 κ

/-! ### Proposition 5.5.7.6 -/

/-- **HTT Proposition 5.5.7.6 (closure form), from its cited inputs.** Given Theorem 5.5.3.18
and Remark 5.4.7.13 in closure form and the step deduced from Lemma 6.3.3.7 and
Proposition 5.5.7.2, `Pr^R_κ` is closed under small limit diagrams in `\widehat{Cat}_∞`. -/
theorem prRKappa_isClosedUnderSmallLimitDiagrams {κ : Cardinal.{u}}
    (hPrR : IsClosedUnderSmallLimitDiagrams largePrR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ))
    (hAcc : LimitOfPrRKappaIsKappaAccessible.{u} κ) :
    IsClosedUnderSmallLimitDiagrams (largePrRKappa.{u} κ) := by
  intro K _ c hp hc
  obtain ⟨hcR, hFR⟩ := hPrR c (hp.trans (prRKappa_le_prR.{u, u + 1} κ)) hc
  obtain ⟨hcK, hFK⟩ := hFilt c (hp.trans (prRKappa_le_catKappaFiltered.{u, u + 1} κ)) hc
  have hcD : Subcomplex.range c ≤ largePrRKappa.{u} κ := by
    refine range_le_prRKappa.{u, u + 1} c hcR hcK fun x ↦ ?_
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 2}) K x with ⟨y, rfl⟩ | ⟨k, rfl⟩
    · exact hAcc c hp hc y
    · exact isKappaAccessible_of_mem.{u, u + 1} (hp _ ⟨k, rfl⟩)
  refine ⟨hcD, fun F hFinr h1 h0 ↦ ?_⟩
  have h0' : Subcomplex.range
      (simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F) ≤
        largePrRKappa.{u} κ := h0 ▸ hcD
  refine range_le_prRKappa.{u, u + 1} _ (hFR F hFinr (h1.trans (prRKappa_le_prR.{u, u + 1} κ)) h0)
    (hFK F hFinr (h1.trans (prRKappa_le_catKappaFiltered.{u, u + 1} κ)) h0) fun x ↦ ?_
  exact isKappaAccessible_of_mem.{u, u + 1} (simplicialJoinInl_app_mem_of_endpoints F h1 h0' x)

/-- **HTT Proposition 5.5.7.6 (existence of limits), from its cited inputs.** Every small
diagram in `Pr^R_κ` has a limit diagram in `Pr^R_κ` whose image in `\widehat{Cat}_∞` is a limit
diagram. The inputs are the small limits of `\widehat{Cat}_∞`, Theorem 5.5.3.18 and
Remark 5.4.7.13 in closure form, and the step deduced from Lemma 6.3.3.7 and
Proposition 5.5.7.2. -/
theorem exists_isLimitDiagram_largePrRKappa {κ : Cardinal.{u}}
    (hLim : LargeCatInfinityHasSmallLimits.{u})
    (hPrR : IsClosedUnderSmallLimitDiagrams largePrR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ))
    (hAcc : LimitOfPrRKappaIsKappaAccessible.{u} κ)
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2})) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}),
      simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c ∧
        IsLimitDiagram (c ≫ (largePrRKappa.{u} κ).ι) := by
  let D := largePrRKappa.{u} κ
  obtain ⟨c, hcp, hc⟩ := hLim (p ≫ D.ι)
  have hp : Subcomplex.range (simplicialJoinInr _ K ≫ c) ≤ D := by
    rw [hcp]
    rintro _ _ ⟨k, rfl⟩
    exact (p.app _ k).property
  obtain ⟨hcD, hF⟩ := prRKappa_isClosedUnderSmallLimitDiagrams hPrR hFilt hAcc c hp hc
  have hlift : Subcomplex.lift c hcD ≫ D.ι = c := Subcomplex.lift_ι _ _
  refine ⟨Subcomplex.lift c hcD, ?_, ?_, ?_⟩
  · apply (cancel_mono D.ι).1
    rw [Category.assoc, hlift, hcp]
  · refine isLimitDiagram_of_isEdgeDeterminedSubcomplex (prRKappa_isEdgeDetermined κ) _
      (by rw [hlift]; exact hc) fun F hFinr h1 h0 ↦ ?_
    rw [hlift] at hFinr h0
    exact hF F hFinr h1 h0
  · rw [hlift]
    exact hc

/-- **HTT Proposition 5.5.7.6 (preservation), from its cited inputs.** The inclusion
`Pr^R_κ ⊆ \widehat{Cat}_∞` carries every small limit diagram of `Pr^R_κ` to a limit diagram.
A limit `q` of a diagram in `Pr^R_κ` and the limit `c` of `exists_isLimitDiagram_largePrRKappa`
are both final in the overcategory of `Pr^R_κ`; the image of `c` in `\widehat{Cat}_∞` is a limit,
hence so is the image of `q` (`isLimitDiagram_comp_ι_of_isLimitDiagram`). -/
theorem preservesSmallLimitDiagrams_largePrRKappa_ι {κ : Cardinal.{u}}
    (hLim : LargeCatInfinityHasSmallLimits.{u})
    (hPrR : IsClosedUnderSmallLimitDiagrams largePrR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ))
    (hAcc : LimitOfPrRKappaIsKappaAccessible.{u} κ) :
    PreservesSmallLimitDiagrams.{u} (largePrRKappa.{u} κ).ι := by
  intro K _ q hq
  obtain ⟨c, hcp, hc, hcC⟩ :=
    exists_isLimitDiagram_largePrRKappa hLim hPrR hFilt hAcc (simplicialJoinInr _ K ≫ q)
  exact isLimitDiagram_comp_ι_of_isLimitDiagram q c hcp.symm hq hc hcC

/-- **HTT Proposition 5.5.7.6, from its cited inputs.** Let `κ` be a regular cardinal. The
∞-category `Pr^R_κ` admits small limits, and the inclusion `Pr^R_κ ⊆ \widehat{Cat}_∞` preserves
small limits. The inputs are the small limits of `\widehat{Cat}_∞` (HTT §3.3.3 with
Corollary 4.2.4.8), Theorem 5.5.3.18 and Remark 5.4.7.13 in closure form, and the step of the
printed proof deduced from Lemma 6.3.3.7 and Proposition 5.5.7.2. -/
theorem largePrRKappa_hasSmallLimits_and_preserves {κ : Cardinal.{u}}
    (hLim : LargeCatInfinityHasSmallLimits.{u})
    (hPrR : IsClosedUnderSmallLimitDiagrams largePrR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} κ))
    (hAcc : LimitOfPrRKappaIsKappaAccessible.{u} κ) :
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2})),
      ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c) ∧
      PreservesSmallLimitDiagrams.{u} (largePrRKappa.{u} κ).ι := by
  refine ⟨fun p ↦ ?_, preservesSmallLimitDiagrams_largePrRKappa_ι hLim hPrR hFilt hAcc⟩
  obtain ⟨c, hcp, hc, -⟩ := exists_isLimitDiagram_largePrRKappa hLim hPrR hFilt hAcc p
  exact ⟨c, hcp, hc⟩

end

end HigherToposTheory
