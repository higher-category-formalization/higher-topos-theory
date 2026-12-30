module

public import HigherToposTheory.Chapter5.CorepresentedGenerators
public import HigherToposTheory.Chapter5.IndCanonicalRepresentative
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.IndObjectCharacterizations

/-!
# Universal property and equivalence criterion for `Ind_κ(C)`

Formalizes
[HTT Proposition 5.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=424)
(printed p. 406) and
[HTT Proposition 5.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=425)
(printed pp. 407–408), April 9, 2017.

Let `C : SSet.{u}` be a small quasicategory, `κ : Cardinal.{v}` a regular cardinal,
and `D : SSet.{u + 1}` a quasicategory admitting `u`-small `κ`-filtered colimits.
Write `j := printedIndYoneda C hκ : ulift C ⟶ Ind_κ(C)` for the Yoneda embedding into
the canonical full subcategory `indObjects C κ ⊆ printedPresheaves C`.

* **HTT Proposition 5.3.5.10** (`categoricalEquivalences_printedIndYonedaRestriction`,
  `exists_kappaContinuous_extension`, `areHomotopic_of_printedIndYoneda_comp`,
  `extensionSpace_printedIndYoneda_contractibleKan`):
  precomposition with `j` defines a categorical equivalence from the full subcategory
  of `κ`-continuous functors `Ind_κ(C) ⟶ D` to `Fun(C, D)`, so every functor `f : C ⟶ D`
  extends to a `κ`-continuous functor `Ind_κ(C) ⟶ D` uniquely up to a contractible Kan
  complex of choices.
* **HTT Proposition 5.3.5.11 (1)** (`isFullyFaithful_of_kappaContinuous`):
  if `F : Ind_κ(C) ⟶ D` is `κ`-continuous, `j ≫ F` is fully faithful, and every
  `(j ≫ F)(c)` is `κ`-compact in `D`, then `F` is fully faithful.
* **HTT Proposition 5.3.5.11 (2)** (`categoricalEquivalences_iff_of_kappaContinuous`,
  `categoricalEquivalences_iff_factors_kappaCompactObjects_of_kappaContinuous`):
  a `κ`-continuous functor `F : Ind_κ(C) ⟶ D` yields a categorical equivalence precisely
  when `j ≫ F` is fully faithful, factors through the full subcategory
  `kappaCompactObjects D κ` of `κ`-compact objects, and generates `D` under `u`-small
  `κ`-filtered colimits.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.IndCanonicalRepresentative
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.IndEquivalenceCriterion

noncomputable section

/-! ### Helper bridges for `κ`-compactness and colimit generation -/

private theorem simplicialRightCone_vertex_cases {K : SSet.{w}}
    (z : (simplicialRightCone K) _⦋0⦌) :
    (∃ k : K _⦋0⦌, (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k = z) ∨
      z = simplicialRightConeVertex K := by
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{w}) z with ⟨k, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · right
    have ha : (SSet.const a : (Δ[0] : SSet.{w}) ⟶ Δ[0]) = 𝟙 Δ[0] :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have h := congrArg (fun u : (Δ[0] : SSet.{w}) ⟶ Δ[0] ↦
      SSet.yonedaEquiv (u ≫ simplicialRightConePoint.app K)) ha
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Category.id_comp] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_of_fullSubcategory_ind {K C : SSet.{w}}
    (P : ObjectProperty C.HomotopyCategory)
    (q : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{w}))
    (hq : IsColimitDiagram (q ≫ (fullSubcategory C P).ι)) : IsColimitDiagram q := by
  let i := (fullSubcategory C P).ι
  let p := simplicialJoinInl K Δ[0] ≫ q
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let d := (simplicialUndercategoryPostcomp p i).app (op ⦋0⦌) c
  have hc : (simplicialUndercategoryVertexEquiv p c).val = q := by
    rw [Equiv.apply_symm_apply]
  have hd : (simplicialUndercategoryVertexEquiv (p ≫ i) d).val = q ≫ i := by
    have hy : SSet.yonedaEquiv.symm d =
        SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryPostcomp p i := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [simplicialUndercategoryVertexEquiv_apply_val, hy, simplicialUndercategoryHomEquiv_postcomp,
      ← simplicialUndercategoryVertexEquiv_apply_val, hc]
  rw [← hc]
  apply (isInfinityColimit_iff_isColimitDiagram p c).1
  apply isInfinityColimit_of_fullSubcategory P p c
  change IsInfinityColimit (p ≫ i) d
  rw [isInfinityColimit_iff_isColimitDiagram (p ≫ i) d, hd]
  exact hq

/-- In a quasicategory admitting `u`-small `κ`-filtered colimits, `κ`-compactness of an
object agrees with its corepresented functor preserving colimits indexed by
`smallKappaFilteredShapes κ`. -/
theorem isKappaCompactObject_iff_corepresentedPreservesColimits {D : SSet.{w}}
    {κ : Cardinal.{v}} (hD : HasSmallKappaFilteredColimits.{w, v, u} D κ) (x : D _⦋0⦌) :
    IsKappaCompactObject.{w, v, u} κ x ↔
      CorepresentedPreservesColimits (smallKappaFilteredShapes.{u, v, w} κ) x := by
  constructor
  · intro hx K hK c hc
    let : FunctorToTypes.Small.{u} K := hK.1
    exact hx.2 hK.2 c hc
  · intro hx
    refine ⟨hD, fun {K} hSmall hK c hc ↦ hx ⟨hSmall, hK⟩ c hc⟩

/-- A functor factors through the full subcategory `kappaCompactObjects D κ` if and only
if every vertex lands in a `κ`-compact object of `D`. -/
theorem exists_factor_kappaCompactObjects_iff {S D : SSet.{w}} {κ : Cardinal.{v}} (f : S ⟶ D) :
    (∃ f₀ : S ⟶ (kappaCompactObjects.{w, v, u} D κ : SSet.{w}),
      f₀ ≫ (kappaCompactObjects.{w, v, u} D κ).ι = f) ↔
      ∀ s : S _⦋0⦌, IsKappaCompactObject.{w, v, u} κ (f.app (op ⦋0⦌) s) := by
  constructor
  · rintro ⟨f₀, hf₀⟩ s
    have h : (f₀.app (op ⦋0⦌) s).val = f.app (op ⦋0⦌) s :=
      congrArg (fun g : S ⟶ D ↦ g.app (op ⦋0⦌) s) hf₀
    exact (mem_kappaCompactObjects_obj_zero (f.app (op ⦋0⦌) s)).1
      (h ▸ (f₀.app (op ⦋0⦌) s).property)
  · intro h
    refine ⟨Subcomplex.lift f (range_le_fullSubcategory_of_vertices _ _ fun s ↦ h s),
      Subcomplex.lift_ι _ _⟩

/-- Categorical equivalences preserve `κ`-compact objects between quasicategories admitting
`u`-small `κ`-filtered colimits. -/
theorem isKappaCompactObject_map_categoricalEquivalence {P D : SSet.{w}}
    [P.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    (hD : HasSmallKappaFilteredColimits.{w, v, u} D κ) {F : P ⟶ D}
    (hF : categoricalEquivalences F) {x : P _⦋0⦌}
    (hx : IsKappaCompactObject.{w, v, u} κ x) :
    IsKappaCompactObject.{w, v, u} κ (F.app (op ⦋0⦌) x) :=
  (isKappaCompactObject_iff_corepresentedPreservesColimits hD _).2
    (((isKappaCompactObject_iff_corepresentedPreservesColimits hx.1 x).1
      hx).map_categoricalEquivalence hF)

/-- The Yoneda embedding `printedIndYoneda C hκ` generates `indObjects C κ` under
`u`-small `κ`-filtered colimits. -/
theorem isGeneratedUnderColimits_printedIndYoneda (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsGeneratedUnderColimits (smallKappaFilteredShapes.{u, v, u + 1} κ)
      (printedIndYoneda C hκ) := by
  intro T hT hcol x
  let y : (indObjects C κ : SSet.{u + 1}) _⦋0⦌ := HomotopyCategory.objEquiv x
  have hyInd : IsIndObject C κ y.val := (mem_indObjects_obj_zero C κ y.val).1 y.property
  obtain ⟨I, hSmall, p, c, hI, hp, hc, hapex⟩ :=
    (isIndObject_iff_exists_filteredYonedaColimit_small hκ y.val).1 hyInd
  have hrange : Subcomplex.range c ≤ indObjects C κ := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    rcases simplicialRightCone_vertex_cases z with ⟨k, rfl⟩ | rfl
    · have hk : c.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) k) =
          printedYonedaVertex (p.app (op ⦋0⦌) k).down := by
        have h := congrArg (fun g : I ⟶ printedPresheaves C ↦ g.app (op ⦋0⦌) k) hp
        exact h
      rw [hk]
      exact isIndObject_printedYonedaVertex hκ _
    · have hv : c.app (op ⦋0⦌) (simplicialRightConeVertex I) = y.val := by
        rw [← hapex, SSet.yonedaEquiv_comp]
        rfl
      rw [hv]
      exact hyInd
  let c' : simplicialRightCone I ⟶ (indObjects C κ : SSet.{u + 1}) := Subcomplex.lift c hrange
  have hc'ι : c' ≫ (indObjects C κ).ι = c := Subcomplex.lift_ι c hrange
  have hc' : IsColimitDiagram c' :=
    isColimitDiagram_of_fullSubcategory_ind _ c' (hc'ι.symm ▸ hc)
  have hdiag : simplicialRightConeDiagram.app I ≫ c' = p ≫ printedIndYoneda C hκ := by
    apply (cancel_mono (indObjects C κ).ι).1
    rw [Category.assoc, hc'ι, hp, Category.assoc, printedIndYoneda_ι]
  have hmem : ∀ k : I _⦋0⦌, T (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app I ≫ c').app (op ⦋0⦌) k)) := by
    intro k
    rw [hdiag]
    exact hT (p.app (op ⦋0⦌) k)
  have hres := hcol I ⟨hSmall, hI⟩ c' hc' hmem
  have hEq : colimitConeApex c' = y := by
    apply Subtype.ext
    change (indObjects C κ).ι.app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c')) = y.val
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hc'ι, hapex]
  rw [hEq] at hres
  exact hres

/-! ### HTT Proposition 5.3.5.10: Universal property of `Ind_κ(C)` -/

/-- **HTT Proposition 5.3.5.10.** For a small quasicategory `C`, a regular cardinal `κ`,
and a quasicategory `D` admitting `u`-small `κ`-filtered colimits, precomposition with
`printedIndYoneda C hκ` induces a categorical equivalence from `κ`-continuous functors
`Ind_κ(C) ⟶ D` to `Fun(C, D)`. -/
theorem categoricalEquivalences_printedIndYonedaRestriction (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    categoricalEquivalences
      ((functorsPreservingColimits (smallKappaFilteredShapes.{u, v, u + 1} κ)
        (indObjects C κ : SSet.{u + 1}) D).ι ≫ (pre (printedIndYoneda C hκ)).app D) := by
  rw [← indYonedaEmbedding_eq_printedIndYoneda C κ hκ]
  exact categoricalEquivalences_indYonedaRestriction C hκ hD

/-- Consequence of **HTT Proposition 5.3.5.10**: every functor `f : ulift C ⟶ D` into a
quasicategory admitting `u`-small `κ`-filtered colimits extends along `printedIndYoneda C hκ`
to a `κ`-continuous functor `Ind_κ(C) ⟶ D`, up to homotopy. -/
theorem exists_kappaContinuous_extension (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    ∃ F : (indObjects C κ : SSet.{u + 1}) ⟶ D,
      IsSmallKappaContinuous.{u + 1, v, u} F κ ∧
        AreHomotopic (printedIndYoneda C hκ ≫ F) f := by
  obtain ⟨F, hFpres, hFhom⟩ :=
    (isFreeCocompletion_printedIndYoneda C κ hκ).exists_extension
      ((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ).2 hD)
      (fun _ _ h ↦ h.elim)
  exact ⟨F, (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff
    (hasSmallKappaFilteredColimits_indObjects C hκ) F).1 hFpres, hFhom⟩

/-- Consequence of **HTT Proposition 5.3.5.10**: two `κ`-continuous functors
`Ind_κ(C) ⟶ D` whose restrictions along `printedIndYoneda C hκ` are homotopic are
themselves homotopic. -/
theorem areHomotopic_of_printedIndYoneda_comp (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F F' : (indObjects C κ : SSet.{u + 1}) ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hF' : IsSmallKappaContinuous.{u + 1, v, u} F' κ)
    (h : AreHomotopic (printedIndYoneda C hκ ≫ F) (printedIndYoneda C hκ ≫ F')) :
    AreHomotopic F F' :=
  (isFreeCocompletion_printedIndYoneda C κ hκ).areHomotopic_of_comp
    ((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ).2 hD)
    ((preservesColimitsIndexedBy_smallKappaFilteredShapes_iff
      (hasSmallKappaFilteredColimits_indObjects C hκ) F).2 hF)
    ((preservesColimitsIndexedBy_smallKappaFilteredShapes_iff
      (hasSmallKappaFilteredColimits_indObjects C hκ) F').2 hF') h

/-- Consequence of **HTT Proposition 5.3.5.10**: the space of `κ`-continuous extensions
of `f : ulift C ⟶ D` along `printedIndYoneda C hκ` is a contractible Kan complex. -/
theorem extensionSpace_printedIndYoneda_contractibleKan (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    (extensionSpace (smallKappaFilteredShapes.{u, v, u + 1} κ) (printedIndYoneda C hκ) f).KanComplex ∧
      trivialKanFibrations (terminal.from
        (extensionSpace (smallKappaFilteredShapes.{u, v, u + 1} κ) (printedIndYoneda C hκ) f)) :=
  (isFreeCocompletion_printedIndYoneda C κ hκ).extensionSpace_contractibleKan
    ((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ).2 hD)
    (fun _ _ h ↦ h.elim)

/-! ### HTT Proposition 5.3.5.11: Full faithfulness and equivalence criterion -/

/-- **HTT Proposition 5.3.5.11 (1).** Given a `κ`-continuous functor `F : Ind_κ(C) ⟶ D`,
if `printedIndYoneda C hκ ≫ F` is fully faithful and sends every vertex of `C` to a
`κ`-compact object of `D`, then `F` is fully faithful. -/
theorem isFullyFaithful_of_kappaContinuous (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hff : SimplicialMap.IsFullyFaithful (printedIndYoneda C hκ ≫ F))
    (hcomp : ∀ c : C _⦋0⦌,
      IsKappaCompactObject.{u + 1, v, u} κ
        ((printedIndYoneda C hκ ≫ F).app (op ⦋0⦌) (ULift.up c))) :
    SimplicialMap.IsFullyFaithful F := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  refine isFullyFaithful_of_isGeneratedUnderColimits
    (𝒦 := smallKappaFilteredShapes.{u, v, u + 1} κ)
    (isGeneratedUnderColimits_printedIndYoneda C hκ)
    ((preservesColimitsIndexedBy_smallKappaFilteredShapes_iff
      (hasSmallKappaFilteredColimits_indObjects C hκ) F).2 hF)
    (printedIndYoneda_isFullyFaithful C hκ) hff ?_ ?_
  · intro s
    exact (isKappaCompactObject_iff_corepresentedPreservesColimits
      (hasSmallKappaFilteredColimits_indObjects C hκ) _).1
      (isKappaCompactObject_printedIndYonedaVertex hκ s.down)
  · intro s
    have hs := hcomp s.down
    exact (isKappaCompactObject_iff_corepresentedPreservesColimits hs.1 _).1 hs

/-- **HTT Proposition 5.3.5.11 (2).** Given a small quasicategory `C`, a regular cardinal
`κ`, a quasicategory `D` admitting `u`-small `κ`-filtered colimits, and a `κ`-continuous
functor `F : Ind_κ(C) ⟶ D`, the map `F` defines a categorical equivalence precisely when
`printedIndYoneda C hκ ≫ F` is fully faithful, sends every vertex of `C` to a `κ`-compact
object of `D`, and generates `D` under `u`-small `κ`-filtered colimits. -/
theorem categoricalEquivalences_iff_of_kappaContinuous (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ) :
    categoricalEquivalences F ↔
      SimplicialMap.IsFullyFaithful (printedIndYoneda C hκ ≫ F) ∧
      (∀ c : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, v, u} κ
          ((printedIndYoneda C hκ ≫ F).app (op ⦋0⦌) (ULift.up c))) ∧
      IsGeneratedUnderColimits (smallKappaFilteredShapes.{u, v, u + 1} κ)
        (printedIndYoneda C hκ ≫ F) := by
  constructor
  · intro hFeq
    have hFff : SimplicialMap.IsFullyFaithful F :=
      ((SimplicialMap.isGeometricEquivalence_iff F).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F hFeq)).1
    refine ⟨SimplicialMap.IsFullyFaithful.comp (printedIndYoneda_isFullyFaithful C hκ) hFff,
      fun c ↦ ?_, ?_⟩
    · exact isKappaCompactObject_map_categoricalEquivalence hD hFeq
        (isKappaCompactObject_printedIndYonedaVertex hκ c)
    · exact (isGeneratedUnderColimits_printedIndYoneda C hκ).comp_categoricalEquivalence
        ⟨fun _ ↦ inferInstance, isKappaFiltered_point hκ⟩ hFeq
  · rintro ⟨hff, hcomp, hgen⟩
    exact categoricalEquivalences_of_isGeneratedUnderColimits
      (isFullyFaithful_of_kappaContinuous C hκ hF hff hcomp)
      ((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ).2
        (hasSmallKappaFilteredColimits_indObjects C hκ))
      ((preservesColimitsIndexedBy_smallKappaFilteredShapes_iff
        (hasSmallKappaFilteredColimits_indObjects C hκ) F).2 hF)
      hgen

/-- Factorization form of **HTT Proposition 5.3.5.11 (2)**: expresses condition (ii)
directly as factorization of `printedIndYoneda C hκ ≫ F` through the full subcategory
`kappaCompactObjects D κ` of `κ`-compact objects of `D`. -/
theorem categoricalEquivalences_iff_factors_kappaCompactObjects_of_kappaContinuous
    (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    {F : (indObjects C κ : SSet.{u + 1}) ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, v, u} F κ) :
    categoricalEquivalences F ↔
      SimplicialMap.IsFullyFaithful (printedIndYoneda C hκ ≫ F) ∧
      (∃ f₀ : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶
          (kappaCompactObjects.{u + 1, v, u} D κ : SSet.{u + 1}),
        f₀ ≫ (kappaCompactObjects.{u + 1, v, u} D κ).ι = printedIndYoneda C hκ ≫ F) ∧
      IsGeneratedUnderColimits (smallKappaFilteredShapes.{u, v, u + 1} κ)
        (printedIndYoneda C hκ ≫ F) := by
  rw [categoricalEquivalences_iff_of_kappaContinuous C hκ hD hF,
    exists_factor_kappaCompactObjects_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h s ↦ h s.down, fun h c ↦ h (ULift.up c)⟩

end

end HigherToposTheory.IndEquivalenceCriterion
