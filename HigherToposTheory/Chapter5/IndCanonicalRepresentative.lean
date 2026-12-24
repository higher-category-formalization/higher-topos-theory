module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories
public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
public import HigherToposTheory.Chapter5.IndKanExtension
public import HigherToposTheory.Chapter5.IndYonedaColimits
public import HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Canonical representative and contractible choice for `Ind_κ(C)`

[HTT Remark 5.4.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=446)
(April 9, 2017, printed p. 428).

Remark 5.4.2.18 observes a subtle point about the notation `Ind_κ`:
1. A localization / left adjoint functor `C ⟶ D` (in the printed context,
   `Ind_κ : Cat_∞ ⟶ Acc_κ` of Proposition 5.4.2.17) is well-defined only up to a
   contractible space of choices, so the image of an object is well-defined only up to
   equivalence.
2. For any small ∞-category `C` and regular cardinal `κ` (in particular, when `C` admits
   `κ`-small or finite colimits), the free `κ`-filtered cocompletion of `C` is characterized
   up to categorical equivalence and a contractible Kan complex of `κ`-continuous comparisons
   (HTT Proposition 5.3.5.10 and Remark 5.3.6.3), and HTT Definition 5.3.5.1 (`indObjects C κ`)
   provides a canonical strict representative inside `printedPresheaves C`.

In this module:
- Section 1 proves **HTT Proposition 5.3.5.10** unconditionally for `indObjects C κ` and its
  Yoneda embedding `indYonedaEmbedding C κ hκ` (combining `IndKanExtension` / Lemma 5.3.5.8
  with `PresheafUniversalProperty.categoricalEquivalences_restriction_of_pointwiseLeftKan`),
  establishing `IsFreeKappaFilteredCocompletion κ (indYonedaEmbedding C κ hκ)`.
- Section 2 applies `FreeCocompletionUniqueness` (HTT Remark 5.3.6.3) to prove that any two
  free `κ`-filtered cocompletions of `C` are categorically equivalent via a contractible Kan
  complex of `κ`-continuous comparisons, and identifies `indObjects C κ` (Def 5.3.5.1) as a
  canonical strict representative (including its full faithfulness, `κ`-compactness of
  representables, and preservation of `κ`-small / finite colimits).
- Section 3 proves the functor-level left-adjoint uniqueness counterpart: for any functor
  `g : D ⟶ C` admitting a left adjoint (in particular a fully faithful localization right
  adjoint), the fiber `LeftAdjointSpace g hg` of `rightEndpoint C D` over `g` is a contractible
  Kan complex, any two left adjoints of `g` are homotopic, and their values on every object
  `c` of `C` are equivalent in `D`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift)
open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.IndCanonicalRepresentative

noncomputable section

/-! ### Section 1: Small `κ`-filtered shapes and Proposition 5.3.5.10 for `Ind_κ(C)` -/

/-- The collection of `u`-small `κ`-filtered simplicial sets inside `SSet.{w}`. -/
def smallKappaFilteredShapes (κ : Cardinal.{v}) : ObjectProperty SSet.{w} :=
  fun K ↦ FunctorToTypes.Small.{u} K ∧ IsKappaFiltered K κ

/-- A map `j : C ⟶ P` exhibits `P` as a free `κ`-filtered cocompletion of `C` (for `u`-small
`κ`-filtered shapes in the ambient universe `w`) when it satisfies `IsFreeCocompletion` for
`smallKappaFilteredShapes κ` with no relations. -/
abbrev IsFreeKappaFilteredCocompletion (κ : Cardinal.{v}) {C P : SSet.{w}} (j : C ⟶ P) : Prop :=
  IsFreeCocompletion (smallKappaFilteredShapes.{u, v, w} κ) ∅ j

/-- Admitting colimits indexed by `smallKappaFilteredShapes κ` agrees with
`HasSmallKappaFilteredColimits` for a quasicategory and a regular cardinal `κ`. -/
theorem admitsColimitsIndexedBy_smallKappaFilteredShapes_iff {D : SSet.{w}} [D.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    AdmitsColimitsIndexedBy (smallKappaFilteredShapes.{u, v, w} κ) D ↔
      HasSmallKappaFilteredColimits.{w, v, u} D κ := by
  constructor
  · intro hD
    exact ⟨inferInstance, hκ, fun {K} hSmall hK p ↦ hD ⟨hSmall, hK⟩ p⟩
  · intro hD K hK p
    let : FunctorToTypes.Small.{u} K := hK.1
    exact hD.exists_colimit hK.2 p

/-- Preserving colimits indexed by `smallKappaFilteredShapes κ` agrees with
`IsSmallKappaContinuous` when the domain admits `u`-small `κ`-filtered colimits and the codomain
is a quasicategory. -/
theorem preservesColimitsIndexedBy_smallKappaFilteredShapes_iff {P D : SSet.{w}}
    {κ : Cardinal.{v}} (hP : HasSmallKappaFilteredColimits.{w, v, u} P κ) [D.Quasicategory]
    (f : P ⟶ D) :
    PreservesColimitsIndexedBy (smallKappaFilteredShapes.{u, v, w} κ) f ↔
      IsSmallKappaContinuous.{w, v, u} f κ := by
  constructor
  · intro hf
    exact ⟨hP, inferInstance, fun {K} hSmall hK c hc ↦ hf ⟨hSmall, hK⟩ c hc⟩
  · intro hf K hK c hc
    let : FunctorToTypes.Small.{u} K := hK.1
    exact hf.preserves_colimit hK.2 c hc

/-- The two Yoneda factorizations `indYonedaEmbedding` (`IndKanExtension`) and `printedIndYoneda`
(`CompactYonedaInInd`) into `indObjects C κ` are strictly equal. -/
theorem indYonedaEmbedding_eq_printedIndYoneda (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    indYonedaEmbedding C κ hκ = printedIndYoneda C hκ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_yoneda_indObjects C hκ
  exact (huniq _ (indYonedaEmbedding_ι C κ hκ)).trans (huniq _ (printedIndYoneda_ι C hκ)).symm

/-- Every diagram on the literal representable subcategory of `Ind_κ(C)` into a target admitting
`u`-small `κ`-filtered colimits admits a pointwise relative left Kan extension over the terminal
simplicial set. -/
theorem hasPointwiseExtensions_indYonedaRepresentables (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    HasPointwiseExtensions (indYonedaRepresentativeVertices C κ hκ)
      (terminal.from D) (terminal.from (indObjects C κ : SSet.{u + 1})) := by
  let : D.Quasicategory := hD.quasicategory
  intro f₀ _
  obtain ⟨f, hpre, hKan⟩ := exists_isPointwiseLeftKan_indYonedaRepresentables C hκ hD f₀
  exact ⟨f, hpre, terminalIsTerminal.hom_ext _ _,
    fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).2 (hKan x)⟩

/-- **HTT Proposition 5.3.5.10** (for targets in the universe of `Ind_κ(C)`). Let `C` be a small
`∞`-category, `κ` a regular cardinal, and `D` an `∞`-category admitting `u`-small `κ`-filtered
colimits. Composition with the Yoneda embedding `j : C ⟶ Ind_κ(C)` induces a categorical
equivalence from `κ`-continuous functors `Ind_κ(C) ⟶ D` to `Fun(C, D)`. -/
theorem categoricalEquivalences_indYonedaRestriction (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    categoricalEquivalences
      ((functorsPreservingColimits (smallKappaFilteredShapes.{u, v, u + 1} κ)
        (indObjects C κ : SSet.{u + 1}) D).ι ≫ (pre (indYonedaEmbedding C κ hκ)).app D) := by
  let j := indYonedaEmbedding C κ hκ
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  have hj : categoricalEquivalences (toFullVertexImage j) :=
    (fullVertexImage_equivalence j (indYonedaEmbedding_isFullyFaithful C κ hκ)).categoricalEquivalences
  have hInd : HasSmallKappaFilteredColimits.{u + 1, v, u} (indObjects C κ : SSet.{u + 1}) κ :=
    hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ
  have hQ (f : (indObjects C κ : SSet.{u + 1}) ⟶ D) :
      FullInclusionKanExtension.IsPointwiseLeftKan (indYonedaRepresentativeVertices C κ hκ) f ↔
        PreservesColimitsIndexedBy (smallKappaFilteredShapes.{u, v, u + 1} κ) f :=
    (isPointwiseLeftKan_indYonedaRepresentables_iff_isSmallKappaContinuous C hκ f).trans
      (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff hInd f).symm
  exact PresheafUniversalProperty.categoricalEquivalences_restriction_of_pointwiseLeftKan
    j hj (PreservesColimitsIndexedBy (smallKappaFilteredShapes.{u, v, u + 1} κ)) hQ
    (hasPointwiseExtensions_indYonedaRepresentables C hκ hD)

/-- The canonical strict representative `indObjects C κ` of **HTT Definition 5.3.5.1**, equipped
with its Yoneda embedding `indYonedaEmbedding C κ hκ`, is a free `κ`-filtered cocompletion of `C`
in the sense of `IsFreeCocompletion` (HTT Proposition 5.3.5.10 / Proposition 5.3.6.2). -/
theorem isFreeCocompletion_indYonedaEmbedding (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ (indYonedaEmbedding C κ hκ) := by
  refine IsFreeCocompletion.empty_iff.2 ⟨inferInstance, ?_, fun D _ hD ↦ ?_⟩
  · exact (admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ).2
      (hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ)
  · exact categoricalEquivalences_indYonedaRestriction C hκ
      ((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ).1 hD)

/-- Equivalent form of `isFreeCocompletion_indYonedaEmbedding` for `printedIndYoneda`. -/
theorem isFreeCocompletion_printedIndYoneda (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ (printedIndYoneda C hκ) := by
  rw [← indYonedaEmbedding_eq_printedIndYoneda C κ hκ]
  exact isFreeCocompletion_indYonedaEmbedding C κ hκ

/-! ### Section 2: Uniqueness up to equivalence and contractible choice for `Ind_κ(C)` -/

/-- The space of `κ`-continuous comparison functors from `P₁` to `P₂` equipped with a coherent
isomorphism from `j₁ ≫ e` to `j₂` in `Fun(C, P₂)`. -/
abbrev comparisonSpace (κ : Cardinal.{v}) {C P₁ P₂ : SSet.{w}}
    (j₁ : C ⟶ P₁) (j₂ : C ⟶ P₂) : SSet.{w} :=
  extensionSpace (smallKappaFilteredShapes.{u, v, w} κ) j₁ j₂

/-- Any two free `κ`-filtered cocompletions `(P₁, j₁)` and `(P₂, j₂)` of `C` are linked by a
`κ`-continuous categorical equivalence commuting with `j₁` and `j₂` up to homotopy. -/
theorem exists_comparison {κ : Cardinal.{v}} {C P₁ P₂ : SSet.{w}}
    {j₁ : C ⟶ P₁} {j₂ : C ⟶ P₂}
    (h₁ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₁)
    (h₂ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₂) :
    ∃ e : P₁ ⟶ P₂, PreservesColimitsIndexedBy (smallKappaFilteredShapes.{u, v, w} κ) e ∧
      categoricalEquivalences e ∧ AreHomotopic (j₁ ≫ e) j₂ :=
  h₁.exists_comparison h₂

/-- Any `κ`-continuous functor between two free `κ`-filtered cocompletions of `C` commuting with
the embeddings up to homotopy is automatically a categorical equivalence. -/
theorem categoricalEquivalences_of_comparison {κ : Cardinal.{v}} {C P₁ P₂ : SSet.{w}}
    {j₁ : C ⟶ P₁} {j₂ : C ⟶ P₂}
    (h₁ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₁)
    (h₂ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₂)
    {e : P₁ ⟶ P₂} (he : PreservesColimitsIndexedBy (smallKappaFilteredShapes.{u, v, w} κ) e)
    (hj : AreHomotopic (j₁ ≫ e) j₂) :
    categoricalEquivalences e :=
  h₁.categoricalEquivalences_of_comparison h₂ he hj

/-- Any two `κ`-continuous comparisons between two free `κ`-filtered cocompletions of `C` are
homotopic. -/
theorem comparison_unique {κ : Cardinal.{v}} {C P₁ P₂ : SSet.{w}}
    {j₁ : C ⟶ P₁} {j₂ : C ⟶ P₂}
    (h₁ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₁)
    (h₂ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₂)
    {e e' : P₁ ⟶ P₂}
    (he : PreservesColimitsIndexedBy (smallKappaFilteredShapes.{u, v, w} κ) e)
    (he' : PreservesColimitsIndexedBy (smallKappaFilteredShapes.{u, v, w} κ) e')
    (hj : AreHomotopic (j₁ ≫ e) j₂) (hj' : AreHomotopic (j₁ ≫ e') j₂) :
    AreHomotopic e e' :=
  h₁.comparison_unique h₂ he he' hj hj'

/-- The space of `κ`-continuous comparisons (with coherent triangles) between any two free
`κ`-filtered cocompletions of `C` is a contractible Kan complex. -/
theorem comparisonSpace_contractibleKan {κ : Cardinal.{v}} {C P₁ P₂ : SSet.{w}}
    {j₁ : C ⟶ P₁} {j₂ : C ⟶ P₂}
    (h₁ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₁)
    (h₂ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₂) :
    (comparisonSpace.{u, v, w} κ j₁ j₂).KanComplex ∧
      trivialKanFibrations (terminal.from (comparisonSpace.{u, v, w} κ j₁ j₂)) :=
  h₁.comparisonSpace_contractibleKan h₂

/-- The space of `κ`-continuous comparisons between any two free `κ`-filtered cocompletions of `C`
is weakly contractible. -/
theorem isWeaklyContractible_comparisonSpace {κ : Cardinal.{v}} {C P₁ P₂ : SSet.{w}}
    {j₁ : C ⟶ P₁} {j₂ : C ⟶ P₂}
    (h₁ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₁)
    (h₂ : IsFreeKappaFilteredCocompletion.{u, v, w} κ j₂) :
    IsWeaklyContractible (comparisonSpace.{u, v, w} κ j₁ j₂) := by
  obtain ⟨hKan, hTriv⟩ := comparisonSpace_contractibleKan h₁ h₂
  let : (comparisonSpace.{u, v, w} κ j₁ j₂).KanComplex := hKan
  have e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have hPt : trivialKanFibrations (stdSimplex.isTerminalObj₀.from
      (comparisonSpace.{u, v, w} κ j₁ j₂)) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.isTerminalObj₀.from _) (terminal.from _ ≫ e.hom)]
    exact trivialKanFibrations.comp_mem _ _ hTriv (trivialKanFibrations.of_isIso e.hom)
  exact (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).1 hPt

/-- **HTT Remark 5.4.2.18** (characterization of representatives of `Ind_κ(C)`). For a small
`∞`-category `C` and regular cardinal `κ`, a map `j : C ⟶ P` into a quasicategory `P` exhibits
`P` as a free `κ`-filtered cocompletion of `C` if and only if `j` is homotopic to
`indYonedaEmbedding C κ hκ ≫ e` for a categorical equivalence `e : Ind_κ(C) ⟶ P` from the
canonical representative `indObjects C κ` of Definition 5.3.5.1. -/
theorem iff_exists_categoricalEquivalence_indObjects (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {P : SSet.{u + 1}} [P.Quasicategory]
    (j : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ P) :
    IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ j ↔
      ∃ e : (indObjects C κ : SSet.{u + 1}) ⟶ P,
        categoricalEquivalences e ∧ AreHomotopic (indYonedaEmbedding C κ hκ ≫ e) j :=
  (isFreeCocompletion_indYonedaEmbedding C κ hκ).iff_exists_categoricalEquivalence j

/-- Transporting the canonical representative `indObjects C κ` along any categorical equivalence
`e : Ind_κ(C) ⟶ P` produces another free `κ`-filtered cocompletion of `C`. -/
theorem isFreeKappaFilteredCocompletion_of_categoricalEquivalence (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {P : SSet.{u + 1}} [P.Quasicategory]
    {e : (indObjects C κ : SSet.{u + 1}) ⟶ P} (he : categoricalEquivalences e) :
    IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ (indYonedaEmbedding C κ hκ ≫ e) :=
  (isFreeCocompletion_indYonedaEmbedding C κ hκ).comp_categoricalEquivalences he

/-- Every free `κ`-filtered cocompletion `(P, j)` of `C` receives a `κ`-continuous categorical
equivalence from the canonical representative `indObjects C κ` of Definition 5.3.5.1, commuting
with the embeddings up to homotopy. -/
theorem exists_comparison_from_indObjects (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {P : SSet.{u + 1}}
    {j : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ P}
    (hj : IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ j) :
    ∃ e : (indObjects C κ : SSet.{u + 1}) ⟶ P,
      IsSmallKappaContinuous.{u + 1, v, u} e κ ∧
        categoricalEquivalences e ∧ AreHomotopic (indYonedaEmbedding C κ hκ ≫ e) j := by
  let : P.Quasicategory := hj.quasicategory
  obtain ⟨e, hePres, heEq, heHom⟩ :=
    exists_comparison (isFreeCocompletion_indYonedaEmbedding C κ hκ) hj
  exact ⟨e, (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ) e).1 hePres, heEq, heHom⟩

/-- Every free `κ`-filtered cocompletion `(P, j)` of `C` admits a `κ`-continuous categorical
equivalence to the canonical representative `indObjects C κ` of Definition 5.3.5.1, commuting
with the embeddings up to homotopy. -/
theorem exists_comparison_to_indObjects (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {P : SSet.{u + 1}}
    {j : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ P}
    (hj : IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ j) :
    ∃ e : P ⟶ (indObjects C κ : SSet.{u + 1}),
      IsSmallKappaContinuous.{u + 1, v, u} e κ ∧
        categoricalEquivalences e ∧ AreHomotopic (j ≫ e) (indYonedaEmbedding C κ hκ) := by
  let : P.Quasicategory := hj.quasicategory
  have hP : HasSmallKappaFilteredColimits.{u + 1, v, u} P κ :=
    (admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hκ).1 hj.admits
  obtain ⟨e, hePres, heEq, heHom⟩ :=
    exists_comparison hj (isFreeCocompletion_indYonedaEmbedding C κ hκ)
  exact ⟨e, (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff hP e).1 hePres, heEq, heHom⟩

/-- The space of `κ`-continuous comparisons from the canonical representative `indObjects C κ`
to any free `κ`-filtered cocompletion `(P, j)` is a contractible Kan complex. -/
theorem comparisonSpace_from_indObjects_contractibleKan (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {P : SSet.{u + 1}}
    {j : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ P}
    (hj : IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ j) :
    (comparisonSpace.{u, v, u + 1} κ (indYonedaEmbedding C κ hκ) j).KanComplex ∧
      trivialKanFibrations
        (terminal.from (comparisonSpace.{u, v, u + 1} κ (indYonedaEmbedding C κ hκ) j)) :=
  comparisonSpace_contractibleKan (isFreeCocompletion_indYonedaEmbedding C κ hκ) hj

/-- The space of `κ`-continuous comparisons from any free `κ`-filtered cocompletion `(P, j)`
to the canonical representative `indObjects C κ` is a contractible Kan complex. -/
theorem comparisonSpace_to_indObjects_contractibleKan (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {P : SSet.{u + 1}}
    {j : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ P}
    (hj : IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ j) :
    (comparisonSpace.{u, v, u + 1} κ j (indYonedaEmbedding C κ hκ)).KanComplex ∧
      trivialKanFibrations
        (terminal.from (comparisonSpace.{u, v, u + 1} κ j (indYonedaEmbedding C κ hκ))) :=
  comparisonSpace_contractibleKan hj (isFreeCocompletion_indYonedaEmbedding C κ hκ)

/-- Summary for a small `∞`-category `C` and regular cardinal `κ` (and in particular when `C`
admits `κ`-small colimits): Definition 5.3.5.1 produces the canonical strict representative
`indObjects C κ ⊆ printedPresheaves C` whose Yoneda embedding is fully faithful, lands in
`κ`-compact objects, preserves all `κ`-small colimits, and is a free `κ`-filtered cocompletion
characterizing every other representative up to categorical equivalence and a contractible space
of choices. -/
theorem canonicalRepresentative_properties (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{v}) (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, v, u} (indObjects C κ : SSet.{u + 1}) κ ∧
      SimplicialMap.IsFullyFaithful (indYonedaEmbedding C κ hκ) ∧
      (∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, v, u} κ
          ((indYonedaEmbedding C κ hκ).app (op ⦋0⦌) (ULift.up x))) ∧
      (∀ {K : SSet.{u}}, HasCardinalLT K.N κ → ∀ {c : simplicialRightCone K ⟶ C},
        IsColimitDiagram c →
          IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
            (SSet.uliftFunctor.{u + 1, u}).map c ≫ indYonedaEmbedding C κ hκ)) ∧
      IsFreeKappaFilteredCocompletion.{u, v, u + 1} κ (indYonedaEmbedding C κ hκ) := by
  refine ⟨hasSmallKappaFilteredColimits_indObjects C hκ,
    indYonedaEmbedding_isFullyFaithful C κ hκ, ?_, ?_,
    isFreeCocompletion_indYonedaEmbedding C κ hκ⟩
  · intro x
    rw [indYonedaEmbedding_eq_printedIndYoneda C κ hκ]
    exact isKappaCompactObject_printedIndYonedaVertex hκ x
  · intro K hK c hc
    exact isColimitDiagram_yoneda_indObjects hκ (indYonedaEmbedding_ι C κ hκ) hK hc

/-- Specialization of `canonicalRepresentative_properties` to `κ = ℵ₀` (matching the finite-colimit
discussion of **HTT Remark 5.4.2.18**): for any small `∞`-category `C` admitting finite colimits
(`IsKappaClosed C Cardinal.aleph0`), `indObjects C Cardinal.aleph0` is a canonical representative
whose Yoneda embedding preserves all finite colimits and characterizes every free filtered
cocompletion up to categorical equivalence and a contractible Kan complex of comparisons. -/
theorem canonicalRepresentative_finiteColimits (C : SSet.{u}) [C.Quasicategory]
    (hC : IsKappaClosed C Cardinal.aleph0.{v}) :
    IsFreeKappaFilteredCocompletion.{u, v, u + 1} Cardinal.aleph0.{v}
        (indYonedaEmbedding C Cardinal.aleph0.{v} Cardinal.isRegular_aleph0) ∧
      (∀ {K : SSet.{u}} [K.Finite] (p : K ⟶ C),
        ∃ c : simplicialRightCone K ⟶ C,
          simplicialRightConeDiagram.app K ≫ c = p ∧
            IsColimitDiagram c ∧
            IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
              (SSet.uliftFunctor.{u + 1, u}).map c ≫
                indYonedaEmbedding C Cardinal.aleph0.{v} Cardinal.isRegular_aleph0)) := by
  refine ⟨isFreeCocompletion_indYonedaEmbedding C Cardinal.aleph0.{v} Cardinal.isRegular_aleph0, ?_⟩
  intro K _ p
  exact hC.exists_colimitDiagram_yoneda_indObjects (indYonedaEmbedding_ι C _ _)
    (hasCardinalLT_of_finite _ _ le_rfl) p

/-! ### Section 3: Functor-level contractible choice of left adjoints and localizations -/

section LeftAdjointChoice

variable {C D : SSet.{u}}

/-- The point of `(FunRight D C).op` naming a functor `g : D ⟶ C` that admits a left adjoint. -/
def rightAdjointPoint {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    (Δ[0] : SSet.{u}) ⟶ (FunRight D C : SSet).op :=
  (stdSimplex.opIso ⦋0⦌).inv ≫
    opFunctor.map (SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv (embed g),
      (mem_fullSubcategory_obj_zero _ _).2 (by
        obtain ⟨f, h⟩ := hg
        refine ⟨f, ?_⟩
        change IsQuasicategoryLeftAdjoint f
          (functorSimplicialSetVertexEquiv D C (SSet.yonedaEquiv (embed g)))
        rwa [vert_embed])⟩)

private theorem rightAdjointPoint_eq_rightPoint {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (hg : ∃ f', IsQuasicategoryLeftAdjoint f' g) :
    rightAdjointPoint hg = rightPoint h := by
  rfl

/-- The vertex of `FunRight D C` corresponding to `rightAdjointPoint hg` names the functor `g`. -/
theorem rightAdjointPoint_functor {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    functorSimplicialSetVertexEquiv D C
      (SSet.opObjEquiv (SSet.yonedaEquiv (rightAdjointPoint hg))).val = g := by
  obtain ⟨f, h⟩ := hg
  rw [rightAdjointPoint_eq_rightPoint h ⟨f, h⟩, rightPoint_vertex h]
  calc
    _ = functorSimplicialSetVertexEquiv D C
        (SSet.yonedaEquiv (rightPointUnop h ≫ (FunRight D C).ι)) :=
      congrArg _ (SSet.yonedaEquiv_comp (rightPointUnop h) (FunRight D C).ι).symm
    _ = g := by rw [rightPointUnop_inclusion, vert_embed]

/-- The space of left adjoints of `g : D ⟶ C` equipped with coherent unit data: the fiber over
`g` of the right endpoint projection `Paired C D ⟶ (FunRight D C).op`. -/
abbrev LeftAdjointSpace [C.Quasicategory] (g : D ⟶ C)
    (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) : SSet.{u} :=
  pullback (rightEndpoint C D) (rightAdjointPoint hg)

/-- The projection of `LeftAdjointSpace g hg` to `FunLeft C D`. -/
abbrev LeftAdjointSpace.leftProjection [C.Quasicategory] (g : D ⟶ C)
    (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    LeftAdjointSpace g hg ⟶ (FunLeft C D : SSet) :=
  pullback.fst (rightEndpoint C D) (rightAdjointPoint hg) ≫ leftEndpoint C D

/-- The left adjoint functor `C ⟶ D` at a vertex of `LeftAdjointSpace g hg`. -/
def LeftAdjointSpace.functor [C.Quasicategory] {g : D ⟶ C}
    {hg : ∃ f, IsQuasicategoryLeftAdjoint f g} (v : (LeftAdjointSpace g hg) _⦋0⦌) :
    C ⟶ D :=
  functorSimplicialSetVertexEquiv C D ((LeftAdjointSpace.leftProjection g hg).app _ v).val

private theorem leftAt_id (l : Pt ⟶ (FunLeft C D : SSet)) :
    leftAt l (𝟙 Pt) = functorSimplicialSetVertexEquiv C D (SSet.yonedaEquiv l).val :=
  (vert_decode (l ≫ (FunLeft C D).ι)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem rightAt_id (r : Pt ⟶ (FunRight D C : SSet).op) :
    rightAt r (𝟙 Pt) =
      functorSimplicialSetVertexEquiv D C (SSet.opObjEquiv (SSet.yonedaEquiv r)).val := by
  let τ : Pt.op ⟶ functorSimplicialSet D C :=
    opFunctor.map r ≫ opFunctorCompOpFunctorIso.hom.app _ ≫ (FunRight D C).ι
  have hρ : SSet.yonedaEquiv (opPoint ≫ τ) = (SSet.opObjEquiv (SSet.yonedaEquiv r)).val := by
    have hp : SSet.opObjEquiv (SSet.yonedaEquiv opPoint.{u}) =
        SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change (SSet.opObjEquiv (r.app _ (SSet.opObjEquiv (SSet.yonedaEquiv opPoint)))).val = _
    rw [hp]
    rfl
  have hr : rightAt r (𝟙 Pt) = δ₀ D ≫ uncurry (opPoint ≫ τ) := by
    have h1 : opPoint ≫ opFunctor.map (𝟙 Pt) = 𝟙 Pt ≫ opPoint := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    change AdjointFunctorCategories.atPoint D (opPoint ≫ opFunctor.map (𝟙 Pt)) ≫ uncurry τ = _
    rw [h1, ← atPoint_whisker, Category.assoc, uncurry_natural_left]
    rfl
  rw [hr, ← vert_decode, hρ]

private theorem functor_eq_leftAt [C.Quasicategory] {g : D ⟶ C}
    {hg : ∃ f, IsQuasicategoryLeftAdjoint f g} (v : (LeftAdjointSpace g hg) _⦋0⦌) :
    LeftAdjointSpace.functor v =
      leftAt ((pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _ v).val.left
        (𝟙 Pt) := by
  rw [leftAt_id]
  rfl

private theorem rightAt_eq [C.Quasicategory] {g : D ⟶ C}
    {hg : ∃ f, IsQuasicategoryLeftAdjoint f g} (v : (LeftAdjointSpace g hg) _⦋0⦌) :
    rightAt ((pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _ v).val.right
      (𝟙 Pt) = g := by
  rw [rightAt_id]
  have hv := congrArg (fun φ ↦ φ.app (op ⦋0⦌) v)
    (pullback.condition (f := rightEndpoint C D) (g := rightAdjointPoint hg))
  have hs : (pullback.snd (rightEndpoint C D) (rightAdjointPoint hg)).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (𝟙 _) :=
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change (rightEndpoint C D).app _
      ((pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _ v) =
    (rightAdjointPoint hg).app _
      ((pullback.snd (rightEndpoint C D) (rightAdjointPoint hg)).app _ v) at hv
  rw [hs] at hv
  change SSet.yonedaEquiv _ = SSet.yonedaEquiv (𝟙 _ ≫ rightAdjointPoint hg) at hv
  rw [hv, Category.id_comp]
  exact rightAdjointPoint_functor hg

/-- Every vertex of `LeftAdjointSpace g hg` carries a left adjoint of `g`. -/
theorem LeftAdjointSpace.isQuasicategoryLeftAdjoint_functor [C.Quasicategory]
    [D.Quasicategory] {g : D ⟶ C} {hg : ∃ f, IsQuasicategoryLeftAdjoint f g}
    (v : (LeftAdjointSpace g hg) _⦋0⦌) :
    IsQuasicategoryLeftAdjoint (LeftAdjointSpace.functor v) g := by
  have h := Families.adjoint_at
    ((pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _ v).property (𝟙 Pt)
  rwa [rightAt_eq, ← functor_eq_leftAt] at h

/-- When `g : D ⟶ C` is fully faithful, every vertex of `LeftAdjointSpace g hg` is a localization
functor `C ⟶ D`. -/
theorem LeftAdjointSpace.isLocalizationFunctor_functor [C.Quasicategory]
    [D.Quasicategory] {g : D ⟶ C} (hgFF : SimplicialMap.IsFullyFaithful g)
    {hg : ∃ f, IsQuasicategoryLeftAdjoint f g} (v : (LeftAdjointSpace g hg) _⦋0⦌) :
    IsLocalizationFunctor (LeftAdjointSpace.functor v) :=
  ⟨g, LeftAdjointSpace.isQuasicategoryLeftAdjoint_functor v, hgFF⟩

private theorem vertex_of_lift [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (hg : ∃ f', IsQuasicategoryLeftAdjoint f' g) :
    ∃ v : (LeftAdjointSpace g hg) _⦋0⦌, LeftAdjointSpace.functor v = f := by
  obtain ⟨p, hpl, hpr⟩ := lift_adjoint_pair h
  have hp : SSet.yonedaEquiv.symm p ≫ rightEndpoint C D = 𝟙 _ ≫ rightAdjointPoint hg := by
    rw [Category.id_comp, rightAdjointPoint_eq_rightPoint h hg]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv p.val.right = SSet.yonedaEquiv (rightPoint h)
    rw [hpr]
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hp), ?_⟩
  have hfst : (pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _
      (SSet.yonedaEquiv (pullback.lift _ _ hp)) = p := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  change functorSimplicialSetVertexEquiv C D ((leftEndpoint C D).app _
    ((pullback.fst (rightEndpoint C D) (rightAdjointPoint hg)).app _
      (SSet.yonedaEquiv (pullback.lift _ _ hp)))).val = f
  rw [hfst]
  change functorSimplicialSetVertexEquiv C D (SSet.yonedaEquiv p.val.left).val = f
  calc
    _ = functorSimplicialSetVertexEquiv C D
        (SSet.yonedaEquiv (p.val.left ≫ (FunLeft C D).ι)) :=
      congrArg _ (SSet.yonedaEquiv_comp p.val.left (FunLeft C D).ι).symm
    _ = f := by rw [hpl, vert_embed]

/-- The left adjoints of `g` are precisely the left endpoints of the vertices of
`LeftAdjointSpace g hg`. -/
theorem LeftAdjointSpace.exists_functor_eq_iff [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) (f : C ⟶ D) :
    (∃ v : (LeftAdjointSpace g hg) _⦋0⦌, LeftAdjointSpace.functor v = f) ↔
      IsQuasicategoryLeftAdjoint f g := by
  constructor
  · rintro ⟨v, rfl⟩
    exact LeftAdjointSpace.isQuasicategoryLeftAdjoint_functor v
  · intro h
    exact vertex_of_lift h hg

/-- The space of left adjoints of `g` (with coherent unit data) has a trivial Kan fibration to
the point, i.e., a left adjoint / localization functor is well-defined up to a contractible space
of choices. -/
theorem trivialKanFibrations_leftAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (LeftAdjointSpace g hg)) := by
  have hp : trivialKanFibrations (rightEndpoint C D) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact TwistedAttachment.endpointFibrations.2
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (pullback.snd (rightEndpoint C D) (rightAdjointPoint hg))]
  exact trivialKanFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp

/-- The space of left adjoints of `g` is a Kan complex. -/
theorem kanComplex_leftAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    (LeftAdjointSpace g hg).KanComplex := by
  have := LeanFormalizations.Quasicategories.kanComplex_standardPoint.{u}
  have := fibration_of_trivialKanFibrations (trivialKanFibrations_leftAdjointSpace hg)
  exact HomotopicalAlgebra.isFibrant_of_fibration (stdSimplex.isTerminalObj₀.from _)

/-- The space of left adjoints of `g` is weakly contractible. -/
theorem isWeaklyContractible_leftAdjointSpace [C.Quasicategory] [D.Quasicategory]
    {g : D ⟶ C} (hg : ∃ f, IsQuasicategoryLeftAdjoint f g) :
    IsWeaklyContractible (LeftAdjointSpace g hg) := by
  have := kanComplex_leftAdjointSpace hg
  exact (trivialKanFibrations_terminal_iff_isWeaklyContractible_of_kanComplex _).1
    (trivialKanFibrations_leftAdjointSpace hg)

private theorem exists_coherentIso_map {X : SSet.{u}}
    (hX : trivialKanFibrations (stdSimplex.isTerminalObj₀.from X)) (v w : X _⦋0⦌) :
    ∃ k : SSet.coherentIso.{u} ⟶ X,
      k.app _ SSet.coherentIso.x₀ = v ∧ k.app _ SSet.coherentIso.x₁ = w := by
  let a₀ : SSet.coherentIso.{u} _⦋0⦌ := SSet.coherentIso.x₀
  let a₁ : SSet.coherentIso.{u} _⦋0⦌ := SSet.coherentIso.x₁
  have hne : a₀ ≠ a₁ := coherentIso_x₀_ne_x₁
  let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ SSet.coherentIso.{u} :=
    coprod.desc (SSet.const a₀) (SSet.const a₁)
  have hi : Mono i := by
    have hj := mono_coprod_desc_const_endpoints (Δ[0] : SSet.{u}) _ hne
    have hfac : i ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        coprod.desc (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const a₀))
          (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const a₁)) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, coprod.inl_desc]
        exact CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
      · rw [coprod.inr_desc_assoc, coprod.inr_desc]
        exact CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [← hfac] at hj
    exact mono_of_mono i (lift (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}) (𝟙 _))
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hX
  have := hX i hi
  have sq : CommSq (coprod.desc (SSet.const v) (SSet.const w)) i
      (stdSimplex.isTerminalObj₀.from X) (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨sq.lift, ?_, ?_⟩
  · have h := congrArg (coprod.inl ≫ ·) sq.fac_left
    simp only [i, coprod.inl_desc_assoc, coprod.inl_desc] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  · have h := congrArg (coprod.inr ≫ ·) sq.fac_left
    simp only [i, coprod.inr_desc_assoc, coprod.inr_desc] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'

/-- Any two left adjoints of the same functor `g : D ⟶ C` are homotopic (equivalent in
`Fun(C, D)`). -/
theorem areHomotopic_leftAdjoint [C.Quasicategory] [D.Quasicategory]
    {f f' : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (h' : IsQuasicategoryLeftAdjoint f' g) :
    AreHomotopic f f' := by
  let hg : ∃ f, IsQuasicategoryLeftAdjoint f g := ⟨f, h⟩
  obtain ⟨v, hv⟩ := (LeftAdjointSpace.exists_functor_eq_iff hg f).2 h
  obtain ⟨v', hv'⟩ := (LeftAdjointSpace.exists_functor_eq_iff hg f').2 h'
  obtain ⟨k, hk₀, hk₁⟩ :=
    exists_coherentIso_map (trivialKanFibrations_leftAdjointSpace hg) v v'
  let H : SSet.coherentIso.{u} ⟶ functorSimplicialSet C D :=
    k ≫ LeftAdjointSpace.leftProjection g hg ≫ (FunLeft C D).ι
  have := coherentIso_kanComplex.{u}
  refine (areHomotopic_iff_exists_contractibleKan_hom coherentIso_isWeaklyContractible
    coherentIso_x₀_ne_x₁ f f').2 ⟨H, ?_, ?_⟩
  · rw [Equiv.eq_symm_apply, ← hv, LeftAdjointSpace.functor, ← hk₀]
    rfl
  · rw [Equiv.eq_symm_apply, ← hv', LeftAdjointSpace.functor, ← hk₁]
    rfl

private theorem eval_functionSpaceVertex {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (evalAtVertex x B).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f) = f.app (op ⦋0⦌) x := by
  have h : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) = fst _ _ ≫ f := by
    have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h₀, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv A B f),
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex, h, CartesianMonoidalCategory.lift_fst_assoc,
    SSet.const_comp, SSet.yonedaEquiv_const]

/-- Consequently, for any two left adjoints `f, f' : C ⟶ D` of the same functor `g : D ⟶ C`
(for example, two choices of a localization functor), the image of every object `c` of `C` is
well-defined up to equivalence in `D` (isomorphism in `Ho(D)`). -/
theorem nonempty_iso_leftAdjoint_obj [C.Quasicategory] [D.Quasicategory]
    {f f' : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (h' : IsQuasicategoryLeftAdjoint f' g) (c : C _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) c) ≅
      HomotopyCategory.mk (f'.app (op ⦋0⦌) c)) := by
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso f f').1 (areHomotopic_leftAdjoint h h')
  have he := (mapHomotopyCategory (evalAtVertex c D)).mapIso e
  change HomotopyCategory.mk ((evalAtVertex c D).app (op ⦋0⦌) (functionSpaceVertexEquiv C D f)) ≅
    HomotopyCategory.mk ((evalAtVertex c D).app (op ⦋0⦌) (functionSpaceVertexEquiv C D f')) at he
  rw [eval_functionSpaceVertex f c, eval_functionSpaceVertex f' c] at he
  exact ⟨he⟩

end LeftAdjointChoice

end

end HigherToposTheory.IndCanonicalRepresentative
