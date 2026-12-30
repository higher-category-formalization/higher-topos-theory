module

public import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts

import HigherToposTheory.Chapter1.LocalizedKanMaps

/-!
# Actual simplicial finite domination of compact Kan complexes

[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440), April 2017, printed
pp. 422–423, observes that a Kan complex `X` representing a compact object of the ∞-category of
spaces is a retract in the homotopy category of spaces of a finite simplicial set `K`, even though
`K` cannot in general be chosen to be a Kan complex (`FiniteKanComplexLoops`).

This module upgrades any split epimorphism `r₀ : K ⟶ X` in `KanHomotopyCategory` with Kan target
`X` to an **actual simplicial domination** over an anodyne Kan replacement of `K`, and specializes
this to compact Kan complexes:

* `exists_extension_of_anodyneExtensions`: any map into a Kan complex extends literally along any
  Kan-anodyne extension.
* `isSplitEpi_toKanHomotopyCategory_map_iff_exists_homotopy_section`: a map `r : Y ⟶ X` between Kan
  complexes is a split epimorphism in `KanHomotopyCategory` if and only if there is a simplicial
  map `i : X ⟶ Y` with an actual simplicial homotopy `SSet.Homotopy (i ≫ r) (𝟙 X)`.
* `isSplitEpi_toKanHomotopyCategory_map_iff_of_anodyne_factorization` and
  `isSplitEpi_toKanHomotopyCategory_map_iff_exists_anodyne_factorization_section`: for any anodyne
  Kan replacement `j : K ⟶ K_f` and prescribed map `r₀ : K ⟶ X`, `r₀` is a split epimorphism in
  `KanHomotopyCategory` if and only if `r₀` factors literally through `j` via a map `r : K_f ⟶ X`
  admitting an actual simplicial homotopy section `i : X ⟶ K_f`.
* `exists_kanReplacement_domination_of_isSplitEpi` and
  `exists_anodyne_kan_domination_of_isSplitEpi`: generic receiver constructing an anodyne Kan
  replacement `j : K ⟶ K_f`, a literal factorization `r : K_f ⟶ X` with `j ≫ r = r₀`, a section
  `i : X ⟶ K_f`, and an actual simplicial homotopy `SSet.Homotopy (i ≫ r) (𝟙 X)`.
* `nonempty_retract_toKanHomotopyCategory_iff_exists_anodyne_domination`: retracts in
  `KanHomotopyCategory` with Kan target correspond to actual simplicial dominations over anodyne
  Kan replacements.
* `SimplicialFiniteDomination`, `exists_finite_subcomplex_anodyne_domination_of_isCompactObject`,
  `isCompactObject_spaces_iff_nonempty_simplicialFiniteDomination`, and
  `isCompactObject_spaces_iff_exists_anodyne_finite_domination`: a Kan complex `X` is a compact
  object of `spaces` if and only if it admits an actual simplicial finite domination; moreover,
  when `X` is compact, the finite source can be taken to be a finite subcomplex `Y ⊆ X` whose
  inclusion factors literally as `j ≫ r = Y.ι`.
-/

public section

open CategoryTheory Limits SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Extensions and actual simplicial homotopy sections -/

/-- Any map from `K` into a Kan complex `X` extends literally along any Kan-anodyne extension
`j : K ⟶ K_f`. -/
theorem exists_extension_of_anodyneExtensions {K K_f X : SSet.{u}} [X.KanComplex]
    {j : K ⟶ K_f} (hj : SSet.anodyneExtensions j) (r₀ : K ⟶ X) :
    ∃ r : K_f ⟶ X, j ≫ r = r₀ := by
  have sq : CommSq r₀ j (terminal.from X) (terminal.from K_f) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨fill⟩ := ((hj (terminal.from X) (mem_fibrations _)).sq_hasLift sq).exists_lift
  exact ⟨fill.l, fill.fac_left⟩

/-- A map `r : Y ⟶ X` between Kan complexes is a split epimorphism in the Kan homotopy category
if and only if it admits an actual simplicial map `i : X ⟶ Y` together with a simplicial homotopy
from `i ≫ r` to `𝟙 X`. -/
theorem isSplitEpi_toKanHomotopyCategory_map_iff_exists_homotopy_section
    {Y X : SSet.{u}} [Y.KanComplex] [X.KanComplex] (r : Y ⟶ X) :
    IsSplitEpi (toKanHomotopyCategory.map r) ↔
      ∃ i : X ⟶ Y, Nonempty (SSet.Homotopy (i ≫ r) (𝟙 X)) := by
  constructor
  · intro hr
    obtain ⟨i, hi⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory
      (section_ (toKanHomotopyCategory.map r))
    refine ⟨i, (toKanHomotopyCategory_map_eq_iff_homotopy (i ≫ r) (𝟙 X)).1 ?_⟩
    rw [Functor.map_comp, hi, IsSplitEpi.id, CategoryTheory.Functor.map_id]
  · rintro ⟨i, h⟩
    refine ⟨⟨toKanHomotopyCategory.map i, ?_⟩⟩
    rw [← Functor.map_comp, (toKanHomotopyCategory_map_eq_iff_homotopy (i ≫ r) (𝟙 X)).2 h,
      CategoryTheory.Functor.map_id]

/-- Given an anodyne Kan replacement `j : K ⟶ K_f` and a literal factorization `j ≫ r = r₀` into
a Kan complex `X`, the prescribed map `r₀` is a split epimorphism in `KanHomotopyCategory` if and
only if `r` admits an actual simplicial homotopy section `i : X ⟶ K_f`. -/
theorem isSplitEpi_toKanHomotopyCategory_map_iff_of_anodyne_factorization
    {K K_f X : SSet.{u}} [K_f.KanComplex] [X.KanComplex]
    {j : K ⟶ K_f} (hj : SSet.anodyneExtensions j) {r₀ : K ⟶ X} {r : K_f ⟶ X}
    (hr : j ≫ r = r₀) :
    IsSplitEpi (toKanHomotopyCategory.map r₀) ↔
      ∃ i : X ⟶ K_f, Nonempty (SSet.Homotopy (i ≫ r) (𝟙 X)) := by
  rw [← isSplitEpi_toKanHomotopyCategory_map_iff_exists_homotopy_section r]
  have : IsIso (toKanHomotopyCategory.map j) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions hj
  constructor
  · intro hr₀
    refine ⟨⟨section_ (toKanHomotopyCategory.map r₀) ≫ toKanHomotopyCategory.map j, ?_⟩⟩
    rw [Category.assoc, ← Functor.map_comp, hr, IsSplitEpi.id]
  · intro hr'
    refine ⟨⟨section_ (toKanHomotopyCategory.map r) ≫ inv (toKanHomotopyCategory.map j), ?_⟩⟩
    rw [← hr, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc, IsSplitEpi.id]

/-- For any anodyne Kan replacement `j : K ⟶ K_f` and any map `r₀ : K ⟶ X` into a Kan complex `X`,
`r₀` is a split epimorphism in `KanHomotopyCategory` if and only if it extends literally to a map
`r : K_f ⟶ X` with `j ≫ r = r₀` admitting an actual simplicial homotopy section `i : X ⟶ K_f`. -/
theorem isSplitEpi_toKanHomotopyCategory_map_iff_exists_anodyne_factorization_section
    {K K_f X : SSet.{u}} [K_f.KanComplex] [X.KanComplex]
    {j : K ⟶ K_f} (hj : SSet.anodyneExtensions j) (r₀ : K ⟶ X) :
    IsSplitEpi (toKanHomotopyCategory.map r₀) ↔
      ∃ (r : K_f ⟶ X) (i : X ⟶ K_f),
        j ≫ r = r₀ ∧ Nonempty (SSet.Homotopy (i ≫ r) (𝟙 X)) := by
  constructor
  · intro hr₀
    obtain ⟨r, hr⟩ := exists_extension_of_anodyneExtensions hj r₀
    obtain ⟨i, hi⟩ :=
      (isSplitEpi_toKanHomotopyCategory_map_iff_of_anodyne_factorization hj hr).1 hr₀
    exact ⟨r, i, hr, hi⟩
  · rintro ⟨r, i, hr, hi⟩
    exact (isSplitEpi_toKanHomotopyCategory_map_iff_of_anodyne_factorization hj hr).2 ⟨i, hi⟩

/-- Generic receiver on the canonical functorial Kan replacement: any map `r₀ : K ⟶ X` into a Kan
complex `X` that is a split epimorphism in `KanHomotopyCategory` extends literally along
`kanReplacementUnit.app K` to a map `r : kanReplacement.obj K ⟶ X` admitting a simplicial map
`i : X ⟶ kanReplacement.obj K` and an actual simplicial homotopy `SSet.Homotopy (i ≫ r) (𝟙 X)`. -/
theorem exists_kanReplacement_domination_of_isSplitEpi {K X : SSet.{u}} [X.KanComplex]
    (r₀ : K ⟶ X) (hr₀ : IsSplitEpi (toKanHomotopyCategory.map r₀)) :
    ∃ (r : kanReplacement.obj K ⟶ X) (i : X ⟶ kanReplacement.obj K),
      kanReplacementUnit.app K ≫ r = r₀ ∧ Nonempty (SSet.Homotopy (i ≫ r) (𝟙 X)) := by
  let : (kanReplacement.obj K).KanComplex := kanComplex_kanReplacement K
  exact (isSplitEpi_toKanHomotopyCategory_map_iff_exists_anodyne_factorization_section
    (anodyneExtensions_kanReplacementUnit K) r₀).1 hr₀

/-- Generic receiver: for any simplicial set `K`, Kan complex `X`, and prescribed map `r₀ : K ⟶ X`
that is a split epimorphism in `KanHomotopyCategory`, there exist an anodyne Kan replacement
`j : K ⟶ K_f`, a literal factorization `r : K_f ⟶ X` with `j ≫ r = r₀`, a section `i : X ⟶ K_f`,
and an actual simplicial homotopy from `i ≫ r` to `𝟙 X`. -/
theorem exists_anodyne_kan_domination_of_isSplitEpi {K X : SSet.{u}} [X.KanComplex]
    (r₀ : K ⟶ X) (hr₀ : IsSplitEpi (toKanHomotopyCategory.map r₀)) :
    ∃ (K_f : SSet.{u}) (_ : K_f.KanComplex) (j : K ⟶ K_f) (r : K_f ⟶ X) (i : X ⟶ K_f),
      SSet.anodyneExtensions j ∧ j ≫ r = r₀ ∧ Nonempty (SSet.Homotopy (i ≫ r) (𝟙 X)) := by
  obtain ⟨r, i, hr, hi⟩ := exists_kanReplacement_domination_of_isSplitEpi r₀ hr₀
  exact ⟨kanReplacement.obj K, kanComplex_kanReplacement K, kanReplacementUnit.app K, r, i,
    anodyneExtensions_kanReplacementUnit K, hr, hi⟩

/-- A Kan complex `X` is a retract of a simplicial set `K` in `KanHomotopyCategory` if and only if
there exist an anodyne Kan replacement `j : K ⟶ K_f`, simplicial maps `r : K_f ⟶ X` and
`i : X ⟶ K_f`, and an actual simplicial homotopy from `i ≫ r` to `𝟙 X`. -/
theorem nonempty_retract_toKanHomotopyCategory_iff_exists_anodyne_domination
    {K X : SSet.{u}} [X.KanComplex] :
    Nonempty (Retract (toKanHomotopyCategory.obj X) (toKanHomotopyCategory.obj K)) ↔
      ∃ (K_f : SSet.{u}) (_ : K_f.KanComplex) (j : K ⟶ K_f) (r : K_f ⟶ X) (i : X ⟶ K_f),
        SSet.anodyneExtensions j ∧ Nonempty (SSet.Homotopy (i ≫ r) (𝟙 X)) := by
  constructor
  · rintro ⟨ret⟩
    let K_f := kanReplacement.obj K
    let : K_f.KanComplex := kanComplex_kanReplacement K
    have hj : IsIso (toKanHomotopyCategory.map (kanReplacementUnit.app K)) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions_kanReplacementUnit K)
    let eK : toKanHomotopyCategory.obj K ≅ toKanHomotopyCategory.obj K_f := @asIso _ _ _ _ _ hj
    obtain ⟨i, r, h⟩ :=
      (nonempty_retract_toKanHomotopyCategory_iff X K_f).1 ⟨ret.trans (Retract.ofIso eK)⟩
    exact ⟨K_f, inferInstance, kanReplacementUnit.app K, r, i,
      anodyneExtensions_kanReplacementUnit K, h⟩
  · rintro ⟨K_f, hKf, j, r, i, hj, h⟩
    have hIso : IsIso (toKanHomotopyCategory.map j) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions hj
    let eK : toKanHomotopyCategory.obj K ≅ toKanHomotopyCategory.obj K_f := @asIso _ _ _ _ _ hIso
    obtain ⟨ret⟩ := (nonempty_retract_toKanHomotopyCategory_iff X K_f).2 ⟨i, r, h⟩
    exact ⟨ret.trans (Retract.ofIso eK.symm)⟩

/-! ### Actual simplicial finite domination of compact Kan complexes -/

/-- Data witnessing an actual simplicial finite domination of a simplicial set `X`: a finite
simplicial set `finiteSource`, an anodyne Kan replacement `unit : finiteSource ⟶ replacement`,
simplicial maps `retract : replacement ⟶ X` and `section_ : X ⟶ replacement`, and an actual
simplicial homotopy from `section_ ≫ retract` to `𝟙 X`. -/
structure SimplicialFiniteDomination (X : SSet.{u}) where
  /-- The dominating finite simplicial set. -/
  finiteSource : SSet.{u}
  /-- Finiteness of the dominating simplicial set. -/
  finite : finiteSource.Finite
  /-- The Kan replacement of the finite source. -/
  replacement : SSet.{u}
  /-- Fibrancy of the replacement. -/
  isKan : replacement.KanComplex
  /-- The anodyne replacement map from the finite source. -/
  unit : finiteSource ⟶ replacement
  /-- The replacement map is a Kan-anodyne extension. -/
  anodyne : SSet.anodyneExtensions unit
  /-- The simplicial retraction onto `X`. -/
  retract : replacement ⟶ X
  /-- The simplicial section from `X`. -/
  section_ : X ⟶ replacement
  /-- An actual simplicial homotopy from `section_ ≫ retract` to `𝟙 X`. -/
  homotopy : SSet.Homotopy (section_ ≫ retract) (𝟙 X)

attribute [instance] SimplicialFiniteDomination.finite SimplicialFiniteDomination.isKan

namespace SimplicialFiniteDomination

/-- The induced map from the finite simplicial source into `X`, obtained by restricting the
retraction along the anodyne replacement map. -/
@[expose] def sourceMap {X : SSet.{u}} (D : SimplicialFiniteDomination X) : D.finiteSource ⟶ X :=
  D.unit ≫ D.retract

/-- The anodyne replacement map of a simplicial finite domination is a geometric weak
equivalence. -/
theorem geometricWeakEquivalence_unit {X : SSet.{u}} (D : SimplicialFiniteDomination X) :
    simplicialGeometricWeakEquivalences D.unit :=
  simplicialGeometricWeakEquivalences_of_anodyneExtensions D.anodyne

/-- The induced map from the finite source of a simplicial finite domination is a split epimorphism
in `KanHomotopyCategory`. -/
theorem isSplitEpi_sourceMap {X : SSet.{u}} [X.KanComplex] (D : SimplicialFiniteDomination X) :
    IsSplitEpi (toKanHomotopyCategory.map D.sourceMap) :=
  (isSplitEpi_toKanHomotopyCategory_map_iff_of_anodyne_factorization D.anodyne rfl).2
    ⟨D.section_, ⟨D.homotopy⟩⟩

/-- A simplicial finite domination exhibits `X` as a retract of its finite source in
`KanHomotopyCategory`. -/
def retract_toKanHomotopyCategory {X : SSet.{u}} [X.KanComplex]
    (D : SimplicialFiniteDomination X) :
    Retract (toKanHomotopyCategory.obj X) (toKanHomotopyCategory.obj D.finiteSource) :=
  letI := D.isSplitEpi_sourceMap
  ⟨CategoryTheory.section_ (toKanHomotopyCategory.map D.sourceMap),
    toKanHomotopyCategory.map D.sourceMap, IsSplitEpi.id _⟩

end SimplicialFiniteDomination

/-- **HTT Remark 5.4.1.6**, actual simplicial finite domination over a finite subcomplex.
If a Kan complex `X` is a compact object of `spaces`, then it admits a finite subcomplex
`Y : X.obj.Subcomplex`, an anodyne Kan replacement `j : Y ⟶ K_f`, a literal factorization
`r : K_f ⟶ X.obj` with `j ≫ r = Y.ι`, a simplicial section `i : X.obj ⟶ K_f`, and an actual
simplicial homotopy from `i ≫ r` to `𝟙 X.obj`. -/
theorem exists_finite_subcomplex_anodyne_domination_of_isCompactObject (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) :
    ∃ (Y : X.obj.Subcomplex) (_ : SSet.Finite (Y : SSet.{u}))
      (K_f : SSet.{u}) (_ : K_f.KanComplex)
      (j : (Y : SSet.{u}) ⟶ K_f) (r : K_f ⟶ X.obj) (i : X.obj ⟶ K_f),
      SSet.anodyneExtensions j ∧ j ≫ r = Y.ι ∧ Nonempty (SSet.Homotopy (i ≫ r) (𝟙 X.obj)) := by
  let : X.obj.KanComplex := X.property
  obtain ⟨Y, hY, hSplit⟩ := exists_finite_subcomplex_isSplitEpi_of_isCompactObject X hX
  obtain ⟨K_f, hKf, j, r, i, hj, hr, hH⟩ := exists_anodyne_kan_domination_of_isSplitEpi Y.ι hSplit
  exact ⟨Y, hY, K_f, hKf, j, r, i, hj, hr, hH⟩

/-- **HTT Remark 5.4.1.6**, actual simplicial finite domination criterion.
A Kan complex `X` is a compact object of the ∞-category of spaces if and only if it admits an
actual simplicial finite domination `SimplicialFiniteDomination X.obj`. -/
theorem isCompactObject_spaces_iff_nonempty_simplicialFiniteDomination (X : KanCat.{u}) :
    IsCompactObject.{u + 1, u} (spaces.ofKan X) ↔ Nonempty (SimplicialFiniteDomination X.obj) := by
  let : X.obj.KanComplex := X.property
  constructor
  · intro hX
    obtain ⟨Y, hY, K_f, hKf, j, r, i, hj, _, ⟨H⟩⟩ :=
      exists_finite_subcomplex_anodyne_domination_of_isCompactObject X hX
    exact ⟨⟨(Y : SSet.{u}), hY, K_f, hKf, j, hj, r, i, H⟩⟩
  · rintro ⟨D⟩
    exact isCompactObject_spaces_of_retract_finite X D.finiteSource D.retract_toKanHomotopyCategory

/-- Unbundled form of `isCompactObject_spaces_iff_nonempty_simplicialFiniteDomination`: a Kan
complex `X` is a compact object of `spaces` if and only if there exist a finite simplicial set `K`,
an anodyne Kan replacement `j : K ⟶ K_f`, maps `r : K_f ⟶ X.obj` and `i : X.obj ⟶ K_f`, and an
actual simplicial homotopy from `i ≫ r` to `𝟙 X.obj`. -/
theorem isCompactObject_spaces_iff_exists_anodyne_finite_domination (X : KanCat.{u}) :
    IsCompactObject.{u + 1, u} (spaces.ofKan X) ↔
      ∃ (K : SSet.{u}) (_ : K.Finite) (K_f : SSet.{u}) (_ : K_f.KanComplex)
        (j : K ⟶ K_f) (r : K_f ⟶ X.obj) (i : X.obj ⟶ K_f),
        SSet.anodyneExtensions j ∧ Nonempty (SSet.Homotopy (i ≫ r) (𝟙 X.obj)) := by
  rw [isCompactObject_spaces_iff_nonempty_simplicialFiniteDomination]
  constructor
  · rintro ⟨D⟩
    exact ⟨D.finiteSource, D.finite, D.replacement, D.isKan, D.unit, D.retract, D.section_,
      D.anodyne, ⟨D.homotopy⟩⟩
  · rintro ⟨K, hK, K_f, hKf, j, r, i, hj, ⟨H⟩⟩
    exact ⟨⟨K, hK, K_f, hKf, j, hj, r, i, H⟩⟩

end

end HigherToposTheory
