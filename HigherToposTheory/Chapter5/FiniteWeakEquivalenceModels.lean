module

public import HigherToposTheory.Chapter1.FiniteCWSimplicialModels
public import HigherToposTheory.Chapter1.LocalizedKanMaps
public import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter1.SingularKanComplex

/-!
# Finite simplicial models of Kan complexes with a finite CW homotopy type

[HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440), April 2017,
printed pp. 422–423, asks when a Kan complex `X` receives a weak homotopy equivalence `Y ⟶ X`
from a finite simplicial set `Y`. This module shows that this happens exactly when the geometric
realization of `X` is homotopy equivalent to a finite CW complex. It does not decide when the
latter holds: the simply connected case and Wall's finiteness obstruction cited in the source
remain open.

The comparison works with the given continuous map. For any simplicial set `K`, any Kan complex
`X` and any continuous map `g : |K| ⟶ |X|`, there is a simplicial map `f : K ⟶ X` whose realization
is homotopic to `g`. It is a geometric weak equivalence exactly when the adjoint of `g` is one.
Two maps into `X` are simplicially homotopic exactly when their realizations are homotopic, so
`f` is unique up to homotopy.

* `exists_originalKan_map_realizationClass`: the simplicial representative of a continuous map.
* `originalKan_realization_homotopic_iff`: realization detects homotopy of maps into a Kan complex.
* `exists_originalKan_weakEquivalence_of_realization`: a given homotopy equivalence `|K| ≃ₕ |X|` is
  homotopic to the realization of a geometric weak equivalence `K ⟶ X`.
* `exists_finite_originalKan_model_iff_finiteCW`: `X` has a finite simplicial model exactly when
  `|X|` has the homotopy type of a finite CW complex.

The target `X` is the given Kan complex itself, not a replacement, and the finite source need not be
a Kan complex. Write `L` for the localization `toKanHomotopyCategory`, `η : X ⟶ Sing |X|` for the
unit and `a : K ⟶ Sing |X|` for the adjoint of `g`. Since `L` inverts `η`, the morphism
`L(a) ≫ L(η)⁻¹` has a simplicial representative `f`. Then `f ≫ η` and `a` agree in `L`, so they
are simplicially homotopic. Their adjoints are `|f|` and `g`.

Adapted from [Yonoha's source-assembled adapter](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4100#issuecomment-8027258923).
-/

public section

open CategoryTheory SSet Simplicial
open LeanFormalizations.Quasicategories KanHomotopyCategory
open scoped Topology Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The adjoint of the realization of a simplicial map is the map followed by the unit. -/
private theorem singularAdjoint_toTop_map {K X : SSet.{u}} (f : K ⟶ X) :
    sSetTopAdj.homEquiv K (toTop.obj X) (toTop.map f) = f ≫ sSetTopAdj.unit.app X := by
  rw [Adjunction.homEquiv_unit]
  exact (sSetTopAdj.unit.naturality f).symm

/-- The realization–singular unit of a simplicial set is inverted by `toKanHomotopyCategory`. -/
private theorem isIso_toKanHomotopyCategory_map_unit (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (sSetTopAdj.unit.app X)) :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_sSetTopAdj_unit X)

/-- Every continuous map `g : |K| ⟶ |X|` into the realization of a Kan complex is homotopic to the
realization of a simplicial map `f : K ⟶ X`. The map `f` is a geometric weak equivalence exactly
when the adjoint of `g` is one. -/
theorem exists_originalKan_map_realizationClass
    {K X : SSet.{u}} [X.KanComplex] (g : toTop.obj K ⟶ toTop.obj X) :
    ∃ f : K ⟶ X, (toTop.map f).hom.Homotopic g.hom ∧
      (simplicialGeometricWeakEquivalences f ↔
        simplicialGeometricWeakEquivalences (sSetTopAdj.homEquiv K (toTop.obj X) g)) := by
  let L := toKanHomotopyCategory.{u}
  let η : X ⟶ TopCat.toSSet.obj (toTop.obj X) := sSetTopAdj.unit.app X
  let a : K ⟶ TopCat.toSSet.obj (toTop.obj X) := sSetTopAdj.homEquiv K (toTop.obj X) g
  let : (TopCat.toSSet.obj (toTop.obj X)).KanComplex := singularSet_kanComplex _
  let : IsIso (L.map η) := isIso_toKanHomotopyCategory_map_unit X
  obtain ⟨f, hf⟩ := surjective_map_into_kan_of_geometric_localization L
    (X := K) (Y := X) (L.map a ≫ inv (L.map η))
  have hcomp : L.map f ≫ L.map η = L.map a := by
    rw [hf, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hH : Nonempty (SSet.Homotopy (f ≫ η) a) :=
    (map_into_kan_eq_iff_homotopy_of_geometric_localization L (f ≫ η) a).1
      ((L.map_comp f η).trans hcomp)
  refine ⟨f, ?_, ?_⟩
  · apply (homotopic_iff_singularAdjoint (toTop.map f) g).2
    rw [singularAdjoint_toTop_map f]
    exact hH
  · rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
      simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    change IsIso (L.map f) ↔ IsIso (L.map a)
    constructor
    · intro hfI
      rw [← hcomp]
      infer_instance
    · intro haI
      rw [hf]
      infer_instance

/-- Two maps into a Kan complex are simplicially homotopic exactly when their realizations are
homotopic. -/
theorem originalKan_realization_homotopic_iff
    {K X : SSet.{u}} [X.KanComplex] (f g : K ⟶ X) :
    (toTop.map f).hom.Homotopic (toTop.map g).hom ↔ Nonempty (SSet.Homotopy f g) := by
  constructor
  · intro h
    let η : X ⟶ TopCat.toSSet.obj (toTop.obj X) := sSetTopAdj.unit.app X
    let : (TopCat.toSSet.obj (toTop.obj X)).KanComplex := singularSet_kanComplex _
    let : IsIso (toKanHomotopyCategory.map η) := isIso_toKanHomotopyCategory_map_unit X
    have hh : Nonempty (SSet.Homotopy (f ≫ η) (g ≫ η)) := by
      have h' := (homotopic_iff_singularAdjoint (toTop.map f) (toTop.map g)).1 h
      rwa [singularAdjoint_toTop_map, singularAdjoint_toTop_map] at h'
    have he := (toKanHomotopyCategory_map_eq_iff_homotopy (f ≫ η) (g ≫ η)).2 hh
    rw [Functor.map_comp, Functor.map_comp] at he
    exact (toKanHomotopyCategory_map_eq_iff_homotopy f g).1
      ((cancel_mono (toKanHomotopyCategory.map η)).1 he)
  · rintro ⟨H⟩
    exact ⟨realizeHomotopy H⟩

/-- A given homotopy equivalence `e : |K| ≃ₕ |X|`, with `X` a Kan complex, is homotopic to the
realization of a geometric weak equivalence `K ⟶ X`. The simplicial set `K` need not be finite. -/
theorem exists_originalKan_weakEquivalence_of_realization
    {K X : SSet.{u}} [X.KanComplex]
    (e : ContinuousMap.HomotopyEquiv (toTop.obj K) (toTop.obj X)) :
    ∃ f : K ⟶ X, simplicialGeometricWeakEquivalences f ∧
      (toTop.map f).hom.Homotopic e.toFun := by
  obtain ⟨f, hH, hf⟩ := exists_originalKan_map_realizationClass (TopCat.ofHom e.toFun)
  exact ⟨f, hf.2
    (FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_of_homotopyEquiv e), hH⟩

/-- **HTT Remark 5.4.1.6**, finite models. A Kan complex `X` receives a geometric weak equivalence
from a finite simplicial set exactly when its realization is homotopy equivalent to a space with a
CW structure with finitely many cells. -/
theorem exists_finite_originalKan_model_iff_finiteCW (X : SSet.{u}) [X.KanComplex] :
    (∃ K : SSet.{u}, K.Finite ∧ ∃ f : K ⟶ X, simplicialGeometricWeakEquivalences f) ↔
      (∃ T : TopCat.{u}, (∃ c : TopCat.CWComplex T, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv T (toTop.obj X))) := by
  constructor
  · rintro ⟨K, hK, f, hf⟩
    change IsWeakHomotopyEquivalence (toTop.map f).hom at hf
    exact ⟨toTop.obj K, ⟨realizationCW K, finite_realizationCWCells K⟩,
      ⟨realizedWhitehead (toTop.map f) hf⟩⟩
  · intro h
    obtain ⟨K, hK, ⟨e⟩⟩ :=
      (FiniteCWSimplicialModels.homotopyEquiv_finite_realization_iff_finite_cwComplex
        (toTop.obj X)).2 h
    obtain ⟨f, hf, _⟩ := exists_originalKan_weakEquivalence_of_realization e
    exact ⟨K, hK, f, hf⟩

end

end HigherToposTheory
