module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter5.FilteredColimitQuasicategoryReplacement
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Gluing two walking coherent isomorphisms along an edge

The inclusion of the forward edge in the walking coherent isomorphism `J` is anodyne but
not a categorical equivalence. Its cobase change along itself is a categorical
equivalence, since an inner anodyne replacement of the glued simplicial set is a Kan
complex. This is the input from simplicial sets for the invertibility hypothesis of
[HTT Example A.3.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=881), April
2017, printed p. 863.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.CoherentIsomorphismGluing

noncomputable section

/-- The forward edge of the walking coherent isomorphism. -/
abbrev forwardEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

local instance : (coherentIso.{u}).KanComplex :=
  (fibration_iff _).2 (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
    coherentIso.rlp_terminal_from)

/-- Gluing two walking coherent isomorphisms along their forward edges does not change the
categorical homotopy type. -/
theorem categoricalEquivalences_of_isPushout_forwardEdge {K : SSet.{u}}
    {a b : coherentIso.{u} ⟶ K} (sq : IsPushout forwardEdge forwardEdge a b) :
    categoricalEquivalences b := by
  let R := filteredColimitQuasicategoryReplacement.obj K
  let η : K ⟶ R := filteredColimitQuasicategoryReplacementUnit.app K
  have hη : innerAnodyneExtensions η :=
    innerAnodyneExtensions_filteredColimitQuasicategoryReplacementUnit K
  have : R.Quasicategory := inferInstance
  let core := equivalenceCore R
  have : (core : SSet.{u}).KanComplex := kanComplex_equivalenceCore R
  let la := (equivalenceCoreLiftEquiv coherentIso R).symm (a ≫ η)
  let lb := (equivalenceCoreLiftEquiv coherentIso R).symm (b ≫ η)
  have hla : la ≫ core.ι = a ≫ η := (equivalenceCoreLiftEquiv coherentIso R).apply_symm_apply _
  have hlb : lb ≫ core.ι = b ≫ η := (equivalenceCoreLiftEquiv coherentIso R).apply_symm_apply _
  let l : K ⟶ (core : SSet.{u}) := sq.desc la lb (by
    rw [← cancel_mono core.ι, Category.assoc, Category.assoc, hla, hlb, sq.w_assoc])
  have hl : l ≫ core.ι = η := by
    apply sq.hom_ext
    · rw [sq.inl_desc_assoc, hla]
    · rw [sq.inr_desc_assoc, hlb]
  have : HasLiftingProperty η core.ι := hη _ (innerFibration_equivalenceCore_ι R).mem
  let s : CommSq l η core.ι (𝟙 R) := ⟨by rw [hl, Category.comp_id]⟩
  have hr : s.lift ≫ core.ι = 𝟙 R := s.fac_right
  have : IsIso s.lift := ⟨core.ι, hr, by
    rw [← cancel_mono core.ι, Category.assoc, hr, Category.comp_id, Category.id_comp]⟩
  have : R.KanComplex := isFibrant_of_fibration s.lift
  have hb : anodyneExtensions (b ≫ η) :=
    comp_mem _ _ _
      (anodyneExtensions.of_isPushout sq.flip anodyneExtensions_coherentIso_forwardEdge)
      (innerAnodyneExtensions_le _ hη)
  have h := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 hb
  have h' : categoricalEquivalences (b ≫ η) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan _).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 h.2))
  exact categoricalEquivalences.of_postcomp _ _ hη.categoricalEquivalence h'

end

end HigherToposTheory.CoherentIsomorphismGluing
