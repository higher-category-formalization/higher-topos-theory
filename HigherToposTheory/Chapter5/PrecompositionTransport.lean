module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.Localizations

/-!
# Precomposition and functors

For an arrow `f : a ⟶ b` and an object `z` of a quasicategory, `nativePrecomposition z f` is the map
`Map(b, z) ⟶ Map(a, z)`. We compare the condition that it is an equivalence along functors.

* `isIso_nativePrecomposition_comp_iff_of_isFullyFaithful`: a fully faithful functor preserves and
  detects the condition. So does a trivial Kan fibration
  (`isIso_nativePrecomposition_comp_iff_of_trivialKanFibrations`).
* `IsQuasicategoryLeftAdjoint.isIso_nativePrecomposition_comp_iff`: if `F` is left adjoint to `G`,
  then `z` sees `F f` as an equivalence if and only if `G z` sees `f` as an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

local notation "preHom" => eHomWhiskerRight SimplicialGeometricHomotopyCategory

private theorem isIso_nativePrecomposition_iff_preHom {X : SSet.{u}} [X.Quasicategory] (z : X _⦋0⦌)
    (f : (Δ[1] : SSet.{u}) ⟶ X) : IsIso (nativePrecomposition z f) ↔
      IsIso (preHom (eEdge (edgeOfSimplicialMap f)) (eVertex X z)) := by
  rw [isIso_nativePrecomposition_iff_isIso_eHomWhiskerRight, eEdge, homotopyEnrichmentEdge_raw]

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful functor `F` preserves and detects the arrows `f` such that `Map(f, z)` is an
equivalence. -/
theorem isIso_nativePrecomposition_comp_iff_of_isFullyFaithful {F : C ⟶ D}
    (hF : SimplicialMap.IsFullyFaithful F) (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition (F.app (op ⦋0⦌) z) (f ≫ F)) ↔ IsIso (nativePrecomposition z f) := by
  rw [isIso_nativePrecomposition_iff_preHom, isIso_nativePrecomposition_iff_preHom]
  let e := edgeOfSimplicialMap f
  have h (x : C _⦋0⦌) := isIso_hMap_of_fullyFaithful F hF x z
  have key := preHom_map F e z
  have h₀ := h (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have h₁ := h (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))
  change IsIso (preHom (eEdge (e.map F)) (eVertex D (F.app (op ⦋0⦌) z))) ↔
    IsIso (preHom (eEdge e) (eVertex C z))
  exact (isIso_comp_left_iff _ _).symm.trans
    ((iff_of_eq (congrArg (fun k ↦ IsIso k) key.symm)).trans (isIso_comp_right_iff _ _))

/-- A trivial Kan fibration `F` preserves and detects the arrows `f` such that `Map(f, z)` is an
equivalence. -/
theorem isIso_nativePrecomposition_comp_iff_of_trivialKanFibrations {F : C ⟶ D}
    (hF : trivialKanFibrations F) (z : C _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition (F.app (op ⦋0⦌) z) (f ≫ F)) ↔ IsIso (nativePrecomposition z f) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hF
  exact isIso_nativePrecomposition_comp_iff_of_isFullyFaithful
    ((SimplicialMap.isGeometricEquivalence_iff F).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F
        (categoricalEquivalence_of_rlp_monomorphisms hF))).1 z f

set_option backward.isDefEq.respectTransparency false in
/-- Let `F` be left adjoint to `G`. Then `Map(F f, z)` is an equivalence if and only if
`Map(f, G z)` is one. -/
theorem IsQuasicategoryLeftAdjoint.isIso_nativePrecomposition_comp_iff {F : C ⟶ D} {G : D ⟶ C}
    (hF : IsQuasicategoryLeftAdjoint F G) (z : D _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ C) :
    IsIso (nativePrecomposition z (f ≫ F)) ↔
      IsIso (nativePrecomposition (G.app (Opposite.op ⦋0⦌) z) f) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hF
  rw [isIso_nativePrecomposition_iff_preHom, isIso_nativePrecomposition_iff_preHom]
  let e := edgeOfSimplicialMap f
  let Gz := eVertex C (G.app (Opposite.op ⦋0⦌) z)
  change IsIso (preHom (eEdge (e.map F)) (eVertex D z)) ↔ IsIso (preHom (eEdge e) Gz)
  have hu := η.isUnit_iff_isIso_geometricHomMap.1 hη
  have ha := hu (f.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) z
  have hb := hu (f.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) z
  have hn {a b : C _⦋0⦌} (e : Edge a b) : eEdge e ≫ eEdge (η.component b) =
      eEdge (η.component a) ≫ eEdge ((e.map F).map G) := by
    apply (eHomEquiv SimplicialGeometricHomotopyCategory).injective
    rw [← LeanFormalizations.Quasicategories.EnrichedEquivalence.postcomp,
      ← LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp]
    change homotopyEnrichmentEdge e ≫ _ = homotopyEnrichmentEdge (e.map (F ≫ G)) ≫ _
    rw [← homotopyEnrichmentEdge_map, Category.assoc]
    exact congrArg _ (preHom_naturality (L := F ≫ G) η a b)
  have h : η.geometricHomMap _ z ≫ preHom (eEdge e) Gz =
      preHom (eEdge (e.map F)) (eVertex D z) ≫ η.geometricHomMap _ z := by
    have hw := congrArg (fun k ↦ preHom k Gz) (hn e)
    rw [eHomWhiskerRight_comp, eHomWhiskerRight_comp] at hw
    have hm := preHom_map G (e.map F) z
    rw [η.geometricHomMap_eq, η.geometricHomMap_eq, Category.assoc]
    exact (congrArg (homotopyHomMap G rfl rfl ≫ ·) hw).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hm.symm).trans (Category.assoc _ _ _)))
  rw [← isIso_comp_left_iff (η.geometricHomMap _ z) (preHom (eEdge e) Gz), h, isIso_comp_right_iff]

end

end HigherToposTheory
