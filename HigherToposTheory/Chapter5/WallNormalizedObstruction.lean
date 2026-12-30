module

public import HigherToposTheory.Chapter5.CompactKanNormalizedCover

import HigherToposTheory.Chapter5.WallCoverHomotopyEquivalence

/-!
# Wall obstruction of normalized covering chains

For a fixed classifier on a compact Kan complex, the reduced Euler class of a bounded finite
projective model of its normalized covering chains is independent of the model and its cutoff.
It is preserved by geometric weak equivalences with the classifier pulled back along the map.
This is the chain-level invariant used in HTT Remark 5.4.1.6, with the universal-cover
interpretation of Wall's finiteness obstruction when the classifier describes that cover.
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

variable {G : Type u} [Group G]

/-- The reduced Wall class of the normalized chains of the cover classified by `α`. -/
noncomputable def normalizedCoverWallObstruction (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) (α : X.obj ⟶ BG G) :
    ReducedK0 (MonoidAlgebra ℤ G) := by
  let model := exists_projective_normalizedCover_model_of_isCompactObject X hX α
  let := model.choose_spec.choose_spec.2.1
  let := model.choose_spec.choose_spec.2.2.1
  exact wallEulerChar model.choose model.choose_spec.choose

/-- Any bounded finite projective complex with a quasi-isomorphism into the actual
normalized covering chains computes the same Wall class at any valid cutoff. -/
theorem wallEulerChar_eq_normalizedCoverWallObstruction (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) (α : X.obj ⟶ BG G)
    {P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ} (N : ℕ)
    [∀ j, Module.Finite (MonoidAlgebra ℤ G) (P.X j)]
    [∀ j, Module.Projective (MonoidAlgebra ℤ G) (P.X j)]
    (hP : ∀ j ≥ N, Subsingleton (P.X j))
    (f : P ⟶ coverNormalizedChainComplex α) (hf : QuasiIso f) :
    wallEulerChar P N = normalizedCoverWallObstruction X hX α := by
  let model := exists_projective_normalizedCover_model_of_isCompactObject X hX α
  let Q := model.choose
  let M := model.choose_spec.choose
  have hmodel := model.choose_spec.choose_spec
  let := hmodel.2.1
  let := hmodel.2.2.1
  let e := hmodel.1.some
  have hQ := hmodel.2.2.2
  change wallEulerChar P N = wallEulerChar Q M
  calc
    wallEulerChar P N = wallEulerChar P (max N M) :=
      wallEulerChar_eq_of_ge P (le_max_left N M) hP
    _ = wallEulerChar Q (max N M) :=
      wallEulerChar_eq_of_cospan_quasiIso (max N M)
        (fun j hj ↦ hP j ((le_max_left N M).trans hj))
        (fun j hj ↦ hQ j ((le_max_right N M).trans hj)) f e.hom
    _ = wallEulerChar Q M := (wallEulerChar_eq_of_ge Q (le_max_right N M) hQ).symm

/-- A geometric weak equivalence of compact Kan complexes preserves the normalized Wall
class when the source classifier is pulled back from the target. -/
theorem normalizedCoverWallObstruction_eq_of_geometricWeakEquivalence (X Y : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X))
    (hY : IsCompactObject.{u + 1, u} (spaces.ofKan Y))
    (f : X.obj ⟶ Y.obj) (hf : simplicialGeometricWeakEquivalences f) (α : Y.obj ⟶ BG G) :
    normalizedCoverWallObstruction X hX (f ≫ α) = normalizedCoverWallObstruction Y hY α := by
  let : Y.obj.KanComplex := Y.property
  obtain ⟨P, N, ⟨e⟩, hFinite, hProjective, hBound⟩ :=
    exists_projective_normalizedCover_model_of_isCompactObject X hX (f ≫ α)
  let := hFinite
  let := hProjective
  let : QuasiIso (coverNormalizedChainComplexMap f α) :=
    quasiIso_coverNormalizedChainComplexMap_of_geometric hf α
  calc
    normalizedCoverWallObstruction X hX (f ≫ α) = wallEulerChar P N :=
      (wallEulerChar_eq_normalizedCoverWallObstruction X hX (f ≫ α) N hBound
        e.hom e.quasiIso_hom).symm
    _ = normalizedCoverWallObstruction Y hY α :=
      wallEulerChar_eq_normalizedCoverWallObstruction Y hY α N hBound
        (e.hom ≫ coverNormalizedChainComplexMap f α) (quasiIso_comp _ _)

/-- The Wall class vanishes if a finite simplicial set admits a geometric weak
equivalence to the original Kan complex. -/
theorem normalizedCoverWallObstruction_eq_zero_of_finite_weakEquivalence (X : KanCat.{u})
    (hX : IsCompactObject.{u + 1, u} (spaces.ofKan X)) (α : X.obj ⟶ BG G)
    {K : SSet.{u}} [K.Finite] (f : K ⟶ X.obj) (hf : simplicialGeometricWeakEquivalences f) :
    normalizedCoverWallObstruction X hX α = 0 := by
  let : X.obj.KanComplex := X.property
  obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite (X := K)
  calc
    normalizedCoverWallObstruction X hX α = wallEulerChar (coverNormalizedChainComplex (f ≫ α)) d :=
      (wallEulerChar_eq_normalizedCoverWallObstruction X hX α d
        (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT (f ≫ α) d)
        (coverNormalizedChainComplexMap f α)
        (quasiIso_coverNormalizedChainComplexMap_of_geometric hf α)).symm
    _ = 0 := wallEulerChar_eq_zero_of_free (coverNormalizedChainComplex (f ≫ α)) d

end HigherToposTheory
