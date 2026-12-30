module

public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
public import HigherToposTheory.Chapter2.EnrichedCartesianSquares
public import HigherToposTheory.Chapter5.KanFibrationsOver
import all HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter2.LocallyCartesianCriterion
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.RightMappingTranspose
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Homotopy fibres of the postcomposition in a simplicial category

Let `u : b ⟶ c` be an arrow of a simplicial category `A` with Kan Homs, and let `a` be an object. In
the coherent nerve of `A` the edges `a ⟶ b` over `c` form the fibre of `N(A)_{/u} ⟶ N(A)_{/c}` over
an arrow `w : a ⟶ c`. We compare it with the fibre over `w` of a Kan fibration replacing
`u_* : Hom(a, b) ⟶ Hom(a, c)`.

- `homToNerve a b`: the canonical map from `Hom(a, b)` to the right mapping space of the nerve.
- `PostcompositionSpace a u`: the fibre of `N(A)_{/u}` over `a`, with its restrictions
  `postcompositionSource` and `postcompositionTarget` to the endpoints of `u`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite SSet
open EnrichedCategory
open LeanFormalizations.Quasicategories
  hiding rightMappingSpace rightMappingSpaceMap rightMappingSpaceHomEquiv
    rightMappingSpace_kanComplex
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {A : SmallSimplicialCategory.{u}}

/-- The vertex of the coherent nerve given by an object. -/
abbrev coherentNerveVertex (a : A) : (simplicialNerveFunctor.obj A) _⦋0⦌ :=
  (coherentNerveVertexEquiv A).symm a

local notation "ν" => coherentNerveVertex

/-- The canonical map from an enriched Hom to the right mapping space of the coherent nerve. -/
def homToNerve (a b : A) : (a ⟶[SSet.{u}] b) ⟶ HigherToposTheory.rightMappingSpace (ν a) (ν b) :=
  (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _ ≫
    (coherentNerveRightMappingIsoOfObjects a b).inv

private theorem homToNerve_eq (a b : A) : homToNerve a b =
    eqToHom (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]) ≫
      homToRightMappingSpace (ν a) (ν b) := by
  have h : (coherentNerveVertexEquiv A (ν a) ⟶[SSet.{u}] coherentNerveVertexEquiv A (ν b)) =
      (a ⟶[SSet.{u}] b) := by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h' := (projectionMate coherentRightMappingAdjunction
    coherentRightMappingProjection).naturality (eqToHom h.symm)
  have e : (coherentNerveRightMappingIsoOfObjects a b).inv =
      (rightMappingSingular coherentRealizationObjectsIso).map (eqToHom h.symm) ≫
        (coherentNerveRightMappingIso (ν a) (ν b)).inv := rfl
  refine (congrArg (_ ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h'.symm).trans (Category.assoc _ _ _)

private theorem edge_homToRightMappingSpace_eqToHom {x y : (simplicialNerveFunctor.obj A) _⦋0⦌}
    {a b : A} (hx : coherentNerveVertexEquiv A x = a) (hy : coherentNerveVertexEquiv A y = b)
    (e : CoherentNerveEdge a b) :
    (rightMappingSpaceEdgeEquiv x y ((eqToHom (by rw [hx, hy]) ≫ homToRightMappingSpace x y).app
      (op ⦋0⦌) (coherentNerveEdgeEquiv a b e))).edge = SSet.yonedaEquiv e.val := by
  subst hx hy
  obtain ⟨e, rfl⟩ := Edge.toCoherentNerveEdge_surjective e
  rw [eqToHom_refl, Category.id_comp, rightMappingSpaceEdgeEquiv_homToRightMappingSpace]
  exact (Equiv.apply_symm_apply _ _).symm

/-- The canonical map sends an arrow to the edge which it defines. -/
theorem rightMappingSpaceEdgeEquiv_homToNerve {a b : A} (e : CoherentNerveEdge a b) :
    (rightMappingSpaceEdgeEquiv _ _ ((homToNerve a b).app (op ⦋0⦌)
      (coherentNerveEdgeEquiv a b e))).edge = SSet.yonedaEquiv e.val := by
  rw [homToNerve_eq]
  exact edge_homToRightMappingSpace_eqToHom (Equiv.apply_symm_apply _ _)
    (Equiv.apply_symm_apply _ _) e

/-- The canonical map is an equivalence if the Homs are Kan complexes. -/
theorem categoricalEquivalences_homToNerve [(simplicialNerveFunctor.obj A).Quasicategory] (a b : A)
    [(a ⟶[SSet.{u}] b).KanComplex] : categoricalEquivalences (homToNerve a b) := by
  have : (coherentNerveVertexEquiv A (ν a) ⟶[SSet.{u}]
      coherentNerveVertexEquiv A (ν b)).KanComplex := by
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have : (HigherToposTheory.rightMappingSpace (ν a) (ν b)).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  rw [homToNerve_eq]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_homToRightMappingSpace _ _))

/-- The fibre over `a` of the overcategory of the nerve over the edge `u : b ⟶ c`. -/
abbrev PostcompositionSpace (a : A) {b c : A} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) : SSet.{u} :=
  simplicialOvercategoryFiber (coherentNerveEdgeOfPoint u).val (SSet.const (ν a))

/-- Restriction to the source of `u`. -/
abbrev postcompositionSource (a : A) {b c : A} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    PostcompositionSpace a u ⟶ HigherToposTheory.rightMappingSpace (ν a) (ν b) :=
  simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
    (stdSimplex_δ_one_coherentNerveEdgeOfPoint u) _

/-- Restriction to the target of `u`. -/
abbrev postcompositionTarget (a : A) {b c : A} (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    PostcompositionSpace a u ⟶ HigherToposTheory.rightMappingSpace (ν a) (ν c) :=
  simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
    (stdSimplex_δ_zero_coherentNerveEdgeOfPoint u) _

section

variable [(simplicialNerveFunctor.obj A).Quasicategory] (a : A) {b c : A}
  (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))

theorem fibration_postcompositionTarget : Fibration (postcompositionTarget a u) := by
  have : (HigherToposTheory.rightMappingSpace (ν a) (ν c)).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  exact fibration_of_isRightFibration_of_kanComplex _
    (isRightFibration_simplicialOvercategoryFiberRestrict _ _ _)

/-- The point is a Kan complex. -/
theorem kanComplex_point : (Δ[0] : SSet.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

theorem categoricalEquivalences_postcompositionSource :
    categoricalEquivalences (postcompositionSource a u) := by
  have key {σ : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj A}
      {r : (Δ[0] : SSet.{u}) ⟶ simplicialNerveFunctor.obj A}
      (h : stdSimplex.δ (1 : Fin 2) ≫ σ = r) :
      trivialKanFibrations (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2)) h
        (SSet.const (ν a))) := by
    subst h
    exact trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne _
      leftAnodyneExtensions_initialEndpoint σ _
  have h := key (stdSimplex_δ_one_coherentNerveEdgeOfPoint u)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences] at h
  exact h.2

end

end

end HigherToposTheory
