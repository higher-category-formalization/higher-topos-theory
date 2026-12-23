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
- `exists_equivalence_postcompositionFiber`: the comparison, with its value on arrows.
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

/-- A strict section over the postcomposition. -/
private theorem exists_section [(a ⟶[SSet.{u}] b).KanComplex] :
    ∃ s : (a ⟶[SSet.{u}] b) ⟶ PostcompositionSpace a u, categoricalEquivalences s ∧
      s ≫ postcompositionSource a u = homToNerve a b ∧
      s ≫ postcompositionTarget a u = enrichedHomPostcompose a u ≫ homToNerve a c := by
  obtain ⟨s, h₁, h₂⟩ := exists_overcategoryFiber_section_postcompose a u
  have h₃ : (homToNerve a b ≫ s) ≫ postcompositionSource a u = homToNerve a b := by
    rw [Category.assoc, h₁, Category.comp_id]
  refine ⟨homToNerve a b ≫ s, categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences_postcompositionSource a u)
    (by rw [h₃]; exact categoricalEquivalences_homToNerve a b), h₃, ?_⟩
  rw [← cancel_mono (coherentNerveRightMappingIsoOfObjects a c).hom, Category.assoc,
    Category.assoc, ← Category.assoc s, h₂, homToNerve, homToNerve]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact ((projectionMate coherentRightMappingAdjunction
    coherentRightMappingProjection).naturality _).symm

/-- **The homotopy fibre of a postcomposition.** Let `k : Hom(a, b) ⟶ E` be an equivalence and
`q : E ⟶ Hom(a, c)` a Kan fibration such that `k ≫ q` is the composition with `u : b ⟶ c`. The fibre
of `q` over an arrow `w : a ⟶ c` is equivalent to the fibre over `w` of the restriction of
`N(A)_{/u} ×_{N(A)} {a}` to the target of `u`. The equivalence is the restriction of a map `d` of
total spaces. The composite of `k`, `d` and the restriction to the source of `u` is homotopic to the
canonical map `Hom(a, b) ⟶ Hom^R(a, b)`. -/
theorem exists_equivalence_postcompositionFiber [(a ⟶[SSet.{u}] b).KanComplex]
    [(a ⟶[SSet.{u}] c).KanComplex] {E : SSet.{u}} {k : (a ⟶[SSet.{u}] b) ⟶ E}
    {q : E ⟶ (a ⟶[SSet.{u}] c)} [Fibration q] (hk : categoricalEquivalences k)
    (hkq : k ≫ q = enrichedHomPostcompose a u) (w : (Δ[0] : SSet.{u}) ⟶ (a ⟶[SSet.{u}] c)) :
    ∃ (d : E ⟶ PostcompositionSpace a u)
      (D : pullback q w ⟶ pullback (postcompositionTarget a u) (w ≫ homToNerve a c)),
      categoricalEquivalences d ∧ d ≫ postcompositionTarget a u = q ≫ homToNerve a c ∧
      toKanHomotopyCategory.map (k ≫ d ≫ postcompositionSource a u) =
        toKanHomotopyCategory.map (homToNerve a b) ∧
      categoricalEquivalences D ∧ D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ d := by
  obtain ⟨s, hs, hs₁, hs₂⟩ := exists_section a u
  have := fibration_postcompositionTarget a u
  have : (HigherToposTheory.rightMappingSpace (ν a) (ν c)).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex _ _
  have hP : (PostcompositionSpace a u).KanComplex := kanComplex_simplicialOvercategoryFiber _ _
  let r := postcompositionTarget a u
  let h := homToNerve a c
  have := kanFibration_pullback_snd r h
  have : (pullback r h).KanComplex := isFibrant_of_fibration (pullback.snd r h)
  have hf : categoricalEquivalences (pullback.fst r h) := by
    have h₀ := hasSimplicialHomotopyInverse_pullback_snd_of_fibration h r
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
        (categoricalEquivalences_homToNerve a c))
    have := kanFibration_pullback_fst h r
    have : (pullback h r).KanComplex := isFibrant_of_fibration (pullback.fst h r)
    rw [← pullbackSymmetry_hom_comp_snd]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 h₀)
  have hl : categoricalEquivalences (pullback.lift (f := r) (g := h) s _ hs₂) :=
    categoricalEquivalences.of_postcomp _ _ hf (by rwa [pullback.lift_fst])
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_equivalence_over_of_replacements (p := q)
    (q := pullback.snd r h) hk hl (by rw [hkq, pullback.lift_snd])
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_point
  let e : pullback (pullback.snd r h) w ≅ pullback r (w ≫ h) := pullbackLeftPullbackSndIso r h w
  refine ⟨d ≫ pullback.fst r h, pullback.lift (pullback.fst q w ≫ d) (pullback.snd q w)
    (by rw [Category.assoc, hd₁, pullback.condition]) ≫ e.hom,
    categoricalEquivalences.comp_mem _ _ hd hf, ?_, ?_,
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_pullbackMap_of_kanFibrations hd hd₁ w)
      (categoricalEquivalences.of_isIso _), ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hd₁]
  · rw [Category.assoc, ← Category.assoc, Functor.map_comp, hd₂, ← Functor.map_comp,
      ← Category.assoc, pullback.lift_fst, hs₁]
  · rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst, ← Category.assoc, pullback.lift_fst,
      Category.assoc]

end

end

end HigherToposTheory
