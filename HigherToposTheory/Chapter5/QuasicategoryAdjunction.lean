module

public import HigherToposTheory.Chapter2.ArrowBifibrations
public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter1.IntervalEndomorphisms
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# Interval correspondences for adjunctions

[HTT Definition 5.2.2.1, April 2017, printed p. 340](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358)
presents an adjunction by a Cartesian and coCartesian
fibration over the walking arrow. The given source and target quasicategories
are identified by categorical equivalences with the actual endpoint fibers.
The associated functors are presented by cylinders over the walking arrow
as in Definition 5.2.1.1 and its dual.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- An interval correspondence with specified endpoints `C` and `D`. -/
structure IntervalCorrespondence (C D : SSet.{u}) where
  /-- The total simplicial set of the correspondence. -/
  total : SSet.{u}
  /-- The map to the walking arrow. -/
  projection : total ⟶ Δ[1]
  /-- The specified map of the source to the strict zero fiber. -/
  source : C ⟶ correspondenceFiber projection 0
  /-- The specified map of the target to the strict one fiber. -/
  target : D ⟶ correspondenceFiber projection 1
  /-- The source comparison is a categorical equivalence. -/
  sourceEquivalence : SSet.categoricalEquivalences source
  /-- The target comparison is a categorical equivalence. -/
  targetEquivalence : SSet.categoricalEquivalences target

namespace IntervalCorrespondence

noncomputable section

variable {C D : SSet.{u}}

/-- The original source functor into the total space. -/
abbrev sourceInclusion (M : IntervalCorrespondence C D) : C ⟶ M.total :=
  M.source ≫ pullback.fst _ _

/-- The original target functor into the total space. -/
abbrev targetInclusion (M : IntervalCorrespondence C D) : D ⟶ M.total :=
  M.target ≫ pullback.fst _ _

/-- The horizontal face at a fixed endpoint of the walking arrow. -/
abbrev intervalFace (K : SSet.{u}) (i : Fin 2) : K ⟶ K ⊗ (Δ[1] : SSet.{u}) :=
  lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))

/-- The path across the interval at the given vertex of the diagram shape. -/
abbrev intervalEdge {K : SSet.{u}} (x : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[1] :=
  lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))

/-- A natural transformation over the walking arrow, with the prescribed
two endpoint diagrams in the total space. -/
structure Cylinder {K : SSet.{u}} (M : IntervalCorrespondence C D) (left right : K ⟶ M.total) where
  /-- The natural transformation itself. -/
  hom : K ⊗ (Δ[1] : SSet.{u}) ⟶ M.total
  /-- The transformation covers the interval projection. -/
  over : hom ≫ M.projection = snd K Δ[1]
  /-- The zero face is the prescribed source diagram. -/
  atSource : intervalFace K 0 ≫ hom = left
  /-- The one face is the prescribed target diagram. -/
  atTarget : intervalFace K 1 ≫ hom = right

/-- The component of an associated cylinder is over the original forward
edge of the walking arrow. -/
theorem Cylinder.edge_over {K : SSet.{u}} {M : IntervalCorrespondence C D} {left right : K ⟶ M.total}
    (F : M.Cylinder left right) (x : K _⦋0⦌) :
    intervalEdge x ≫ F.hom ≫ M.projection = 𝟙 (Δ[1] : SSet.{u}) := by
  rw [F.over, CartesianMonoidalCategory.lift_snd]

/-- The coCartesian associated functor of the interval correspondence. -/
@[expose]
def IsAssociatedLeft (M : IntervalCorrespondence C D) (f : C ⟶ D) : Prop :=
  ∃ F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion),
    ∀ x : C _⦋0⦌, IsCocartesianEdge M.projection (intervalEdge x ≫ F.hom)

/-- The Cartesian associated functor of the interval correspondence. -/
@[expose]
def IsAssociatedRight (M : IntervalCorrespondence C D) (g : D ⟶ C) : Prop :=
  ∃ G : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion,
    ∀ y : D _⦋0⦌, IsCartesianEdge M.projection (intervalEdge y ≫ G.hom)

-- Kept for `import all` users such as Book PR #742's examples; remove once they use
-- `stdSimplex_one_edge_eq_id_or_const`.
private theorem intervalEdge_eq_id_or_const (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    g = 𝟙 _ ∨ ∃ i : Fin 2, g = SSet.const (stdSimplex.obj₀Equiv.symm i) :=
  stdSimplex_one_edge_eq_id_or_const g

private theorem source_intervalEdge {K : SSet.{u}} (x : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ intervalEdge x =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ≫ intervalFace K 0 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [intervalEdge, intervalFace, Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.comp_id, SSet.comp_const]
  · simp only [intervalEdge, intervalFace, Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.comp_id, SSet.comp_const, stdSimplex.δ_one_eq_const]

/-- CoCartesian lifts of the forward edge at the vertices of the actual
zero fiber suffice for a coCartesian fibration over the walking arrow.
The associated left cylinder supplies these lifts via the zero-fiber
isomorphism provided by HTT Proposition 5.2.1.3(1). -/
theorem isCocartesianFibration_of_associatedLeft (M : IntervalCorrespondence C D)
    [IsIso M.source] [InnerFibration M.projection] {f : C ⟶ D} (hf : M.IsAssociatedLeft f) :
    IsCocartesianFibration M.projection := by
  obtain ⟨F, hF⟩ := hf
  refine (isCocartesianFibration_iff_exists_isCocartesianEdge _).2 ⟨inferInstance, ?_⟩
  intro g x hx
  rcases stdSimplex_one_edge_eq_id_or_const g with rfl | ⟨i, rfl⟩
  · let x₀ : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber M.projection 0 :=
      pullback.lift x (𝟙 _) (by simpa only [Category.id_comp, stdSimplex.δ_one_eq_const,
        Category.comp_id] using hx)
    let y := x₀ ≫ inv M.source
    let c := SSet.yonedaEquiv y
    have hy : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ M.sourceInclusion = x := by
      rw [← SSet.yonedaEquiv_symm_zero]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv y) ≫ M.sourceInclusion = x
      rw [Equiv.symm_apply_apply]
      change (x₀ ≫ inv M.source) ≫ (M.source ≫ pullback.fst _ _) = x
      rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
    refine ⟨intervalEdge c ≫ F.hom, ?_, ?_, hF c⟩
    · rw [← Category.assoc, source_intervalEdge, Category.assoc, F.atSource, hy]
    · rw [Category.assoc, F.edge_over]
  · let v := SSet.yonedaEquiv x
    have hv : SSet.const v = x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    refine ⟨SSet.const v, ?_, ?_, (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const M.projection v)⟩
    · rwa [SSet.comp_const]
    · rw [SSet.const_comp]
      have hx' : x ≫ M.projection = SSet.const (stdSimplex.obj₀Equiv.symm i) := hx.trans (SSet.comp_const _ _)
      have h := congrArg SSet.yonedaEquiv hx'
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
      exact congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Δ[1])) h

end

end IntervalCorrespondence

/-- An adjunction in the sense of HTT Definition 5.2.2.1, using the actual
fibers over the endpoints of the walking arrow. -/
structure QuasicategoryAdjunction (C D : SSet.{u}) extends IntervalCorrespondence C D where
  /-- The specified source is a quasicategory. -/
  sourceQuasicategory : C.Quasicategory
  /-- The specified target is a quasicategory. -/
  targetQuasicategory : D.Quasicategory
  /-- Cartesian lifts for the right adjoint. -/
  cartesian : IsCartesianFibration projection
  /-- CoCartesian lifts for the left adjoint. -/
  cocartesian : IsCocartesianFibration projection

/-- The two functors are adjoint if they are associated to the same
Cartesian and coCartesian interval correspondence. -/
@[expose]
def IsQuasicategoryLeftAdjoint {C D : SSet.{u}} (f : C ⟶ D) (g : D ⟶ C) : Prop :=
  ∃ M : QuasicategoryAdjunction C D,
    M.toIntervalCorrespondence.IsAssociatedLeft f ∧ M.toIntervalCorrespondence.IsAssociatedRight g

end HigherToposTheory
