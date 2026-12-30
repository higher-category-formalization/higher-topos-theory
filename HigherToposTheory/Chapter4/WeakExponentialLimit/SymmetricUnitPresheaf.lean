module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.StraightenedEndCylinder
public import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers

/-!
# Lifting the straightened symmetric unit

Straighten the descended symmetric end point, not an arbitrary component of
an end. Read the two transpose triangles on the actual unstraightened slice
map. For a proposed transformation it suffices to compare the restrictions
at identities in the strict twisted-arrow fibers; a single presheaf cylinder
supplies these comparisons simultaneously.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SimplicialPresheaf.ParameterizedTransformation

variable {K C : SSet.{u}}

namespace EndStraightening

variable {Z E : K ⟶ C} (d : EndStraightening Z E)
  (b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0])

/-- Evaluate the unstraightened transformation at the original identity arrow,
projecting out of the actual pullback over `K × Kᵒᵖ`. -/
def identityLabel (a : K _⦋0⦌) : C _⦋1⦌ :=
  ((d.readFamily b).val ≫ pullback.fst (twistedArrowProjection C) (endBaseMap Z E)).app
    (op ⦋0⦌) ((Edge.id a).edge, stdSimplex.obj₀Equiv.symm 0)

theorem identityLabel_eq (a : K _⦋0⦌) :
    d.identityLabel b a = MappingEnd.edgeAt (mappingHomEquiv b ≫ d.toEnd) (Edge.id a).edge := by
  rw [identityLabel, ← d.toEnd_family, endFamilyEquiv_edgeAt]

end EndStraightening

/-- Uncurry the actual diagram edge represented by `p`, with no replacement
of either of the two functors. -/
def unitOfRightTransformation {D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (p : Δ[0] ⟶ RightTransformations (𝟙 C) (L ≫ R)) : AdjunctionUnitTransformation L R :=
  homotopyOfDiagramEdge (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv p))

theorem unitOfRightTransformation_component {D : SSet.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (p : Δ[0] ⟶ RightTransformations (𝟙 C) (L ≫ R)) (a : C _⦋0⦌) :
    ((unitOfRightTransformation p).component a).edge =
      MappingEnd.edgeAt (p ≫ rightTransformationsToEnd (𝟙 C) (L ≫ R)) (Edge.id a).edge :=
  unit_component p a

namespace ProductAdjointFamily

variable [C.Quasicategory] {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
  (x : C _⦋0⦌) (c : CartesianProductInterchange mul)

/-- The two triangles are invariant under a path at just this identity.
No naturality of the paths in `a` is required. -/
theorem symmetricUnitTriangles_of_identity_path {E : C ⟶ C}
    {s t : Δ[0] ⟶ comparisonEnd (𝟙 C) E} (a : C _⦋0⦌)
    (h : SSet.Homotopy (s ≫ comparisonEndIdentityFiber (𝟙 C) E a)
      (t ≫ comparisonEndIdentityFiber (𝟙 C) E a))
    (ht : F.SymmetricUnitTriangles x c a (MappingEnd.edgeAt t (Edge.id a).edge)) :
    F.SymmetricUnitTriangles x c a (MappingEnd.edgeAt s (Edge.id a).edge) := by
  let y := E.app (op ⦋0⦌) a
  let i := twistedArrowFiberInclusion a y
  have hi := TwistedArrowCenteredBoundary.endpoints a y
  let edge (v : Δ[0] ⟶ twistedArrowFiber a y) := edgeOfTwistedPoint (v ≫ i) a y
    (by rw [Category.assoc, hi.1, SSet.comp_const])
    (by rw [Category.assoc, hi.2, SSet.comp_const])
  let r := comparisonEndIdentityFiber (𝟙 C) E a
  have he (u : Δ[0] ⟶ comparisonEnd (𝟙 C) E) :
      (edge (u ≫ r)).edge = MappingEnd.edgeAt u (Edge.id a).edge := by
    change SSet.yonedaEquiv ((u ≫ r) ≫ i) = _
    rw [SSet.yonedaEquiv_comp]
    exact comparisonEndIdentityFiber_edge (𝟙 C) E a u
  obtain ⟨v⟩ := twistedPointCylinder_compStruct (h.h ≫ i) (Edge.id a)
    (edge (t ≫ r)) (edge (s ≫ r))
    (by rw [Category.assoc, hi.1, SSet.comp_const, ← const_yonedaEquiv_edge,
          Equiv.symm_apply_apply, SSet.comp_const])
    (by rw [Category.assoc, hi.2, SSet.comp_const])
    (by rw [← Category.assoc, h.h₁]; exact point_as_const _)
    (by rw [← Category.assoc, h.h₀]; exact point_as_const _)
  rw [← he] at ht ⊢
  exact F.transport_triangles x c v ht

local notation "R" => F.exponential x
local notation "L" => oppositeExponential (F.exponential x)
local notation "E" => (L ≫ R)

variable (d : EndStraightening (𝟙 C) (oppositeExponential (F.exponential x) ≫ F.exponential x))

/-- The descended end admits a presheaf representative with both original
transpose triangles on its literal slice labels. The cylinder to the descended
family is over the two fixed base diagrams. -/
theorem exists_symmetricUnitPresheaf :
    ∃ (s : Δ[0] ⟶ comparisonEnd (𝟙 C) E)
      (b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0])
      (H : SliceParameterizedMap (endSourceFibration C) (endTargetFibration (𝟙 C) E)
        (Δ[0] ⊗ Δ[1])),
      H.reparameterize SSet.ι₀ = d.readFamily b ∧
      H.reparameterize SSet.ι₁ = endFamilyEquiv (𝟙 C) E _ s ∧
      (∀ a, F.SymmetricUnitTriangles x c a (MappingEnd.edgeAt s (Edge.id a).edge)) ∧
      ∀ a, F.SymmetricUnitTriangles x c a (d.identityLabel b a) := by
  obtain ⟨s, hs⟩ := F.exists_symmetricUnitEnd_triangles x c
  obtain ⟨r, _, ⟨h⟩⟩ := d.toEnd_inverse
  let b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0] :=
    mappingHomEquiv.symm (s ≫ r)
  have hb : Nonempty (SSet.Homotopy (mappingHomEquiv b ≫ d.toEnd) s) := by
    dsimp only [b]
    rw [Equiv.apply_symm_apply, Category.assoc s r d.toEnd]
    simpa only [Category.comp_id] using KanHomotopyCategory.homotopy_precomp s h
  obtain ⟨H, h₀, h₁⟩ := (d.toEnd_homotopy_iff b s).1 hb
  refine ⟨s, b, H, h₀, h₁, hs, fun a ↦ ?_⟩
  rw [d.identityLabel_eq]
  obtain ⟨k⟩ := KanHomotopyCategory.homotopy_postcomp hb.some
    (comparisonEndIdentityFiber (𝟙 C) E a)
  exact F.symmetricUnitTriangles_of_identity_path x c a k (hs a)

variable (b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0])
  (hb : ∀ a, F.SymmetricUnitTriangles x c a (d.identityLabel b a))
  (p : Δ[0] ⟶ RightTransformations (𝟙 C) (oppositeExponential (F.exponential x) ≫ F.exponential x))

include hb in
/-- A single transformation giving the right components in the strict
identity fibers suffices. The resulting unit is the transformation `p`
itself, not a new choice of left adjoint. -/
theorem symmetricUnit_of_identity_paths
    (paths : ∀ a : C _⦋0⦌, Nonempty (SSet.Homotopy
      ((p ≫ rightTransformationsToEnd (𝟙 C) E) ≫ comparisonEndIdentityFiber (𝟙 C) E a)
      ((mappingHomEquiv b ≫ d.toEnd) ≫ comparisonEndIdentityFiber (𝟙 C) E a))) :
    let η := unitOfRightTransformation p
    η.IsUnit ∧ ∀ a, F.SymmetricUnitTriangles x c a (η.component a).edge := by
  intro η
  have ht (a : C _⦋0⦌) : F.SymmetricUnitTriangles x c a (η.component a).edge := by
    dsimp only [η]
    rw [unitOfRightTransformation_component]
    apply F.symmetricUnitTriangles_of_identity_path x c a (paths a).some
    rw [← d.identityLabel_eq]
    exact hb a
  refine ⟨fun a ↦ ?_, ht⟩
  obtain ⟨e, he, hu⟩ := F.pointwise_of_symmetricUnitTriangles x c a _ (ht a)
  have eq : e = η.component a := Edge.ext he
  subst e
  exact hu

include hb in
/-- Lift a presheaf representative of the symmetric unit. Only one
cylinder is needed, with first face the straightened comparison restricted
along the given `p` and last face the specified representative `b`. -/
theorem symmetricUnit_of_presheaf_cylinder
    (A : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
      (RightTransformations (𝟙 C) E))
    (hA : Nonempty (SSet.Homotopy (mappingHomEquiv A ≫ d.toEnd)
      (rightTransformationsToEnd (𝟙 C) E)))
    (h : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf (Δ[0] ⊗ Δ[1]))
    (h₀ : h.reparameterize SSet.ι₀ = A.reparameterize p)
    (h₁ : h.reparameterize SSet.ι₁ = b) :
    let η := unitOfRightTransformation p
    IsQuasicategoryLeftAdjoint L R ∧ η.IsUnit ∧
      ∀ a, F.SymmetricUnitTriangles x c a (η.component a).edge := by
  obtain ⟨H⟩ := (d.hits_iff_presheaf_cylinder A hA p b).2 ⟨h, h₀, h₁⟩
  have hu := F.symmetricUnit_of_identity_paths x c d b hb p fun a ↦
    KanHomotopyCategory.homotopy_postcomp H (comparisonEndIdentityFiber (𝟙 C) E a)
  let : C.op.Quasicategory := quasicategory_op
  exact ⟨(isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).2
    ⟨unitOfRightTransformation p, hu.1⟩, hu⟩

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
