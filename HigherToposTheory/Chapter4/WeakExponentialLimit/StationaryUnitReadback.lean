module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonEquivalence
public import HigherToposTheory.Chapter4.WeakExponentialLimit.OneSkeletonUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.OneSkeletonUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction

/-!
# Stationary readback of the unit

Compare the strict fibers of restriction before passing to path components.
This permits a choice of a global transformation with the prescribed edges
at all objects, without assuming a relative normalization theorem.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

variable {A K C : SSet.{u}} [C.Quasicategory] {Z E : K ⟶ C}

/-- The comparison is an equivalence even over a specified transformation on
an arbitrary subcomplex. Both restrictions are Kan fibrations, so their
strict fibers compute the required homotopy fibers. -/
theorem relativeEndComparison (i : A ⟶ K) [Mono i]
    (t : Δ[0] ⟶ RightTransformations (i ≫ Z) (i ≫ E)) :
    HasSimplicialHomotopyInverse (pullback.map (rightTransformationsRestrict i Z E) t
      (comparisonEndRestrict i Z E) (t ≫ rightTransformationsToEnd _ _)
      (rightTransformationsToEnd Z E) (𝟙 _) (rightTransformationsToEnd _ _)
      (rightTransformationsRestrict_comp_rightTransformationsToEnd i Z E)
      (Category.id_comp _).symm) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hf := fibration_rightTransformationsRestrictTo i (rfl : i ≫ Z = _) (rfl : i ≫ E = _)
  have hg := fibration_comparisonEndRestrictTo i (rfl : i ≫ Z = _) (rfl : i ≫ E = _)
  rw [rightTransformationsRestrictTo_rfl] at hf
  rw [comparisonEndRestrictTo_rfl] at hg
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans _ _ _ (Category.id_comp _)
    (rightTransformationsRestrict_comp_rightTransformationsToEnd i Z E).symm
    (hasSimplicialHomotopyInverse_of_isIso _)
    (hasSimplicialHomotopyInverse_rightTransformationsToEnd _ _)
    (hasSimplicialHomotopyInverse_rightTransformationsToEnd _ _)

/-- Lift a point of the end, keeping its entire restriction stationary. -/
theorem exists_relativeEndPath (i : A ⟶ K) [Mono i]
    (t : Δ[0] ⟶ RightTransformations (i ≫ Z) (i ≫ E))
    (s : Δ[0] ⟶ comparisonEnd Z E)
    (h : s ≫ comparisonEndRestrict i Z E = t ≫ rightTransformationsToEnd _ _) :
    ∃ (p : Δ[0] ⟶ RightTransformations Z E) (q : Δ[1] ⟶ comparisonEnd Z E),
      p ≫ rightTransformationsRestrict i Z E = t ∧
      stdSimplex.δ 1 ≫ q = p ≫ rightTransformationsToEnd _ _ ∧ stdSimplex.δ 0 ≫ q = s ∧
      q ≫ comparisonEndRestrict i Z E = stdSimplex.isTerminalObj₀.from _ ≫
        t ≫ rightTransformationsToEnd _ _ := by
  let a := rightTransformationsRestrict i Z E
  let b := comparisonEndRestrict i Z E
  let v := t ≫ rightTransformationsToEnd _ _
  let y : Δ[0] ⟶ pullback b v := pullback.lift s (𝟙 _) (h.trans (Category.id_comp _).symm)
  obtain ⟨r, _, ⟨H⟩⟩ := relativeEndComparison i t
  let k := pointInterval ≫ y ▷ Δ[1] ≫ H.h
  refine ⟨y ≫ r ≫ pullback.fst a t, k ≫ pullback.fst b v, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc r, ← Category.assoc]
    rw [stdSimplex.isTerminalObj₀.hom_ext (y ≫ r ≫ pullback.snd a t) (𝟙 _), Category.id_comp]
  · simp only [k, ← Category.assoc, pointInterval_face₀]
    simp only [Category.assoc, SSet.ι₀_comp_assoc, H.h₀, pullback.map, pullback.lift_fst, a, b, v]
  · simp only [k, ← Category.assoc, pointInterval_face₁]
    simp only [Category.assoc, SSet.ι₁_comp_assoc, H.h₁, Category.id_comp, y, b, v,
      pullback.lift_fst]
  · change (k ≫ pullback.fst b v) ≫ b = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Read a section back as a cylinder, fixing a subcomplex where the
section already satisfies the cut equations. The homotopy is over the
original pair of diagrams and is stationary on the whole subcomplex. -/
theorem exists_stationary_readback (i : A ⟶ K) [Mono i]
    (s : twistedArrow K ⟶ twistedArrow C)
    (hz : s ≫ twistedArrowSource C = twistedArrowSource K ≫ Z)
    (he : s ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E)
    (hi : CutNormalized (twistedArrowMap i ≫ s)) :
    ∃ (q : SSet.Homotopy Z E) (H : twistedArrow K ⊗ Δ[1] ⟶ twistedArrow C),
      IsCutNormalization s H ∧ twistedCylinder q.h = ι₀ ≫ H ∧
      twistedArrowMap i ▷ Δ[1] ≫ H = fst _ _ ≫ twistedArrowMap i ≫ s := by
  have hZ : (twistedArrowMap i ≫ s) ≫ twistedArrowSource C = twistedArrowSource A ≫ i ≫ Z := by
    rw [Category.assoc, hz, ← Category.assoc, twistedArrowMap_source, Category.assoc]
  have hE : (twistedArrowMap i ≫ s) ≫ twistedArrowTarget C =
      twistedArrowTarget A ≫ opFunctor.map (i ≫ E) := by
    rw [Category.assoc, he, ← Category.assoc, twistedArrowMap_target, Category.assoc,
      Functor.map_comp]
  obtain ⟨t, ht, _⟩ := (existsUnique_comparisonPreimage_iff_cutCompatible hZ hE).mpr
    (cutCompatible_iff_cutNormalized.mpr hi)
  have h : mappingEndPoint s hz he ≫ comparisonEndRestrict i Z E =
      t ≫ rightTransformationsToEnd _ _ := by
    rw [ht]
    apply sectionSpace_hom_ext
    rw [comparisonEndRestrict_val, mappingEndPoint, mappingEndPoint,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, whiskerRight_fst_assoc]
  obtain ⟨p, k, _, h₀, h₁, hr⟩ := exists_relativeEndPath i t _ h
  let q : SSet.Homotopy Z E := homotopyOfDiagramEdge
    (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv p))
  let H := (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[1] k).val
  have hq : twistedCylinder q.h = ι₀ ≫ H := by
    apply cancel_fst_point
    rw [← Category.assoc, ← bottomWhisker]
    dsimp only [H]
    rw [← sectionSpaceHomEquiv_comp_parameter, h₀, rightTransformationsToEnd_cylinder_family]
    rfl
  refine ⟨q, H, ⟨?_, ?_, ?_⟩, hq, ?_⟩
  · apply cancel_fst_point
    rw [← Category.assoc, ← topWhisker]
    dsimp only [H]
    rw [← sectionSpaceHomEquiv_comp_parameter, h₁, mappingEndPoint, Equiv.apply_symm_apply]
  · refine (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[1] k).property.trans ?_
    congr 1
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, twistedArrowProjection_fst, hz]
    · rw [prod.lift_snd, Category.assoc, twistedArrowProjection_snd, he]
  · rw [← hq]
    exact cutCompatible_iff_cutNormalized.mp (cutCompatible_twistedCylinder _)
  · dsimp only [H]
    rw [← comparisonEndRestrict_val, hr, ht, sectionSpaceHomEquiv_comp_parameter,
      mappingEndPoint, Equiv.apply_symm_apply, whiskerLeft_fst_assoc]

/-- A pointwise universal end gives a unit for the *specified* functors.
In particular, the vertical edges are the given labels, not replacements
within their homotopy classes. -/
theorem exists_stationary_unit {D : SSet.{u}} (L : C ⟶ D) (R : D ⟶ C)
    (t : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R))
    (hu : ∀ a : C _⦋0⦌, ∃ e : Edge a ((L ≫ R).app (op ⦋0⦌) a),
      e.edge = MappingEnd.edgeAt t (Edge.id a).edge ∧
      IsPointwiseUnit R (y := L.app (op ⦋0⦌) a) e) :
    ∃ η : AdjunctionUnitTransformation L R, η.IsUnit ∧
      (∀ a, (η.component a).edge = MappingEnd.edgeAt t (Edge.id a).edge) ∧
      ∃ (s : twistedArrow C ⟶ twistedArrow C)
        (hz : s ≫ twistedArrowSource C = twistedArrowSource C ≫ 𝟙 C)
        (he : s ≫ twistedArrowTarget C = twistedArrowTarget C ≫ opFunctor.map (L ≫ R)),
        mappingEndPoint s hz he = t ∧ ∃ H, IsCutNormalization s H ∧
          twistedCylinder η.h = ι₀ ≫ H ∧
          twistedArrowMap (C.skeleton 1).ι ▷ Δ[1] ≫ H =
            fst _ _ ≫ twistedArrowMap (C.skeleton 1).ι ≫ s := by
  obtain ⟨s, hz, he, rfl⟩ := pointLift t
  obtain ⟨η, H, hH, hη, hr⟩ := exists_stationary_readback (C.skeleton 1).ι s hz he
    (normalizedVertices s)
  have h (a : C _⦋0⦌) : (AdjunctionUnitTransformation.component (f := L) (g := R) η a).edge =
      MappingEnd.edgeAt (mappingEndPoint s hz he) (Edge.id a).edge := by
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (AdjunctionUnitTransformation.component _ _).edge,
      AdjunctionUnitTransformation.component_yoneda, ← twistedCylinder_identity, hη,
      mappingEndPoint_edgeAt]
    let b : (C.skeleton 1 : SSet.{u}) _⦋0⦌ := ⟨a, C.mem_skeleton a⟩
    exact congrArg (fun f ↦ f.app (op ⦋0⦌) ((Edge.id b).edge, stdSimplex.obj₀Equiv.symm 0)) hr
  refine ⟨η, ?_, h, s, hz, he, rfl, H, hH, hη, hr⟩
  intro a
  obtain ⟨e, he', hu'⟩ := hu a
  have eq : e = AdjunctionUnitTransformation.component (f := L) (g := R) η a :=
    Edge.ext (he'.trans (h a).symm)
  subst e
  exact hu'

end HigherToposTheory.WeakExponentialLimit
