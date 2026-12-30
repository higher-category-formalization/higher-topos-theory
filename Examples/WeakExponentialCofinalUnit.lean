module

import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricUnitReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all Examples.WeakExponentialExponentMate

/-!
# The symmetric unit on the cofinal chart of the four-element chain

Use minimum and target `1`. On the actual chart, the exponent ranges from
`0` to `3`, and inversion retains the triangle for the original paired unit.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

private abbrev B := nerve (cofinalPoset (twistedArrow C))
private abbrev q := cofinalPosetToSSet (twistedArrow C)
private abbrev Y := q ≫ twistedArrowSource C
private abbrev Z := q ≫ twistedArrowTarget C ≫ chosen.exponential (point 1)

private theorem movingInverse :
    (∃ i j : B _⦋0⦌, Y.app (op ⦋0⦌) i ≠ Y.app (op ⦋0⦌) j) ∧
    ∃ t : B ⟶ twistedArrow C, t ≫ twistedArrowSource C = lift Z Y ≫ mul ∧
      t ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (point 1)) ∧
      ∀ b : B _⦋0⦌, chosen.Transposes (point 1) (Y.app (op ⦋0⦌) b) (Z.app (op ⦋0⦌) b)
        (t.app (op ⦋0⦌) b) ((q ≫ chosen.symmetricUnitInput (point 1)).app (op ⦋0⦌) b) := by
  constructor
  · obtain ⟨i, hi⟩ := cofinalPosetToSSet_surjective_zero (twistedArrow C) (Edge.id (point 0)).edge
    obtain ⟨j, hj⟩ := cofinalPosetToSSet_surjective_zero (twistedArrow C) (Edge.id (point 3)).edge
    refine ⟨i, j, ?_⟩
    simp only [Y, q, NatTrans.comp_app, ConcreteCategory.comp_apply, hi, hj,
      (twistedArrow_endpoints (Edge.id (point 0))).1,
      (twistedArrow_endpoints (Edge.id (point 3))).1]
    exact fun h ↦ (by decide : (0 : A) ≠ 3) (nerveEquiv.symm.injective h)
  · have hm := exists_generalOriginalProductTransposition chosen (𝟙 B) Z Y (point 1)
    rw [Category.id_comp] at hm
    obtain ⟨m⟩ := hm
    exact m.exists_inverseLift_transposes (q ≫ chosen.symmetricUnitInput (point 1))
      (by rw [Category.assoc, chosen.symmetricUnitInput_source])
      (by rw [Category.assoc, chosen.symmetricUnitInput_target, ← Category.assoc])

/-- Both unit triangles hold at each original identity; the end edges at
`0` and `3` have distinct sources, hence are different simplices. -/
private theorem movingEnd :
    ∃ s : Δ[0] ⟶ comparisonEnd (𝟙 C)
        (oppositeExponential (chosen.exponential (point 1)) ≫ chosen.exponential (point 1)),
      MappingEnd.edgeAt s (Edge.id (point 0)).edge ≠
        MappingEnd.edgeAt s (Edge.id (point 3)).edge ∧
      ∀ a : C _⦋0⦌, let w := (chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm a)
        ∃ H : Δ[0] ⊗ coherentIso ⟶ twistedArrow C,
          H ≫ twistedArrowSource C =
            (lift (SSet.const w) (SSet.const a) ▷ coherentIso) ≫ interchange.hom ∧
          H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (point 1)) ∧
          chosen.Transposes (point 1) a w
            (SSet.yonedaEquiv (X := twistedArrow C) (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H))
            (Edge.id w).edge ∧
          chosen.Transposes (point 1) w a
            (SSet.yonedaEquiv (X := twistedArrow C) (lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H))
            (MappingEnd.edgeAt s (Edge.id a).edge) := by
  obtain ⟨s, h⟩ := chosen.exists_symmetricUnitEnd_triangles (point 1) interchange
  refine ⟨s, ?_, h⟩
  have hs (a : C _⦋0⦌) : C.δ 1 (MappingEnd.edgeAt s (Edge.id a).edge) = a := by
    obtain ⟨_, _, _, _, _, _, _, _, e, _, he, _⟩ := h a
    rw [← he, e.src_eq]
  intro he
  have h₀ := hs (point 0)
  rw [he, hs] at h₀
  exact (by decide : (3 : A) ≠ 0) (nerveEquiv.symm.injective h₀)

private abbrev R := chosen.exponential (point 1)
private abbrev L := oppositeExponential R

private theorem unitAtZero_moves
    (e : C.Edge (point 0) (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (point 0)))) :
    e.edge ≠ (Edge.id (point 0)).edge := by
  intro eq
  have h := e.tgt_eq
  rw [eq, (Edge.id (point 0)).tgt_eq] at h
  have h₁ := (exponential_edge_iff 1 (nerveEquiv (opObjEquiv (L.app (op ⦋0⦌) (point 0))))).2
    (min_le_left _ _)
  rw [point_nerveEquiv] at h₁
  change Nonempty (C.Edge (point 1) (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (point 0)))) at h₁
  change point 0 = R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (point 0)) at h
  rw [← h] at h₁
  exact (by decide : ¬ (1 : A) ≤ 0) ((edge_iff 1 0).1 h₁)
/-- Both actual end labels are universal. Testing at `3` distinguishes the
representing objects, and the label at `0` cannot be an identity. -/
private theorem movingEndUnits :
    ∃ (s : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R))
      (e : C.Edge (point 0) (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (point 0))))
      (f : C.Edge (point 3) (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (point 3)))),
      e.edge = MappingEnd.edgeAt s (Edge.id (point 0)).edge ∧ IsPointwiseUnit R e ∧
      f.edge = MappingEnd.edgeAt s (Edge.id (point 3)).edge ∧ IsPointwiseUnit R f ∧
      L.app (op ⦋0⦌) (point 0) ≠ L.app (op ⦋0⦌) (point 3) ∧
      e.edge ≠ (Edge.id (point 0)).edge := by
  obtain ⟨s, hs⟩ := chosen.exists_symmetricUnitEnd_pointwise (point 1) interchange
  obtain ⟨e, he, hu⟩ := hs (point 0)
  obtain ⟨f, hf, hv⟩ := hs (point 3)
  refine ⟨s, e, f, he, hu, hf, hv, ?_, ?_⟩
  · have h := (isPointwiseUnit_iff e).1 hu 3 (by decide)
    change 3 ≤ nerveEquiv (opObjEquiv (L.app (op ⦋0⦌) (point 0))) at h
    intro eq
    rw [eq] at h
    have hy : L.app (op ⦋0⦌) (point 3) = opObjEquiv.symm (point 3) :=
      opObjEquiv.eq_symm_apply.mpr ((point_nerveEquiv _).symm.trans
        (congrArg point (le_antisymm (Fin.le_last _) h)))
    have ht : Nonempty (C.Edge (point 3) (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (point 3)))) := ⟨f⟩
    rw [hy] at ht
    exact (by decide : ¬ min (3 : A) 3 ≤ 1) ((exponential_edge_iff 3 3).1 ht)
  · exact unitAtZero_moves e

open MonoidalClosed

set_option backward.isDefEq.respectTransparency false

-- The actual transformation space is subterminal: after uncurrying,
-- its two prescribed blocks exhaust the vertices of the join.
private theorem transformations_ext {U : SSet.{0}}
    (f g : U ⟶ RightTransformations (𝟙 C) (L ≫ R)) : f = g := by
  let j := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv U
    (diagramVertex (𝟙 C)) (diagramVertex (L ≫ R))
  apply j.injective
  apply Subtype.ext
  apply uncurry_injective
  apply ext_from_vertices
  rintro ⟨a, v⟩
  rcases simplicialJoin_vertex_mem_range U Δ[0] v with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · let i := LeanFormalizations.Quasicategories.simplicialJoinInl U Δ[0]
    change ((C ◁ i ≫ uncurry (j f).val).app _ (a, w)) =
      ((C ◁ i ≫ uncurry (j g).val).app _ (a, w))
    rw [← uncurry_natural_left, ← uncurry_natural_left, (j f).property.1, (j g).property.1]
  · let i := LeanFormalizations.Quasicategories.simplicialJoinInr U Δ[0]
    change ((C ◁ i ≫ uncurry (j f).val).app _ (a, w)) =
      ((C ◁ i ≫ uncurry (j g).val).app _ (a, w))
    rw [← uncurry_natural_left, ← uncurry_natural_left, (j f).property.2, (j g).property.2]

-- Construct the ordinary natural transformation directly from the end
-- labels, without assuming the symmetric adjunction to obtain the inverse.
private theorem transformation_point : Nonempty (RightTransformations (𝟙 C) (L ≫ R) _⦋0⦌) := by
  obtain ⟨s, hs⟩ := chosen.exists_symmetricUnitEnd_pointwise (point 1) interchange
  let G := (nerveFunctor.preimage (X := Cat.of A) (Y := Cat.of A) (L ≫ R)).toFunctor
  have hG : nerveMap G = L ≫ R := nerveFunctor.map_preimage _
  have ha (a : A) : a ⟶ G.obj a := by
    let z := point a
    have e : C.Edge z ((nerveMap G).app (op ⦋0⦌) z) := by
      rw [hG]
      exact (hs z).choose
    have hv : nerveEquiv z = a := Equiv.apply_symm_apply _ _
    exact eqToHom hv.symm ≫ nerve.homEquiv e ≫ eqToHom (congrArg G.obj hv)
  let α : 𝟭 A ⟶ G := { app := ha, naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  have hId : nerveMap (𝟭 A) = 𝟙 C := nerveFunctor.map_id (Cat.of A)
  let η : SSet.Homotopy (𝟙 C) (L ≫ R) := by
    rw [← hId, ← hG]
    exact nerveNatTransHomotopy α
  refine ⟨(rightMappingSpaceVertexEquiv _ _).symm (Edge.mk (SSet.yonedaEquiv (curry η.h)) ?_ ?_)⟩
  all_goals
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whisker_face, Category.assoc, diagramVertex_uncurry]
  · exact congrArg (fst C Δ[0] ≫ ·) η.h₀
  · exact congrArg (fst C Δ[0] ≫ ·) η.h₁

private theorem movingEndInverse :
    HasSimplicialHomotopyInverse (rightTransformationsToEnd (𝟙 C) (L ≫ R)) := by
  obtain ⟨p⟩ := transformation_point
  let r : comparisonEnd (𝟙 C) (L ≫ R) ⟶ RightTransformations (𝟙 C) (L ≫ R) := SSet.const p
  refine @hasSimplicialHomotopyInverse_of_isIso _ _ _ ?_
  refine ⟨⟨r, transformations_ext _ _, ?_⟩⟩
  apply LeanFormalizations.Quasicategories.sectionSpace_hom_ext
  have := mono_twistedArrowProjection_nerve A
  apply (cancel_mono (twistedArrowProjection C)).1
  exact (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv _ _ _ _).property.trans
    (LeanFormalizations.Quasicategories.sectionSpaceHomEquiv _ _ _ _).property.symm

/-- The global unit, not merely its end representative, moves. Both endpoints
satisfy the original counit and swapped-unit triangles. -/
private theorem movingReadback :
    IsQuasicategoryLeftAdjoint L R ∧
    ∃ η : AdjunctionUnitTransformation L R, η.IsUnit ∧
      (η.component (point 0)).edge ≠ (Edge.id (point 0)).edge ∧
      (η.component (point 0)).edge ≠ (η.component (point 3)).edge ∧
      chosen.SymmetricUnitTriangles (point 1) interchange (point 0) (η.component (point 0)).edge ∧
      chosen.SymmetricUnitTriangles (point 1) interchange (point 3) (η.component (point 3)).edge := by
  obtain ⟨η, hu, ht⟩ := chosen.exists_symmetricUnit_of_end_surjective (point 1) interchange
    (exists_rightTransformation_of_end_inverse movingEndInverse)
  refine ⟨chosen.symmetricAdjunction_of_end_inverse (point 1) interchange movingEndInverse,
    η, hu, unitAtZero_moves _, ?_, ht _, ht _⟩
  intro h
  have eq := (η.component (point 0)).src_eq
  rw [h, (η.component (point 3)).src_eq] at eq
  exact (by decide : (3 : A) ≠ 0) (nerveEquiv.symm.injective eq)

end

end WeakExponentialExponentMateExamples
