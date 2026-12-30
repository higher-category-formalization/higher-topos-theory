module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter7.CompactArrowCommaYoneda
import HigherToposTheory.Chapter7.CompactArrowCommaSegalRepresentation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-! The walking-arrow test retains a nonidentity arrow in the degree-one core. A separate
moving spaces test checks the same construction on the original compact comma base. -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

/-- The actual degree-one family restricts to the original compact comma at both endpoints,
over the original moving empty-to-point base. -/
theorem moving_compact_comma_degree_one :
    let D := compactArrowCommaDegrees isInfinityTopos_spaces F
    let p := compactArrowPointCommaBase Y F
    ∃ (e : Δ[1] ⟶ compactArrowPointComma Y F) (φ : Over.mk baseChange ⟶ D.obj (op ⦋1⦌)),
      IsCartesianEdge p e ∧ stdSimplex.δ (0 : Fin 2) ≫ e = y ∧
      (∀ k : (Δ[1] : SSet.{1}) _⦋0⦌,
        φ.left ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[1])).ι ≫
          relativeDiagramForgetBase p Δ[1] ≫ evalAtVertex k (compactArrowPointComma Y F) = e) ∧
      ∀ j : Fin 2,
        ((φ ≫ D.map (SimplexCategory.δ j).op ≫
          (compactArrowCommaDegreeZeroIso isInfinityTopos_spaces F).hom).left ≫
          compactArrowCommaCoreBase F = baseChange) := by
  dsimp only
  let D := compactArrowCommaDegrees isInfinityTopos_spaces F
  let p := compactArrowPointCommaBase Y F
  let hp := isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F
  obtain ⟨e, ht, hb, he, -⟩ := moving_cartesian_transport
  let f : Δ[1] ⟶ leftFibrationCotensor p (Δ[1] : SSet.{1}) :=
    pullback.lift (MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{1}) _ ≫ e))
      baseChange (by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
          Category.assoc, hb, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          CartesianMonoidalCategory.whiskerLeft_snd])
  have hf0 : f ≫ relativeDiagramForgetBase p (Δ[1] : SSet.{1}) =
      MonoidalClosed.curry (CartesianMonoidalCategory.snd (Δ[1] : SSet.{1}) _ ≫ e) :=
    pullback.lift_fst _ _ _
  have hValues (k : (Δ[1] : SSet.{1}) _⦋0⦌) :
      f ≫ relativeDiagramForgetBase p Δ[1] ≫ evalAtVertex k _ = e := by
    rw [← Category.assoc, hf0, comp_evalAtVertex, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  have hf : IsCartesianEdge (leftFibrationCotensorProjection p (Δ[1] : SSet.{1})) f := by
    apply (isCartesianEdge_relativeDiagrams_iff hp _ _).2
    intro k
    rwa [hValues k]
  have hRange : Subcomplex.range f ≤
      cartesianEdgeSubcomplex (leftFibrationCotensorProjection p (Δ[1] : SSet.{1})) :=
    range_le_cartesianEdgeSubcomplex f (fun a ↦ by
      rcases stdSimplex_one_edge_cases a with h | rfl
      · exact (isCartesianFibration_relativeDiagrams hp _).isCartesianEdge_comp_of_apply_eq a h f
      · rwa [Category.id_comp])
  let fCore := Subcomplex.lift f hRange
  have hCore : fCore ≫ (cartesianEdgeSubcomplex
      (leftFibrationCotensorProjection p (Δ[1] : SSet.{1}))).ι = f :=
    Subcomplex.lift_ι _ _
  let ψ : Over.mk baseChange ⟶ Over.mk (relativeDiagramCoreBase p (Δ[1] : SSet.{1})) :=
    Over.homMk fCore (by
      change fCore ≫ (cartesianEdgeSubcomplex
        (leftFibrationCotensorProjection p (Δ[1] : SSet.{1}))).ι ≫
          leftFibrationCotensorProjection p (Δ[1] : SSet.{1}) = _
      rw [← Category.assoc, hCore]
      exact pullback.lift_snd _ _ _)
  let φ : Over.mk baseChange ⟶ D.obj (op ⦋1⦌) := ψ
  refine ⟨e, φ, he, ht, ?_, fun j ↦
    Over.w (φ ≫ D.map (SimplexCategory.δ j).op ≫
      (compactArrowCommaDegreeZeroIso isInfinityTopos_spaces F).hom)⟩
  intro k
  change fCore ≫ (cartesianEdgeSubcomplex
    (leftFibrationCotensorProjection p (Δ[1] : SSet.{1}))).ι ≫
      relativeDiagramForgetBase p Δ[1] ≫ evalAtVertex k _ = e
  rw [← Category.assoc, hCore]
  exact hValues k

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at either endpoint of the moving degree-one section recovers its
original Cartesian edge over the parameter. -/
theorem moving_compact_comma_degree_one_endpoints :
    let D := compactArrowCommaDegrees isInfinityTopos_spaces F
    let p := compactArrowPointCommaBase Y F
    ∃ (e : Δ[1] ⟶ compactArrowPointComma Y F) (φ : Over.mk baseChange ⟶ D.obj (op ⦋1⦌)),
      IsCartesianEdge p e ∧ stdSimplex.δ (0 : Fin 2) ≫ e = y ∧
      ∀ j : Fin 2,
        (φ ≫ D.map (SimplexCategory.δ j).op ≫
          (compactArrowCommaDegreeZeroIso isInfinityTopos_spaces F).hom).left ≫
          (cartesianEdgeSubcomplex p).ι = e := by
  dsimp only
  let p := compactArrowPointCommaBase Y F
  let hp := isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F
  obtain ⟨e, φ, hCart, hTarget, hValues, _⟩ := moving_compact_comma_degree_one
  refine ⟨e, φ, hCart, hTarget, fun j ↦ ?_⟩
  let a := stdSimplex.map (SimplexCategory.δ j)
  change (φ.left ≫ relativeDiagramCoreRestrict hp a ≫
    (compactArrowCommaDegreeZeroIso isInfinityTopos_spaces F).hom.left) ≫
      (cartesianEdgeSubcomplex p).ι = e
  rw [Category.assoc, Category.assoc, compactArrowCommaDegreeZeroIso_eq,
    relativeDiagramCorePointIso_hom_ι, relativeDiagramCoreRestrict_ι_assoc,
    leftFibrationCotensorMap_relativeDiagramForgetBase_assoc, SliceClassification.pre_evaluation]
  exact hValues _

/-- Sections of the actual two-edge spine over the moving empty-to-point probe
are glued from the two edge sections along their shared endpoint. -/
theorem moving_compact_comma_spine_sections :
    let D := relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase
      isInfinityTopos_spaces F) ⋙ sectionSpaceInSlice baseChange
    IsPullback (D.map (necklaceHead 1 [1]).op) (D.map (necklaceTail 1 [1]).op)
      (D.map (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : Δ[0] ⟶ Δ[1]).op)
      (D.map (SSet.const (necklaceSubcomplexSrc [1]) :
        Δ[0] ⟶ (necklaceSubcomplex [1] : SSet.{1})).op) :=
  isPullback_compactArrowCommaSpineSections isInfinityTopos_spaces F 1 baseChange

set_option backward.isDefEq.respectTransparency false in
/-- For the moving empty-to-point probe, the degree-two Segal equivalence lands in
the glued section space, with projections given by the two original edge restrictions. -/
theorem moving_compact_comma_segal_gluing :
    let S := sectionSpaceInSlice baseChange
    let D := relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase
      isInfinityTopos_spaces F) ⋙ S
    let f := D.map (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : Δ[0] ⟶ Δ[1]).op
    let g := D.map (SSet.const (necklaceSubcomplexSrc [1]) :
      Δ[0] ⟶ (necklaceSubcomplex [1] : SSet.{1})).op
    let a := (necklaceSubcomplex.{1} [1, 1]).ι
    let e := compactCommaSpine_eq_necklaceSubcomplex.{1} 2
    let s : D.obj (op (Δ[2] : SSet.{1})) ⟶ D.obj (op (compactCommaSpine 2 : SSet.{1})) :=
      S.map (compactArrowCommaSegalRestriction isInfinityTopos_spaces F 2)
    ∃ i : D.obj (op (necklaceSubcomplex [1, 1] : SSet.{1})) ≅ pullback f g,
      HasSimplicialHomotopyInverse s ∧
      (s ≫ D.map (eqToHom e.symm).op ≫ i.hom) ≫ pullback.fst f g =
        D.map (necklaceHead 1 [1] ≫ a).op ∧
      (s ≫ D.map (eqToHom e.symm).op ≫ i.hom) ≫ pullback.snd f g =
        D.map (necklaceTail 1 [1] ≫ a).op := by
  dsimp only
  let S := sectionSpaceInSlice baseChange
  let D := relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase
    isInfinityTopos_spaces F) ⋙ S
  let e := compactCommaSpine_eq_necklaceSubcomplex.{1} 2
  let s : D.obj (op (Δ[2] : SSet.{1})) ⟶ D.obj (op (compactCommaSpine 2 : SSet.{1})) :=
    S.map (compactArrowCommaSegalRestriction isInfinityTopos_spaces F 2)
  have hs : s ≫ D.map (eqToHom e.symm).op = D.map (necklaceSubcomplex.{1} [1, 1]).ι.op := by
    have hι' : eqToHom e.symm ≫ (compactCommaSpine.{1} 2).ι =
        (necklaceSubcomplex [1, 1]).ι ≫ 𝟙 (Δ[2] : SSet.{1}) :=
      compactCommaSpine_necklaceSubcomplex_ι 2
    have hι : eqToHom e.symm ≫ (compactCommaSpine.{1} 2).ι =
        (necklaceSubcomplex.{1} [1, 1]).ι :=
      hι'.trans (Category.comp_id _)
    change S.map (compactArrowCommaSegalRestriction isInfinityTopos_spaces F 2) ≫ _ = _
    rw [compactArrowCommaSegalRestriction_eq]
    change D.map (compactCommaSpine.{1} 2).ι.op ≫ _ = _
    rw [← D.map_comp, ← op_comp, hι]
  have h := moving_compact_comma_spine_sections
  refine ⟨h.isoPullback, (rightFibrationSectionEquivalence_compactArrowCommaSegalRestriction
    isInfinityTopos_spaces F 2 (Over.mk baseChange)).2.2, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, h.isoPullback_hom_fst, ← Category.assoc, hs,
      ← D.map_comp, ← op_comp]
  · rw [Category.assoc, Category.assoc, h.isoPullback_hom_snd, ← Category.assoc, hs,
      ← D.map_comp, ← op_comp]

/-- The actual degree-two compact comma over spaces uses the same represented
degree-zero and degree-one input as the rest of the simplex degrees. Its probe
comparison is the strict gluing over the original empty-to-point edge. -/
theorem moving_compact_comma_degree_two_representation
    (h₀ : HasPrintedYonedaRepresentative ((compactArrowCommaDegrees isInfinityTopos_spaces F ⋙
      overOpFunctor Y).obj (op ⦋0⦌)))
    (h₁ : HasPrintedYonedaRepresentative ((compactArrowCommaDegrees isInfinityTopos_spaces F ⋙
      overOpFunctor Y).obj (op ⦋1⦌))) :
    let D := relativeDiagramCores (isCartesianFibration_compactArrowPointCommaBase
      isInfinityTopos_spaces F) ⋙ sectionSpaceInSlice baseChange
    HasPrintedYonedaRepresentative ((compactArrowCommaDegrees isInfinityTopos_spaces F ⋙
      overOpFunctor Y).obj (op ⦋2⦌)) ∧
      IsPullback (D.map (necklaceHead 1 [1]).op) (D.map (necklaceTail 1 [1]).op)
        (D.map (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : Δ[0] ⟶ Δ[1]).op)
        (D.map (SSet.const (necklaceSubcomplexSrc [1]) :
          Δ[0] ⟶ (necklaceSubcomplex [1] : SSet.{1})).op) :=
  ⟨hasPrintedYonedaRepresentative_compactArrowCommaDegrees isInfinityTopos_spaces F h₀ h₁ 2,
    moving_compact_comma_spine_sections⟩

/-- The represented degree-zero family admits the restriction of a moving
degree-one section along either original endpoint. -/
theorem moving_compact_comma_degree_zero_representation :
    let D := compactArrowCommaDegrees isInfinityTopos_spaces F
    HasPrintedYonedaRepresentative ((D ⋙ overOpFunctor Y).obj (op ⦋0⦌)) ∧
      ∃ φ : Over.mk baseChange ⟶ D.obj (op ⦋1⦌), ∀ j : Fin 2,
        (φ ≫ D.map (SimplexCategory.δ j).op ≫
          (compactArrowCommaDegreeZeroIso isInfinityTopos_spaces F).hom).left ≫
          compactArrowCommaCoreBase F = baseChange := by
  obtain ⟨_, φ, _, _, _, hEndpoints⟩ := moving_compact_comma_degree_one
  exact ⟨hasPrintedYonedaRepresentative_compactArrowCommaDegreeZero isInfinityTopos_spaces F,
    φ, hEndpoints⟩

/-- The walking arrow, which is genuinely noninvertible, still appears as a
degree-one point after keeping only equivalences between the arrows. -/
theorem walking_arrow_in_relative_degree_one :
    let E := (Δ[1] : SSet.{0})
    let B := (Δ[0] : SSet.{0})
    let p := stdSimplex.isTerminalObj₀.from E
    let b := 𝟙 B
    let hp := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint E
    ¬ IsCartesianEdge p (𝟙 E) ∧
      ∃ x : Δ[0] ⟶ pullback (relativeDiagramCoreBase p E) b,
        let e := relativeDiagramCoreFiberIso hp E b
        let q := pullback p b
        x ≫ e.hom ≫ (equivalenceCore ((ihom E).obj q)).ι ≫
            (ihom E).map (pullback.fst p b) = functionSpaceDiagramPoint (𝟙 E) := by
  dsimp only
  let E := (Δ[1] : SSet.{0})
  let B := (Δ[0] : SSet.{0})
  let p := stdSimplex.isTerminalObj₀.from E
  let b := 𝟙 B
  let hp := HigherToposTheory.MarkedSSet.isCartesianFibration_toPoint E
  let q := pullback p b
  let t : E ⟶ q := pullback.lift (𝟙 E) p (by simp [b])
  let z := functionSpaceDiagramPoint t
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let k := equivalenceCoreLiftEquiv (Δ[0] : SSet.{0}) ((ihom E).obj q)
  let e := relativeDiagramCoreFiberIso hp E b
  refine ⟨HigherToposTheory.MarkedSSet.not_isCartesianEdge_toPoint, k.symm z ≫ e.inv, ?_⟩
  have hz : k.symm z ≫ (equivalenceCore ((ihom E).obj q)).ι = z :=
    k.apply_symm_apply z
  change (k.symm z ≫ e.inv) ≫ e.hom ≫ _ ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hz]
  have ht : t ≫ pullback.fst p b = 𝟙 E := pullback.lift_fst _ _ _
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (functionSpaceDiagramPoint t ≫
    (ihom E).map (pullback.fst p b)) =
      SSet.yonedaEquiv (functionSpaceDiagramPoint (𝟙 E))
  simpa only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply, ht] using
    functionSpaceVertexEquiv_post t (pullback.fst p b)

end

end HigherToposTheory.Examples.CompactArrowPointComma
