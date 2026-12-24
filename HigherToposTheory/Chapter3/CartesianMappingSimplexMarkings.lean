module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexOpposite
public import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import LeanFormalizations.Quasicategories.CoherentIntervalSimplices
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# The two markings of a Cartesian mapping simplex

[HTT Remark 3.2.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=197)
(April 9, 2017, printed p. 179) compares two marked simplicial sets with the
same underlying mapping simplex `M(φ)` when its projection `p : M(φ) ⟶ Δⁿ`
is a Cartesian fibration:

* `MarkedSSet.natural p hp` is `M(φ)♮` of Definition 3.1.1.8, whose marked
  edges are the `p`-Cartesian edges;
* `markedCartesianMappingSimplex D` is `M♮(φ)` of Notation 3.2.2.3, whose
  marked edges have a degenerate coordinate in the last fiber.

The remark says that these need not coincide. Here `n = 0`: the projection
to `Δ⁰` of a quasicategory is a Cartesian fibration, so its Cartesian edges are
the equivalences, while `M♮(φ)` marks only the degenerate edges. For a
single quasicategory the second marking is always contained in the first
(`markedCartesianMappingSimplex_marked_subset_natural_zero`). For the nerve of
the walking isomorphism the containment is strict, because its forward edge is
an equivalence with distinct endpoints
(`exists_markedCartesianMappingSimplex_marked_ssubset_natural`).

The remark closes by saying that the projection is seldom a Cartesian fibration.
`exists_not_innerFibration_cartesianMappingSimplexProjection` shows that it need
not be one, nor even an inner fibration, although every diagram value is a
quasicategory. It uses `n = 1` and the inclusion of the vertex `1` into `Δ¹`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- For `n = 0` the projection of the mapping simplex is the map to the point. -/
private theorem cartesianMappingSimplexProjection_zero (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) :
    cartesianMappingSimplexProjection D = stdSimplex.isTerminalObj₀.from _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- For `n = 0` the mapping simplex of a quasicategory projects to `Δ⁰` by a
Cartesian fibration. -/
theorem isCartesianFibration_cartesianMappingSimplexProjection_zero
    (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) [(D.obj (op 0)).Quasicategory] :
    IsCartesianFibration (cartesianMappingSimplexProjection D) := by
  let e := cartesianMappingSimplexZeroIso D
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  let : (cartesianMappingSimplex D).Quasicategory := quasicategory_of_innerFibration e.hom
  rw [cartesianMappingSimplexProjection_zero]
  exact MarkedSSet.isCartesianFibration_toPoint _

/-- The degenerate edge at a vertex is classified by its first degeneracy. -/
private theorem yonedaEquiv_symm_σ_zero {X : SSet.{u}} (y : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (X.σ 0 y) = (SSet.const y : (Δ[1] : SSet.{u}) ⟶ X) := by
  rw [← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- For `n = 0` every edge marked in `M♮(φ)` (Notation 3.2.2.3) is marked in
`M(φ)♮` (Definition 3.1.1.8): it is degenerate, hence Cartesian. -/
theorem markedCartesianMappingSimplex_marked_subset_natural_zero
    (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) (hp : IsCartesianFibration (cartesianMappingSimplexProjection D)) :
    (markedCartesianMappingSimplex D).marked ⊆ (MarkedSSet.natural _ hp).marked := by
  intro e he
  let Z := cartesianMappingSimplexZeroIso D
  obtain ⟨⟨f, x⟩, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  have hx : x ∈ (D.obj (op (mappingSimplexLastVertex f))).degenerate 1 :=
    (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm D f x).1 he
  obtain rfl : f = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := SimplexCategory.eq_const_to_zero f
  let x₀ : (D.obj (op 0)) _⦋1⦌ := x
  have hx₀ : x₀ ∈ (D.obj (op 0)).degenerate 1 := hx
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx₀
  obtain ⟨i, y, hy⟩ := hx₀
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  have he' : SSet.yonedaEquiv.symm
      (⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, x⟩ : (cartesianMappingSimplex D) _⦋1⦌) =
      SSet.const (Z.inv.app _ y) :=
    (congrArg SSet.yonedaEquiv.symm ((cartesianMappingSimplexZeroIso_inv_app D _ x₀).symm.trans
      (congrArg (Z.inv.app _) hy.symm))).trans (by
        rw [← SSet.yonedaEquiv_symm_comp, yonedaEquiv_symm_σ_zero, SSet.const_comp])
  exact (congrArg (IsCartesianEdge (cartesianMappingSimplexProjection D)) he').mpr
    (hp.isCartesianEdge_const _)

/-- The forward edge of the walking isomorphism is not degenerate. -/
private theorem coherentIso_hom_not_degenerate :
    coherentIso.hom.edge ∉ coherentIso.{u}.degenerate 1 := by
  rw [← mem_nonDegenerate_iff_notMem_degenerate, coherentIso.mem_nonDegenerate_iff_adjacent_ne]
  intro i
  fin_cases i
  decide

/-- The constant one-object diagram at the nerve of the walking isomorphism. -/
private abbrev coherentIsoDiagram : (Fin 1)ᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj coherentIso

private theorem isCartesianFibration_coherentIsoDiagram :
    IsCartesianFibration (cartesianMappingSimplexProjection coherentIsoDiagram.{u}) :=
  let : (coherentIsoDiagram.{u}.obj (op 0)).Quasicategory :=
    inferInstanceAs (nerve WalkingIso.{u}).Quasicategory
  isCartesianFibration_cartesianMappingSimplexProjection_zero _

/-- The forward edge of the walking isomorphism in the mapping simplex. -/
private noncomputable abbrev coherentIsoEdge :
    (Δ[1] : SSet.{u}) ⟶ cartesianMappingSimplex coherentIsoDiagram.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge ≫
    (cartesianMappingSimplexZeroIso coherentIsoDiagram).inv

private theorem yonedaEquiv_coherentIsoEdge :
    SSet.yonedaEquiv coherentIsoEdge.{u} =
      (⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, coherentIso.hom.edge⟩ :
        (cartesianMappingSimplex coherentIsoDiagram.{u}) _⦋1⦌) := by
  rw [coherentIsoEdge, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
    cartesianMappingSimplexZeroIso_inv_app]

private theorem coherentIsoEdge_not_mem :
    coherentIsoEdge.{u} ∉ (markedCartesianMappingSimplex coherentIsoDiagram.{u}).marked := by
  intro h
  change coherentIsoEdge ∈ cartesianMappingSimplexMarkedEdges _ at h
  rw [← SSet.yonedaEquiv.symm_apply_apply coherentIsoEdge, yonedaEquiv_coherentIsoEdge,
    cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm] at h
  exact coherentIso_hom_not_degenerate h

private theorem coherentIsoEdge_mem :
    coherentIsoEdge.{u} ∈
      (MarkedSSet.natural _ isCartesianFibration_coherentIsoDiagram.{u}).marked := by
  let : KanComplex (Δ[0] : SSet.{u}) := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  let : InnerFibration (cartesianMappingSimplexProjection coherentIsoDiagram.{u}) :=
    isCartesianFibration_coherentIsoDiagram.innerFibration
  rw [MarkedSSet.mem_natural_marked_iff, isCartesianEdge_iff_invStruct_of_kanBase]
  exact ⟨coherentIso.invStructOfEqMapHom
    (g := (cartesianMappingSimplexZeroIso coherentIsoDiagram).inv)
    (by rw [coherentIsoEdge, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]; rfl)⟩

/-- HTT Remark 3.2.2.4, strict form. For `n = 0` and the nerve of the walking
isomorphism, the projection is a Cartesian fibration, and the marking of
`M♮(φ)` (Notation 3.2.2.3) is strictly contained in that of `M(φ)♮`
(Definition 3.1.1.8). -/
theorem exists_markedCartesianMappingSimplex_marked_ssubset_natural :
    ∃ (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) (hp : IsCartesianFibration (cartesianMappingSimplexProjection D)),
      (markedCartesianMappingSimplex D).marked ⊂ (MarkedSSet.natural _ hp).marked :=
  ⟨coherentIsoDiagram, isCartesianFibration_coherentIsoDiagram,
    Set.ssubset_iff_subset_ne.2 ⟨markedCartesianMappingSimplex_marked_subset_natural_zero _ _,
      fun h ↦ coherentIsoEdge_not_mem (h ▸ coherentIsoEdge_mem)⟩⟩

/-- HTT Remark 3.2.2.4. A mapping simplex whose projection is a Cartesian
fibration can carry two different marked simplicial set structures: the marking
`M♮(φ)` of Notation 3.2.2.3 and the Cartesian marking `M(φ)♮` of
Definition 3.1.1.8. -/
theorem exists_markedCartesianMappingSimplex_ne_natural :
    ∃ (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) (hp : IsCartesianFibration (cartesianMappingSimplexProjection D)),
      markedCartesianMappingSimplex D ≠ MarkedSSet.natural _ hp := by
  obtain ⟨D, hp, h⟩ := exists_markedCartesianMappingSimplex_marked_ssubset_natural.{u}
  refine ⟨D, hp, fun he ↦ h.ne ?_⟩
  have := (MarkedSSet.mk.inj he).2
  exact eq_of_heq this

/-! ### A projection that is not a Cartesian fibration -/

/-- The diagram `Δ¹ ← Δ⁰` whose transition is the inclusion of the vertex `1`. -/
private abbrev vertexDiagram : (Fin 2)ᵒᵖ ⥤ SSet.{u} :=
  (mappingSimplexReverse 1).leftOp ⋙
    ComposableArrows.mk₁ (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])

/-- The nondegenerate edge of the fiber `Δ¹` over the vertex `0`. -/
private abbrev fiberEdge : (cartesianMappingSimplex vertexDiagram.{u}) _⦋1⦌ :=
  ⟨SimplexCategory.const ⦋1⦌ ⦋1⦌ 0, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩

/-- The edge over the nondegenerate base edge, with the unique fiber coordinate in `Δ⁰`. -/
private abbrev crossEdge : (cartesianMappingSimplex vertexDiagram.{u}) _⦋1⦌ :=
  ⟨𝟙 ⦋1⦌, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)⟩

/-- The two edges are composable: both meet at the vertex `1` of the fiber over `0`. -/
private theorem fiberEdge_target :
    (cartesianMappingSimplex vertexDiagram.{u}).δ 0 fiberEdge =
      (cartesianMappingSimplex vertexDiagram.{u}).δ 1 crossEdge := by
  refine Sigma.ext ?_ ?_
  · ext i
    fin_cases i
    rfl
  · apply heq_of_eq
    change (_ : (Δ[1] : SSet.{u}) _⦋0⦌) = _
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl

/-- No edge goes from the vertex `0` of the fiber over `0` to the fiber over `1`. -/
private theorem no_edge_fiberEdge_source_crossEdge_target
    (e : Edge ((cartesianMappingSimplex vertexDiagram.{u}).δ 1 fiberEdge)
      ((cartesianMappingSimplex vertexDiagram.{u}).δ 0 crossEdge)) : False := by
  obtain ⟨⟨f, x⟩, hs, ht⟩ := e
  have hf₀ : SimplexCategory.δ 1 ≫ f = SimplexCategory.δ 1 ≫ SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 :=
    congrArg Sigma.fst hs
  have hf₁ : SimplexCategory.δ 0 ≫ f = SimplexCategory.δ 0 ≫ 𝟙 ⦋1⦌ := congrArg Sigma.fst ht
  obtain rfl : f = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i
    · exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ (g.toOrderHom 0 : ℕ)) hf₀
    · exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ (g.toOrderHom 0 : ℕ)) hf₁
  have hx : x = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
    stdSimplex.objEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact SimplexCategory.eq_const_to_zero _)
  subst hx
  have h := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  exact absurd (congrArg (fun v : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ stdSimplex.objEquiv v 0) h)
    (by decide)

/-- HTT Remark 3.2.2.4, closing sentence. The projection of a mapping simplex
need not be a Cartesian fibration, even when every diagram value is a
quasicategory. For `Δ¹ ← Δ⁰` at the vertex `1` it is not even an inner fibration:
the edge from `0` to `1` in the fiber over `0` and the edge from `1` into the
fiber over `1` have no composite. -/
theorem exists_not_innerFibration_cartesianMappingSimplexProjection :
    ∃ D : (Fin 2)ᵒᵖ ⥤ SSet.{u}, (∀ i, (D.obj i).Quasicategory) ∧
      ¬ InnerFibration (cartesianMappingSimplexProjection D) ∧
      ¬ IsCartesianFibration (cartesianMappingSimplexProjection D) := by
  have hinner : ¬ InnerFibration (cartesianMappingSimplexProjection vertexDiagram.{u}) := by
    intro _
    have : (cartesianMappingSimplex vertexDiagram.{u}).Quasicategory :=
      quasicategory_of_innerFibration (cartesianMappingSimplexProjection vertexDiagram)
    exact no_edge_fiberEdge_source_crossEdge_target
      ((Edge.mk' fiberEdge).comp ((Edge.mk' crossEdge).ofEq fiberEdge_target.symm rfl))
  refine ⟨vertexDiagram, ?_, hinner, fun hp ↦ hinner hp.innerFibration⟩
  rintro ⟨i⟩
  fin_cases i
  · exact inferInstanceAs (Δ[1] : SSet.{u}).Quasicategory
  · exact inferInstanceAs (Δ[0] : SSet.{u}).Quasicategory

end HigherToposTheory
