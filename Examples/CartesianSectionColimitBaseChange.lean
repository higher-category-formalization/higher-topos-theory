module

import HigherToposTheory.Chapter6.CartesianSectionColimitBaseChange
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.FiniteColimits
import all Examples.CartesianClassifierLimitSections

/-! HTT Lemma 6.3.3.6 over the inner horn `K = Λ[2, 1]`, which is not a quasicategory
(`not_quasicategory_horn_two_one`).

The diagram `K▷ ⟶ Cat∞ᵒᵖ` is the colimit cone `collapseCone` over `Δ[1]` restricted along the
cofinal collapse `Λ[2, 1] ⟶ Δ[2] ⟶ Δ[1]` (`σ₁`). The fibration is the literal classifier
pullback, whose fiber over the cone point is the interval. It therefore has Cartesian sections,
and every one of them is a relative colimit diagram. -/

open CategoryTheory Opposite SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.CartesianSectionColimitBaseChange

open HigherToposTheory.Examples.CartesianClassifierLimitSections

noncomputable section

/-- The horn `Λ[2, 1]` collapsed onto `Δ[1]` by `σ₁`, which identifies the vertices `1` and `2`. -/
def hornCollapse : (Λ[2, 1] : SSet.{1}) ⟶ Δ[1] :=
  (SSet.horn.{1} 2 1).ι ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

/-- The collapse is cofinal: the inner horn inclusion and the last vertex `Δ[0] ⟶ Δ[2]` are right
anodyne, and `σ₁` carries the last vertex of `Δ[2]` to the last vertex of `Δ[1]`. -/
theorem isCofinal_hornCollapse : IsCofinal hornCollapse := by
  have hι : IsRightAnodyne (SSet.horn.{1} 2 1).ι :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (fun _ _ q hq ↦ hq _ (rightHornInclusions.intro (n := 1) 1 (by decide)))
  rw [hornCollapse, isCofinal_comp_iff_of_isRightAnodyne hι,
    ← isCofinal_comp_iff_of_isRightAnodyne (isRightAnodyne_stdSimplex_lastVertex 2),
    ← Functor.map_comp]
  have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last 2) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) := by decide
  rw [h]
  exact isCofinal_of_isRightAnodyne (isRightAnodyne_stdSimplex_lastVertex 1)

/-- The cone over the horn: `collapseCone` restricted along `hornCollapse`. -/
def hornCone : simplicialRightCone (Λ[2, 1] : SSet.{1}) ⟶ catInfinity.{0}.op :=
  simplicialJoinBifunctor.map (hornCollapse ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫ collapseCone

/-- The cone over the horn is a colimit diagram, since `hornCollapse` is cofinal. -/
theorem isColimitDiagram_hornCone : IsColimitDiagram hornCone := by
  let : catInfinity.{0}.op.Quasicategory := quasicategory_op
  exact (isColimitDiagram_restrict_iff isCofinal_hornCollapse collapseCone).1
    isColimitDiagram_collapseCone

/-- The cone point goes to the interval. -/
theorem hornCone_vertex :
    hornCone.app (op ⦋0⦌) (simplicialRightConeVertex _) =
      opObjEquiv.symm (catInfinity.vertexEquiv.symm interval) := by
  exact (congrArg (collapseCone.app (op ⦋0⦌)) (simplicialRightConeVertex_map hornCollapse)).trans
    (collapseCone_vertex.trans opEdge_target)

/-- The marked fibration classified by `hornCone`. -/
abbrev hornFibration : MarkedSSetOver (simplicialRightCone (Λ[2, 1] : SSet.{1})) :=
  cartesianClassifierPullback hornCone

/-- The projection of the classified fibration. -/
abbrev hornProjection : hornFibration.left.obj ⟶ simplicialRightCone (Λ[2, 1] : SSet.{1}) :=
  hornFibration.hom.hom

/-- The projection is a Cartesian fibration whose marked edges are its Cartesian edges. -/
theorem hornProjection_natural : IsCartesianFibration hornProjection ∧
    ∀ e, e ∈ hornFibration.left.marked ↔ IsCartesianEdge hornProjection e :=
  (MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 (cartesianClassifierPullback_rlp hornCone)

/-- The classified fibration with its natural marking. -/
def hornNaturalIso (hp : IsCartesianFibration hornProjection)
    (hm : ∀ e, e ∈ hornFibration.left.marked ↔ IsCartesianEdge hornProjection e) :
    coneNaturalFibration hornProjection hp ≅ hornFibration :=
  Over.isoMk
    { hom := ⟨𝟙 _, fun he ↦ (hm _).2 he⟩
      inv := ⟨𝟙 _, fun he ↦ (hm _).1 he⟩
      hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
      inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _) }
    (MarkedSSet.hom_ext (Category.id_comp _))

/-- The classified fibration has a Cartesian section: its fiber over the cone point is the
interval, and Cartesian sections restrict to that fiber by a trivial Kan fibration. -/
theorem exists_cartesianSection_hornProjection :
    ∃ s : simplicialRightCone (Λ[2, 1] : SSet.{1}) ⟶ hornFibration.left.obj,
      s ≫ hornProjection = 𝟙 _ ∧ ∀ e, IsCartesianEdge hornProjection (e ≫ s) := by
  obtain ⟨-, hm⟩ := hornProjection_natural
  have hx : Nonempty ((catInfinity.lift (catInfinity.vertexEquiv (opObjEquiv
      (hornCone.app (op ⦋0⦌) (simplicialRightConeVertex _))))) _⦋0⦌) := by
    rw [hornCone_vertex]
    simp only [Equiv.apply_symm_apply]
    exact ⟨ULift.up (stdSimplex.obj₀Equiv.symm 0)⟩
  obtain ⟨x⟩ := hx
  obtain ⟨t, -⟩ := exists_section_of_trivialKanFibrations
    (MarkedSSet.trivialKanFibrations_flatMapOverPrecomp (rightConePointSection _)
      (markedAnodyne_rightConePointSection _) (Y := hornFibration)
      (cartesianClassifierPullback_rlp hornCone))
  let φ : MarkedSSet.sharpDiagram (𝟙 _) ⟶ hornFibration :=
    (MarkedSSet.flatMapOverVertexEquiv _ _).symm (SSet.yonedaEquiv.symm
      (t.app (op ⦋0⦌) ((limitValueToConeVertexSections hornCone).app (op ⦋0⦌) x)))
  exact ⟨φ.left.hom, congrArg MarkedSSet.Hom.hom (Over.w φ),
    fun e ↦ (hm _).1 (φ.left.map_mem (MarkedSSet.mem_sharp_marked _ e))⟩

-- HTT Lemma 6.3.3.6 over the inner horn `Λ[2, 1]`, which is not a quasicategory: the classified
-- fibration has Cartesian sections, and each of them is a relative colimit diagram.
example : ¬ (Λ[2, 1] : SSet.{1}).Quasicategory ∧
    IsCartesianFibration hornProjection ∧
      (∃ s : simplicialRightCone (Λ[2, 1] : SSet.{1}) ⟶ hornFibration.left.obj,
        s ≫ hornProjection = 𝟙 _ ∧ ∀ e, IsCartesianEdge hornProjection (e ≫ s)) ∧
      ∀ s : simplicialRightCone (Λ[2, 1] : SSet.{1}) ⟶ hornFibration.left.obj,
        s ≫ hornProjection = 𝟙 _ → (∀ e, IsCartesianEdge hornProjection (e ≫ s)) →
          IsRelativeColimitDiagram hornProjection s := by
  obtain ⟨hp, hm⟩ := hornProjection_natural
  refine ⟨not_quasicategory_horn_two_one, hp, exists_cartesianSection_hornProjection,
    fun s hs hcart ↦ ?_⟩
  exact isPRelativeColimitDiagram_of_isCartesianSection hornCone isColimitDiagram_hornCone
    hornProjection hp
    (cartesianFibrationClassifiedBy_of_isCartesianEquivalence (hornNaturalIso hp hm).hom
      (MarkedSSet.isCartesianEquivalence_of_isIso _))
    s hs hcart

end

end HigherToposTheory.Examples.CartesianSectionColimitBaseChange
