import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
import HigherToposTheory.Chapter5.PrRKappaLimits
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability

/-!
# Moving examples for HTT Definition 5.5.7.1, Definition 5.5.7.5 and Notation 5.5.7.7

Let `X = nerve (ULift (Set (Fin 2)))` be the nerve of the four-element Boolean lattice, a
quasicategory in `SSet.{1}`, so a vertex of `catInfinity.{1}` (`ambient universe max 0 1`).

1. `X` is compactly generated (`isCompactlyGenerated_X`): it is presentable and `ω`-accessible.
2. `S ↦ S ∩ {0}` and `T ↦ T ∪ {1}` form a Galois connection on `Set (Fin 2)`. The left adjoint
   `lowerMap` gives a non-identity edge of `Pr^L_ω` from `X` to `X` (`mem_prLKappa_lowerEdge`):
   it preserves small colimits (least upper bounds) and compact objects. The right adjoint
   `upperMap` gives a non-identity edge of `Pr^R_ω` (`mem_prRKappa_upperEdge`): it is
   `ω`-continuous and preserves small limits (greatest lower bounds).
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactlyGeneratedCategories

noncomputable section

/-- The four-element Boolean lattice, lifted to `Type 1`. -/
abbrev BoolLattice : Type 1 := ULift.{1, 0} (Set (Fin 2))

/-- Its nerve, a quasicategory in `SSet.{1}`. -/
abbrev X : SSet.{1} := nerve BoolLattice

/-- `X` as a vertex of `Cat∞` (at universe `1 = max 0 1`). -/
abbrev XQ : SmallQuasicategory.{1} := ⟨X, inferInstance⟩

/-- Intersection with `{0}`. -/
def lower (S : BoolLattice) : BoolLattice := ⟨S.down ∩ {0}⟩

/-- Union with `{1}`. -/
def upper (T : BoolLattice) : BoolLattice := ⟨T.down ∪ {1}⟩

theorem gc : GaloisConnection lower upper := by
  intro S T
  change S.down ∩ {0} ⊆ T.down ↔ S.down ⊆ T.down ∪ {1}
  constructor
  · intro h x hx
    by_cases h0 : x = 0
    · exact Or.inl (h ⟨hx, h0⟩)
    · right
      have : x = 1 := by omega
      exact this
  · rintro h x ⟨hx, rfl⟩
    rcases h hx with h' | h'
    · exact h'
    · exact absurd h' (by decide)

/-- The functor `X ⟶ X` induced by `lower`. -/
def lowerMap : X ⟶ X := nerveMap (gc.monotone_l.functor)

/-- The functor `X ⟶ X` induced by `upper`. -/
def upperMap : X ⟶ X := nerveMap (gc.monotone_u.functor)

theorem hasCardinalLT_boolLattice : HasCardinalLT BoolLattice Cardinal.aleph0.{0} := by
  have hFin : HasCardinalLT (Set (Fin 2)) Cardinal.aleph0.{0} := by
    rw [HasCardinalLT]
    exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite (Set (Fin 2)))
  exact hFin.of_injective ULift.down ULift.down_injective

theorem isKappaAccessible_X : IsKappaAccessibleQuasicategory.{1, 0, 0} X Cardinal.aleph0 :=
  isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0
    (show HasCardinalLT (Set (Fin 2)) Cardinal.aleph0.{0} by
      rw [HasCardinalLT]
      exact Cardinal.lift_lt.2 (Cardinal.lt_aleph0_of_finite (Set (Fin 2))))
    (categoricalEquivalences.of_isIso (𝟙 X))

theorem admitsSmallColimits_X : PresheafAmbient.AdmitsSmallColimits.{0, 1} X := by
  have hCol : HasSmallColimits X := (hasSmallColimits_nerve_iff (U := BoolLattice)).2 fun s ↦
    ⟨ULift.up (sSup (ULift.down '' s)),
      fun t ht ↦ (le_sSup ⟨t, ht, rfl⟩ : t.down ≤ sSup (ULift.down '' s)),
      fun t ht ↦ (sSup_le fun _ ⟨r, hr, hrt⟩ ↦ hrt ▸ ht hr : sSup (ULift.down '' s) ≤ t.down)⟩
  intro K _ d
  exact hCol K d

/-- **HTT Definition 5.5.7.1.** `X` is compactly generated. -/
theorem isCompactlyGenerated_X : IsCompactlyGeneratedQuasicategory.{0, 1} X :=
  ⟨⟨⟨locallySmall_of_isKappaAccessible isKappaAccessible_X, _, isKappaAccessible_X⟩,
    admitsSmallColimits_X⟩, isKappaAccessible_X⟩

theorem hasKappaFilteredColimits_X : HasKappaFilteredColimits X Cardinal.aleph0.{0} :=
  hasKappaFilteredColimits_nerve Cardinal.isRegular_aleph0 hasCardinalLT_boolLattice

/-- Every object of `X` is compact. -/
theorem isCompact_X (x : X _⦋0⦌) : IsKappaCompactObject.{1, 0, 0} Cardinal.aleph0 x :=
  isKappaCompactObject_of_smallPoset hasCardinalLT_boolLattice hasKappaFilteredColimits_X
    (categoricalEquivalences.of_isIso (𝟙 X)) x

/-- Every functor out of `X` is `ω`-continuous. -/
theorem isSmallKappaContinuous_X (G : X ⟶ X) :
    IsSmallKappaContinuous.{1, 0, 0} G Cardinal.aleph0 :=
  ⟨hasKappaFilteredColimits_X.of_indexSize, inferInstance, fun hK c hc ↦
    isColimitDiagram_comp_of_smallPoset hK hasCardinalLT_boolLattice
      (categoricalEquivalences.of_isIso (𝟙 X)) c hc G⟩

theorem preservesSmallColimits_lowerMap : PresheafAmbient.PreservesSmallColimits.{0} lowerMap := by
  intro K _ q hq
  let q' : simplicialJoin K (Δ[0] : SSet.{1}) ⟶ X := q
  have hq' : IsColimitDiagram q' := hq
  change IsColimitDiagram (q' ≫ lowerMap)
  rw [isColimitDiagram_nerve_iff] at hq' ⊢
  have h := gc.isLUB_l_image hq'
  rw [← Set.range_comp] at h
  exact h

theorem preservesSmallLimitDiagrams_upperMap : PreservesSmallLimitDiagrams.{0} upperMap := by
  intro K _ q hq
  rw [isLimitDiagram_nerve_iff] at hq ⊢
  have h := gc.isGLB_u_image hq
  rw [← Set.range_comp] at h
  exact h

theorem lowerMap_ne_id : lowerMap ≠ 𝟙 X := by
  intro h
  have h1 := congrArg (fun f : X ⟶ X ↦ nerveEquiv (f.app (op ⦋0⦌)
    (ComposableArrows.mk₀ (⟨{1}⟩ : BoolLattice)))) h
  change (⟨{1} ∩ {0}⟩ : BoolLattice) = ⟨{1}⟩ at h1
  have h2 : ({1} ∩ {0} : Set (Fin 2)) = {1} := congrArg ULift.down h1
  have h3 : (1 : Fin 2) ∈ ({1} ∩ {0} : Set (Fin 2)) := by rw [h2]; rfl
  exact absurd h3.2 (by decide)

theorem upperMap_ne_id : upperMap ≠ 𝟙 X := by
  intro h
  have h1 := congrArg (fun f : X ⟶ X ↦ nerveEquiv (f.app (op ⦋0⦌)
    (ComposableArrows.mk₀ (⟨∅⟩ : BoolLattice)))) h
  change (⟨∅ ∪ {1}⟩ : BoolLattice) = ⟨∅⟩ at h1
  have h2 : (∅ ∪ {1} : Set (Fin 2)) = ∅ := congrArg ULift.down h1
  have h3 : (1 : Fin 2) ∈ (∅ ∪ {1} : Set (Fin 2)) := Or.inr rfl
  rw [h2] at h3
  exact h3

private theorem isColimitDiagram_comp_id {K C : SSet.{1}}
    (q : simplicialJoin K (Δ[0] : SSet.{1}) ⟶ C) (h : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ 𝟙 C) := by
  rwa [Category.comp_id]

private theorem isLimitDiagram_comp_id {K C : SSet.{1}}
    (q : simplicialJoin (Δ[0] : SSet.{1}) K ⟶ C) (h : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ 𝟙 C) := by
  rwa [Category.comp_id]

/-- The edge of `Cat∞` representing `lowerMap`. -/
def lowerEdge : CoherentNerveEdge (show catInfinitySimplicial.{1} from XQ) XQ :=
  (catInfinity.edgeEquiv XQ XQ).symm lowerMap

/-- The edge of `Cat∞` representing `upperMap`. -/
def upperEdge : CoherentNerveEdge (show catInfinitySimplicial.{1} from XQ) XQ :=
  (catInfinity.edgeEquiv XQ XQ).symm upperMap

/-- **HTT Definition 5.5.7.1 and Notation 5.5.7.7.** `X` is an object of `Pr^L_ω`. -/
theorem mem_prLKappa_X :
    catInfinity.vertexEquiv.symm XQ ∈ (prLKappa.{0, 1} Cardinal.aleph0).obj (op ⦋0⦌) := by
  refine (mem_catInfinitySubcategory_zero_iff
    (fun _ _ ↦ ⟨fun q h ↦ isColimitDiagram_comp_id _ h, fun _ h ↦ h⟩) _).2 ?_
  rw [Equiv.apply_symm_apply]
  exact isCompactlyGenerated_X

/-- **HTT Notation 5.5.7.7.** `lowerMap`, which is not the identity, is a morphism of `Pr^L_ω`. -/
theorem mem_prLKappa_lowerEdge :
    SSet.yonedaEquiv lowerEdge.val ∈ (prLKappa.{0, 1} Cardinal.aleph0).obj (op ⦋1⦌) := by
  refine (mem_catInfinitySubcategory_one_iff
    (fun _ _ ↦ ⟨fun q h ↦ isColimitDiagram_comp_id _ h, fun _ h ↦ h⟩) lowerEdge).2
    ⟨isCompactlyGenerated_X, isCompactlyGenerated_X, ?_⟩
  rw [lowerEdge, Equiv.apply_symm_apply]
  exact ⟨preservesSmallColimits_lowerMap, fun x _ ↦ isCompact_X _⟩

/-- **HTT Definition 5.5.7.5.** `upperMap`, which is not the identity, is a morphism of
`Pr^R_ω`. -/
theorem mem_prRKappa_upperEdge :
    SSet.yonedaEquiv upperEdge.val ∈ (prRKappa.{0, 1} Cardinal.aleph0).obj (op ⦋1⦌) := by
  have hid : ∀ C : SmallQuasicategory.{1},
      IsKappaCompactlyGeneratedQuasicategory.{0, 1} C.1 Cardinal.aleph0 →
        IsSmallKappaContinuous.{1, 0, 0} (𝟙 C.1) Cardinal.aleph0 ∧
          PreservesSmallLimitDiagrams.{0} (𝟙 C.1) := fun C hC ↦
    ⟨⟨hC.2.1, C.2, fun _ q h ↦ isColimitDiagram_comp_id _ h⟩,
      fun q h ↦ isLimitDiagram_comp_id _ h⟩
  refine (mem_catInfinitySubcategory_one_iff hid upperEdge).2
    ⟨isCompactlyGenerated_X, isCompactlyGenerated_X, ?_⟩
  rw [upperEdge, Equiv.apply_symm_apply]
  exact ⟨isSmallKappaContinuous_X _, preservesSmallLimitDiagrams_upperMap⟩

/-- **HTT Notation 5.5.7.7, simplicial form.** The edge `lowerMap`, which is not the identity,
lifts to an edge of the simplicial nerve of the simplicial subcategory `prLKappaSimplicial`
underlying `Pr^L_ω`. -/
theorem lowerEdge_mem_range_prLKappaSimplicial :
    SSet.yonedaEquiv lowerEdge.val ∈ (Subcomplex.range (simplicialNerveFunctor.map
      (prLKappa_isSimplicialSubcategoryData.{0, 1}
        Cardinal.aleph0).simplicialSubcategoryInclusion)).obj (op ⦋1⦌) := by
  rw [IsSimplicialSubcategoryData.range_simplicialNerve_simplicialSubcategoryInclusion]
  exact mem_prLKappa_lowerEdge

/-- Every edge of `Δ[2] ⋆ X`, including the mixed edges from a vertex of `Δ[2]` to an object of
`X`, lies in `∂Δ[2] ⋆ X`. -/
theorem edge_mem_joinBoundary_X (e : (Δ[1] : SSet.{1}) ⟶ simplicialJoin (Δ[2] : SSet.{1}) X) :
    ∃ e' : (Δ[1] : SSet.{1}) ⟶ simplicialJoin (∂Δ[2] : SSet.{1}) X,
      e' ≫ joinBoundaryInclusion 2 X = e :=
  exists_edge_joinBoundary_of_two_le 0 e

/-- `Pr^R_ω`, which contains the non-identity edge `upperEdge`, is edge-determined. -/
theorem prRKappa_isEdgeDetermined_omega :
    IsEdgeDeterminedSubcomplex (prRKappa.{0, 1} Cardinal.aleph0) :=
  prRKappa_isEdgeDetermined _

/-- **HTT Definition 5.5.3.1.** `upperMap`, which is not the identity, is a morphism of `Pr^R`:
it is accessible and preserves small limits. -/
theorem mem_prR_upperEdge :
    SSet.yonedaEquiv upperEdge.val ∈ (prRSubcategory.{0, 1}).obj (op ⦋1⦌) :=
  prRKappa_le_prR _ _ mem_prRKappa_upperEdge

/-- `upperMap` is a morphism of the subcategory of `κ`-filtered colimits and `κ`-continuous
functors at `κ = ω`. -/
theorem mem_catKappaFiltered_upperEdge :
    SSet.yonedaEquiv upperEdge.val ∈ (catKappaFiltered.{0, 1} Cardinal.aleph0).obj (op ⦋1⦌) :=
  prRKappa_le_catKappaFiltered _ _ mem_prRKappa_upperEdge

end

end HigherToposTheory.Examples.CompactlyGeneratedCategories
