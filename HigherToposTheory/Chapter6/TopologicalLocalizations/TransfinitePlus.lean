module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLocal
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfiniteDiagrams
public import HigherToposTheory.Chapter7.LeftExactReflections
public import HigherToposTheory.Chapter7.LeftExactFilteredColimits

import all HigherToposTheory.Chapter6.SheafPlusUniversalProperty
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.SheafLimits

/-!
# The transfinite iteration of the plus construction

This file carries out the construction in the printed proof of
[HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597)
(April 9, 2017, printed pp. 582–583). For an ordinal `α` we build a diagram
`β ↦ T_β` on `[0, α]` in the quasicategory `Fun(P(C), P(C))` with

- `T_0 = id`,
- `T_{β + 1} = T_β ≫ (·)†`, the edge `T_β ⟶ T_{β + 1}` being the plus unit of HTT Remark 6.2.2.13
  whiskered by `T_β` (`plusStep`), and
- `T_γ = colim_{β < γ} T_β` at nonzero limit ordinals `γ`.

We prove:

- every `T_β` is left exact (HTT Remark 6.2.2.11 and HTT Proposition 5.3.3.3, in the form of
  `hasLeftExactFilteredColimits_functorCategory`): `isLeftExact_transfinitePlus`;
- for every presheaf `F`, the map `F ⟶ T_β F` is inverted by every sheaf (step (a) of the printed
  proof, from HTT Lemma 6.2.2.14 and transfinite composition): `mem_arrowsInvertedBy_transfinitePlus`.

Step (b) of the printed proof says that `T_κ F` is a sheaf for a suitable regular cardinal `κ`. We
isolate it as the property `PlusIterationIsSheaf J κ`, which only refers to diagrams of presheaves,
and show that it implies left exactness of sheafification
(`isLeftExactSheafification_of_plusIterationIsSheaf`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsPullbackSquare
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-! ### Section 1: The plus unit as an edge of `Fun(P(C), P(C))` -/

private theorem pointOfFunctor_pre' {A B D : SSet.{u + 1}} (f : A ⟶ B) (g : B ⟶ D) :
    pointOfFunctor g ≫ (pre f).app D = pointOfFunctor (f ≫ g) := by
  rw [pointOfFunctor, pointOfFunctor, SSet.yonedaEquiv_symm_comp, functionSpaceVertexEquiv_pre]

private theorem edgeSource_eq_yonedaEquiv {X : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ X) :
    edgeSource f = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]

/-- The plus unit `id ⟶ (·)†` of HTT Remark 6.2.2.13, as an edge of `Fun(P(C), P(C))`. -/
def plusUnitTransformation :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (presheaves C)).obj (presheaves C) :=
  SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnit J).edge

theorem plusUnitTransformation_source :
    stdSimplex.δ (1 : Fin 2) ≫ plusUnitTransformation J = pointOfFunctor (𝟙 (presheaves C)) := by
  rw [plusUnitTransformation, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq]
  rfl

theorem plusUnitTransformation_target :
    stdSimplex.δ (0 : Fin 2) ≫ plusUnitTransformation J =
      pointOfFunctor (CoveringSievePlus.plus J) := by
  rw [plusUnitTransformation, stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq]
  rfl

theorem plusUnitTransformation_evalAtVertex (F : (presheaves C) _⦋0⦌) :
    plusUnitTransformation J ≫ evalAtVertex F (presheaves C) =
      SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J F).edge := by
  rw [plusUnitTransformation, SSet.yonedaEquiv_symm_comp]
  rfl

/-- Every component of the plus unit is inverted by every sheaf (HTT Lemma 6.2.2.14). -/
theorem plusUnitTransformation_evalAtVertex_mem (F : (presheaves C) _⦋0⦌) :
    plusUnitTransformation J ≫ evalAtVertex F (presheaves C) ∈
      arrowsInvertedBy (siteSheafProperty J) := by
  rw [plusUnitTransformation_evalAtVertex]
  exact fun z hz ↦ isLocalEquivalence_plusUnitAt J F z hz

/-- The plus unit whiskered by a functor `Ψ`: the edge `Ψ ⟶ Ψ ≫ (·)†` of `Fun(P(C), P(C))`. -/
def plusStep (Ψ : presheaves C ⟶ presheaves C) :
    (Δ[1] : SSet.{u + 1}) ⟶ (ihom (presheaves C)).obj (presheaves C) :=
  plusUnitTransformation J ≫ (pre Ψ).app (presheaves C)

theorem plusStep_source (Ψ : presheaves C ⟶ presheaves C) :
    stdSimplex.δ (1 : Fin 2) ≫ plusStep J Ψ = pointOfFunctor Ψ := by
  rw [plusStep, ← Category.assoc, plusUnitTransformation_source, pointOfFunctor_pre',
    Category.comp_id]

theorem plusStep_target (Ψ : presheaves C ⟶ presheaves C) :
    stdSimplex.δ (0 : Fin 2) ≫ plusStep J Ψ = pointOfFunctor (Ψ ≫ CoveringSievePlus.plus J) := by
  rw [plusStep, ← Category.assoc, plusUnitTransformation_target, pointOfFunctor_pre']

theorem plusStep_evalAtVertex (Ψ : presheaves C ⟶ presheaves C) (F : (presheaves C) _⦋0⦌) :
    plusStep J Ψ ≫ evalAtVertex F (presheaves C) =
      SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J (Ψ.app (op ⦋0⦌) F)).edge := by
  rw [plusStep, Category.assoc, pre_app_comp_evalAtVertex, plusUnitTransformation_evalAtVertex]

/-! ### Section 2: The transfinite diagram -/

/-- Pointwise colimits of small diagrams exist in `Fun(P(C), P(C))`. -/
theorem endPresheaves_admitsSmallColimits (C : SSet.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1}
      ((ihom (presheaves C)).obj (presheaves C)) := by
  intro K hK d
  let : FunctorToTypes.Small.{u} K := hK
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact exists_colimitDiagram_functorSimplicialSet (S := presheaves C) (D := presheaves C) d
    fun s ↦ printedPresheaves_admitsSmallColimits C (d ≫ evalAtVertex s (presheaves C))

/-- The stage `T_β` of a diagram in `Fun(P(C), P(C))`, as a functor. -/
abbrev transfiniteStage {α : Ordinal.{u}}
    (D : nerve (Set.Iic α) ⟶ (ihom (presheaves C)).obj (presheaves C)) (β : Set.Iic α) :
    presheaves C ⟶ presheaves C :=
  (functionSpaceVertexEquiv _ _).symm (D.app (op ⦋0⦌) (nerveIicVertex α β))

/-- A transfinite iteration of the plus construction on `[0, α]`: it starts at the identity, its
successor edges are whiskered plus units, and it is a colimit cone at every nonzero limit
ordinal. -/
structure IsTransfinitePlus {α : Ordinal.{u}}
    (D : nerve (Set.Iic α) ⟶ (ihom (presheaves C)).obj (presheaves C)) : Prop where
  zero : D.app (op ⦋0⦌) (nerveIicVertex α ⟨0, Set.mem_Iic.2 zero_le⟩) =
    functionSpaceVertexEquiv _ _ (𝟙 (presheaves C))
  succ (β : Ordinal.{u}) (hβ : β < α) :
    nerveIicEdge (α := α) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
      (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫ D =
      plusStep J (transfiniteStage D ⟨β, Set.mem_Iic.2 hβ.le⟩)
  limit (γ : Ordinal.{u}) (hγ : γ ≤ α) : Order.IsSuccLimit γ →
    IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ D)

/-- **Transfinite iteration of the plus construction** (printed proof of HTT Proposition 6.2.2.7). -/
theorem exists_isTransfinitePlus (α : Ordinal.{u}) :
    ∃ D : nerve (Set.Iic α) ⟶ (ihom (presheaves C)).obj (presheaves C), IsTransfinitePlus J D := by
  let : ((ihom (presheaves C)).obj (presheaves C)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨D, h0, hs, hl⟩ := exists_transfiniteDiagram (endPresheaves_admitsSmallColimits C) α
    (functionSpaceVertexEquiv _ _ (𝟙 (presheaves C))) fun _ _ x ↦
      ⟨plusStep J ((functionSpaceVertexEquiv _ _).symm x), by
        rw [edgeSource_eq_yonedaEquiv, plusStep_source, pointOfFunctor, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]⟩
  exact ⟨D, h0, fun β hβ ↦ hs β hβ, hl⟩

variable {J}

/-- The target of the successor edge of a transfinite plus diagram. -/
theorem IsTransfinitePlus.stage_succ {α : Ordinal.{u}}
    {D : nerve (Set.Iic α) ⟶ (ihom (presheaves C)).obj (presheaves C)}
    (hD : IsTransfinitePlus J D) (β : Ordinal.{u}) (hβ : β < α) :
    transfiniteStage D ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩ =
      transfiniteStage D ⟨β, Set.mem_Iic.2 hβ.le⟩ ≫ CoveringSievePlus.plus J := by
  have h := edgeTarget_nerveIicEdge_comp (α := α) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
    (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) D
  rw [hD.succ β hβ, edgeTarget_eq_yonedaEquiv, plusStep_target, pointOfFunctor,
    Equiv.apply_symm_apply] at h
  change (functionSpaceVertexEquiv _ _).symm (D.app (op ⦋0⦌) _) = _
  rw [← h, Equiv.symm_apply_apply]

/-- Evaluating a transfinite plus diagram at a presheaf `F` gives a diagram of presheaves whose
successor edges are the plus units. -/
theorem IsTransfinitePlus.succ_evalAtVertex {α : Ordinal.{u}}
    {D : nerve (Set.Iic α) ⟶ (ihom (presheaves C)).obj (presheaves C)}
    (hD : IsTransfinitePlus J D) (F : (presheaves C) _⦋0⦌) (β : Ordinal.{u}) (hβ : β < α) :
    nerveIicEdge (α := α) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
      (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫
        D ≫ evalAtVertex F (presheaves C) =
      SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J
        ((D ≫ evalAtVertex F (presheaves C)).app (op ⦋0⦌)
          (nerveIicVertex α ⟨β, Set.mem_Iic.2 hβ.le⟩))).edge := by
  have e : (transfiniteStage D ⟨β, Set.mem_Iic.2 hβ.le⟩).app (op ⦋0⦌) F =
      (D ≫ evalAtVertex F (presheaves C)).app (op ⦋0⦌)
        (nerveIicVertex α ⟨β, Set.mem_Iic.2 hβ.le⟩) := by
    change (functorOfPoint (SSet.yonedaEquiv.symm (D.app (op ⦋0⦌) _))).app (op ⦋0⦌) F = _
    rw [functorOfPoint_app, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [← Category.assoc, hD.succ β hβ, plusStep_evalAtVertex, e]

/-- Evaluating a transfinite plus diagram at a presheaf gives colimit cones at nonzero limit
ordinals. -/
theorem IsTransfinitePlus.limit_evalAtVertex {α : Ordinal.{u}}
    {D : nerve (Set.Iic α) ⟶ (ihom (presheaves C)).obj (presheaves C)}
    (hD : IsTransfinitePlus J D) (F : (presheaves C) _⦋0⦌) (γ : Ordinal.{u}) (hγ : γ ≤ α)
    (hlim : Order.IsSuccLimit γ) :
    IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ D ≫
      evalAtVertex F (presheaves C)) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : FunctorToTypes.Small.{u} (nerve (Set.Iio γ)) := small_nerve_Iio γ
  have h := (isColimitDiagram_functorSimplicialSet_iff (S := presheaves C) (D := presheaves C)
    ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ D) fun s ↦
      printedPresheaves_admitsSmallColimits C _).1 (hD.limit γ hγ hlim) F
  exact h

/-! ### Section 3: Left exactness of the stages and step (a) -/

private theorem isFiltered_nerve_Iio {γ : Ordinal.{u}} (hγ : 0 < γ) :
    IsFiltered (nerve (Set.Iio γ)) := by
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ ?_
  have := (hasCardinalLT_aleph0_iff B).1 hB
  obtain rfl | hne := B.eq_empty_or_nonempty
  · exact ⟨⟨0, hγ⟩, fun _ h ↦ h.elim⟩
  · obtain ⟨b, _, hb⟩ := Set.exists_max_image B id B.toFinite hne
    exact ⟨b, hb⟩

/-- Filtered colimits are left exact in `P(C)` (HTT Proposition 5.3.3.3 and HTT 7.3.4.5). -/
theorem presheaves_hasLeftExactFilteredColimits (C : SSet.{u}) :
    HasLeftExactFilteredColimits.{u + 1, u} (presheaves C) :=
  hasLeftExactFilteredColimits_functorCategory _ _ admitsFiniteColimits_op_spaces
    hasLeftExactFilteredColimits_spaces

/-- **Left exactness of the stages** (printed proof of HTT Proposition 6.2.2.7): every stage `T_β`
of a transfinite iteration of the plus construction is left exact, by HTT Remark 6.2.2.11 at
successor ordinals and HTT Proposition 5.3.3.3 at limit ordinals. -/
theorem IsTransfinitePlus.isLeftExact {α : Ordinal.{u}}
    {D : nerve (Set.Iic α) ⟶ (ihom (presheaves C)).obj (presheaves C)}
    (hD : IsTransfinitePlus J D) (β : Ordinal.{u}) (hβ : β ≤ α) :
    IsLeftExact (transfiniteStage D ⟨β, Set.mem_Iic.2 hβ⟩) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hfin := admitsFiniteColimits_presheaves_op C
  induction β using Ordinal.limitRecOn with
  | zero =>
    have e : transfiniteStage D ⟨0, Set.mem_Iic.2 hβ⟩ = 𝟙 (presheaves C) := by
      change (functionSpaceVertexEquiv _ _).symm (D.app (op ⦋0⦌) _) = _
      rw [hD.zero, Equiv.symm_apply_apply]
    rw [e]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hfin _).2 fun K _ t ht ↦ by
      rwa [Category.comp_id]
  | add_one β ih =>
    have hβs : Order.succ β ≤ α := by simpa only [Order.succ_eq_add_one] using hβ
    have hβ' : β < α := lt_of_lt_of_le (Order.lt_succ β) hβs
    have e := hD.stage_succ β hβ'
    simp only [Order.succ_eq_add_one] at e
    rw [e]
    exact (ih hβ'.le).comp (isLeftExact_plus J)
  | limit γ hγlim ih =>
    have hγ_pos : 0 < γ := pos_iff_ne_zero.2 hγlim.ne_bot
    let : FunctorToTypes.Small.{u} (nerve (Set.Iio γ)) := small_nerve_Iio γ
    obtain ⟨L⟩ := presheaves_hasLeftExactFilteredColimits C (nerve (Set.Iio γ))
      (isFiltered_nerve_Iio hγ_pos)
    let c := (nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hβ ≫ D
    have hapex : colimitConeApex c = D.app (op ⦋0⦌) (nerveIicVertex α ⟨γ, Set.mem_Iic.2 hβ⟩) := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c) = _
      dsimp only [c]
      rw [← Category.assoc, nerveIicRightConeIso_inr, SSet.const_comp, SSet.yonedaEquiv_const,
        NatTrans.comp_app, types_comp_apply, nerveIicInclusion_vertex]
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams hfin _).2 fun K _ t ht ↦ ?_
    have key := L.isLimitDiagram_comp_of_pointwise_colimitDiagram t c
      (fun _ ↦ hD.limit_evalAtVertex _ γ hβ hγlim) fun i ↦ ?_
    · rw [hapex] at key
      exact key
    · have hi : (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) i =
          D.app (op ⦋0⦌) (nerveIicVertex α ⟨(i.obj 0).1, Set.mem_Iic.2 ((i.obj 0).2.le.trans hβ)⟩) := by
        dsimp only [c]
        rw [← Category.assoc, nerveIicRightConeIso_inl, nerveIioInclusion_comp_assoc,
          NatTrans.comp_app, types_comp_apply]
        congr 1
        refine ComposableArrows.ext₀ ?_
        rfl
      rw [hi]
      exact (ih (i.obj 0).1 (i.obj 0).2 ((i.obj 0).2.le.trans hβ)).isLimitDiagram_postcomp ‹_› ht

/-- **Step (a)** of the printed proof of HTT Proposition 6.2.2.7: for every presheaf `F`, the map
`F ⟶ T_α F` is inverted by every sheaf. Each successor step is inverted by HTT Lemma 6.2.2.14, and
the class of inverted maps is closed under transfinite composition. -/
theorem IsTransfinitePlus.mem_arrowsInvertedBy {α : Ordinal.{u}}
    {D : nerve (Set.Iic α) ⟶ (ihom (presheaves C)).obj (presheaves C)}
    (hD : IsTransfinitePlus J D) (F : (presheaves C) _⦋0⦌) :
    nerveIicEdge (α := α) (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := ⟨α, Set.mem_Iic.2 le_rfl⟩)
        (Subtype.mk_le_mk.2 zero_le) ≫ D ≫ evalAtVertex F (presheaves C) ∈
      arrowsInvertedBy (siteSheafProperty J) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine transfiniteDiagram_edge_mem_of_isStronglySaturated (printedPresheaves_admitsSmallColimits C)
    (isStronglySaturated_arrowsInvertedBy (printedPresheaves_admitsSmallColimits C) _)
    (D ≫ evalAtVertex F _) (fun β hβ ↦ ?_) fun γ hγ hlim ↦ hD.limit_evalAtVertex F γ hγ hlim
  rw [hD.succ_evalAtVertex F β hβ, ← plusUnitTransformation_evalAtVertex]
  exact plusUnitTransformation_evalAtVertex_mem J _

/-! ### Section 4: Step (b) and left exactness of sheafification -/

variable (J) in
/-- **Step (b)** of the printed proof of HTT Proposition 6.2.2.7 at the cardinal `κ`: the `κ`-th
stage of every transfinite iteration `F = T_0 F ⟶ T_1 F ⟶ ⋯` of the plus construction on
presheaves, with plus units as successor edges and colimits at limit ordinals, is a sheaf. -/
def PlusIterationIsSheaf (κ : Cardinal.{u}) : Prop :=
  ∀ d : nerve (Set.Iic κ.ord) ⟶ presheaves C,
    (∀ (β : Ordinal.{u}) (hβ : β < κ.ord),
      nerveIicEdge (α := κ.ord) (β := ⟨β, Set.mem_Iic.2 hβ.le⟩)
        (γ := ⟨Order.succ β, Set.mem_Iic.2 (Order.succ_le_of_lt hβ)⟩) (Order.le_succ β) ≫ d =
        SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J
          (d.app (op ⦋0⦌) (nerveIicVertex κ.ord ⟨β, Set.mem_Iic.2 hβ.le⟩))).edge) →
    (∀ (γ : Ordinal.{u}) (hγ : γ ≤ κ.ord), Order.IsSuccLimit γ →
      IsColimitDiagram ((nerveIicRightConeIso γ).hom ≫ nerveIicInclusion hγ ≫ d)) →
    IsSiteSheaf J (d.app (op ⦋0⦌) (nerveIicVertex κ.ord ⟨κ.ord, Set.mem_Iic.2 le_rfl⟩))

/-- The transfinite iteration `id ⟶ T_κ` is a left exact reflection onto the sheaves, provided its
values are sheaves (step (b)). -/
theorem exists_isLeftExactReflection_of_plusIterationIsSheaf {κ : Cardinal.{u}}
    (h : PlusIterationIsSheaf J κ) :
    ∃ θ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (presheaves C)).obj (presheaves C),
      IsLeftExactReflection (siteSheafProperty J) θ := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨D, hD⟩ := exists_isTransfinitePlus J κ.ord
  refine ⟨nerveIicEdge (α := κ.ord) (β := ⟨0, Set.mem_Iic.2 zero_le⟩)
    (γ := ⟨κ.ord, Set.mem_Iic.2 le_rfl⟩) (Subtype.mk_le_mk.2 zero_le) ≫ D, ?_, ?_, fun F ↦ ?_⟩
  · rw [← Category.assoc, nerveIicEdge_δ_one, SSet.const_comp, hD.zero, pointOfFunctor,
      SSet.yonedaEquiv_symm_zero]
  · have e : functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ nerveIicEdge (α := κ.ord)
        (β := ⟨0, Set.mem_Iic.2 zero_le⟩) (γ := ⟨κ.ord, Set.mem_Iic.2 le_rfl⟩)
        (Subtype.mk_le_mk.2 zero_le) ≫ D) = transfiniteStage D ⟨κ.ord, Set.mem_Iic.2 le_rfl⟩ := by
      rw [← Category.assoc, nerveIicEdge_δ_zero, SSet.const_comp, functorOfPoint,
        SSet.yonedaEquiv_const]
    rw [e]
    exact hD.isLeftExact κ.ord le_rfl
  · rw [Category.assoc, isLocalizationMorphism_iff_mem_arrowsInvertedBy]
    refine ⟨?_, hD.mem_arrowsInvertedBy F⟩
    rw [edgeTarget_nerveIicEdge_comp]
    exact h (D ≫ evalAtVertex F _) (fun β hβ ↦ hD.succ_evalAtVertex F β hβ)
      fun γ hγ hl ↦ hD.limit_evalAtVertex F γ hγ hl

/-- **Left exactness of sheafification from step (b)** (printed proof of HTT Proposition 6.2.2.7):
if the `κ`-th stage of the transfinite plus construction is always a sheaf, then the inclusion
`Shv(C) ⊆ P(C)` has a left exact left adjoint, namely `T_κ`. -/
theorem isLeftExactSheafification_of_plusIterationIsSheaf {κ : Cardinal.{u}}
    (h : PlusIterationIsSheaf J κ) : IsLeftExactSheafification J := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨θ, hθ⟩ := exists_isLeftExactReflection_of_plusIterationIsSheaf h
  obtain ⟨L, hL, hLex, -⟩ := hθ.exists_leftAdjoint (admitsFiniteColimits_presheaves_op C)
  exact ⟨L, hL, hLex⟩

/-- **HTT Proposition 6.2.2.7, reduced to step (b).** If step (b) holds at some cardinal, then
`Shv(C) ⊆ P(C)` is a topological reflective subcategory. -/
theorem isTopologicalReflectiveSubcategory_siteSheaves_of_plusIterationIsSheaf {κ : Cardinal.{u}}
    (h : PlusIterationIsSheaf J κ) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) :=
  isTopologicalReflectiveSubcategory_siteSheaves_of_isLeftExact
    (isLeftExactSheafification_of_plusIterationIsSheaf h)

/-- **HTT Proposition 6.2.2.17, reduced to step (b).** If step (b) of the printed proof of HTT
Proposition 6.2.2.7 holds for every Grothendieck topology on `C` at some cardinal, then Grothendieck
topologies on `C` correspond bijectively to topological strongly saturated classes in `P(C)`. -/
def topologyEquivTopologicalClassesOfPlusIterationIsSheaf
    (h : ∀ J : InfinityGrothendieckTopology C, ∃ κ : Cardinal.{u}, PlusIterationIsSheaf J κ) :
    InfinityGrothendieckTopology C ≃
      {W : Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) //
        IsTopologicalStronglySaturated.{u + 1, u} W} :=
  topologyEquivTopologicalClassesOfIsLeftExact fun J ↦
    (h J).elim fun _ hκ ↦ isLeftExactSheafification_of_plusIterationIsSheaf hκ

/-- A regular cardinal `κ` for which the sources and targets of all covering monomorphisms are
`κ`-compact; this is the choice of `κ` in the printed proof of HTT Proposition 6.2.2.7, condition
`(∗)`, via HTT Corollary 5.3.4.15. -/
theorem exists_isKappaCompactObject_coveringMonos :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∀ f ∈ coveringMonos J,
      IsKappaCompactObject.{u + 1, u, u} κ (edgeSource f) ∧
        IsKappaCompactObject.{u + 1, u, u} κ (edgeTarget f) := by
  let := small_coveringMonos J
  let I : Type u := Shrink.{u} (coveringMonos J) ⊕ Shrink.{u} (coveringMonos J)
  let F : I → (presheaves C) _⦋0⦌ := Sum.elim
    (fun f ↦ edgeSource ((equivShrink (coveringMonos J)).symm f).1)
    (fun f ↦ edgeTarget ((equivShrink (coveringMonos J)).symm f).1)
  obtain ⟨κ, hκ, h⟩ := exists_common_compact_cardinal_presheaves F
  refine ⟨κ, hκ, fun f hf ↦ ⟨?_, ?_⟩⟩
  · have := h (.inl (equivShrink (coveringMonos J) ⟨f, hf⟩))
    simpa only [F, Sum.elim_inl, Equiv.symm_apply_apply] using this
  · have := h (.inr (equivShrink (coveringMonos J) ⟨f, hf⟩))
    simpa only [F, Sum.elim_inr, Equiv.symm_apply_apply] using this

end

end HigherToposTheory
