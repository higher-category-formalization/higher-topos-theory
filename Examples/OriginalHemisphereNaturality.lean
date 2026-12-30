module

import all HigherToposTheory.Chapter6.OriginalHemisphere.NativeFatBoundaryFactorization
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyReflection
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-! A degree-one example with a moving original section and retraction. -/

open CategoryTheory Limits MorphismProperty Opposite SSet HigherToposTheory
open HigherToposTheory.RelativeHomotopyBoundary
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples.OriginalHemisphereNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory

private abbrev fillsMonos (C : SSet.{1}) :=
  (monomorphisms SSet.{1}).rlp (terminal.from C)

private theorem extendProbe {C U V : SSet.{1}} (hC : fillsMonos C)
    (k : U ⟶ V) [Mono k] (f : U ⟶ C) : ∃ g : V ⟶ C, k ≫ g = f := by
  let s : CommSq f k (terminal.from C) (terminal.from V) := ⟨terminal.hom_ext _ _⟩
  let : s.HasLift := (hC k inferInstance).sq_hasLift s
  exact ⟨s.lift, s.fac_left⟩

private theorem fillsMonos_overcategory {K C : SSet.{1}} (hC : fillsMonos C) (p : K ⟶ C) :
    fillsMonos (simplicialOvercategory p) := by
  intro U V k hk
  let : Mono k := hk
  constructor
  intro f b sq
  let j := simplicialJoinBifunctor.map (k ×ₘ 𝟙 K)
  let : Mono j := simplicialJoin_map_mono _ _
  let f' := simplicialOvercategoryHomEquiv p U f
  obtain ⟨g, hg⟩ := extendProbe hC j f'.val
  have hp : simplicialJoinInr V K ≫ g = p := by
    have h := simplicialJoinInr_naturality k (𝟙 K)
    change simplicialJoinInr U K ≫ j = _ at h
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, hg]
    exact f'.property
  let g' := (simplicialOvercategoryHomEquiv p V).symm ⟨g, hp⟩
  refine ⟨⟨⟨g', ?_, terminal.hom_ext _ _⟩⟩⟩
  apply (simplicialOvercategoryHomEquiv p U).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_naturality]
  change j ≫ (simplicialOvercategoryHomEquiv p V g').val = f'.val
  rw [show (simplicialOvercategoryHomEquiv p V g').val = g from
    congrArg Subtype.val (Equiv.apply_symm_apply _ _), hg]

private theorem final_of_fillsMonos {C : SSet.{1}} (hC : fillsMonos C) (b : C _⦋0⦌) :
    IsFinal C b := by
  intro n f _
  exact extendProbe hC (boundary (n + 1)).ι f

private theorem limit_of_fillsMonos {K C : SSet.{1}} (hC : fillsMonos C)
    (q : simplicialJoin (Δ[0] : SSet.{1}) K ⟶ C) : IsLimitDiagram q :=
  final_of_fillsMonos (fillsMonos_overcategory hC _) _

private def constantSphere {C : SSet.{1}} [C.Quasicategory] (hC : fillsMonos C)
    (b : C _⦋0⦌) (i : ℕ) : SphereTruncation b i := by
  let w := overcategoryVertex (Edge.id b)
  let F := truncatedObjectProperty 0 (pointSlice C b)
  refine ⟨SSet.const b, SSet.comp_const _ _, limit_of_fillsMonos hC _, b,
    Edge.id b, ?_, w, Edge.id w, ?_⟩
  · rw [SSet.comp_const, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  · refine (isLocalizationMorphism_iff_isIso_precompose_edge F (Edge.id w)).2 ⟨?_, ?_⟩
    · exact ((isTruncatedObject_neg_two_iff_isFinal w).2
        (final_of_fillsMonos (fillsMonos_overcategory hC _) w)).mono (by decide)
    · intro v _
      have hv : IsIso (HomotopyCategory.homMk (Edge.id w)) := by
        rw [HomotopyCategory.homMk_id]
        infer_instance
      let := (isIso_eEdge_iff (Edge.id w)).2 hv
      exact isIso_preHom _ _

private theorem product_exists {C : SSet.{1}} (hC : fillsMonos C) (a b : C _⦋0⦌) :
    Nonempty (EvaluatedProduct a b) := by
  let : Mono (simplicialJoinInr (Δ[0] : SSet.{1}) pairShape) :=
    LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨q, hq⟩ := extendProbe hC (simplicialJoinInr (Δ[0] : SSet.{1}) pairShape) (pairDiagram a b)
  let k : (Δ[0] : SSet.{1}) ⟶ pairShape := coprod.inr
  let e := limitEvaluationEdge k ≫ q
  have he : stdSimplex.δ (0 : Fin 2) ≫ e = pointClass b := by
    change _ ≫ (limitEvaluationEdge k ≫ q) = _
    rw [← Category.assoc, pointJoinVertexEdge_target, Category.assoc, hq]
    exact coprod.inr_desc _ _
  let ev : Edge (C.δ 1 (SSet.yonedaEquiv e)) b :=
    ⟨SSet.yonedaEquiv e, rfl, by
      change C.δ 0 (SSet.yonedaEquiv e) = b
      rw [← stdSimplex.yonedaEquiv_δ_comp, he, SSet.yonedaEquiv_const]⟩
  exact ⟨⟨q, hq, limit_of_fillsMonos hC q, _, ev, Equiv.symm_apply_apply _ _⟩⟩

private theorem walking_fillsMonos : fillsMonos coherentIso.{1} := by
  intro A B k hk
  exact coherentIso.rlp_terminal_from k hk

/-- Both short edges of the supplied triangle connect distinct vertices.
The exact factorization uses the degree-one sphere, the actual product
over the moving edge and the degree-zero equator. -/
example :
    coherentIso.x₀.{1} ≠ coherentIso.x₁ ∧
    let σ := coherentIso.homInvId.{1}
    let e := triangleEdgeInSlice σ
    ∃ (τ : SphereTruncation (overcategoryVertex coherentIso.inv.{1}) 1)
      (P : BoundarySourceProduct e τ) (υ : SphereTruncation (overcategoryVertex e) 0)
      (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ fatHemisphereSourceInSlice e 0)
      (t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable (overcategoryVertex υ.evaluation)),
      nativeBoundaryRepresentableMap e 0 τ P υ = s ≫ fatHemisphereRestrictionInSlice e 0 ≫ t := by
  refine ⟨?_, ?_⟩
  · decide
  let e := triangleEdgeInSlice coherentIso.homInvId.{1}
  have hD := fillsMonos_overcategory walking_fillsMonos (pointClass coherentIso.x₀.{1})
  have hB := fillsMonos_overcategory hD (pointClass (overcategoryVertex coherentIso.inv.{1}))
  let τ := constantSphere hD (overcategoryVertex coherentIso.inv.{1}) 1
  obtain ⟨P⟩ := product_exists hB (overcategoryVertex τ.evaluation) (overcategoryVertex e)
  let υ := constantSphere hB (overcategoryVertex e) 0
  obtain ⟨s, t, _, _, w⟩ := exists_nativeBoundaryFatFactorization e 0 τ P υ
  exact ⟨τ, P, υ, s, t, w⟩

end

end HigherToposTheory.Examples.OriginalHemisphereNaturality
