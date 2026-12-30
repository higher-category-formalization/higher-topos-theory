module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.RelativeSymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.RelativeSymmetricUnit
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonRelativeEdge
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction

/-!
# The descended symmetric unit on each edge

The two tips of the twisted walking arrow are exactly its identity arrows.
Use relative normalization with stationary tips to obtain a transformation
along each edge, with equality in the original strict identity fibers. No
compatibility of the chosen edge lifts on higher cells is asserted.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {K C : SSet.{u}}

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

private theorem vertices_eq_boundary :
    ∃ i : (Functor.const _).obj ((Δ[1] : SSet.{u}) _⦋0⦌) ≅ (∂Δ[1] : SSet.{u}),
      i.hom ≫ (boundary 1).ι = identityIndex Δ[1] := by
  have h : Subcomplex.range (identityIndex (Δ[1] : SSet.{u})) ≤ boundary 1 := by
    intro d
    rintro _ ⟨a, rfl⟩
    change ¬ Function.Surjective (stdSimplex.asOrderHom ((identityIndex Δ[1]).app d a))
    intro e
    obtain ⟨j, hj⟩ := e 0
    obtain ⟨k, hk⟩ := e 1
    change (stdSimplex.objEquiv a).toOrderHom 0 = 0 at hj
    change (stdSimplex.objEquiv a).toOrderHom 0 = 1 at hk
    exact zero_ne_one (hj.symm.trans hk)
  let i := Subcomplex.lift _ h
  have hi : i ≫ (boundary 1).ι = identityIndex Δ[1] := Subcomplex.lift_ι _ h
  have he (a : Fin 2) :
      (SSet.yonedaEquiv (X := (Functor.const _).obj ((Δ[1] : SSet.{u}) _⦋0⦌))).symm
        (SSet.yonedaEquiv (X := (Δ[1] : SSet.{u})) (stdSimplex.δ a)) ≫ i = boundary.ι a := by
    apply (cancel_mono (boundary 1).ι).1
    rw [Category.assoc, hi, boundary.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, (Δ[1] : SSet.{u}).map_id]
    rfl
  have : Mono i := mono_of_mono_fac hi
  have : Epi i := ⟨fun f g e ↦ boundary.hom_ext fun a ↦ by rw [← he, Category.assoc, e,
    Category.assoc]⟩
  have := isIso_of_mono_of_epi i
  exact ⟨asIso i, hi⟩

private theorem extends_identityIndex_one {a : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C}
    (h : ExtendsCutNormalizations (boundary 1).ι a) :
    ExtendsCutNormalizations (identityIndex Δ[1]) a := by
  obtain ⟨i, hi⟩ := vertices_eq_boundary.{u}
  intro H hH
  have h' := hH.restrict i.inv
  rw [← Category.assoc, ← Functor.whiskerLeft_comp, ← hi, i.inv_hom_id_assoc] at h'
  obtain ⟨G, hG, hg⟩ := h _ h'
  refine ⟨G, hG, ?_⟩
  rw [← hi, Functor.whiskerLeft_comp, comp_whiskerRight, Category.assoc, hg,
    ← Category.assoc, ← comp_whiskerRight, ← Functor.whiskerLeft_comp, i.hom_inv_id]
  change 𝟙 _ ▷ Δ[1] ≫ H = H
  rw [id_whiskerRight, Category.id_comp]

variable {Z E : K ⟶ C}

private theorem restricted_projections (s : Δ[0] ⟶ comparisonEnd Z E) (i : Δ[1] ⟶ K) :
    (tw i ≫ mappingEndDiagram s) ≫ twistedArrowSource C = twistedArrowSource Δ[1] ≫ i ≫ Z ∧
    (tw i ≫ mappingEndDiagram s) ≫ twistedArrowTarget C =
      twistedArrowTarget Δ[1] ≫ opFunctor.map (i ≫ E) := by
  obtain ⟨a, hz, he, rfl⟩ := pointLift s
  rw [mappingEndDiagram_point]
  constructor
  · rw [Category.assoc, hz, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Z) (twistedMap_source i)
  · rw [Category.assoc, he, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ opFunctor.map E) (twistedMap_target i)

private theorem identityFiber_eq {T : SSet.{u}} (s : Δ[0] ⟶ comparisonEnd Z E) (i : T ⟶ K)
    (t : Δ[0] ⟶ comparisonEnd (i ≫ Z) (i ≫ E)) (a : T _⦋0⦌)
    (h : MappingEnd.edgeAt t (Edge.id a).edge =
      MappingEnd.edgeAt s (Edge.id (i.app (op ⦋0⦌) a)).edge) :
    t ≫ comparisonEndIdentityFiber (i ≫ Z) (i ≫ E) a =
      s ≫ comparisonEndIdentityFiber Z E (i.app (op ⦋0⦌) a) := by
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    have he := (comparisonEndIdentityFiber_edge (i ≫ Z) (i ≫ E) a t).trans
      (h.trans (comparisonEndIdentityFiber_edge Z E _ s).symm)
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp] at he
    exact he
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

variable [C.Quasicategory]

/-- Arbitrary prescribed boundary paths extend along each edge of this section. -/
theorem extendsCutNormalizations_edge (s : Δ[0] ⟶ comparisonEnd Z E) (i : Δ[1] ⟶ K) :
    ExtendsCutNormalizations (boundary 1).ι (tw i ≫ mappingEndDiagram s) :=
  extendsCutNormalizations_stdSimplex_one (restricted_projections s i).1
    (restricted_projections s i).2

/-- Read back a genuine transformation along any edge, preserving the two
identity labels of the original section strictly. The homotopy is to the
restriction of the section itself. -/
theorem exists_edge_identity_lift (s : Δ[0] ⟶ comparisonEnd Z E) (i : Δ[1] ⟶ K) :
    ∃ (q : Δ[0] ⟶ comparisonEnd (i ≫ Z) (i ≫ E))
      (p : Δ[0] ⟶ RightTransformations (i ≫ Z) (i ≫ E)),
      mappingEndDiagram q = tw i ≫ mappingEndDiagram s ∧
      Nonempty (SSet.Homotopy (p ≫ rightTransformationsToEnd (i ≫ Z) (i ≫ E)) q) ∧
      ∀ a, (p ≫ rightTransformationsToEnd (i ≫ Z) (i ≫ E)) ≫
          comparisonEndIdentityFiber (i ≫ Z) (i ≫ E) a =
        s ≫ comparisonEndIdentityFiber Z E (i.app (op ⦋0⦌) a) ∧
        MappingEnd.edgeAt (p ≫ rightTransformationsToEnd (i ≫ Z) (i ≫ E)) (Edge.id a).edge =
        MappingEnd.edgeAt s (Edge.id (i.app (op ⦋0⦌) a)).edge := by
  obtain ⟨H, h, hr⟩ := exists_stationary_normalization _
    (extends_identityIndex_one (extendsCutNormalizations_edge s i))
  obtain ⟨h₀, h₁⟩ := restricted_projections s i
  obtain ⟨p, hp, ha⟩ := exists_strict_identity_lift _ h₀ h₁ h hr
  refine ⟨_, p, mappingEndDiagram_point _ _ _, hp, fun b ↦ ?_⟩
  suffices e : MappingEnd.edgeAt (p ≫ rightTransformationsToEnd (i ≫ Z) (i ≫ E)) (Edge.id b).edge =
      MappingEnd.edgeAt s (Edge.id (i.app (op ⦋0⦌) b)).edge from ⟨identityFiber_eq s i _ b e, e⟩
  rw [ha, ← Edge.map_id, Edge.map_edge]
  obtain ⟨a, hz, he, rfl⟩ := pointLift s
  rw [mappingEndDiagram_point, mappingEndPoint_edgeAt]
  rfl

namespace ProductAdjointFamily

variable {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
  (x : C _⦋0⦌) (c : CartesianProductInterchange mul)

local notation "R" => F.exponential x
local notation "L" => oppositeExponential (F.exponential x)
local notation "D" => (L ≫ R)

/-- The same descended section works on every edge. Both the local
transformations and the conditional global unit have its exact labels.
Only the relative problems in dimensions at least two for this *one*
section are needed in the global implication. -/
theorem exists_symmetricUnit_edge_lifts :
    ∃ s : Δ[0] ⟶ comparisonEnd (𝟙 C) D,
      (∀ a, F.SymmetricUnitTriangles x c a (MappingEnd.edgeAt s (Edge.id a).edge)) ∧
      (∀ i : Δ[1] ⟶ C, ∃ p : Δ[0] ⟶ RightTransformations (i ≫ 𝟙 C) (i ≫ D),
        let t := p ≫ rightTransformationsToEnd (i ≫ 𝟙 C) (i ≫ D)
        ∀ a, t ≫ comparisonEndIdentityFiber (i ≫ 𝟙 C) (i ≫ D) a =
            s ≫ comparisonEndIdentityFiber (𝟙 C) D (i.app (op ⦋0⦌) a) ∧
          F.SymmetricUnitTriangles x c (i.app (op ⦋0⦌) a) (MappingEnd.edgeAt t (Edge.id a).edge)) ∧
      ((∀ (n : ℕ) (i : Δ[n+2] ⟶ C), ExtendsCutNormalizations (boundary (n+2)).ι
          (tw i ≫ mappingEndDiagram s)) →
        IsQuasicategoryLeftAdjoint L R ∧ ∃ η : AdjunctionUnitTransformation L R, η.IsUnit ∧
          ∀ a, (η.component a).edge = MappingEnd.edgeAt s (Edge.id a).edge ∧
            F.SymmetricUnitTriangles x c a (η.component a).edge) := by
  obtain ⟨d⟩ := exists_endStraightening (𝟙 C) D
  obtain ⟨s, _, _, hs, _, hbs, _, solve⟩ := F.exists_symmetricUnit_relative_problem x c d
  refine ⟨s, hs, fun i ↦ ?_, fun higher ↦ ?_⟩
  · obtain ⟨_, p, _, _, h⟩ := exists_edge_identity_lift s i
    refine ⟨p, fun a ↦ ⟨(h a).1, ?_⟩⟩
    rw [(h a).2]
    exact hs _
  · have h : ∀ (n : ℕ) (i : Δ[n+1] ⟶ C), ExtendsCutNormalizations (boundary (n+1)).ι
        (tw i ≫ mappingEndDiagram s) := by
      rintro (_ | n) i
      · exact extendsCutNormalizations_edge s i
      · exact higher n i
    obtain ⟨p, _, _, _, hl, hu, ht, ha⟩ := solve s hbs h
    exact ⟨hl, unitOfRightTransformation p, hu, fun a ↦ ⟨ha a, ht a⟩⟩

end ProductAdjointFamily

end

end HigherToposTheory.WeakExponentialLimit
