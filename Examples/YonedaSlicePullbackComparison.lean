module

import HigherToposTheory.Chapter6.YonedaLeftExactAt
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
The supplied square in the walking isomorphism has two moving legs. We apply
the functor that exchanges its two objects and check the component of the
comparison in the literal slice over the resulting source point. The limit
proof uses boundary extension as in the walking-isomorphism examples for
universal colimits.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.Examples

open IntervalCorrespondence (intervalFace intervalEdge)

universe u

noncomputable section

private abbrev J := SSet.coherentIso.{u+1}
private abbrev I := (Δ[1] : SSet.{u+1})

private theorem extends_in_walkingIso {A B : SSet.{u+1}} (i : A ⟶ B) [Mono i] (f : A ⟶ J) :
    ∃ g : B ⟶ J, i ≫ g = f := by
  have sq : CommSq f i (terminal.from J) (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (coherentIso.rlp_terminal_from i inferInstance).sq_hasLift sq |>.exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem walkingIso_limit {K : SSet.{u+1}} (c : simplicialLeftCone K ⟶ J) :
    IsLimitDiagram c := by
  change IsInfinityLimit _ _
  intro n f _
  let d := simplicialJoinInr Δ[0] K ≫ c
  let i := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u+1}).Subcomplex).ι
  let j := simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)
  let : Mono j := simplicialJoin_map_mono i (𝟙 K)
  let k := simplicialOvercategoryHomEquiv d (∂Δ[n + 1]) f
  obtain ⟨r, hr⟩ := extends_in_walkingIso j k.val
  have hBase : simplicialJoinInr Δ[n + 1] K ≫ r = d := by
    have hj : simplicialJoinInr (∂Δ[n + 1]) K ≫ j = simplicialJoinInr Δ[n + 1] K :=
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality i (𝟙 K)).trans (Category.id_comp _)
    rw [← hj, Category.assoc, hr]
    exact k.property
  let r' := (simplicialOvercategoryHomEquiv d (Δ[n + 1] : SSet.{u+1})).symm ⟨r, hBase⟩
  refine ⟨r', (simplicialOvercategoryHomEquiv d _).injective (Subtype.ext ?_)⟩
  rw [simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
  exact hr

private theorem walkingIso_pullbacks : IsCartesianFibration (arrowEndpoint J.{u} 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro d
  let i := simplicialJoinInr (Δ[0] : SSet.{u+1}) (Λ[2, 2] : SSet.{u+1})
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨q, hq⟩ := extends_in_walkingIso i d
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact walkingIso_limit q

private def movingSquare : I.{u} ⊗ I.{u} ⟶ J.{u} :=
  (SSet.coherentIso.homEquivVertices _).symm fun v ↦
    if stdSimplex.obj₀Equiv v.1 = stdSimplex.obj₀Equiv v.2 then WalkingIso.zero else WalkingIso.one

private def exchange : J.{u} ⟶ J.{u} :=
  (SSet.coherentIso.homEquivVertices _).symm fun v ↦
    if v.obj 0 = WalkingIso.zero then WalkingIso.one else WalkingIso.zero

private abbrev e := curry movingSquare.{u}
private abbrev f := e.{u} ≫ arrowEndpoint J.{u} 1

set_option backward.isDefEq.respectTransparency false in
/-- A nonconstant supplied leg and a comparison for that square at its
specified slice object, after applying the exchange functor. -/
example :
    edgeEndpointPoint f.{u} 0 ≠ edgeEndpointPoint f.{u} 1 ∧
    ∃ (g : fixedTargetArrowFiber (edgeEndpointPoint f.{u} 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint f.{u} 0))
      (g' : fixedTargetArrowFiber (edgeEndpointPoint (f.{u} ≫ exchange) 1) ⟶
        fixedTargetArrowFiber (edgeEndpointPoint (f.{u} ≫ exchange) 0))
      (G : (arrowPullbackCorrespondence f.{u}).Cylinder
        (g ≫ (arrowPullbackCorrespondence f.{u}).sourceInclusion)
        (arrowPullbackCorrespondence f.{u}).targetInclusion)
      (T : fixedTargetArrowFiber (edgeEndpointPoint f.{u} 1) ⊗ I.{u} ⟶
        fixedTargetArrowFiber (edgeEndpointPoint (f.{u} ≫ exchange) 0))
      (x : (fixedTargetArrowFiber (edgeEndpointPoint f.{u} 1)) _⦋0⦌),
      intervalEdge x ≫ G.hom ≫ pullback.fst (arrowEndpoint J.{u} 1) f.{u} = e.{u} ∧
      intervalFace _ 0 ≫ T = g ≫ arrowEndpointSliceMap f.{u} exchange 0 ∧
      intervalFace _ 1 ≫ T = arrowEndpointSliceMap f.{u} exchange 1 ≫ g' ∧
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (intervalEdge x ≫ T)))) ∧
      IsLimitDiagram (arrowCoherentSquare e.{u} ≫ exchange) := by
  constructor
  · intro h
    have h' := congrArg SSet.yonedaEquiv h
    rw [pullbackSquare_vertex e 1 0, pullbackSquare_vertex e 1 1, uncurry_curry] at h'
    have he := congrArg (fun v : J.{u} _⦋0⦌ ↦ v.obj 0) h'
    change SSet.coherentIso.homEquivVertices _ movingSquare
      (squareShapeVertex 1 0) = SSet.coherentIso.homEquivVertices _ movingSquare
      (squareShapeVertex 1 1) at he
    rw [movingSquare, Equiv.apply_symm_apply] at he
    change (if (1 : Fin 2) = 0 then WalkingIso.zero else WalkingIso.one) =
      (if (1 : Fin 2) = 1 then WalkingIso.zero else WalkingIso.one) at he
    exact Bool.noConfusion (congrArg WalkingIso.equivBool (by simpa using he))
  have hc : IsCartesianEdge (arrowEndpoint J.{u} 1) e.{u} :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (walkingIso_limit _)
  obtain ⟨g, G, x, _, hx⟩ := exists_arrowPullbackFunctor_with_component walkingIso_pullbacks e rfl hc
  obtain ⟨g', G', hG'⟩ := exists_arrowPullbackFunctor walkingIso_pullbacks (f ≫ exchange)
  obtain ⟨T, h₀, h₁, hT⟩ := exists_arrowSlicePullbackComparison walkingIso_pullbacks f exchange G G' hG'
  have hAt := hT x
  rw [hx] at hAt
  have hLimit : IsLimitDiagram (arrowCoherentSquare e ≫ exchange) := walkingIso_limit _
  refine ⟨g, g', G, T, x, hx, h₀, h₁, ?_, hLimit⟩
  exact hAt.2 hLimit

end

end HigherToposTheory.Examples
