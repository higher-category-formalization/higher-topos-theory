module

public import HigherToposTheory.Chapter6.LTopLimits
public import HigherToposTheory.Chapter6.ClassifierFiberEquivalences
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.InverseImageFunctors

/-!
# Classifying functors with values in `LTopᵒᵖ`

For an ∞-topos `X`, the functor `X ⟶ Cat∞ᵒᵖ` that classifies the Cartesian fibration
`Fun(Δ¹, X) ⟶ X` sends a morphism `U ⟶ V` to a functor equivalent to the pullback functor
`X_{/V} ⟶ X_{/U}`. This is the inverse image functor of an étale geometric morphism, so the
classifying functor factors through `LTopᵒᵖ` (`IsInfinityTopos.factorsThroughLTopOp`). This is the
functor `Xᵒᵖ ⟶ LTop` in the proof of HTT Proposition 6.3.5.14.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open EtaleSliceFibration (isCartesianFibration_targetEval isInfinityTopos_targetEvalFiber
  exists_etaleGeometricMorphism_arrowPullback)

open LeftExactInfinityCategories

noncomputable section

/-- An edge of `Cat∞` between ∞-topoi lies in `LTop` if its functor preserves small colimits and
finite limits. -/
theorem edge_mem_LTop {x y : largeCatInfinity.{u} _⦋0⦌} (e : Edge x y)
    (hx : x ∈ LTop.{u}.obj (op ⦋0⦌)) (hy : y ∈ LTop.{u}.obj (op ⦋0⦌))
    (h : IsLTopMorphism.{u} (edgeFunctor e)) : e.edge ∈ LTop.{u}.obj (op ⦋1⦌) := by
  obtain ⟨τ, rfl, rfl⟩ := e
  exact (mem_LTop_edge_iff τ).2 ⟨(mem_LTop_vertex_iff _).1 hx, (mem_LTop_vertex_iff _).1 hy, h⟩

/-- Every edge of the universe lift of `S` is the lift of an edge of `S`. -/
theorem exists_eq_uliftEdge {S : SSet.{v}} {s t : S _⦋0⦌}
    (a : Edge (X := (SSet.uliftFunctor.{v + 1, v}).obj S) (ULift.up s) (ULift.up t)) :
    ∃ e : (Δ[1] : SSet.{v}) ⟶ S, edgeVertex e 0 = s ∧ edgeVertex e 1 = t ∧
      a.edge = ULift.up (SSet.yonedaEquiv e) := by
  let e := SSet.yonedaEquiv.symm (show S _⦋1⦌ from a.edge.down)
  have he : SSet.yonedaEquiv e = a.edge.down := Equiv.apply_symm_apply _ _
  have hδ (i j : Fin 2) (hij : j = i.rev) : edgeVertex e j = S.δ i a.edge.down := by
    subst hij
    rw [← he]
    refine Eq.trans ?_ (NatTrans.naturality_apply e (SimplexCategory.δ i).op _)
    refine congrArg (e.app (op ⦋0⦌)) ?_
    apply stdSimplex.objEquiv.injective
    ext j
    fin_cases i <;> fin_cases j <;> rfl
  exact ⟨e, (hδ 1 0 rfl).trans (congrArg ULift.down a.src_eq),
    (hδ 0 1 rfl).trans (congrArg ULift.down a.tgt_eq), ULift.ext he.symm⟩

/-- A map to `Cat∞ᵒᵖ`, in the model `ambientOppositeCatInfinity`, factors through `LTopᵒᵖ`. -/
@[expose] def FactorsThroughLTopOp {T : SSet.{u + 2}}
    (χ : T ⟶ ambientOppositeCatInfinity.{u + 1}) : Prop :=
  ∃ χ' : T ⟶ (LTop.{u}.op : SSet.{u + 2}),
    χ' ≫ LTop.{u}.op.ι ≫ catInfinity.oppositeIso.{u + 1}.hom = χ

/-! ### The slices of an ∞-topos -/

/-- **HTT Remark 6.3.5.10.** Let `X` be an ∞-topos. Every functor which classifies the target
fibration `Fun(Δ¹, X) ⟶ X` takes values in `LTopᵒᵖ`: its value at `U` is equivalent to the ∞-topos
`X_{/U}`, and its value on `α : U ⟶ V` to the inverse image functor `α^* : X_{/V} ⟶ X_{/U}`. -/
theorem IsInfinityTopos.factorsThroughLTopOp {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X)
    {χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj X ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hχ : ClassifiesCartesianFibration (arrowEndpoint X 1) χ) : FactorsThroughLTopOp χ := by
  have := hX.quasicategory_ambient
  have hC := isCartesianFibration_targetEval hX
  have : InnerFibration (arrowEndpoint X 1) := hC.innerFibration
  have (C : SmallQuasicategory.{u + 1}) : C.1.Quasicategory := C.2
  let ψ := χ ≫ catInfinity.oppositeIso.{u + 1}.inv
  have hψ : ψ ≫ catInfinity.oppositeIso.{u + 1}.hom = χ := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨w, hw, h⟩ := ClassifiesCartesianFibration.exists_fiberEquivalences_op (hψ.symm ▸ hχ)
  have (x : (Δ[0] : SSet.{u + 1}) ⟶ X) : (pullback (arrowEndpoint X 1) x).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (arrowEndpoint X 1) _)
  have hvert (s : X _⦋0⦌) : opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up s)) ∈ LTop.{u}.obj (op ⦋0⦌) :=
    (mem_LTop_vertex_iff _).2
      (isInfinityTopos_of_categoricalEquivalence (hw s) (isInfinityTopos_targetEvalFiber hX s))
  have hedge {s t : X _⦋0⦌}
      (a : Edge (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj X) (ULift.up s) (ULift.up t)) :
      opObjEquiv (ψ.app (op ⦋1⦌) a.edge) ∈ LTop.{u}.obj (op ⦋1⦌) := by
    obtain ⟨e, rfl, rfl, ha⟩ := exists_eq_uliftEdge a
    obtain ⟨g, hg⟩ :=
      (IntervalCorrespondence.ofEdge (arrowEndpoint X 1) e).exists_isAssociatedRight
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hC)
    obtain ⟨φ, rfl, -⟩ := exists_etaleGeometricMorphism_arrowPullback hX e hg
    have hφ : IsLTopMorphism.{u} φ.inverseImage :=
      ⟨(IsInverseImageFunctor.of_geometricMorphism φ).1,
        (IsInverseImageFunctor.of_geometricMorphism φ).2.preservesFiniteLimits⟩
    refine edge_mem_LTop (edgeOfOpEdge (a.map ψ)) (hvert _) (hvert _) ?_
    rw [← isLTopMorphism_comp_iff_of_categoricalEquivalence_left (hw (edgeVertex e 1))]
    exact (isLTopMorphism_iff_of_areHomotopic (h e _ hg a ha)).1
      (hφ.comp (isLTopMorphism_of_categoricalEquivalence (hw _)))
  refine ⟨SSet.Subcomplex.lift ψ ?_, ?_⟩
  · rintro ⟨n⟩ _ ⟨t, rfl⟩
    refine isVertexEdgeDetermined_op isVertexEdgeDetermined_LTop.{u} _ (fun i ↦ ?_) fun α ↦ ?_
    · rw [← NatTrans.naturality_apply]
      exact hvert _
    · rw [← NatTrans.naturality_apply]
      exact hedge (Edge.mk' (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj X) _)
  · rw [SSet.Subcomplex.lift_ι_assoc]
    exact hψ

end

end HigherToposTheory
