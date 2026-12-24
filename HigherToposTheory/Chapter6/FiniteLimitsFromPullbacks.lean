module

public import HigherToposTheory.Chapter6.PullbackObjects

import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter6.LeftExactLocalizations.TerminalCriterion
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Finite limits from final objects and pullbacks

Let `C` be an ∞-category with finite limits and let `P` be a class of objects of `C`, closed under
equivalence.

* `isStableUnderFiniteLimits_of_isFinal_of_isPullbackObject`: if `P` contains the final objects and
  the pullbacks of its objects, then it is stable under finite limits.
* `IsStableUnderFiniteLimits.prop_of_isFinal`: conversely, a class which is stable under finite
  limits contains the final objects.

This is [HTT Corollary 4.4.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=314) for the
inclusion of a full subcategory. The full subcategory on `P` has a final object and pullbacks and
its inclusion preserves them, so it has all finite limits and its inclusion preserves them.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-- Every vertex of `Δ¹ × Δ¹` other than the last one lies in the base of the pushout cone. -/
private theorem exists_horn_vertex {i j : Fin 2} (h : (i, j) ≠ (1, 1)) :
    ∃ k : (Λ[2, 0] : SSet.{u}) _⦋0⦌, horn20RightConeIsoSquare.hom.app (op ⦋0⦌)
      ((simplicialJoinInl (Λ[2, 0] : SSet.{u}) Δ[0]).app (op ⦋0⦌) k) = squareShapeVertex i j := by
  let w := horn20RightConeIsoSquare.inv.app (op ⦋0⦌) (squareShapeVertex.{u} i j)
  have hw : horn20RightConeIsoSquare.hom.app (op ⦋0⦌) w = squareShapeVertex i j :=
    ConcreteCategory.congr_hom (congr_app horn20RightConeIsoSquare.inv_hom_id (op ⦋0⦌)) _
  rcases simplicialJoin_vertex_mem_range _ _ w with ⟨k, hk⟩ | ⟨y, hy⟩
  · exact ⟨k, (congrArg _ hk).trans hw⟩
  · exfalso
    have h₁ := ConcreteCategory.congr_hom
      (congr_app horn20RightConeIsoSquare_hom_inr.{u} (op ⦋0⦌)) y
    have h₂ : squareIsoNerve.hom.app (op ⦋0⦌) (squareShapeVertex.{u} i j) =
        (SSet.const ((Functor.const _).obj (⟨(1, 1)⟩ : SquarePoset.{u})) :
          (Δ[0] : SSet.{u}) ⟶ _).app (op ⦋0⦌) y := by
      rw [← h₁, ← hw, ← hy]
      rfl
    have h₃ := congrArg (fun F : ComposableArrows SquarePoset.{u} 0 ↦ (F.obj 0).down) h₂
    exact h h₃

/-- The identification of `Δ¹ × Δ¹` with its opposite reverses both coordinates. -/
private theorem squareOpIso_vertex (i j : Fin 2) :
    squareOpIso.{u}.inv.app (op ⦋0⦌) (squareShapeVertex i j) =
      opObjEquiv.symm (squareShapeVertex i.rev j.rev) := by
  have h (i : Fin 2) : (stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      opObjEquiv.symm (stdSimplex.obj₀Equiv.symm i.rev) := by
    apply opObjEquiv.injective
    rw [SSet.stdSimplex.opIso_inv_app_hom_apply, Equiv.apply_symm_apply]
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  exact Prod.ext (h i) (h j)

/-- Every square has sides. -/
private theorem exists_isSquareWithSides (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    ∃ (x a b c : C _⦋0⦌) (xa : Edge x a) (xb : Edge x b) (ac : Edge a c) (bc : Edge b c),
      IsSquareWithSides s xa xb ac bc := by
  let F := Edge.mk' (SSet.yonedaEquiv (MonoidalClosed.curry s))
  have h := isSquareWithSides_uncurry_edge F
  have hF : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm F.edge) = s := by
    rw [SSet.Edge.mk'_edge, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
  rw [hF] at h
  exact ⟨_, _, _, _, _, _, _, _, h⟩

variable [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}

/-- Pushouts in the opposite of a full subcategory which is stable under pullbacks. -/
private theorem exists_pushout_op (hC : AdmitsFiniteColimits C.op)
    (hP : ∀ {a b c x : C _⦋0⦌} {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c}
      {ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c}, IsPullbackObject φ ψ x →
        P (HomotopyCategory.mk a) → P (HomotopyCategory.mk b) → P (HomotopyCategory.mk c) →
          P (HomotopyCategory.mk x))
    (p : (Λ[2, 0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}).op) :
    ∃ q : simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶
        (fullSubcategory C P : SSet.{u}).op,
      simplicialJoinInl (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ q = p ∧ IsColimitDiagram q ∧
        IsColimitDiagram (q ≫ opFunctor.map (fullSubcategory C P).ι) := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  let ι := (fullSubcategory C P).ι
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  have : Mono (opFunctor.map ι) := inferInstance
  obtain ⟨r, hr, hrc⟩ := hC (Λ[2, 0] : SSet.{u}) (p ≫ opFunctor.map ι)
  let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C.op := horn20RightConeIsoSquare.inv ≫ r
  have hs : IsPushoutSquare s := by
    rw [IsPushoutSquare, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact hrc
  let t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := opFunctor.preimage (squareOpIso.hom ≫ s)
  have hts : squareOpIso.inv ≫ opFunctor.map t = s := by
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  have ht : IsPullbackSquare t := (isPullbackSquare_iff_isPushoutSquare_op t).2 (hts.symm ▸ hs)
  -- The corners of `t` other than the cone point lie in the full subcategory.
  have hcorner {i j : Fin 2} (h : (i.rev, j.rev) ≠ (1, 1)) :
      P (HomotopyCategory.mk (t.app (op ⦋0⦌) (squareShapeVertex i j))) := by
    obtain ⟨k, hk⟩ := exists_horn_vertex.{u} h
    have h₁ : s.app (op ⦋0⦌) (squareShapeVertex i.rev j.rev) =
        opObjEquiv.symm (t.app (op ⦋0⦌) (squareShapeVertex i j)) := by
      rw [← hts]
      refine (congrArg ((opFunctor.map t).app (op ⦋0⦌)) (squareOpIso_vertex _ _)).trans ?_
      rw [Fin.rev_rev, Fin.rev_rev]
      rfl
    have h₂ : s.app (op ⦋0⦌) (squareShapeVertex i.rev j.rev) =
        (opFunctor.map ι).app (op ⦋0⦌) (p.app (op ⦋0⦌) k) := by
      rw [← hk]
      refine (ConcreteCategory.congr_hom (congr_app
        (Iso.hom_inv_id_assoc horn20RightConeIsoSquare.{u} r) (op ⦋0⦌)) _).trans ?_
      exact ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) k
    have h₃ : t.app (op ⦋0⦌) (squareShapeVertex i j) =
        ι.app (op ⦋0⦌) (opObjEquiv (p.app (op ⦋0⦌) k)) :=
      opObjEquiv.symm.injective (h₁.symm.trans h₂)
    rw [h₃]
    exact (mem_fullSubcategory_obj_zero P _).1 (opObjEquiv (p.app (op ⦋0⦌) k)).property
  have hcorner₀ : P (HomotopyCategory.mk (t.app (op ⦋0⦌) (squareShapeVertex 0 0))) := by
    obtain ⟨x, a, b, c, xa, xb, ac, bc, hsq⟩ := exists_isSquareWithSides t
    obtain ⟨h₀₀, h₁₀, h₀₁, h₁₁⟩ := hsq.corners
    rw [h₀₀]
    exact hP (ht.isPullbackObject hsq) (h₁₀ ▸ hcorner (by decide)) (h₀₁ ▸ hcorner (by decide))
      (h₁₁ ▸ hcorner (by decide))
  have hrange : Subcomplex.range t ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices _ _ fun z ↦ ?_
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective z.1
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective z.2
    obtain rfl : z = squareShapeVertex i j := Prod.ext hi.symm hj.symm
    by_cases h : (i.rev, j.rev) = (1, 1)
    · obtain rfl : i = 0 := by simpa using congrArg (Fin.rev ∘ Prod.fst) h
      obtain rfl : j = 0 := by simpa using congrArg (Fin.rev ∘ Prod.snd) h
      exact hcorner₀
    · exact hcorner h
  let t' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (fullSubcategory C P : SSet.{u}) := Subcomplex.lift t hrange
  have ht' : t' ≫ ι = t := Subcomplex.lift_ι _ _
  have ht'p : IsPullbackSquare t' :=
    isPullbackSquare_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) t' (ht'.symm ▸ ht)
  let q := horn20RightConeIsoSquare.{u}.hom ≫ squareOpIso.inv ≫ opFunctor.map t'
  have hq : q ≫ opFunctor.map ι = r := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ht', hts, Iso.hom_inv_id_assoc]
  refine ⟨q, ?_, (isPullbackSquare_iff_isPushoutSquare_op t').1 ht'p, hq.symm ▸ hrc⟩
  rw [← cancel_mono (opFunctor.map ι), Category.assoc, hq, hr]

private def emptyIsInitial : Limits.IsInitial (⊥_ SSet.{u}) := initialIsInitial

/-- Initial objects in the opposite of a full subcategory which contains the final objects. -/
private theorem exists_initial_op (hC : AdmitsFiniteColimits C.op)
    (h₀ : ∀ x : C _⦋0⦌, IsFinal C x → P (HomotopyCategory.mk x)) :
    ∃ q : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}).op,
      IsColimitDiagram q ∧ IsColimitDiagram (q ≫ opFunctor.map (fullSubcategory C P).ι) := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have : C.op.Quasicategory := quasicategory_op
  obtain ⟨x, hx⟩ := ((admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts C.op).1 hC).1
  have hx' : IsFinal C (opObjEquiv x) := by
    rwa [isFinal_iff_isInitial_op, Equiv.symm_apply_apply]
  let w : (fullSubcategory C P : SSet.{u}) _⦋0⦌ :=
    ⟨opObjEquiv x, (mem_fullSubcategory_obj_zero P _).2 (h₀ _ hx')⟩
  have hw : IsFinal (fullSubcategory C P : SSet.{u}) w := by
    rw [isFinal_iff_isLimitDiagram_empty] at hx' ⊢
    refine isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) _ ?_
    rw [SSet.const_comp]
    exact hx'
  have hv (y : (fullSubcategory C P : SSet.{u}).op _⦋0⦌) :
      SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫ SSet.const y) = y := by
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  refine ⟨SSet.const (opObjEquiv.symm w), ?_, ?_⟩
  · rw [isColimitDiagram_iff_isInitial_of_isInitial emptyIsInitial.{u}, hv]
    exact (isFinal_iff_isInitial_op w).1 hw
  · rw [isColimitDiagram_iff_isInitial_of_isInitial emptyIsInitial.{u}, SSet.const_comp,
      SSet.comp_const, SSet.yonedaEquiv_const]
    exact (isFinal_iff_isInitial_op _).1 hx'

omit [C.Quasicategory] in
/-- A full subcategory which is stable under finite limits contains the final objects. -/
theorem IsStableUnderFiniteLimits.prop_of_isFinal (hP : IsStableUnderFiniteLimits P) {x : C _⦋0⦌}
    (hx : IsFinal C x) : P (HomotopyCategory.mk x) := by
  let e : (⊥_ SSet.{u}) ≅ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    emptyIsInitial.{u}.uniqueUpToIso Subcomplex.isInitialBot
  have : (⊥_ SSet.{u}).Finite := finite_of_mono e.hom
  have h := hP (K := ⊥_ SSet.{u}) (SSet.const x) ((isFinal_iff_isLimitDiagram_empty x).1 hx)
    fun k ↦ (e.hom.app (op ⦋0⦌) k).2.elim
  have hv : (SSet.const x : simplicialLeftCone (⊥_ SSet.{u}) ⟶ C).app (op ⦋0⦌)
      (simplicialLeftConeVertex (⊥_ SSet.{u})) = x := by
    have h := (SSet.yonedaEquiv_comp (simplicialLeftConePoint.app (⊥_ SSet.{u}))
      (SSet.const x : simplicialLeftCone (⊥_ SSet.{u}) ⟶ C)).symm
    rw [SSet.comp_const, SSet.yonedaEquiv_const] at h
    exact h
  rwa [hv] at h

/-- **Finite limits from final objects and pullbacks** (HTT Corollary 4.4.2.4, for the objects of a
full subcategory). Let `C` have finite limits, and let `P` be a property of objects, invariant under
equivalence, which holds for the final objects and passes to pullbacks. Then `P` is stable under
finite limits. -/
theorem isStableUnderFiniteLimits_of_isFinal_of_isPullbackObject [P.IsClosedUnderIsomorphisms]
    (hC : AdmitsFiniteColimits C.op)
    (h₀ : ∀ x : C _⦋0⦌, IsFinal C x → P (HomotopyCategory.mk x))
    (hP : ∀ {a b c x : C _⦋0⦌} {φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c}
      {ψ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c}, IsPullbackObject φ ψ x →
        P (HomotopyCategory.mk a) → P (HomotopyCategory.mk b) → P (HomotopyCategory.mk c) →
          P (HomotopyCategory.mk x)) :
    IsStableUnderFiniteLimits P := by
  let W : SSet.{u} := fullSubcategory C P
  have : W.Quasicategory := fullSubcategory_quasicategory P
  have : W.op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  let ι : W ⟶ C := (fullSubcategory C P).ι
  obtain ⟨q₀, hq₀, hq₀ι⟩ := exists_initial_op hC h₀
  have hinit := (isColimitDiagram_iff_isInitial_of_isInitial emptyIsInitial.{u} q₀).1 hq₀
  have hW : AdmitsFiniteColimits W.op :=
    (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts W.op).2 ⟨⟨_, hinit⟩, fun p ↦ by
      obtain ⟨q, hq, hqc, -⟩ := exists_pushout_op hC hP p
      exact ⟨q, hq, hqc⟩⟩
  have hpush : PreservesPushouts (opFunctor.map ι) := by
    intro q hq
    obtain ⟨r, hr, hrc, hrι⟩ := exists_pushout_op hC hP (simplicialJoinInl _ _ ≫ q)
    exact isColimitDiagram_comp_of_base_eq _ hr.symm hq hrc hrι
  have hpres : PreservesInitialObjects (opFunctor.map ι) := by
    intro x hx
    have hv : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ≫
        SSet.const x) = x := by
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
    have hxc : IsColimitDiagram (SSet.const x : simplicialJoin (⊥_ SSet.{u}) Δ[0] ⟶ W.op) := by
      rwa [isColimitDiagram_iff_isInitial_of_isInitial emptyIsInitial.{u}, hv]
    have h := isColimitDiagram_comp_of_base_eq (opFunctor.map ι)
      (emptyIsInitial.{u}.hom_ext _ _) hxc hq₀ hq₀ι
    rwa [isColimitDiagram_iff_isInitial_of_isInitial emptyIsInitial.{u}, SSet.const_comp,
      SSet.comp_const, SSet.yonedaEquiv_const] at h
  have hfin : PreservesFiniteColimits (opFunctor.map ι) :=
    (preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts hW _).2
      ⟨hpres, hpush⟩
  have hclosed : IsKappaClosed W.op Cardinal.aleph0.{u} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
    intro K hK p
    let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
    exact (admitsFiniteColimits_iff_exists_isInfinityColimit W.op).1 hW K p
  have hι : IsLeftExact ι := (isKappaLeftExact_iff_op ι Cardinal.aleph0.{u}).2
    ((isRightExact_iff_preservesFiniteColimits hclosed _).2
      (fun {K} hK {c} hc ↦ letI := hK; hfin K c hc))
  have h := isStableUnderFiniteLimits_essentialImageProperty hW hι
    (isFullyFaithful_fullSubcategory_ι P)
  have he : essentialImageProperty ι = P := by
    ext y
    constructor
    · rintro ⟨w, ⟨i⟩⟩
      exact P.prop_of_iso i ((mem_fullSubcategory_obj_zero P _).1
        (HomotopyCategory.objEquiv w).property)
    · intro hy
      exact ⟨HomotopyCategory.mk ⟨HomotopyCategory.objEquiv y,
        (mem_fullSubcategory_obj_zero P _).2 hy⟩, ⟨Iso.refl _⟩⟩
  rwa [he] at h

end

end HigherToposTheory
