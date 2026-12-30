module

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.CatInfinityRexKappaFilteredColimits
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfiniteDiagrams
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
# A non-constant `κ`-filtered diagram in `Cat_∞^{Rex(κ)}` (HTT Proposition 5.5.7.11)

For a regular cardinal `κ`, the shape is the nerve of the ordinals below `κ.ord`. It is
`κ`-filtered and has no terminal object. The diagram sends the ordinal `0` to the nerve of
`Fin 2` and every other ordinal to the nerve of `Fin 3`. The transition functor preserves all
suprema, so this is a diagram in `Cat_∞^{Rex(κ)}`. Proposition 5.5.7.11 gives it a colimit in
`Cat_∞^{Rex(κ)}` which remains a colimit in `Cat_∞`. It is instantiated at `ℵ₀` and `ℵ₁`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.KappaRightExactFilteredColimits
open scoped Simplicial

namespace HigherToposTheory.Examples.CatInfinityRexKappaFilteredColimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Nerves of complete lattices -/

private theorem hasKappaSmallColimits_iff_admits_local {C : SSet.{0}} {κ : Cardinal.{0}} :
    HasKappaSmallColimits C κ ↔
      AdmitsColimitsIndexedBy (kappaSmallShapes κ) C := by
  constructor
  · intro h K hK d
    obtain ⟨c, hc⟩ := h hK d
    let q := (simplicialUndercategoryVertexEquiv d
      ((simplicialUndercategoryIsoShared d).inv.app (op ⦋0⦌) c)).val
    have hq_base : simplicialJoinInl K (Δ[0] : SSet.{0}) ≫ q = d :=
      (simplicialUndercategoryVertexEquiv d _).property
    have hq_colim : IsColimitDiagram q := by
      rw [← isInfinityColimit_iff_isColimitDiagram d]
      exact (isInfinityColimit_iff_isColimitCocone d _).2 (by simpa using hc)
    exact ⟨q, hq_base, hq_colim⟩
  · intro h K hK d
    obtain ⟨q, hq_base, hq_colim⟩ := h hK d
    let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq_base⟩
    refine ⟨(simplicialUndercategoryIsoShared d).hom.app (op ⦋0⦌) c₀, ?_⟩
    exact (isInfinityColimit_iff_isColimitCocone d c₀).1
      ((isInfinityColimit_iff_isColimitDiagram d c₀).2 (by simpa [c₀] using hq_colim))

private theorem hasKappaSmallColimits_nerve (L : Type) [CompleteLattice L] (κ : Cardinal.{0}) :
    HasKappaSmallColimits (nerve L) κ := by
  refine hasKappaSmallColimits_iff_admits_local.2 fun K _ d ↦ ?_
  let m : L := sSup (Set.range (posetNerveEval d))
  have hLUB : IsLUB (Set.range (posetNerveEval d)) m := isLUB_sSup _
  let pt : (Δ[0] : SSet.{0}) ⟶ nerve L := SSet.const (nerveEquiv.symm m)
  have hp : ∀ k z, posetNerveEval d k ≤ posetNerveEval pt z := fun k _ ↦ by
    change posetNerveEval d k ≤ nerveEquiv (nerveEquiv.symm m)
    rw [Equiv.apply_symm_apply]
    exact hLUB.1 ⟨k, rfl⟩
  let q := (nervePosetJoinHomEquiv K (Δ[0] : SSet.{0}) L).symm ⟨(d, pt), hp⟩
  have hBase : simplicialRightConeDiagram.app K ≫ q = d := nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ q = pt := nervePosetJoinHomEquiv_symm_inr _
  refine ⟨q, hBase, (isColimitDiagram_nerve_iff q).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  change IsLUB (Set.range (posetNerveEval d)) (nerveEquiv (nerveEquiv.symm m))
  rw [Equiv.apply_symm_apply]
  exact hLUB

/-- The inclusion `{0 < 1} → {0 < 1 < 2}` of the endpoints. -/
private def endpoints : Fin 2 →o Fin 3 where
  toFun i := if i = 0 then 0 else 2
  monotone' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all

private def endpointsMap : nerve (Fin 2) ⟶ nerve (Fin 3) := nerveMap endpoints.monotone.functor

private theorem preserves_endpointsMap (κ : Cardinal.{0}) :
    PreservesKappaSmallColimits endpointsMap κ := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro K _ q hq
  have hLUB := (isColimitDiagram_nerve_iff q).1 hq
  apply (isColimitDiagram_nerve_iff _).2
  change IsLUB (Set.range (endpoints ∘ posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
    (endpoints (rightConeApex q))
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact endpoints.monotone (hLUB.1 ⟨k, rfl⟩)
  · rcases Fin.eq_zero_or_eq_succ (rightConeApex q) with h0 | ⟨a, ha⟩
    · rw [h0]
      exact Fin.zero_le y
    · have h1 : rightConeApex q = 1 := ha.trans (congrArg Fin.succ (Subsingleton.elim a 0))
      have hmem : ∃ k, posetNerveEval (simplicialRightConeDiagram.app K ≫ q) k = 1 := by
        by_contra h
        have hub : (0 : Fin 2) ∈
            upperBounds (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q))) := by
          rintro _ ⟨k, rfl⟩
          have := not_exists.1 h k
          omega
        have := hLUB.2 hub
        rw [h1] at this
        exact absurd this (by decide)
      obtain ⟨k, hk⟩ := hmem
      rw [h1]
      exact hy ⟨k, congrArg endpoints hk⟩

private theorem preserves_id (C : SSet.{0}) (κ : Cardinal.{0}) :
    PreservesKappaSmallColimits (𝟙 C) κ := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro _ _ q hq
  rwa [Category.comp_id]

/-! ### The edge of `Cat_∞^{Rex(κ)}` -/

private def twoObj : SmallQuasicategory.{0} := ⟨nerve (Fin 2), inferInstance⟩
private def threeObj : SmallQuasicategory.{0} := ⟨nerve (Fin 3), inferInstance⟩

private def endpointsEdge : (Δ[1] : SSet.{1}) ⟶ catInfinity.{0} :=
  ((catInfinity.edgeEquiv twoObj threeObj).symm endpointsMap).val

private theorem twoObj_ne_threeObj : twoObj ≠ threeObj := by
  intro h
  have h0 : (nerve (Fin 2)) _⦋0⦌ = (nerve (Fin 3)) _⦋0⦌ :=
    congrArg (fun X : SmallQuasicategory.{0} ↦ X.1 _⦋0⦌) h
  have h2 : Nat.card ((nerve (Fin 2)) _⦋0⦌) = 2 :=
    (Nat.card_congr nerveEquiv).trans (Nat.card_fin 2)
  have h3 : Nat.card ((nerve (Fin 3)) _⦋0⦌) = 3 :=
    (Nat.card_congr nerveEquiv).trans (Nat.card_fin 3)
  rw [h0, h3] at h2
  exact absurd h2 (by decide)

private theorem endpointsEdge_src :
    catInfinity.vertexEquiv (endpointsEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      twoObj := by
  let e := (catInfinity.edgeEquiv twoObj threeObj).symm endpointsMap
  let e' : CoherentNerveEdge
      (show catInfinitySimplicial.{0} from
        catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm twoObj))
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm threeObj)) :=
    ⟨e.val, e.property.1.trans (Equiv.apply_symm_apply _ twoObj).symm,
      e.property.2.trans (Equiv.apply_symm_apply _ threeObj).symm⟩
  have h :=
    (HigherToposTheory.ColimitPreservingSubcategoryCriteria.edgeOfCoherentNerveEdge e').src_eq
  change catInfinity.{0}.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv endpointsEdge) =
    catInfinity.vertexEquiv.symm twoObj at h
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h
  have hδ : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) =
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{1}) _⦋0⦌) := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  rw [hδ] at h
  simpa using congrArg catInfinity.vertexEquiv h

private theorem endpointsEdge_tgt :
    catInfinity.vertexEquiv (endpointsEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      threeObj := by
  let e := (catInfinity.edgeEquiv twoObj threeObj).symm endpointsMap
  let e' : CoherentNerveEdge
      (show catInfinitySimplicial.{0} from
        catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm twoObj))
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm threeObj)) :=
    ⟨e.val, e.property.1.trans (Equiv.apply_symm_apply _ twoObj).symm,
      e.property.2.trans (Equiv.apply_symm_apply _ threeObj).symm⟩
  have h :=
    (HigherToposTheory.ColimitPreservingSubcategoryCriteria.edgeOfCoherentNerveEdge e').tgt_eq
  change catInfinity.{0}.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv endpointsEdge) =
    catInfinity.vertexEquiv.symm threeObj at h
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h
  have hδ : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) =
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{1}) _⦋0⦌) := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  rw [hδ] at h
  simpa using congrArg catInfinity.vertexEquiv h

private theorem range_endpointsEdge_le (κ : Cardinal.{0}) :
    Subcomplex.range endpointsEdge ≤ catRexKappa.{0, 0} κ := by
  rw [catRexKappa, range_le_catInfinitySubcategory_iff]
  refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases j
    · change HasKappaSmallColimits (catInfinity.vertexEquiv
        (endpointsEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).1 κ
      rw [endpointsEdge_src]
      exact hasKappaSmallColimits_nerve (Fin 2) κ
    · change HasKappaSmallColimits (catInfinity.vertexEquiv
        (endpointsEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).1 κ
      rw [endpointsEdge_tgt]
      exact hasKappaSmallColimits_nerve (Fin 3) κ
  · obtain ⟨θ, hθ⟩ := stdSimplex.objEquiv.symm.surjective (SSet.yonedaEquiv e)
    have hle := θ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    have hθ_cases : θ = 𝟙 ⦋1⦌ ∨ ∃ j : Fin 2, θ = SimplexCategory.const ⦋1⦌ ⦋1⦌ j := by
      rcases Fin.eq_zero_or_eq_succ (θ.toOrderHom 0) with h0 | ⟨a, ha⟩
      · rcases Fin.eq_zero_or_eq_succ (θ.toOrderHom 1) with h1 | ⟨b, hb⟩
        · right; refine ⟨0, ?_⟩; apply SimplexCategory.Hom.ext; apply OrderHom.ext
          funext t; fin_cases t <;> assumption
        · left; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t
          fin_cases t
          · exact h0
          · exact hb.trans (congrArg Fin.succ (Subsingleton.elim b 0))
      · have ha' : θ.toOrderHom 0 = 1 := ha.trans (congrArg Fin.succ (Subsingleton.elim a 0))
        have h1 : θ.toOrderHom 1 = 1 := Fin.le_antisymm (Fin.le_last _) (ha' ▸ hle)
        right; refine ⟨1, ?_⟩; apply SimplexCategory.Hom.ext; apply OrderHom.ext
        funext t; fin_cases t
        · exact ha'
        · exact h1
    rcases hθ_cases with rfl | ⟨j, rfl⟩
    · have he_id : e = 𝟙 (Δ[1] : SSet.{1}) := SSet.yonedaEquiv.injective (by rw [← hθ]; rfl)
      rw [he_id, Category.id_comp]
      exact (catInfinity.edgeSatisfies_iff
        (R := fun _ _ F ↦ PreservesKappaSmallColimits F κ)
        ((catInfinity.edgeEquiv twoObj threeObj).symm endpointsMap)).2 (by
          rw [Equiv.apply_symm_apply]
          exact preserves_endpointsMap κ)
    · have he_const : e = SSet.const (stdSimplex.obj₀Equiv.symm j) := by
        apply SSet.yonedaEquiv.injective
        rw [← hθ]
        apply stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; fin_cases t <;> rfl
      rw [he_const, SSet.const_comp]
      have hC := catInfinity.edgeSatisfies_const
        (R := fun _ _ F ↦ PreservesKappaSmallColimits F κ)
        (catInfinity.vertexEquiv (endpointsEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)))
        (preserves_id _ κ)
      simpa only [Equiv.symm_apply_apply] using hC

/-! ### The diagram on the ordinals below `κ.ord` -/

/-- The nerve of the ordinals below `κ.ord`. -/
private abbrev shape (κ : Cardinal.{0}) : SSet.{1} := nerve (Set.Iio κ.ord)

private theorem small_shape (κ : Cardinal.{0}) : FunctorToTypes.Small.{0} (shape κ) := by
  let : Small.{0} (Set.Iio κ.ord) := small_Iio κ.ord
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{0} (ComposableArrows (Set.Iio κ.ord) n)
    apply small_of_injective
      (f := fun (x : ComposableArrows (Set.Iio κ.ord) n) (i : Fin (n + 1)) ↦ x.obj i)
    intro x y h
    exact ComposableArrows.ext (congrFun h) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The step function: `0 ↦ 0` and every other ordinal to `1`. -/
private def step (κ : Cardinal.{0}) : Set.Iio κ.ord →o Fin 2 where
  toFun a := if a.1 = 0 then 0 else 1
  monotone' a b hab := by
    by_cases ha : a.1 = 0
    · simp [ha]
    · have hb : b.1 ≠ 0 := fun hb ↦ ha (le_antisymm (le_of_le_of_eq hab hb) zero_le)
      simp [ha, hb]

private def stepMap (κ : Cardinal.{0}) : shape κ ⟶ (Δ[1] : SSet.{1}) where
  app n := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ step κ (x.obj i), fun _ _ h ↦ (step κ).monotone (leOfHom (x.map (homOfLE h)))⟩)

private def diagram (κ : Cardinal.{0}) :
    shape κ ⟶ (catRexKappa.{0, 0} κ : SSet.{1}) :=
  stepMap κ ≫ Subcomplex.lift endpointsEdge (range_endpointsEdge_le κ)

/-- The ordinal `a < κ.ord` as a vertex of the shape. -/
private def vertex (κ : Cardinal.{0}) (a : Set.Iio κ.ord) : (shape κ) _⦋0⦌ :=
  nerveEquiv.symm a

private theorem diagram_vertex (κ : Cardinal.{0}) (a : Set.Iio κ.ord) (j : Fin 2)
    (h : step κ a = j) :
    ((diagram κ).app (op ⦋0⦌) (vertex κ a)).1 =
      endpointsEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) := by
  have hs : (stepMap κ).app (op ⦋0⦌) (vertex κ a) = stdSimplex.obj₀Equiv.symm j := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    exact h
  exact congrArg (endpointsEdge.app (op ⦋0⦌)) hs

private theorem diagram_nonconstant (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    ∃ x y : (shape κ) _⦋0⦌,
      (diagram κ).app (op ⦋0⦌) x ≠ (diagram κ).app (op ⦋0⦌) y := by
  have h1 : (1 : Ordinal.{0}) < κ.ord := by
    have h := Cardinal.ord_le_ord.2 hκ.aleph0_le
    rw [Cardinal.ord_aleph0] at h
    exact lt_of_lt_of_le Ordinal.one_lt_omega0 h
  refine ⟨vertex κ ⟨0, lt_trans zero_lt_one h1⟩, vertex κ ⟨1, h1⟩, fun hEq ↦ ?_⟩
  have h := congrArg (fun z ↦ catInfinity.vertexEquiv z.1) hEq
  dsimp only at h
  rw [diagram_vertex κ _ 0 (by simp [step]), diagram_vertex κ _ 1 (by simp [step]),
    endpointsEdge_src, endpointsEdge_tgt] at h
  exact twoObj_ne_threeObj h

/-- Proposition 5.5.7.11 applied to the non-constant diagram. -/
private theorem exists_colimit (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    (∃ x y : (shape κ) _⦋0⦌,
      (diagram κ).app (op ⦋0⦌) x ≠ (diagram κ).app (op ⦋0⦌) y) ∧
    ∃ c : simplicialRightCone (shape κ) ⟶ (catRexKappa.{0, 0} κ : SSet.{1}),
      simplicialRightConeDiagram.app (shape κ) ≫ c = diagram κ ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ (catRexKappa.{0, 0} κ).ι) := by
  let := small_shape κ
  have hFilt : HigherToposTheory.IsKappaFiltered (shape κ) κ := isKappaFiltered_nerve_Iio hκ
  obtain ⟨hExists, hPreserves⟩ := catRexKappa_smallKappaFilteredColimits.{0} κ
  obtain ⟨c, hc, hcolim⟩ := hExists hFilt (diagram κ)
  exact ⟨diagram_nonconstant κ hκ, c, hc, hcolim, hPreserves hFilt c hcolim⟩

/-- `κ = ℵ₀`: an `ω`-chain. -/
example :=
  exists_colimit Cardinal.aleph0.{0} Cardinal.isRegular_aleph0

/-- `κ = ℵ₁`: an `ω₁`-chain. -/
example :=
  exists_colimit (Cardinal.aleph.{0} 1) Cardinal.isRegular_aleph_one

end

end HigherToposTheory.Examples.CatInfinityRexKappaFilteredColimits
