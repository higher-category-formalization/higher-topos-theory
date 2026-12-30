module

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter5.KappaRightExactSubcategoryColimits
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.FilteredDiagrams

/-!
# Concrete witnesses for `Cat_∞^{Rex(κ)} ⊆ Cat_∞` (HTT Proposition 5.5.7.11)

1. **Non-constant positive witness in `Cat_∞^{Rex(ℵ₀)} ⊆ Cat_∞`**:
   The order embedding `finTwoToNat : nerve (Fin 2) ⟶ nerve ℕ` defines a non-constant edge
   `finTwoToNatDiag : Δ[1] ⟶ catRexKappa.{0, 0} ℵ₀` whose endpoints `nerve (Fin 2)` and
   `nerve ℕ` are distinct non-discrete vertices of `catRexKappa.{0, 0} ℵ₀`. Since `Δ[1]` is
   `0`-small and `ℵ₀`-filtered (`isKappaFiltered_stdSimplexOne`), and
   `finTwoToNatDiag ≫ (catRexKappa ℵ₀).ι` admits a colimit diagram `c` in `catInfinity.{0}`
   (`exists_isColimitDiagram_stdSimplex 1`), we invoke:
   - `catRexKappa_isEdgeDetermined` and
     `catRexKappa_isClosedUnderSmallKappaFilteredColimitDiagrams`;
   - `isColimitDiagram_catRexKappa_of_catInfinity` to lift `c` to an actual colimit diagram
     `c' : simplicialRightCone Δ[1] ⟶ catRexKappa.{0, 0} ℵ₀`;
   - `isColimitDiagram_comp_ι_catRexKappa_of_exists` to show that every colimit diagram of
     `finTwoToNatDiag` in `catRexKappa.{0, 0} ℵ₀` is preserved by `(catRexKappa.{0, 0} ℵ₀).ι`.
2. **Non-equivalence witness for `isColimitDiagram_of_comp_left_retract`**:
   The monotone section-retraction pair `R_fin : nerve (Fin 2) ⟶ nerve (Fin 3)`
   (`0 ↦ 0, 1 ↦ 2`) and `E_fin : nerve (Fin 3) ⟶ nerve (Fin 2)` (`0 ↦ 0, 1 ↦ 0, 2 ↦ 1`)
   satisfies `R_fin ≫ E_fin = 𝟙 (nerve (Fin 2))` while `R_fin` is not surjective on objects
   (no object of `Fin 2` maps to `1 : Fin 3`). Applying `isColimitDiagram_of_comp_left_retract`
   reflects all colimit diagrams along `R_fin`.
3. **Negative control (non-filtered discrete pair `nerve (Discrete Bool)` fails closure)**:
   `Δ[0]` lies in `catRexKappa.{0, 0} ℵ₀`, yet the discrete pair `nerve (Discrete Bool)`
   (a non-filtered coproduct of two copies of `Δ[0]`) is neither `ℵ₀`-filtered nor a vertex
   of `catRexKappa.{0, 0} ℵ₀`, and the inclusion `Δ[0] ⟶ nerve (Discrete Bool)` at `false`
   does not lie in `catRexKappa.{0, 0} ℵ₀`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.KappaRightExactFilteredColimits
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.KappaRightExactSubcategoryColimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Helper: finite colimits in `nerve (Fin 2)` and `nerve ℕ` -/

private theorem hasKappaSmallColimits_iff_admits_local {C : SSet.{0}} :
    HasKappaSmallColimits C Cardinal.aleph0.{0} ↔
      AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) C := by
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

private theorem admitsFiniteColimits_nerve_fin2 :
    AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (nerve (Fin 2)) := by
  intro K hK d
  have : Finite (K _⦋0⦌) :=
    let : K.Finite := (isKappaSmall_aleph0_iff K).1 hK
    inferInstance
  let S : Finset (Fin 2) := (Set.finite_range (posetNerveEval d)).toFinset
  let m : Fin 2 := S.sup id
  have hLUB : IsLUB (Set.range (posetNerveEval d)) m := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).2 ⟨k, rfl⟩)
    · intro b hb
      exact Finset.sup_le fun a ha ↦ hb ((Set.Finite.mem_toFinset _).1 ha)
  let pt : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2) := SSet.const (nerveEquiv.symm m)
  have hp : ∀ k z, posetNerveEval d k ≤ posetNerveEval pt z := fun k _ ↦ by
    change posetNerveEval d k ≤ nerveEquiv (nerveEquiv.symm m)
    rw [Equiv.apply_symm_apply]
    exact hLUB.1 ⟨k, rfl⟩
  let e := nervePosetJoinHomEquiv K (Δ[0] : SSet.{0}) (Fin 2)
  let q := e.symm ⟨(d, pt), hp⟩
  have hBase : simplicialRightConeDiagram.app K ≫ q = d := nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ q = pt := nervePosetJoinHomEquiv_symm_inr _
  refine ⟨q, hBase, (isColimitDiagram_nerve_iff q).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  change IsLUB (Set.range (posetNerveEval d)) (nerveEquiv (nerveEquiv.symm m))
  rw [Equiv.apply_symm_apply]
  exact hLUB

private theorem admitsFiniteColimits_nerve_nat :
    AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (nerve ℕ) := by
  intro K hK d
  have : Finite (K _⦋0⦌) :=
    let : K.Finite := (isKappaSmall_aleph0_iff K).1 hK
    inferInstance
  let S : Finset ℕ := (Set.finite_range (posetNerveEval d)).toFinset
  let m : ℕ := S.sup id
  have hLUB : IsLUB (Set.range (posetNerveEval d)) m := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).2 ⟨k, rfl⟩)
    · intro b hb
      exact Finset.sup_le fun a ha ↦ hb ((Set.Finite.mem_toFinset _).1 ha)
  let pt : (Δ[0] : SSet.{0}) ⟶ nerve ℕ := SSet.const (nerveEquiv.symm m)
  have hp : ∀ k z, posetNerveEval d k ≤ posetNerveEval pt z := fun k _ ↦ by
    change posetNerveEval d k ≤ nerveEquiv (nerveEquiv.symm m)
    rw [Equiv.apply_symm_apply]
    exact hLUB.1 ⟨k, rfl⟩
  let e := nervePosetJoinHomEquiv K (Δ[0] : SSet.{0}) ℕ
  let q := e.symm ⟨(d, pt), hp⟩
  have hBase : simplicialRightConeDiagram.app K ≫ q = d := nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ q = pt := nervePosetJoinHomEquiv_symm_inr _
  refine ⟨q, hBase, (isColimitDiagram_nerve_iff q).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  change IsLUB (Set.range (posetNerveEval d)) (nerveEquiv (nerveEquiv.symm m))
  rw [Equiv.apply_symm_apply]
  exact hLUB

private def finTwoToNatOrder : Fin 2 →o ℕ where
  toFun x := x.val
  monotone' _ _ h := h

private def finTwoToNat : nerve (Fin 2) ⟶ nerve ℕ :=
  nerveMap finTwoToNatOrder.monotone.functor

private theorem preservesFiniteColimits_finTwoToNat :
    PreservesKappaSmallColimits finTwoToNat Cardinal.aleph0.{0} := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro K _ q hq
  have hLUB := (isColimitDiagram_nerve_iff q).1 hq
  apply (isColimitDiagram_nerve_iff _).2
  change IsLUB (Set.range (finTwoToNatOrder ∘ posetNerveEval (simplicialRightConeDiagram.app K ≫ q)))
    (finTwoToNatOrder (rightConeApex q))
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact finTwoToNatOrder.monotone (hLUB.1 ⟨k, rfl⟩)
  · intro y hy
    by_cases hlt : y < 2
    · let y' : Fin 2 := ⟨y, hlt⟩
      have hUb : y' ∈ upperBounds (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q))) := by
        rintro _ ⟨k, rfl⟩
        exact hy ⟨k, rfl⟩
      exact hLUB.2 hUb
    · exact le_of_lt (lt_of_lt_of_le (rightConeApex q).isLt (Nat.le_of_not_lt hlt))

private theorem preservesKappaSmallColimits_id_local (C : SSet.{0}) :
    PreservesKappaSmallColimits (𝟙 C) Cardinal.aleph0.{0} := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro _ _ q hq
  rwa [Category.comp_id]

/-! ### Witness 1: Non-constant `Δ[1]` diagram in `Cat_∞^{Rex(ℵ₀)} ⊆ Cat_∞` -/

private def finTwoObj : SmallQuasicategory.{0} := ⟨nerve (Fin 2), inferInstance⟩
private def natObj : SmallQuasicategory.{0} := ⟨nerve ℕ, inferInstance⟩

private def finTwoToNatEdge : (Δ[1] : SSet.{1}) ⟶ catInfinity.{0} :=
  ((catInfinity.edgeEquiv finTwoObj natObj).symm finTwoToNat).val

private theorem finTwoObj_ne_natObj : finTwoObj ≠ natObj := by
  intro h
  have h0 : (nerve (Fin 2)) _⦋0⦌ = (nerve ℕ) _⦋0⦌ :=
    congrArg (fun X : SmallQuasicategory.{0} ↦ X.1 _⦋0⦌) h
  have : Finite ((nerve ℕ) _⦋0⦌) := h0 ▸ Finite.of_equiv (Fin 2) nerveEquiv.symm
  have : Infinite ((nerve ℕ) _⦋0⦌) := Infinite.of_surjective nerveEquiv nerveEquiv.surjective
  exact not_finite ((nerve ℕ) _⦋0⦌)

private theorem finTwoToNatEdge_src :
    catInfinity.vertexEquiv (finTwoToNatEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      finTwoObj := by
  let e := (catInfinity.edgeEquiv finTwoObj natObj).symm finTwoToNat
  let e' : CoherentNerveEdge
      (show catInfinitySimplicial.{0} from
        catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm finTwoObj))
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm natObj)) :=
    ⟨e.val, e.property.1.trans (Equiv.apply_symm_apply _ finTwoObj).symm,
      e.property.2.trans (Equiv.apply_symm_apply _ natObj).symm⟩
  have h := (HigherToposTheory.ColimitPreservingSubcategoryCriteria.edgeOfCoherentNerveEdge e').src_eq
  change catInfinity.{0}.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv finTwoToNatEdge) =
    catInfinity.vertexEquiv.symm finTwoObj at h
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h
  have hδ : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) =
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{1}) _⦋0⦌) := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  rw [hδ] at h
  simpa using congrArg catInfinity.vertexEquiv h

private theorem finTwoToNatEdge_tgt :
    catInfinity.vertexEquiv (finTwoToNatEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      natObj := by
  let e := (catInfinity.edgeEquiv finTwoObj natObj).symm finTwoToNat
  let e' : CoherentNerveEdge
      (show catInfinitySimplicial.{0} from
        catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm finTwoObj))
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm natObj)) :=
    ⟨e.val, e.property.1.trans (Equiv.apply_symm_apply _ finTwoObj).symm,
      e.property.2.trans (Equiv.apply_symm_apply _ natObj).symm⟩
  have h := (HigherToposTheory.ColimitPreservingSubcategoryCriteria.edgeOfCoherentNerveEdge e').tgt_eq
  change catInfinity.{0}.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv finTwoToNatEdge) =
    catInfinity.vertexEquiv.symm natObj at h
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h
  have hδ : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) =
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{1}) _⦋0⦌) := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  rw [hδ] at h
  simpa using congrArg catInfinity.vertexEquiv h

private theorem range_finTwoToNatEdge_le_catRexKappa :
    Subcomplex.range finTwoToNatEdge ≤ catRexKappa.{0, 0} Cardinal.aleph0.{0} := by
  rw [catRexKappa, range_le_catInfinitySubcategory_iff]
  refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases j
    · change HasKappaSmallColimits (catInfinity.vertexEquiv
        (finTwoToNatEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).1 Cardinal.aleph0.{0}
      rw [finTwoToNatEdge_src]
      exact hasKappaSmallColimits_iff_admits_local.2 admitsFiniteColimits_nerve_fin2
    · change HasKappaSmallColimits (catInfinity.vertexEquiv
        (finTwoToNatEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))).1 Cardinal.aleph0.{0}
      rw [finTwoToNatEdge_tgt]
      exact hasKappaSmallColimits_iff_admits_local.2 admitsFiniteColimits_nerve_nat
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
        (R := fun _ _ F ↦ PreservesKappaSmallColimits F Cardinal.aleph0.{0})
        ((catInfinity.edgeEquiv finTwoObj natObj).symm finTwoToNat)).2 (by
          rw [Equiv.apply_symm_apply]
          exact preservesFiniteColimits_finTwoToNat)
    · have he_const : e = SSet.const (stdSimplex.obj₀Equiv.symm j) := by
        apply SSet.yonedaEquiv.injective
        rw [← hθ]
        apply stdSimplex.objEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext t; fin_cases t <;> rfl
      rw [he_const, SSet.const_comp]
      have hC := catInfinity.edgeSatisfies_const
        (R := fun _ _ F ↦ PreservesKappaSmallColimits F Cardinal.aleph0.{0})
        (catInfinity.vertexEquiv (finTwoToNatEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)))
        (preservesKappaSmallColimits_id_local _)
      simpa only [Equiv.symm_apply_apply] using hC

private def finTwoToNatDiag :
    (Δ[1] : SSet.{1}) ⟶ (catRexKappa.{0, 0} Cardinal.aleph0.{0} : SSet.{1}) :=
  Subcomplex.lift finTwoToNatEdge range_finTwoToNatEdge_le_catRexKappa

private theorem small_stdSimplexOne : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := by
  intro n
  exact small_of_injective (f := fun x : (Δ[1] : SSet.{1}).obj n ↦
    (stdSimplex.objEquiv x).toOrderHom) (fun a b h ↦ by
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      exact h)

/-- **Positive non-constant witness for HTT Proposition 5.5.7.11 in `Cat_∞^{Rex(ℵ₀)} ⊆ Cat_∞`**:
1. `finTwoToNatDiag : Δ[1] ⟶ catRexKappa.{0, 0} ℵ₀` is non-constant (its vertices are the
   non-isomorphic quasicategories `nerve (Fin 2)` and `nerve ℕ`).
2. `catRexKappa.{0, 0} ℵ₀` is edge-determined and closed under small `ℵ₀`-filtered colimit
   diagrams in `Cat_∞`.
3. Every colimit diagram of `finTwoToNatEdge` in `Cat_∞` lifts to a colimit diagram of
   `finTwoToNatDiag` in `Cat_∞^{Rex(ℵ₀)}`, and conversely every colimit diagram of
   `finTwoToNatDiag` in `Cat_∞^{Rex(ℵ₀)}` is preserved by `(catRexKappa.{0, 0} ℵ₀).ι`. -/
example :
    (finTwoToNatDiag.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
      finTwoToNatDiag.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∧
    IsEdgeDeterminedSubcomplex (catRexKappa.{0, 0} Cardinal.aleph0.{0}) ∧
    IsClosedUnderSmallKappaFilteredColimitDiagrams.{0} Cardinal.aleph0.{0}
      (catRexKappa.{0, 0} Cardinal.aleph0.{0}) ∧
    (∃ c' : simplicialRightCone (Δ[1] : SSet.{1}) ⟶
        (catRexKappa.{0, 0} Cardinal.aleph0.{0} : SSet.{1}),
      simplicialRightConeDiagram.app (Δ[1] : SSet.{1}) ≫ c' = finTwoToNatDiag ∧
      IsColimitDiagram c' ∧
      IsColimitDiagram (c' ≫ (catRexKappa.{0, 0} Cardinal.aleph0.{0}).ι)) ∧
    (∀ q : simplicialRightCone (Δ[1] : SSet.{1}) ⟶
        (catRexKappa.{0, 0} Cardinal.aleph0.{0} : SSet.{1}),
      simplicialRightConeDiagram.app (Δ[1] : SSet.{1}) ≫ q = finTwoToNatDiag →
      IsColimitDiagram q →
      IsColimitDiagram (q ≫ (catRexKappa.{0, 0} Cardinal.aleph0.{0}).ι)) := by
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := small_stdSimplexOne
  have hFilt : IsKappaFiltered (Δ[1] : SSet.{1}) Cardinal.aleph0.{0} :=
    (isKappaFiltered_iff_shared (Δ[1] : SSet.{1}) Cardinal.aleph0.{0}).2
      (isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)
  obtain ⟨c, hcp, hc⟩ := exists_isColimitDiagram_stdSimplex 1 finTwoToNatEdge
  have hcp' : simplicialRightConeDiagram.app (Δ[1] : SSet.{1}) ≫ c =
      finTwoToNatDiag ≫ (catRexKappa.{0, 0} Cardinal.aleph0.{0}).ι := by
    dsimp only [finTwoToNatDiag]
    rw [Subcomplex.lift_ι]
    exact hcp
  obtain ⟨c', hc'ι, hc'base, hc'colim⟩ :=
    isColimitDiagram_catRexKappa_of_catInfinity hFilt finTwoToNatDiag c hcp' hc
  refine ⟨?_, catRexKappa_isEdgeDetermined Cardinal.aleph0.{0},
    catRexKappa_isClosedUnderSmallKappaFilteredColimitDiagrams Cardinal.aleph0.{0},
    ⟨c', hc'base, hc'colim, by rw [hc'ι]; exact hc⟩, fun q hqbase hq ↦ ?_⟩
  · intro hEq
    have hVal : finTwoToNatEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        finTwoToNatEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := congrArg Subtype.val hEq
    exact finTwoObj_ne_natObj
      (finTwoToNatEdge_src.symm.trans ((congrArg catInfinity.vertexEquiv hVal).trans
        finTwoToNatEdge_tgt))
  · refine isColimitDiagram_comp_ι_catRexKappa_of_exists hFilt q hq ⟨c, ?_, hc⟩
    rw [hcp', ← hqbase, Category.assoc]

/-! ### Witness 2: Non-equivalence left-retract reflection (`isColimitDiagram_of_comp_left_retract`) -/

private def fin2To3Order : Fin 2 →o Fin 3 where
  toFun i := if i = 0 then 0 else 2
  monotone' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all

private def fin3To2Order : Fin 3 →o Fin 2 where
  toFun j := if j = 2 then 1 else 0
  monotone' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all

private def R_fin : nerve (Fin 2) ⟶ nerve (Fin 3) := nerveMap fin2To3Order.monotone.functor
private def E_fin : nerve (Fin 3) ⟶ nerve (Fin 2) := nerveMap fin3To2Order.monotone.functor

private theorem R_fin_comp_E_fin : R_fin ≫ E_fin = 𝟙 (nerve (Fin 2)) := by
  apply nerve_poset_hom_ext
  intro x
  apply nerveEquiv.injective
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective x
  fin_cases i <;> rfl

/-- **Non-equivalence witness for `isColimitDiagram_of_comp_left_retract`**:
`R_fin : nerve (Fin 2) ⟶ nerve (Fin 3)` is NOT a categorical equivalence (no object of `Fin 2`
maps to `1 : Fin 3`), yet `R_fin ≫ E_fin = 𝟙 (nerve (Fin 2))`, so `R_fin` reflects all colimit
diagrams. -/
example :
    (∀ x : (nerve (Fin 2)) _⦋0⦌, R_fin.app (op ⦋0⦌) x ≠ nerveEquiv.symm (1 : Fin 3)) ∧
    (∀ {K : SSet.{0}} (q : simplicialRightCone K ⟶ nerve (Fin 2)),
      IsColimitDiagram (q ≫ R_fin) → IsColimitDiagram q) := by
  refine ⟨fun x hx ↦ ?_, fun q hqR ↦ ?_⟩
  · have h := congrArg nerveEquiv hx
    rw [Equiv.apply_symm_apply] at h
    have hx' : fin2To3Order (nerveEquiv x) = (1 : Fin 3) := h
    generalize nerveEquiv x = i at hx'
    fin_cases i <;> exact absurd hx' (by decide)
  · have hRE : SSet.categoricalEquivalences (R_fin ≫ E_fin) := by
      rw [R_fin_comp_E_fin]
      exact SSet.categoricalEquivalences.id_mem _
    exact isColimitDiagram_of_comp_left_retract hRE q hqR

/-! ### Witness 3: Negative control — non-filtered discrete pair `nerve (Discrete Bool)` fails closure -/

private abbrev boolPair : SSet.{0} := nerve (Discrete Bool)

private theorem admitsFiniteColimits_pt :
    AdmitsColimitsIndexedBy (kappaSmallShapes Cardinal.aleph0.{0}) (Δ[0] : SSet.{0}) := by
  intro K _ d
  let pt : IsTerminal (Δ[0] : SSet.{0}) :=
    IsTerminal.ofUniqueHom (fun _ ↦ SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (fun _ _ ↦ by ext)
  let q : simplicialRightCone K ⟶ Δ[0] := pt.from _
  refine ⟨q, pt.hom_ext _ _, ?_⟩
  rw [isColimitDiagram_iff_trivialKanFibrations_coneRestriction, trivialKanFibrations_eq_rlp_monomorphisms]
  intro A B j _
  refine ⟨fun {a b} sq ↦ ?_⟩
  let l : simplicialJoin (simplicialRightCone K) B ⟶ Δ[0] := pt.from _
  let l' := (simplicialUndercategoryHomEquiv q B).symm ⟨l, pt.hom_ext _ _⟩
  refine ⟨⟨l', ?_, ?_⟩⟩
  · apply (simplicialUndercategoryHomEquiv q A).injective
    exact Subtype.ext (pt.hom_ext _ _)
  · apply (simplicialUndercategoryHomEquiv (simplicialJoinInl K Δ[0] ≫ q) B).injective
    exact Subtype.ext (pt.hom_ext _ _)

private theorem isKappaSmall_initial_aleph0 :
    IsKappaSmall (⊥_ SSet.{0}) Cardinal.aleph0.{0} := by
  let v : ⊥_ SSet.{0} ⟶ (Functor.const _).obj PEmpty.{1} := initial.to _
  have : IsEmpty (⊥_ SSet.{0}).N := ⟨fun s ↦ (v.app (op ⦋s.dim⦌) s.simplex).elim⟩
  exact hasCardinalLT_of_finite _ _ le_rfl

private theorem not_isColimitDiagram_empty_boolPair
    (q : simplicialRightCone (⊥_ SSet.{0}) ⟶ boolPair) : ¬ IsColimitDiagram q := by
  intro hq
  have hInit : LeanFormalizations.Quasicategories.IsInitial
      (simplicialUndercategory (simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ q))
      ((simplicialUndercategoryVertexEquiv _).symm ⟨q, rfl⟩) := hq
  let a : boolPair _⦋0⦌ := q.app (op ⦋0⦌)
    ((simplicialJoinInr (⊥_ SSet.{0}) Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  have hEdgeTo (v : boolPair _⦋0⦌) :
      ∃ e : boolPair _⦋1⦌, boolPair.δ 1 e = a ∧ boolPair.δ 0 e = v := by
    let isoL := simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{0})) (Δ[0] : SSet.{0})
    let qv : simplicialRightCone (⊥_ SSet.{0}) ⟶ boolPair := isoL.inv ≫ SSet.const v
    let y := (simplicialUndercategoryVertexEquiv (simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ q)).symm
      ⟨qv, initialIsInitial.hom_ext _ _⟩
    obtain ⟨e, he1, he0⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hInit y
    let e' := (simplicialUndercategoryProjection _).app (op ⦋1⦌) e
    refine ⟨e', ?_, ?_⟩
    · have hn := (ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        ((simplicialUndercategoryProjection _).naturality (SimplexCategory.δ (1 : Fin 2)).op) e).symm
      change boolPair.δ 1 e' = (simplicialUndercategoryProjection _).app (op ⦋0⦌)
        ((simplicialUndercategory _).δ 1 e) at hn
      rw [hn, he1, simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
        simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      change q.app (op ⦋0⦌) ((simplicialJoinInr (⊥_ SSet.{0}) Δ[0]).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = a
      have h0 : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{0}) _⦋0⦌) =
          stdSimplex.obj₀Equiv.symm 0 := by
        apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
      rw [h0]
    · have hn := (ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
        ((simplicialUndercategoryProjection _).naturality (SimplexCategory.δ (0 : Fin 2)).op) e).symm
      change boolPair.δ 0 e' = (simplicialUndercategoryProjection _).app (op ⦋0⦌)
        ((simplicialUndercategory _).δ 0 e) at hn
      rw [hn, he0]
      dsimp only [y]
      rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
        simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      change SSet.yonedaEquiv
        ((simplicialJoinInr (⊥_ SSet.{0}) Δ[0] ≫ isoL.inv) ≫ SSet.const v) = v
      have hId : simplicialJoinInr (⊥_ SSet.{0}) Δ[0] ≫ isoL.inv = 𝟙 (Δ[0] : SSet.{0}) := by ext
      rw [hId, Category.id_comp]
      change boolPair.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext t; fin_cases t; rfl,
        op_id, CategoryTheory.Functor.map_id]
      rfl
  obtain ⟨eF, hF1, hF0⟩ := hEdgeTo (nerveEquiv.symm ⟨false⟩)
  obtain ⟨eT, hT1, hT0⟩ := hEdgeTo (nerveEquiv.symm ⟨true⟩)
  have hAF : (a.obj 0).as = false := by
    have h0 : eF.obj 0 = a.obj 0 := congrArg (fun z : boolPair _⦋0⦌ ↦ z.obj 0) hF1
    have h1 : eF.obj 1 = ⟨false⟩ := congrArg (fun z : boolPair _⦋0⦌ ↦ z.obj 0) hF0
    have hEq := Discrete.eq_of_hom (eF.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    rw [h0, h1] at hEq
    exact hEq
  have hAT : (a.obj 0).as = true := by
    have h0 : eT.obj 0 = a.obj 0 := congrArg (fun z : boolPair _⦋0⦌ ↦ z.obj 0) hT1
    have h1 : eT.obj 1 = ⟨true⟩ := congrArg (fun z : boolPair _⦋0⦌ ↦ z.obj 0) hT0
    have hEq := Discrete.eq_of_hom (eT.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    rw [h0, h1] at hEq
    exact hEq
  exact Bool.false_ne_true (hAF.symm.trans hAT)

private theorem isKappaSmall_boolPair_aleph0 :
    IsKappaSmall boolPair Cardinal.aleph0.{0} := by
  have : Finite boolPair.N := by
    refine Finite.of_injective (f := fun s : boolPair.N ↦ (s.simplex.obj 0).as) ?_
    intro s₁ s₂ hEq
    have h0 (s : boolPair.N) : s.dim = 0 := by
      by_contra hne
      have hpos : 0 < s.dim := Nat.pos_of_ne_zero hne
      have hmem := s.nonDegenerate
      have hconst : s.simplex = boolPair.map (SimplexCategory.const ⦋s.dim⦌ ⦋0⦌ 0).op
          (nerveEquiv.symm (s.simplex.obj 0)) := by
        refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
        exact Discrete.ext (Discrete.eq_of_hom
          (s.simplex.map (homOfLE (Fin.zero_le i)))).symm
      have hEpi : Epi (SimplexCategory.const ⦋s.dim⦌ ⦋0⦌ 0) :=
        SimplexCategory.epi_iff_surjective.2 fun y ↦ ⟨0, (Fin.eq_zero y).symm⟩
      have hdeg : s.simplex ∈ boolPair.degenerate s.dim := by
        rw [SSet.mem_degenerate_iff]
        exact ⟨0, hpos, SimplexCategory.const ⦋s.dim⦌ ⦋0⦌ 0, hEpi,
          nerveEquiv.symm (s.simplex.obj 0), hconst.symm⟩
      exact hmem hdeg
    obtain ⟨d₁, ⟨x₁, hx₁⟩, rfl⟩ := SSet.N.mk_surjective s₁
    obtain ⟨d₂, ⟨x₂, hx₂⟩, rfl⟩ := SSet.N.mk_surjective s₂
    have hd₁ : d₁ = 0 := h0 (SSet.N.mk x₁ hx₁)
    have hd₂ : d₂ = 0 := h0 (SSet.N.mk x₂ hx₂)
    subst hd₁; subst hd₂
    have hxEq : x₁ = x₂ := ComposableArrows.ext₀ (Discrete.ext hEq)
    subst hxEq
    rfl
  exact hasCardinalLT_of_finite _ _ le_rfl

private def ptObj : SmallQuasicategory.{0} := ⟨(Δ[0] : SSet.{0}), inferInstance⟩
private def boolPairObj : SmallQuasicategory.{0} := ⟨boolPair, inferInstance⟩
private def ptToBoolPair : (Δ[0] : SSet.{0}) ⟶ boolPair := SSet.const (nerveEquiv.symm ⟨false⟩)

/-- **Negative control**: `Δ[0]` lies in `catRexKappa.{0, 0} ℵ₀`, yet the non-filtered discrete
pair `nerve (Discrete Bool)` does NOT lie in `catRexKappa.{0, 0} ℵ₀`, the inclusion
`ptToBoolPair : Δ[0] ⟶ nerve (Discrete Bool)` is NOT an edge of `catRexKappa.{0, 0} ℵ₀`, and
`nerve (Discrete Bool)` is NOT `ℵ₀`-filtered. -/
example :
    Subcomplex.range (SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm ptObj) :
        (Δ[0] : SSet.{1}) ⟶ catInfinity.{0}) ≤ catRexKappa.{0, 0} Cardinal.aleph0.{0} ∧
    ¬ Subcomplex.range (SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm boolPairObj) :
        (Δ[0] : SSet.{1}) ⟶ catInfinity.{0}) ≤ catRexKappa.{0, 0} Cardinal.aleph0.{0} ∧
    ¬ Subcomplex.range ((catInfinity.edgeEquiv ptObj boolPairObj).symm ptToBoolPair).val ≤
      catRexKappa.{0, 0} Cardinal.aleph0.{0} ∧
    ¬ IsKappaFiltered boolPair Cardinal.aleph0.{0} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [catRexKappa, range_le_catInfinitySubcategory_iff]
    refine ⟨fun x ↦ ?_, fun e ↦ ?_⟩
    · have hx : x = stdSimplex.obj₀Equiv.symm 0 := by
        obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
        fin_cases i; rfl
      subst hx
      have hv : (SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm ptObj) :
          (Δ[0] : SSet.{1}) ⟶ catInfinity.{0}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          catInfinity.vertexEquiv.symm ptObj := by
        have h : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{1}) _⦋0⦌) =
            stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [h]
        change SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm ptObj)) = _
        exact Equiv.apply_symm_apply SSet.yonedaEquiv _
      rw [hv, Equiv.apply_symm_apply]
      exact hasKappaSmallColimits_iff_admits_local.2 admitsFiniteColimits_pt
    · have he : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [he, SSet.const_comp]
      have hC := catInfinity.edgeSatisfies_const
        (R := fun _ _ F ↦ PreservesKappaSmallColimits F Cardinal.aleph0.{0})
        (catInfinity.vertexEquiv ((SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm ptObj) :
          (Δ[0] : SSet.{1}) ⟶ catInfinity.{0}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
        (preservesKappaSmallColimits_id_local _)
      simpa only [Equiv.symm_apply_apply] using hC
  · rw [catRexKappa, range_le_catInfinitySubcategory_iff]
    rintro ⟨hObj, -⟩
    have hAdmit := hObj (stdSimplex.obj₀Equiv.symm 0)
    have hv : (SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm boolPairObj) :
        (Δ[0] : SSet.{1}) ⟶ catInfinity.{0}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        catInfinity.vertexEquiv.symm boolPairObj := by
      have h : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{1}) _⦋0⦌) =
          stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [h]
      change SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm (catInfinity.vertexEquiv.symm boolPairObj)) = _
      exact Equiv.apply_symm_apply SSet.yonedaEquiv _
    rw [hv, Equiv.apply_symm_apply] at hAdmit
    obtain ⟨q, _, hq⟩ := (hasKappaSmallColimits_iff_admits_local.1 hAdmit)
      isKappaSmall_initial_aleph0 (initial.to boolPair)
    exact not_isColimitDiagram_empty_boolPair q hq
  · intro hSub
    rw [catRexKappa, range_le_catInfinitySubcategory_iff] at hSub
    have hEdge := hSub.2 (𝟙 (Δ[1] : SSet.{1}))
    rw [Category.id_comp] at hEdge
    have hPres : PreservesKappaSmallColimits ptToBoolPair Cardinal.aleph0.{0} := by
      have := (catInfinity.edgeSatisfies_iff
        (R := fun _ _ F ↦ PreservesKappaSmallColimits F Cardinal.aleph0.{0})
        ((catInfinity.edgeEquiv ptObj boolPairObj).symm ptToBoolPair)).1 hEdge
      rwa [Equiv.apply_symm_apply] at this
    obtain ⟨q, _, hq⟩ := admitsFiniteColimits_pt isKappaSmall_initial_aleph0 (initial.to Δ[0])
    exact not_isColimitDiagram_empty_boolPair (q ≫ ptToBoolPair)
      ((preservesKappaSmallColimits_iff_isColimitDiagram _ _).1 hPres
        isKappaSmall_initial_aleph0 q hq)
  · intro hFilt
    obtain ⟨q, hq⟩ := hFilt.2.2 isKappaSmall_boolPair_aleph0 (𝟙 boolPair)
    let a : boolPair _⦋0⦌ := q.app (op ⦋0⦌)
      ((simplicialJoinInr boolPair Δ[0]).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have hEdgeFrom (v : boolPair _⦋0⦌) :
        ∃ e : boolPair _⦋1⦌, boolPair.δ 1 e = v ∧ boolPair.δ 0 e = a := by
      let ev : (Δ[1] : SSet.{0}) ⟶ boolPair :=
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (SSet.yonedaEquiv.symm v ×ₘ 𝟙 (Δ[0] : SSet.{0})) ≫ q
      refine ⟨SSet.yonedaEquiv ev, ?_, ?_⟩
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        have h0 : stdSimplex.δ (1 : Fin 2) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
            LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{0}) Δ[0] := by
          rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
        dsimp only [ev]
        rw [← Category.assoc, h0, ← Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm v ≫ simplicialRightConeDiagram.app boolPair ≫ q) = v
        rw [hq, Category.comp_id, Equiv.apply_symm_apply]
      · rw [← stdSimplex.yonedaEquiv_δ_comp]
        have h1 : stdSimplex.δ (0 : Fin 2) ≫
            (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv =
            LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] := by
          rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro t; fin_cases t; rfl
        dsimp only [ev]
        rw [← Category.assoc, h1, ← Category.assoc,
          LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
          SSet.yonedaEquiv_comp]
        change q.app (op ⦋0⦌) ((simplicialJoinInr boolPair Δ[0]).app (op ⦋0⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = a
        have h0 : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{0}) _⦋0⦌) =
            stdSimplex.obj₀Equiv.symm 0 := by
          apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
        rw [h0]
    obtain ⟨eF, hF1, hF0⟩ := hEdgeFrom (nerveEquiv.symm ⟨false⟩)
    obtain ⟨eT, hT1, hT0⟩ := hEdgeFrom (nerveEquiv.symm ⟨true⟩)
    have hAF : (a.obj 0).as = false := by
      have h0 : eF.obj 0 = ⟨false⟩ := congrArg (fun z : boolPair _⦋0⦌ ↦ z.obj 0) hF1
      have h1 : eF.obj 1 = a.obj 0 := congrArg (fun z : boolPair _⦋0⦌ ↦ z.obj 0) hF0
      have hEq := Discrete.eq_of_hom (eF.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      rw [h0, h1] at hEq
      exact hEq.symm
    have hAT : (a.obj 0).as = true := by
      have h0 : eT.obj 0 = ⟨true⟩ := congrArg (fun z : boolPair _⦋0⦌ ↦ z.obj 0) hT1
      have h1 : eT.obj 1 = a.obj 0 := congrArg (fun z : boolPair _⦋0⦌ ↦ z.obj 0) hT0
      have hEq := Discrete.eq_of_hom (eT.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
      rw [h0, h1] at hEq
      exact hEq.symm
    exact Bool.false_ne_true (hAF.symm.trans hAT)

end

end HigherToposTheory.Examples.KappaRightExactSubcategoryColimits
