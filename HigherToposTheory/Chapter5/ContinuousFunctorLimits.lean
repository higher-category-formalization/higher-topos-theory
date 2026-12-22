module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionUniqueness
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension

/-!
# Limits of continuous functors to spaces

[HTT Lemma 5.3.4.7, printed p. 396](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=414).
Let `C` be a quasicategory with small `κ`-filtered colimits. The full subcategory of `Fun(C, 𝒮)`
on the `κ`-continuous functors is stable under `κ`-small limits.

The proof applies the exchange of `κ`-small limits and `κ`-filtered colimits of spaces to one limit
cone `q` in `Fun(K▹, 𝒮)`. Each functor in `q` is compared with the chosen colimit cone over its
restriction to `K`. The chosen cones form a second limit cone. Over the base the two cones are
homotopic, by uniqueness of colimit cones, hence so are their limits.

* `IsKappaFiltered.isColimitDiagram_vertex_of_isLimitDiagram`: the exchange for one cone.
* `IsSmallKappaContinuous.of_isLimitDiagram`: Lemma 5.3.4.7 for a limit cone of functors.
* `exists_limitDiagram_kappaContinuousSpaceFunctors` and
  `isLimitDiagram_kappaContinuousSpaceFunctors_iff`: the full subcategory of `κ`-continuous
  functors has `κ`-small limits, and its inclusion preserves and reflects them.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Homotopic diagrams and transposition -/

/-- Transposition of families of diagrams preserves homotopic diagrams. -/
private theorem areHomotopic_transposeFamily {I T C : SSet.{u}} [C.Quasicategory]
    {f g : T ⟶ (ihom I).obj C} (h : AreHomotopic f g) :
    AreHomotopic (transposeFamily f) (transposeFamily g) := by
  let J := SSet.coherentIso.{u}
  let : J.KanComplex := coherentIso_kanComplex
  let : ((ihom I).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom T).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  let e : T ⊗ (I ⊗ J) ⟶ I ⊗ (T ⊗ J) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have key (x : J _⦋0⦌) : lift (𝟙 I) (SSet.const x) ≫ curry (e ≫ uncurry H) =
      transposeFamily (lift (𝟙 T) (SSet.const x) ≫ H) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, transposeFamily, uncurry_curry, uncurry_natural_left,
      ← Category.assoc, ← Category.assoc]
    congr 1
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
      ⟨curry (e ≫ uncurry H), (key _).trans (congrArg _ h₀), (key _).trans (congrArg _ h₁)⟩

/-- Two colimit cones with the same base on a quasicategory are homotopic. -/
private theorem areHomotopic_of_isColimitDiagram {K D : SSet.{u}} [K.Quasicategory]
    [D.Quasicategory] {a b : simplicialRightCone K ⟶ D}
    (h : simplicialRightConeDiagram.app K ≫ a = simplicialRightConeDiagram.app K ≫ b)
    (ha : IsColimitDiagram a) (hb : IsColimitDiagram b) : AreHomotopic a b := by
  let T := stdSimplex.isTerminalObj₀.{u}
  let p := T.from D
  let : (Δ[0] : SSet.{u}).Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) T).2
    ⟨innerFibrations.of_isIso _⟩
  have hp : InnerFibration p := (quasicategory_iff_of_isTerminal _ T).1 inferInstance
  have hpc : SSet.categoricalFibrations p := by
    exact (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
      ((SimplicialMap.isCategoricalFibration_iff_innerFibration_of_isTerminal _ T).2 hp)
  have ka := (PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_rightCone_iff (K := K) p _
    (T.from _) a rfl (T.hom_ext _ _)).2
      ((isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal T p a).2 ha)
  have kb := (PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_rightCone_iff (K := K) p
    (simplicialRightConeDiagram.app K ≫ a)
    (T.from _) b h.symm (T.hom_ext _ _)).2
      ((isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal T p b).2 hb)
  let : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory := quasicategory_simplicialJoin _ _
  exact ka.areHomotopic hpc kb

private theorem exists_homotopic_extension_of_base {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (q : B ⟶ C) {b : A ⟶ C} (h : AreHomotopic (i ≫ q) b) :
    ∃ q' : B ⟶ C, i ≫ q' = b ∧ AreHomotopic q q' := by
  let j := SSet.coherentIso.{u}
  let : j.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  obtain ⟨M, hM, hr⟩ := LeanFormalizations.Quasicategories.exists_coherentCylinder_extension_of_mono
    i q H h₀
  refine ⟨lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ M, ?_,
    (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨M, hM, rfl⟩⟩
  rw [← h₁, ← hr, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Limit cones with the same base have equivalent cone points. -/
private theorem isomorphic_limitConeVertex_of_same_base {L C : SSet.{u}} [C.Quasicategory]
    {q r : simplicialLeftCone L ⟶ C} (hq : IsLimitDiagram q) (hr : IsLimitDiagram r)
    (hb : simplicialLeftConeDiagram.app L ≫ q = simplicialLeftConeDiagram.app L ≫ r) :
    Nonempty (HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialLeftConeVertex L)) ≅
      HomotopyCategory.mk (r.app (op ⦋0⦌) (simplicialLeftConeVertex L))) := by
  let b := simplicialLeftConeDiagram.app L ≫ r
  let e := simplicialOvercategoryVertexEquiv b
  let v (c : simplicialLeftCone L ⟶ C) (hc : simplicialLeftConeDiagram.app L ≫ c = b) :=
    e.symm ⟨c, hc⟩
  have hv (c : simplicialLeftCone L ⟶ C) (hc) (hl : IsLimitDiagram c) :
      Nonempty (IsTerminal (HomotopyCategory.mk (v c hc))) := by
    apply SimplicialMap.IsHFinal.isTerminal_homotopyCategory
    rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitDiagram]
    simpa only [v, e, Equiv.apply_symm_apply] using hl
  obtain ⟨tq⟩ := hv q hb hq
  obtain ⟨tr⟩ := hv r rfl hr
  let p := simplicialOvercategoryProjection b
  have happ (c : simplicialLeftCone L ⟶ C) (hc) :
      p.app (op ⦋0⦌) (v c hc) = c.app (op ⦋0⦌) (simplicialLeftConeVertex L) := by
    have h := (SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm (v c hc)) p).symm
    rw [Equiv.apply_symm_apply] at h
    have h' : simplicialLeftConeVertex L =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L) := by
      rw [simplicialLeftConeVertex_eq, ← Category.id_comp (simplicialJoinInl (Δ[0] : SSet.{u}) L),
        SSet.yonedaEquiv_comp]
      exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    rw [h, simplicialOvercategoryProjection_homEquiv,
      ← simplicialOvercategoryVertexEquiv_apply_val, h']
    exact (congrArg (fun d ↦ SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ d.val))
      (e.apply_symm_apply ⟨c, hc⟩)).trans (SSet.yonedaEquiv_comp _ _)
  have i : HomotopyCategory.mk (p.app (op ⦋0⦌) (v q hb)) ≅
      HomotopyCategory.mk (p.app (op ⦋0⦌) (v r rfl)) :=
    (SSet.mapHomotopyCategory p).mapIso (tq.uniqueUpToIso tr)
  rw [happ, happ] at i
  exact ⟨i⟩

/-! ### The exchange of limits and filtered colimits -/

variable {K L : SSet.{u + 1}}

set_option backward.isDefEq.respectTransparency false in
/-- The exchange for one cone, with the bound in the universe of the spaces. -/
private theorem isColimitDiagram_vertex_of_limitCone [FunctorToTypes.Small.{u} K]
    {κ : Cardinal.{u}} (hK : IsKappaFiltered K κ) (hL : HasCardinalLT L.N κ)
    (q : simplicialLeftCone L ⟶ (ihom (simplicialRightCone K)).obj spaces.{u})
    (hq : ∀ x : (simplicialRightCone K) _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex x spaces.{u}))
    (hc : ∀ l : L _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
        (q.app (op ⦋0⦌) (leftConeBaseVertex l)))) :
    IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
        (q.app (op ⦋0⦌) (simplicialLeftConeVertex L))) := by
  let : K.Quasicategory := hK.1
  let D := (ihom (simplicialRightCone K)).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom L).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let j := simplicialRightConeDiagram.app K
  let i := simplicialLeftConeDiagram.app L
  let s := spaceColimitDiagramSection K
  let t : simplicialLeftCone L ⟶ (ihom K).obj spaces.{u} := q ≫ (pre j).app spaces.{u}
  -- Replace each functor in the cone by the chosen colimit cone over its restriction to `K`.
  let r : simplicialLeftCone L ⟶ D := t ≫ s ≫ (colimitDiagrams K spaces.{u}).ι
  have hrj : r ≫ (pre j).app spaces.{u} = t := by
    have h : s ≫ (colimitDiagrams K spaces.{u}).ι ≫ (pre j).app spaces.{u} = 𝟙 _ := by
      have h := spaceColimitDiagramSection_restriction K
      rwa [FunctorFilteredColimits.colimitDiagramRestriction_eq] at h
    exact (congrArg (t ≫ ·) h).trans (Category.comp_id t)
  have hrcol (x : (simplicialLeftCone L) _⦋0⦌) :
      IsColimitDiagram ((functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
        (r.app (op ⦋0⦌) x)) := by
    rw [← diagramVertexEquiv_eq]
    exact (mem_colimitDiagrams_vertex _).1 ((t ≫ s).app (op ⦋0⦌) x).property
  have hteval (k : K _⦋0⦌) : t ≫ evalAtVertex k spaces.{u} =
      q ≫ evalAtVertex (j.app (op ⦋0⦌) k) spaces.{u} := by
    dsimp only [t]
    rw [Category.assoc, evalAtVertex_pre]
  have ht : IsLimitDiagram t := isLimitDiagram_functor_of_pointwise t fun k ↦ by
    rw [hteval]
    exact hq _
  have hr : IsLimitDiagram r := isLimitDiagram_functor_of_pointwise r fun x ↦ by
    rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{u + 1}) x with ⟨k, rfl⟩ | ⟨a, rfl⟩
    · change IsLimitDiagram (r ≫ evalAtVertex (j.app (op ⦋0⦌) k) spaces.{u})
      rw [← evalAtVertex_pre, ← Category.assoc, hrj, hteval]
      exact hq _
    · have ha : a = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst a
      have h := hK.isLimitDiagram_spaceColimitFunctor hL t ht
      rw [← colimitFunctorFromSection_spaceColimitDiagramSection,
        FunctorFilteredColimits.colimitFunctor_eq_apex] at h
      exact h
  -- On the base the two cones of functors are homotopic.
  have hbase : AreHomotopic (i ≫ q) (i ≫ r) := by
    have hcol (f : simplicialLeftCone L ⟶ D) (hf : ∀ l : L _⦋0⦌, IsColimitDiagram
        ((functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
          (f.app (op ⦋0⦌) (leftConeBaseVertex l)))) :
        IsColimitDiagram (transposeFamily (i ≫ f)) := colimitDiagram_of_pointwise fun l ↦ by
      rw [transposeFamily_apply]
      exact hf l
    have h := areHomotopic_of_isColimitDiagram (K := K) (a := transposeFamily (i ≫ q))
      (b := transposeFamily (i ≫ r)) (by
        have h (f : simplicialLeftCone L ⟶ D) : j ≫ transposeFamily (i ≫ f) =
            transposeFamily (i ≫ f ≫ (pre j).app spaces.{u}) := by
          have h := transposeFamily_pre j (transposeFamily (i ≫ f))
          rw [transposeFamily_twice, Category.assoc] at h
          rw [← h, transposeFamily_twice]
        exact (h q).trans ((congrArg (fun f ↦ transposeFamily (i ≫ f)) hrj).symm.trans (h r).symm))
      (hcol q hc) (hcol r fun l ↦ hrcol _)
    have h' := areHomotopic_transposeFamily h
    rwa [transposeFamily_twice, transposeFamily_twice] at h'
  have : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨q', hb, he⟩ := exists_homotopic_extension_of_base i q hbase
  obtain ⟨e⟩ := isomorphic_limitConeVertex_of_same_base
    ((isLimitDiagram_iff_of_areHomotopic he).1 (isLimitDiagram_functor_of_pointwise q hq)) hr hb
  let v := simplicialLeftConeVertex L
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at he
  obtain ⟨e'⟩ := he
  have e'' :
      HomotopyCategory.mk ((evalAtVertex v D).app (op ⦋0⦌) (functionSpaceVertexEquiv _ D q)) ≅
        HomotopyCategory.mk ((evalAtVertex v D).app (op ⦋0⦌) (functionSpaceVertexEquiv _ D q')) :=
    (SSet.mapHomotopyCategory (evalAtVertex v D)).mapIso e'
  rw [evalAtVertex_app_functionSpaceVertexEquiv, evalAtVertex_app_functionSpaceVertexEquiv] at e''
  refine (isColimitDiagram_iff_of_areHomotopic ?_).2 (hrcol v)
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact ⟨e'' ≪≫ e⟩

/-- For a bound `κ` in any universe, a small `κ`-small shape is already small for a regular
cardinal `κ₀ ≤ κ` in the universe of its simplices. -/
private theorem exists_smaller_regular_bound {L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hL : HasCardinalLT L.N κ) :
    ∃ κ₀ : Cardinal.{u}, HasCardinalLT L.N κ₀ ∧
      ∀ K : SSet.{u + 1}, IsKappaFiltered K κ → IsKappaFiltered K κ₀ := by
  have : Small.{u} L.N := small_of_injective (β := Σ n : ℕ, L _⦋n⦌)
    (f := fun x ↦ ⟨x.dim, x.simplex⟩) fun x y h ↦ by
      rw [SSet.N.ext_iff]
      exact congrArg (fun p : Σ n : ℕ, L _⦋n⦌ ↦ (SSet.S.mk p.2 : L.S)) h
  let μ : Cardinal.{u} := Cardinal.mk (Shrink.{u} L.N)
  have hμ : HasCardinalLT L.N κ ↔ Cardinal.lift.{v} μ < Cardinal.lift.{u} κ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} L.N)]
    rfl
  have hμ' (τ : Cardinal.{u}) : HasCardinalLT L.N τ ↔ μ < τ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} L.N), hasCardinalLT_iff_cardinal_mk_lt]
  have key (κ₀ : Cardinal.{u}) (h₀ : κ₀.IsRegular)
      (h : Cardinal.lift.{v} κ₀ ≤ Cardinal.lift.{u} κ) (K : SSet.{u + 1})
      (hK : IsKappaFiltered K κ) : IsKappaFiltered K κ₀ :=
    (isKappaFiltered_lift_iff.{u + 1, u, v} K κ₀).1
      (IsKappaFiltered.of_le ((isKappaFiltered_lift_iff.{u + 1, v, u} K κ).2 hK) h₀.lift h)
  rcases lt_or_ge μ Cardinal.aleph0 with h | h
  · refine ⟨Cardinal.aleph0, (hμ' _).2 h, key _ Cardinal.isRegular_aleph0 ?_⟩
    rw [Cardinal.lift_aleph0]
    exact Cardinal.aleph0_le_lift.2 hκ.aleph0_le
  · refine ⟨Order.succ μ, (hμ' _).2 (Order.lt_succ μ), key _ (Cardinal.isRegular_succ h) ?_⟩
    rw [Cardinal.lift_succ, Order.succ_le_iff]
    exact hμ.1 hL

/-- **Limits commute with filtered colimits, tested on one cone.** Let `K` be small and
`κ`-filtered, let `L` be small and `κ`-small, and let `q` be a limit cone of shape `L` in the
category of functors `K▹ ⟶ 𝒮`. If all functors in the base of `q` are colimit diagrams, then so is
the functor at its cone point. The bound `κ` can lie in any universe. -/
theorem IsKappaFiltered.isColimitDiagram_vertex_of_isLimitDiagram [FunctorToTypes.Small.{u} K]
    [FunctorToTypes.Small.{u} L] {κ : Cardinal.{v}} (hK : IsKappaFiltered K κ)
    (hL : HasCardinalLT L.N κ)
    (q : simplicialLeftCone L ⟶ (ihom (simplicialRightCone K)).obj spaces.{u})
    (hq : ∀ x : (simplicialRightCone K) _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex x spaces.{u}))
    (hc : ∀ l : L _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
        (q.app (op ⦋0⦌) (leftConeBaseVertex l)))) :
    IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
        (q.app (op ⦋0⦌) (simplicialLeftConeVertex L))) := by
  obtain ⟨κ₀, h₀, h⟩ := exists_smaller_regular_bound hK.2.1 hL
  exact isColimitDiagram_vertex_of_limitCone (h K hK) h₀ q hq hc

/-! ### HTT Lemma 5.3.4.7 -/

/-- Limits of small shape in a category of functors to spaces are computed pointwise. -/
private theorem isLimitDiagram_spaceFunctors_iff_eval {A L : SSet.{u + 1}} [FunctorToTypes.Small.{u} L]
    (q : simplicialLeftCone L ⟶ (ihom A).obj spaces.{u}) :
    IsLimitDiagram q ↔ ∀ a : A _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex a spaces.{u}) :=
  isLimitDiagram_functor_iff q fun a ↦ by
    obtain ⟨c, hc, _, hl⟩ := exists_limitDiagram_spaces (K := L)
      ((simplicialLeftConeDiagram.app L ≫ q) ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hl⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.3.4.7.** A `κ`-small limit of `κ`-continuous functors to spaces is
`κ`-continuous. Here `q` is a limit cone in `Fun(C, 𝒮)` of shape `L`; the values of `q` at the
vertices of `L` are assumed `κ`-continuous, and the value at the cone point is concluded to be.

The spaces are `u`-small and `C` lies in `SSet.{u + 1}`; it need not be small. The bound `κ` lies
in any universe, and the filtered shapes are `w`-small for any `w` with `UnivLE.{w, u}`. The shape
`L` need not be a quasicategory. -/
theorem IsSmallKappaContinuous.of_isLimitDiagram [UnivLE.{w, u}] {C L : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} L] {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, w} C κ) (hL : HasCardinalLT L.N κ)
    (q : simplicialLeftCone L ⟶ (ihom C).obj spaces.{u}) (hq : IsLimitDiagram q)
    (hc : ∀ l : L _⦋0⦌, IsSmallKappaContinuous.{u + 1, v, w}
      ((functionSpaceVertexEquiv C spaces.{u}).symm
        (q.app (op ⦋0⦌) (leftConeBaseVertex l))) κ) :
    IsSmallKappaContinuous.{u + 1, v, w} ((functionSpaceVertexEquiv C spaces.{u}).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex L))) κ := by
  refine ⟨hC, inferInstance, fun {K} _ hK c hcol ↦ ?_⟩
  let : FunctorToTypes.Small.{u} K := fun d ↦ small_map (equivShrink.{w} (K.obj d))
  have hpre (z : ((ihom C).obj spaces.{u}) _⦋0⦌) :
      (functionSpaceVertexEquiv _ spaces.{u}).symm (((pre c).app spaces.{u}).app (op ⦋0⦌) z) =
        c ≫ (functionSpaceVertexEquiv C spaces.{u}).symm z := by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv C spaces.{u}).surjective z
    rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h := hK.isColimitDiagram_vertex_of_isLimitDiagram hL (q ≫ (pre c).app spaces.{u})
    (fun x ↦ by
      rw [Category.assoc, evalAtVertex_pre]
      exact (isLimitDiagram_spaceFunctors_iff_eval q).1 hq _)
    (fun l ↦ (hpre _).symm ▸ (hc l).preserves_colimit hK c hcol)
  exact (hpre _) ▸ h

/-- The full subcategory of `Fun(C, 𝒮)` on the `κ`-continuous functors. -/
def kappaContinuousSpaceFunctors (C : SSet.{u + 1}) (κ : Cardinal.{v}) :
    ((ihom C).obj spaces.{u}).Subcomplex :=
  fullSubcategory _ fun F ↦ IsSmallKappaContinuous.{u + 1, v, w}
    ((functionSpaceVertexEquiv C spaces.{u}).symm (HomotopyCategory.objEquiv F)) κ

/-- The vertices of the full subcategory are the `κ`-continuous functors. -/
theorem mem_kappaContinuousSpaceFunctors_vertex {C : SSet.{u + 1}} {κ : Cardinal.{v}}
    (F : ((ihom C).obj spaces.{u}) _⦋0⦌) :
    F ∈ (kappaContinuousSpaceFunctors.{u, v, w} C κ).obj (op ⦋0⦌) ↔
      IsSmallKappaContinuous.{u + 1, v, w} ((functionSpaceVertexEquiv C spaces.{u}).symm F) κ :=
  mem_fullSubcategory_obj_zero _ F

variable {C : SSet.{u + 1}} {κ : Cardinal.{v}} [UnivLE.{w, u}] [FunctorToTypes.Small.{u} L]

/-- **HTT Lemma 5.3.4.7**, for the full subcategory: each `κ`-small diagram of `κ`-continuous
functors has a limit in the full subcategory which is also a limit in `Fun(C, 𝒮)`. -/
theorem exists_limitDiagram_kappaContinuousSpaceFunctors
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, w} C κ) (hL : HasCardinalLT L.N κ)
    (p : L ⟶ (kappaContinuousSpaceFunctors.{u, v, w} C κ : SSet.{u + 1})) :
    ∃ c : simplicialLeftCone L ⟶ (kappaContinuousSpaceFunctors.{u, v, w} C κ : SSet.{u + 1}),
      simplicialLeftConeDiagram.app L ≫ c = p ∧ IsLimitDiagram c ∧
        IsLimitDiagram (c ≫ (kappaContinuousSpaceFunctors.{u, v, w} C κ).ι) := by
  let A := kappaContinuousSpaceFunctors.{u, v, w} C κ
  let : ((ihom C).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (A : SSet.{u + 1}).Quasicategory := by
    unfold A kappaContinuousSpaceFunctors
    infer_instance
  obtain ⟨q, hq, hlim, _⟩ := exists_pointwiseLimitDiagram (p ≫ A.ι) fun a ↦ by
    obtain ⟨c, hc, _, hl⟩ := exists_limitDiagram_spaces (K := L)
      ((p ≫ A.ι) ≫ evalAtVertex a spaces.{u})
    exact ⟨c, hc, hl⟩
  have hbase (l : L _⦋0⦌) : IsSmallKappaContinuous.{u + 1, v, w}
      ((functionSpaceVertexEquiv C spaces.{u}).symm
        (q.app (op ⦋0⦌) (leftConeBaseVertex l))) κ := by
    apply (mem_kappaContinuousSpaceFunctors_vertex _).1
    have h := ConcreteCategory.congr_hom (congr_app hq (op ⦋0⦌)) l
    change q.app (op ⦋0⦌) (leftConeBaseVertex l) = (p.app (op ⦋0⦌) l).val at h
    rw [h]
    exact (p.app (op ⦋0⦌) l).property
  have hrange : Subcomplex.range q ≤ A := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change IsSmallKappaContinuous.{u + 1, v, w}
      ((functionSpaceVertexEquiv C spaces.{u}).symm (q.app (op ⦋0⦌) x)) κ
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) L x with ⟨a, rfl⟩ | ⟨l, rfl⟩
    · have ha : a = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst a
      rw [← simplicialLeftConeVertex_eq]
      exact .of_isLimitDiagram hC hL q hlim hbase
    · exact hbase l
  refine ⟨Subcomplex.lift q hrange, ?_, ?_, ?_⟩
  · apply (cancel_mono A.ι).1
    rw [Category.assoc]
    exact hq
  · exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _)
      (Subcomplex.lift q hrange) hlim
  · exact hlim

/-- The inclusion of the `κ`-continuous functors into `Fun(C, 𝒮)` preserves and reflects
`κ`-small limits. -/
theorem isLimitDiagram_kappaContinuousSpaceFunctors_iff
    (hC : HasSmallKappaFilteredColimits.{u + 1, v, w} C κ) (hL : HasCardinalLT L.N κ)
    (c : simplicialLeftCone L ⟶ (kappaContinuousSpaceFunctors.{u, v, w} C κ : SSet.{u + 1})) :
    IsLimitDiagram c ↔ IsLimitDiagram (c ≫ (kappaContinuousSpaceFunctors.{u, v, w} C κ).ι) := by
  let A := kappaContinuousSpaceFunctors.{u, v, w} C κ
  let : ((ihom C).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (A : SSet.{u + 1}).Quasicategory := by
    unfold A kappaContinuousSpaceFunctors
    infer_instance
  refine ⟨fun hc ↦ ?_, fun hc ↦ isLimitDiagram_of_fullyFaithful
    (isFullyFaithful_fullSubcategory_ι _) c hc⟩
  obtain ⟨c', hb, hc', hι⟩ := exists_limitDiagram_kappaContinuousSpaceFunctors hC hL
    (simplicialLeftConeDiagram.app L ≫ c)
  exact isLimitDiagram_comp_of_base_eq A.ι hb.symm hc hc' hι

end

end HigherToposTheory
