module

public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter6.ConnectiveObjects
public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import all HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import all HigherToposTheory.Chapter2.RightFibrationEquivalences
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.HypercompleteSheaves

/-!
# Finite limits of `∞`-connective objects

A full subcategory of an ∞-category with finite colimits which contains the initial objects and is
stable under pushouts is stable under all finite colimits. This is the stability analogue of
[HTT Corollary 4.4.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=314) (April 9, 2017,
printed p. 296). Dually, a full subcategory of an ∞-category with finite limits which contains the
final objects and is stable under pullbacks is stable under finite limits.

In an ∞-topos the `∞`-connective objects contain the final objects and are stable under pullbacks
([HTT Proposition 6.5.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680)), so they are
stable under finite limits. Every morphism between `∞`-connective objects is `∞`-connective, and in
particular an effective epimorphism.

## Main results

- `stableUnderColimitsOfShape_of_finite`: initial objects and pushouts give all finite colimits.
- `isStableUnderFiniteLimits_of_isPullbackSquare`: final objects and pullbacks give all finite
  limits.
- `ConnectivityAmbient.isNConnective_top_of_isNConnectiveObject`: every morphism between
  `∞`-connective objects is `∞`-connective.
- `ConnectivityAmbient.isNConnectiveObject_top_of_isPullbackSquare`: pullbacks of `∞`-connective
  objects.
- `IsInfinityTopos.isStableUnderFiniteLimits_infinityConnectiveObjects`: finite limits of
  `∞`-connective objects of an ∞-topos are `∞`-connective.

## Proofs

For colimits, the full subcategory has an initial object and pushouts, which are computed in the
ambient ∞-category. By Corollary 4.4.2.4 it has finite colimits, and by Proposition 4.4.2.7 the
inclusion preserves them. Any other colimit cone has an equivalent cone point. The statement about
limits is obtained in the opposite ∞-category. For `∞`-connective objects, the morphism `b ⟶ c`
between `∞`-connective objects is `∞`-connective by Proposition 6.5.1.16(5), its base change
`x ⟶ a` is `∞`-connective by Proposition 6.5.1.16(6), and so is the composite `x ⟶ a ⟶ 1`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsInitial IsFinal exists_edge_of_homotopyCategory_hom
  quasicategory_op simplicialJoinOpIso simplicialJoinOpIso_inl yonedaEquiv_map_op)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod
open CartesianMonoidalCategory (lift)

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Finite colimits from initial objects and pushouts -/

section Colimits

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isKappaClosed_aleph0 (hC : AdmitsFiniteColimits C) :
    IsKappaClosed C Cardinal.aleph0.{u} := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
  intro K hK p
  let : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
  exact (admitsFiniteColimits_iff_exists_isInfinityColimit C).1 hC K p

private instance finite_initial : (⊥_ SSet.{u}).Finite := by
  have : Mono (initial.to (Δ[0] : SSet.{u})) := inferInstance
  exact SSet.finite_of_mono (initial.to (Δ[0] : SSet.{u}))

private abbrev emptyConeIso : (Δ[0] : SSet.{u}) ≅ simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) :=
  simplicialJoinLeftUnitIso (initialIsInitial (C := SSet.{u})) (Δ[0] : SSet.{u})

/-- A cocone on the empty diagram is determined by its cone point. -/
private theorem emptyCone_eq {D : SSet.{u}} (f : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ D) :
    f = emptyConeIso.inv ≫ SSet.const (rightConePoint f) := by
  have hhom : emptyConeIso.{u}.hom = simplicialJoinInr (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) := rfl
  rw [Iso.eq_inv_comp, hhom]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

/-- The cone point of a colimit cocone on the empty diagram is initial. -/
private theorem isInitial_rightConePoint_empty {D : SSet.{u}}
    {f : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ D} (hf : IsColimitDiagram f) :
    IsInitial D (rightConePoint f) := by
  rw [isInitial_iff_isColimitDiagram_empty, ← emptyCone_eq]
  exact hf

/-- **Stability under finite colimits.** Let `C` be an ∞-category with finite colimits, and let `P`
be a full subcategory which is closed under equivalences, contains the initial objects, and is
stable under pushouts. Then `P` is stable under colimits of every finite shape. -/
theorem stableUnderColimitsOfShape_of_finite (hC : AdmitsFiniteColimits C)
    (P : ObjectProperty C.HomotopyCategory)
    (hIso : ∀ {x y : C _⦋0⦌}, (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) →
      P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y))
    (hInit : ∀ x : C _⦋0⦌, IsInitial C x → P (HomotopyCategory.mk x))
    (hPush : StableUnderColimitsOfShape P (Λ[2, 0] : SSet.{u}))
    (K : SSet.{u}) [K.Finite] : StableUnderColimitsOfShape P K := by
  let D := fullSubcategory C P
  let : (D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  have hκ := isKappaClosed_aleph0 hC
  have hfin (B : SSet.{u}) [B.Finite] : HasCardinalLT B.N Cardinal.aleph0.{u} :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff B).2 inferInstance
  -- The empty shape.
  have hE : StableUnderColimitsOfShape P (⊥_ SSet.{u}) := by
    intro p _ c hc
    refine (congrArg (fun x ↦ P (HomotopyCategory.mk x)) (vertex_apex p c)).mp ?_
    exact hInit _ (isInitial_rightConePoint_empty
      ((isInfinityColimit_iff_isColimitDiagram p c).1 hc))
  -- The full subcategory has pushouts and an initial object.
  have hDPush : AdmitsPushouts (D : SSet.{u}) := by
    rw [admitsPushouts_iff_exists_isInfinityColimit]
    intro q
    obtain ⟨c, hc⟩ := hκ.exists_colimit (hfin _) (q ≫ D.ι)
    obtain ⟨cD, _, hcD⟩ := ambient_colimit_lifts P hPush q c hc
    exact ⟨cD, hcD⟩
  have hDInit : HasInitialObject (D : SSet.{u}) := by
    let q : (⊥_ SSet.{u}) ⟶ (D : SSet.{u}) := initial.to _
    obtain ⟨c, hc⟩ := hκ.exists_colimit (hfin _) (q ≫ D.ι)
    obtain ⟨cD, _, hcD⟩ := ambient_colimit_lifts P hE q c hc
    exact ⟨_, isInitial_rightConePoint_empty
      ((isInfinityColimit_iff_isColimitDiagram q cD).1 hcD)⟩
  have hDFin : AdmitsFiniteColimits (D : SSet.{u}) :=
    (admitsFiniteColimits_iff_hasInitialObject_and_admitsPushouts _).2 ⟨hDInit, hDPush⟩
  -- The inclusion preserves finite colimits.
  have hPres : PreservesFiniteColimits D.ι := by
    refine (preservesFiniteColimits_iff_preservesInitialObjects_and_preservesPushouts hDFin
      D.ι).2 ⟨fun y hy ↦ ?_, fun c hc ↦ preserves_shape_of_stable P hκ (hfin _) hPush c hc⟩
    rw [isInitial_iff_isColimitDiagram_empty] at hy ⊢
    have h := preserves_shape_of_stable P hκ (hfin _) hE _ hy
    rwa [Category.assoc, SSet.const_comp] at h
  intro p hp c hc
  let pD := Subcomplex.lift p hp
  obtain ⟨g, hbase, hcol⟩ := hDFin K pD
  have hbase' : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ (g ≫ D.ι) = p := by
    rw [← Category.assoc, hbase, Subcomplex.lift_ι]
  let c' := (simplicialUndercategoryVertexEquiv p).symm ⟨g ≫ D.ι, hbase'⟩
  have hc' : IsInfinityColimit p c' := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hPres K g hcol
  have hA : P (HomotopyCategory.mk (Apex p c')) := by
    rw [← vertex_apex, Equiv.apply_symm_apply]
    exact apex_in_full_of_cone P (g ≫ D.ι) (by
      rintro d _ ⟨z, rfl⟩
      exact (g.app d z).property)
  obtain ⟨e⟩ := colimit_iso p hc' hc
  exact hIso ((mapHomotopyCategory (simplicialUndercategoryProjection p)).mapIso e) hA

end Colimits

/-! ### Finite limits from final objects and pullbacks -/

section Limits

variable {X : SSet.{u}} [X.Quasicategory]

private theorem finite_op' {K : SSet.{u}} [K.Finite] : K.op.Finite :=
  ⟨Finite.of_injective _ (SSet.N.opEquiv (X := K)).injective⟩

/-- An equivalence of the opposite gives an equivalence in the reverse direction. -/
private theorem nonempty_iso_of_op [X.op.Quasicategory] {x y : X _⦋0⦌}
    (e : HomotopyCategory.mk (opObjEquiv.symm x) ≅ HomotopyCategory.mk (opObjEquiv.symm y)) :
    Nonempty (HomotopyCategory.mk y ≅ HomotopyCategory.mk x) := by
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom e.hom
  have hi : IsIso (homMk f) := by rw [hf]; exact Iso.isIso_hom e
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 hi
  have : IsIso (homMk (restoreEdge f)) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨restoreInverse i⟩
  exact ⟨@asIso _ _ _ _ (homMk (restoreEdge f)) this⟩

omit [X.Quasicategory] in
/-- The cone point of the opposite cocone. -/
private theorem rightConePoint_oppositeLimitConeDiagram {K : SSet.{u}}
    (q : simplicialLeftCone K ⟶ X) :
    rightConePoint (oppositeLimitConeDiagram q) =
      opObjEquiv.symm (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  have h : simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    change _ = (stdSimplex.opIso ⦋0⦌).inv ≫ (opFunctor.map
      (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫
        (simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom) ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
    rw [simplicialJoinOpIso_inl]
    change _ = (stdSimplex.opIso ⦋0⦌).inv ≫ simplicialJoinInr K.op (Δ[0] : SSet.{u}).op ≫
      simplicialJoinBifunctor.map (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom)
    rw [simplicialJoinInr_naturality, Iso.inv_hom_id_assoc]
    rfl
  change SSet.yonedaEquiv (simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫
    opFunctor.map q) = _
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, yonedaEquiv_map_op,
    SSet.yonedaEquiv_comp]
  rfl

/-- **Stability under finite limits.** Let `X` be an ∞-category with finite limits, and let `P` be a
full subcategory which is closed under equivalences, contains the final objects, and contains the
corner `(0, 0)` of every pullback square whose other three corners belong to `P`. Then `P` is stable
under finite limits. -/
theorem isStableUnderFiniteLimits_of_isPullbackSquare (hX : AdmitsFiniteColimits X.op)
    (P : ObjectProperty X.HomotopyCategory)
    (hIso : ∀ {x y : X _⦋0⦌}, (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) →
      P (HomotopyCategory.mk x) → P (HomotopyCategory.mk y))
    (hFinal : ∀ x : X _⦋0⦌, IsFinal X x → P (HomotopyCategory.mk x))
    (hPull : ∀ s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, IsPullbackSquare s →
      P (HomotopyCategory.mk (s.app (op ⦋0⦌) (squareShapeVertex 1 0))) →
      P (HomotopyCategory.mk (s.app (op ⦋0⦌) (squareShapeVertex 0 1))) →
      P (HomotopyCategory.mk (s.app (op ⦋0⦌) (squareShapeVertex 1 1))) →
      P (HomotopyCategory.mk (s.app (op ⦋0⦌) (squareShapeVertex 0 0)))) :
    IsStableUnderFiniteLimits P := by
  let : X.op.Quasicategory := quasicategory_op
  let P' := PointwiseKanExtension.oppositeObjectProperty P
  have hP' (x : X _⦋0⦌) :
      P' (HomotopyCategory.mk (opObjEquiv.symm x)) ↔ P (HomotopyCategory.mk x) :=
    PointwiseKanExtension.oppositeObjectProperty_mk P x
  have hP'' (w : X.op _⦋0⦌) :
      P' (HomotopyCategory.mk w) ↔ P (HomotopyCategory.mk (opObjEquiv w)) := by
    simpa using hP' (opObjEquiv w)
  have hIso' {a b : X.op _⦋0⦌} (e : HomotopyCategory.mk a ≅ HomotopyCategory.mk b)
      (ha : P' (HomotopyCategory.mk a)) : P' (HomotopyCategory.mk b) := by
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective a
    obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective b
    obtain ⟨e'⟩ := nonempty_iso_of_op e
    exact (hP' y).2 (hIso e'.symm ((hP' x).1 ha))
  have hInit' (a : X.op _⦋0⦌) (ha : IsInitial X.op a) : P' (HomotopyCategory.mk a) := by
    obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective a
    rw [hP']
    exact hFinal x ((isFinal_iff_isInitial_op x).2 ha)
  have hPush' : StableUnderColimitsOfShape P' (Λ[2, 0] : SSet.{u}) := by
    intro p hp c hc
    let f := (simplicialUndercategoryVertexEquiv p c).val
    have hf : IsColimitDiagram f := (isInfinityColimit_iff_isColimitDiagram p c).1 hc
    have hfp : simplicialJoinInl _ _ ≫ f = p := (simplicialUndercategoryVertexEquiv p c).property
    let s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X.op := horn20RightConeIsoSquare.inv ≫ f
    let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
    let t := opFunctor.preimage (squareOpIso.hom ≫ s)
    have hts : opFunctor.map t = squareOpIso.hom ≫ s := Functor.map_preimage _ _
    have ht : IsPullbackSquare t := by
      rw [isPullbackSquare_iff_isPushoutSquare_op, hts, Iso.inv_hom_id_assoc, IsPushoutSquare,
        Iso.hom_inv_id_assoc]
      exact hf
    have hcone : horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌)
        (simplicialRightConeVertex _) = squareShapeVertex 1 1 := by
      have h := congrArg (fun g ↦ g.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))
        horn20RightConeIsoSquare_hom_inr.{u}
      apply (ConcreteCategory.bijective_of_isIso (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1
      refine h.trans ?_
      rfl
    have hvert (i j : Fin 2) : t.app (op ⦋0⦌) (squareShapeVertex i j) = opObjEquiv (f.app (op ⦋0⦌)
        (horn20RightConeIsoSquare.inv.app (op ⦋0⦌) (squareShapeVertex i.rev j.rev))) := by
      have h := ConcreteCategory.congr_hom (congr_app hts (op ⦋0⦌))
        (opObjEquiv.symm (squareShapeVertex i j))
      have hsq : squareOpIso.{u}.hom.app (op ⦋0⦌) (opObjEquiv.symm (squareShapeVertex i j)) =
          squareShapeVertex i.rev j.rev := by
        fin_cases i <;> fin_cases j <;> rfl
      change opObjEquiv.symm (t.app (op ⦋0⦌) (squareShapeVertex i j)) =
        f.app (op ⦋0⦌) (horn20RightConeIsoSquare.inv.app (op ⦋0⦌)
          (squareOpIso.hom.app (op ⦋0⦌) (opObjEquiv.symm (squareShapeVertex i j)))) at h
      rw [hsq] at h
      rw [← h, Equiv.apply_symm_apply]
    have hbase (i j : Fin 2) (hij : ¬ (i = 0 ∧ j = 0)) :
        P (HomotopyCategory.mk (t.app (op ⦋0⦌) (squareShapeVertex i j))) := by
      rw [hvert]
      let z := horn20RightConeIsoSquare.inv.app (op ⦋0⦌) (squareShapeVertex i.rev j.rev)
      have hz : horn20RightConeIsoSquare.hom.app (op ⦋0⦌) z = squareShapeVertex i.rev j.rev :=
        ConcreteCategory.congr_hom (congr_app horn20RightConeIsoSquare.inv_hom_id (op ⦋0⦌)) _
      rcases simplicialJoin_vertex_mem_range _ _ z with ⟨k, hk⟩ | ⟨x, hx⟩
      · refine (hP'' _).1 ?_
        change P' (HomotopyCategory.mk (f.app (op ⦋0⦌) z))
        rw [← hk]
        change P' (HomotopyCategory.mk ((simplicialJoinInl _ _ ≫ f).app (op ⦋0⦌) k))
        rw [hfp]
        exact (mem_fullSubcategory_obj_zero P' _).1 (hp _ ⟨k, rfl⟩)
      · exfalso
        have hx' : z = simplicialRightConeVertex _ := by
          rw [← hx]
          obtain rfl : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
            stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
          rfl
        rw [hx', hcone] at hz
        have h₁ := stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.fst hz)
        have h₂ := stdSimplex.obj₀Equiv.symm.injective (congrArg Prod.snd hz)
        apply hij
        constructor
        · have h := congrArg Fin.rev h₁
          simp only [Fin.rev_rev] at h
          exact h.symm
        · have h := congrArg Fin.rev h₂
          simp only [Fin.rev_rev] at h
          exact h.symm
    have h00 := hPull t ht (hbase 1 0 (by decide)) (hbase 0 1 (by decide)) (hbase 1 1 (by decide))
    rw [hvert] at h00
    have hz0 : horn20RightConeIsoSquare.inv.app (op ⦋0⦌) (squareShapeVertex 1 1) =
        (simplicialRightConeVertex (Λ[2, 0] : SSet.{u}) :
          (simplicialJoin (Λ[2, 0] : SSet.{u}) (Δ[0] : SSet.{u})) _⦋0⦌) := by
      apply (ConcreteCategory.bijective_of_isIso (horn20RightConeIsoSquare.{u}.hom.app (op ⦋0⦌))).1
      exact (ConcreteCategory.congr_hom (congr_app horn20RightConeIsoSquare.inv_hom_id (op ⦋0⦌))
        _).trans hcone.symm
    rw [show squareShapeVertex.{u} (0 : Fin 2).rev (0 : Fin 2).rev = squareShapeVertex 1 1 from rfl,
      hz0] at h00
    have hapex : rightConePoint f = f.app (op ⦋0⦌) (simplicialRightConeVertex _) := cone_apex f
    refine (congrArg (fun x ↦ P' (HomotopyCategory.mk x)) (vertex_apex p c)).mp ?_
    change P' (HomotopyCategory.mk (rightConePoint f))
    rw [hapex]
    exact (hP'' _).2 h00
  intro K _ q hq hb
  let : K.op.Finite := finite_op'
  let r := oppositeLimitConeDiagram q
  let p' := simplicialJoinInl K.op (Δ[0] : SSet.{u}) ≫ r
  let c' := (simplicialUndercategoryVertexEquiv p').symm ⟨r, rfl⟩
  have hc' : IsInfinityColimit p' c' := by
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq
  have hp' : Subcomplex.range p' ≤ fullSubcategory X.op P' := by
    have hbase : p' = opFunctor.map (simplicialLeftConeDiagram.app K ≫ q) := by
      change simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫
        opFunctor.map q = _
      rw [simplicialLeftConeOpIso_inv_diagram_assoc, Functor.map_comp]
    rw [hbase]
    apply range_le_fullSubcategory_of_vertices
    intro k
    exact (hP' _).2 (hb (opObjEquiv k))
  have h := stableUnderColimitsOfShape_of_finite hX P' hIso' hInit' hPush' K.op p' hp' c' hc'
  have h2 := (congrArg (fun x ↦ P' (HomotopyCategory.mk x)) (vertex_apex p' c')).mpr h
  rw [Equiv.apply_symm_apply] at h2
  change P' (HomotopyCategory.mk (rightConePoint r)) at h2
  have h := h2
  rwa [rightConePoint_oppositeLimitConeDiagram, hP'] at h

end Limits

/-! ### `∞`-connective objects -/

section Connective

variable {C : SSet.{u}}

/-- The four sides of a square. -/
private theorem exists_isSquareWithSides (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    ∃ (xa : Edge (s.app (op ⦋0⦌) (squareShapeVertex 0 0)) (s.app (op ⦋0⦌) (squareShapeVertex 1 0)))
      (xb : Edge (s.app (op ⦋0⦌) (squareShapeVertex 0 0)) (s.app (op ⦋0⦌) (squareShapeVertex 0 1)))
      (ac : Edge (s.app (op ⦋0⦌) (squareShapeVertex 1 0)) (s.app (op ⦋0⦌) (squareShapeVertex 1 1)))
      (bc : Edge (s.app (op ⦋0⦌) (squareShapeVertex 0 1)) (s.app (op ⦋0⦌) (squareShapeVertex 1 1))),
      IsSquareWithSides s xa xb ac bc :=
  ⟨Edge.mk (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s))
      ((edge_δ_one _).trans rfl) ((edge_δ_zero _).trans rfl),
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s))
      ((edge_δ_one _).trans rfl) ((edge_δ_zero _).trans rfl),
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s))
      ((edge_δ_one _).trans rfl) ((edge_δ_zero _).trans rfl),
    Edge.mk (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s))
      ((edge_δ_one _).trans rfl) ((edge_δ_zero _).trans rfl),
    ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
      Equiv.symm_apply_apply _ _⟩⟩

namespace ConnectivityAmbient

/-- **Morphisms between `∞`-connective objects.** Every morphism between `∞`-connective objects is
`∞`-connective, and in particular an effective epimorphism. -/
theorem isNConnective_top_of_isNConnectiveObject (hC : ConnectivityAmbient C) {x y : C _⦋0⦌}
    (f : Edge x y) (hx : IsNConnectiveObject ⊤ x) (hy : IsNConnectiveObject ⊤ y) :
    IsNConnective ⊤ f := by
  have := hC.quasicategory
  obtain ⟨t, g, ht, hg⟩ := isNConnectiveObject_iff_exists.1 hy
  obtain ⟨h, hh⟩ := exists_edge_of_homotopyCategory_hom (homMk f ≫ homMk g)
  have hh' : IsNConnective ⊤ h := (isNConnectiveObject_iff ht h).1 hx
  refine isNConnective_top_iff.2 fun n ↦ ?_
  exact hC.isNConnective_of_comp_of_succ hh.symm (isNConnective_top_iff.1 hg (n + 1))
    (isNConnective_top_iff.1 hh' n)

/-- **Pullbacks of `∞`-connective objects.** In a pullback square whose corners `(1, 0)`, `(0, 1)`
and `(1, 1)` are `∞`-connective, the corner `(0, 0)` is `∞`-connective. -/
theorem isNConnectiveObject_top_of_isPullbackSquare (hC : ConnectivityAmbient C)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s)
    (h₁₀ : IsNConnectiveObject ⊤ (s.app (op ⦋0⦌) (squareShapeVertex 1 0)))
    (h₀₁ : IsNConnectiveObject ⊤ (s.app (op ⦋0⦌) (squareShapeVertex 0 1)))
    (h₁₁ : IsNConnectiveObject ⊤ (s.app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsNConnectiveObject ⊤ (s.app (op ⦋0⦌) (squareShapeVertex 0 0)) := by
  have := hC.quasicategory
  obtain ⟨xa, xb, ac, bc, hsq⟩ := exists_isSquareWithSides s
  have hbc := hC.isNConnective_top_of_isNConnectiveObject bc h₀₁ h₁₁
  have hxa := hC.isNConnective_of_isPullbackSquare hs hsq hbc
  obtain ⟨t, g, ht, hg⟩ := isNConnectiveObject_iff_exists.1 h₁₀
  obtain ⟨h, hh⟩ := exists_edge_of_homotopyCategory_hom (homMk xa ≫ homMk g)
  exact isNConnectiveObject_iff_exists.2 ⟨t, h, ht, hC.isNConnective_comp hh.symm hxa hg⟩

/-- `∞`-connectivity of objects is invariant under equivalence. -/
theorem isNConnectiveObject_of_iso (hC : ConnectivityAmbient C) {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) {n : WithBot (WithTop ℕ)}
    (hx : IsNConnectiveObject n x) : IsNConnectiveObject n y :=
  hC.isNConnectiveObject_of_retract e.inv e.hom e.inv_hom_id hx

/-- The ∞-connective objects in a connectivity ambient are closed under finite limits. -/
theorem isStableUnderFiniteLimits_infinityConnectiveObjects (hC : ConnectivityAmbient C) :
    IsStableUnderFiniteLimits
      (fun a : C.HomotopyCategory ↦ IsNConnectiveObject ⊤ (HomotopyCategory.objEquiv a)) := by
  let := hC.quasicategory
  have hFinite := (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram C).2
    hC.exists_isLimitDiagram
  exact isStableUnderFiniteLimits_of_isPullbackSquare hFinite _
    (fun e hx ↦ hC.isNConnectiveObject_of_iso e hx)
    (fun x hx ↦ isNConnectiveObject_of_isFinal hx ⊤)
    (fun _ hs h₁₀ h₀₁ h₁₁ ↦ hC.isNConnectiveObject_top_of_isPullbackSquare hs h₁₀ h₀₁ h₁₁)

end ConnectivityAmbient

end Connective

section InfinityTopos

variable {X : SSet.{u + 1}}

/-- The full subcategory of `∞`-connective objects. -/
abbrev infinityConnectiveObjects (X : SSet.{u + 1}) : ObjectProperty X.HomotopyCategory :=
  fun a ↦ IsNConnectiveObject ⊤ (HomotopyCategory.objEquiv a)

/-- **Finite limits of `∞`-connective objects.** In an ∞-topos, the cone point of a limit cone over
a finite diagram of `∞`-connective objects is `∞`-connective. The empty diagram is included: final
objects are `∞`-connective. -/
theorem IsInfinityTopos.isStableUnderFiniteLimits_infinityConnectiveObjects
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsStableUnderFiniteLimits (infinityConnectiveObjects X) :=
  hX.connectivityAmbient.isStableUnderFiniteLimits_infinityConnectiveObjects

/-- **Morphisms between `∞`-connective objects of an ∞-topos** are effective epimorphisms. -/
theorem IsInfinityTopos.isEffectiveEpimorphism_of_isNConnectiveObject
    (hX : IsInfinityTopos.{u, u + 1} X) {x y : X _⦋0⦌} (f : Edge x y)
    (hx : IsNConnectiveObject ⊤ x) (hy : IsNConnectiveObject ⊤ y) : IsEffectiveEpimorphism f :=
  (isNConnective_zero_iff f).1
    ((hX.connectivityAmbient.isNConnective_top_of_isNConnectiveObject f hx hy).mono le_top)

end InfinityTopos

end

end HigherToposTheory
