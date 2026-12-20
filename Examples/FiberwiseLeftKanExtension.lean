module

import HigherToposTheory.Chapter4.FiberwiseLeftKanExtension

/-!
The full inclusion of the terminal vertex of the interval is proper and coCartesian over the
interval. Over the terminal vertex the fiber restriction has the actual comma inclusion from
HTT Lemma 4.3.3.9. The ordinary equivalence applies to the unique diagram into a point.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.FiberwiseLeftKanExtension
open HigherToposTheory.FullInclusionKanExtension (identityLeftExtension identityLeftExtension_isLeftKan_iff)
open LeanFormalizations.Quasicategories (leftHornInclusions leftFibrations
  cocartesianFibrations_of_leftFibrations isCocartesianEdge_of_leftFibrations)
open scoped Simplicial

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev start : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev finish : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private def P : ObjectProperty I.HomotopyCategory :=
  fun a ↦ stdSimplex.obj₀Equiv (HomotopyCategory.objEquiv a) = 1
private abbrev q := inclusion P
private abbrev p := 𝟙 I

private theorem proper : ¬ IsIso q := by
  intro h
  have e := ConcreteCategory.congr_hom (congr_app (IsIso.inv_hom_id q) (op ⦋0⦌)) start
  change ((inv q).app (op ⦋0⦌) start).val = start at e
  have hmem := (mem_fullSubcategory_obj_zero P _).1 ((inv q).app (op ⦋0⦌) start).property
  rw [e] at hmem
  change stdSimplex.obj₀Equiv start = 1 at hmem
  rw [Equiv.apply_symm_apply] at hmem
  exact Fin.zero_ne_one hmem

private theorem qLeft : leftFibrations q := by
  intro X Y h hh
  obtain ⟨i, hi⟩ := hh
  rename_i n
  refine ⟨fun {a b} sq ↦ ?_⟩
  let v : (Δ[n + 1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let z : (Λ[n + 1, i] : SSet.{0}) _⦋0⦌ := ⟨v, by
    apply (mem_horn_iff_notMem_range v i).2
    refine ⟨Fin.last (n + 1), hi.ne', ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k
    have : (Fin.last (n + 1)).val = 0 := congrArg Fin.val hk.symm
    simp at this⟩
  have hv : stdSimplex.obj₀Equiv (b.app (op ⦋0⦌) v) = 1 := by
    have hz := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) z
    change (a.app (op ⦋0⦌) z).val = b.app (op ⦋0⦌) v at hz
    rw [← hz]
    exact (mem_fullSubcategory_obj_zero P _).1 (a.app _ z).property
  let m := stdSimplex.fullyFaithful.preimage b
  have hm := stdSimplex.fullyFaithful.map_preimage b
  have hb : Subcomplex.range b ≤ fullSubcategory I P := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change stdSimplex.obj₀Equiv (b.app (op ⦋0⦌) x) = 1
    have h₀ : m.toOrderHom 0 = 1 := by
      rw [← hm] at hv
      exact hv
    have hx : m.toOrderHom 0 ≤ m.toOrderHom (stdSimplex.obj₀Equiv x) :=
      m.toOrderHom.monotone (Fin.zero_le _)
    rw [← hm]
    change m.toOrderHom (stdSimplex.obj₀Equiv x) = 1
    rw [h₀] at hx
    exact le_antisymm (Fin.le_last _) hx
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift b hb, ?_, Subcomplex.lift_ι _ _⟩
  apply (cancel_mono q).1
  rw [Category.assoc, Subcomplex.lift_ι, sq.w]

private theorem pLeft : leftFibrations p :=
  MorphismProperty.rlp_of_isIso _ _

private theorem pCo : IsCocartesianFibration p :=
  (isCocartesianFibration_iff_shared _).2 (cocartesianFibrations_of_leftFibrations _ pLeft)

private theorem qCo : IsCocartesianFibration q :=
  (isCocartesianFibration_iff_shared _).2 (cocartesianFibrations_of_leftFibrations _ qLeft)

private theorem preserves (e : Δ[1] ⟶ (fullSubcategory I P : SSet.{0}))
    (_ : IsCocartesianEdge q e) : IsCocartesianEdge p (e ≫ q) :=
  (isCocartesianEdge_iff_shared _ _).2 (isCocartesianEdge_of_leftFibrations _ pLeft _)

private def atFinish : (Δ[0] : SSet.{0}) ⟶ Fiber p finish :=
  pullback.lift (point finish) (𝟙 _) (by simp [p])

example : ¬ IsIso q ∧ IsRightAnodyne (fiberCommaIn P p finish atFinish) :=
  ⟨proper, isRightAnodyne_fiberCommaIn P (Category.comp_id q) pCo qCo preserves finish atFinish⟩

private theorem pointCone_colimit {K : SSet.{0}} (F : simplicialJoin K (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsColimitDiagram F := by
  rw [IsColimitDiagram, IsInfinityColimit, LeanFormalizations.Quasicategories.isInitial_iff_boundary]
  intro n f _
  let r := simplicialJoinInl K Δ[0] ≫ F
  let a := (simplicialUndercategoryHomEquiv r (Δ[n + 1] : SSet.{0})).symm
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨a, (simplicialUndercategoryHomEquiv r _).injective
    (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩

example : ∀ y : I _⦋0⦌, (identityLeftExtension (fiberProperty P p y)
    (fiberIn p y ≫ stdSimplex.isTerminalObj₀.from I)).IsLeftKan := by
  have h := (identityLeftExtension_isLeftKan_iff P (stdSimplex.isTerminalObj₀.from I)).2
    (fun x ↦ pointCone_colimit (PointwiseKanExtension.inducedCommaCone P _ x))
  exact (identityLeftExtension_isLeftKan_iff_fibers P (Category.comp_id q) pCo qCo preserves _).1 h
