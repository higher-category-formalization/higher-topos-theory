module

import HigherToposTheory.Chapter3.LeftConeDerivedComparison
import all Examples.LeftConeCartesianRestriction

/-! Moving (nonconstant) positive and negative witnesses for HTT Proposition
3.3.4.2, Part (b) (`HigherToposTheory/Chapter3/LeftConeDerivedComparison.lean`),
over the left cone of the non-singleton discrete category `Discrete Bool`.

1. **Positive moving cone `posDiagram`:** sends `true` to the naturally marked
   point `Δ⁰♯`, `false` to the empty marked simplicial set `N(∅)♯`, and the cone
   point to `Δ⁰♯`. Its restriction to `(Discrete Bool)ᵒᵖ` is nonconstant and
   projectively cofibrant, and the colimit comparison `colimit ⟶ Δ⁰♯` is an
   isomorphism. Both condition (1) (`ClassifierLeftConeIsLimit`) and condition
   (2) (`IsCartesianEquivalence` of `leftConeRestrictionInclusion`) hold.
2. **Negative moving cone `negDiagram`:** sends both objects of `Discrete Bool`
   to `N(∅)♯` and the cone point to `Δ⁰♯`. Its colimit over `(Discrete Bool)ᵒᵖ`
   is empty while the cone value is nonempty, so the colimit comparison fails to
   be an absolute Cartesian equivalence. Both condition (1) and condition (2)
   fail. -/

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open LeftConeCartesianRestrictionExamples
open scoped Simplicial

namespace LeftConeDerivedComparisonExamples

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev ptMarked : MarkedSSet.{0} :=
  MarkedSSet.sharp.obj (Δ[0] : SSet.{0})

private abbrev emptyMarked : MarkedSSet.{0} :=
  MarkedSSet.sharp.obj (nerve (Discrete PEmpty.{1}))

private theorem isEmpty_emptyMarked (d : SimplexCategoryᵒᵖ) :
    IsEmpty (emptyMarked.obj.obj d) :=
  ⟨fun σ ↦ (σ.obj ⟨0, Nat.zero_lt_succ _⟩).as.elim⟩

private theorem ptMarked_fibrant :
    ptMarked.obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{0}) ⟶ ptMarked.obj,
        e ∈ ptMarked.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  refine ⟨inferInstance, fun e ↦ ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩⟩
  have haux : ∀ {x y : (Δ[0] : SSet.{0}) _⦋0⦌} (t : Edge x y), Nonempty t.InvStruct := by
    intro x y t
    have hxy : x = y := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    subst hxy
    have ht : t = Edge.id x := by
      cases t with
      | mk edge _ _ =>
        congr 1
        exact (SSet.yonedaEquiv (X := (Δ[0] : SSet.{0})) (n := ⦋1⦌)).symm.injective
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [ht]
    exact (isIso_homMk_iff_nonempty_invStruct (Edge.id x)).1 (by
      rw [show HomotopyCategory.homMk (Edge.id x) = 𝟙 (HomotopyCategory.mk x) by simp]
      infer_instance)
  exact haux (Edge.mk' (SSet.yonedaEquiv e))

private theorem emptyMarked_fibrant :
    emptyMarked.obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{0}) ⟶ emptyMarked.obj,
        e ∈ emptyMarked.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct :=
  ⟨inferInstance, fun e ↦ False.elim ((isEmpty_emptyMarked (op ⦋1⦌)).false (SSet.yonedaEquiv e))⟩

private def isInitial_emptyMarked : IsInitial emptyMarked :=
  IsInitial.ofUniqueHom
    (fun Y ↦
      { hom :=
          { app := fun d ↦ ↾fun s ↦ False.elim ((isEmpty_emptyMarked d).false s)
            naturality := fun d _ _ ↦ by
              apply ConcreteCategory.hom_ext; intro s
              exact False.elim ((isEmpty_emptyMarked d).false s) }
        map_mem := fun {e} _ ↦
          False.elim ((isEmpty_emptyMarked (op ⦋1⦌)).false (SSet.yonedaEquiv e)) })
    (fun Y f ↦ by
      apply MarkedSSet.hom_ext; apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      exact False.elim ((isEmpty_emptyMarked d).false s))

private theorem mono_from_isInitial {X Y : MarkedSSet.{0}} (hX : IsInitial X) (f : X ⟶ Y) :
    Mono f.hom := by
  let e : X ≅ emptyMarked := hX.uniqueUpToIso isInitial_emptyMarked
  have hEmpty (d : SimplexCategoryᵒᵖ) : IsEmpty (X.obj.obj d) :=
    ⟨fun s ↦ (isEmpty_emptyMarked d).false (e.hom.hom.app d s)⟩
  have : ∀ d, Mono (f.hom.app d) := fun d ↦ by
    rw [CategoryTheory.mono_iff_injective]
    intro u _ _
    exact False.elim ((hEmpty d).false u)
  exact NatTrans.mono_of_mono_app f.hom

private theorem discrete_projectiveCofibrant (Q : (Discrete Bool)ᵒᵖ ⥤ MarkedSSet.{0})
    {I₀ : (Discrete Bool)ᵒᵖ ⥤ MarkedSSet.{0}} (hI₀ : IsInitial I₀) :
    ((MarkedSSet.cofibrations.rlp).functorCategory (Discrete Bool)ᵒᵖ).llp (hI₀.to Q) := by
  intro A B p hp
  constructor
  intro a b sq
  have hInitPt (x : (Discrete Bool)ᵒᵖ) : IsInitial (I₀.obj x) := by
    let C0 : (Discrete Bool)ᵒᵖ ⥤ MarkedSSet.{0} := (Functor.const _).obj emptyMarked
    have hC0 : IsInitial C0 := Functor.isInitialConst (Discrete Bool)ᵒᵖ isInitial_emptyMarked
    exact isInitial_emptyMarked.ofIso (((hI₀.uniqueUpToIso hC0).app x).symm)
  have hlift (x : (Discrete Bool)ᵒᵖ) :
      HasLiftingProperty ((hI₀.to Q).app x) (p.app x) := by
    have hcof : MarkedSSet.cofibrations ((hI₀.to Q).app x) := by
      rw [MarkedSSet.cofibrations_iff]
      exact mono_from_isInitial (hInitPt x) ((hI₀.to Q).app x)
    exact hp x _ hcof
  have hsq (x : (Discrete Bool)ᵒᵖ) :
      CommSq (a.app x) ((hI₀.to Q).app x) (p.app x) (b.app x) :=
    ⟨NatTrans.congr_app sq.w x⟩
  let l (x : (Discrete Bool)ᵒᵖ) : Q.obj x ⟶ A.obj x :=
    letI := hlift x
    (hsq x).lift
  refine ⟨⟨{
    l :=
      { app := l
        naturality := fun {x y} f ↦ by
          cases x with | op x =>
          cases y with | op y =>
          cases x with | mk bx =>
          cases y with | mk by_ =>
          have hEq : by_ = bx := Discrete.eq_of_hom f.unop
          subst hEq
          have hf : f = 𝟙 _ := Subsingleton.elim _ _
          subst hf
          rw [Q.map_id, A.map_id, Category.id_comp, Category.comp_id] }
    fac_left := by
      ext x : 2
      let := hlift x
      exact (hsq x).fac_left
    fac_right := by
      ext x : 2
      let := hlift x
      exact (hsq x).fac_right }⟩⟩

/-- Base nonconstant diagram `Discrete Bool ⥤ MarkedSSet.{0}ᵒᵖ` sending `true` to
`Δ⁰♯` and `false` to `N(∅)♯`. -/
private def posBaseOp : Discrete Bool ⥤ MarkedSSet.{0}ᵒᵖ :=
  Discrete.functor (fun b ↦ op (if b then ptMarked else emptyMarked))

private def posDiagramOp : LeftConeCat (Discrete Bool) ⥤ MarkedSSet.{0}ᵒᵖ :=
  Join.mkFunctor ((Functor.const _).obj (op ptMarked)) posBaseOp
    { app := fun ⟨_, ⟨b⟩⟩ ↦ match b with
        | true => (𝟙 ptMarked).op
        | false => (isInitial_emptyMarked.to ptMarked).op
      naturality := fun {p q} f ↦ by
        rcases p with ⟨_, ⟨bp⟩⟩
        rcases q with ⟨_, ⟨bq⟩⟩
        have hEq : bp = bq := Discrete.eq_of_hom f.2
        subst hEq
        have hf : f.2 = 𝟙 _ := Subsingleton.elim _ _
        change 𝟙 (op ptMarked) ≫ _ = _ ≫ posBaseOp.map f.2
        rw [hf, posBaseOp.map_id, Category.id_comp, Category.comp_id]
        cases bp <;> rfl }

/-- A moving (nonconstant) positive left-cone diagram on `Discrete Bool`:
`true ↦ Δ⁰♯`, `false ↦ N(∅)♯`, `apex ↦ Δ⁰♯`. -/
private def posDiagram : (LeftConeCat (Discrete Bool))ᵒᵖ ⥤ MarkedSSet.{0} :=
  posDiagramOp.leftOp

private theorem posDiagram_fibrant (z : (LeftConeCat (Discrete Bool))ᵒᵖ) :
    (posDiagram.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{0}) ⟶ (posDiagram.obj z).obj,
        e ∈ (posDiagram.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  cases z with | op z =>
  cases z with
  | left _ => exact ptMarked_fibrant
  | right b =>
    cases b with | mk bv =>
    cases bv
    · exact emptyMarked_fibrant
    · exact ptMarked_fibrant

-- `posDiagram` is genuinely nonconstant on `Discrete Bool`: its value at `true`
-- has a vertex while its value at `false` is empty.
example : Nonempty ((posDiagram.obj (op (Join.right (Discrete.mk true)))).obj _⦋0⦌) ∧
    IsEmpty ((posDiagram.obj (op (Join.right (Discrete.mk false)))).obj _⦋0⦌) :=
  ⟨⟨SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))⟩, isEmpty_emptyMarked (op ⦋0⦌)⟩

-- For `posDiagram`, `colimit.desc` is an isomorphism, so both condition (2)
-- (`leftConeRestrictionInclusion`) and condition (1) (`ClassifierLeftConeIsLimit`) hold.
example : ClassifierLeftConeIsLimit (leftConeAmbientNerve posDiagram posDiagram_fibrant) ∧
    MarkedSSet.IsCartesianEquivalence
      (MarkedSSet.leftConeRestrictionInclusion
        (leftConeUnstraighteningProjection posDiagram)
        (isCartesianFibration_leftConeUnstraighteningProjection posDiagram posDiagram_fibrant)) := by
  let B := (leftConeIncl (Discrete Bool)).op ⋙ posDiagram
  have hiso : IsIso (colimit.desc B ((Cocone.precompose (𝟙 B)).obj (leftConeCocone posDiagram))) := by
    refine ⟨colimit.ι B (op (Discrete.mk true)), ?_, ?_⟩
    · apply colimit.hom_ext
      rintro ⟨⟨bv⟩⟩
      cases bv
      · exact isInitial_emptyMarked.hom_ext _ _
      · rw [colimit.ι_desc_assoc]
        change (𝟙 ptMarked ≫ 𝟙 ptMarked) ≫ colimit.ι B (op (Discrete.mk true)) =
          colimit.ι B (op (Discrete.mk true)) ≫ 𝟙 _
        rw [Category.id_comp, Category.id_comp, Category.comp_id]
    · rw [colimit.ι_desc]
      change 𝟙 ptMarked ≫ 𝟙 ptMarked = 𝟙 ptMarked
      exact Category.id_comp _
  have hWeq : MarkedSSet.absoluteCartesianEquivalences
      (colimit.desc B ((Cocone.precompose (𝟙 B)).obj (leftConeCocone posDiagram))) :=
    isCartesianEquivalence_of_isIso (overPointFunctor.map _)
  have h2 : MarkedSSet.IsCartesianEquivalence
      (MarkedSSet.leftConeRestrictionInclusion
        (leftConeUnstraighteningProjection posDiagram)
        (isCartesianFibration_leftConeUnstraighteningProjection posDiagram posDiagram_fibrant)) :=
    (absoluteCartesianEquivalences_colimitDesc_iff_isCartesianEquivalence_leftConeRestrictionInclusion
      posDiagram posDiagram_fibrant B
      (fun hI₀ ↦ discrete_projectiveCofibrant B hI₀)
      (𝟙 B) (fun _ ↦ isCartesianEquivalence_of_isIso (overPointFunctor.map (𝟙 _)))).1 hWeq
  have h1 : ClassifierLeftConeIsLimit (leftConeAmbientNerve posDiagram posDiagram_fibrant) :=
    (classifierLeftConeIsLimit_leftConeAmbientNerve_iff_isCartesianEquivalence_leftConeRestrictionInclusion
      posDiagram posDiagram_fibrant).2 h2
  exact ⟨h1, h2⟩

private def negDiagramOp : LeftConeCat (Discrete Bool) ⥤ MarkedSSet.{0}ᵒᵖ :=
  Join.mkFunctor ((Functor.const _).obj (op ptMarked)) ((Functor.const _).obj (op emptyMarked))
    { app := fun _ ↦ (isInitial_emptyMarked.to ptMarked).op
      naturality := fun _ _ _ ↦ by
        change 𝟙 (op ptMarked) ≫ _ = _ ≫ 𝟙 (op emptyMarked)
        rw [Category.id_comp, Category.comp_id] }

/-- A moving (nonconstant) negative left-cone diagram on `Discrete Bool`:
empty on both objects of `Discrete Bool`, and a point `Δ⁰♯` at the cone apex. -/
private def negDiagram : (LeftConeCat (Discrete Bool))ᵒᵖ ⥤ MarkedSSet.{0} :=
  negDiagramOp.leftOp

private theorem negDiagram_fibrant (z : (LeftConeCat (Discrete Bool))ᵒᵖ) :
    (negDiagram.obj z).obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{0}) ⟶ (negDiagram.obj z).obj,
        e ∈ (negDiagram.obj z).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  cases z with | op z =>
  cases z with
  | left _ => exact ptMarked_fibrant
  | right _ => exact emptyMarked_fibrant

-- For `negDiagram`, the colimit over `(Discrete Bool)ᵒᵖ` is empty while the cone
-- value is a point, so BOTH condition (1) and condition (2) fail.
example : ¬ ClassifierLeftConeIsLimit (leftConeAmbientNerve negDiagram negDiagram_fibrant) ∧
    ¬ MarkedSSet.IsCartesianEquivalence
      (MarkedSSet.leftConeRestrictionInclusion
        (leftConeUnstraighteningProjection negDiagram)
        (isCartesianFibration_leftConeUnstraighteningProjection negDiagram negDiagram_fibrant)) := by
  let B := (leftConeIncl (Discrete Bool)).op ⋙ negDiagram
  have hInitColim : IsInitial (colimit B) :=
    IsInitial.ofUniqueHom
      (fun Y ↦ colimit.desc B
        { pt := Y
          ι :=
            { app := fun _ ↦ isInitial_emptyMarked.to Y
              naturality := fun _ _ _ ↦ isInitial_emptyMarked.hom_ext _ _ } })
      (fun Y f ↦ colimit.hom_ext fun _ ↦ isInitial_emptyMarked.hom_ext _ _)
  have hEmptyColim : IsEmpty ((colimit B).obj _⦋0⦌) := by
    let e : (colimit B).obj ≅ emptyMarked.obj :=
      MarkedSSet.forget.mapIso (hInitColim.uniqueUpToIso isInitial_emptyMarked)
    exact ⟨fun v ↦ (isEmpty_emptyMarked (op ⦋0⦌)).false (e.hom.app (op ⦋0⦌) v)⟩
  have hNotWeq : ¬ MarkedSSet.absoluteCartesianEquivalences
      (colimit.desc B ((Cocone.precompose (𝟙 B)).obj (leftConeCocone negDiagram))) :=
    not_absoluteCartesianEquivalences_of_isEmpty _ hEmptyColim (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0})))
  have hNot2 : ¬ MarkedSSet.IsCartesianEquivalence
      (MarkedSSet.leftConeRestrictionInclusion
        (leftConeUnstraighteningProjection negDiagram)
        (isCartesianFibration_leftConeUnstraighteningProjection negDiagram negDiagram_fibrant)) :=
    fun h2 ↦ hNotWeq ((absoluteCartesianEquivalences_colimitDesc_iff_isCartesianEquivalence_leftConeRestrictionInclusion
      negDiagram negDiagram_fibrant B
      (fun hI₀ ↦ discrete_projectiveCofibrant B hI₀)
      (𝟙 B) (fun _ ↦ isCartesianEquivalence_of_isIso (overPointFunctor.map (𝟙 _)))).2 h2)
  have hNot1 : ¬ ClassifierLeftConeIsLimit (leftConeAmbientNerve negDiagram negDiagram_fibrant) :=
    fun h1 ↦ hNot2 ((classifierLeftConeIsLimit_leftConeAmbientNerve_iff_isCartesianEquivalence_leftConeRestrictionInclusion
      negDiagram negDiagram_fibrant).1 h1)
  exact ⟨hNot1, hNot2⟩

end

end LeftConeDerivedComparisonExamples
