module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerEdges
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import all HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerDetection
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
public import Mathlib.CategoryTheory.Presentable.Uniformization
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Small targets for the derived counit

For the presentation step on HTT p. 903, choose a regular cardinal and a
small family of presentable fibrant test objects *before* choosing a small
indexing category or diagram of frames. The same tests apply to every
Quillen family of frames whose values are presentable at this cardinal.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty
open HigherToposTheory.EnrichedModel

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

variable {M : Type v} [Category.{u} M] [IsLocallyPresentable.{u} M]

private theorem bound (I : MorphismProperty M) [IsSmall.{u} I] :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular),
      ∀ a : I.toSet, IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ := by
  let E (a : I.toSet × Bool) := if a.2 then a.1.val.left else a.1.val.right
  obtain ⟨κ, _, hκ⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj E)
  exact ⟨κ, inferInstance, fun a ↦ ⟨hκ _ ⟨(a,true)⟩, hκ _ ⟨(a,false)⟩⟩⟩

private theorem uniformize {β : Type u} (G : β → M ⥤ M) [∀ b, (G b).IsAccessible.{u}]
    (σ : Cardinal.{u}) [Fact σ.IsRegular] :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), σ ≤ κ ∧ IsCardinalAccessibleCategory M κ ∧
      ∀ b, (G b).PreservesCardinalPresentable κ := by
  obtain ⟨μ, _, _, _, h, hp⟩ := IsCardinalAccessibleCategory.uniformization_of_small G
  obtain ⟨κ, _, hμ, hσ⟩ := Cardinal.SharplyLT.exists_of_pair μ σ
  refine ⟨κ, inferInstance, hσ.le, hμ.isCardinalAccessibleCategory _, fun b ↦ ?_⟩
  let := h b
  exact IsCardinalAccessibleCategory.uniformization_aux (G b) hμ (fun X hx ↦
    isCardinalPresentable_monotone _ hμ.le _ ((hp b).le_inverseImage_isCardinalPresentable X hx))

variable [ModelCategory M] {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]

/-- The targets can be chosen simultaneously for all arrow-valued functors
accessible at the resulting cardinal. We may require a prescribed small family
of accessible endofunctors to preserve presentability at the same cardinal. -/
theorem exists_uniform_fibrant_tests (hI : I.rlp = trivialFibrations M)
    (hJ : J.rlp = fibrations M) {β : Type u} (G : β → M ⥤ M) [∀ b, (G b).IsAccessible.{u}]
    (σ : Cardinal.{u}) [Fact σ.IsRegular] :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), σ ≤ κ ∧
      (∀ b, (G b).PreservesCardinalPresentable κ) ∧
      ∃ (ι : Type u) (A : ι → M), (∀ i, IsFibrant (A i)) ∧ (∀ i, IsCardinalPresentable (A i) κ) ∧
        ∀ (R : M ⥤ Arrow M) [R.IsCardinalAccessible κ],
          (∀ X : M, IsFibrant X → WeakEquivalence (R.obj X).hom) ↔
            ∀ i, WeakEquivalence (R.obj (A i)).hom := by
  obtain ⟨ν, _, hν⟩ := bound I
  obtain ⟨ρ, _, hρ⟩ := bound J
  obtain ⟨d, _⟩ := exists_accessibleModelFactorization (κ := ρ) J hJ
    (fun a ↦ (hρ a).1) (fun a ↦ (hρ a).2)
  let : (arrowToTerminal (V := M)).IsCardinalAccessible ρ := arrowToTerminal_accessible
  let : (rightFactor d).IsCardinalAccessible ρ := rightFactor_accessible d
  let : (replacement d).IsCardinalAccessible ρ := by unfold replacement; infer_instance
  let H : Option β → M ⥤ M := fun b ↦ Option.elim b (replacement d) G
  let : ∀ b, (H b).IsAccessible.{u} := by
    rintro (_ | b)
    · exact ⟨ρ, inferInstance, inferInstanceAs ((replacement d).IsCardinalAccessible ρ)⟩
    · exact inferInstanceAs ((G b).IsAccessible.{u})
  let : Fact (ν ⊔ σ).IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  let : Fact (ν ⊔ σ ⊔ ρ).IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  obtain ⟨κ, _, hk, _, hh⟩ := uniformize H (ν ⊔ σ ⊔ ρ)
  have hνκ : ν ≤ κ := le_trans le_sup_left (le_trans le_sup_left hk)
  have hρκ : ρ ≤ κ := le_trans le_sup_right hk
  let := (rightFactor d).isCardinalAccessible_of_le hρκ
  let := (replacement d).isCardinalAccessible_of_le hρκ
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator M κ
  obtain ⟨ι, A, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{u} P
  refine ⟨κ, inferInstance, le_trans le_sup_right (le_trans le_sup_left hk), fun b ↦ hh (some b),
    ι, fun i ↦ (replacement d).obj (A i), fun i ↦ replacement_fibrant d _, fun i ↦ ?_,
    fun R _ ↦ ⟨fun h i ↦ h _ (replacement_fibrant d _), ?_⟩⟩
  · exact (hh none).le_inverseImage_isCardinalPresentable _ (hP.le_isCardinalPresentable _ ⟨i⟩)
  intro h X hf
  let r : X ⟶ (replacement d).obj X := (toReplacement d).app X
  have : HasLiftingProperty r (terminal.from X) :=
    hasLiftingProperty_of_wfs _ _ (d.hi (arrowToTerminal.obj X))
      (mem_fibrations (terminal.from X))
  let sq : CommSq (𝟙 X) r (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let ret : RetractArrow (R.obj X).hom (R.obj ((replacement d).obj X)).hom :=
    { i := R.map r
      r := R.map sq.lift
      retract := (R.map_comp r sq.lift).symm.trans (by rw [sq.fac_left]; exact R.map_id X) }
  apply (weakEquivalence_iff _).2
  apply (weakEquivalences M).of_retract ret
  rw [← weakEquivalence_iff, weakEquivalence_iff_rightFactor_tests d I hI]
  intro a z
  obtain ⟨K, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  let T := replacement d ⋙ R ⋙ rightFactor d
  let : T.IsCardinalAccessible κ := by unfold T; infer_instance
  obtain ⟨_, _⟩ := hν a
  let : IsCardinalPresentable a.val.left κ := isCardinalPresentable_of_le _ hνκ
  let : IsCardinalPresentable a.val.right κ := isCardinalPresentable_of_le _ hνκ
  let : (squares a.val).IsCardinalAccessible κ := squares_accessible _
  let S := T ⋙ squares a.val
  let : S.IsCardinalAccessible κ := by unfold S; infer_instance
  let := S.preservesColimitsOfShape_of_isCardinalAccessible κ K
  obtain ⟨b, x, hx⟩ := Types.jointly_surjective_of_isColimit (isColimitOfPreserves S p.isColimit) z
  have hw : WeakEquivalence (R.obj ((replacement d).obj (p.diag.obj b))).hom := by
    have he := p.prop_diag_obj b
    generalize p.diag.obj b = B at he ⊢
    obtain ⟨i⟩ := he
    exact h i
  obtain ⟨l, hl⟩ := (weakEquivalence_iff_rightFactor_tests d I hI _).1 hw a x
  let m := T.map (p.ι.app b)
  refine ⟨(lifts a.val).map m l, ?_⟩
  exact (ConcreteCategory.congr_hom ((liftToSquare a.val).naturality m) l).trans
    ((congrArg ((squares a.val).map m) hl).trans hx)

/-- Test an accessible family of arrows on a small family of fibrant objects.
A square against a generator descends to a stage; only the square, not the
choice of its lift, needs to descend. -/
theorem exists_small_fibrant_tests (hI : I.rlp = trivialFibrations M)
    (hJ : J.rlp = fibrations M) (R : M ⥤ Arrow M) [R.IsAccessible.{u}] :
    ∃ (ι : Type u) (A : ι → M), (∀ i, IsFibrant (A i)) ∧
      ((∀ X : M, IsFibrant X → WeakEquivalence (R.obj X).hom) ↔
        ∀ i, WeakEquivalence (R.obj (A i)).hom) := by
  obtain ⟨σ, _, _⟩ := Functor.IsAccessible.exists_cardinal R
  obtain ⟨κ, _, hσκ, _, ι, A, ha, _, ht⟩ := exists_uniform_fibrant_tests hI hJ
    (fun _ : ULift.{u} Unit ↦ 𝟭 M) σ
  let := R.isCardinalAccessible_of_le hσκ
  exact ⟨ι, A, ha, ht R⟩

private theorem bounded_cofReplacement (hI : I.rlp = trivialFibrations M)
    {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hκ : ∀ a : I.toSet, IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ) :
    ∃ (Q : M ⥤ M) (π : Q ⟶ 𝟭 M), Q.IsCardinalAccessible κ ∧
      (∀ X, IsCofibrant (Q.obj X)) ∧ ∀ X, trivialFibrations M (π.app X) := by
  obtain ⟨Q, π, h, hQ, hπ⟩ := accessible_Q hI hκ
  refine ⟨Q, π, ?_, hQ, hπ⟩
  let : (arrowToTerminal (V := M)).IsCardinalAccessible κ := arrowToTerminal_accessible
  refine ⟨fun K _ _ ↦ ?_⟩
  let := (arrowToTerminal (V := M)).preservesColimitsOfShape_of_isCardinalAccessible κ K
  let := Q.mapArrow.preservesColimitsOfShape_of_isCardinalAccessible κ K
  exact (inferInstance : PreservesColimitsOfShape K (arrowToTerminal ⋙ Q.mapArrow ⋙ Arrow.leftFunc))

omit [ModelCategory M] in
/-- The bound on the endpoints of the free generators does not depend on
how many objects or morphisms the small indexing category has. -/
private theorem projective_bound (C : Type u) [SmallCategory C] (I : MorphismProperty M)
    {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hκ : ∀ a : I.toSet, IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ) :
    ∀ a : (projectiveGenerators C I).toSet,
      IsCardinalPresentable a.val.left κ ∧ IsCardinalPresentable a.val.right κ := by
  rintro ⟨⟨A, B, i⟩, hi⟩
  change projectiveGenerators C I i at hi
  rw [projectiveGenerators_eq_ofHoms] at hi
  obtain ⟨⟨c, g⟩⟩ := hi
  obtain ⟨_, _⟩ := hκ g
  exact ⟨(evaluationAdjunctionRight M c).isCardinalPresentable_leftAdjoint_obj κ g.val.left,
    (evaluationAdjunctionRight M c).isCardinalPresentable_leftAdjoint_obj κ g.val.right⟩

variable {C : Type u} [SmallCategory C] (F : C × SimplexCategory ⥤ M)

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory
  projectiveLocallyPresentable smallBoundary

omit [ModelCategory M] [IsLocallyPresentable.{u} M] in
theorem singular_cardinalAccessible {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hκ : ∀ j, IsCardinalPresentable (F.obj j) κ) : (singular F).IsCardinalAccessible κ := by
  refine ⟨fun K _ _ ↦ ?_⟩
  apply preservesColimitsOfShape_of_evaluation
  intro c
  apply preservesColimitsOfShape_of_evaluation
  intro n
  let A := F.obj (c.unop, n.unop)
  let : IsCardinalPresentable A κ := hκ (c.unop, n.unop)
  let := (coyoneda.obj (op A)).preservesColimitsOfShape_of_isCardinalAccessible κ K
  exact (inferInstance : PreservesColimitsOfShape K (coyoneda.obj (op A) ⋙ uliftFunctor.{u}))

omit [ModelCategory M] in
theorem singular_accessible : (singular F).IsAccessible.{u} := by
  obtain ⟨κ, _, hκ⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj F.obj)
  exact ⟨κ, inferInstance, singular_cardinalAccessible F (fun j ↦ hκ _ ⟨j⟩)⟩

omit [ModelCategory M] in
private def counitArrows (Q : (Cᵒᵖ ⥤ SSet.{u}) ⥤ Cᵒᵖ ⥤ SSet.{u}) (π : Q ⟶ 𝟭 _) :
    M ⥤ Arrow M where
  obj X := Arrow.mk (derivedCounit F (π.app ((singular F).obj X)))
  map {X Y} f := Arrow.homMk ((realization F).map (Q.map ((singular F).map f))) f (by
    have h := (adjunction F).homEquiv_naturality_left_symm (Q.map ((singular F).map f))
      (π.app ((singular F).obj Y))
    rw [π.naturality] at h
    exact h.symm.trans ((adjunction F).homEquiv_naturality_right_symm (π.app _) f))
  map_id X := Arrow.hom_ext _ _ (by simp) rfl
  map_comp f g := Arrow.hom_ext _ _ (by simp; rfl) rfl

omit [ModelCategory M] in
private theorem counitArrows_accessible (Q : (Cᵒᵖ ⥤ SSet.{u}) ⥤ Cᵒᵖ ⥤ SSet.{u})
    (π : Q ⟶ 𝟭 _) {κ : Cardinal.{u}} [Fact κ.IsRegular] [Q.IsCardinalAccessible κ]
    [(singular F).IsCardinalAccessible κ] : (counitArrows F Q π).IsCardinalAccessible κ := by
  let := (adjunction F).leftAdjoint_preservesColimits
  let T := (singular F ⋙ Q) ⋙ realization F
  let : T.IsCardinalAccessible κ := by unfold T; infer_instance
  refine ⟨fun K _ _ ↦ ?_⟩
  let := T.preservesColimitsOfShape_of_isCardinalAccessible κ K
  exact ⟨fun {_} ↦ ⟨fun {c} hc ↦ ⟨Comma.fstSndJointlyReflectColimit
    (isColimitOfPreserves T hc) (isColimitOfPreserves (𝟭 M) hc)⟩⟩⟩

/-- Changing a projective cofibrant replacement does not change the test at
one target. Compare the actual transposes by lifting between replacements. -/
private theorem compare_counit (q : IsQuillenAdjunction (adjunction F)) {X : M}
    {P Q : Cᵒᵖ ⥤ SSet.{u}} [IsCofibrant P] [IsCofibrant Q]
    (p : P ⟶ (singular F).obj X) (hp : trivialFibrations _ p)
    (r : Q ⟶ (singular F).obj X) (hr : trivialFibrations _ r)
    (h : WeakEquivalence (derivedCounit F p)) : WeakEquivalence (derivedCounit F r) := by
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff p).1 hp
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff r).1 hr
  let sq : CommSq (initial.to _) (initial.to P) r p := ⟨initial.hom_ext _ _⟩
  let := weakEquivalence_of_postcomp_of_fac sq.fac_right
  let := q.map_weakEquivalence_of_cofibrant sq.lift
  have e := (adjunction F).homEquiv_naturality_left_symm sq.lift r
  rw [sq.fac_right] at e
  exact (weakEquivalence_precomp_iff ((realization F).map sq.lift) (derivedCounit F r)).1
    (e ▸ (show WeakEquivalence (((adjunction F).homEquiv P X).symm p) from h))

/-- Fix a common family of fibrant test targets before choosing the small
index category. The result works for all families of frames bounded by `κ`,
including enlargements. The lower bound `σ` and the accessible endofunctors
`G` allow other small families and constructions to respect the same bound. -/
theorem exists_uniform_densityTargets (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
    {β : Type u} (G : β → M ⥤ M) [∀ b, (G b).IsAccessible.{u}]
    (σ : Cardinal.{u}) [Fact σ.IsRegular] :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), σ ≤ κ ∧
      (∀ b, (G b).PreservesCardinalPresentable κ) ∧
      ∃ (ι : Type u) (A : ι → M), (∀ i, IsFibrant (A i)) ∧ (∀ i, IsCardinalPresentable (A i) κ) ∧
        ∀ {C : Type u} [SmallCategory C] (F : C × SimplexCategory ⥤ M),
          (∀ j, IsCardinalPresentable (F.obj j) κ) → IsQuillenAdjunction (adjunction F) →
          (HomotopyDense F ↔ ∀ i,
            let p := factorizationData (cofibrations _) (trivialFibrations _)
              (initial.to ((singular F).obj (A i)))
            WeakEquivalence (derivedCounit F p.p)) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  obtain ⟨ν, _, hν⟩ := bound SSet.modelCategoryQuillen.I.{u}
  let : Fact (ν ⊔ σ).IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  obtain ⟨κ, _, hk, hg, ι, A, ha, hb, h⟩ := exists_uniform_fibrant_tests hI hJ G (ν ⊔ σ)
  refine ⟨κ, inferInstance, le_trans le_sup_right hk, hg, ι, A, ha, hb, ?_⟩
  intro C _ F hF q
  have hνκ : ν ≤ κ := le_trans le_sup_left hk
  obtain ⟨Q, π, _, hQ, hπ⟩ := bounded_cofReplacement (κ := κ) (projectiveBoundary_rlp C)
    (projective_bound Cᵒᵖ _ (fun a ↦ by
      obtain ⟨_, _⟩ := hν a
      exact ⟨isCardinalPresentable_of_le _ hνκ, isCardinalPresentable_of_le _ hνκ⟩))
  let := singular_cardinalAccessible F hF
  let := counitArrows_accessible F Q π (κ := κ)
  have ht := h (counitArrows F Q π)
  let p (i : ι) := factorizationData (cofibrations _) (trivialFibrations _)
    (initial.to ((singular F).obj (A i)))
  have hc (i : ι) : IsCofibrant (p i).Z := (isCofibrant_iff_of_isInitial (p i).i initialIsInitial).2
    ((cofibration_iff _).2 (p i).hi)
  refine ⟨?_, ?_⟩
  · intro hd i
    let := ha i
    let := hc i
    exact derivedCounit_of_homotopyDense F q hd (p i).p (p i).hp
  · intro h
    apply (homotopyDense_iff_derivedCounit F q (fun X ↦ Q.obj ((singular F).obj X))
      (fun X ↦ π.app ((singular F).obj X)) (fun _ ↦ hQ _) (fun _ ↦ hπ _)).2
    intro X hf
    apply ht.2 _ X hf
    intro i
    let := hQ ((singular F).obj (A i))
    let := hc i
    exact compare_counit F q (p i).p (p i).hp (π.app _) (hπ _) (h i)

/-- Homotopy density may be checked on a small family of fibrant targets,
using one fixed projective replacement per target. -/
theorem exists_small_densityTargets (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
    (q : IsQuillenAdjunction (adjunction F)) :
    ∃ (ι : Type u) (A : ι → M), (∀ i, IsFibrant (A i)) ∧
      (HomotopyDense F ↔ ∀ i,
        let p := factorizationData (cofibrations _) (trivialFibrations _)
          (initial.to ((singular F).obj (A i)))
        WeakEquivalence (derivedCounit F p.p)) := by
  obtain ⟨σ, _, hσ⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj F.obj)
  obtain ⟨κ, _, hk, _, ι, A, ha, _, ht⟩ := exists_uniform_densityTargets hI hJ
    (fun _ : ULift.{u} Unit ↦ 𝟭 M) σ
  refine ⟨ι, A, ha, ht F (fun j ↦ ?_) q⟩
  let : IsCardinalPresentable (F.obj j) σ := hσ _ ⟨j⟩
  exact isCardinalPresentable_of_le _ hk

/-- Start with any small family and adjoin the detecting objects. Resolve
the full diagram on this enlarged family. There are now only small sets of
targets and of pairs of lifts to be joined by vertical edges. -/
theorem exists_small_edgePresentation (hI : I.rlp = trivialFibrations M)
    (hJ : J.rlp = fibrations M) {β : Type u} (B : β → M) :
    ∃ (C : Type u) (_ : SmallCategory C) (Y : C ⥤ M), Y.Full ∧ Y.Faithful ∧
      (∀ b, ∃ c, Y.obj c = B b) ∧
      ∃ (F : C × SimplexCategory ⥤ M) (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
        (∀ j, trivialFibrations M (π.app j)) ∧ IsQuillenAdjunction (adjunction F) ∧
        ∃ (ι : Type u) (A : ι → M), (∀ i, IsFibrant (A i)) ∧
          (HomotopyDense F ↔ ∀ i,
            let p := factorizationData (cofibrations _) (trivialFibrations _)
              (initial.to ((singular F).obj (A i)))
            let d := factorizationData (trivialCofibrations _) (fibrations _)
              (derivedCounit F p.p)
            ∀ c, IsCofibrant (Y.obj c) → VerticalEdges π c d.p) := by
  obtain ⟨α, D, _, ht⟩ := exists_edgeTests hI hJ
  let Y := inducedFunctor (Sum.elim D B)
  have hY (a : α) : ∃ c, Y.obj c = D a := ⟨Sum.inl a, rfl⟩
  obtain ⟨F, π, hπ, q⟩ := exists_quillenResolution hI Y
  obtain ⟨ι, A, ha, hA⟩ := exists_small_densityTargets F hI hJ q
  refine ⟨_, inferInstance, Y, inferInstance, inferInstance, fun b ↦ ⟨Sum.inr b, rfl⟩,
    F, π, hπ, q, ι, A, ha, ?_, ?_⟩
  · intro hd i _ _ c _
    let := ha i
    exact verticalEdges_of_boundary π c _ (((homotopyDense_iff_positive F q).1 hd).2 (A i) c 0)
  · intro he
    apply hA.2
    intro i p
    let d := factorizationData (trivialCofibrations _) (fibrations _) (derivedCounit F p.p)
    let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
    let : Fibration d.p := (fibration_iff _).2 d.hp
    rw [← d.fac, weakEquivalence_precomp_iff]
    apply ht Y hY π hπ d.p
    intro c hcof
    refine ⟨fun b ↦ ?_, he i c hcof⟩
    obtain ⟨l, hl⟩ := derivedCounit_lift_generator F π c (hπ _) p.p p.hp b
    exact ⟨l ≫ d.i, by rw [Category.assoc, d.fac, hl]⟩

end

end HigherToposTheory.WeakExponentialLimit.Dugger
