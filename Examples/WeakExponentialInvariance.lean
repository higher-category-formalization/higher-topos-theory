module

import HigherToposTheory.Chapter1.WeakExponentialInvariance
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter1.KanJoyalLocalization
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
Weak exponentials of Kan complexes, and their transport along a Quillen equivalence which is not
an equivalence of categories.

For Kan complexes `X` and `Y` the internal hom `X ^ Y` is an exponential in the sense of HTT
Definition A.3.6.1. For a contractible Kan complex `T` the product functor
`SSet ⥤ Over T` is the right adjoint of a Quillen equivalence, and Remark A.3.6.4 shows that
`T × X ^ Y` is a weak exponential of `T × X` by `T × Y` over `T`.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open scoped SSet.modelCategoryQuillen

universe v u

namespace HigherToposTheoryExamples.WeakExponentialInvariance

noncomputable section

/-! ### Products with a trivially fibrant object -/

section Slice

variable {C : Type u} [Category.{v} C] [ModelCategory C] (T : C)

/-- Forgetting the map to `T` is left Quillen. -/
theorem forget_isQuillen : IsQuillenAdjunction (Over.forgetAdjStar T) where
  map_cofibration _ _ i hi :=
    (cofibration_iff _).1 ((cofibrations_over_iff _ i).1 ((cofibration_iff _).2 hi))
  map_trivialCofibration _ _ i hi := by
    obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff i).1 hi
    exact (mem_trivialCofibrations_iff _).2
      ⟨(cofibrations_over_iff _ i).1 hc, (weakEquivalences_over_iff _ i).1 hw⟩

/-- If `T` is trivially fibrant, `Over.forget T ⊣ Over.star T` is a Quillen equivalence. -/
theorem forget_isEquivalence (hT : trivialFibrations C (terminal.from T)) :
    (forget_isQuillen T).leftDerived.IsEquivalence := by
  rw [IsQuillenAdjunction.left_isEquivalence_iff_criterion]
  intro A Y _ _ f
  have hsnd : WeakEquivalence (prod.snd : T ⨯ Y ⟶ Y) := by
    have : trivialFibrations C (prod.snd : T ⨯ Y ⟶ Y) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' T Y) hT
    exact ((mem_trivialFibrations_iff _).1 this).2
  have h : ((Over.forgetAdjStar T).homEquiv A Y).symm f = f.left ≫ prod.snd := by
    rw [Adjunction.homEquiv_counit, Over.forgetAdjStar_counit_app]
    rfl
  rw [h, weakEquivalences_over_iff]
  have key {K : C} (k : K ⟶ T ⨯ Y) : WeakEquivalence k ↔ WeakEquivalence (k ≫ prod.snd) :=
    (weakEquivalence_postcomp_iff k prod.snd).symm
  exact key f.left

end Slice

/-! ### The internal hom of Kan complexes -/

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem tensorLeft_isQuillen (Y : SSet.{u}) :
    IsQuillenAdjunction (ihom.adjunction Y) := by
  have key {A B : SSet.{u}} (i : A ⟶ B) (hi : Cofibration i) : Cofibration (Y ◁ i) ∧
      (WeakEquivalence i → trivialCofibrations SSet.{u} (Y ◁ i)) := by
    have (K : SSet.{u}) :
        PreservesColimitsOfSize.{0, 0} ((curriedTensor SSet.{u}).flip.obj K) :=
      kanQuillen_cartesian_monoidal_model.{u, 0, 0}.2.2.1 K
    let P := Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet.{u}) (initial.to Y) i
      initialIsInitial
    have hj : Cofibration (initial.to Y) :=
      (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
    exact ⟨(kanQuillen_cartesian_pushoutProduct P hj hi).1,
      fun hw ↦ (kanQuillen_cartesian_pushoutProduct P hj hi).2 (Or.inr hw)⟩
  exact ⟨fun _ _ i hi ↦ (cofibration_iff _).1 (key i ((cofibration_iff _).2 hi)).1,
    fun _ _ i hi ↦ (key i ((mem_trivialCofibrations_iff i).1 hi).1).2
      ((mem_trivialCofibrations_iff i).1 hi).2⟩

/-- The evaluation `X ^ Y × Y ⟶ X`. -/
def evaluation (X Y : SSet.{u}) : (ihom Y).obj X ⨯ Y ⟶ X :=
  CartesianMonoidalCategory.lift prod.snd prod.fst ≫ (ihom.ev Y).app X

/-- For Kan complexes, evaluation exhibits the internal hom as an exponential in the sense of
Definition A.3.6.1. -/
theorem evaluation_exhibitsExponential (X Y : SSet.{u}) [IsFibrant X] [IsFibrant Y] :
    ExhibitsExponential (evaluation X Y) := by
  let q := tensorLeft_isQuillen Y
  have hcof (K : SSet.{u}) : IsCofibrant K :=
    (isCofibrant_iff K).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  have : IsFibrant ((ihom Y).obj X) := q.isFibrant_obj X
  obtain ⟨h⟩ : PresentsHomotopyProduct (𝟙 ((ihom Y).obj X ⨯ Y) ≫ prod.fst)
      (𝟙 ((ihom Y).obj X ⨯ Y) ≫ prod.snd) := by
    simpa only [Category.id_comp] using fibrantProduct_isHomotopyProduct ((ihom Y).obj X) Y
  refine ⟨h, isExponentialEvaluation_of_cover _ _ fun D ↦ ?_⟩
  obtain ⟨W, _, ⟨i⟩⟩ := exists_fibrant_iso_localization D
  obtain ⟨hW⟩ := fibrantProduct_isHomotopyProduct W Y
  refine ⟨_, i.symm, _, hW, ?_⟩
  let Q := (weakEquivalences SSet.{u}).Q
  -- The comparison is the derived adjunction bijection, up to isomorphisms.
  let s : Y ⊗ W ⟶ W ⨯ Y := prod.lift (snd Y W) (fst Y W)
  let s' : W ⨯ Y ⟶ Y ⊗ W := CartesianMonoidalCategory.lift prod.snd prod.fst
  have hs : s' ≫ s = 𝟙 _ := by ext1 <;> simp [s, s']
  have hs' : s ≫ s' = 𝟙 _ := by ext1 <;> simp [s, s']
  let sQ : Q.obj (W ⨯ Y) ≅ Q.obj (Y ⊗ W) := Q.mapIso ⟨s', s, hs, hs'⟩
  let T : (Q.obj W ⟶ Q.obj ((ihom Y).obj X)) ≃ (Q.obj (W ⨯ Y) ⟶ Q.obj X) :=
    (Iso.homToEquiv (asIso (q.rightComparison.app X)) (Z := Q.obj W)).trans
      ((q.derivedAdjunction.homEquiv _ _).symm.trans
        (Iso.homFromEquiv (sQ ≪≫ (asIso (q.leftComparison.app W)).symm).symm))
  convert T.bijective using 1
  funext φ
  obtain ⟨f, rfl⟩ := map_surjective_of_isLocalization Q W ((ihom Y).obj X) φ
  let g : Y ⊗ W ⟶ X := ((ihom.adjunction Y).homEquiv W X).symm f
  have hg : s' ≫ g = prod.lift (prod.fst ≫ f) prod.snd ≫ evaluation X Y := by
    have : g = Y ◁ f ≫ (ihom.ev Y).app X := (ihom.adjunction Y).homEquiv_counit _ _ f
    rw [this, evaluation, ← Category.assoc, ← Category.assoc]
    congr 1
    ext1 <;> simp [s']
  have hT : T (Q.map f) = Q.map (s' ≫ g) := by
    have e := q.derived_homEquiv g
    rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply] at e
    change (Q.map s' ≫ inv (q.leftComparison.app W)) ≫
      (q.derivedAdjunction.homEquiv _ _).symm (Q.map f ≫ q.rightComparison.app X) = _
    refine (congrArg ((Q.map s' ≫ inv (q.leftComparison.app W)) ≫ ·) e.symm).trans ?_
    rw [Category.assoc, IsIso.inv_hom_id_assoc, Functor.map_comp]
  rw [hT, hg]
  refine Eq.trans ?_ (Q.map_comp _ _).symm
  refine congrArg (· ≫ Q.map (evaluation X Y)) (BinaryFan.IsLimit.hom_ext h ?_ ?_)
  · refine (BinaryFan.IsLimit.lift_fst h _ _).trans ?_
    change Q.map prod.fst ≫ Q.map f = Q.map _ ≫ Q.map _
    simp [← Functor.map_comp]
  · refine (BinaryFan.IsLimit.lift_snd h _ _).trans ?_
    change Q.map prod.snd = Q.map _ ≫ Q.map _
    simp [← Functor.map_comp]

/-- The standard diagram with identity first leg given by evaluation. -/
def evaluationSpan (X Y : SSet.{u}) [IsFibrant X] [IsFibrant Y] :
    StandardWeakExponentialSpan X Y ((ihom Y).obj X) where
  P := (ihom Y).obj X ⨯ Y
  projection := 𝟙 _
  evaluation := evaluation X Y
  fibrantX := inferInstance
  fibrantY := inferInstance
  fibrantZ := (tensorLeft_isQuillen Y).isFibrant_obj X
  trivialProjection := (mem_trivialFibrations_iff _).2 ⟨inferInstance, inferInstance⟩

/-! ### Transport to a slice -/

/-- For a contractible Kan complex `T`, the image `T × X ^ Y` of the internal hom in the slice
over `T` is a weak exponential of `T × X` by `T × Y`. -/
theorem slice_exhibitsWeakExponential (X Y T : SSet.{u}) [IsFibrant X] [IsFibrant Y]
    (hT : trivialFibrations SSet.{u} (terminal.from T)) :
    ExhibitsWeakExponential
      ((Over.star T).map (𝟙 _) ≫ prodComparison (Over.star T) ((ihom Y).obj X) Y)
      ((Over.star T).map (evaluation X Y)) :=
  ((evaluationSpan X Y).exhibitsWeakExponential_map_iff (forget_isQuillen T)
    (forget_isEquivalence T hT)).1 (evaluation_exhibitsExponential X Y)

/-- There are contractible Kan complexes with several vertices: every simplicial set embeds in
one. Then the product functor to the slice is far from an equivalence of categories. -/
example (K : SSet.{u}) : ∃ (T : SSet.{u}) (i : K ⟶ T),
    trivialFibrations SSet.{u} (terminal.from T) ∧ Mono i := by
  let fac := MorphismProperty.factorizationData (cofibrations SSet.{u})
    (trivialFibrations SSet.{u}) (terminal.from K)
  have hp : fac.p = terminal.from fac.Z := terminalIsTerminal.hom_ext _ _
  exact ⟨fac.Z, fac.i, hp ▸ fac.hp,
    (SSet.modelCategoryQuillen.cofibration_iff _).1 ((cofibration_iff _).2 fac.hi)⟩

/-! ### A standard diagram with cofibrant source, and a control -/

/-- The standard diagram of Remark A.3.6.2 for two Kan complexes. Its vertex `Z` is isomorphic to
the internal hom in the homotopy category. -/
example (X Y : SSet.{u}) [IsFibrant X] [IsFibrant Y] :
    ∃ (Z : SSet.{u}) (E : StandardWeakExponentialSpan X Y Z), IsCofibrant E.P ∧
      ExhibitsWeakExponential E.projection E.evaluation ∧
      Nonempty ((weakEquivalences SSet.{u}).Q.obj Z ≅
        (weakEquivalences SSet.{u}).Q.obj ((ihom Y).obj X)) := by
  obtain ⟨h, hev⟩ := evaluation_exhibitsExponential X Y
  obtain ⟨Z, E, z, _, hP, hE, _⟩ := exists_standardWeakExponentialSpan X Y h _ hev
  exact ⟨Z, E, hP, hE, ⟨z⟩⟩

private theorem isEmpty_initial (n : SimplexCategoryᵒᵖ) : IsEmpty ((⊥_ SSet.{u}).obj n) :=
  ⟨fun x ↦ ((initial.to ((Functor.const _).obj PEmpty.{u + 1} : SSet.{u})).app n x).elim⟩

private theorem isFibrant_initial : IsFibrant (⊥_ SSet.{u}) := by
  refine SSet.KanComplex.iff.2 fun n i f _ ↦ ?_
  obtain ⟨j, hj⟩ := exists_ne i
  exact ((isEmpty_initial _).false (SSet.yonedaEquiv (f j hj))).elim

/-- The empty simplicial set is not a weak exponential of itself by itself, whatever the
evaluation: its homotopy category exponential is the point. -/
example {P : SSet.{u}} (p : P ⟶ (⊥_ SSet.{u}) ⨯ ⊥_ SSet.{u}) (e : P ⟶ ⊥_ SSet.{u}) :
    ¬ ExhibitsWeakExponential p e := by
  rintro ⟨_, hev⟩
  have := isFibrant_initial.{u}
  have : IsFibrant (⊤_ SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 inferInstance
  have : IsCofibrant (⊤_ SSet.{u}) :=
    (isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)
  obtain ⟨hW⟩ := fibrantProduct_isHomotopyProduct (⊤_ SSet.{u}) (⊥_ SSet.{u})
  obtain ⟨φ, _⟩ := (hev _ hW).2 ((weakEquivalences SSet.{u}).Q.map prod.snd)
  obtain ⟨f, _⟩ := map_surjective_of_isLocalization (weakEquivalences SSet.{u}).Q _ _ φ
  exact (isEmpty_initial (.op (.mk 0))).false
    (SSet.yonedaEquiv ((terminal.from _ : SSet.stdSimplex.obj (.mk 0) ⟶ ⊤_ _) ≫ f))

end

end HigherToposTheoryExamples.WeakExponentialInvariance
