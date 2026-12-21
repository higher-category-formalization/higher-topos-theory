module

import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
import HigherToposTheory.Chapter2.SimplicialWalkingArrow
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.WalkingLabel
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
The parameter in Hub issue #3073 has one vertex and two edges. An
`n`-simplex labels every edge of the standard `n`-simplex by a boolean,
with false on constant edges. This describes the 1-coskeleton of the graph
with one vertex and one extra loop.
-/

open CategoryTheory Category Limits MorphismProperty Opposite MonoidalCategory
open CartesianMonoidalCategory
open scoped Simplicial MonoidalClosed

namespace HigherToposTheory.EnrichedDiagramNontrivialParameter

open EnrichedFunctorCategory

noncomputable section

private abbrev collapse : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.σ 0
private abbrev endpoint : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0

private abbrev EdgeLabels (n : SimplexCategory) :=
  {l : (⦋1⦌ ⟶ n) → Bool // ∀ b : ⦋0⦌ ⟶ n, l (collapse ≫ b) = false}

private def K : SSet.{0} where
  obj n := EdgeLabels n.unop
  map f := ↾fun l ↦ ⟨fun a ↦ l.val (a ≫ f.unop), fun b ↦ by
    change l.val ((collapse ≫ b) ≫ f.unop) = false
    rw [assoc]
    exact l.property _⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro l
    apply Subtype.ext
    funext a
    change l.val (a ≫ 𝟙 _) = l.val a
    rw [comp_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro l
    apply Subtype.ext
    funext a
    change l.val (a ≫ g.unop ≫ f.unop) = l.val ((a ≫ g.unop) ≫ f.unop)
    rw [assoc]

private def vertex : K _⦋0⦌ := ⟨fun _ ↦ false, fun _ ↦ rfl⟩

private theorem unique_vertex (v : K _⦋0⦌) : v = vertex := by
  apply Subtype.ext
  funext a
  have ha : a = collapse ≫ 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    apply DFunLike.ext
    intro i
    exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
  exact ha ▸ v.property (𝟙 _)

private theorem identity_not_constant :
    ¬ ∃ b : ⦋0⦌ ⟶ ⦋1⦌, 𝟙 ⦋1⦌ = collapse ≫ b := by
  rintro ⟨b, hb⟩
  have h₀ := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) hb
  have h₁ := congrArg (fun f : ⦋1⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 1) hb
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.trans h₁.symm)

private def extraEdge : K _⦋1⦌ :=
  ⟨fun a ↦ if a = 𝟙 _ then true else false,
    fun b ↦ ite_eq_right (fun e ↦ identity_not_constant ⟨b, e.symm⟩)⟩

private theorem identity_ne_constant : 𝟙 K ≠ SSet.const vertex := by
  intro h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) extraEdge
  have hl := congrArg (fun x : K _⦋1⦌ ↦ x.val (𝟙 ⦋1⦌)) e
  change (if 𝟙 ⦋1⦌ = 𝟙 ⦋1⦌ then true else false) = false at hl
  simp at hl

private def fromLabels (X : SSet.{0}) (l : X _⦋1⦌ → Bool)
    (h : ∀ v : X _⦋0⦌, l (X.map collapse.op v) = false) : X ⟶ K where
  app n := ↾fun x ↦ ⟨fun a ↦ l (X.map a.op x), fun b ↦ by
    change l (X.map (b.op ≫ collapse.op) x) = false
    rw [X.map_comp]
    exact h _⟩
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext a
    change l (X.map a.op (X.map g x)) = l (X.map (g ≫ a.op) x)
    rw [X.map_comp]
    rfl

private theorem label_naturality {X : SSet.{0}} (f : X ⟶ K)
    {n : SimplexCategory} (x : X.obj (op n)) (a : ⦋1⦌ ⟶ n) :
    (f.app (op ⦋1⦌) (X.map a.op x)).val (𝟙 ⦋1⦌) = (f.app (op n) x).val a := by
  have e := ConcreteCategory.congr_hom (f.naturality a.op) x
  have e' := congrArg (fun l : K _⦋1⦌ ↦ l.val (𝟙 ⦋1⦌)) e
  change (f.app (op ⦋1⦌) (X.map a.op x)).val (𝟙 _) =
    (f.app (op n) x).val (𝟙 _ ≫ a) at e'
  rwa [id_comp] at e'

private theorem mono_extends {X Y : SSet.{0}} (i : X ⟶ Y) [Mono i] (f : X ⟶ K) :
    ∃ g : Y ⟶ K, i ≫ g = f := by
  classical
  let l (x : X _⦋1⦌) := (f.app (op ⦋1⦌) x).val (𝟙 ⦋1⦌)
  let m (y : Y _⦋1⦌) : Bool :=
    if q : ∃ x, i.app (op ⦋1⦌) x = y then l q.choose else false
  have hinj : Function.Injective (i.app (op ⦋1⦌)) := (mono_iff_injective _).mp inferInstance
  have hm (x : X _⦋1⦌) : m (i.app (op ⦋1⦌) x) = l x := by
    have q : ∃ x', i.app (op ⦋1⦌) x' = i.app (op ⦋1⦌) x := ⟨x, rfl⟩
    change (if h : ∃ x', i.app (op ⦋1⦌) x' = i.app (op ⦋1⦌) x then l h.choose else false) = l x
    rw [dite_eq_left q, hinj q.choose_spec]
  have hdegen (x : X _⦋0⦌) : l (X.map collapse.op x) = false := by
    dsimp only [l]
    rw [label_naturality]
    simpa only [comp_id] using (f.app (op ⦋0⦌) x).property (𝟙 _)
  have hi : ∀ {n k : SimplexCategoryᵒᵖ} (a : n ⟶ k) (u : X.obj n),
      i.app k (X.map a u) = Y.map a (i.app n u) :=
    fun a u ↦ ConcreteCategory.congr_hom (i.naturality a) u
  have hnormal (v : Y _⦋0⦌) : m (Y.map collapse.op v) = false := by
    by_cases q : ∃ x, i.app (op ⦋1⦌) x = Y.map collapse.op v
    · obtain ⟨x, hx⟩ := q
      have hv : i.app (op ⦋0⦌) (X.map endpoint.op x) = v := by
        rw [hi, hx, ← comp_apply, ← Y.map_comp]
        change Y.map (endpoint ≫ collapse).op v = _
        have he : endpoint ≫ collapse = 𝟙 ⦋0⦌ := by
          apply SimplexCategory.Hom.ext
          apply DFunLike.ext
          intro i
          exact Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm
        rw [he, op_id, Y.map_id]
        rfl
      have he : X.map collapse.op (X.map endpoint.op x) = x := hinj (by rw [hi, hv, hx])
      rw [← hx, hm, ← he, hdegen]
    · exact dite_eq_right q
  refine ⟨fromLabels Y m hnormal, ?_⟩
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext a
  change m (Y.map a.op (i.app n x)) = (f.app n x).val a
  rw [← hi a.op x, hm]
  exact label_naturality f x a

/-- The terminal map of the simplicial parameter is a trivial Kan fibration. -/
private theorem trivialKanToUnit : (monomorphisms SSet.{0}).rlp (toUnit K) := by
  intro X Y i hi
  let : Mono i := hi
  constructor
  intro f b s
  obtain ⟨g, hg⟩ := mono_extends i f
  exact ⟨⟨g, hg, isTerminalTensorUnit.hom_ext _ _⟩⟩

private abbrev U := 𝟙_ SSet.{0}
private abbrev J := SimplicialWalkingArrow K
private abbrev D := EnrichedFunctorCategory SSet.{0} J SSet.{0}

private def freeOnSource : D := of (walkingArrowLabel U K (MonoidalClosed.unitNatIso.hom.app K))
private def constantUnit : D :=
  of (walkingArrowLabel U U (toUnit K ≫ MonoidalClosed.unitNatIso.hom.app U))

private theorem unique_map_from_unit (g : U ⟶ K) : g = SSet.const vertex := by
  have hv : g.app (op ⦋0⦌) PUnit.unit = vertex := unique_vertex _
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  have e := ConcreteCategory.congr_hom (g.naturality (n.unop.const ⦋0⦌ 0).op) PUnit.unit
  change g.app n PUnit.unit = K.map (n.unop.const ⦋0⦌ 0).op (g.app (op ⦋0⦌) PUnit.unit) at e
  exact e.trans (congrArg (K.map (n.unop.const ⦋0⦌ 0).op ·) hv)

private def toConstantComponent (x : J) :
    freeOnSource.toEnrichedFunctor.obj x ⟶ constantUnit.toEnrichedFunctor.obj x := by
  rcases x with ⟨_ | _⟩ <;> exact toUnit _

set_option backward.isDefEq.respectTransparency false in
private def mapToConstant : freeOnSource ⟶ constantUnit :=
  homOfOrdinaryComponents toConstantComponent (by
    intro x
    rintro ⟨_ | _⟩ <;>
      apply ((ihom.adjunction (freeOnSource.toEnrichedFunctor.obj x)).homEquiv _ U).symm.injective <;>
      exact isTerminalTensorUnit.hom_ext _ _)

/-- The two values of the actual enriched terminal map are trivial Kan
fibrations. -/
example : componentwise (V := SSet.{0}) (C := J) ((monomorphisms SSet.{0}).rlp) mapToConstant := by
  rintro ⟨x⟩
  cases x
  · change (monomorphisms SSet.{0}).rlp (toUnit U)
    have e : toUnit U = 𝟙 U := isTerminalTensorUnit.hom_ext _ _
    rw [e]
    exact (monomorphisms SSet.{0}).rlp.id_mem U
  · exact trivialKanToUnit

set_option backward.isDefEq.respectTransparency false in
/-- Any enriched map from the unit diagram to the free diagram would make the
identity on the full parameter factor through its unique vertex. -/
private theorem noEnrichedSection : IsEmpty (constantUnit ⟶ freeOnSource) := by
  refine ⟨fun s ↦ ?_⟩
  let x := SimplicialWalkingArrow.source K
  let y := SimplicialWalkingArrow.target K
  let v : U ⟶ K := component s y
  have hx : component s x = 𝟙 U := isTerminalTensorUnit.hom_ext _ _
  have hs := component_naturality s x y
  change (toUnit K ≫ MonoidalClosed.unitNatIso.hom.app U) ≫ eHomWhiskerLeft SSet.{0} U v =
    MonoidalClosed.unitNatIso.hom.app K ≫ eHomWhiskerRight SSet.{0} (component s x) K at hs
  erw [hx, eHomWhiskerRight_id, comp_id] at hs
  have hn : MonoidalClosed.unitNatIso.hom.app U ≫ (ihom U).map v =
      v ≫ MonoidalClosed.unitNatIso.hom.app K :=
    (MonoidalClosed.unitNatIso.hom.naturality v).symm
  have hv : toUnit K ≫ v = 𝟙 K := by
    apply (cancel_mono (MonoidalClosed.unitNatIso.hom.app K)).mp
    calc
      (toUnit K ≫ v) ≫ MonoidalClosed.unitNatIso.hom.app K =
          toUnit K ≫ (MonoidalClosed.unitNatIso.hom.app U ≫ (ihom U).map v) := by rw [hn, assoc]
      _ = (toUnit K ≫ MonoidalClosed.unitNatIso.hom.app U) ≫ eHomWhiskerLeft SSet.{0} U v :=
        (assoc _ _ _).symm.trans (congrArg (_ ≫ ·)
          (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft (C := SSet.{0}) U v).symm)
      _ = _ := hs.trans (id_comp _).symm
  rw [unique_map_from_unit v, SSet.comp_const] at hv
  exact identity_ne_constant hv.symm

private abbrev EmptySet : SSet.{0} := (⊥ : U.Subcomplex)

private def emptyDiagram : D :=
  of (walkingArrowLabel EmptySet EmptySet (toUnit K ≫ eId SSet.{0} EmptySet))

private def fromEmpty (F : D) : emptyDiagram ⟶ F :=
  homOfOrdinaryComponents
    (fun x ↦ by rcases x with ⟨_ | _⟩ <;> exact SSet.Subcomplex.isInitialBot.to _) (by
      intro x y
      rcases x with ⟨_ | _⟩ <;>
        apply ((ihom.adjunction EmptySet).homEquiv _ (F.toEnrichedFunctor.obj y)).symm.injective <;>
        apply SSet.hom_ext <;> intro n <;> apply ConcreteCategory.hom_ext <;>
        rintro ⟨a, _⟩ <;> exact a.property.elim)

/-- The pointwise monomorphism from the empty diagram tests the actual
enriched naturality condition. Its square against the pointwise trivial Kan
fibration admits no lift. -/
example : componentwise (V := SSet.{0}) (C := J) (monomorphisms SSet.{0})
      (fromEmpty constantUnit) ∧
    ¬ HasLiftingProperty (fromEmpty constantUnit) mapToConstant := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨_ | _⟩ <;> apply (NatTrans.mono_iff_mono_app _).mpr <;> intro n <;>
      exact (mono_iff_injective _).mpr (fun x _ _ ↦ x.property.elim)
  · let sq : CommSq (fromEmpty freeOnSource) (fromEmpty constantUnit) mapToConstant
        (𝟙 constantUnit) := ⟨by
      apply ordinaryComponent_ext
      rintro ⟨_ | _⟩ <;> exact SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    exact noEnrichedSection.false sq.lift

private theorem forgetHom_eq {X Y : SSet.{0}}
    (f g : ForgetEnrichment.of SSet.{0} X ⟶ ForgetEnrichment.of SSet.{0} Y)
    (h : ∀ u v : X ⟶ Y, u = v) : f = g := by
  have eq := h ((eHomEquiv SSet.{0}).symm (ForgetEnrichment.homTo SSet.{0} f))
    ((eHomEquiv SSet.{0}).symm (ForgetEnrichment.homTo SSet.{0} g))
  exact congrArg (ForgetEnrichment.homOf SSet.{0}) ((eHomEquiv SSet.{0}).symm.injective eq)

private def forgottenMap : freeOnSource.toEnrichedFunctor.forget ⟶
    constantUnit.toEnrichedFunctor.forget where
  app x := ForgetEnrichment.homOf SSet.{0} ((eHomEquiv (C := SSet.{0}) SSet.{0})
    (toConstantComponent (ForgetEnrichment.to SSet.{0} x)))
  naturality x y f := by
    apply forgetHom_eq
    rcases y with ⟨_⟩
    rename_i y
    rcases y with ⟨_ | _⟩ <;> exact isTerminalTensorUnit.hom_ext

private def sectionComponent (x : J) :
    constantUnit.toEnrichedFunctor.obj x ⟶ freeOnSource.toEnrichedFunctor.obj x := by
  rcases x with ⟨_ | _⟩
  · exact 𝟙 U
  · exact SSet.const vertex

private def forgottenSection : constantUnit.toEnrichedFunctor.forget ⟶
    freeOnSource.toEnrichedFunctor.forget where
  app x := ForgetEnrichment.homOf SSet.{0} ((eHomEquiv (C := SSet.{0}) SSet.{0})
    (sectionComponent (ForgetEnrichment.to SSet.{0} x)))
  naturality x y f := by
    apply forgetHom_eq
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> intro u v
    all_goals first
      | exact isTerminalTensorUnit.hom_ext u v
      | exact (unique_map_from_unit u).trans (unique_map_from_unit v).symm

/-- Forgetting the indexing enrichment leaves a section of the terminal map. -/
example : forgottenSection ≫ forgottenMap = 𝟙 _ := by
  ext x
  apply forgetHom_eq
  rcases x with ⟨_ | _⟩ <;> exact isTerminalTensorUnit.hom_ext

end

end HigherToposTheory.EnrichedDiagramNontrivialParameter
