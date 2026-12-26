module

public import HigherToposTheory.Chapter4.OrdinaryCofibrantStrictification
import all HigherToposTheory.Chapter4.SimplicialWeightedDiagramColimit
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Natural lifts from the strict weighted diagram

The actual strict weight is projectively cofibrant as a diagram. The
weighted adjunction transfers its lifting property to the strictification,
using the mapping spaces out of the original diagram to test the right map.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedPresheafEmbeddingComplete
open HigherToposTheory.OrdinaryStrictificationWeights
open HigherToposTheory.SimplicialWeightedDiagramColimit

namespace HigherToposTheory.OrdinaryCofibrantStrictification

universe u a h

noncomputable section

attribute [local instance] kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [SmallCategory I] {A : Type a} [Category.{h} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

local notation "Src" => coherentRealization.obj (nerve I)
local notation "Psh" => SimplicialPresheafCategory Src

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

/-- Every natural transformation from the strictification lifts naturally along
a map which induces trivial Kan fibrations on mapping spaces from the original
diagram values. -/
theorem strictification_exists_lift [HasColimitsOfSize.{u, u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x))
    {Q Y : I ⥤ A} (q : Q ⟶ Y)
    (hq : ∀ j x, trivialFibrations SSet.{u}
      (eHomWhiskerLeft SSet.{u} (F.toEnrichedFunctor.obj x) (q.app j)))
    (η : (strictification T R hT F hF).strict ⟶ Y) :
    ∃ l : (strictification T R hT F hF).strict ⟶ Q, l ≫ q = η := by
  let weights := resolution I
  let := weights.model
  let W := DiscreteIndex.forget weights.strict.toEnrichedFunctor
  let L := left T F.toEnrichedFunctor R
  let M := right F.toEnrichedFunctor
  have e : (strictification T R hT F hF).strict = W ⋙ L :=
    strictification_strict T R hT F hF
  let θ : W ⋙ L ⟶ Y := eqToHom e.symm ≫ η
  let adj := (adjunction T F.toEnrichedFunctor R).whiskerRight I
  let p := Functor.whiskerRight q M
  have hp (j : I) : trivialFibrations Psh (p.app j) := by
    constructor
    · rw [weights.fibrations_eq]
      intro x
      change fibrations SSet.{u} (component (M.map (q.app j)) x)
      rw [right_map_component F.toEnrichedFunctor]
      exact (hq j x.unop).1
    · rw [weights.weakEquivalences_eq]
      intro x
      change weakEquivalences SSet.{u} (component (M.map (q.app j)) x)
      rw [right_map_component F.toEnrichedFunctor]
      exact (hq j x.unop).2
  let D := DiscreteIndex.restrictDiagrams (I := I) (A := Psh)
  obtain ⟨Z, hZ, hZ'⟩ := weights.projectiveCofibrations_initial_to_strict
  let h₀ := hZ.isInitialObj D Z
  have hi := (DiscreteIndex.projectiveCofibrations_iff_restrict (hZ.to weights.strict)).1 hZ'
  let θ' : W ⟶ Y ⋙ M := adj.homEquiv W Y θ
  let sq : CommSq (h₀.to (Q ⋙ M)) (D.map (hZ.to weights.strict)) p θ' :=
    ⟨h₀.hom_ext _ _⟩
  let : sq.HasLift := (hi p ⟨fun j ↦ (hp j).1, fun j ↦ (hp j).2⟩).sq_hasLift sq
  let l : W ⋙ L ⟶ Q := (adj.homEquiv W Q).symm sq.lift
  have hl : l ≫ q = θ := by
    apply (adj.homEquiv W Y).injective
    rw [adj.homEquiv_naturality_right]
    change adj.homEquiv W Q ((adj.homEquiv W Q).symm sq.lift) ≫ p = θ'
    rw [Equiv.apply_symm_apply]
    exact sq.fac_right
  refine ⟨eqToHom e ≫ l, ?_⟩
  rw [Category.assoc, hl]
  simp [θ]

/-- Over a pointwise weak fibrant replacement, a pointwise weak cover with
fibrant values needs only the fibration test on the original mapping spaces.
The lift to the cover is pointwise a weak equivalence. -/
theorem strictification_exists_weak_lift [HasColimitsOfSize.{u, u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x))
    {Q Y : I ⥤ A} (q : Q ⟶ Y)
    (hQ : ∀ j, IsFibrant (Q.obj j)) (hY : ∀ j, IsFibrant (Y.obj j))
    (hq : ∀ j, WeakEquivalence (q.app j))
    (hmap : ∀ j x, Fibration
      (eHomWhiskerLeft SSet.{u} (F.toEnrichedFunctor.obj x) (q.app j)))
    (η : (strictification T R hT F hF).strict ⟶ Y)
    (hη : ∀ j, WeakEquivalence (η.app j)) :
    ∃ l : (strictification T R hT F hF).strict ⟶ Q,
      l ≫ q = η ∧ ∀ j, WeakEquivalence (l.app j) := by
  let weights := resolution I
  let := weights.model
  let adj := isQuillenAdjunction T F.toEnrichedFunctor R hT hF
    weights.model weights.fibrations_eq weights.weakEquivalences_eq
  have htriv (j : I) (x : Src) : trivialFibrations SSet.{u}
      (eHomWhiskerLeft SSet.{u} (F.toEnrichedFunctor.obj x) (q.app j)) := by
    refine ⟨(fibration_iff _).1 (hmap j x), ?_⟩
    let := hQ j
    let := hY j
    let := hq j
    let := adj.map_fibrant_weakEquivalence (q.app j)
    have hx := (weights.weakEquivalences_eq ▸
      mem_weakEquivalences ((right F.toEnrichedFunctor).map (q.app j))) (Opposite.op x)
    simpa only [right_map_component F.toEnrichedFunctor, Opposite.unop_op] using hx
  obtain ⟨l, hl⟩ := strictification_exists_lift T R hT F hF q htriv η
  refine ⟨l, hl, fun j ↦ ?_⟩
  let := hq j
  let := hη j
  exact weakEquivalence_of_postcomp_of_fac (congrArg (fun s ↦ s.app j) hl)

end

end HigherToposTheory.OrdinaryCofibrantStrictification
