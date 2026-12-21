module

public import HigherToposTheory.Chapter2.JoyalFibrancy
import HigherToposTheory.Chapter2.InnerFibrationsJoyal
import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
# Categorical fibrations and inner fibrations

[HTT Remark 2.2.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=110)
(April 2017, printed p. 92). The Book categorical-fibration test implies
inner fibrancy over an arbitrary base. The source-point inclusion into
Mathlib's walking coherent isomorphism is a counterexample to the converse,
while the mounted Joyal fibrancy criterion gives the converse over a point.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialMap

/-- The categorical-fibration lifting test of HTT for the Book's categorical equivalences. -/
def IsCategoricalFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], IsCategoricalEquivalence i → HasLiftingProperty i p

/-- A Joyal categorical fibration satisfies the Book's lifting test. -/
theorem IsCategoricalFibration.of_categoricalFibrations {X S : SSet.{u}} {p : X ⟶ S}
    (hp : SSet.categoricalFibrations p) : IsCategoricalFibration p :=
  fun i _ hi ↦ hp i ⟨inferInstance, hi.categoricalEquivalences⟩

/-- Categorical fibrations lift against every inner horn inclusion over any base. -/
theorem IsCategoricalFibration.innerFibration {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCategoricalFibration p) : InnerFibration p := by
  constructor
  rintro _ _ _ ⟨i, h₀, hₙ⟩
  exact hp _ (isCategoricalEquivalence_of_innerAnodyneExtensions
    (innerAnodyneExtensions.horn_ι h₀ hₙ))

/-- Over any terminal simplicial set the categorical and inner fibration tests agree. -/
theorem isCategoricalFibration_iff_innerFibration_of_isTerminal {X S : SSet.{u}}
    (p : X ⟶ S) (hS : IsTerminal S) : IsCategoricalFibration p ↔ InnerFibration p := by
  refine ⟨IsCategoricalFibration.innerFibration, fun hp ↦ ?_⟩
  have hX := (quasicategory_iff_of_isTerminal p hS).2 hp
  refine fun A B i _ hi ↦ ⟨fun {f g} sq ↦ ?_⟩
  let q := terminal.from X
  let t : CommSq f i q (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  let ht := (quasicategory_iff_lifts_mono_categoricalEquivalence X).1 hX i hi
  obtain ⟨l⟩ := (ht.sq_hasLift t).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l, l.fac_left, hS.hom_ext _ _⟩

/-- The inclusion of the source point in the coherent interval is an inner fibration. -/
theorem innerFibration_coherentIso_sourceInclusion :
    InnerFibration coherentIso.sourceInclusion.{u} := by
  apply (innerFibration_nerve_iff_quasicategory _).2
  exact (quasicategory_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{u}))
    stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩

/-- The target vertex of the coherent interval is outside the image of its source point. -/
theorem coherentIso_sourceInclusion_app_ne_target (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    coherentIso.sourceInclusion.app (op ⦋0⦌) x ≠ coherentIso.x₁ := by
  rw [coherentIso.sourceInclusion_eq_const]
  intro h
  have h₀ : coherentIso.x₀ = coherentIso.x₁ := by
    simpa [SSet.const] using h
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) h₀)

/-- The source inclusion fails the categorical fibration test against itself. The diagonal
would have to lift the target vertex, which the source point cannot do. -/
theorem not_isCategoricalFibration_coherentIso_sourceInclusion :
    ¬ IsCategoricalFibration coherentIso.sourceInclusion.{u} := by
  intro h
  let i := coherentIso.sourceInclusion.{u}
  let : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  have hi : IsCategoricalEquivalence i :=
    IsCategoricalEquivalence.of_categoricalEquivalences i coherentIso.categoricalEquivalence_sourceInclusion
  let sq : CommSq (𝟙 _) i i (𝟙 _) := ⟨by simp⟩
  obtain ⟨l⟩ := ((h i hi).sq_hasLift sq).exists_lift
  exact coherentIso_sourceInclusion_app_ne_target (l.l.app (op ⦋0⦌) coherentIso.x₁)
    (congrArg (fun f : coherentIso.{u} ⟶ coherentIso.{u} ↦ f.app (op ⦋0⦌) coherentIso.x₁)
      l.fac_right)

end HigherToposTheory.SimplicialMap
