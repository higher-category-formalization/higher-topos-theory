module

public import Mathlib.Data.Quot
public import Mathlib.Topology.Homotopy.Basic

/-!
# Endpoint-relative homotopy classes

The morphisms in the mapping category of HTT Example 1.1.1.2 are homotopies
modulo homotopy relative to the endpoint slices. Reversal and concatenation
descend to these classes for any domain and codomain spaces.
-/

@[expose] public section

open ContinuousMap
open scoped unitInterval

universe u v

namespace HigherToposTheory

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g h : C(X, Y)}

/-- The two endpoint slices of the cylinder on a space. -/
def cylinderEnds (X : Type u) : Set (I × X) :=
  {p | p.1 = 0 ∨ p.1 = 1}

/-- Two homotopies are related when they can be deformed into one another while
fixing both of their endpoint maps. -/
def EndpointHomotopic (F G : Homotopy f g) : Prop :=
  HomotopicRel F.toContinuousMap G.toContinuousMap (cylinderEnds X)

/-- The equivalence relation defining the hom-sets in the mapping category. -/
def endpointHomotopySetoid (f g : C(X, Y)) : Setoid (Homotopy f g) where
  r := EndpointHomotopic
  iseqv := HomotopicRel.equivalence.comap Homotopy.toContinuousMap

/-- A homotopy class relative to both endpoint maps. -/
abbrev HomotopyClass (f g : C(X, Y)) :=
  Quotient (endpointHomotopySetoid f g)

private def reverseTime : C(I × (I × X), I × (I × X)) :=
  ⟨fun ⟨s, t, x⟩ ↦ (s, unitInterval.symm t, x), by fun_prop⟩

/-- Reversing both homotopies preserves endpoint-relative homotopy. -/
theorem EndpointHomotopic.reverse {F G : Homotopy f g} (H : EndpointHomotopic F G) :
    EndpointHomotopic F.symm G.symm := by
  obtain ⟨D⟩ := H
  refine ⟨⟨{
    toContinuousMap := D.toHomotopy.toContinuousMap.comp reverseTime
    map_zero_left := fun ⟨t, x⟩ ↦ D.apply_zero (unitInterval.symm t, x)
    map_one_left := fun ⟨t, x⟩ ↦ D.apply_one (unitInterval.symm t, x) }, ?_⟩⟩
  rintro s ⟨t, x⟩ (ht | ht)
  · change t = 0 at ht
    exact D.eq_fst s (Or.inr (by simp [ht]))
  · change t = 1 at ht
    exact D.eq_fst s (Or.inl (by simp [ht]))

private def swapTimes : C(I × (I × X), I × (I × X)) :=
  ⟨fun ⟨s, t, x⟩ ↦ (t, s, x), by fun_prop⟩

-- In the swapped presentation, concatenation takes place along diagram time,
-- with the deformation parameter carried as part of the source.
private def vary {F G : Homotopy f g}
    (D : HomotopyRel F.toContinuousMap G.toContinuousMap (cylinderEnds X)) :
    Homotopy (f.comp (ContinuousMap.snd : C(I × X, X))) (g.comp ContinuousMap.snd) where
  toContinuousMap := D.toHomotopy.toContinuousMap.comp swapTimes
  map_zero_left := fun ⟨s, x⟩ ↦ (D.eq_fst s (Or.inl rfl)).trans (F.apply_zero x)
  map_one_left := fun ⟨s, x⟩ ↦ (D.eq_fst s (Or.inr rfl)).trans (F.apply_one x)

private theorem vary_trans_apply {F F' : Homotopy f g} {G G' : Homotopy g h}
    (D : HomotopyRel F.toContinuousMap F'.toContinuousMap (cylinderEnds X))
    (E : HomotopyRel G.toContinuousMap G'.toContinuousMap (cylinderEnds X))
    (s t : I) (x : X) (a : Homotopy f g) (b : Homotopy g h)
    (ha : ∀ t, D (s, t, x) = a (t, x)) (hb : ∀ t, E (s, t, x) = b (t, x)) :
    ((vary D).trans (vary E)) (t, s, x) = (a.trans b) (t, x) := by
  rw [Homotopy.trans_apply, Homotopy.trans_apply]
  split_ifs
  · exact ha _
  · exact hb _

/-- Concatenation of homotopies respects endpoint-relative homotopy in both inputs. -/
theorem EndpointHomotopic.concat {F F' : Homotopy f g} {G G' : Homotopy g h}
    (D : EndpointHomotopic F F') (E : EndpointHomotopic G G') :
    EndpointHomotopic (F.trans G) (F'.trans G') := by
  obtain ⟨D⟩ := D
  obtain ⟨E⟩ := E
  refine ⟨⟨{
    toContinuousMap := ((vary D).trans (vary E)).toContinuousMap.comp swapTimes
    map_zero_left := fun ⟨t, x⟩ ↦ vary_trans_apply D E 0 t x F G
      (fun t ↦ D.apply_zero (t, x)) (fun t ↦ E.apply_zero (t, x))
    map_one_left := fun ⟨t, x⟩ ↦ vary_trans_apply D E 1 t x F' G'
      (fun t ↦ D.apply_one (t, x)) (fun t ↦ E.apply_one (t, x)) }, ?_⟩⟩
  rintro s ⟨t, x⟩ (ht | ht)
  · change t = 0 at ht
    subst t
    exact (((vary D).trans (vary E)).apply_zero (s, x)).trans ((F.trans G).apply_zero x).symm
  · change t = 1 at ht
    subst t
    exact (((vary D).trans (vary E)).apply_one (s, x)).trans ((F.trans G).apply_one x).symm

/-- Time reversal on endpoint-relative homotopy classes. -/
def HomotopyClass.reverse : HomotopyClass f g → HomotopyClass g f :=
  Quotient.map' Homotopy.symm (fun _ _ h ↦ EndpointHomotopic.reverse h)

/-- Concatenation on endpoint-relative homotopy classes. -/
noncomputable def HomotopyClass.concat : HomotopyClass f g → HomotopyClass g h → HomotopyClass f h :=
  Quotient.map₂' Homotopy.trans (fun {_ _} h₁ {_ _} h₂ ↦ EndpointHomotopic.concat h₁ h₂)

private theorem realEndpointHomotopic {f g : C(X, ℝ)} (F G : Homotopy f g) :
    EndpointHomotopic F G := by
  refine ⟨⟨{
    toFun := fun ⟨s, t, x⟩ ↦ (1 - (s : ℝ)) * F (t, x) + s * G (t, x)
    continuous_toFun := by fun_prop
    map_zero_left := fun ⟨t, x⟩ ↦ by simp
    map_one_left := fun ⟨t, x⟩ ↦ by simp }, ?_⟩⟩
  intro s p hp
  obtain ⟨t, x⟩ := p
  have he : G (t, x) = F (t, x) := by
    rcases hp with ht | ht
    · rw [show t = 0 from ht]
      simp
    · rw [show t = 1 from ht]
      simp
  change (1 - (s : ℝ)) * F (t, x) + s * G (t, x) = F (t, x)
  rw [he]
  ring

private def addOne : C(ℝ, ℝ) :=
  ⟨fun x ↦ x + 1, by fun_prop⟩

private def linearHomotopy : Homotopy (ContinuousMap.id ℝ) addOne where
  toFun p := p.2 + p.1
  continuous_toFun := by fun_prop
  map_zero_left _ := by simp
  map_one_left _ := rfl

private def quadraticHomotopy : Homotopy (ContinuousMap.id ℝ) addOne where
  toFun p := p.2 + (p.1 : ℝ) ^ 2
  continuous_toFun := by fun_prop
  map_zero_left _ := by simp
  map_one_left _ := by simp [addOne]

-- The representatives differ at time 1/2 but their classes agree.
example : ∃ F G : Homotopy (ContinuousMap.id ℝ) addOne,
    F ≠ G ∧ (Quotient.mk (endpointHomotopySetoid _ _) F : HomotopyClass _ _) = Quotient.mk _ G := by
  refine ⟨linearHomotopy, quadraticHomotopy, ?_,
    Quotient.sound (realEndpointHomotopic linearHomotopy quadraticHomotopy)⟩
  intro h
  have he := Homotopy.congr_fun h (⟨1 / 2, by norm_num⟩, 0)
  change (0 : ℝ) + 1 / 2 = 0 + (1 / 2) ^ 2 at he
  norm_num at he

end HigherToposTheory
