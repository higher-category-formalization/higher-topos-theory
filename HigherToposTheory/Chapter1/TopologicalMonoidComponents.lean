module
public import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Algebra.Monoid.Defs

/-! # Components and translations of a topological monoid

[HTT Remark 1.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=53),
first clause and the translation input for the bar construction. This file
does not assume or establish the group-completion theorem.
-/
@[expose] public section
open CategoryTheory ContinuousMap
open scoped unitInterval
namespace HigherToposTheory.TopologicalMonoidComponents

variable {M : Type*} [TopologicalSpace M] [Monoid M] [ContinuousMul M]

/-- Path components as an algebraic monoid, with no discreteness assertion
about the quotient topology of the original space. -/
def Components (M : Type*) [TopologicalSpace M] := ZerothHomotopy M

def cls (a : M) : Components M := ZerothHomotopy.mk a

instance : Monoid (Components M) where
  one := cls (1 : M)
  mul := Quotient.map₂ (· * · : M → M → M) (fun _ _ h _ _ k =>
    (show Joined _ _ from (h.prod k).map (f := fun p : M × M => p.1 * p.2) continuous_mul))
  one_mul := fun x => Quotient.inductionOn x fun a => congrArg cls (one_mul a)
  mul_one := fun x => Quotient.inductionOn x fun a => congrArg cls (mul_one a)
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
    congrArg cls (mul_assoc a b c)

def componentHom : M →* Components M where
  toFun := cls
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Existence of an inverse component is equivalent to two paths in the
original monoid, not to a strict inverse of the given element. -/
theorem isUnit_cls_iff_paths (a : M) :
    IsUnit (cls a) ↔ ∃ b : M, Joined (a*b) 1 ∧ Joined (b*a) 1 := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨c,h,k⟩
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact ⟨b, Quotient.exact h, Quotient.exact k⟩
  · rintro ⟨b,h,k⟩
    exact ⟨cls b, Quotient.sound h, Quotient.sound k⟩

/-- Homotopies induce equal maps on actual path components. -/
theorem piZero_eq_of_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (h : f.Homotopic g) :
    zerothHomotopyMap f = zerothHomotopyMap g := by
  funext q
  induction q with | mk x => exact ZerothHomotopy.sound (h.some.evalAt x)

theorem piZero_bijective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) : Function.Bijective (zerothHomotopyMap e.toFun) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨zerothHomotopyMap e.invFun, ?_, ?_⟩
  · intro q
    change (zerothHomotopyMap e.invFun ∘ zerothHomotopyMap e.toFun) q = q
    rw [← zerothHomotopyMap_comp,
      piZero_eq_of_homotopic e.left_inv, zerothHomotopyMap_id]
  · intro q
    change (zerothHomotopyMap e.toFun ∘ zerothHomotopyMap e.invFun) q = q
    rw [← zerothHomotopyMap_comp,
      piZero_eq_of_homotopic e.right_inv, zerothHomotopyMap_id]

def leftHol {a b : M} (p : Path (b*a) 1) :
    (ContinuousMap.mulLeft b |>.comp (ContinuousMap.mulLeft a)).Homotopy (ContinuousMap.id M) where
  toFun z := p z.1 * z.2
  continuous_toFun := (p.continuous.comp continuous_fst).mul continuous_snd
  map_zero_left x := by simp [mul_assoc]
  map_one_left x := by simp

def rightHol {a b : M} (p : Path (a*b) 1) :
    (ContinuousMap.mulRight b |>.comp (ContinuousMap.mulRight a)).Homotopy (ContinuousMap.id M) where
  toFun z := z.2 * p z.1
  continuous_toFun := continuous_snd.mul (p.continuous.comp continuous_fst)
  map_zero_left x := by simp [mul_assoc]
  map_one_left x := by simp

theorem isUnit_cls_iff_left (a : M) :
    IsUnit (cls a) ↔ ∃ e : M ≃ₕ M, e.toFun = ContinuousMap.mulLeft a := by
  constructor
  · intro h
    obtain ⟨b, ⟨p⟩, ⟨q⟩⟩ := (isUnit_cls_iff_paths a).1 h
    exact ⟨⟨.mulLeft a, .mulLeft b, ⟨leftHol q⟩, ⟨leftHol p⟩⟩, rfl⟩
  · rintro ⟨e,h⟩
    have hb := piZero_bijective e
    rw [h] at hb
    apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
    have hmul : (fun c : Components M => cls a * c) = zerothHomotopyMap (.mulLeft a) := by
      funext c; exact Quotient.inductionOn c fun _ => rfl
    rwa [hmul]

theorem isUnit_cls_iff_right (a : M) :
    IsUnit (cls a) ↔ ∃ e : M ≃ₕ M, e.toFun = ContinuousMap.mulRight a := by
  constructor
  · intro h
    obtain ⟨b, ⟨p⟩, ⟨q⟩⟩ := (isUnit_cls_iff_paths a).1 h
    exact ⟨⟨.mulRight a, .mulRight b, ⟨rightHol p⟩, ⟨rightHol q⟩⟩, rfl⟩
  · rintro ⟨e,h⟩
    have hb := piZero_bijective e
    rw [h] at hb
    apply IsUnit.isUnit_iff_mulRight_bijective.mpr
    have hmul : (fun c : Components M => c * cls a) = zerothHomotopyMap (.mulRight a) := by
      funext c; exact Quotient.inductionOn c fun _ => rfl
    rwa [hmul]


/-- Passage to components is functorial for continuous monoid maps and
retains the multiplication on the original representatives. -/
def componentMap {N : Type*} [TopologicalSpace N] [Monoid N] [ContinuousMul N]
    (f : M →* N) (hf : Continuous f) : Components M →* Components N where
  toFun := zerothHomotopyMap ⟨f,hf⟩
  map_one' := congrArg cls f.map_one
  map_mul' x y := Quotient.inductionOn₂ x y fun a b => congrArg cls (f.map_mul a b)

theorem componentMap_cls {N : Type*} [TopologicalSpace N] [Monoid N] [ContinuousMul N]
    (f : M →* N) (hf : Continuous f) (a : M) :
    componentMap f hf (cls a) = cls (f a) := rfl

/-- An arrow of the one-object component category is an isomorphism iff
its original monoid element admits a two-sided inverse up to paths. -/
theorem singleObj_isIso_iff (a : M) :
    IsIso ((SingleObj.toEnd (Components M) (cls a)).asHom) ↔ IsUnit (cls a) :=
  (isUnit_iff_isIso _).symm.trans (MulEquiv.isUnit_map (SingleObj.toEnd (Components M)))

theorem component_category_isGroupoid_iff :
    IsGroupoid (SingleObj (Components M)) ↔ ∀ a : M, IsUnit (cls a) := by
  constructor
  · intro h a
    exact (singleObj_isIso_iff a).mp (h.all_isIso _)
  · intro h
    refine ⟨fun {X Y} f => ?_⟩
    cases X; cases Y
    change IsIso ((SingleObj.toEnd (Components M) f).asHom)
    obtain ⟨a,ha⟩ := ZerothHomotopy.mk_surjective f
    change cls a = f at ha
    rw [← ha]
    exact (singleObj_isIso_iff a).mpr (h a)

/-- Both left and right translations preserve the homotopy type precisely
in the grouplike case; two-sided units in components, not strict inverses
of points, are the condition. -/
theorem component_category_isGroupoid_iff_translations :
    IsGroupoid (SingleObj (Components M)) ↔ ∀ a : M,
      (∃ l : M ≃ₕ M, l.toFun = ContinuousMap.mulLeft a) ∧
      ∃ r : M ≃ₕ M, r.toFun = ContinuousMap.mulRight a := by
  rw [component_category_isGroupoid_iff]
  constructor
  · intro h a
    exact ⟨(isUnit_cls_iff_left a).mp (h a), (isUnit_cls_iff_right a).mp (h a)⟩
  · intro h a
    exact (isUnit_cls_iff_left a).mpr (h a).1


/-- The component test also detects the weak equivalence of the actual left
translation at every base point (including all positive homotopy groups).
It is not a general assertion that weak equivalences are homotopy equivalences. -/
theorem left_weak_iff_isUnit (a : M) :
    IsWeakHomotopyEquivalence (ContinuousMap.mulLeft a) ↔ IsUnit (cls a) := by
  constructor
  · intro h
    apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
    have hmul : (fun c : Components M => cls a * c) = zerothHomotopyMap (.mulLeft a) := by
      funext c; exact Quotient.inductionOn c fun _ => rfl
    exact hmul.symm ▸ h.1
  · intro h
    obtain ⟨e, he⟩ := (isUnit_cls_iff_left a).mp h
    rw [← he]
    exact isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun e.left_inv.some e.right_inv.some

theorem right_weak_iff_isUnit (a : M) :
    IsWeakHomotopyEquivalence (ContinuousMap.mulRight a) ↔ IsUnit (cls a) := by
  constructor
  · intro h
    apply IsUnit.isUnit_iff_mulRight_bijective.mpr
    have hmul : (fun c : Components M => c * cls a) = zerothHomotopyMap (.mulRight a) := by
      funext c; exact Quotient.inductionOn c fun _ => rfl
    exact hmul.symm ▸ h.1
  · intro h
    obtain ⟨e, he⟩ := (isUnit_cls_iff_right a).mp h
    rw [← he]
    exact isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun e.left_inv.some e.right_inv.some

end HigherToposTheory.TopologicalMonoidComponents
