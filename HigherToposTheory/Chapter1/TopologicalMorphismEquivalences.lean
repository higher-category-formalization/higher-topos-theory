module

public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
public import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
public import Mathlib.Topology.Homotopy.Equiv
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic.TFAE

/-!
# Equivalences of morphisms in topological categories

[HTT Proposition 1.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=52).
A morphism invertible in the path-component category has a homotopy inverse.
Composing with that inverse induces actual homotopy equivalences of hom spaces.
In each variance, weak homotopy equivalences suffice by Yoneda on path components.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory
open scoped MonoidalCategory Topology

universe u v

namespace HigherToposTheory.TopologicalCategory

noncomputable section

variable {C : TopologicalCategory.{u, v}} {x y : C}

private abbrev value {A B : CompactlyGeneratedWeakHausdorff.{u}} (f : A ⟶ B) :
    C(A.obj, B.obj) := ConcreteCategory.hom f.hom

/-- The continuous map given by postcomposition with the point `f`. -/
def postcomposeHom (f : homSpace x y) (z : C) : C(homSpace z x, homSpace z y) :=
  value (CartesianMonoidalCategory.lift (𝟙 _)
    (cgHom (ContinuousMap.const (homSpace z x) f)) ≫
      eComp CompactlyGeneratedWeakHausdorff.{u} z x y)

/-- The continuous map given by precomposition with the point `f`. -/
def precomposeHom (f : homSpace x y) (z : C) : C(homSpace y z, homSpace x z) :=
  value (CartesianMonoidalCategory.lift
    (cgHom (ContinuousMap.const (homSpace y z) f)) (𝟙 _) ≫
      eComp CompactlyGeneratedWeakHausdorff.{u} x y z)

@[simp] theorem postcomposeHom_apply (f : homSpace x y) (z : C) (h : homSpace z x) :
    postcomposeHom f z h = composePoints h f := by rfl

@[simp] theorem precomposeHom_apply (f : homSpace x y) (z : C) (h : homSpace y z) :
    precomposeHom f z h = composePoints f h := by rfl

private theorem composePoints_id {a b : C} (h : homSpace a b) :
    composePoints h (identityPoint b) = h :=
  congrArg (fun k ↦ value k h) (e_comp_id CompactlyGeneratedWeakHausdorff.{u} a b)

private theorem id_composePoints {a b : C} (h : homSpace a b) :
    composePoints (identityPoint a) h = h :=
  congrArg (fun k ↦ value k h) (e_id_comp CompactlyGeneratedWeakHausdorff.{u} a b)

private theorem composePoints_assoc {a b c d : C}
    (f : homSpace a b) (g : homSpace b c) (h : homSpace c d) :
    composePoints (composePoints f g) h = composePoints f (composePoints g h) :=
  congrArg (fun k ↦ value k (f, g, h)) (e_assoc CompactlyGeneratedWeakHausdorff.{u} a b c d)

-- The ordinary product with the interval remains compactly generated.
-- Lift only the interval to apply the fixed-universe compact-product theorem.
private theorem intervalProdCompactlyGenerated (A : Type u) [TopologicalSpace A]
    [UCompactlyGeneratedSpace.{u} A] :
    UCompactlyGeneratedSpace.{u} (unitInterval × A) := by
  letI : UCompactlyGeneratedSpace.{u} (ULift.{u} unitInterval × A) :=
    compactlyGenerated_prod_of_compactHausdorff _ _
  let e : ULift.{u} unitInterval × A ≃ₜ unitInterval × A :=
    Homeomorph.prodCongr Homeomorph.ulift (Homeomorph.refl A)
  exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.coinduced_eq.symm

private theorem continuous_value_comp_pair {T : Type u} [TopologicalSpace T]
    [UCompactlyGeneratedSpace.{u} T] {A B D : CompactlyGeneratedWeakHausdorff.{u}}
    (m : A ⊗ B ⟶ D) (p : C(T, A.obj)) (q : C(T, B.obj)) :
    Continuous (fun t ↦ value m (p t, q t)) := by
  let pair : C(T, A.obj × B.obj) := p.prodMk q
  let pair' : C(T, (A ⊗ B).obj) :=
    ⟨pair, continuous_into_compactGeneration pair⟩
  exact ((value m).comp pair').continuous

private theorem postcomposeHom_homotopic {f g : homSpace x y} (p : Path f g) (z : C) :
    (postcomposeHom f z).Homotopic (postcomposeHom g z) := by
  let _ := intervalProdCompactlyGenerated (homSpace z x)
  exact ⟨{
    toFun t := composePoints t.2 (p t.1)
    continuous_toFun := continuous_value_comp_pair (eComp CompactlyGeneratedWeakHausdorff.{u} z x y)
      ContinuousMap.snd (p.toContinuousMap.comp ContinuousMap.fst)
    map_zero_left h := by change composePoints h (p 0) = composePoints h f; rw [p.source]
    map_one_left h := by change composePoints h (p 1) = composePoints h g; rw [p.target] }⟩

private theorem precomposeHom_homotopic {f g : homSpace x y} (p : Path f g) (z : C) :
    (precomposeHom f z).Homotopic (precomposeHom g z) := by
  let _ := intervalProdCompactlyGenerated (homSpace y z)
  exact ⟨{
    toFun t := composePoints (p t.1) t.2
    continuous_toFun := continuous_value_comp_pair (eComp CompactlyGeneratedWeakHausdorff.{u} x y z)
      (p.toContinuousMap.comp ContinuousMap.fst) ContinuousMap.snd
    map_zero_left h := by change composePoints (p 0) h = composePoints f h; rw [p.source]
    map_one_left h := by change composePoints (p 1) h = composePoints g h; rw [p.target] }⟩

/-- An inverse in the path-component category is represented by a morphism
whose two composites are joined to the identities by paths in the hom spaces. -/
theorem isIso_classOf_iff_exists_homotopyInverse (f : homSpace x y) :
    IsIso (classOf f) ↔ ∃ g : homSpace y x,
      Joined (composePoints f g) (identityPoint x) ∧
      Joined (composePoints g f) (identityPoint y) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := ZerothHomotopy.mk_surjective (CategoryTheory.inv (classOf f))
    refine ⟨g, (classOf_eq_iff _ _).mp ?_, (classOf_eq_iff _ _).mp ?_⟩ <;>
      rw [classOf_composePoints, classOf_identityPoint, show classOf g = _ from hg] <;> simp
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨⟨classOf g, (classOf_eq_iff _ _).mpr h₁, (classOf_eq_iff _ _).mpr h₂⟩⟩

private def postcomposeHomEquiv {f : homSpace x y} {g : homSpace y x}
    (h₁ : Joined (composePoints f g) (identityPoint x))
    (h₂ : Joined (composePoints g f) (identityPoint y)) (z : C) :
    ContinuousMap.HomotopyEquiv (homSpace z x) (homSpace z y) where
  toFun := postcomposeHom f z
  invFun := postcomposeHom g z
  left_inv := by
    convert postcomposeHom_homotopic h₁.somePath z using 1
    · ext h
      exact composePoints_assoc h f g
    · ext h
      exact (composePoints_id h).symm
  right_inv := by
    convert postcomposeHom_homotopic h₂.somePath z using 1
    · ext h
      exact composePoints_assoc h g f
    · ext h
      exact (composePoints_id h).symm

private def precomposeHomEquiv {f : homSpace x y} {g : homSpace y x}
    (h₁ : Joined (composePoints f g) (identityPoint x))
    (h₂ : Joined (composePoints g f) (identityPoint y)) (z : C) :
    ContinuousMap.HomotopyEquiv (homSpace y z) (homSpace x z) where
  toFun := precomposeHom f z
  invFun := precomposeHom g z
  left_inv := by
    convert precomposeHom_homotopic h₂.somePath z using 1
    · ext h
      exact (composePoints_assoc g f h).symm
    · ext h
      exact (id_composePoints h).symm
  right_inv := by
    convert precomposeHom_homotopic h₁.somePath z using 1
    · ext h
      exact (composePoints_assoc f g h).symm
    · ext h
      exact (id_composePoints h).symm

/-- HTT Proposition 1.2.4.1, with the forward map fixed in each homotopy
equivalence of spaces and the six conditions in source order. -/
theorem morphismEquivalence_tfae (f : homSpace x y) :
    List.TFAE [
      IsIso (classOf f),
      ∃ g : homSpace y x, Joined (composePoints f g) (identityPoint x) ∧
        Joined (composePoints g f) (identityPoint y),
      ∀ z : C, ∃ e : ContinuousMap.HomotopyEquiv (homSpace z x) (homSpace z y),
        e.toFun = postcomposeHom f z,
      ∀ z : C, IsWeakHomotopyEquivalence (postcomposeHom f z),
      ∀ z : C, ∃ e : ContinuousMap.HomotopyEquiv (homSpace y z) (homSpace x z),
        e.toFun = precomposeHom f z,
      ∀ z : C, IsWeakHomotopyEquivalence (precomposeHom f z)] := by
  tfae_have 1 ↔ 2 := isIso_classOf_iff_exists_homotopyInverse f
  tfae_have 2 → 3
  | ⟨_, h₁, h₂⟩, z => ⟨postcomposeHomEquiv h₁ h₂ z, rfl⟩
  tfae_have 2 → 5
  | ⟨_, h₁, h₂⟩, z => ⟨precomposeHomEquiv h₁ h₂ z, rfl⟩
  tfae_have 3 → 4 := by
    intro h z
    obtain ⟨e, he⟩ := h z
    rw [← he]
    obtain ⟨H⟩ := e.left_inv
    obtain ⟨K⟩ := e.right_inv
    exact isWeakHomotopyEquivalence_of_homotopyInverse _ _ H K
  tfae_have 5 → 6 := by
    intro h z
    obtain ⟨e, he⟩ := h z
    rw [← he]
    obtain ⟨H⟩ := e.left_inv
    obtain ⟨K⟩ := e.right_inv
    exact isWeakHomotopyEquivalence_of_homotopyInverse _ _ H K
  tfae_have 4 → 1 := by
    intro h
    apply isIso_of_yoneda_map_bijective (classOf f)
    intro z
    change Function.Bijective (fun a : ZerothHomotopy (homSpace z x) ↦ a ≫ classOf f)
    have hmap : (fun a : ZerothHomotopy (homSpace z x) ↦ a ≫ classOf f) =
        zerothHomotopyMap (postcomposeHom f z) := by
      funext a
      induction a with | mk a => rfl
    rw [hmap]
    exact (h z).1
  tfae_have 6 → 1 := by
    intro h
    apply isIso_of_coyoneda_map_bijective (classOf f)
    intro z
    change Function.Bijective (fun a : ZerothHomotopy (homSpace y z) ↦ classOf f ≫ a)
    have hmap : (fun a : ZerothHomotopy (homSpace y z) ↦ classOf f ≫ a) =
        zerothHomotopyMap (precomposeHom f z) := by
      funext a
      induction a with | mk a => rfl
    rw [hmap]
    exact (h z).1
  tfae_finish

end

end HigherToposTheory.TopologicalCategory
