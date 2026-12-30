module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsCoveringMonos
public import HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusExtension
public import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact
public import HigherToposTheory.Chapter7.PullbackSquareFibres

import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

/-!
# The plus construction inverts the higher sphere arrows of base-changing arrows

Let `i : U ⟶ j(c)` be a covering monomorphism and `s = sphereLiftArrow i (n + 1) : P ⟶ j(c)` one of
its higher sphere arrows. Suppose that `s` admits a *sphere base change*: a pullback square

```
Q ⟶ P
|    | s
U ⟶ j(c)
     i
```

whose left side `Q ⟶ U` is an equivalence (`SphereBaseChange i n`). Since the plus construction is
left exact (`isLeftExact_plus`), its image is again a pullback square, and `i†` is an equivalence
(`CoveringSievePlus.plusInvertsCoveringMonos`). So the top side `Q† ⟶ P†`, a pullback of `i†`, is an
equivalence, and then so is `s†` by two-out-of-three.

- `IsPullbackSquare.isIso_homMk_left_of_isIso_right`: the pullback of an equivalence is one.
- `SphereBaseChange i n` and `isIso_plus_map_sphereLiftArrow_of_sphereBaseChange`.
- `plusInvertsHigherSpheres_of_sphereBaseChange` and the corresponding form of HTT Proposition
  6.2.2.7, `isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_sphereBaseChange`.

For a monomorphism `i` the square exists by universality of colimits in `P(C)`: the pullback of the
fold map `s` along `i` is the colimit of a diagram constant at `U ×_{j(c)} U ≃ U`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk

section Generic

variable {X : SSet.{v}} [X.Quasicategory]

/-- **The pullback of an equivalence is an equivalence.** In a pullback square with sides
`xa : x ⟶ a`, `xb : x ⟶ b`, `ac : a ⟶ c` and `bc : b ⟶ c`, if `bc` is an equivalence then so is
its pullback `xa`. -/
theorem IsPullbackSquare.isIso_homMk_left_of_isIso_right {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X}
    (hs : IsPullbackSquare s) {x a b c : X _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc)
    (hbc : IsIso (homMk bc)) : IsIso (homMk xa) := by
  obtain ⟨s₂, h₂⟩ := SliceClassification.exists_square_of_comp_eq bc bc (Edge.id c) (Edge.id c)
    rfl
  obtain ⟨t, ht⟩ := SliceClassification.exists_square_of_comp_eq ac (Edge.id a) (Edge.id c) ac
    (by rw [HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.comp_id,
      Category.id_comp])
  have ht' : IsPullbackSquare t := ht.isPullbackSquare_of_isIso
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have h₃ := ht.swap
  have hs₃ : IsPullbackSquare ((β_ _ _).hom ≫ t) := (isPullbackSquare_swap t).2 ht'
  have key := IsPullbackSquare.isIso_homMk_iff hs hs₃ h h₂ h₃ hbc
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
    (by rw [HomotopyCategory.homMk_id, Category.comp_id])
  exact key.2 (by rw [HomotopyCategory.homMk_id]; infer_instance)

omit [X.Quasicategory] in
/-- The image of a square with prescribed sides under a simplicial map. -/
theorem IsSquareWithSides.map {Y : SSet.{v}} {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X}
    {x a b c : X _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (F : X ⟶ Y) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  have key {a b : X _⦋0⦌} {f : Edge a b} {g : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]}
      (h : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map F).edge = g ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  exact ⟨key h.left, key h.top, key h.bottom, key h.right⟩

private theorem isIso_of_arrow_mk_eq {D : Type*} [Category D] {a b a' b' : D} {f : a ⟶ b}
    {g : a' ⟶ b'} (h : Arrow.mk f = Arrow.mk g) [IsIso g] : IsIso f := by
  obtain ⟨h₁, h₂, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  subst e
  infer_instance

private theorem arrow_mk_map_eq {D E : Type*} [Category D] [Category E] (G : D ⥤ E)
    {a b a' b' : D} {f : a ⟶ b} {g : a' ⟶ b'} (h : Arrow.mk f = Arrow.mk g) :
    Arrow.mk (G.map f) = Arrow.mk (G.map g) := by
  obtain ⟨h₁, h₂, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  rw [e]

end Generic

variable {C : SSet.{u}} [C.Quasicategory]

/-- **Sphere base change.** The higher sphere arrow `s = sphereLiftArrow i (n + 1)` of an arrow
`i : U ⟶ Y` of `P(C)` is, up to homotopy, the right side of a pullback square whose bottom side is
`i` up to homotopy and whose left side `Q ⟶ U` is an equivalence. -/
@[expose] def SphereBaseChange (i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) (n : ℕ) : Prop :=
  ∃ (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ presheaves C) (x : (presheaves C) _⦋0⦌)
    (xa : Edge x (edgeSource i)) (xb : Edge x (edgeSource (sphereLiftArrow i (n + 1))))
    (ac : Edge (edgeSource i) (edgeTarget (sphereLiftArrow i (n + 1))))
    (bc : Edge (edgeSource (sphereLiftArrow i (n + 1))) (edgeTarget (sphereLiftArrow i (n + 1)))),
    Arrow.mk (ho ac) = Arrow.mk (ho (coveringEdge i)) ∧
      ho bc = ho (coveringEdge (sphereLiftArrow i (n + 1))) ∧ IsPullbackSquare s ∧
      IsSquareWithSides s xa xb ac bc ∧ IsIso (ho xa)

variable (J : InfinityGrothendieckTopology C)

/-- **The plus construction inverts a higher sphere arrow with a base change.** If
`s = sphereLiftArrow i (n + 1)` is the right side of a pullback square over the covering
monomorphism `i` whose left side is an equivalence, then `s†` is an equivalence. -/
theorem isIso_plus_map_sphereLiftArrow_of_sphereBaseChange
    {i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C} (hi : i ∈ coveringMonos J) {n : ℕ}
    (h : SphereBaseChange i n) :
    IsIso (ho ((coveringEdge (sphereLiftArrow i (n + 1))).map (CoveringSievePlus.plus J))) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨s, x, xa, xb, ac, bc, hac, hbc, hs, hsq, hxa⟩ := h
  let F := CoveringSievePlus.plus J
  have hs' : IsPullbackSquare (s ≫ F) := (isLeftExact_plus J).isPullbackSquare_comp s hs
  have hsq' := hsq.map F
  have hac' : IsIso (ho (ac.map F)) := by
    have e := arrow_mk_map_eq (mapHomotopyCategory F) hac
    have hi' : IsIso ((mapHomotopyCategory F).map (ho (coveringEdge i))) := by
      rw [mapHomotopyCategory_map_homMk]
      exact CoveringSievePlus.plusInvertsCoveringMonos J i hi
    have := isIso_of_arrow_mk_eq e
    rwa [mapHomotopyCategory_map_homMk] at this
  have hxb' : IsIso (ho (xb.map F)) :=
    ((isPullbackSquare_swap (s ≫ F)).2 hs').isIso_homMk_left_of_isIso_right hsq'.swap hac'
  have hxa' : IsIso (ho (xa.map F)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso _ _
  have hcomm := hsq'.homMk_comp_eq
  have : IsIso (ho (xb.map F) ≫ ho (bc.map F)) := by
    rw [← hcomm]
    infer_instance
  have hbc' : IsIso (ho (bc.map F)) := IsIso.of_isIso_comp_left (ho (xb.map F)) _
  rw [← mapHomotopyCategory_map_homMk, ← hbc, mapHomotopyCategory_map_homMk]
  exact hbc'

/-- **The plus construction inverts the higher sphere arrows**, if they admit base changes. -/
theorem plusInvertsHigherSpheres_of_sphereBaseChange
    (h : ∀ i ∈ coveringMonos J, ∀ n : ℕ, SphereBaseChange i n) : PlusInvertsHigherSpheres J :=
  fun i hi n ↦ isIso_plus_map_sphereLiftArrow_of_sphereBaseChange J hi (h i hi n)

/-- **HTT Proposition 6.2.2.7 from sphere base changes.** If the higher sphere arrows of every
covering monomorphism admit base changes, then `Shv(C) ⊆ P(C)` is a topological localization and
`Shv(C)` is an ∞-topos. -/
theorem isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_sphereBaseChange
    (h : ∀ i ∈ coveringMonos J, ∀ n : ℕ, SphereBaseChange i n) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusInvertsHigherSpheres
    (plusInvertsHigherSpheres_of_sphereBaseChange J h)

end

end HigherToposTheory
