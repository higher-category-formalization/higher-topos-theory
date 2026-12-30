module

public import HigherToposTheory.Chapter5.SiftedSimplexCategory
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
public import Mathlib.CategoryTheory.Limits.Sifted
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter5.FilteredContractible
import LeanFormalizations.Quasicategories.KanReplacement
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Sifted categories and sifted nerves

[HTT Warning 5.5.8.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=524), April 2017, printed
p. 506. A small category `C` is sifted in the sense of ordinary category theory
(`CategoryTheory.IsSifted`) if it is nonempty and its diagonal functor is final, that is, if the
comma categories of the diagonal are connected. The nerve of `C` is sifted in the sense of HTT
Definition 5.5.8.1 (`HigherToposTheory.IsSifted`) if these comma categories have weakly contractible
nerves.

* `isSifted_of_isSifted_nerve`: if `N(C)` is sifted, then `C` is sifted.
* `isSifted_walkingReflexivePair` and `not_isSifted_nerve_walkingReflexivePair`: the converse is
  false for the category which indexes reflexive pairs.

## Functors to groupoids

A category with weakly contractible nerve is connected
(`isConnected_of_isWeaklyContractible_nerve`). More generally each functor `F` from it to a groupoid
is isomorphic to a constant functor (`exists_iso_const_of_isWeaklyContractible_nerve`): the nerve of
a groupoid is a Kan complex, so `N(F)` is homotopic to a constant map, and homotopies between nerves
of functors are natural transformations.

## The counterexample

HTT gives no example. The category of reflexive pairs has objects `one` and `zero`, two maps
`left, right : one ⟶ zero` and a common section. It is the opposite of the full subcategory of `Δ`
on `[0]` and `[1]`. The comma category of the diagonal under `(one, one)` is the category of
simplices of dimension at most one of the square `Δ¹ × Δ¹`. It is connected, but the loop formed by
the diagonal and two sides of the square is not contractible. To see this, we use the functor to the
group `ℤ/2` which counts the passages through the end `right` of the diagonal.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A map from a weakly contractible simplicial set to a Kan complex is homotopic to a constant
map. -/
theorem IsWeaklyContractible.exists_homotopy_const {X K : SSet.{u}} [K.KanComplex]
    (hX : IsWeaklyContractible X) (f : X ⟶ K) :
    ∃ k : (Δ[0] : SSet.{u}) ⟶ K,
      Nonempty (SSet.Homotopy (stdSimplex.isTerminalObj₀.from X ≫ k) f) := by
  let R := kanReplacement.obj X
  have : R.KanComplex := kanComplex_kanReplacement X
  let i : X ⟶ R := kanReplacementUnit.app X
  have hi : anodyneExtensions i := anodyneExtensions_kanReplacementUnit X
  have hR : IsWeaklyContractible R :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions hi)).1 hX
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  obtain ⟨g, hg⟩ : ∃ g : R ⟶ K, i ≫ g = f := by
    have : HasLiftingProperty i (terminal.from K) :=
      hi _ ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)
    exact ⟨(CommSq.mk (terminal.hom_ext _ _) : CommSq f i (terminal.from K) (terminal.from R)).lift,
      CommSq.fac_left _⟩
  obtain ⟨t, ⟨h⟩, -⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map R).1 hR)
  obtain ⟨h₁⟩ := KanHomotopyCategory.homotopy_postcomp h g
  have h₂ := KanHomotopyCategory.homotopy_precomp i h₁
  refine ⟨t ≫ g, ?_⟩
  have e : i ≫ (stdSimplex.isTerminalObj₀.from R ≫ t) ≫ g =
      stdSimplex.isTerminalObj₀.from X ≫ t ≫ g := by
    rw [Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (i ≫ stdSimplex.isTerminalObj₀.from R) (stdSimplex.isTerminalObj₀.from X)]
  rwa [Category.id_comp, hg, e] at h₂

/-- The nerve of a groupoid is a Kan complex. -/
theorem kanComplex_nerve_of_isGroupoid (D : Type u) [SmallCategory D] [IsGroupoid D] :
    (nerve D).KanComplex := by
  refine (kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, ⟨fun f ↦ ?_⟩⟩
  let e : (nerve D).HomotopyCategory ≌ D :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of D))
  have : IsIso (e.functor.map f) := IsGroupoid.all_isIso _
  exact isIso_of_reflects_iso f e.functor

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- A simplicial homotopy between the nerves of two functors comes from a natural
transformation. -/
theorem nonempty_natTrans_of_homotopy_nerveMap {F G : C ⥤ D}
    (H : SSet.Homotopy (nerveMap F) (nerveMap G)) : Nonempty (F ⟶ G) := by
  let c : nerve C ⊗ Δ[1] ⟶ nerve (C × ULift.{u} (Fin 2)) :=
    (nerve C ◁ (stdSimplex.isoNerve.{u} 1).hom) ≫ nerveProdComparison C _
  have h : IsIso (nerve C ◁ (stdSimplex.isoNerve.{u} 1).hom) := inferInstance
  have h' : IsIso (nerveProdComparison C (ULift.{u} (Fin (1 + 1)))) :=
    isIso_nerveProdComparison _ _
  have : IsIso c := @IsIso.comp_isIso _ _ _ _ _ _ _ h h'
  let Q : nerve (C × ULift.{u} (Fin 2)) ⟶ nerve D := inv c ≫ H.h
  let P : C × ULift.{u} (Fin 2) ⥤ D := (nerveFunctor.preimage
    (X := Cat.of (C × ULift.{u} (Fin 2))) (Y := Cat.of D) Q).toFunctor
  have hP : c ≫ nerveMap P = H.h := by
    have : nerveMap P = Q :=
      nerveFunctor.map_preimage (X := Cat.of (C × ULift.{u} (Fin 2))) (Y := Cat.of D) Q
    rw [this, IsIso.hom_inv_id_assoc]
  have hinj {A B : C ⥤ D} (h : nerveMap A = nerveMap B) : A = B :=
    congrArg Cat.Hom.toFunctor (nerveFunctor.map_injective (X := Cat.of C) (Y := Cat.of D)
      (a₁ := A.toCatHom) (a₂ := B.toCatHom) h)
  have h₀ : (𝟭 C).prod' ((Functor.const C).obj (ULift.up 0)) ⋙ P = F := hinj (by
    refine (nerveFunctor.map_comp (X := Cat.of C) (Y := Cat.of _) (Z := Cat.of D)
      (Functor.toCatHom _) P.toCatHom).trans ?_
    refine (congrArg (· ≫ nerveMap P) ι₀_cylinderComparison.symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hP).trans H.h₀))
  have h₁ : (𝟭 C).prod' ((Functor.const C).obj (ULift.up 1)) ⋙ P = G := hinj (by
    refine (nerveFunctor.map_comp (X := Cat.of C) (Y := Cat.of _) (Z := Cat.of D)
      (Functor.toCatHom _) P.toCatHom).trans ?_
    refine (congrArg (· ≫ nerveMap P) ι₁_cylinderComparison.symm).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hP).trans H.h₁))
  let s : (ULift.up 0 : ULift.{u} (Fin 2)) ⟶ ULift.up 1 := homOfLE (Fin.zero_le _)
  rw [← h₀, ← h₁]
  exact ⟨Functor.whiskerRight (NatTrans.prod' (𝟙 _) ((Functor.const C).map s)) P⟩

/-- A functor from a category with weakly contractible nerve to a groupoid is isomorphic to a
constant functor. -/
theorem exists_iso_const_of_isWeaklyContractible_nerve [IsGroupoid D]
    (hC : IsWeaklyContractible (nerve C)) (F : C ⥤ D) :
    ∃ d : D, Nonempty ((Functor.const C).obj d ≅ F) := by
  have := kanComplex_nerve_of_isGroupoid D
  obtain ⟨k, ⟨H⟩⟩ := hC.exists_homotopy_const (nerveMap F)
  let e : (Δ[0] : SSet.{u}) ≅ nerve (ULift.{u} (Fin 1)) := stdSimplex.isoNerve.{u} 0
  let K : ULift.{u} (Fin 1) ⥤ D := (nerveFunctor.preimage
    (X := Cat.of (ULift.{u} (Fin 1))) (Y := Cat.of D) (e.inv ≫ k)).toFunctor
  have hK : nerveMap K = e.inv ≫ k :=
    nerveFunctor.map_preimage (X := Cat.of (ULift.{u} (Fin 1))) (Y := Cat.of D) _
  have hk : stdSimplex.isTerminalObj₀.from (nerve C) ≫ k =
      nerveMap ((Functor.const C).obj (ULift.up 0) ⋙ K) := by
    refine Eq.trans ?_ (nerveFunctor.map_comp (X := Cat.of C) (Y := Cat.of (ULift.{u} (Fin 1)))
      (Z := Cat.of D) (Functor.toCatHom _) K.toCatHom).symm
    refine Eq.trans ?_ (congrArg (nerveMap ((Functor.const C).obj (ULift.up 0)) ≫ ·) hK.symm)
    rw [← Category.assoc]
    exact congrArg (· ≫ k) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨α⟩ := nonempty_natTrans_of_homotopy_nerveMap (hk ▸ H)
  have : ∀ X, IsIso (α.app X) := fun X ↦ IsGroupoid.all_isIso _
  exact ⟨K.obj (ULift.up 0), ⟨(Functor.constComp C _ K).symm ≪≫
    NatIso.ofComponents (fun X ↦ asIso (α.app X)) fun f ↦ α.naturality f⟩⟩

/-- A category with weakly contractible nerve is connected. -/
theorem isConnected_of_isWeaklyContractible_nerve (hC : IsWeaklyContractible (nerve C)) :
    IsConnected C := by
  have hne : Nonempty C := nerveEquiv.nonempty_congr.1 hC.nonempty
  have : IsPreconnected C := ⟨fun {J} F j ↦ by
    obtain ⟨d, ⟨e⟩⟩ := exists_iso_const_of_isWeaklyContractible_nerve hC F
    exact ⟨e.symm ≪≫ (Functor.const C).mapIso (e.app j)⟩⟩
  exact { }

/-- **HTT Warning 5.5.8.2.** A small category whose nerve is sifted is sifted in the sense of
ordinary category theory. -/
theorem isSifted_of_isSifted_nerve (h : IsSifted (nerve C)) : CategoryTheory.IsSifted C := by
  obtain ⟨hne, hd⟩ := (isSifted_nerve_iff C).1 h
  have : CategoryTheory.IsSiftedOrEmpty C :=
    ⟨fun d ↦ isConnected_of_isWeaklyContractible_nerve (hd d)⟩
  exact { }

namespace ReflexivePair

open WalkingReflexivePair WalkingReflexivePair.Hom

/-- The value `1` on the diagonal edge of the square, and `0` on all other simplices. -/
private def weight (k : WalkingReflexivePair) (f g : one ⟶ k) : ZMod 2 :=
  match k, f, g with
  | _, .id _, .id _ => 1
  | _, _, _ => 0

/-- The label of a map out of an edge of weight `a`: it is `a` for the maps through `right`. -/
private def label (k l : WalkingReflexivePair) (φ : k ⟶ l) (a : ZMod 2) : ZMod 2 :=
  match k, l, φ with
  | _, _, .right => a
  | _, _, .rightCompReflexion => a
  | _, _, _ => 0

private theorem label_comp {k l m : WalkingReflexivePair} (φ : Hom k l) (ψ : Hom l m)
    (f g : Hom one k) : label k m (φ.comp ψ) (weight k f g) =
      label k l φ (weight k f g) + label l m ψ (weight l (f.comp φ) (g.comp φ)) := by
  cases φ <;> cases ψ <;> cases f <;> cases g <;> rfl

/-- The comma category of the diagonal under the pair `(one, one)`. -/
private abbrev Square :=
  StructuredArrow ((one, one) : WalkingReflexivePair × WalkingReflexivePair)
    (Functor.diag WalkingReflexivePair)

private def object {k : WalkingReflexivePair} (f g : one ⟶ k) : Square :=
  StructuredArrow.mk (Y := k) (⟨f, g⟩ : ((one, one) : _ × _) ⟶ (k, k))

/-- The functor to the group `ℤ/2` given by the labels. -/
private def monodromy : Square ⥤ SingleObj (Multiplicative (ZMod 2)) where
  obj _ := SingleObj.star _
  map {X Y} φ := Multiplicative.ofAdd (label _ _ φ.right (weight _ X.hom.1 X.hom.2))
  map_id X := by
    obtain ⟨⟨⟨⟩⟩, k, f⟩ := X
    cases k <;> rfl
  map_comp {X Y Z} φ ψ := by
    have h : Y.hom = X.hom ≫ (Functor.diag _).map φ.right := (StructuredArrow.w φ).symm
    rw [StructuredArrow.comp_right, h]
    refine (congrArg Multiplicative.ofAdd (label_comp φ.right ψ.right X.hom.1 X.hom.2)).trans ?_
    exact congrArg Multiplicative.ofAdd (add_comm _ _)

/-- If the labels came from a function on objects, then going around the triangle formed by the
diagonal and two sides of the square would give `1 = 0`. -/
private theorem not_isWeaklyContractible_nerve_square : ¬ IsWeaklyContractible (nerve Square) := by
  intro h
  obtain ⟨d, ⟨e⟩⟩ := exists_iso_const_of_isWeaklyContractible_nerve h monodromy
  let α (X : Square) : ZMod 2 := Multiplicative.toAdd (e.hom.app X : Multiplicative (ZMod 2))
  have hα {k l : WalkingReflexivePair} (f g : one ⟶ k) (φ : k ⟶ l) :
      α (object (f ≫ φ) (g ≫ φ)) = label k l φ (weight k f g) + α (object f g) := by
    have := e.hom.naturality (X := object f g) (Y := object (f ≫ φ) (g ≫ φ))
      (StructuredArrow.homMk φ rfl)
    exact (Category.id_comp (e.hom.app (object (f ≫ φ) (g ≫ φ)))).symm.trans this
  have h₁ : α (object left left) = α (object (𝟙 one) (𝟙 one)) :=
    (hα (𝟙 one) (𝟙 one) left).trans (zero_add _)
  have h₂ : α (object right right) = 1 + α (object (𝟙 one) (𝟙 one)) := hα (𝟙 one) (𝟙 one) right
  have h₃ : α (object left left) = α (object leftCompReflexion (𝟙 one)) :=
    (hα leftCompReflexion (𝟙 one) left).trans (zero_add _)
  have h₄ : α (object left right) = α (object leftCompReflexion (𝟙 one)) :=
    (hα leftCompReflexion (𝟙 one) right).trans (zero_add _)
  have h₅ : α (object left right) = α (object (𝟙 one) rightCompReflexion) :=
    (hα (𝟙 one) rightCompReflexion left).trans (zero_add _)
  have h₆ : α (object right right) = α (object (𝟙 one) rightCompReflexion) :=
    (hα (𝟙 one) rightCompReflexion right).trans (zero_add _)
  have : (1 : ZMod 2) + α (object (𝟙 one) (𝟙 one)) = 0 + α (object (𝟙 one) (𝟙 one)) := by
    rw [← h₂, h₆, ← h₅, h₄, ← h₃, h₁, zero_add]
  exact absurd (add_right_cancel this) (by decide)

private abbrev vertex {a b : WalkingReflexivePair} (f : a ⟶ zero) (g : b ⟶ zero) :
    StructuredArrow (a, b) (Functor.diag WalkingReflexivePair) :=
  StructuredArrow.mk (Y := zero) (⟨f, g⟩ : (a, b) ⟶ (zero, zero))

/-- The two ends of an edge are joined. -/
private theorem zigzag_edge {a b : WalkingReflexivePair} (f : a ⟶ one) (g : b ⟶ one) :
    Zigzag (vertex (f ≫ left) (g ≫ left)) (vertex (f ≫ right) (g ≫ right)) :=
  let X : StructuredArrow (a, b) (Functor.diag WalkingReflexivePair) :=
    StructuredArrow.mk (Y := one) (⟨f, g⟩ : (a, b) ⟶ (one, one))
  have l : X ⟶ vertex (f ≫ left) (g ≫ left) := StructuredArrow.homMk (left : one ⟶ zero) rfl
  have r : X ⟶ vertex (f ≫ right) (g ≫ right) := StructuredArrow.homMk (right : one ⟶ zero) rfl
  (Zigzag.of_inv l).trans (Zigzag.of_hom r)

/-- Any two maps to `zero` from the same object are equal, or they are the two ends of an edge. -/
private theorem eq_or_ends {b : WalkingReflexivePair} (g g' : b ⟶ zero) : g = g' ∨
    ∃ s : b ⟶ one, (g = s ≫ left ∧ g' = s ≫ right) ∨ (g' = s ≫ left ∧ g = s ≫ right) := by
  rcases g with _ | _ <;> rcases g' with _ | _
  all_goals first
    | exact .inl rfl
    | exact .inr ⟨𝟙 one, .inl ⟨rfl, rfl⟩⟩
    | exact .inr ⟨𝟙 one, .inr ⟨rfl, rfl⟩⟩

private theorem eq_reflexion_comp {a : WalkingReflexivePair} (f : a ⟶ zero) :
    f = (f ≫ reflexion) ≫ left ∧ f = (f ≫ reflexion) ≫ right := by
  simp

private theorem zigzag_vertex_right {a b : WalkingReflexivePair} (f : a ⟶ zero) (g g' : b ⟶ zero) :
    Zigzag (vertex f g) (vertex f g') := by
  obtain rfl | ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := eq_or_ends g g'
  · exact .refl _
  · have h := zigzag_edge (f ≫ reflexion) s
    rwa [← (eq_reflexion_comp f).1, ← (eq_reflexion_comp f).2] at h
  · have h := zigzag_edge (f ≫ reflexion) s
    rw [← (eq_reflexion_comp f).1, ← (eq_reflexion_comp f).2] at h
    exact h.symm

private theorem zigzag_vertex_left {a b : WalkingReflexivePair} (f f' : a ⟶ zero) (g : b ⟶ zero) :
    Zigzag (vertex f g) (vertex f' g) := by
  obtain rfl | ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := eq_or_ends f f'
  · exact .refl _
  · have h := zigzag_edge s (g ≫ reflexion)
    rwa [← (eq_reflexion_comp g).1, ← (eq_reflexion_comp g).2] at h
  · have h := zigzag_edge s (g ≫ reflexion)
    rw [← (eq_reflexion_comp g).1, ← (eq_reflexion_comp g).2] at h
    exact h.symm

private theorem exists_zigzag_vertex {a b : WalkingReflexivePair}
    (X : StructuredArrow (a, b) (Functor.diag WalkingReflexivePair)) :
    ∃ f g, Zigzag X (vertex f g) := by
  obtain ⟨⟨⟨⟩⟩, k, f, g⟩ := X
  cases k with
  | zero => exact ⟨f, g, .refl _⟩
  | one => exact ⟨f ≫ left, g ≫ left, .of_hom (StructuredArrow.homMk left rfl)⟩

private def toZero (a : WalkingReflexivePair) : a ⟶ zero :=
  match a with
  | .zero => 𝟙 _
  | .one => left

end ReflexivePair

open ReflexivePair in
/-- The category indexing reflexive pairs is sifted in the sense of ordinary category theory. -/
theorem isSifted_walkingReflexivePair : CategoryTheory.IsSifted WalkingReflexivePair :=
  have : CategoryTheory.IsSiftedOrEmpty WalkingReflexivePair := ⟨fun ⟨a, b⟩ ↦
    have : Nonempty (StructuredArrow (a, b) (Functor.diag WalkingReflexivePair)) :=
      ⟨vertex (toZero a) (toZero b)⟩
    zigzag_isConnected fun X Y ↦ by
      obtain ⟨f, g, h⟩ := exists_zigzag_vertex X
      obtain ⟨f', g', h'⟩ := exists_zigzag_vertex Y
      exact h.trans ((zigzag_vertex_left f f' g).trans
        ((zigzag_vertex_right f' g g').trans h'.symm))⟩
  { }

open ReflexivePair in
/-- **HTT Warning 5.5.8.2, failure of the converse.** The nerve of the category indexing reflexive
pairs is not sifted, although the category is sifted by `isSifted_walkingReflexivePair`. -/
theorem not_isSifted_nerve_walkingReflexivePair : ¬ IsSifted (nerve WalkingReflexivePair) :=
  fun h ↦ not_isWeaklyContractible_nerve_square (((isSifted_nerve_iff _).1 h).2
    (.one, .one))

end

end HigherToposTheory
