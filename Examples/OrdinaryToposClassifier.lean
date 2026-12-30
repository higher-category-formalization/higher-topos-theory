module

import HigherToposTheory.Chapter3.SquareZeroCofibrancyModel
import HigherToposTheory.Chapter6.OneToposClassifier
import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Examples for the last sentence of HTT Remark 6.4.1.8

The remark characterizes ordinary topoi by three conditions: presentability, universal colimits
and a subobject classifier.

1. A small locale, considered as a category, satisfies the first two conditions. If it has two
   different elements, it has no subobject classifier, and it is not a topos. So the condition on
   subobject classifiers cannot be omitted. An example is `{false < true}`.
2. The category of pointed sets satisfies the first and the third condition. Its initial object is
   not strict, so colimits are not universal, and it is not a topos. So the condition on universal
   colimits cannot be omitted.
3. The nerve of such a locale is not a `1`-topos.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet

universe u w

namespace HigherToposTheoryExamples.OrdinaryToposClassifier

noncomputable section

/-! ### Complete lattices are presentable -/

/-- In a small partially ordered set, a colimit over a sufficiently filtered category is attained
at some index. So every element is presentable. -/
private theorem isCardinalPresentable_of_hasCardinalLT {P : Type w} [PartialOrder P]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] (hP : HasCardinalLT P κ) (x : P) :
    IsCardinalPresentable x κ := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  have := isFiltered_of_isCardinalFiltered J κ
  have hS : HasCardinalLT (Set.range K.obj) κ := hP.of_injective _ Subtype.val_injective
  obtain ⟨j₀, ⟨φ⟩⟩ := IsCardinalFiltered.exists_max
    (fun s : Set.range K.obj ↦ s.2.choose) hS
  have hle : c.pt ≤ K.obj j₀ := leOfHom (hc.desc ⟨K.obj j₀,
    { app j := homOfLE ((Set.mem_range_self (f := K.obj) j).choose_spec.ge.trans
        (leOfHom (K.map (φ ⟨K.obj j, Set.mem_range_self j⟩))))
      naturality _ _ _ := Subsingleton.elim _ _ }⟩)
  exact ⟨Types.FilteredColimit.isColimitOf' _ _
    (fun f ↦ ⟨j₀, f ≫ homOfLE hle, Subsingleton.elim (α := x ⟶ c.pt) _ _⟩)
    (fun j f g _ ↦ ⟨j, 𝟙 j, congrArg _ (Subsingleton.elim (α := x ⟶ K.obj j) f g)⟩)⟩

/-- A small complete lattice is a presentable category. -/
theorem isLocallyPresentable_of_completeLattice (P : Type w) [CompleteLattice P] :
    IsLocallyPresentable.{w} P := by
  let κ : Cardinal.{w} := Order.succ (max Cardinal.aleph0 (Cardinal.mk P))
  have hκ : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_left _ _)⟩
  have hP : HasCardinalLT P κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).2 ((le_max_right _ _).trans_lt (Order.lt_succ _))
  refine ⟨κ, hκ, (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator P κ).2
    ⟨⊤, inferInstance, ?_, fun x _ ↦ isCardinalPresentable_of_hasCardinalLT hP x⟩⟩
  refine ObjectProperty.isStrongGenerator_iff.2 ⟨fun _ _ _ _ _ ↦ Subsingleton.elim _ _, ?_⟩
  intro X Y i _ h
  obtain ⟨r, hr⟩ := h Y trivial (𝟙 Y)
  exact ⟨r, Subsingleton.elim _ _, hr⟩

/-! ### Universal colimits in locales -/

/-- In a small locale, small colimits are universal, because `x ↦ x ⊓ t` has a right adjoint. -/
theorem hasUniversalOrdinarySmallColimits_of_frame (P : Type w) [Order.Frame P] :
    HasUniversalOrdinarySmallColimits.{w} P := by
  intro s t f
  refine ⟨inferInstance, ?_⟩
  let G : Over t ⥤ Over s :=
    { obj y := Over.mk (homOfLE inf_le_right : (t ⇨ y.left) ⊓ s ⟶ s)
      map g := Over.homMk (homOfLE (inf_le_inf_right _ (himp_le_himp_left (leOfHom g.left))))
        (Subsingleton.elim _ _)
      map_id _ := Over.OverMorphism.ext (Subsingleton.elim _ _)
      map_comp _ _ := Over.OverMorphism.ext (Subsingleton.elim _ _) }
  have adj : Over.pullback f ⊣ G := Adjunction.mkOfUnitCounit
    { unit :=
        { app x := Over.homMk (homOfLE (le_inf (le_himp_iff.2 (leOfHom (pullback.lift
            (homOfLE inf_le_left) (homOfLE inf_le_right) (Subsingleton.elim _ _))))
              (leOfHom x.hom))) (Subsingleton.elim _ _)
          naturality _ _ _ := Over.OverMorphism.ext (Subsingleton.elim _ _) }
      counit :=
        { app y := Over.homMk (homOfLE ((le_inf ((leOfHom (pullback.fst _ _)).trans inf_le_left)
            (leOfHom (pullback.snd _ _))).trans himp_inf_le)) (Subsingleton.elim _ _)
          naturality _ _ _ := Over.OverMorphism.ext (Subsingleton.elim _ _) }
      left_triangle := by
        ext x
        exact Subsingleton.elim _ _
      right_triangle := by
        ext x
        exact Subsingleton.elim _ _ }
  exact adj.leftAdjoint_preservesColimits

/-! ### No subobject classifier -/

/-- A partially ordered set with elements `a < b` has no subobject classifier. Otherwise the
category would be balanced, but `a ⟶ b` is a monomorphism and an epimorphism. -/
theorem not_hasSubobjectClassifier_of_lt {P : Type w} [PartialOrder P] {a b : P} (h : a < b) :
    ¬ HasSubobjectClassifier P := by
  intro hP
  let f : a ⟶ b := homOfLE h.le
  have : Mono f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have : Epi f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have : IsIso f := isIso_of_mono_of_epi f
  exact h.not_ge (leOfHom (inv f))

/-- **The third condition cannot be omitted.** A small locale with two different elements is a
presentable category with universal small colimits. It has no subobject classifier and is not a
topos. -/
theorem frame_not_isOrdinaryTopos (P : Type w) [Order.Frame P] [Nontrivial P] :
    IsLocallyPresentable.{w} P ∧ HasUniversalOrdinarySmallColimits.{w} P ∧
      ¬ HasSubobjectClassifier P ∧ ¬ IsOrdinaryTopos.{w} P := by
  have h := not_hasSubobjectClassifier_of_lt (bot_lt_top (α := P))
  exact ⟨isLocallyPresentable_of_completeLattice P, hasUniversalOrdinarySmallColimits_of_frame P,
    h, fun hP ↦ h hP.hasSubobjectClassifier⟩

/-- The locale `{false < true}`. -/
example : IsLocallyPresentable.{0} Bool ∧ HasUniversalOrdinarySmallColimits.{0} Bool ∧
    ¬ HasSubobjectClassifier Bool :=
  have h := frame_not_isOrdinaryTopos Bool
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- The nerve of `{false < true}` is not a `1`-topos, because there is no subobject classifier. -/
example : ¬ IsNTopos.{0, 1} 1 (nerve (AsSmall.{1} Bool)) := fun h ↦
  (frame_not_isOrdinaryTopos Bool).2.2.2 (isNTopos_one_nerve_asSmall_iff.{0, 0, 0, 1}.1 h)

/-! ### Pointed sets -/

/-- The one-point set as a pointed set. It is an initial and a terminal object. -/
private abbrev point : Under PUnit.{u + 1} := Under.mk (𝟙 PUnit.{u + 1})

private def isTerminalPoint : IsTerminal point.{u} :=
  IsTerminal.ofUniqueHom (fun X ↦ Under.homMk (↾fun _ ↦ PUnit.unit)) fun X f ↦ by
    ext x
    rfl

/-- Pointed sets have a subobject classifier: the set of truth values, with `True` as base point.
A pointed subset `U` of `X` corresponds to the function `x ↦ (x ∈ U)`. -/
instance : HasSubobjectClassifier (Under PUnit.{u + 1}) where
  exists_classifier := ⟨.mkOfTerminalΩ₀ point isTerminalPoint
    (Under.mk (↾fun _ ↦ ULift.up True : PUnit.{u + 1} ⟶ ULift.{u} Prop))
    (Under.homMk (↾fun _ ↦ ULift.up True))
    (fun {U X} m _ ↦ Under.homMk (↾fun x ↦ ULift.up (x ∈ Set.range m.right)) (by
      ext x
      have := ConcreteCategory.congr_hom (Under.w m) x
      simpa using ⟨_, this⟩))
    (fun {U X} m _ ↦ by
      have hm : Function.Injective m.right :=
        (mono_iff_injective _).1 (inferInstanceAs (Mono ((Under.forget _).map m)))
      refine IsPullback.of_map (Under.forget _) (by ext x; simp) ?_
      refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y h ↦ hm h.1, fun x y h ↦ ?_⟩
      · ext x
        simp
      · obtain ⟨u, hu⟩ := of_eq_true (congrArg ULift.down h)
        exact ⟨u, hu, rfl⟩)
    (fun {U X} m _ χ h ↦ by
      have h' := (Types.isPullback_iff _ _ _ _).1 (h.map (Under.forget _))
      ext x
      refine ULift.down_injective (propext ⟨fun hx ↦ ?_, ?_⟩)
      · obtain ⟨u, hu, -⟩ := h'.2.2 x PUnit.unit (ULift.down_injective (eq_true hx))
        exact ⟨u, hu⟩
      · rintro ⟨u, rfl⟩
        exact of_eq_true (congrArg ULift.down (ConcreteCategory.congr_hom h'.1 u)))⟩

/-- **The second condition cannot be omitted.** The category of pointed sets is presentable and
has a subobject classifier. Small colimits are not universal, because the initial object is not
strict. -/
theorem pointedSets_not_isOrdinaryTopos :
    IsLocallyPresentable.{u} (Under PUnit.{u + 1}) ∧ HasSubobjectClassifier (Under PUnit.{u + 1}) ∧
      ¬ HasUniversalOrdinarySmallColimits.{u} (Under PUnit.{u + 1}) ∧
      ¬ IsOrdinaryTopos.{u} (Under PUnit.{u + 1}) := by
  have hP : IsLocallyPresentable.{u} (Under PUnit.{u + 1}) :=
    SquareZeroCofibrancy.underLocallyPresentable _
  have h : ¬ HasUniversalOrdinarySmallColimits.{u} (Under PUnit.{u + 1}) := by
    intro hU
    have := hasStrictInitialObjects_of_universalColimits hU
    -- The map from the pointed set of truth values to the point is not injective.
    let Y : Under PUnit.{u + 1} := Under.mk (↾fun _ ↦ ULift.up True : _ ⟶ ULift.{u} Prop)
    let f : Y ⟶ point := Under.homMk (↾fun _ ↦ PUnit.unit)
    have : IsIso f := (Under.mkIdInitial (X := PUnit.{u + 1})).isIso_to f
    have hf := ((isIso_iff_bijective f.right).1 (inferInstanceAs
      (IsIso ((Under.forget _).map f)))).1
    exact true_ne_false (congrArg ULift.down (hf (a₁ := ULift.up True) (a₂ := ULift.up False) rfl))
  exact ⟨hP, inferInstance, h, fun hT ↦ h (isOrdinaryTopos_iff_hasSubobjectClassifier.1 hT).2.1⟩

end

end HigherToposTheoryExamples.OrdinaryToposClassifier
