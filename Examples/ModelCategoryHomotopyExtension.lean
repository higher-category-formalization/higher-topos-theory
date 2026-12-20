module

import HigherToposTheory.Chapter1.HomotopyPushout
import HigherToposTheory.Chapter1.ModelCategoryHomotopyExtension
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
Use the model structure on sets with injections as cofibrations, surjections as
fibrations, and all functions as weak equivalences. The identity of `Bool`
restricts to the vertex `false` along the chosen inclusion. The extension must
have value `true` there and still represent the identity in the localization.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory

private local instance : CategoryWithCofibrations (Type 0) := ⟨monomorphisms _⟩
private local instance : CategoryWithFibrations (Type 0) := ⟨epimorphisms _⟩
private local instance : CategoryWithWeakEquivalences (Type 0) := ⟨⊤⟩

private theorem types_lift {A B X Y : Type} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : monomorphisms _ i) (hp : epimorphisms _ p) : HasLiftingProperty i p := by
  classical
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hinj := (mono_iff_injective i).mp hi
  have hsurj := (epi_iff_surjective p).mp hp
  let lift (b : B) := if h : ∃ a, i a = b then f h.choose
    else Function.surjInv hsurj (g b)
  refine CommSq.HasLift.mk' ⟨TypeCat.ofHom lift, ?_, ?_⟩
  · ext a
    have ha : ∃ a', i a' = i a := ⟨a, rfl⟩
    change lift (i a) = f a
    dsimp only [lift]
    rw [dite_eq_left ha, hinj ha.choose_spec]
  · ext b
    change p (lift b) = g b
    dsimp only [lift]
    by_cases hb : ∃ a, i a = b
    · rw [dite_eq_left hb]
      exact (ConcreteCategory.congr_hom sq.w hb.choose).trans (congrArg g hb.choose_spec)
    · rw [dite_eq_right hb, Function.rightInverse_surjInv hsurj]

private local instance : (monomorphisms (Type 0)).HasFactorization (epimorphisms _) where
  nonempty_mapFactorizationData {A B} f := ⟨{
    Z := A ⊕ B
    i := TypeCat.ofHom Sum.inl
    p := TypeCat.ofHom (Sum.elim f id)
    fac := rfl
    hi := (mono_iff_injective _).mpr Sum.inl_injective
    hp := (epi_iff_surjective _).mpr fun b ↦ ⟨Sum.inr b, rfl⟩ }⟩

private local instance : ModelCategory (Type 0) := by
  letI : (weakEquivalences (Type 0)).HasTwoOutOfThreeProperty :=
    inferInstanceAs (⊤ : MorphismProperty (Type 0)).HasTwoOutOfThreeProperty
  have wfs := IsWeakFactorizationSystem.mk' (monomorphisms (Type 0)) (epimorphisms _) types_lift
  letI : (cofibrations (Type 0)).IsWeakFactorizationSystem (trivialFibrations _) := by
    change IsWeakFactorizationSystem (monomorphisms _) (epimorphisms _ ⊓ ⊤)
    rw [inf_top_eq]
    exact wfs
  letI : (trivialCofibrations (Type 0)).IsWeakFactorizationSystem (fibrations _) := by
    change IsWeakFactorizationSystem (monomorphisms _ ⊓ ⊤) (epimorphisms _)
    rw [inf_top_eq]
    exact wfs
  exact ModelCategory.mk' (Type 0)

private local instance (A : Type) : IsCofibrant A := by
  refine (isCofibrant_iff A).2 ⟨?_⟩
  change Mono (initial.to A)
  apply (mono_iff_injective _).mpr
  have := (Types.initial_iff_empty _).mp ⟨initialIsInitial (C := Type 0)⟩
  intro a
  exact isEmptyElim a

private local instance : IsFibrant (Bool : Type) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  change Epi (terminal.from Bool)
  let terminalUnique := (Types.isTerminalEquivUnique _).toFun
    (terminalIsTerminal (C := Type 0))
  exact (epi_iff_surjective _).mpr fun _ ↦ ⟨false, Subsingleton.elim _ _⟩

example :
    let i : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
    let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
    let L := (weakEquivalences (Type 0)).Q
    ∃ e : Bool ⟶ Bool, i ≫ e = f ∧ L.map e = L.map (𝟙 Bool) ∧ e ≠ 𝟙 Bool := by
  dsimp only
  let i : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ false)
  let f : (PUnit : Type) ⟶ Bool := TypeCat.ofHom (fun _ ↦ true)
  let L := (weakEquivalences (Type 0)).Q
  let p : Bool ⟶ (PUnit : Type) := TypeCat.ofHom (fun _ ↦ PUnit.unit)
  have : L.IsLocalization (weakEquivalences (Type 0)) := by
    dsimp only [L]
    infer_instance
  have : Cofibration i := ⟨(mono_iff_injective i).mpr fun {_ _} _ ↦ Subsingleton.elim _ _⟩
  have : IsIso (L.map p) := Localization.inverts L (weakEquivalences _) p trivial
  have hh : L.map i ≫ L.map (𝟙 Bool) = L.map f := by
    rw [L.map_id, Category.comp_id, ← cancel_mono (L.map p), ← L.map_comp, ← L.map_comp]
    rfl
  obtain ⟨e, he, hL⟩ := exists_strict_extension_of_localization L i f (L.map (𝟙 Bool)) hh
  refine ⟨e, he, hL, ?_⟩
  rintro rfl
  have h := ConcreteCategory.congr_hom he PUnit.unit
  change false = true at h
  contradiction

/-!
For HTT Proposition A.2.4.4, push out the fold `Bool → PUnit` along the inclusion
`Bool → Bool ⊕ PUnit`. The pushout identifies the two points of the left summand
and keeps the extra point. Resolving the fold by `𝟙 Bool` keeps all three points
in the resolved pushout, so the comparison identifies two distinct points.
-/

section HomotopyPushout

private def fold : Bool ⟶ (PUnit : Type) := TypeCat.ofHom fun _ ↦ PUnit.unit
private def inclusion : Bool ⟶ Bool ⊕ PUnit := TypeCat.ofHom Sum.inl
private def point : (PUnit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ false
private def collapse : Bool ⊕ PUnit ⟶ Bool :=
  TypeCat.ofHom (Sum.elim (fun _ ↦ false) (fun _ ↦ true))

private theorem foldPushout : IsPushout fold inclusion point collapse := by
  refine IsPushout.of_isColimit <| PushoutCocone.IsColimit.mk (inl := point) (inr := collapse) rfl
    (fun s ↦ TypeCat.ofHom fun b ↦ if b then s.inr (Sum.inr PUnit.unit) else s.inl PUnit.unit)
    ?_ ?_ ?_
  · intro s
    ext ⟨⟩
    rfl
  · intro s
    ext x
    cases x with
    | inl b => exact ConcreteCategory.congr_hom s.condition b
    | inr x => cases x; rfl
  · intro s m hl hr
    ext b
    cases b with
    | false => exact ConcreteCategory.congr_hom hl PUnit.unit
    | true => exact ConcreteCategory.congr_hom hr (show Bool ⊕ PUnit from Sum.inr PUnit.unit)

example :
    ∃ (sq : IsPushout fold inclusion point collapse) (R : CofibrantSpanResolution fold inclusion),
      ¬ Cofibration fold ∧ WeakEquivalence (R.comparison sq.toCommSq) ∧
        ¬ IsIso (R.comparison sq.toCommSq) := by
  have : Cofibration inclusion := ⟨(mono_iff_injective _).2 Sum.inl_injective⟩
  let R : CofibrantSpanResolution fold inclusion :=
    { apex := Bool
      left := Bool
      right := Bool ⊕ PUnit
      i := 𝟙 Bool
      j := inclusion
      π := 𝟙 Bool
      π₀ := fold
      π₁ := 𝟙 _
      i_π₀ := by simp
      j_π₁ := by simp
      cofibrant_apex := inferInstance
      cofibration_i := inferInstance
      cofibration_j := inferInstance
      weakEquivalence_π := inferInstance
      weakEquivalence_π₀ := ⟨trivial⟩
      weakEquivalence_π₁ := inferInstance }
  have h := isHomotopyPushout_of_isPushout foldPushout (Or.inl ⟨inferInstance, inferInstance⟩)
  refine ⟨foldPushout, R, ?_, (isHomotopyPushout_iff _ R).1 h, ?_⟩
  · intro hf
    exact Bool.false_ne_true ((mono_iff_injective fold).1 hf.mem rfl)
  · intro hIso
    have : Cofibration R.j := R.cofibration_j
    have hInl : Cofibration (pushout.inl R.i R.j) := inferInstance
    have hCollapsed : (pushout.inl R.i R.j ≫ R.comparison foldPushout.toCommSq) false =
        (pushout.inl R.i R.j ≫ R.comparison foldPushout.toCommSq) true := by
      rw [CofibrantSpanResolution.inl_comparison]
      rfl
    have hComparison := ((isIso_iff_bijective _).1 hIso).1
    exact Bool.false_ne_true ((mono_iff_injective _).1 hInl.mem (hComparison hCollapsed))

end HomotopyPushout

end HigherToposTheory
