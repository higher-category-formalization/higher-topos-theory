module

public import HigherToposTheory.Chapter1.HomotopyLeftKanExtension
public import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Data.Set.Finite.Lattice

/-!
# A diagram without a homotopy left Kan extension

The dual of the first assertion of
[HTT Remark A.2.8.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=851), covered by
Remark A.2.8.11. The lattice of subsets of `Bool` has a combinatorial model structure in
which the inclusion of the empty set in `{true}` is the only nonidentity weak equivalence.
The pair of singletons, indexed by the discrete category on `Bool`, has homotopy colimit
`{false}`, while every cocone on the original pair has the whole set as its apex.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.HomotopyLeftKanReplacement

universe u

/-- A finite lattice is locally presentable: a filtered diagram attains its supremum. -/
theorem isLocallyPresentable_of_finite (α : Type u) [CompleteLattice α] [Finite α] :
    IsLocallyPresentable.{u} α := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  refine ⟨Cardinal.aleph0, inferInstance, ?_⟩
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨⊤, inferInstance, ?_, fun x _ ↦ ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩⟩
  · rw [ObjectProperty.isStrongGenerator_iff]
    refine ⟨fun _ _ _ _ _ ↦ Subsingleton.elim _ _, fun x y i _ h ↦ ?_⟩
    obtain ⟨r, _⟩ := h y trivial (𝟙 y)
    exact ⟨r, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
    have : Nonempty J := IsFiltered.nonempty
    obtain ⟨m, hm⟩ : ∃ m, ∀ j, K.obj j ≤ K.obj m := by
      obtain ⟨m, hm⟩ := (Set.toFinite (Set.range K.obj)).exists_maximal (Set.range_nonempty _)
      obtain ⟨m, rfl⟩ := hm.1
      refine ⟨m, fun j ↦ ?_⟩
      exact (leOfHom (K.map (IsFiltered.rightToMax m j))).trans
        (hm.2 ⟨_, rfl⟩ (leOfHom (K.map (IsFiltered.leftToMax m j))))
    refine ⟨Types.FilteredColimit.isColimitOf _ _ (fun g ↦ ?_) fun i j g h _ ↦ ?_⟩
    · let s : Cocone K := ⟨K.obj m, { app := fun j ↦ homOfLE (hm j) }⟩
      exact ⟨m, g ≫ hc.desc s, Subsingleton.elim (α := (x ⟶ c.pt)) _ _⟩
    · exact ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j,
        Subsingleton.elim (α := (x ⟶ K.obj _)) _ _⟩

/-- The identities and the inclusion of the empty set in `{true}`. -/
@[expose] def weak : MorphismProperty (Set Bool) := fun x y _ ↦ x = y ∨ x = ∅ ∧ y = {true}

/-- All inclusions except that of the empty set in `{true}`. -/
@[expose] def cofibration : MorphismProperty (Set Bool) := fun x y _ ↦ ¬ (x = ∅ ∧ y = {true})

private theorem retract_eq {x y x' y' : Set Bool} {i : x ⟶ y} {j : x' ⟶ y'}
    (h : RetractArrow i j) : x = x' ∧ y = y' :=
  ⟨le_antisymm (leOfHom h.i.left) (leOfHom h.r.left),
    le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)⟩

private theorem hasLift {a b x y : Set Bool} (i : a ⟶ b) (p : x ⟶ y)
    (h : a ≤ x → b ≤ y → b ≤ x) : HasLiftingProperty i p :=
  ⟨fun {f g} _ ↦ CommSq.HasLift.mk' ⟨homOfLE (h (leOfHom f) (leOfHom g)),
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The model structure on the subsets of `Bool` in which every inclusion is a fibration
and `∅ ⊆ {true}` is the only nonidentity weak equivalence. -/
@[expose, instance_reducible] def modelStructure : ModelCategory (Set Bool) := by
  letI : CategoryWithCofibrations (Set Bool) := ⟨cofibration⟩
  letI : CategoryWithFibrations (Set Bool) := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences (Set Bool) := ⟨weak⟩
  have ne : ({true} : Set Bool) ≠ ∅ := Set.singleton_ne_empty _
  exact {
    cm2 := by
      change weak.HasTwoOutOfThreeProperty
      refine { comp_mem := ?_, of_postcomp := ?_, of_precomp := ?_ }
      · rintro x y z f g (rfl | ⟨rfl, rfl⟩) (rfl | ⟨h, rfl⟩)
        · exact .inl rfl
        · exact .inr ⟨h, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd h ne
      · rintro x y z f g (rfl | ⟨rfl, rfl⟩) (rfl | ⟨rfl, h⟩)
        · exact .inl rfl
        · exact .inr ⟨rfl, h⟩
        · exact absurd (Set.subset_empty_iff.1 (leOfHom f)) ne
        · exact .inl rfl
      · rintro x y z f g (rfl | ⟨rfl, rfl⟩) (rfl | ⟨h, rfl⟩)
        · exact .inl rfl
        · exact .inr ⟨h, rfl⟩
        · exact absurd (Set.subset_empty_iff.1 (leOfHom g)) ne
        · exact .inl rfl
    cm3a := ⟨fun {_ _ _ _ _ _} h hw ↦ by
      obtain ⟨rfl, rfl⟩ := retract_eq h
      exact hw⟩
    cm3b := ⟨by intros; trivial⟩
    cm3c := ⟨fun {_ _ _ _ _ _} h hw ↦ by
      obtain ⟨rfl, rfl⟩ := retract_eq h
      exact hw⟩
    cm4a i p hi hw _ := by
      obtain h | h := hw.mem
      · exact hasLift i p fun k _ ↦ h ▸ k
      · exact absurd h hi.mem
    cm4b i p hi _ hw := by
      obtain h | ⟨rfl, rfl⟩ := hw.mem
      · exact hasLift i p fun _ k ↦ h.symm ▸ k
      · refine hasLift i p fun k l ↦ ?_
        obtain h | h := Set.subset_singleton_iff_eq.1 l
        · exact h.le
        · exact absurd ⟨Set.subset_empty_iff.1 k, h⟩ hi.mem
    cm5a := ⟨fun {x _} f ↦ ⟨{
      Z := x
      i := 𝟙 x
      p := f
      hi := ⟨by exact fun h ↦ ne (h.2.symm.trans h.1), by exact .inl rfl⟩
      hp := by trivial }⟩⟩
    cm5b := ⟨fun {x y} f ↦ by
      by_cases h : x = ∅ ∧ y = {true}
      · exact ⟨{
          Z := x
          i := 𝟙 x
          p := f
          hi := fun h ↦ ne (h.2.symm.trans h.1)
          hp := ⟨by trivial, .inr h⟩ }⟩
      · exact ⟨{
          Z := y
          i := f
          p := 𝟙 y
          hi := h
          hp := ⟨by trivial, .inl rfl⟩ }⟩⟩ }

/-- The model structure on the subsets of `Bool` is combinatorial. -/
theorem modelStructure_isCombinatorial :
    letI := modelStructure
    IsLocallyPresentable.{0} (Set Bool) ∧ ∃ I P : MorphismProperty (Set Bool),
      IsSmall.{0} I ∧ IsSmall.{0} P ∧ I.rlp = trivialFibrations (Set Bool) ∧
        P.rlp = fibrations (Set Bool) := by
  let := modelStructure
  exact ⟨isLocallyPresentable_of_finite _, cofibrations _, trivialCofibrations _,
    ⟨inferInstance⟩, ⟨inferInstance⟩, cofibrations_rlp _, trivialCofibrations_rlp _⟩

/-- The two singletons, indexed by the discrete category on `Bool`. -/
abbrev singletons : Discrete Bool ⥤ Set Bool := Discrete.functor fun b ↦ {b}

/-- A projectively cofibrant replacement of the singletons is empty at `true`. -/
theorem replacement_obj_true :
    letI := modelStructure
    ∀ R : ProjectiveCofibrantReplacement singletons, R.diagram.obj ⟨true⟩ = ∅ := by
  let := modelStructure
  intro R
  obtain h | h := R.weakEquivalence ⟨true⟩
  · let X : Discrete Bool ⥤ Set Bool :=
      Discrete.functor fun b ↦ if b then ∅ else R.diagram.obj ⟨b⟩
    let p : X ⟶ R.diagram := Discrete.natTrans fun ⟨b⟩ ↦ homOfLE (by
      cases b
      · exact le_rfl
      · exact Set.empty_subset _)
    have hp : (projectiveFibrations (Discrete Bool) (Set Bool) ⊓
        diagramWeakEquivalences (Discrete Bool) (Set Bool)) p := by
      refine ⟨fun _ ↦ trivial, ?_⟩
      rintro ⟨_ | _⟩
      · exact .inl rfl
      · exact .inr ⟨rfl, h⟩
    have := R.cofibrant p hp
    let i := (Functor.isInitialConst (Discrete Bool) (initialIsInitial (C := Set Bool)))
    let sq : CommSq (i.to X) (i.to R.diagram) p (𝟙 _) := ⟨i.hom_ext _ _⟩
    exact Set.subset_empty_iff.1 (leOfHom (sq.lift.app ⟨true⟩))
  · exact h.1

/-- **The dual of the first assertion of HTT Remark A.2.8.8.** No transformation out of
the pair of singletons, along the functor to the point, exhibits its target as a homotopy
left Kan extension, although the model structure is combinatorial. -/
theorem not_isHomotopyLeftKanExtension_singletons :
    letI := modelStructure
    ∀ (G : Discrete PUnit.{1} ⥤ Set Bool)
      (α : singletons ⟶ Functor.star (Discrete Bool) ⋙ G), ¬ IsHomotopyLeftKanExtension α := by
  let := modelStructure
  rintro G α ⟨R, hR⟩
  let f := Functor.star (Discrete Bool)
  have hG (b : Bool) : b ∈ G.obj ⟨⟨⟩⟩ := leOfHom (α.app ⟨b⟩) rfl
  let β : R.diagram ⟶ f ⋙ (Functor.const (Discrete PUnit.{1})).obj {false} :=
    Discrete.natTrans fun ⟨b⟩ ↦ homOfLE (by
      cases b
      · exact leOfHom (R.hom.app ⟨false⟩)
      · exact (replacement_obj_true R).le.trans (Set.empty_subset _))
  have hβ : (f.lan.obj R.diagram).obj ⟨⟨⟩⟩ ≤ {false} :=
    leOfHom ((((f.lanAdjunction (Set Bool)).homEquiv _ _).symm β).app ⟨⟨⟩⟩)
  obtain h | h := hR ⟨⟨⟩⟩
  · exact Bool.false_ne_true (hβ (h.symm ▸ hG true)).symm
  · have hf := hG false
    rw [h.2] at hf
    exact Bool.false_ne_true hf

end HigherToposTheory.HomotopyLeftKanReplacement
