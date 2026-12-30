module

public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter5.Filtered

import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
import Mathlib.Order.Prod.Lex.Basic
import all HigherToposTheory.Chapter7.KSheafLocality
import all HigherToposTheory.Chapter7.PosetConeCofinality

/-!
# A well-ordered set with two cofinal colours

For every regular cardinal `κ` we construct a small well-ordered set whose elements are coloured by
`Bool` such that the elements of each colour are cofinal and `κ`-filtered. The construction is the
lexicographic product of the initial ordinal of `κ` with `Bool`. It is the index set of the
transfinite sequence in `exists_isLeftExactReflection_forall` for two reflective subcategories.
-/

public section

open CategoryTheory SSet LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- If above each `κ`-small subset of a linear order `J` there is an element of `T`, then `T` is
cofinal in `J` and `κ`-filtered. -/
theorem isCofinal_and_isKappaFiltered_of_forall_exists {J : Type v} [LinearOrder J] (T : Set J)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (key : ∀ S : Set J, HasCardinalLT S κ → ∃ j ∈ T, ∀ i ∈ S, i ≤ j) :
    IsCofinal (nerveSubsetInclusion T) ∧ IsKappaFiltered (nerve T) κ := by
  constructor
  · let F : T ⥤ J := (show Monotone (Subtype.val : T → J) from fun _ _ h ↦ h).functor
    have hF : nerveSubsetInclusion T = nerveMap F := by
      apply KSheafLocality.nerve_hom_ext_of_thin_apply
      exact fun x ↦ ComposableArrows.ext₀ (nerveSubsetInclusion_app_obj T x 0)
    rw [hF]
    refine isCofinal_nerveMap_of_directed F (fun d ↦ ?_) fun d ↦ .inl fun a₁ a₂ ⟨h₁⟩ ⟨h₂⟩ ↦ ?_
    · obtain ⟨j, hj, h⟩ := key {d} (hasCardinalLT_of_finite _ _ hκ.aleph0_le)
      exact ⟨⟨j, hj⟩, ⟨homOfLE (h d rfl)⟩⟩
    · rcases le_total a₁ a₂ with h | h
      · exact ⟨a₂, ⟨h₂⟩, ⟨homOfLE h⟩, ⟨𝟙 _⟩⟩
      · exact ⟨a₁, ⟨h₁⟩, ⟨𝟙 _⟩, ⟨homOfLE h⟩⟩
  · refine (isKappaFiltered_nerve_iff hκ).2 fun S hS ↦ ?_
    obtain ⟨j, hj, h⟩ := key (Subtype.val '' S)
      (hS.of_surjective (fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩) fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)
    exact ⟨⟨j, hj⟩, fun a ha ↦ h _ ⟨a, ha, rfl⟩⟩

/-- For every regular cardinal `κ` there is a small well-ordered set `J` whose elements are coloured
by `Bool`, such that both colours are cofinal in `J` and `κ`-filtered. -/
theorem exists_colouredWellOrder {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ (J : Type (max u v)) (_ : LinearOrder J) (_ : WellFoundedLT J) (_ : OrderBot J)
      (_ : Small.{u} J) (c : J → Bool), ∀ b,
        IsCofinal (nerveSubsetInclusion ({j | ⊥ < j ∧ c j = b} : Set J)) ∧
          IsKappaFiltered (nerve ({j | ⊥ < j ∧ c j = b} : Set J)) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have : Nonempty κ.ord.ToType := by
    rw [Ordinal.nonempty_toType_iff]
    exact fun h ↦ hκ.ne_zero (Cardinal.ord_eq_zero.1 h)
  let I := ULift.{v} κ.ord.ToType
  let J := I ×ₗ Bool
  have : WellFoundedLT J := inferInstance
  have : Nonempty J := inferInstance
  let : OrderBot J := WellFoundedLT.toOrderBot J
  let c : J → Bool := fun j ↦ (ofLex j).2
  -- above any `κ`-small set of elements there are elements of both colours
  have key (b : Bool) (S : Set J) (hS : HasCardinalLT S κ) :
      ∃ j : J, (⊥ < j ∧ c j = b) ∧ ∀ i ∈ S, i ≤ j := by
    let f : S → κ.ord.ToType := fun i ↦ (ofLex i.1).1.down
    obtain ⟨a, ha⟩ : ∃ a, ∀ i, f i ≤ a :=
      ⟨IsCardinalFiltered.max f hS, fun i ↦ leOfHom (IsCardinalFiltered.toMax f hS i)⟩
    obtain ⟨a', ha'⟩ := exists_gt a
    have h (i : J) (hi : (ofLex i).1.down ≤ a) : i < toLex (ULift.up a', b) :=
      Prod.Lex.lt_iff.2 (.inl (hi.trans_lt ha'))
    refine ⟨toLex (ULift.up a', b), ⟨?_, rfl⟩, fun i hi ↦ (h i (ha ⟨i, hi⟩)).le⟩
    exact bot_le.trans_lt (h (toLex (ULift.up a, b)) le_rfl)
  refine ⟨J, inferInstance, inferInstance, inferInstance, ?_, c, fun b ↦
    isCofinal_and_isKappaFiltered_of_forall_exists _ hκ (key b)⟩
  exact small_of_injective (β := κ.ord.ToType × Bool)
    (f := fun j ↦ ((ofLex j).1.down, (ofLex j).2)) fun x y h ↦ by
      simp only [Prod.mk.injEq] at h
      exact ofLex.injective (Prod.ext (ULift.down_injective h.1) h.2)

end HigherToposTheory
