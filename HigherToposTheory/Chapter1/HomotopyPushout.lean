module

public import HigherToposTheory.Chapter1.ProperModelCategories
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

import HigherToposTheory.Chapter1.CofibrantPushoutWeakEquivalence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Homotopy pushouts in model categories

[HTT Proposition A.2.4.4, pp. 815–816](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=833).
A pushout of `A₀ ← A → A₁` with `A → A₁` a cofibration is a homotopy pushout if
`A` and `A₀` are cofibrant, or if the model category is left proper. The proof uses
the pushout lemma A.2.4.3 in the first case and the defining property of left
properness in the second. The proof of HTT Theorem A.3.4.8 (p. 888) uses the dual
criterion for a pullback of fibrant objects.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory

universe v u

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- A span with a cofibrant apex and two cofibration legs, together with an
objectwise weak equivalence to the original span. -/
structure CofibrantSpanResolution {A A₀ A₁ : C} (f : A ⟶ A₀) (g : A ⟶ A₁) where
  apex : C
  left : C
  right : C
  i : apex ⟶ left
  j : apex ⟶ right
  π : apex ⟶ A
  π₀ : left ⟶ A₀
  π₁ : right ⟶ A₁
  i_π₀ : i ≫ π₀ = π ≫ f
  j_π₁ : j ≫ π₁ = π ≫ g
  cofibrant_apex : IsCofibrant apex
  cofibration_i : Cofibration i
  cofibration_j : Cofibration j
  weakEquivalence_π : WeakEquivalence π
  weakEquivalence_π₀ : WeakEquivalence π₀
  weakEquivalence_π₁ : WeakEquivalence π₁

namespace CofibrantSpanResolution

variable {A A₀ A₁ M : C} {i : A ⟶ A₀} {j : A ⟶ A₁} {ι₀ : A₀ ⟶ M} {ι₁ : A₁ ⟶ M}

private noncomputable def factorSpan (i : A ⟶ A₀) (j : A ⟶ A₁) :
    { R : CofibrantSpanResolution i j // Fibration R.π ∧ Fibration R.π₀ ∧ Fibration R.π₁ } :=
  let apex := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (initial.to A)
  let left := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (apex.p ≫ i)
  let right := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (apex.p ≫ j)
  let hApex := (mem_trivialFibrations_iff _).1 apex.hp
  let hLeft := (mem_trivialFibrations_iff _).1 left.hp
  let hRight := (mem_trivialFibrations_iff _).1 right.hp
  ⟨{ apex := apex.Z
     left := left.Z
     right := right.Z
     i := left.i
     j := right.i
     π := apex.p
     π₀ := left.p
     π₁ := right.p
     i_π₀ := left.fac
     j_π₁ := right.fac
     cofibrant_apex := (isCofibrant_iff_of_isInitial apex.i initialIsInitial).2
       ((cofibration_iff _).2 apex.hi)
     cofibration_i := (cofibration_iff _).2 left.hi
     cofibration_j := (cofibration_iff _).2 right.hi
     weakEquivalence_π := hApex.2
     weakEquivalence_π₀ := hLeft.2
     weakEquivalence_π₁ := hRight.2 },
   hApex.1, hLeft.1, hRight.1⟩

/-- Resolve the apex and then factor the two composites to the original endpoints
as cofibrations followed by trivial fibrations. -/
noncomputable def ofSpan (i : A ⟶ A₀) (j : A ⟶ A₁) : CofibrantSpanResolution i j :=
  (factorSpan i j).1

/-- The canonical map from the pushout of a resolved span to the cocone point of
the original square. -/
noncomputable def comparison (R : CofibrantSpanResolution i j) (sq : CommSq i j ι₀ ι₁) :
    pushout R.i R.j ⟶ M :=
  pushout.desc (R.π₀ ≫ ι₀) (R.π₁ ≫ ι₁) (by
    rw [← Category.assoc, ← Category.assoc, R.i_π₀, R.j_π₁, Category.assoc, Category.assoc, sq.w])

@[reassoc (attr := simp)]
theorem inl_comparison (R : CofibrantSpanResolution i j) (sq : CommSq i j ι₀ ι₁) :
    pushout.inl R.i R.j ≫ R.comparison sq = R.π₀ ≫ ι₀ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_comparison (R : CofibrantSpanResolution i j) (sq : CommSq i j ι₀ ι₁) :
    pushout.inr R.i R.j ≫ R.comparison sq = R.π₁ ≫ ι₁ :=
  pushout.inr_desc _ _ _

end CofibrantSpanResolution

/-- A square is a homotopy pushout when its comparison from the pushout of every
cofibrant resolution of the input span is a weak equivalence. -/
def IsHomotopyPushout {A A₀ A₁ M : C} {i : A ⟶ A₀} {j : A ⟶ A₁}
    {ι₀ : A₀ ⟶ M} {ι₁ : A₁ ⟶ M} (sq : CommSq i j ι₀ ι₁) : Prop :=
  ∀ R : CofibrantSpanResolution i j, WeakEquivalence (R.comparison sq)

private theorem weakEquivalence_cobaseChange {X Y X' Y' : C}
    {f : X ⟶ Y} {w : X ⟶ X'} {w' : Y ⟶ Y'} {f' : X' ⟶ Y'}
    (sq : IsPushout f w w' f') [Cofibration f] [WeakEquivalence w]
    (h : (IsCofibrant X ∧ IsCofibrant X') ∨ IsLeftProper C) : WeakEquivalence w' := by
  rcases h with ⟨hX, hX'⟩ | hProper
  · exact weakEquivalence_of_isPushout_of_cofibrant sq
  · exact (isLeftProper_iff C).1 hProper sq inferInstance inferInstance

/-- **HTT Proposition A.2.4.4.** A pushout along the right leg `j` is a homotopy
pushout if the apex and left endpoint are cofibrant or the model category is left proper. -/
theorem isHomotopyPushout_of_isPushout {A A₀ A₁ M : C} {i : A ⟶ A₀} {j : A ⟶ A₁}
    {ι₀ : A₀ ⟶ M} {ι₁ : A₁ ⟶ M} (sq : IsPushout i j ι₀ ι₁) [Cofibration j]
    (h : (IsCofibrant A ∧ IsCofibrant A₀) ∨ IsLeftProper C) :
    IsHomotopyPushout sq.toCommSq := by
  intro R
  have := R.cofibrant_apex
  have := R.cofibration_i
  have := R.cofibration_j
  have := R.weakEquivalence_π
  have := R.weakEquivalence_π₀
  have := R.weakEquivalence_π₁
  -- First replace the right endpoint, keeping the resolved apex and left endpoint.
  let resolvedSq := IsPushout.of_hasPushout R.i R.j
  let rightSq := IsPushout.of_hasPushout (pushout.inr R.i R.j) R.π₁
  have hRight : WeakEquivalence (pushout.inl (pushout.inr R.i R.j) R.π₁) :=
    weakEquivalence_cobaseChange rightSq (h.imp (fun ⟨hA, _⟩ ↦
      ⟨isCofibrant_of_cofibration R.j, isCofibrant_of_cofibration j⟩) id)
  have outer := resolvedSq.paste_vert rightSq
  rw [R.j_π₁] at outer
  -- Change the apex of the left leg by pushing it out along the resolution map.
  let baseSq := IsPushout.of_hasPushout R.i R.π
  have hBase : WeakEquivalence (pushout.inl R.i R.π) :=
    weakEquivalence_cobaseChange baseSq (h.imp (fun ⟨hA, _⟩ ↦
      ⟨R.cofibrant_apex, hA⟩) id)
  let toIntermediate := baseSq.desc
    (pushout.inl R.i R.j ≫ pushout.inl (pushout.inr R.i R.j) R.π₁)
    (j ≫ pushout.inr (pushout.inr R.i R.j) R.π₁) (by rw [outer.w, Category.assoc])
  have intermediateSq : IsPushout (pushout.inr R.i R.π) j
      toIntermediate (pushout.inr (pushout.inr R.i R.j) R.π₁) :=
    outer.of_top' baseSq
  let toLeft := baseSq.desc R.π₀ i R.i_π₀
  have hToLeft : WeakEquivalence toLeft :=
    weakEquivalence_of_precomp_of_fac (baseSq.inl_desc R.π₀ i R.i_π₀)
  -- Pasting exhibits the remaining comparison as a pushout of the left endpoint map.
  have finalOuter : IsPushout j (pushout.inr R.i R.π ≫ toLeft) ι₁ ι₀ := by
    rw [baseSq.inr_desc]
    exact sq.flip
  have finalSq := finalOuter.of_top' intermediateSq.flip
  have hCof : Cofibration toIntermediate :=
    (cofibration_iff _).2 (MorphismProperty.of_isPushout intermediateSq (mem_cofibrations j))
  let toPushout := intermediateSq.flip.desc ι₁ (toLeft ≫ ι₀) (by
    rw [← Category.assoc, baseSq.inr_desc, sq.w])
  have hFinal : WeakEquivalence toPushout := by
    apply weakEquivalence_cobaseChange finalSq
    exact h.imp (fun ⟨hA, hA₀⟩ ↦
      ⟨isCofibrant_of_cofibration (pushout.inr R.i R.π), hA₀⟩) id
  -- The two pushout maps compose to the comparison on the original legs.
  have hComp : pushout.inl (pushout.inr R.i R.j) R.π₁ ≫ toPushout =
      R.comparison sq.toCommSq := by
    apply pushout.hom_ext
    · have hInl : pushout.inl R.i R.π ≫ toIntermediate =
          pushout.inl R.i R.j ≫ pushout.inl (pushout.inr R.i R.j) R.π₁ :=
        baseSq.inl_desc _ _ _
      rw [← Category.assoc, ← hInl, Category.assoc, CofibrantSpanResolution.inl_comparison]
      change pushout.inl R.i R.π ≫ (_ ≫ intermediateSq.flip.desc _ _ _) = _
      rw [intermediateSq.flip.inr_desc]
      simp [toLeft]
    · rw [← Category.assoc, rightSq.w, Category.assoc]
      simp [toPushout]
  rw [← hComp]
  infer_instance

private theorem CofibrantSpanResolution.comparison_iff_ofSpan
    {A A₀ A₁ M : C} {i : A ⟶ A₀} {j : A ⟶ A₁} {ι₀ : A₀ ⟶ M} {ι₁ : A₁ ⟶ M}
    (R : CofibrantSpanResolution i j) (sq : CommSq i j ι₀ ι₁) :
    WeakEquivalence (R.comparison sq) ↔ WeakEquivalence ((ofSpan i j).comparison sq) := by
  -- Lift from the given resolution to the resolution with trivial fibrations.
  let T := ofSpan i j
  obtain ⟨hπ, hπ₀, hπ₁⟩ := (factorSpan i j).2
  have : Fibration T.π := hπ
  have : Fibration T.π₀ := hπ₀
  have : Fibration T.π₁ := hπ₁
  have := T.weakEquivalence_π
  have := T.weakEquivalence_π₀
  have := T.weakEquivalence_π₁
  have := R.cofibrant_apex
  have := R.cofibration_i
  have := R.cofibration_j
  let apexSq : CommSq (initial.to T.apex) (initial.to R.apex) T.π R.π :=
    ⟨Subsingleton.elim _ _⟩
  let leftSq : CommSq (apexSq.lift ≫ T.i) R.i T.π₀ R.π₀ :=
    ⟨by rw [Category.assoc, T.i_π₀, ← Category.assoc, apexSq.fac_right, R.i_π₀]⟩
  let rightSq : CommSq (apexSq.lift ≫ T.j) R.j T.π₁ R.π₁ :=
    ⟨by rw [Category.assoc, T.j_π₁, ← Category.assoc, apexSq.fac_right, R.j_π₁]⟩
  let S : CofibrantSpanResolution T.i T.j :=
    { apex := R.apex
      left := R.left
      right := R.right
      i := R.i
      j := R.j
      π := apexSq.lift
      π₀ := leftSq.lift
      π₁ := rightSq.lift
      i_π₀ := leftSq.fac_left
      j_π₁ := rightSq.fac_left
      cofibrant_apex := R.cofibrant_apex
      cofibration_i := R.cofibration_i
      cofibration_j := R.cofibration_j
      weakEquivalence_π := by
        have := R.weakEquivalence_π
        exact weakEquivalence_of_postcomp_of_fac apexSq.fac_right
      weakEquivalence_π₀ := by
        have := R.weakEquivalence_π₀
        exact weakEquivalence_of_postcomp_of_fac leftSq.fac_right
      weakEquivalence_π₁ := by
        have := R.weakEquivalence_π₁
        exact weakEquivalence_of_postcomp_of_fac rightSq.fac_right }
  let pushoutSq := IsPushout.of_hasPushout T.i T.j
  have := T.cofibrant_apex
  have := T.cofibration_i
  have := T.cofibration_j
  have : WeakEquivalence (S.comparison pushoutSq.toCommSq) :=
    isHomotopyPushout_of_isPushout pushoutSq
      (Or.inl ⟨T.cofibrant_apex, isCofibrant_of_cofibration T.i⟩) S
  have hComp : S.comparison pushoutSq.toCommSq ≫ T.comparison sq = R.comparison sq := by
    apply (IsPushout.of_hasPushout S.i S.j).hom_ext
    · rw [inl_comparison_assoc, inl_comparison]
      change S.π₀ ≫ T.π₀ ≫ ι₀ = pushout.inl R.i R.j ≫ R.comparison sq
      rw [inl_comparison]
      exact leftSq.fac_right_assoc ι₀
    · rw [inr_comparison_assoc, inr_comparison]
      change S.π₁ ≫ T.π₁ ≫ ι₁ = pushout.inr R.i R.j ≫ R.comparison sq
      rw [inr_comparison]
      exact rightSq.fac_right_assoc ι₁
  rw [← hComp]
  exact weakEquivalence_precomp_iff _ _

/-- The homotopy pushout condition can be tested with any one cofibrant resolution. -/
theorem isHomotopyPushout_iff {A A₀ A₁ M : C} {i : A ⟶ A₀} {j : A ⟶ A₁}
    {ι₀ : A₀ ⟶ M} {ι₁ : A₁ ⟶ M} (sq : CommSq i j ι₀ ι₁) (R : CofibrantSpanResolution i j) :
    IsHomotopyPushout sq ↔ WeakEquivalence (R.comparison sq) :=
  ⟨fun h ↦ h R, fun h S ↦
    (S.comparison_iff_ofSpan sq).2 ((R.comparison_iff_ofSpan sq).1 h)⟩

end HigherToposTheory
