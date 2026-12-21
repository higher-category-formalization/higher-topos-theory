module

public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monoidal.Category

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HigherToposTheory.EnrichedModel

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorRight Z)]

/-- Tensoring the two displayed coequalizer legs computes the coequalizer of the
diagonal pair. The two common sections allow the two relations to be imposed
one variable at a time. -/
noncomputable def tensorReflexiveCoequalizer
    {A B Q C D R : V} {f g : A ⟶ B} {f' g' : C ⟶ D}
    (s : B ⟶ A) (s' : D ⟶ C)
    (sf : s ≫ f = 𝟙 B) (sg : s ≫ g = 𝟙 B)
    (sf' : s' ≫ f' = 𝟙 D) (sg' : s' ≫ g' = 𝟙 D)
    {q : B ⟶ Q} {r : D ⟶ R} {hq : f ≫ q = g ≫ q} {hr : f' ≫ r = g' ≫ r}
    (hq' : IsColimit (Cofork.ofπ q hq)) (hr' : IsColimit (Cofork.ofπ r hr)) :
    IsColimit (Cofork.ofπ (q ⊗ₘ r) (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      hq, hr]) : Cofork (f ⊗ₘ f') (g ⊗ₘ g')) := by
  let h1 := isColimitCoforkMapOfIsColimit (tensorRight D) hq hq'
  let h2 := isColimitCoforkMapOfIsColimit (tensorLeft Q) hr hr'
  let h3 := isColimitCoforkMapOfIsColimit (tensorRight C) hq hq'
  have hfactor : q ⊗ₘ r = (q ▷ D) ≫ (Q ◁ r) := tensorHom_def q r
  apply Cofork.IsColimit.mk'
  intro T
  let k := T.π
  have hk : (f ⊗ₘ f') ≫ k = (g ⊗ₘ g') ≫ k := T.condition
  have hk1 : (f ▷ D) ≫ k = (g ▷ D) ≫ k := by
    simpa only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, sf', sg',
      tensorHom_id] using congrArg ((𝟙 A ⊗ₘ s') ≫ ·) hk
  have hk2 : (B ◁ f') ≫ k = (B ◁ g') ≫ k := by
    simpa only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, sf, sg,
      id_tensorHom] using congrArg ((s ⊗ₘ 𝟙 C) ≫ ·) hk
  let l := h1.desc (Cofork.ofπ k hk1)
  have hl : (q ▷ D) ≫ l = k := Cofork.IsColimit.π_desc h1
  have hl2 : (Q ◁ f') ≫ l = (Q ◁ g') ≫ l := by
    apply Cofork.IsColimit.hom_ext h3
    change (q ▷ C) ≫ _ = (q ▷ C) ≫ _
    rw [← whisker_exchange_assoc q f', ← whisker_exchange_assoc q g']
    rw [hl, hk2]
  let m := h2.desc (Cofork.ofπ l hl2)
  have hm : (Q ◁ r) ≫ m = l := Cofork.IsColimit.π_desc h2
  refine ⟨m, ?_, ?_⟩
  · change (q ⊗ₘ r) ≫ m = k
    rw [hfactor, Category.assoc, hm, hl]
  · intro n hn
    apply Cofork.IsColimit.hom_ext h2
    apply Cofork.IsColimit.hom_ext h1
    change (q ▷ D) ≫ (Q ◁ r) ≫ n = (q ▷ D) ≫ (Q ◁ r) ≫ m
    rw [hm, hl, ← Category.assoc, ← hfactor]
    exact hn

end HigherToposTheory.EnrichedModel
