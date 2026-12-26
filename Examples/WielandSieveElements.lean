module

import HigherToposTheory.Chapter7.WielandSieveElements

/-! The two copies of the walking arrow are labelled by opposite Booleans. -/

open CategoryTheory HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheoryExamples.WielandSieveElements

private def Q (_ : Bool) : Fin 2 ⥤ Type := (Functor.const _).obj Unit

private def P : Fin 2 ⥤ Type := (Functor.const _).obj Bool

private def flip (i : Fin 2) : (sigmaPresheaf Q).obj i ≃ P.obj i where
  toFun x := !x.1
  invFun b := ⟨!b, ()⟩
  left_inv := by rintro ⟨(_ | _), ⟨⟩⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

private def e : sigmaPresheaf Q ≅ P :=
  NatIso.ofComponents (fun i ↦ (flip i).toIso) (fun _ ↦ rfl)

private def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

private def src (i : Fin 2) : (Q true).Elements := (Q true).elementsMk i ()

private def taggedStep : (⟨true, src 0⟩ : Σ a, (Q a).Elements) ⟶ ⟨true, src 1⟩ :=
  Sigma.SigmaHom.mk (Functor.Elements.homMk step rfl)

private def imageStep : P.elementsMk 0 false ⟶ P.elementsMk 1 false :=
  Functor.Elements.homMk step rfl

-- The true summand goes to the false fibre, including its nonidentity edge.
example :
    (nerveMap (sigmaElementsEquiv Q P e).functor).app (Opposite.op ⦋1⦌)
        (ComposableArrows.mk₁ taggedStep) =
      ComposableArrows.mk₁ imageStep := by
  rw [nerveMap_app_mk₁]
  rfl

example : (sigmaElementsEquiv Q P e).inverse.map imageStep = taggedStep := rfl

-- No arrow between tags lies over the same base step.
example : IsEmpty ((⟨true, src 0⟩ : Σ a, (Q a).Elements) ⟶
    ⟨false, (Q false).elementsMk 1 ()⟩) := by
  refine ⟨fun f ↦ ?_⟩
  exact Bool.false_ne_true ((sigmaElementsEquiv Q P e).functor.map f).map_val

end HigherToposTheoryExamples.WielandSieveElements
