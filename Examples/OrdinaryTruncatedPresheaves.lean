module

import HigherToposTheory.Chapter7.OrdinaryTruncatedPresheaves

open CategoryTheory Opposite SSet
open HigherToposTheory.OrdinarySieveComparison HigherToposTheory.OrdinaryTruncatedPresheaves
open scoped Simplicial

namespace HigherToposTheory.Examples.OrdinaryTruncatedPresheaves

noncomputable section

private abbrev lower : Boolᵒᵖ ⥤ Type := yoneda.obj false
private abbrev upper : Boolᵒᵖ ⥤ Type := yoneda.obj true
private abbrev bottom := HomotopyCategory.mk (nerveVertex false)
private abbrev top := HomotopyCategory.mk (nerveVertex true)
private def inclusion : false ⟶ true := homOfLE (by decide : false ≤ true)
private def inclusionMap : lower ⟶ upper := yoneda.map inclusion

/-- The actual zero-truncated presheaf of discrete spaces of a set-valued presheaf. -/
private def discreteObj (P : Boolᵒᵖ ⥤ Type) : TruncatedPresheaves Bool :=
  ⟨HomotopyCategory.mk (discretePresheaf P), isTruncatedObject_discretePresheaf P⟩

private def valueIso (P : Boolᵒᵖ ⥤ Type) (i : Bool) :
    ((ordinaryPresheaf Bool).obj (discreteObj P)).obj (op (HomotopyCategory.mk (nerveVertex i))) ≅
      P.obj (op i) := by
  have h : (coordinates Bool).obj (HomotopyCategory.mk (nerveVertex i)) = i := by
    change nerveEquiv (nerveEquiv.symm i) = i
    exact Equiv.apply_symm_apply _ _
  change ((presheafπ₀ Bool).obj (HomotopyCategory.mk (discretePresheaf P))).obj
    (op ((coordinates Bool).obj (HomotopyCategory.mk (nerveVertex i)))) ≅ P.obj (op i)
  rw [h]
  exact (presheafπ₀DiscretePresheafIso P).app (op i)

private theorem notIso_inclusionMap : ¬ IsIso inclusionMap := by
  intro h
  let : IsIso ((yoneda (C := Bool)).map inclusion) := h
  let : IsIso inclusion := isIso_of_reflects_iso inclusion yoneda
  exact (by decide : ¬ true ≤ false) (leOfHom (inv inclusion))

/-- The actual discrete presheaf of the lower representable is nonconstant: its bottom value
has a point and its top value is empty. The upper representable has a point at the top. The
Yoneda inclusion defines a noninvertible map between these genuine zero-truncated presheaves,
and its actual restricted-Hom map is the lifted ordinary-presheaf map under the natural comparison. -/
example : ∃ (U V : TruncatedPresheaves Bool) (f : U ⟶ V),
    Nonempty (((ordinaryPresheaf Bool).obj U).obj (op bottom)) ∧
    IsEmpty (((ordinaryPresheaf Bool).obj U).obj (op top)) ∧
    Nonempty (((ordinaryPresheaf Bool).obj V).obj (op top)) ∧
    ¬ IsIso f ∧
    (restrictedHom (nerve Bool)).map f.hom ≫ (liftedComparison Bool).hom.app V =
      (liftedComparison Bool).hom.app U ≫
        Functor.whiskerRight ((ordinaryPresheaf Bool).map f) uliftFunctor.{1, 0} := by
  let U := discreteObj lower
  let V := discreteObj upper
  let F := components Bool
  let ff := componentsFullyFaithful Bool
  let a : F.obj U ≅ lower := presheafπ₀DiscretePresheafIso lower
  let b : F.obj V ≅ upper := presheafπ₀DiscretePresheafIso upper
  let α : F.obj U ⟶ F.obj V := a.hom ≫ inclusionMap ≫ b.inv
  let f : U ⟶ V := ff.preimage α
  have hf : F.map f = α := ff.map_preimage _
  refine ⟨U, V, f, ?_, ?_, ?_, ?_, (liftedComparison Bool).hom.naturality f⟩
  · exact ⟨(valueIso lower false).inv (𝟙 false)⟩
  · exact ⟨fun x ↦ (by decide : ¬ true ≤ false) (leOfHom ((valueIso lower true).hom x))⟩
  · exact ⟨(valueIso upper true).inv (𝟙 true)⟩
  · intro hi
    let : IsIso f := hi
    have : IsIso α := hf ▸ F.map_isIso f
    have he : inclusionMap = a.inv ≫ α ≫ b.hom := by simp [α]
    exact notIso_inclusionMap (by rw [he]; infer_instance)

end

end HigherToposTheory.Examples.OrdinaryTruncatedPresheaves
