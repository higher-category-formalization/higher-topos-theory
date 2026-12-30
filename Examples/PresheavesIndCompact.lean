module

public import HigherToposTheory.Chapter5.PresheavesIndCompact

/-!
# Examples for presheaves as Ind-objects of their compact objects

Applications of **HTT Proposition 5.3.5.12** (`HigherToposTheory.Chapter5.PresheavesIndCompact`).

1. Let `i : D ⟶ P_κ(C)` be a small model of the compact presheaves and `F : Ind_κ(D) ⟶ P(C)` a
   `κ`-continuous functor extending it. Every representable presheaf is equivalent to the image
   under `F` of an object of `D`, and every presheaf is equivalent to the image under `F` of an
   Ind-object.
2. On the walking arrow `Δ[1]` with `κ = ℵ₀`, both representable presheaves, at the vertices `0`
   and `1`, come from the small model, and `F` is essentially surjective.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.PresheavesIndCompact
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.PresheavesIndCompact

noncomputable section

/-- Every representable presheaf is equivalent to `F (j d)` for an object `d` of the small model
`D` of the compact presheaves. -/
theorem exists_iso_printedYonedaVertex (C : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {D : SSet.{u}} [D.Quasicategory]
    {i : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
      (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ : SSet.{u + 1})}
    (hi : categoricalEquivalences i)
    {F : (indObjects D κ : SSet.{u + 1}) ⟶ printedPresheaves C}
    (hFi : AreHomotopic (printedIndYoneda D hκ ≫ F)
      (i ≫ (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ).ι))
    (a : C _⦋0⦌) :
    ∃ d : ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌,
      Nonempty (HomotopyCategory.mk ((printedIndYoneda D hκ ≫ F).app (op ⦋0⦌) d) ≅
        HomotopyCategory.mk (printedYonedaVertex a)) := by
  let Q := kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  let : (Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hess : (mapHomotopyCategory i).EssSurj :=
    ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      i).1 hi).1
  let y : (Q : SSet.{u + 1}) _⦋0⦌ := ⟨printedYonedaVertex a,
    (mem_kappaCompactObjects_obj_zero _).2 (isKappaCompactObject_printedYonedaVertex hκ a)⟩
  let d' := (mapHomotopyCategory i).objPreimage (HomotopyCategory.mk y)
  let d := HomotopyCategory.objEquiv d'
  have hd : HomotopyCategory.mk d = d' := HomotopyCategory.objEquiv.symm_apply_apply d'
  obtain ⟨e₀⟩ := nonempty_iso_app_of_areHomotopic hFi d
  exact ⟨d, ⟨e₀ ≪≫ (mapHomotopyCategory Q.ι).mapIso
    (eqToIso (congrArg (mapHomotopyCategory i).obj hd) ≪≫
      (mapHomotopyCategory i).objObjPreimageIso (HomotopyCategory.mk y))⟩⟩

/-- Every presheaf is equivalent to `F Y` for an Ind-object `Y` of the small model, since `F` is a
categorical equivalence. -/
theorem exists_iso_of_presheaf (C : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {D : SSet.{u}} [D.Quasicategory]
    {i : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
      (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ : SSet.{u + 1})}
    (hi : categoricalEquivalences i)
    {F : (indObjects D κ : SSet.{u + 1}) ⟶ printedPresheaves C}
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ)
    (hFi : AreHomotopic (printedIndYoneda D hκ ≫ F)
      (i ≫ (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ).ι))
    (X : (printedPresheaves C) _⦋0⦌) :
    ∃ Y : (indObjects D κ : SSet.{u + 1}) _⦋0⦌,
      Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) Y) ≅ HomotopyCategory.mk X) := by
  have hess : (mapHomotopyCategory F).EssSurj :=
    ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      F).1 (categoricalEquivalences_of_areHomotopic C hκ hi hF hFi)).1
  let Y' := (mapHomotopyCategory F).objPreimage (HomotopyCategory.mk X)
  let Y := HomotopyCategory.objEquiv Y'
  have hY : HomotopyCategory.mk Y = Y' := HomotopyCategory.objEquiv.symm_apply_apply Y'
  exact ⟨Y, ⟨eqToIso (congrArg (mapHomotopyCategory F).obj hY) ≪≫
    (mapHomotopyCategory F).objObjPreimageIso (HomotopyCategory.mk X)⟩⟩

/-- The walking arrow `Δ[1]` with `κ = ℵ₀`. There are a small model `i : D ⟶ P_ℵ₀(Δ[1])` and an
`ℵ₀`-continuous extension `F : Ind_ℵ₀(D) ⟶ P(Δ[1])` of it. The representable presheaves at both
vertices `0` and `1` are equivalent to values of `F` on `D`, and every presheaf on `Δ[1]` is
equivalent to a value of `F`. -/
theorem walkingArrow :
    ∃ (D : SSet.{0}) (_ : D.Quasicategory)
      (i : (SSet.uliftFunctor.{1, 0}).obj D ⟶
        (kappaCompactObjects.{1, 0, 0} (printedPresheaves (Δ[1] : SSet.{0}))
          Cardinal.aleph0.{0} : SSet.{1}))
      (F : (indObjects D Cardinal.aleph0.{0} : SSet.{1}) ⟶ printedPresheaves (Δ[1] : SSet.{0})),
      categoricalEquivalences i ∧ categoricalEquivalences F ∧
      (∀ a : Fin 2, ∃ d : ((SSet.uliftFunctor.{1, 0}).obj D) _⦋0⦌,
        Nonempty (HomotopyCategory.mk
            ((printedIndYoneda D Cardinal.isRegular_aleph0.{0} ≫ F).app (op ⦋0⦌) d) ≅
          HomotopyCategory.mk (printedYonedaVertex (stdSimplex.obj₀Equiv.symm a)))) ∧
      ∀ X : (printedPresheaves (Δ[1] : SSet.{0})) _⦋0⦌,
        ∃ Y : (indObjects D Cardinal.aleph0.{0} : SSet.{1}) _⦋0⦌,
          Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) Y) ≅ HomotopyCategory.mk X) := by
  obtain ⟨D, hD, i, hi, ⟨F, hF, hFi⟩, hall⟩ :=
    presheaves_ind_compact (Δ[1] : SSet.{0}) Cardinal.isRegular_aleph0.{0}
  let : D.Quasicategory := hD
  exact ⟨D, hD, i, F, hi, hall F hF hFi,
    fun a ↦ exists_iso_printedYonedaVertex _ Cardinal.isRegular_aleph0.{0} hi hFi _,
    exists_iso_of_presheaf _ Cardinal.isRegular_aleph0.{0} hi hF hFi⟩

end

end HigherToposTheory.Examples.PresheavesIndCompact
