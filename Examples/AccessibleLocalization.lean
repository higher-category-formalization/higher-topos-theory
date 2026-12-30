module

public import HigherToposTheory.Chapter5.AccessibleLocalization

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.IndIdempotentCompletion
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Examples and negative control for HTT Proposition 5.4.2.17

1. **Positive witness on the terminal `∞`-category `Δ[0]`**:
   - Instantiates `isLocalizationFunctor_indKappaFunctor` and `indKappaFunctor_obj_iso_indObjects`
     at `Δ[0]` on the lifted `catInfinity.{u}` model (and `indKappaEssSmallFunctor_obj_iso_indObjects`
     on the essentially `u`-small model `essSmallCat.{u}`).
2. **Positive witness on the walking idempotent `Idem.{u}`**:
   - Instantiates `indKappaFunctor_obj_iso_indObjects` and
     `isIdempotentCompletion_indYonedaToCompact` on `Idem.{u}` for every regular cardinal `κ`.
3. **Negative control across ALL regular cardinals `κ` (including `κ > ω`)**:
   - Proves `¬ IsIdempotentComplete Idem.{u}` in every universe `u`, deduces that `Idem.{u}↑`
     lies outside the essential image of `θ = accKappaCompactFunctor κ`, and concludes that
     neither `accKappaCompactFunctor κ`, `indKappaEssSmallFunctor κ hκ`, nor `indKappaFunctor κ hκ`
     is a categorical equivalence for ANY regular cardinal `κ` (contrasting with HTT Proposition
     5.5.7.10 where restricting to `Cat_∞^{Rex(κ)}` makes `Ind_κ` an equivalence when `κ > ω`).
-/

public section

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.AccessibleLocalization
open LeanFormalizations.Quasicategories
  (Idem WalkingIdempotent WalkingIdempotentEnd quasicategory_ulift_iff)
open scoped Simplicial Cardinal

namespace AccessibleLocalizationExample

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

/-! ### Positive witness 1: the terminal `∞`-category `Δ[0]` -/

/-- `Δ[0]` as an object of `SmallQuasicategory.{u}`. -/
def pointSmall : SmallQuasicategory.{u} := ⟨Δ[0], inferInstance⟩

/-- `Δ[0]↑` as an object of `EssSmallCatObject.{u}`. -/
def pointEssSmall : EssSmallCatObject.{u} :=
  ⟨⟨(SSet.uliftFunctor.{u + 1, u}).obj (Δ[0] : SSet.{u}),
      (quasicategory_ulift_iff (Δ[0] : SSet.{u})).2 inferInstance⟩,
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
      ⟨Δ[0], inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩⟩

/-- Concrete instantiation of `isLocalizationFunctor_indKappaFunctor` at `κ = ℵ₀` and
`κ = Order.succ ℵ₀`. -/
theorem indKappa_aleph0_and_aleph1_localization :
    IsLocalizationFunctor (indKappaFunctor.{u} (Cardinal.aleph0.{u}) Cardinal.isRegular_aleph0) ∧
      IsLocalizationFunctor
        (indKappaFunctor.{u} (Order.succ (Cardinal.aleph0.{u}))
          (Cardinal.isRegular_succ le_rfl)) :=
  ⟨isLocalizationFunctor_indKappaFunctor _ Cardinal.isRegular_aleph0,
    isLocalizationFunctor_indKappaFunctor _ (Cardinal.isRegular_succ le_rfl)⟩

/-- On `Δ[0]`, `indKappaFunctor κ hκ` evaluates up to isomorphism in `h(Acc_κ)` to `Ind_κ(Δ[0])`. -/
theorem indKappa_point_iso (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    Nonempty
      (HomotopyCategory.mk ((indKappaFunctor.{u} κ hκ).app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm pointSmall.{u}))) ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa (Δ[0] : SSet.{u}) hκ))) :=
  indKappaFunctor_obj_iso_indObjects hκ pointSmall.{u}

/-- On `Δ[0]↑ ∈ essSmallCat`, `indKappaEssSmallFunctor κ hκ` also evaluates up to isomorphism in
`h(Acc_κ)` to `Ind_κ(Δ[0])`. -/
theorem indKappaEssSmall_point_iso (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    Nonempty
      (HomotopyCategory.mk ((indKappaEssSmallFunctor.{u} κ hκ).app (op ⦋0⦌)
          ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm pointEssSmall.{u})) ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa (Δ[0] : SSet.{u}) hκ))) :=
  indKappaEssSmallFunctor_obj_iso_indObjects hκ pointEssSmall.{u}
    (𝟙 _) (categoricalEquivalences.id_mem _)

/-! ### Positive witness 2: the walking idempotent `Idem.{u}` -/

/-- `Idem.{u}` as an object of `SmallQuasicategory.{u}`. -/
def idemSmall : SmallQuasicategory.{u} := ⟨Idem.{u}, inferInstance⟩

/-- On `Idem.{u}`, `indKappaFunctor κ hκ` evaluates up to isomorphism in `h(Acc_κ)` to
`Ind_κ(Idem)`, whose `κ`-compact subcategory is an idempotent completion of `Idem↑`. -/
theorem indKappa_idem_iso_and_completion (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    Nonempty
      (HomotopyCategory.mk ((indKappaFunctor.{u} κ hκ).app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm idemSmall.{u}))) ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa Idem.{u} hκ))) ∧
      IsIdempotentCompletion (indYonedaToCompact Idem.{u} hκ) :=
  ⟨indKappaFunctor_obj_iso_indObjects hκ idemSmall.{u},
    isIdempotentCompletion_indYonedaToCompact Idem.{u} hκ⟩

/-! ### Negative control: `Ind_κ : Cat_∞ ⟶ Acc_κ` is NEVER a categorical equivalence -/

/-- The walking idempotent `Idem.{u}` is not idempotent complete in any universe `u`. -/
theorem not_isIdempotentComplete_idem_univ : ¬ IsIdempotentComplete Idem.{u} := by
  intro hIdem
  obtain ⟨R, hR⟩ := hIdem (𝟙 Idem.{u})
  let star : WalkingIdempotent.{u} := SingleObj.star _
  let ε : star ⟶ star := ULift.up WalkingIdempotentEnd.idempotent
  let φ : ∀ {a b : WalkingRetract}, (a ⟶ b) → (star ⟶ star) :=
    fun f ↦ (R.app (op ⦋1⦌) (ComposableArrows.mk₁ f)).map' 0 1
  have hφ_comp : ∀ {a b c : WalkingRetract} (f : a ⟶ b) (g : b ⟶ c),
      φ (f ≫ g) = φ f ≫ φ g := by
    intro a b c f g
    let s : IdemPlus.{u} _⦋2⦌ := ComposableArrows.mk₂ f g
    let t : ComposableArrows WalkingIdempotent.{u} 2 := R.app (op ⦋2⦌) s
    have ht2 : R.app (op ⦋1⦌) ((nerve WalkingRetract).δ 2 s) = Idem.{u}.δ 2 t :=
      ConcreteCategory.congr_hom (R.naturality (SimplexCategory.δ 2).op) s
    have ht0 : R.app (op ⦋1⦌) ((nerve WalkingRetract).δ 0 s) = Idem.{u}.δ 0 t :=
      ConcreteCategory.congr_hom (R.naturality (SimplexCategory.δ 0).op) s
    have ht1 : R.app (op ⦋1⦌) ((nerve WalkingRetract).δ 1 s) = Idem.{u}.δ 1 t :=
      ConcreteCategory.congr_hom (R.naturality (SimplexCategory.δ 1).op) s
    rw [nerve.δ₂_mk₂_eq f g] at ht2
    rw [nerve.δ₀_mk₂_eq f g] at ht0
    rw [nerve.δ₁_mk₂_eq f g] at ht1
    have h2 : φ f = t.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :=
      congrArg (fun c : Idem.{u} _⦋1⦌ ↦ (c.map' 0 1 : star ⟶ star)) ht2
    have h0 : φ g = t.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) :=
      congrArg (fun c : Idem.{u} _⦋1⦌ ↦ (c.map' 0 1 : star ⟶ star)) ht0
    have h1 : φ (f ≫ g) = t.map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) :=
      congrArg (fun c : Idem.{u} _⦋1⦌ ↦ (c.map' 0 1 : star ⟶ star)) ht1
    rw [h1, h2, h0, ← t.map_comp]
    rfl
  have hφ_idY : φ (𝟙 WalkingRetract.Y) = 𝟙 star := by
    let y₀ : IdemPlus.{u} _⦋0⦌ := ComposableArrows.mk₀ WalkingRetract.Y
    have hty : R.app (op ⦋1⦌) ((nerve WalkingRetract).σ (0 : Fin 1) y₀) =
        Idem.{u}.σ (0 : Fin 1) (R.app (op ⦋0⦌) y₀) :=
      ConcreteCategory.congr_hom (R.naturality (SimplexCategory.σ (0 : Fin 1)).op) y₀
    rw [nerve.σ₀_mk₀_eq WalkingRetract.Y] at hty
    have h0 := congrArg (fun c : Idem.{u} _⦋1⦌ ↦ (c.map' 0 1 : star ⟶ star)) hty
    dsimp only [φ]
    rw [h0]
    exact (R.app (op ⦋0⦌) y₀).map_id 0
  have hMapE : φ WalkingRetract.e.{u} = ε := by
    let cε : Idem.{u} _⦋1⦌ := ComposableArrows.mk₁ ε
    have hInc : idemToIdemPlus.{u}.app (op ⦋1⦌) cε =
        ComposableArrows.mk₁ WalkingRetract.e.{u} :=
      nerveMap_app_mk₁ WalkingRetract.idemInclusion.{u} ε
    have h1 : R.app (op ⦋1⦌) (idemToIdemPlus.{u}.app (op ⦋1⦌) cε) = cε :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋1⦌)) cε
    rw [hInc] at h1
    exact congrArg (fun c : Idem.{u} _⦋1⦌ ↦ (c.map' 0 1 : star ⟶ star)) h1
  have hComm : ∀ a b : star ⟶ star, a ≫ b = b ≫ a := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl
  have hContra : ε = 𝟙 star := by
    calc ε = φ WalkingRetract.e.{u} := hMapE.symm
      _ = φ (WalkingRetract.r.{u} ≫ WalkingRetract.i.{u}) := by rw [WalkingRetract.r_comp_i]
      _ = φ WalkingRetract.r.{u} ≫ φ WalkingRetract.i.{u} := hφ_comp _ _
      _ = φ WalkingRetract.i.{u} ≫ φ WalkingRetract.r.{u} := hComm _ _
      _ = φ (WalkingRetract.i.{u} ≫ WalkingRetract.r.{u}) := (hφ_comp _ _).symm
      _ = φ (𝟙 WalkingRetract.Y) := by rw [WalkingRetract.i_comp_r]
      _ = 𝟙 star := hφ_idY
  exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down hContra)

/-- `Idem.{u}↑` as an object of `EssSmallCatObject.{u}`. -/
def idemEssSmall : EssSmallCatObject.{u} :=
  ⟨⟨(SSet.uliftFunctor.{u + 1, u}).obj Idem.{u},
      (quasicategory_ulift_iff Idem.{u}).2 inferInstance⟩,
    isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.2
      ⟨Idem.{u}, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩⟩

theorem not_isIdempotentComplete_idemEssSmall :
    ¬ IsIdempotentComplete idemEssSmall.{u}.1.1 := fun hIdem ↦
  not_isIdempotentComplete_idem_univ
    ((isIdempotentComplete_ulift_iff Idem.{u}).1 hIdem)

/-- **Negative control (essential image)**: for EVERY cardinal `κ`, `Idem.{u}↑` lies outside the
essential image of `θ = accKappaCompactFunctor κ`. -/
theorem not_essSurj_accKappaCompactFunctor (κ : Cardinal.{u}) :
    ¬ (SSet.mapHomotopyCategory (accKappaCompactFunctor.{u} κ)).EssSurj := by
  intro hEss
  let y : essSmallCat.{u} _⦋0⦌ :=
    (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm idemEssSmall.{u}
  obtain ⟨X₀, ⟨iso⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk y)
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective X₀
  let z : essSmallCat.{u} _⦋0⦌ := (accKappaCompactFunctor.{u} κ).app (op ⦋0⦌) x
  have hMem : essSmallCatIdemProp.{u} (HomotopyCategory.mk z) := by
    have hEq : z = essSmallCatIdem.{u}.ι.app (op ⦋0⦌)
        ((accKappaCompactToIdem.{u} κ).app (op ⦋0⦌) x) := by
      dsimp only [z]
      rw [← accKappaCompactToIdem_ι κ]
      rfl
    rw [hEq]
    exact (mem_fullSubcategory_obj_zero _ _).1
      ((accKappaCompactToIdem.{u} κ).app (op ⦋0⦌) x).property
  have hIdemZ : IsIdempotentComplete
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u} z).1.1 := hMem
  let iso' : HomotopyCategory.mk z ≅ HomotopyCategory.mk y := iso
  obtain ⟨f, hfEq⟩ := exists_categoricalEquivalences_of_essSmallCat_iso iso'
  let : (coherentNerveVertexEquiv essSmallCatSimplicial.{u} z).1.1.Quasicategory :=
    (coherentNerveVertexEquiv essSmallCatSimplicial.{u} z).1.2
  let : (coherentNerveVertexEquiv essSmallCatSimplicial.{u} y).1.1.Quasicategory :=
    (coherentNerveVertexEquiv essSmallCatSimplicial.{u} y).1.2
  have hIdemY : IsIdempotentComplete
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u} y).1.1 :=
    isIdempotentComplete_of_categoricalEquivalences hfEq hIdemZ
  have hy : coherentNerveVertexEquiv essSmallCatSimplicial.{u} y = idemEssSmall.{u} :=
    Equiv.apply_symm_apply _ _
  rw [hy] at hIdemY
  exact not_isIdempotentComplete_idemEssSmall hIdemY

/-- **Negative control (right adjoint)**: `θ : Acc_κ ⟶ essSmallCat` is NOT a categorical
equivalence for any cardinal `κ`. -/
theorem not_categoricalEquivalences_accKappaCompactFunctor (κ : Cardinal.{u}) :
    ¬ categoricalEquivalences (accKappaCompactFunctor.{u} κ) := by
  intro hEq
  let : (accKappa.{u} κ).Quasicategory := accKappa_quasicategory κ
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  exact not_essSurj_accKappaCompactFunctor κ
    (SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hEq).essSurj

/-- **Negative control (HTT Proposition 5.4.2.17, essentially `u`-small model)**: for EVERY regular
cardinal `κ` (even `κ > ω`, such as `Order.succ ℵ₀`), `indKappaEssSmallFunctor κ hκ` is a genuine
non-equivalence localization functor. -/
theorem not_categoricalEquivalences_indKappaEssSmallFunctor
    (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    ¬ categoricalEquivalences (indKappaEssSmallFunctor.{u} κ hκ) := by
  intro hEq
  let : (accKappa.{u} κ).Quasicategory := accKappa_quasicategory κ
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  obtain ⟨adj⟩ := (isQuasicategoryLeftAdjoint_indKappaEssSmallFunctor.{u} κ hκ).nonempty_adjunction
  have hF : (SSet.mapHomotopyCategory (indKappaEssSmallFunctor.{u} κ hκ)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hEq
  have hG : (SSet.mapHomotopyCategory (accKappaCompactFunctor.{u} κ)).EssSurj := by
    let := hF
    let eR := Adjunction.rightAdjointUniq adj
      (SSet.mapHomotopyCategory (indKappaEssSmallFunctor.{u} κ hκ)).asEquivalence.toAdjunction
    exact Functor.essSurj_of_iso eR.symm
  exact not_essSurj_accKappaCompactFunctor κ hG

/-- **Negative control (HTT Proposition 5.4.2.17, literal `catInfinity.{u}` model)**: for EVERY
regular cardinal `κ`, `indKappaFunctor κ hκ : ulift(catInfinity.{u}) ⟶ Acc_κ` is a localization
functor that is NOT a categorical equivalence. -/
theorem not_categoricalEquivalences_indKappaFunctor
    (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    ¬ categoricalEquivalences (indKappaFunctor.{u} κ hκ) := by
  rw [indKappaFunctor_eq]
  exact fun hEq ↦ not_categoricalEquivalences_indKappaEssSmallFunctor κ hκ
    (categoricalEquivalences.of_precomp uliftCatInfinityToEssSmall.{u}
      (indKappaEssSmallFunctor.{u} κ hκ)
      categoricalEquivalences_uliftCatInfinityToEssSmall.{u} hEq)

end

end AccessibleLocalizationExample
