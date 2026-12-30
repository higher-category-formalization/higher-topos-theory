module

import HigherToposTheory.Chapter4.EffectiveIdempotents
import HigherToposTheory.Chapter5.AccessibleCompactEmbedding
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import Mathlib.Logic.Small.Defs
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Examples and negative controls for `θ : Acc_κ ⟶ Cat̂_∞` (HTT Proposition 5.4.2.15)

1. **Positive witness**: the terminal quasicategory `Δ[0] : SSet.{1}` is essentially `0`-small and
   idempotent complete, so it lies in the essential image of `compactObjectsFunctor` for every
   regular cardinal `κ` (instantiated concretely at `κ = ℵ₀`), and `Ind_{ℵ₀}(Δ[0])` is an explicit
   object of `Acc_{ℵ₀}` whose compact objects recover `Δ[0]` up to categorical equivalence.
2. **Negative control 1 (fails idempotent completeness)**: the walking idempotent `Idem : SSet.{1}`
   is essentially `0`-small, yet is not idempotent complete; hence `Idem` does not belong to the
   essential image of `compactObjectsFunctor κ hκ` for any regular cardinal `κ`.
3. **Negative control 2 (fails essential smallness)**: the discrete category `nerve (Discrete (Type 0))`
   in `SSet.{1}` is idempotent complete, yet is not essentially `0`-small; hence it does not belong
   to the essential image of `compactObjectsFunctor κ hκ` for any regular cardinal `κ`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.AccessibleCompactEmbedding
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped Simplicial

namespace HigherToposTheory.Examples.AccessibleCompactEmbedding

noncomputable section

private theorem quasicategory_stdSimplex_zero : (Δ[0] : SSet.{1}).Quasicategory :=
  (quasicategory_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{1})) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

private theorem isIdempotentComplete_stdSimplex_zero :
    IsIdempotentComplete (Δ[0] : SSet.{1}) := fun F ↦
  ⟨stdSimplex.isTerminalObj₀.from IdemPlus.{1}, stdSimplex.isTerminalObj₀.hom_ext _ F⟩

private theorem isEssentiallySmall_stdSimplex_zero :
    IsEssentiallySmallQuasicategory.{0} (Δ[0] : SSet.{1}) := by
  let : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex_zero
  refine ⟨(Δ[0] : SSet.{1}), ?_, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩
  intro d
  refine small_of_injective (f := fun _ : (Δ[0] : SSet.{1}).obj d ↦ PUnit.unit) ?_
  intro a b _
  exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Positive witness: `Δ[0]` belongs to the essential image of `θ : Acc_{ℵ₀} ⟶ Cat̂_∞`. -/
example :
    (SSet.mapHomotopyCategory
        (compactObjectsFunctor.{0, 0} Cardinal.aleph0 Cardinal.isRegular_aleph0)).essImage
      (HomotopyCategory.mk ((catInfinity.vertexEquiv.{1}).symm
        ⟨(Δ[0] : SSet.{1}), quasicategory_stdSimplex_zero⟩)) := by
  rw [mem_essImage_compactObjectsFunctor_iff]
  exact ⟨isEssentiallySmall_stdSimplex_zero, isIdempotentComplete_stdSimplex_zero⟩

/-- Positive witness: `Ind_{ℵ₀}(Δ[0])` is an object of `Acc_{ℵ₀}` and `θ` is fully faithful. -/
example :
    ∃ (C : AccKappaObject.{0, 0} Cardinal.aleph0.{0}),
      C.1.1 = (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} : SSet.{1}) ∧
      categoricalEquivalences (indYonedaToCompact (Δ[0] : SSet.{0}) Cardinal.isRegular_aleph0.{0}) ∧
        SimplicialMap.IsFullyFaithful
          (compactObjectsFunctor.{0, 0} Cardinal.aleph0.{0} Cardinal.isRegular_aleph0.{0}) := by
  let : (Δ[0] : SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 (Δ[0] : SSet.{0})) stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.of_isIso _⟩
  let C : AccKappaObject.{0, 0} Cardinal.aleph0.{0} :=
    ⟨⟨(indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} : SSet.{1}), inferInstance⟩,
      ⟨(Δ[0] : SSet.{0}), inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩⟩
  have hIdemU : IsIdempotentComplete ((SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0})) := by
    intro F
    refine ⟨SSet.const (ULift.up (stdSimplex.obj₀Equiv.{0}.symm 0)), ?_⟩
    ext d x
    apply ULift.ext
    exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨C, rfl,
    categoricalEquivalences_indYonedaToCompact_of_isIdempotentComplete
      (Δ[0] : SSet.{0}) Cardinal.isRegular_aleph0.{0} hIdemU,
    isFullyFaithful_compactObjectsFunctor Cardinal.aleph0.{0} Cardinal.isRegular_aleph0.{0}⟩

/-- `Idem : SSet.{1}` is essentially `0`-small. -/
private theorem isEssentiallySmall_idem :
    IsEssentiallySmallQuasicategory.{0} (Idem : SSet.{1}) := by
  refine ⟨(Idem : SSet.{1}), ?_, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let arrows (s : ComposableArrows WalkingIdempotent.{1} n)
        (i j : Fin (n + 1)) (h : i ≤ j) : WalkingIdempotentEnd :=
      (s.map (homOfLE h) : ULift WalkingIdempotentEnd).down
    refine small_of_injective (f := arrows) ?_
    intro s t h
    refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro i j f
    apply heq_of_eq
    exact ULift.ext (congrFun (congrFun (congrFun h i) j) (leOfHom f))

/-- `Idem : SSet.{1}` is not idempotent complete: the universal idempotent `𝟙 Idem` cannot split in
`WalkingIdempotent` because `a ≫ b = 𝟙` forces `a = b = identity`, contradicting `b ≫ a = e`. -/
private theorem not_isIdempotentComplete_idem : ¬ IsIdempotentComplete (Idem : SSet.{1}) := by
  intro hIdem
  obtain ⟨R, hR⟩ := hIdem (𝟙 (Idem : SSet.{1}))
  let σ₁ : (IdemPlus : SSet.{1}) _⦋2⦌ := ComposableArrows.mk₂ WalkingRetract.i WalkingRetract.r
  let σ₂ : (IdemPlus : SSet.{1}) _⦋2⦌ := ComposableArrows.mk₂ WalkingRetract.r WalkingRetract.i
  let τ₁ : ComposableArrows WalkingIdempotent.{1} 2 := R.app (op ⦋2⦌) σ₁
  let τ₂ : ComposableArrows WalkingIdempotent.{1} 2 := R.app (op ⦋2⦌) σ₂
  have hFace (σ : (IdemPlus : SSet.{1}) _⦋2⦌) (k : Fin 3) :
      (Idem : SSet.{1}).δ k (R.app (op ⦋2⦌) σ) = R.app (op ⦋1⦌) ((IdemPlus : SSet.{1}).δ k σ) :=
    (NatTrans.naturality_apply R (SimplexCategory.δ k).op σ).symm
  have hDeg : R.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 WalkingRetract.Y)) =
      ComposableArrows.mk₁ (𝟙 (SingleObj.star _)) := by
    have hDegen : ComposableArrows.mk₁ (𝟙 WalkingRetract.Y) =
        (IdemPlus : SSet.{1}).σ 0 (nerveVertex WalkingRetract.Y) := by
      refine CategoryTheory.Functor.hext (fun i ↦ by fin_cases i <;> rfl) ?_
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> rfl
    rw [hDegen]
    trans (Idem : SSet.{1}).σ 0 (R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y))
    · exact NatTrans.naturality_apply R (SimplexCategory.σ (0 : Fin 1)).op _
    · refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
      intro i j hij
      apply heq_of_eq
      fin_cases i <;> fin_cases j
      · change ((R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).map (𝟙 0)) = _
        rw [(R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).map_id]; rfl
      · change ((R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).map (𝟙 0)) = _
        rw [(R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).map_id]; rfl
      · exact False.elim (Nat.not_succ_le_zero 0 (leOfHom hij))
      · change ((R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).map (𝟙 0)) = _
        rw [(R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).map_id]; rfl
  let ε : (SingleObj.star _ : WalkingIdempotent.{1}) ⟶ SingleObj.star _ :=
    ULift.up WalkingIdempotentEnd.idempotent
  have hE : R.app (op ⦋1⦌) (ComposableArrows.mk₁ WalkingRetract.e) =
      ComposableArrows.mk₁ ε := by
    have hImg : idemToIdemPlus.{1}.app (op ⦋1⦌) (ComposableArrows.mk₁ ε) =
        ComposableArrows.mk₁ WalkingRetract.e := by
      rw [idemToIdemPlus, nerveMap_app_mk₁]; rfl
    rw [← hImg]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋1⦌)) _
  let a : (SingleObj.star _ : WalkingIdempotent.{1}) ⟶ SingleObj.star _ :=
    (R.app (op ⦋1⦌) (ComposableArrows.mk₁ WalkingRetract.i)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  let b : (SingleObj.star _ : WalkingIdempotent.{1}) ⟶ SingleObj.star _ :=
    (R.app (op ⦋1⦌) (ComposableArrows.mk₁ WalkingRetract.r)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hFace2 {A B C : WalkingRetract} (f : A ⟶ B) (g : B ⟶ C) :
      (IdemPlus : SSet.{1}).δ 2 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ f := by
    refine CategoryTheory.Functor.hext (fun i ↦ by fin_cases i <;> rfl) ?_
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact False.elim (Nat.not_succ_le_zero 0 (leOfHom hij))
    · rfl
  have hFace0 {A B C : WalkingRetract} (f : A ⟶ B) (g : B ⟶ C) :
      (IdemPlus : SSet.{1}).δ 0 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ g := by
    refine CategoryTheory.Functor.hext (fun i ↦ by fin_cases i <;> rfl) ?_
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact False.elim (Nat.not_succ_le_zero 0 (leOfHom hij))
    · rfl
  have hFace1 {A B C : WalkingRetract} (f : A ⟶ B) (g : B ⟶ C) :
      (IdemPlus : SSet.{1}).δ 1 (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ (f ≫ g) := by
    refine CategoryTheory.Functor.hext (fun i ↦ by fin_cases i <;> rfl) ?_
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact False.elim (Nat.not_succ_le_zero 0 (leOfHom hij))
    · rfl
  have ha₁ : τ₁.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = a := by
    have h := congrArg (fun f : ComposableArrows WalkingIdempotent.{1} 1 ↦
      f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hFace σ₁ 2)
    rw [hFace2] at h
    exact h
  have hb₁ : τ₁.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = b := by
    have h := congrArg (fun f : ComposableArrows WalkingIdempotent.{1} 1 ↦
      f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hFace σ₁ 0)
    rw [hFace0] at h
    exact h
  have h1 : a ≫ b = 𝟙 (SingleObj.star _) := by
    rw [← ha₁, ← hb₁, ← τ₁.map_comp]
    have h := congrArg (fun f : ComposableArrows WalkingIdempotent.{1} 1 ↦
      f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hFace σ₁ 1)
    rw [hFace1] at h
    change _ = (R.app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 WalkingRetract.Y))).map _ at h
    rw [hDeg] at h
    exact h
  have hb₂ : τ₂.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) = b := by
    have h := congrArg (fun f : ComposableArrows WalkingIdempotent.{1} 1 ↦
      f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hFace σ₂ 2)
    rw [hFace2] at h
    exact h
  have ha₂ : τ₂.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = a := by
    have h := congrArg (fun f : ComposableArrows WalkingIdempotent.{1} 1 ↦
      f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hFace σ₂ 0)
    rw [hFace0] at h
    exact h
  have h2 : b ≫ a = ULift.up WalkingIdempotentEnd.idempotent := by
    rw [← hb₂, ← ha₂, ← τ₂.map_comp]
    have h := congrArg (fun f : ComposableArrows WalkingIdempotent.{1} 1 ↦
      f.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) (hFace σ₂ 1)
    rw [hFace1] at h
    change _ = (R.app (op ⦋1⦌) (ComposableArrows.mk₁ WalkingRetract.e)).map _ at h
    rw [hE] at h
    exact h
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  cases a <;> cases b <;> cases h1; cases h2

/-- Negative control 1: `Idem : SSet.{1}` is essentially `0`-small, yet is strictly excluded from
the essential image of `θ : Acc_κ ⟶ Cat̂_∞` for every regular cardinal `κ` because it fails
idempotent completeness. -/
example (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    IsEssentiallySmallQuasicategory.{0} (Idem : SSet.{1}) ∧
      ¬ (SSet.mapHomotopyCategory (compactObjectsFunctor.{0, 0} κ hκ)).essImage
        (HomotopyCategory.mk ((catInfinity.vertexEquiv.{1}).symm ⟨(Idem : SSet.{1}), inferInstance⟩)) := by
  refine ⟨isEssentiallySmall_idem, ?_⟩
  rw [mem_essImage_compactObjectsFunctor_iff]
  exact fun h ↦ not_isIdempotentComplete_idem h.2

/-- `nerve (Discrete (Type 0)) : SSet.{1}` is idempotent complete (every idempotent is constant on
its unique vertex). -/
private theorem isIdempotentComplete_discrete_type :
    IsIdempotentComplete (nerve (Discrete (Type 0)) : SSet.{1}) := by
  intro F
  let v₀ : (nerve (Discrete (Type 0)) : SSet.{1}) _⦋0⦌ :=
    F.app (op ⦋0⦌) (nerveVertex (SingleObj.star _))
  refine ⟨SSet.const v₀, ?_⟩
  ext d s i
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with | _ n =>
  let ι : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  have hNat := NatTrans.naturality_apply F ι.op s
  have hS : (Idem : SSet.{1}).map ι.op s = nerveVertex (SingleObj.star _) := by
    refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro a b _
    have ha : a = 0 := Fin.ext (Nat.lt_one_iff.mp a.isLt)
    have hb : b = 0 := Fin.ext (Nat.lt_one_iff.mp b.isLt)
    subst ha; subst hb
    exact heq_of_eq (ULift.ext (by
      change (s.map (𝟙 _)).down = _
      rw [s.map_id]; rfl))
  have hEq : (nerve (Discrete (Type 0))).map ι.op (F.app (op ⦋n⦌) s) = v₀ :=
    hNat.symm.trans (congrArg (F.app (op ⦋0⦌)) hS)
  exact (congrArg (fun k ↦ (k.obj 0).as) hEq).symm

/-- `nerve (Discrete (Type 0)) : SSet.{1}` is not essentially `0`-small: any categorical equivalence
from a `0`-small quasicategory would surject onto `Type 0`, contradicting `not_small_type`. -/
private theorem not_isEssentiallySmall_discrete_type :
    ¬ IsEssentiallySmallQuasicategory.{0} (nerve (Discrete (Type 0)) : SSet.{1}) := by
  rintro ⟨D, hSmall, hQD, f, hf⟩
  let : D.Quasicategory := hQD
  let : Small.{0} (D _⦋0⦌) := hSmall (op ⦋0⦌)
  let Φ : (nerve (Discrete (Type 0)) : SSet.{1}).HomotopyCategory ⥤ Discrete (Type 0) :=
    Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv x)
      (fun g ↦ nerve.homEquiv g) (fun _ ↦ nerve.homEquiv_id _) (fun t ↦ nerve.homEquiv_comp t)
  have hEss : (SSet.mapHomotopyCategory f).EssSurj :=
    ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).1 hf).1
  have hSurj : Function.Surjective (fun d : D _⦋0⦌ ↦ (nerveEquiv (f.app (op ⦋0⦌) d)).as) := by
    intro α
    obtain ⟨d₀, ⟨iso⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk (nerveVertex (Discrete.mk α)))
    obtain ⟨d, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d₀
    refine ⟨d, ?_⟩
    have hIso : Discrete.mk (nerveEquiv (f.app (op ⦋0⦌) d)).as ≅ Discrete.mk α :=
      Φ.mapIso iso
    exact Discrete.eq_of_hom hIso.hom
  exact not_small_type.{0} (small_of_surjective hSurj)

/-- Negative control 2: `nerve (Discrete (Type 0)) : SSet.{1}` is idempotent complete, yet is
strictly excluded from the essential image of `θ : Acc_κ ⟶ Cat̂_∞` for every regular cardinal `κ`
because it fails essential `0`-smallness. -/
example (κ : Cardinal.{0}) (hκ : κ.IsRegular) :
    IsIdempotentComplete (nerve (Discrete (Type 0)) : SSet.{1}) ∧
      ¬ (SSet.mapHomotopyCategory (compactObjectsFunctor.{0, 0} κ hκ)).essImage
        (HomotopyCategory.mk ((catInfinity.vertexEquiv.{1}).symm
          ⟨(nerve (Discrete (Type 0)) : SSet.{1}), inferInstance⟩)) := by
  refine ⟨isIdempotentComplete_discrete_type, ?_⟩
  rw [mem_essImage_compactObjectsFunctor_iff]
  exact fun h ↦ not_isEssentiallySmall_discrete_type h.1

end

end HigherToposTheory.Examples.AccessibleCompactEmbedding
