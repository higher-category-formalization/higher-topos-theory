module

import HigherToposTheory.Chapter5.SmallAccessibleIdempotentComplete
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter4.IdempotentCoherence
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Small accessible and idempotent-complete ∞-categories example (HTT Corollaries 5.4.3.5 & 5.4.3.6)

We exhibit both a moving positive witness and a negative control:

1. **Positive witness (`Δ[1]` and `f = δ 2 : Δ[1] ⟶ Δ[2]`)**:
   - Every finite standard simplex `Δ[n]` is idempotent complete (`isIdempotentComplete_stdSimplex`).
   - By **HTT Corollary 5.4.3.5** (`isIdempotentCompletion_indYonedaEmbedding` and
     `categoricalEquivalences_indYonedaEmbedding_of_isIdempotentComplete`), for
     `κ = Order.succ ℵ₀` and `τ = Order.succ κ`, the Ind-Yoneda map
     `indYonedaEmbedding Δ[1] τ hτ : L(Δ[1]) ⟶ Ind_τ(Δ[1])` is both an idempotent
     completion and a categorical equivalence.
   - By **HTT Corollary 5.4.3.6 (part 1)** (`isAccessibleQuasicategory_iff_isIdempotentComplete`),
     both `Δ[1]` and `Δ[2]` are accessible quasicategories.
   - By **HTT Corollary 5.4.3.6 (part 2)** (`exists_isKappaContinuous_of_small_idempotentComplete`
     and `exists_isSmallKappaContinuous_of_small_idempotentComplete`), the non-surjective
     face inclusion `f = δ 2 : Δ[1] ⟶ Δ[2]` is accessible (`∃ τ, IsKappaContinuous f τ`),
     and its lifted Ind-Yoneda composite `L(f) ≫ indYonedaEmbedding Δ[2] τ hτ : L(Δ[1]) ⟶ Ind_τ(Δ[2])`
     is accessible as well.

2. **Negative control (`Idem.{0}`)**:
   - The walking idempotent `Idem.{0}` is a small quasicategory that is not idempotent
     complete (`not_isIdempotentComplete_idem`), since the identity map `𝟙 Idem.{0}` cannot
     extend along `idemToIdemPlus` (every morphism `IdemPlus.{0} ⟶ Idem.{0}` sends both
     objects `X, Y` of `WalkingRetract` to `star`, forcing the idempotent `r ≫ i` to equal
     `i ≫ r = 𝟙 star`, contradiction).
   - By **HTT Corollary 5.4.3.6**, `Idem.{0}` is not accessible (`¬ IsAccessibleQuasicategory.{0, 0} Idem.{0}`).
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd IsKappaSmall
  toKanHomotopyCategory)
open scoped Simplicial

noncomputable section

namespace HigherToposTheory.SmallAccessibleIdempotentCompleteExamples

/-- Every finite standard simplex `Δ[n]` is idempotent complete (every endomorphism in a
poset is the identity, so every coherent idempotent is constant). -/
theorem isIdempotentComplete_stdSimplex (n : ℕ) : IsIdempotentComplete (Δ[n] : SSet.{0}) := by
  intro F
  let star : WalkingIdempotent.{0} := SingleObj.star _
  let v₀ : Idem.{0} _⦋0⦌ := ComposableArrows.mk₀ star
  let x : (Δ[n] : SSet.{0}) _⦋0⦌ := F.app (op ⦋0⦌) v₀
  refine ⟨SSet.const x, ?_⟩
  ext ⟨⟨m⟩⟩ s j
  have h0 : F.app (op ⦋0⦌) (Idem.{0}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op s) = x := by
    congr 1
    apply ComposableArrows.ext₀
    cases (Idem.{0}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op s).obj 0
    rfl
  have hNat := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op) s
  have hEq : (Δ[n] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op (F.app (op ⦋m⦌) s) = x :=
    hNat.symm.trans h0
  have hAtJ : (F.app (op ⦋m⦌) s) j = x 0 :=
    congrArg (fun t : (Δ[n] : SSet.{0}) _⦋0⦌ ↦ t 0) hEq
  have hConst : ((idemToIdemPlus ≫ SSet.const x).app (op ⦋m⦌) s) j = x 0 := rfl
  exact congrArg Fin.val (hConst.trans hAtJ.symm)

/-- The walking idempotent `Idem.{0}` is not idempotent complete. -/
theorem not_isIdempotentComplete_idem : ¬ IsIdempotentComplete Idem.{0} := by
  intro hIdem
  obtain ⟨R, hR⟩ := hIdem (𝟙 Idem.{0})
  let g := (nerveFunctor.preimage
    (X := Cat.of WalkingRetract) (Y := Cat.of WalkingIdempotent.{0}) R).toFunctor
  have hg : nerveMap g = R := nerveFunctor.map_preimage
    (X := Cat.of WalkingRetract) (Y := Cat.of WalkingIdempotent.{0}) R
  let star : WalkingIdempotent.{0} := SingleObj.star _
  let ε : star ⟶ star := ULift.up WalkingIdempotentEnd.idempotent
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hR (op ⦋1⦌))
    (ComposableArrows.mk₁ ε)
  rw [← hg] at h1
  have hMapE : (g.map WalkingRetract.e : star ⟶ star) = ε := by
    have h4 := congrArg (fun c : ComposableArrows WalkingIdempotent.{0} 1 ↦ c.map' 0 1) h1
    exact h4
  have hMapIR : (g.map WalkingRetract.i : star ⟶ star) ≫ g.map WalkingRetract.r = 𝟙 star := by
    rw [← g.map_comp, WalkingRetract.i_comp_r, g.map_id]
    rfl
  have hMapRI : (g.map WalkingRetract.r : star ⟶ star) ≫ g.map WalkingRetract.i =
      g.map WalkingRetract.e := by
    rw [← g.map_comp, WalkingRetract.r_comp_i]
  have hComm : ∀ a b : star ⟶ star, a ≫ b = b ≫ a := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl
  have hContra : ε = 𝟙 star :=
    hMapE.symm.trans (hMapRI.symm.trans ((hComm _ _).trans hMapIR))
  exact WalkingIdempotentEnd.noConfusion (congrArg ULift.down hContra)

/-- **Negative control for HTT Corollary 5.4.3.6:** `Idem.{0}` is a small quasicategory
that is not accessible. -/
theorem not_isAccessibleQuasicategory_idem :
    ¬ IsAccessibleQuasicategory.{0, 0} Idem.{0} := by
  let : Idem.{0}.Quasicategory := inferInstance
  rw [isAccessibleQuasicategory_iff_isIdempotentComplete]
  exact not_isIdempotentComplete_idem

/-- **Positive moving witness for HTT Corollaries 5.4.3.5 and 5.4.3.6:**
`Δ[1]` and `Δ[2]` are accessible, `indYonedaEmbedding Δ[1] τ hτ` is an idempotent
completion and categorical equivalence for `τ = (ℵ₀⁺)⁺`, and the non-surjective face
inclusion `δ 2 : Δ[1] ⟶ Δ[2]` is accessible (both into `Δ[2]` and into `Ind_τ(Δ[2])`). -/
theorem smallAccessibleIdempotentComplete_example :
    let C : SSet.{0} := Δ[1]
    let D : SSet.{0} := Δ[2]
    let f : C ⟶ D := stdSimplex.δ (2 : Fin 3)
    let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
    let τ : Cardinal.{0} := Order.succ κ
    let hτ : τ.IsRegular := Cardinal.isRegular_succ (le_of_lt (Order.lt_succ Cardinal.aleph0.{0}))
    let : C.Quasicategory := quasicategory_stdSimplex 1
    let : D.Quasicategory := quasicategory_stdSimplex 2
    IsIdempotentCompletion (indYonedaEmbedding C τ hτ) ∧
      SSet.categoricalEquivalences (indYonedaEmbedding C τ hτ) ∧
      IsAccessibleQuasicategory.{0, 0} C ∧
      IsAccessibleQuasicategory.{0, 0} D ∧
      (∃ ρ : Cardinal.{0}, IsKappaContinuous f ρ) ∧
      (∃ ρ : Cardinal.{0},
        IsSmallKappaContinuous.{1, 0, 0}
          ((SSet.uliftFunctor.{1, 0}).map f ≫ indYonedaEmbedding D τ hτ) ρ) := by
  let C : SSet.{0} := Δ[1]
  let D : SSet.{0} := Δ[2]
  let f : C ⟶ D := stdSimplex.δ (2 : Fin 3)
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  let τ : Cardinal.{0} := Order.succ κ
  have hκReg : κ.IsRegular := Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})
  have hκAleph : Cardinal.aleph0.{0} < κ := Order.lt_succ Cardinal.aleph0.{0}
  have hκτ : κ < τ := Order.lt_succ κ
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_of_lt hκAleph)
  let : C.Quasicategory := quasicategory_stdSimplex 1
  let : D.Quasicategory := quasicategory_stdSimplex 2
  let : (indObjects D τ : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  have hC : IsKappaSmall C τ := by
    have hFin : IsKappaSmall C Cardinal.aleph0.{0} :=
      (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff C).2 inferInstance
    exact HasCardinalLT.of_le hFin (le_of_lt (lt_trans hκAleph hκτ))
  have hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{0}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)) := by
    intro x y
    refine ⟨HigherToposTheory.rightMappingSpace x y, rightMappingSpace_kanComplex x y, ?_,
      ⟨Iso.refl _⟩⟩
    rw [IsKappaSmall, hasCardinalLT_iff_cardinal_mk_lt]
    let toCode : (HigherToposTheory.rightMappingSpace x y).N → Σ n : ℕ, Fin (n + 2) → Fin 2 :=
      fun s ↦
        let m : simplicialJoin (Δ[s.dim] : SSet.{0}) Δ[0] ⟶ C :=
          (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[s.dim] : SSet.{0}) x y
            (SSet.yonedaEquiv.symm s.simplex)).val
        let t : (Δ[1] : SSet.{0}) _⦋s.dim + 1⦌ :=
          SSet.yonedaEquiv ((simplicialJoinStdIso s.dim 0).inv ≫ m)
        ⟨s.dim, fun j ↦ t j⟩
    have hInj : Function.Injective toCode := by
      intro a b hab
      have hdim : a.dim = b.dim := congrArg Sigma.fst hab
      rcases a with ⟨@⟨da, sa⟩, ha⟩
      rcases b with ⟨@⟨db, sb⟩, hb⟩
      change da = db at hdim
      subst hdim
      have hfun : (toCode (SSet.N.mk sa ha)).2 = (toCode (SSet.N.mk sb hb)).2 :=
        eq_of_heq (Sigma.mk.inj hab).2
      have ht : SSet.yonedaEquiv ((simplicialJoinStdIso da 0).inv ≫
          (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[da] : SSet.{0}) x y
            (SSet.yonedaEquiv.symm sa)).val) =
          SSet.yonedaEquiv ((simplicialJoinStdIso da 0).inv ≫
            (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[da] : SSet.{0}) x y
              (SSet.yonedaEquiv.symm sb)).val) := by
        apply stdSimplex.ext
        intro j
        exact congrFun hfun j
      have hm := (cancel_epi (simplicialJoinStdIso da 0).inv).1 (SSet.yonedaEquiv.injective ht)
      have hs : sa = sb := SSet.yonedaEquiv.symm.injective
        ((HigherToposTheory.rightMappingSpaceHomEquiv (Δ[da] : SSet.{0}) x y).injective
          (Subtype.ext hm))
      subst hs
      rfl
    have hCount : Countable (HigherToposTheory.rightMappingSpace x y).N :=
      Function.Injective.countable hInj
    exact lt_of_le_of_lt Cardinal.mk_le_aleph0 hκAleph
  have hCIdem : IsIdempotentComplete C := isIdempotentComplete_stdSimplex 1
  have hDIdem : IsIdempotentComplete D := isIdempotentComplete_stdSimplex 2
  have hCAcc : IsAccessibleQuasicategory.{0, 0} C :=
    (isAccessibleQuasicategory_iff_isIdempotentComplete C).2 hCIdem
  have hDAcc : IsAccessibleQuasicategory.{0, 0} D :=
    (isAccessibleQuasicategory_iff_isIdempotentComplete D).2 hDIdem
  have hIndAcc : IsAccessibleQuasicategory.{0, 1} (indObjects D τ : SSet.{1}) :=
    isAccessibleQuasicategory_indObjects D hτReg
  exact ⟨isIdempotentCompletion_indYonedaEmbedding hκReg hτReg hκAleph hκτ hC hMap,
    categoricalEquivalences_indYonedaEmbedding_of_isIdempotentComplete hκReg hτReg hκAleph hκτ hC hMap hCIdem,
    hCAcc, hDAcc,
    exists_isKappaContinuous_of_small_idempotentComplete hCIdem hDAcc f,
    exists_isSmallKappaContinuous_of_small_idempotentComplete hCIdem hIndAcc
      ((SSet.uliftFunctor.{1, 0}).map f ≫ indYonedaEmbedding D τ hτReg)⟩

end HigherToposTheory.SmallAccessibleIdempotentCompleteExamples

end
