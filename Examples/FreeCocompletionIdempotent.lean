module

import HigherToposTheory.Chapter5.FreeCocompletionIdempotent

/-!
# Examples for HTT Definition 5.3.6.5 and Examples 5.3.6.6 & 5.3.6.9

Concrete non-vacuous witnesses and negative controls for relative free cocompletions:

1. **Example 5.3.6.6**:
   - Positive witnesses: `printedYonedaEmbedding Δ[0]` and `PresheafAmbient.yoneda.{0, 2} Δ[0]`
     satisfy `IsRelativeFreeCocompletion ⊥ smallShapes`, and the printed Yoneda embedding of
     `Idem.{0}` satisfies `IsRelativeFreeCocompletion ⊥ smallShapes.{0, 1}` while failing to be a
     categorical equivalence.
   - Negative control: `𝟙 ((SSet.uliftFunctor.{1, 0}).obj Idem.{0})` fails
     `IsRelativeFreeCocompletion ⊥ smallShapes.{0, 1}` because `Idem.{0}` is `0`-small yet not
     idempotent complete.
2. **Example 5.3.6.9**:
   - Positive nontrivial witnesses: `Idem.{v}` is not idempotent complete (its unique object has
     commuting endomorphisms `{id, e}` with `e ≠ id`), so both the same-universe completion
     `f : Idem.{0} ⟶ P` from `exists_isRelativeFreeCocompletion_bot_idemShape` and the
     universe-raised completion `printedYonedaToIdempotentCompletion Idem.{0}` satisfy
     `IsRelativeFreeCocompletion ⊥ idemShape` while failing to be categorical equivalences.
   - Negative controls:
     * `𝟙 Idem.{0}` fails `IsRelativeFreeCocompletion ⊥ idemShape` because `Idem.{0}` is not
       idempotent complete.
     * `const 0 : Δ[0] ⟶ Δ[1]` fails `IsRelativeFreeCocompletion ⊥ idemShape`: although `const 0`
       is fully faithful and `Δ[1]` is idempotent complete, vertex `1` has no morphism to `0` in
       the homotopy category of `Δ[1]` and therefore cannot be a retract of `0`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.WalkingRetract
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd
  quasicategory_ulift_iff)
open scoped Simplicial

universe v

namespace HigherToposTheory.Examples.FreeCocompletionIdempotent

noncomputable section

/-! ### Helper: `Idem.{v}` is not idempotent complete in any universe `v` -/

private theorem walkingIdempotent_end_comm (a b :
    (SingleObj.star (ULift.{v} WalkingIdempotentEnd) : WalkingIdempotent.{v}) ⟶
      SingleObj.star (ULift.{v} WalkingIdempotentEnd)) : a ≫ b = b ≫ a := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl

private theorem not_isIdempotentComplete_idem : ¬ IsIdempotentComplete Idem.{v} := by
  intro h
  obtain ⟨R, hR⟩ := h (𝟙 Idem.{v})
  let F : Idem.{v}.HomotopyCategory ⥤ WalkingIdempotent.{v} :=
    Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv x)
      (fun f ↦ nerve.homEquiv f) (fun _ ↦ nerve.homEquiv_id _) (fun t ↦ nerve.homEquiv_comp t)
  let x := HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex X))
  let y := HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex Y))
  let i₀ : y ⟶ x := HomotopyCategory.homMk ((nerve.edgeMk i).map R)
  let r₀ : x ⟶ y := HomotopyCategory.homMk ((nerve.edgeMk r).map R)
  have hir : i₀ ≫ r₀ = 𝟙 y := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff i r (𝟙 Y)).2 i_comp_r
    have ht := HomotopyCategory.homMk_comp_homMk (t.map R)
    rw [nerve.edgeMk_id] at ht
    exact ht.trans ((congrArg HomotopyCategory.homMk (Edge.map_id (nerveVertex Y) R)).trans
      (HomotopyCategory.homMk_id _))
  have hri : r₀ ≫ i₀ = HomotopyCategory.homMk ((nerve.edgeMk e.{v}).map R) := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff r i e.{v}).2 r_comp_i
    exact HomotopyCategory.homMk_comp_homMk (t.map R)
  have hFe : F.map (HomotopyCategory.homMk ((nerve.edgeMk e.{v}).map R)) =
      𝟙 (SingleObj.star (ULift.{v} WalkingIdempotentEnd) : WalkingIdempotent.{v}) := by
    have h1 : F.map (HomotopyCategory.homMk ((nerve.edgeMk e.{v}).map R)) =
        F.map r₀ ≫ F.map i₀ := by
      rw [← hri]
      exact F.map_comp r₀ i₀
    have h2 : F.map i₀ ≫ F.map r₀ = 𝟙 (F.obj y) := by
      rw [← F.map_comp i₀ r₀, hir, F.map_id]
    exact h1.trans ((walkingIdempotent_end_comm _ _).trans h2)
  let ε : (SingleObj.star (ULift.{v} WalkingIdempotentEnd) : WalkingIdempotent.{v}) ⟶
      SingleObj.star (ULift.{v} WalkingIdempotentEnd) := ULift.up WalkingIdempotentEnd.idempotent
  have hEdgeVal : ((nerve.edgeMk e.{v}).map R).edge = ComposableArrows.mk₁ ε := by
    have h1 : idemToIdemPlus.{v}.app (op ⦋1⦌) (ComposableArrows.mk₁ ε) =
        ComposableArrows.mk₁ e.{v} := by
      rw [idemToIdemPlus, nerveMap_app_mk₁]; rfl
    change R.app (op ⦋1⦌) (ComposableArrows.mk₁ e.{v}) = ComposableArrows.mk₁ ε
    rw [← h1]
    exact ConcreteCategory.congr_hom (congr_app hR (op ⦋1⦌)) (ComposableArrows.mk₁ ε)
  have hVal : F.map (HomotopyCategory.homMk ((nerve.edgeMk e.{v}).map R)) = ε := by
    refine (Truncated.HomotopyCategory.lift_map_homMk _ _ _ _ _).trans ?_
    have h0 : R.app (op ⦋0⦌) (nerveVertex X) =
        nerveVertex (SingleObj.star (ULift.{v} WalkingIdempotentEnd)) :=
      nerveEquiv.injective (Subsingleton.elim _ _)
    have hCast : ∀ {u : Idem.{v} _⦋0⦌}
        (hu : u = nerveVertex (SingleObj.star (ULift.{v} WalkingIdempotentEnd)))
        (a : Edge u u), a.edge = ComposableArrows.mk₁ ε →
        nerve.homEquiv a.toTruncated = ε := by
      rintro u rfl a ha
      have ha' : a = nerve.edgeMk ε := Edge.ext ha
      rw [ha']
      exact nerve.homEquiv_edgeMk ε
    exact hCast h0 ((nerve.edgeMk e.{v}).map R) hEdgeVal
  have hEq : ε = 𝟙 (SingleObj.star (ULift.{v} WalkingIdempotentEnd) : WalkingIdempotent.{v}) :=
    hVal.symm.trans hFe
  exact (by decide : WalkingIdempotentEnd.idempotent ≠ .identity) (congrArg ULift.down hEq)

/-- Releveling isomorphism `(SSet.uliftFunctor.{1, 0}).obj Idem.{0} ≅ Idem.{1}`. -/
private def liftedIdemZeroIso :
    (SSet.uliftFunctor.{1, 0}).obj Idem.{0} ≅ Idem.{1} := by
  let up : WalkingIdempotent.{0} ⥤ WalkingIdempotent.{1} :=
    { obj := fun _ ↦ SingleObj.star _
      map := fun f ↦ ULift.up f.down
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  let down : WalkingIdempotent.{1} ⥤ WalkingIdempotent.{0} :=
    { obj := fun _ ↦ SingleObj.star _
      map := fun f ↦ ULift.up f.down
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  have hud : up ⋙ down = 𝟭 _ :=
    CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ by rfl)
  have hdu : down ⋙ up = 𝟭 _ :=
    CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ by rfl)
  exact NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ up
      invFun := fun x ↦ ULift.up (x ⋙ down)
      left_inv := fun x ↦ by
        apply ULift.ext
        let a : ComposableArrows WalkingIdempotent.{0} d.unop.len := x.down
        change (a ⋙ up) ⋙ down = a
        rw [CategoryTheory.Functor.assoc, hud, CategoryTheory.Functor.comp_id]
      right_inv := fun x ↦ by
        let a : ComposableArrows WalkingIdempotent.{1} d.unop.len := x
        change (a ⋙ down) ⋙ up = a
        rw [CategoryTheory.Functor.assoc, hdu, CategoryTheory.Functor.comp_id] })
    (by intros; rfl)

private theorem not_isIdempotentComplete_liftedIdem :
    letI : ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}).Quasicategory :=
      (quasicategory_ulift_iff Idem.{0}).2 inferInstance
    ¬ IsIdempotentComplete ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}) := by
  let : ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}).Quasicategory :=
    (quasicategory_ulift_iff Idem.{0}).2 inferInstance
  intro h
  have h1 : IsIdempotentComplete Idem.{1} :=
    admitsColimitsIndexedBy_idemShape_iff.1
      ((admitsColimitsIndexedBy_idemShape_iff.2 h).of_categoricalEquivalences
        (categoricalEquivalences.of_isIso liftedIdemZeroIso.hom))
  exact not_isIdempotentComplete_idem.{1} h1

private theorem not_categoricalEquivalence_of_not_complete {C P : SSet.{v}}
    [C.Quasicategory] [P.Quasicategory]
    (hC : ¬ IsIdempotentComplete C) (hP : IsIdempotentComplete P) (f : C ⟶ P) :
    ¬ categoricalEquivalences f := by
  intro hf
  obtain ⟨s, hs1, hs2⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨f, hs2, hs1⟩
  exact hC (admitsColimitsIndexedBy_idemShape_iff.1
    ((admitsColimitsIndexedBy_idemShape_iff.2 hP).of_categoricalEquivalences hs))

/-! ### Positive witnesses and negative control for HTT Example 5.3.6.6 -/

/-- The unlifted Yoneda embedding of `Δ[0]` exhibits `printedPresheaves Δ[0]` as
`P^{smallShapes}_⊥(Δ[0])`. -/
theorem point_printedYoneda_isRelativeFreeCocompletion :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{1}) smallShapes.{0, 1}
      (printedYonedaEmbedding (Δ[0] : SSet.{0})) :=
  isRelativeFreeCocompletion_printedYonedaEmbedding (Δ[0] : SSet.{0})

/-- The arbitrary-ambient-universe Yoneda embedding of `Δ[0]` in `SSet.{2}` exhibits
`PresheafAmbient.presheaves.{0, 2} Δ[0]` as `P^{smallShapes}_⊥(Δ[0])`. -/
theorem point_ambientYoneda_isRelativeFreeCocompletion :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{2}) smallShapes.{0, 2}
      (PresheafAmbient.yoneda.{0, 2} (Δ[0] : SSet.{0})) :=
  isRelativeFreeCocompletion_yoneda.{0, 2} (Δ[0] : SSet.{0})

/-- The unlifted Yoneda embedding of `Idem.{0}` exhibits `printedPresheaves Idem.{0}` as
`P^{smallShapes}_⊥(Idem.{0})` and is strictly nontrivial (not a categorical equivalence). -/
theorem idem_printedYoneda_isRelativeFreeCocompletion_nontrivial :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{1}) smallShapes.{0, 1}
      (printedYonedaEmbedding Idem.{0}) ∧
      ¬ categoricalEquivalences (printedYonedaEmbedding Idem.{0}) := by
  let : ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}).Quasicategory :=
    (quasicategory_ulift_iff Idem.{0}).2 inferInstance
  have hrel := isRelativeFreeCocompletion_printedYonedaEmbedding Idem.{0}
  have hIdemSmall : smallShapes.{0, 1} Idem.{1} := fun d ↦
    small_of_surjective (f := fun x : Idem.{0}.obj d ↦ liftedIdemZeroIso.hom.app d (ULift.up x))
      (fun y ↦ ⟨(liftedIdemZeroIso.inv.app d y).down,
        ConcreteCategory.congr_hom (congr_app liftedIdemZeroIso.inv_hom_id d) y⟩)
  have hComp : IsIdempotentComplete (printedPresheaves Idem.{0}) :=
    admitsColimitsIndexedBy_idemShape_iff.1 (fun _ hK d ↦ hrel.admits (hK ▸ hIdemSmall) d)
  exact ⟨hrel, not_categoricalEquivalence_of_not_complete not_isIdempotentComplete_liftedIdem
    hComp (printedYonedaEmbedding Idem.{0})⟩

/-- Negative control for Example 5.3.6.6: `𝟙 ((SSet.uliftFunctor.{1, 0}).obj Idem.{0})` does NOT
exhibit lifted `Idem.{0}` as `P^{smallShapes}_⊥(Idem.{0})`, because `Idem.{1}` is `0`-small yet
lifted `Idem.{0}` is not idempotent complete. -/
theorem id_liftedIdem_not_smallShapes_relativeFreeCocompletion :
    ¬ IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{1}) smallShapes.{0, 1}
      (𝟙 ((SSet.uliftFunctor.{1, 0}).obj Idem.{0})) := by
  let : ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}).Quasicategory :=
    (quasicategory_ulift_iff Idem.{0}).2 inferInstance
  intro h
  have hIdemSmall : smallShapes.{0, 1} Idem.{1} := fun d ↦
    small_of_surjective (f := fun x : Idem.{0}.obj d ↦ liftedIdemZeroIso.hom.app d (ULift.up x))
      (fun y ↦ ⟨(liftedIdemZeroIso.inv.app d y).down,
        ConcreteCategory.congr_hom (congr_app liftedIdemZeroIso.inv_hom_id d) y⟩)
  have hComp : IsIdempotentComplete ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}) :=
    admitsColimitsIndexedBy_idemShape_iff.1 (fun _ hK d ↦ h.admits (hK ▸ hIdemSmall) d)
  exact not_isIdempotentComplete_liftedIdem hComp

/-! ### Positive nontrivial witnesses for HTT Example 5.3.6.9 -/

/-- The same-universe idempotent completion of `Idem.{0}` in `SSet.{0}` exhibits `P^{{Idem}}_⊥(Idem)`
and is strictly nontrivial (not a categorical equivalence). -/
theorem sameUniverse_idem_relativeFreeCocompletion_nontrivial :
    ∃ (P : SSet.{0}) (f : Idem.{0} ⟶ P),
      IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{0}) idemShape.{0} f ∧
      IsIdempotentCompletion f ∧
      ¬ categoricalEquivalences f := by
  obtain ⟨P, f, hrel, _⟩ := exists_isRelativeFreeCocompletion_bot_idemShape Idem.{0}
  have hidem := ((isRelativeFreeCocompletion_bot_idemShape_iff_isIdempotentCompletion f).1 hrel).2
  let : P.Quasicategory := hrel.quasicategory
  exact ⟨P, f, hrel, hidem,
    not_categoricalEquivalence_of_not_complete not_isIdempotentComplete_idem.{0}
      hidem.isIdempotentComplete f⟩

/-- The universe-raised Yoneda idempotent completion `printedYonedaToIdempotentCompletion Idem.{0}`
exhibits `P^{{Idem}}_⊥` in `SSet.{1}` and is strictly nontrivial (not a categorical equivalence). -/
theorem printedYoneda_idem_relativeFreeCocompletion_nontrivial :
    IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{1}) idemShape.{1}
      (printedYonedaToIdempotentCompletion Idem.{0}) ∧
      ¬ categoricalEquivalences (printedYonedaToIdempotentCompletion Idem.{0}) := by
  let : ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}).Quasicategory :=
    (quasicategory_ulift_iff Idem.{0}).2 inferInstance
  have hidem := printedYonedaToIdempotentCompletion_isIdempotentCompletion Idem.{0}
  exact ⟨(isRelativeFreeCocompletion_bot_idemShape_iff_isIdempotentCompletion _).2
      ⟨inferInstance, hidem⟩,
    not_categoricalEquivalence_of_not_complete not_isIdempotentComplete_liftedIdem
      hidem.isIdempotentComplete _⟩

/-! ### Negative controls for HTT Example 5.3.6.9 -/

/-- `𝟙 Idem.{0}` does NOT exhibit `Idem.{0}` as `P^{{Idem}}_⊥(Idem.{0})`: `Idem.{0}` fails to be
idempotent complete. -/
theorem id_idem_not_relativeFreeCocompletion :
    ¬ IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{0}) idemShape.{0} (𝟙 Idem.{0}) := by
  intro h
  exact not_isIdempotentComplete_idem.{0}
    ((isRelativeFreeCocompletion_bot_idemShape_iff_isIdempotentCompletion _).1 h).2.isIdempotentComplete

/-- The endpoint inclusion `const 0 : Δ[0] ⟶ Δ[1]` does NOT exhibit `Δ[1]` as `P^{{Idem}}_⊥(Δ[0])`:
vertex `1` has no morphism to vertex `0` in `h(Δ[1])`, so retract density fails even though `Δ[1]`
is idempotent complete and `const 0` is fully faithful. -/
theorem constZero_interval_not_relativeFreeCocompletion :
    ¬ IsRelativeFreeCocompletion (⊥ : ObjectProperty SSet.{0}) idemShape.{0}
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  intro h
  have hidem := ((isRelativeFreeCocompletion_bot_idemShape_iff_isIdempotentCompletion _).1 h).2
  obtain ⟨x, ⟨r⟩⟩ := hidem.retractDense (stdSimplex.obj₀Equiv.symm 1)
  let F : (Δ[1] : SSet.{0}).HomotopyCategory ⥤ Fin 2 :=
    Truncated.HomotopyCategory.lift
      (fun v ↦ stdSimplex.obj₀Equiv v)
      (fun e ↦ homOfLE (by
        have hsrc := congrArg stdSimplex.obj₀Equiv e.src_eq
        have htgt := congrArg stdSimplex.obj₀Equiv e.tgt_eq
        rw [← hsrc, ← htgt]
        exact e.edge.down.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)))
      (fun _ ↦ rfl)
      (fun _ ↦ Subsingleton.elim _ _)
  have h01 : (1 : Fin 2) ≤ 0 := leOfHom (F.map r.i)
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) h01

end

end HigherToposTheory.Examples.FreeCocompletionIdempotent
