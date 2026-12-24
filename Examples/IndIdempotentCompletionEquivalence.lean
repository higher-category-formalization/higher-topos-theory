module

public import HigherToposTheory.Chapter5.IndIdempotentCompletionEquivalence

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter5.Filtered

/-!
# Examples for HTT Lemma 5.5.1.3

1. **Non-trivial positive witness (`isCategoricalEquivalence_indMap_idem`)**:
   The Yoneda idempotent completion `f : liftU(Idem) ⟶ idempotentCompletion Idem`
   satisfies `IsIdempotentCompletion f` while failing to be a categorical
   equivalence (`not_isCategoricalEquivalence_idemCompletion`), yet
   `indMap f ℵ₀` is a categorical equivalence by HTT Lemma 5.5.1.3.
2. **Negative control (`not_isCategoricalEquivalence_indMap_emptyToPoint`)**:
   The inclusion `∅ ⟶ Δ[0]` is fully faithful into an idempotent-complete target
   but fails retract density (`not_isIdempotentCompletion_emptyToPoint`), and
   `indMap (∅ ⟶ Δ[0]) ℵ₀` fails to be a categorical equivalence because
   `Ind_{ℵ₀}(∅)` has no vertices while `Ind_{ℵ₀}(Δ[0])` is inhabited.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

private def idemHoToWalking : Idem.{0}.HomotopyCategory ⥤ WalkingIdempotent.{0} :=
  Truncated.HomotopyCategory.lift
    (fun _ ↦ SingleObj.star _)
    (fun {x y} (e : Truncated.Edge (X := (truncation 2).obj Idem.{0}) x y) ↦
      ((Edge.ofTruncated (X := Idem.{0}) e).edge :
        ComposableArrows WalkingIdempotent.{0} 1).map' 0 1)
    (fun x ↦ (x : ComposableArrows WalkingIdempotent.{0} 0).map_id 0)
    (fun {_ _ _ e₀₁ e₁₂ e₀₂} h ↦ by
      have hc := Edge.CompStruct.ofTruncated (X := Idem.{0})
        (e₀₁ := Edge.ofTruncated (X := Idem.{0}) e₀₁)
        (e₁₂ := Edge.ofTruncated (X := Idem.{0}) e₁₂)
        (e₀₂ := Edge.ofTruncated (X := Idem.{0}) e₀₂) h
      have h01 : (Edge.ofTruncated (X := Idem.{0}) e₀₁).edge =
          (nerve WalkingIdempotent.{0}).δ 2 hc.simplex := hc.d₂.symm
      have h12 : (Edge.ofTruncated (X := Idem.{0}) e₁₂).edge =
          (nerve WalkingIdempotent.{0}).δ 0 hc.simplex := hc.d₀.symm
      have h02 : (Edge.ofTruncated (X := Idem.{0}) e₀₂).edge =
          (nerve WalkingIdempotent.{0}).δ 1 hc.simplex := hc.d₁.symm
      change ((Edge.ofTruncated (X := Idem.{0}) e₀₁).edge :
          ComposableArrows WalkingIdempotent.{0} 1).map' 0 1 ≫
        ((Edge.ofTruncated (X := Idem.{0}) e₁₂).edge :
          ComposableArrows WalkingIdempotent.{0} 1).map' 0 1 =
        ((Edge.ofTruncated (X := Idem.{0}) e₀₂).edge :
          ComposableArrows WalkingIdempotent.{0} 1).map' 0 1
      rw [h01, h12, h02]
      exact (hc.simplex.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        (homOfLE (by decide : (1 : Fin 3) ≤ 2))).symm)

/-- The canonical idempotent completion `liftU(Idem) ⟶ idempotentCompletion Idem`
is not itself a categorical equivalence, since `Idem` has an unsplit idempotent. -/
theorem not_isCategoricalEquivalence_idemCompletion :
    ¬ SimplicialMap.IsCategoricalEquivalence (printedYonedaToIdempotentCompletion Idem.{0}) := by
  intro hce
  let U := SSet.uliftFunctor.{1, 0}
  let f := printedYonedaToIdempotentCompletion Idem.{0}
  let : (U.obj Idem.{0}).Quasicategory := (quasicategory_ulift_iff Idem.{0}).2 inferInstance
  -- Lift `Idem.{1} ⟶ U.obj Idem.{0} ⟶ idempotentCompletion Idem.{0}` and split it in the target.
  let lowerIdem : WalkingIdempotent.{1} ⥤ WalkingIdempotent.{0} :=
    SingleObj.mapHom _ _ { toFun := fun x ↦ ULift.up x.down, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let dIdem : Idem.{1} ⟶ U.obj Idem.{0} :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ ULift.up (x ⋙ lowerIdem)
      naturality := by intros; rfl }
  obtain ⟨R, hR⟩ := isIdempotentComplete_idempotentCompletion Idem.{0} (dIdem ≫ f)
  -- Transport the splitting back to `WalkingIdempotent.{0}` along the homotopy equivalence.
  let := hce.isEquivalence_mapHomotopyCategory
  let eqv := (SSet.mapHomotopyCategory f).asEquivalence
  let T : (idempotentCompletion Idem.{0} : SSet.{1}).HomotopyCategory ⥤ WalkingIdempotent.{0} :=
    eqv.inverse ⋙ homotopyCategoryULiftDown.{1} Idem.{0} ⋙ idemHoToWalking
  -- Form the edges `i : Y → X`, `r : X → Y`, and `e = i ≫ r : X → X` in `IdemPlus.{1}`.
  let xIdem : Idem.{1} _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star _)
  let xPlus : IdemPlus.{1} _⦋0⦌ := ComposableArrows.mk₀ WalkingRetract.X
  let yPlus : IdemPlus.{1} _⦋0⦌ := ComposableArrows.mk₀ WalkingRetract.Y
  let edgeOf {C : Type 0} [Category.{1} C] {a b : C} (m : a ⟶ b) :
      Edge (X := nerve C) (ComposableArrows.mk₀ a) (ComposableArrows.mk₀ b) :=
    Edge.mk (X := nerve C) (ComposableArrows.mk₁ m : (nerve C) _⦋1⦌)
      (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  let e_idem : Edge xIdem xIdem :=
    edgeOf (C := WalkingIdempotent.{1}) (ULift.up WalkingIdempotentEnd.idempotent)
  let e_i : Edge yPlus xPlus := edgeOf WalkingRetract.i
  let e_r : Edge xPlus yPlus := edgeOf WalkingRetract.r
  let e_ri : Edge xPlus xPlus := edgeOf (WalkingRetract.r ≫ WalkingRetract.i)
  -- In `IdemPlus.{1}`, `r ≫ i = e_ri` and `i ≫ r = 𝟙 Y` via 2-simplices.
  have hir : HomotopyCategory.homMk e_i ≫ HomotopyCategory.homMk e_r =
      𝟙 (HomotopyCategory.mk yPlus) := by
    let σ : IdemPlus.{1} _⦋2⦌ :=
      ComposableArrows.mk₂ WalkingRetract.i WalkingRetract.r
    have hcomp : Edge.CompStruct e_i e_r (Edge.id yPlus) :=
      { simplex := σ
        d₂ := ComposableArrows.ext₁ rfl rfl (by
          change WalkingRetract.i = 𝟙 _ ≫ WalkingRetract.i ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id])
        d₀ := ComposableArrows.ext₁ rfl rfl (by
          change WalkingRetract.r = 𝟙 _ ≫ WalkingRetract.r ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id])
        d₁ := ComposableArrows.ext₁ rfl rfl (by
          change WalkingRetract.i ≫ WalkingRetract.r = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]
          exact WalkingRetract.i_comp_r) }
    exact (HomotopyCategory.homMk_comp_homMk hcomp).trans (HomotopyCategory.homMk_id yPlus)
  have hri : HomotopyCategory.homMk e_r ≫ HomotopyCategory.homMk e_i =
      HomotopyCategory.homMk e_ri := by
    let σ : IdemPlus.{1} _⦋2⦌ :=
      ComposableArrows.mk₂ WalkingRetract.r WalkingRetract.i
    have hcomp : Edge.CompStruct e_r e_i e_ri :=
      { simplex := σ
        d₂ := ComposableArrows.ext₁ rfl rfl (by
          change WalkingRetract.r = 𝟙 _ ≫ WalkingRetract.r ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id])
        d₀ := ComposableArrows.ext₁ rfl rfl (by
          change WalkingRetract.i = 𝟙 _ ≫ WalkingRetract.i ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id])
        d₁ := ComposableArrows.ext₁ rfl rfl (by
          change WalkingRetract.r ≫ WalkingRetract.i =
            𝟙 _ ≫ (WalkingRetract.r ≫ WalkingRetract.i) ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id]) }
    exact HomotopyCategory.homMk_comp_homMk hcomp
  have himg : Edge.map e_idem idemToIdemPlus.{1} = e_ri := by
    apply Edge.ext
    refine ComposableArrows.ext₁ rfl rfl ?_
    rfl
  -- Compute `(SSet.mapHomotopyCategory R ⋙ T).map` on `e_ri`.
  have hR_ri : (SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_ri) =
      (SSet.mapHomotopyCategory dIdem ⋙ SSet.mapHomotopyCategory f ⋙ T).map
        (HomotopyCategory.homMk e_idem) := by
    have h1 : (SSet.mapHomotopyCategory (idemToIdemPlus.{1} ≫ R) ⋙ T).map
          (HomotopyCategory.homMk e_idem) =
        (SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_ri) := by
      rw [← himg]
      rfl
    have h2 : (SSet.mapHomotopyCategory (idemToIdemPlus.{1} ≫ R) ⋙ T) =
        (SSet.mapHomotopyCategory (dIdem ≫ f) ⋙ T) := by rw [hR]
    have h3 : (SSet.mapHomotopyCategory (idemToIdemPlus.{1} ≫ R) ⋙ T).map
          (HomotopyCategory.homMk e_idem) =
        (SSet.mapHomotopyCategory (dIdem ≫ f) ⋙ T).map (HomotopyCategory.homMk e_idem) := by
      have := CategoryTheory.Functor.congr_hom h2 (HomotopyCategory.homMk e_idem)
      simpa using this
    exact h1.symm.trans h3
  -- Evaluate `(SSet.mapHomotopyCategory f ⋙ eqv.inverse)` via `eqv.unitIso`.
  let xU : (U.obj Idem.{0}).HomotopyCategory :=
    (SSet.mapHomotopyCategory dIdem).obj (HomotopyCategory.mk xIdem)
  let uIso : SingleObj.star (ULift.{0} WalkingIdempotentEnd) ≅
      SingleObj.star (ULift.{0} WalkingIdempotentEnd) :=
    (homotopyCategoryULiftDown.{1} Idem.{0} ⋙ idemHoToWalking).mapIso (eqv.unitIso.app xU)
  have huId : (uIso.hom : ULift.{0} WalkingIdempotentEnd).down = WalkingIdempotentEnd.identity := by
    have hinv : (uIso.hom ≫ uIso.inv : ULift.{0} WalkingIdempotentEnd).down =
        WalkingIdempotentEnd.identity := congrArg ULift.down uIso.hom_inv_id
    change (uIso.inv : ULift.{0} WalkingIdempotentEnd).down *
        (uIso.hom : ULift.{0} WalkingIdempotentEnd).down = WalkingIdempotentEnd.identity at hinv
    generalize ha : (uIso.hom : ULift.{0} WalkingIdempotentEnd).down = a at hinv ⊢
    generalize hb : (uIso.inv : ULift.{0} WalkingIdempotentEnd).down = b at hinv
    cases a <;> cases b <;> cases hinv; rfl
  have hnat := congrArg (homotopyCategoryULiftDown.{1} Idem.{0} ⋙ idemHoToWalking).map
    (eqv.unitIso.hom.naturality ((SSet.mapHomotopyCategory dIdem).map (HomotopyCategory.homMk e_idem)))
  simp only [CategoryTheory.Functor.map_comp] at hnat
  have hbase : ((homotopyCategoryULiftDown.{1} Idem.{0} ⋙ idemHoToWalking).map
      ((SSet.mapHomotopyCategory dIdem).map (HomotopyCategory.homMk e_idem)) :
      ULift.{0} WalkingIdempotentEnd).down = WalkingIdempotentEnd.idempotent := by
    change (idemHoToWalking.map
      ((homotopyCategoryULiftDown.{1} Idem.{0}).map
        (HomotopyCategory.homMk (Edge.map e_idem dIdem))) :
      ULift.{0} WalkingIdempotentEnd).down = WalkingIdempotentEnd.idempotent
    rw [homotopyCategoryULiftDown_map]
    rfl
  have hTe : ((SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_ri) :
      ULift.{0} WalkingIdempotentEnd).down = WalkingIdempotentEnd.idempotent := by
    rw [hR_ri]
    have hnat' := congrArg ULift.down hnat
    change (uIso.hom : ULift.{0} WalkingIdempotentEnd).down *
        ((homotopyCategoryULiftDown.{1} Idem.{0} ⋙ idemHoToWalking).map
          ((SSet.mapHomotopyCategory dIdem).map (HomotopyCategory.homMk e_idem)) :
          ULift.{0} WalkingIdempotentEnd).down =
      ((SSet.mapHomotopyCategory dIdem ⋙ SSet.mapHomotopyCategory f ⋙ T).map
        (HomotopyCategory.homMk e_idem) : ULift.{0} WalkingIdempotentEnd).down *
        (uIso.hom : ULift.{0} WalkingIdempotentEnd).down at hnat'
    rw [huId, hbase] at hnat'
    change WalkingIdempotentEnd.idempotent =
        ((SSet.mapHomotopyCategory dIdem ⋙ SSet.mapHomotopyCategory f ⋙ T).map
          (HomotopyCategory.homMk e_idem) : ULift.{0} WalkingIdempotentEnd).down * 1 at hnat'
    rw [mul_one] at hnat'
    exact hnat'.symm
  -- Now `a = T(R(i))` and `b = T(R(r))` satisfy `a * b = idempotent` and `b * a = identity`, impossible.
  generalize ha : ((SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_i) :
      ULift.{0} WalkingIdempotentEnd).down = a
  generalize hb : ((SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_r) :
      ULift.{0} WalkingIdempotentEnd).down = b
  have hab : a * b = WalkingIdempotentEnd.idempotent := by
    have h1 := congrArg (fun m ↦ ((SSet.mapHomotopyCategory R ⋙ T).map m :
      ULift.{0} WalkingIdempotentEnd).down) hri
    rw [CategoryTheory.Functor.map_comp, hTe] at h1
    change ((SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_i) :
        ULift.{0} WalkingIdempotentEnd).down *
      ((SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_r) :
        ULift.{0} WalkingIdempotentEnd).down = WalkingIdempotentEnd.idempotent at h1
    rwa [ha, hb] at h1
  have hba : b * a = WalkingIdempotentEnd.identity := by
    have h1 := congrArg (fun m ↦ ((SSet.mapHomotopyCategory R ⋙ T).map m :
      ULift.{0} WalkingIdempotentEnd).down) hir
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h1
    change ((SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_r) :
        ULift.{0} WalkingIdempotentEnd).down *
      ((SSet.mapHomotopyCategory R ⋙ T).map (HomotopyCategory.homMk e_i) :
        ULift.{0} WalkingIdempotentEnd).down = WalkingIdempotentEnd.identity at h1
    rwa [ha, hb] at h1
  cases a <;> cases b <;> cases hab <;> cases hba

/-- Non-trivial positive witness for HTT Lemma 5.5.1.3: although the idempotent
completion map `liftU(Idem) ⟶ idempotentCompletion Idem` is not a categorical
equivalence, its `Ind_{ℵ₀}`-induced functor is a categorical equivalence. -/
theorem isCategoricalEquivalence_indMap_idem :
    let : ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}).Quasicategory :=
      (quasicategory_ulift_iff Idem.{0}).2 inferInstance
    SimplicialMap.IsCategoricalEquivalence
      (indMap (printedYonedaToIdempotentCompletion Idem.{0})
        Cardinal.aleph0.{0} Cardinal.isRegular_aleph0) := by
  let : ((SSet.uliftFunctor.{1, 0}).obj Idem.{0}).Quasicategory :=
    (quasicategory_ulift_iff Idem.{0}).2 inferInstance
  exact isCategoricalEquivalence_indMap_of_isIdempotentCompletion
    (printedYonedaToIdempotentCompletion_isIdempotentCompletion Idem.{0})
    Cardinal.aleph0.{0} Cardinal.isRegular_aleph0

/-- The empty simplicial set realized as the bottom subcomplex of `Δ[0]`. -/
abbrev emptySSet : SSet.{0} := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})

/-- The empty simplicial set is vacuously a quasicategory. -/
theorem emptySSet_quasicategory : emptySSet.Quasicategory := by
  refine SSet.quasicategory_of_hasLiftingProperty emptySSet terminalIsTerminal ?_
  intro n i h0 hn
  refine ⟨fun {f g} _ ↦ ?_⟩
  let v : (Λ[n, i] : SSet.{0}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, by
      change Set.range ⇑(stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))) ∪
          {i} ≠ Set.univ
      intro huniv
      have hmem : Fin.last n ∈ Set.range
          ⇑(stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))) ∪ {i} := by
        rw [huniv]
        trivial
      rcases hmem with ⟨k, hk⟩ | hlast
      · have h0last : (0 : Fin (n + 1)) = Fin.last n := by
          simpa [stdSimplex.obj₀Equiv, stdSimplex.asOrderHom] using hk
        exact (ne_of_lt (lt_trans h0 hn)) h0last
      · exact (ne_of_lt hn) hlast.symm⟩
  exact (f.app (op ⦋0⦌) v).2.elim

/-- The inclusion `∅ ⟶ Δ[0]` is not an idempotent completion (it fails retract density). -/
theorem not_isIdempotentCompletion_emptyToPoint :
    ¬ IsIdempotentCompletion (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι := by
  intro h
  obtain ⟨x, _⟩ := h.retractDense (stdSimplex.obj₀Equiv.symm 0)
  exact x.2

/-- Negative control for HTT Lemma 5.5.1.3: without retract density, the induced
functor `Ind_{ℵ₀}(∅) ⟶ Ind_{ℵ₀}(Δ[0])` is not a categorical equivalence because
`Ind_{ℵ₀}(∅)` has no vertices while `Ind_{ℵ₀}(Δ[0])` is inhabited. -/
theorem not_isCategoricalEquivalence_indMap_emptyToPoint :
    let : emptySSet.Quasicategory := emptySSet_quasicategory
    ¬ SimplicialMap.IsCategoricalEquivalence
      (indMap ((⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι : emptySSet ⟶ Δ[0])
        Cardinal.aleph0.{0} Cardinal.isRegular_aleph0) := by
  dsimp only
  let : emptySSet.Quasicategory := emptySSet_quasicategory
  intro hce
  let f := indMap ((⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι : emptySSet ⟶ Δ[0])
    Cardinal.aleph0.{0} Cardinal.isRegular_aleph0
  let := hce.isEquivalence_mapHomotopyCategory
  let y : (indObjects (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} : SSet.{1}) _⦋0⦌ :=
    (indYonedaEmbedding (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} Cardinal.isRegular_aleph0).app
      (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0))
  let X := (SSet.mapHomotopyCategory f).asEquivalence.inverse.obj (HomotopyCategory.mk y)
  let F := (HomotopyCategory.objEquiv X).val
  have hFilt : IsKappaFiltered
      (pullback pointedSpacesProjection (printedPresheafMap emptySSet F)).op
      Cardinal.aleph0.{0} :=
    (mem_indObjects_obj_zero emptySSet Cardinal.aleph0.{0} F).1
      (HomotopyCategory.objEquiv X).property
  let E₁ : SSet.{1} := ((⊥ : (Δ[0] : SSet.{1}).Subcomplex) : SSet.{1})
  have hEmptyCard : HasCardinalLT E₁.N Cardinal.aleph0.{0} := by
    have hE : IsEmpty E₁.N := ⟨fun a ↦ by
      rcases a with ⟨@⟨_, s⟩, _⟩
      exact s.2⟩
    rw [HasCardinalLT]
    simp [Cardinal.mk_eq_zero, Cardinal.aleph0_pos]
  let emptyMap : E₁ ⟶ (pullback pointedSpacesProjection (printedPresheafMap emptySSet F)).op :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ x.2.elim
      naturality := by intro _ _ _; ext x; exact x.2.elim }
  let : ((pullback pointedSpacesProjection (printedPresheafMap emptySSet F)).op).Quasicategory :=
    ((isKappaFiltered_iff_shared _ _).1 hFilt).1
  obtain ⟨u⟩ := (isKappaFiltered_iff_nonempty_simplicialUndercategory _
    Cardinal.isRegular_aleph0).1 hFilt hEmptyCard emptyMap
  let v := (simplicialUndercategoryProjection emptyMap).app (op ⦋0⦌) u
  let w := (pullback.snd pointedSpacesProjection (printedPresheafMap emptySSet F)).app
    (op ⦋0⦌) v
  exact w.down.2

end

end HigherToposTheory.Examples
