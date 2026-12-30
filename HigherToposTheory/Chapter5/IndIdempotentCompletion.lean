module

public import HigherToposTheory.Chapter5.IndKanExtension
public import HigherToposTheory.Chapter5.IdempotentCompletion
public import HigherToposTheory.Chapter2.RightMappingSpaces
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import LeanFormalizations.Quasicategories.KanReplacement
import HigherToposTheory.Chapter5.FilteredRepresentableColimitRetracts
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import HigherToposTheory.Chapter5.SmallFilteredIdempotentCompleteness
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.IndAmbientCones
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Idempotent completion via Ind-objects (HTT Corollary 5.4.3.5)

[HTT Corollary 5.4.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=448)
(April 9, 2017, printed p. 430). Given uncountable regular cardinals `κ < τ` and a
`τ`-small quasicategory `C` with essentially `κ`-small morphism spaces, the
Ind-Yoneda map `indYonedaEmbedding C τ hτ : L(C) ⟶ Ind_τ(C)` realizes `Ind_τ(C)`
as the idempotent completion of `L(C)`.

As an immediate consequence, when `C` is already idempotent complete,
`indYonedaEmbedding C τ hτ` is a categorical equivalence; in particular, for any
small idempotent-complete quasicategory `C` and any cardinal lower bound `κ₀`,
there exists an uncountable regular cardinal `τ ≥ κ₀` such that
`indYonedaEmbedding C τ hτ` is a categorical equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd IsKappaSmall
  toKanHomotopyCategory quasicategory_ulift_iff)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem small_idem_any : FunctorToTypes.Small.{w} (Idem.{u}) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let arrows (s : ComposableArrows WalkingIdempotent.{u} n)
        (i j : Fin (n + 1)) (h : i ≤ j) : WalkingIdempotentEnd :=
      (s.map (homOfLE h) : ULift WalkingIdempotentEnd).down
    refine small_of_injective (f := arrows) ?_
    intro s t h
    refine CategoryTheory.Functor.hext (fun _ ↦ Subsingleton.elim _ _) ?_
    intro i j f
    apply heq_of_eq
    exact ULift.ext (congrFun (congrFun (congrFun h i) j) (leOfHom f))

/-- **HTT Remark 5.3.1.10 (size-bounded form).** Any quasicategory having small
`κ`-filtered colimits for a regular cardinal `κ` is idempotent complete. -/
theorem HasSmallKappaFilteredColimits.isIdempotentComplete
    {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ) :
    IsIdempotentComplete C := by
  let : C.Quasicategory := hC.quasicategory
  intro F
  let : FunctorToTypes.Small.{w} (Idem.{u}) := small_idem_any.{u, w}
  exact (idempotent_extends_iff_hasColimit F).2
    (hC.exists_colimit (isKappaFiltered_idem hC.isRegular) F)

/-- **HTT Corollary 5.4.3.5.** Given uncountable regular cardinals `κ < τ` and a
`τ`-small quasicategory `C` with essentially `κ`-small right mapping spaces, the
Ind-Yoneda map `indYonedaEmbedding C τ hτReg` realizes `indObjects C τ` as an
idempotent completion of `(SSet.uliftFunctor.{u + 1, u}).obj C`. -/
theorem isIdempotentCompletion_indYonedaEmbedding
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (hκReg : κ.IsRegular) (hτReg : τ.IsRegular)
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    (hC : IsKappaSmall C τ)
    (hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y))) :
    IsIdempotentCompletion (indYonedaEmbedding C τ hτReg) where
  isFullyFaithful := indYonedaEmbedding_isFullyFaithful C τ hτReg
  isIdempotentComplete := (hasSmallKappaFilteredColimits_indObjects C hτReg).isIdempotentComplete
  retractDense X := by
    let : Fact κ.IsRegular := ⟨hκReg⟩
    let : Fact τ.IsRegular := ⟨hτReg⟩
    let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (indObjects C τ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    let K := printedYonedaDensityIndex C X.val
    let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C X.val
    have hK : IsKappaFiltered K τ :=
      (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
        ((mem_indObjects_obj_zero C τ X.val).1 X.property)
    obtain ⟨c, ⟨r⟩⟩ := exists_retract_printedYoneda_of_filteredColimit_small
      hκ hκτ hC hMap hK
      (PointwiseKanExtension.linkProjection (printedYonedaEmbedding C) (SSet.const X.val))
      (printedYonedaDensityCone C X.val)
      (printedYonedaDensityCone_diagram C X.val)
      (isColimitDiagram_printedYonedaDensityCone C X.val)
    have hApex : SSet.yonedaEquiv
        (simplicialRightConePoint.app K ≫ printedYonedaDensityCone C X.val) = X.val := by
      rw [printedYonedaDensityCone_apex C X.val, SSet.yonedaEquiv_const]
    have r' : Retract (HomotopyCategory.mk X.val)
        (HomotopyCategory.mk (printedYonedaVertex c)) :=
      hApex ▸ r
    let F := SSet.mapHomotopyCategory (indObjects C τ).ι
    obtain ⟨hFF⟩ :=
      (isFullyFaithful_fullSubcategory_ι (C := printedPresheaves C)
        (fun F ↦ IsIndObject C τ (HomotopyCategory.objEquiv F))).ordinary
    let uc : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ := ULift.up c
    have hObjX : F.obj (HomotopyCategory.mk X) = HomotopyCategory.mk X.val :=
      SSet.mapHomotopyCategory_obj_mk (indObjects C τ).ι X
    have hObjC : F.obj (HomotopyCategory.mk
          ((indYonedaEmbedding C τ hτReg).app (op ⦋0⦌) uc)) =
        HomotopyCategory.mk (printedYonedaVertex c) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (indYonedaEmbedding_ι C τ hτReg) (op ⦋0⦌)) uc
      exact congrArg HomotopyCategory.mk h
    let i_hom : HomotopyCategory.mk X ⟶
        HomotopyCategory.mk ((indYonedaEmbedding C τ hτReg).app (op ⦋0⦌) uc) :=
      hFF.preimage (eqToHom hObjX ≫ r'.i ≫ eqToHom hObjC.symm)
    let p_hom : HomotopyCategory.mk ((indYonedaEmbedding C τ hτReg).app (op ⦋0⦌) uc) ⟶
        HomotopyCategory.mk X :=
      hFF.preimage (eqToHom hObjC ≫ r'.r ≫ eqToHom hObjX.symm)
    refine ⟨uc, ⟨⟨i_hom, p_hom, hFF.map_injective ?_⟩⟩⟩
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      hFF.map_preimage, hFF.map_preimage]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc r'.i, r'.retract, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- An idempotent completion whose source is already idempotent complete is a
categorical equivalence (from HTT Proposition 5.1.4.9). -/
theorem IsIdempotentCompletion.categoricalEquivalences_of_isIdempotentComplete
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (hf : IsIdempotentCompletion f) (hA : IsIdempotentComplete A) :
    SSet.categoricalEquivalences f := by
  have hPreA : SSet.categoricalEquivalences ((pre f).app A) :=
    (isCategoricalEquivalence_pre_idempotentCompletion f hf.isFullyFaithful
      hf.isIdempotentComplete hA hf.retractDense).categoricalEquivalences
  have hPreB : SSet.categoricalEquivalences ((pre f).app B) :=
    (isCategoricalEquivalence_pre_idempotentCompletion f hf.isFullyFaithful
      hf.isIdempotentComplete hf.isIdempotentComplete hf.retractDense).categoricalEquivalences
  let : ((ihom A).obj A).Quasicategory := functorSimplicialSet_quasicategory A A
  let : ((ihom B).obj A).Quasicategory := functorSimplicialSet_quasicategory B A
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  let : ((ihom B).obj B).Quasicategory := functorSimplicialSet_quasicategory B B
  have hEssA := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
    ((pre f).app A)).1 hPreA).1
  obtain ⟨g₀, ⟨eA⟩⟩ := hEssA.mem_essImage (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A A (𝟙 A)))
  let g : B ⟶ A := (SSet.functionSpaceVertexEquiv B A).symm (HomotopyCategory.objEquiv g₀)
  have hg₀ : HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B A g) = g₀ := by
    dsimp only [g]
    rw [Equiv.apply_symm_apply]
    exact HomotopyCategory.objEquiv.symm_apply_apply g₀
  have hfg : AreHomotopic (f ≫ g) (𝟙 A) := by
    apply (areHomotopic_iff_nonempty_iso (f ≫ g) (𝟙 A)).2
    have hPreEq : (SSet.mapHomotopyCategory ((pre f).app A)).obj
        (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B A g)) =
        HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A A (f ≫ g)) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      rfl
    exact ⟨eqToIso hPreEq.symm ≪≫ (SSet.mapHomotopyCategory ((pre f).app A)).mapIso (eqToIso hg₀) ≪≫ eA⟩
  have hgf : AreHomotopic (g ≫ f) (𝟙 B) := by
    have hComp : AreHomotopic (f ≫ (g ≫ f)) (f ≫ 𝟙 B) := by
      rw [← Category.assoc, Category.comp_id]
      simpa only [Category.id_comp] using hfg.comp_right f
    obtain ⟨eComp⟩ := (areHomotopic_iff_nonempty_iso (f ≫ (g ≫ f)) (f ≫ 𝟙 B)).1 hComp
    obtain ⟨hPreFF⟩ := ((SimplicialMap.isGeometricEquivalence_iff ((pre f).app B)).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hPreB)).1.ordinary
    have hPreEq1 : (SSet.mapHomotopyCategory ((pre f).app B)).obj
        (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B B (g ≫ f))) =
        HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A B (f ≫ (g ≫ f))) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      rfl
    have hPreEq2 : (SSet.mapHomotopyCategory ((pre f).app B)).obj
        (HomotopyCategory.mk (SSet.functionSpaceVertexEquiv B B (𝟙 B))) =
        HomotopyCategory.mk (SSet.functionSpaceVertexEquiv A B (f ≫ 𝟙 B)) := by
      rw [SSet.mapHomotopyCategory_obj_mk]
      rfl
    exact (areHomotopic_iff_nonempty_iso (g ≫ f) (𝟙 B)).2
      ⟨hPreFF.preimageIso (eqToIso hPreEq1 ≪≫ eComp ≪≫ eqToIso hPreEq2.symm)⟩
  exact (SSet.categoricalEquivalences_iff_exists_inverse f).2
    ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hfg,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hgf⟩

/-- Idempotent completeness is invariant under the one-step universe lift. -/
theorem isIdempotentComplete_ulift_iff (C : SSet.{u}) [C.Quasicategory] :
    IsIdempotentComplete ((SSet.uliftFunctor.{u + 1, u}).obj C) ↔ IsIdempotentComplete C := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let e : L.obj Idem.{u} ≅ Idem.{u + 1} := liftedIdemIso.{u + 1, u}
  constructor
  · intro hL F
    apply (idempotent_extends_iff_hasColimit F).2
    obtain ⟨cL, hcL, hcLCol⟩ := (idempotent_extends_iff_hasColimit (e.inv ≫ L.map F)).1 (hL _)
    let c' : simplicialRightCone (L.obj Idem.{u}) ⟶ L.obj C :=
      simplicialRightConeFunctor.map e.hom ≫ cL
    let c₀ : simplicialRightCone Idem.{u} ⟶ C := IndAmbient.descendCone.{u, u + 1} c'
    refine ⟨c₀, ?_, ?_⟩
    · apply ff.map_injective
      change L.map (simplicialRightConeDiagram.app Idem.{u} ≫ c₀) = L.map F
      rw [← IndAmbient.liftCone_diagram, IndAmbient.liftCone_descendCone]
      change simplicialJoinInl (L.obj Idem.{u}) Δ[0] ≫
        simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Δ[0]) ≫ cL = L.map F
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
      change e.hom ≫ simplicialJoinInl Idem.{u + 1} Δ[0] ≫ cL = L.map F
      rw [hcL, Iso.hom_inv_id_assoc]
    · rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1}, IndAmbient.liftCone_descendCone]
      exact ((isCofinal_of_isIso e.hom).isColimitDiagram_reindex_iff cL).2 hcLCol
  · intro hC F
    apply (idempotent_extends_iff_hasColimit F).2
    let F₀ : Idem.{u} ⟶ C := ff.preimage (e.hom ≫ F)
    have hF₀ : L.map F₀ = e.hom ≫ F := ff.map_preimage _
    obtain ⟨c₀, hc₀, hc₀Col⟩ := (idempotent_extends_iff_hasColimit F₀).1 (hC F₀)
    let c₀' : simplicialRightCone Idem.{u} ⟶ C := c₀
    refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c₀', ?_, ?_⟩
    · change simplicialRightConeDiagram.app Idem.{u + 1} ≫
        simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c₀' = F
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, CategoryTheory.Functor.id_map,
        Category.assoc, IndAmbient.liftCone_diagram]
      change e.inv ≫ L.map (simplicialJoinInl Idem.{u} Δ[0] ≫ c₀) = F
      rw [hc₀, hF₀, Iso.inv_hom_id_assoc]
    · exact ((isCofinal_of_isIso e.inv).isColimitDiagram_reindex_iff _).2
        ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀').2 hc₀Col)

/-- **HTT Corollary 5.4.3.5 (idempotent-complete specialization).** Under the size
hypotheses of Corollary 5.4.3.5, if `C` is already idempotent complete then
`indYonedaEmbedding C τ hτReg` is a categorical equivalence. -/
theorem categoricalEquivalences_indYonedaEmbedding_of_isIdempotentComplete
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (hκReg : κ.IsRegular) (hτReg : τ.IsRegular)
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    (hC : IsKappaSmall C τ)
    (hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)))
    (hIdem : IsIdempotentComplete C) :
    SSet.categoricalEquivalences (indYonedaEmbedding C τ hτReg) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  let : (indObjects C τ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  exact (isIdempotentCompletion_indYonedaEmbedding hκReg hτReg hκ hκτ hC hMap).categoricalEquivalences_of_isIdempotentComplete
    ((isIdempotentComplete_ulift_iff C).2 hIdem)

/-- For any small idempotent-complete quasicategory `C : SSet.{u}` and any cardinal
lower bound `κ₀ : Cardinal.{u}`, there exists an uncountable regular cardinal `τ ≥ κ₀`
such that `indYonedaEmbedding C τ hτ : L(C) ⟶ Ind_τ(C)` is a categorical equivalence. -/
theorem exists_regular_categoricalEquivalences_indYonedaEmbedding
    (C : SSet.{u}) [C.Quasicategory] (κ₀ : Cardinal.{u})
    (hIdem : IsIdempotentComplete C) :
    ∃ (τ : Cardinal.{u}) (hτ : τ.IsRegular),
      κ₀ ≤ τ ∧ Cardinal.aleph0 < τ ∧
      SSet.categoricalEquivalences (indYonedaEmbedding C τ hτ) := by
  let μMap : Cardinal.{u} :=
    ⨆ p : C _⦋0⦌ × C _⦋0⦌, Cardinal.mk (HigherToposTheory.rightMappingSpace p.1 p.2).N
  let μ : Cardinal.{u} := max (max Cardinal.aleph0.{u} κ₀) (max (Cardinal.mk C.N) μMap)
  let κ : Cardinal.{u} := Order.succ μ
  let τ : Cardinal.{u} := Order.succ κ
  have hAlephLe : Cardinal.aleph0.{u} ≤ μ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hκReg : κ.IsRegular := Cardinal.isRegular_succ hAlephLe
  have hκAleph : Cardinal.aleph0.{u} < κ := lt_of_le_of_lt hAlephLe (Order.lt_succ μ)
  have hκτ : κ < τ := Order.lt_succ κ
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_of_lt hκAleph)
  have hκ₀τ : κ₀ ≤ τ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (Order.le_succ μ) (Order.le_succ κ))
  have hC : IsKappaSmall C τ := by
    rw [IsKappaSmall, hasCardinalLT_iff_cardinal_mk_lt]
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
      (lt_trans (Order.lt_succ μ) hκτ)
  have hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y)) := by
    intro x y
    refine ⟨HigherToposTheory.rightMappingSpace x y, rightMappingSpace_kanComplex x y, ?_,
      ⟨Iso.refl _⟩⟩
    rw [IsKappaSmall, hasCardinalLT_iff_cardinal_mk_lt]
    have hle : Cardinal.mk (HigherToposTheory.rightMappingSpace x y).N ≤ μMap :=
      le_ciSup Cardinal.bddAbove_of_small (x, y)
    exact lt_of_le_of_lt (le_trans hle (le_trans (le_max_right _ _) (le_max_right _ _)))
      (Order.lt_succ μ)
  exact ⟨τ, hτReg, hκ₀τ, lt_trans hκAleph hκτ,
    categoricalEquivalences_indYonedaEmbedding_of_isIdempotentComplete
      hκReg hτReg hκAleph hκτ hC hMap hIdem⟩

end

end HigherToposTheory
