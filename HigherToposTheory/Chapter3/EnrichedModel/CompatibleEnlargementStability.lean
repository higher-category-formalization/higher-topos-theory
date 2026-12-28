module

public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftCofibrations
public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleInjectiveReplacement
public import HigherToposTheory.Chapter3.EnrichedModel.LargeLocalizedDiagram
public import HigherToposTheory.Chapter3.EnrichedModel.TransportedLocalizationInterval
public import HigherToposTheory.Chapter1.HomotopyLimitFilteredColimits

import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter1.DiagramGoodCellIntersections
import HigherToposTheory.Chapter1.DiagramCompactPushouts
import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGeneratorSizes
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedPresentability
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedSmallGeneration
import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences
import HigherToposTheory.Chapter3.EnrichedModel.ChangeOfBaseQuillen
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.SmallObject.Iteration.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Elements

/-!
# Small homotopy-limit stability rank for compatible same-model enlargements

For [HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923)
(April 9, 2017, printed p. 905; Hub `#3707`), arbitrary universe enlargements `(S, S', J)` of
excellent model categories do not preserve the small stability rank `hstab` of
`IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit`: the printed proof instead
enlarges the universe of the *same* presented combinatorial model category `S` while keeping its
original small presentation data.

This module formalizes the small-rank stability side (`hstab`) for any **compatible same-model
enlargement** via a shared-small-core model presentation (following Low, *Universes for category
theory*, §3, and *The heart of a combinatorial model category*, Remark 5.15), generalizing
`KanSmallStabilityCardinal.lean` from Kan–Quillen simplicial sets to arbitrary excellent
Cartesian model categories:

1. **General small-rank homotopy-limit stability**
   (`exists_isHomotopyLimit_stable_cardinalFiltered_of_smallRank`,
   `exists_isHomotopyLimit_topCone_stable_of_smallRank`): for any combinatorial model category
   `M'` in universe `max w v` whose local presentability rank, generating trivial-cofibration
   endpoint presentability rank, and weak-equivalence filtered-colimit stability rank are all
   bounded by `Cardinal.lift.{v, w}` of `w`-small cardinals, homotopy limit cones indexed by any
   `w`-small shape `K₀` (or `topCone` over `Aᵒᵖ` for `A : Type w`) admit a `w`-small stability
   threshold `κ_stab : Cardinal.{w}`.
2. **Shared-small-core presentable enlargement** (`SharedSmallCore`): a fully faithful,
   `w`-small-cocontinuous functor `F : C ⥤ C'` carrying a `w`-small `σ₀`-presentable strong
   generator of `C` to a `Cardinal.lift.{v, w} σ₀`-presentable strong generator of `C'`. It
   preserves and reflects `Cardinal.lift`-presentability, hits every
   `Cardinal.lift`-presentable object/arrow in its essential image, keeps its essential image
   closed under `w`-small colimits and `Cardinal.lift`-length small object iterations, and lifts
   automatically along `changeBaseLift.{w, v} J : EnrichedCat S ⥤ EnrichedCat S'`.
3. **Compatible same-model enlargement** (`CompatibleModelEnlargement`): an excellent Cartesian
   enlargement `(S, S', J)` with `SharedSmallCore J` and shared `w`-small generating sets
   `(I₀, J₀)` whose `J`-images generate the cofibrations and trivial cofibrations of `S'`. From
   this we prove:
   - `J` preserves cofibrations and trivial cofibrations, preserves and reflects fibrations,
     trivial fibrations, and weak equivalences, preserves fibrant objects and very good cylinders,
     and induces a fully faithful functor on homotopy categories;
   - `changeBaseLift.{w, v} J` preserves enriched cofibrations and preserves and reflects
     enriched weak equivalences;
   - `EnrichedCat S'` admits `w`-small-presentable generating trivial cofibrations
     (`CompatibleModelEnlargement.exists_smallPresentable_trivialGenerators_enrichedCat`);
   - `CompatibleModelEnlargement.exists_small_stabilityCardinal` discharges the `hstab`
     hypothesis of `IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit` and
     `IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_of_interval`, leaving only
     the disjoint `hlift` input.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty Opposite ConcreteCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Cardinal.SharplyLT
open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT
open HigherToposTheory.WeakExponentialLimit
open HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w v u u' a

attribute [local instance] enrichedCategory

abbrev cardinalIterationOrderBot.{t} (κ : Cardinal.{t}) [Fact κ.IsRegular] :
    OrderBot κ.ord.ToType :=
  letI := Cardinal.nonempty_ord_toType (Fact.out : κ.IsRegular).ne_zero
  WellFoundedLT.toOrderBot _

private theorem essentiallySmall_of_small.{t} {J : Type t} [SmallCategory J] :
    EssentiallySmall.{t} J :=
  ⟨J, inferInstance, ⟨CategoryTheory.Equivalence.refl⟩⟩

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: General `w`-small-rank homotopy-limit stability in universe `max w v` -/

section SmallRankStability

/-- Whiskering a cone along an equivalence of indexing categories preserves `IsHomotopyLimit`. -/
theorem isHomotopyLimit_whisker_of_equivalence_lift
    {M : Type u'} [Category.{v} M] [ModelCategory M]
    {K₁ K₂ : Type*} [Category K₁] [Category K₂]
    [HasLimitsOfShape K₁ M] [HasLimitsOfShape K₂ M]
    (eqv : K₂ ≌ K₁) (F : K₁ ⥤ M) (s : Cone F)
    (h : IsHomotopyLimit s) : IsHomotopyLimit (s.whisker eqv.functor) := by
  obtain ⟨R, hR⟩ := h
  have hRf : IsInjectivelyFibrant (eqv.functor ⋙ R.diagram) := fun A B i hi ↦ by
    let hT₁ := Functor.isTerminalConst K₁ (terminalIsTerminal (C := M))
    let hT₂ := Functor.isTerminalConst K₂ (terminalIsTerminal (C := M))
    let tA := eqv.inverse ⋙ A
    let tB := eqv.inverse ⋙ B
    let ti : tA ⟶ tB := Functor.whiskerLeft eqv.inverse i
    have hti : (injectiveCofibrations K₁ M ⊓ diagramWeakEquivalences K₁ M) ti :=
      ⟨fun k ↦ hi.1 (eqv.inverse.obj k), fun k ↦ hi.2 (eqv.inverse.obj k)⟩
    constructor
    intro f g sq
    let eR : eqv.inverse ⋙ eqv.functor ⋙ R.diagram ≅ R.diagram :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eqv.counitIso R.diagram ≪≫
        Functor.leftUnitor R.diagram
    let sq' : CommSq (Functor.whiskerLeft eqv.inverse f ≫ eR.hom) ti
        (hT₁.from R.diagram) (hT₁.from tB) := ⟨hT₁.hom_ext _ _⟩
    obtain ⟨m⟩ := ((R.fibrant ti hti).sq_hasLift sq').exists_lift
    let l : B ⟶ eqv.functor ⋙ R.diagram :=
      (Functor.leftUnitor B).inv ≫ Functor.whiskerRight eqv.unitIso.hom B ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft eqv.functor (m.l ≫ eR.inv) ≫
        (Functor.associator _ _ _).symm.hom ≫ Functor.whiskerRight eqv.unitIso.inv _ ≫
        (Functor.leftUnitor _).hom
    refine CommSq.HasLift.mk' ⟨l, ?_, hT₂.hom_ext _ _⟩
    ext k
    have hmk := NatTrans.congr_app m.fac_left (eqv.functor.obj k)
    change (i.app (eqv.inverse.obj (eqv.functor.obj k))) ≫ m.l.app (eqv.functor.obj k) =
      f.app (eqv.inverse.obj (eqv.functor.obj k)) ≫ eR.hom.app (eqv.functor.obj k) at hmk
    dsimp only [l, eR, NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv] at hmk ⊢
    simp only [Category.id_comp, Category.comp_id] at hmk ⊢
    have hi_nat := i.naturality (eqv.unitIso.hom.app k)
    have hf_nat := f.naturality (eqv.unitIso.hom.app k)
    change A.map (eqv.unitIso.hom.app k) ≫ i.app (eqv.inverse.obj (eqv.functor.obj k)) =
      i.app k ≫ B.map (eqv.unitIso.hom.app k) at hi_nat
    change A.map (eqv.unitIso.hom.app k) ≫ f.app (eqv.inverse.obj (eqv.functor.obj k)) =
      f.app k ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.hom.app k) at hf_nat
    simp only [Category.assoc]
    rw [← reassoc_of% hi_nat, reassoc_of% hmk, ← R.diagram.map_comp_assoc,
      eqv.counitIso.hom_inv_id_app]
    have h1 : R.diagram.map (𝟙 ((eqv.inverse ⋙ eqv.functor).obj (eqv.functor.obj k))) = 𝟙 _ :=
      R.diagram.map_id _
    rw [h1]
    change A.map (eqv.unitIso.hom.app k) ≫ f.app (eqv.inverse.obj (eqv.functor.obj k)) ≫
      𝟙 _ ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.inv.app k) ≫ 𝟙 _ = f.app k
    rw [Category.id_comp, Category.comp_id, ← Category.assoc, hf_nat, Category.assoc]
    change f.app k ≫ (eqv.functor ⋙ R.diagram).map (eqv.unitIso.hom.app k) ≫
      (eqv.functor ⋙ R.diagram).map (eqv.unitIso.inv.app k) = f.app k
    rw [← (eqv.functor ⋙ R.diagram).map_comp, eqv.unitIso.hom_inv_id_app]
    change f.app k ≫ (eqv.functor ⋙ R.diagram).map (𝟙 k) = f.app k
    rw [(eqv.functor ⋙ R.diagram).map_id, Category.comp_id]
  let R' : InjectiveFibrantReplacement (eqv.functor ⋙ F) :=
    { diagram := eqv.functor ⋙ R.diagram
      hom := Functor.whiskerLeft eqv.functor R.hom
      weakEquivalence := fun k ↦ R.weakEquivalence (eqv.functor.obj k)
      fibrant := hRf }
  refine ⟨R', ?_⟩
  let isLim1 : IsLimit ((limit.cone R.diagram).whisker eqv.functor) :=
    (Functor.Initial.isLimitWhiskerEquiv eqv.functor _).2 (limit.isLimit R.diagram)
  let isoLim : limit R.diagram ≅ limit (eqv.functor ⋙ R.diagram) :=
    isLim1.conePointUniqueUpToIso (limit.isLimit (eqv.functor ⋙ R.diagram))
  have hcmp : R.comparison s ≫ isoLim.hom = R'.comparison (s.whisker eqv.functor) := by
    apply limit.hom_ext
    intro k
    rw [Category.assoc]
    have h1 : isoLim.hom ≫ limit.π (eqv.functor ⋙ R.diagram) k =
        limit.π R.diagram (eqv.functor.obj k) :=
      isLim1.conePointUniqueUpToIso_hom_comp (limit.isLimit _) k
    rw [h1]
    simp [InjectiveFibrantReplacement.comparison, R']
  rw [← hcmp]
  infer_instance

/-- Equivalence of indexing categories preserves and reflects `IsHomotopyLimit` across universes
`w` and `max w v`. -/
theorem isHomotopyLimit_whiskerEquiv_lift_iff
    {M : Type u'} [Category.{max w v} M] [ModelCategory M]
    {J₁ : Type w} [SmallCategory J₁] {J₂ : Type (max w v)} [SmallCategory J₂]
    [HasLimitsOfShape J₁ M] [HasLimitsOfShape J₂ M]
    (e : J₂ ≌ J₁) (D : J₁ ⥤ M) (c : Cone D) :
    IsHomotopyLimit c ↔ IsHomotopyLimit (c.whisker e.functor) := by
  constructor
  · exact isHomotopyLimit_whisker_of_equivalence_lift e D c
  · intro h
    have h2 := isHomotopyLimit_whisker_of_equivalence_lift e.symm (e.functor ⋙ D)
      (c.whisker e.functor) h
    obtain ⟨R, hR⟩ := h2
    let eD : e.inverse ⋙ e.functor ⋙ D ≅ D :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso D ≪≫ Functor.leftUnitor D
    let R' : InjectiveFibrantReplacement D :=
      { diagram := R.diagram
        hom := eD.inv ≫ R.hom
        weakEquivalence := fun k ↦ (weakEquivalences M).comp_mem _ _
          (mem_weakEquivalences (eD.inv.app k)) (R.weakEquivalence k)
        fibrant := R.fibrant }
    refine ⟨R', ?_⟩
    have hcmp : R'.comparison c = R.comparison ((c.whisker e.functor).whisker e.inverse) := by
      apply limit.hom_ext
      intro k
      simp only [InjectiveFibrantReplacement.comparison, R', limit.lift_π, Cone.postcompose_obj_π,
        NatTrans.comp_app, Cone.whisker_π, Functor.whiskerLeft_app, eD, Iso.trans_inv,
        Iso.symm_inv, Functor.isoWhiskerRight_inv, Functor.leftUnitor_inv_app,
        Functor.associator_hom_app, Category.id_comp, Category.comp_id]
      rw [← Category.assoc]
      congr 1
      exact c.w (e.counitIso.inv.app k)
    rwa [hcmp]

private def stabilityThreshold (K : Type w) [SmallCategory K]
    (σ μ τ : Cardinal.{w}) : Cardinal.{w} :=
  Order.succ (max (max (max σ μ) (max τ (Cardinal.mk (Arrow K)))) Cardinal.aleph0.{w})

/-- The explicit original-universe homotopy-limit stability bound. -/
private theorem isHomotopyLimit_stable_cardinalFiltered_of_smallRank
    {M : Type u'} [Category.{max w v} M] [ModelCategory M] [IsLocallyPresentable.{max w v} M]
    (σ₀ : Cardinal.{w}) [Fact σ₀.IsRegular]
    [letI : Fact (Cardinal.lift.{v, w} σ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalLocallyPresentable M (Cardinal.lift.{v, w} σ₀)]
    (I₁ : MorphismProperty M) [IsSmall.{max w v} I₁] (hI₁ : I₁.rlp = trivialFibrations M)
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (G : MorphismProperty M) [IsSmall.{max w v} G]
    (hGsat : weakSaturation.{max w v} G = trivialCofibrations M)
    (hGpres :
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ a : G.toSet,
        IsCardinalPresentable a.1.left (Cardinal.lift.{v, w} μ₀) ∧
        IsCardinalPresentable a.1.right (Cardinal.lift.{v, w} μ₀))
    (τ₀ : Cardinal.{w})
    (hW : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], τ₀ ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)],
        (weakEquivalences M).IsStableUnderColimitsOfShape I)
    (K₀ : Type w) [SmallCategory K₀]
    [HasLimitsOfSize.{max w v, max w v} M] [HasLimitsOfSize.{w, w} M] :
    ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], stabilityThreshold K₀ σ₀ μ₀ τ₀ ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
        (X : I ⥤ K₀ ⥤ M) (cX : Cocone X), IsColimit cX →
        ∀ (P : I ⥤ M) (π : P ⋙ Functor.const K₀ ⟶ X) (c : Cone cX.pt)
          (ι : P ⟶ (Functor.const I).obj c.pt), IsColimit (Cocone.mk c.pt ι) →
          (∀ j k, ι.app j ≫ c.π.app k = (π.app j).app k ≫ (cX.ι.app j).app k) →
          (∀ j, IsHomotopyLimit (Cone.mk (P.obj j) (π.app j))) → IsHomotopyLimit c := by
  classical
  have : Fact (Cardinal.lift.{v, w} σ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let K := AsSmall.{v} K₀
  let eK : K ≌ K₀ := AsSmall.equiv.{w, w, v}.symm
  have hG_rlp : G.rlp = fibrations M := by
    rw [← rlp_weakSaturation.{max w v}, hGsat, trivialCofibrations_rlp]
  let κ_stab := stabilityThreshold K₀ σ₀ μ₀ τ₀
  have hκs_reg : Fact κ_stab.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  let κ' : Cardinal.{max w v} := Cardinal.lift.{v, w} κ_stab
  have hκ'_reg : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hω_lt : Cardinal.aleph0.{max w v} < κ' := by
    rw [← Cardinal.lift_aleph0.{v, w}]
    exact Cardinal.lift_lt.2 ((le_max_right _ _).trans_lt (Order.lt_succ _))
  have hσ₀_le : Cardinal.lift.{v, w} σ₀ ≤ κ' :=
    Cardinal.lift_le.2 ((le_max_left _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (Order.le_succ _))))
  have hμ₀_le : Cardinal.lift.{v, w} μ₀ ≤ κ' :=
    Cardinal.lift_le.2 ((le_max_right _ _).trans ((le_max_left _ _).trans
      ((le_max_left _ _).trans (Order.le_succ _))))
  have hτ₀_le : τ₀ ≤ κ_stab :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _)))
  have hK_lt : HasCardinalLT (Arrow K) κ' := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hmk : Cardinal.mk (Arrow K) = Cardinal.lift.{v, w} (Cardinal.mk (Arrow K₀)) := by
      rw [← Cardinal.mk_uLift]
      exact Cardinal.eq.2 ⟨
        { toFun := fun a ↦ ULift.up (Arrow.mk (eK.functor.map a.hom))
          invFun := fun a ↦ Arrow.mk (eK.inverse.map a.down.hom)
          left_inv := fun ⟨⟨l⟩, ⟨r⟩, ⟨f⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨l, r, f⟩⟩ ↦ rfl }⟩
    rw [hmk]
    exact Cardinal.lift_lt.2
      (((le_max_right τ₀ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans_lt
        (Order.lt_succ _))
  have hM_κ' : IsCardinalLocallyPresentable M κ' := IsCardinalLocallyPresentable.of_le M hσ₀_le
  have hKM_κ' : IsCardinalLocallyPresentable (K ⥤ M) κ' :=
    isCardinalLocallyPresentable_functorCategory K κ'
  have hKM_LP : IsLocallyPresentable.{max w v} (K ⥤ M) := ⟨κ', hκ'_reg, hKM_κ'⟩
  let S := weakSaturation.{max w v} G
  obtain ⟨L_inj, hLsm, hL_char⟩ := exists_boundedDiagramGenerators K κ' G
  have hcG : G ≤ compactArrows S κ' := fun _ _ g hg ↦
    ⟨le_weakSaturation G g hg,
     isCardinalPresentable_monotone M hμ₀_le _ (hGpres ⟨Arrow.mk g, hg⟩).1,
     isCardinalPresentable_monotone M hμ₀_le _ (hGpres ⟨Arrow.mk g, hg⟩).2⟩
  have hL_le : L_inj ≤ S.functorCategory K := fun _ _ f hf ↦
    ((hL_char f).mp (L_inj.le_isoClosure f hf)).2.2
  have hL_eq : weakSaturation.{max w v} L_inj = S.functorCategory K := by
    refine (weakSaturation_eq_functorCategory_iff_rlp K G L_inj hL_le).mpr ?_
    intro X Y p hp F H f hf
    let T := diagramGoodCellTrees hω_lt G rfl hcG f hf
    apply CellTree.GoodPresentation.hasLiftingProperty_of_slice_extensions T hω_lt hK_lt p
    intro M' N' e hsmall
    have hs (k : K) : (compactArrows S κ').pushouts (e.hom.app k) :=
      (T k).inclusion_pushout_of_smallDifference G rfl hcG
        (M'.support k).lower' (N'.support k).lower' (e.le k) (hsmall k)
    obtain ⟨B, C, g, b, d, hB, hC, hg, sq⟩ :=
      exists_boundedDiagram_pushout hK_lt
        (fun D hD k ↦ by let := hD; exact isCardinalPresentable_eval K κ' hK_lt k D)
        (fun D hD ↦ isCardinalPresentable_of_eval K κ' hK_lt D hD) e.hom hs
    have hSat : ∀ k, S (g.app k) :=
      fun k ↦ (MorphismProperty.pushouts_le_iff (P := compactArrows S κ') (Q := S)).2
        (fun _ _ _ h ↦ h.1) _ (hg k)
    have hKg : weakSaturation.{max w v} L_inj g := by
      obtain ⟨B', C', g', hg', ⟨e'⟩⟩ := (hL_char g).mpr ⟨hB, hC, hSat⟩
      exact ((weakSaturation.{max w v} L_inj).arrow_mk_iso_iff e').mp
        (le_weakSaturation L_inj _ hg')
    have hp' : (weakSaturation.{max w v} L_inj).rlp p :=
      (rlp_weakSaturation L_inj).symm ▸ hp
    exact hp' _ (MorphismProperty.of_isPushout sq.flip hKg)
  have hLsat : weakSaturation.{max w v} L_inj =
      injectiveCofibrations K M ⊓ diagramWeakEquivalences K M := by
    rw [hL_eq]
    change (weakSaturation.{max w v} G).functorCategory K = _
    rw [hGsat]
    ext X Y f
    exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun h k ↦ ⟨h.1 k, h.2 k⟩⟩
  have hLrlp : L_inj.rlp = injectiveFibrations K M := by
    rw [← rlp_weakSaturation.{max w v} L_inj, hLsat]; rfl
  obtain ⟨data, hdata⟩ := exists_smallObjectFactorization L_inj
  intro κ hκ_reg hκ_ge I _ _ X cX hcX P π c ι hι hcomm hP
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let κL : Cardinal.{max w v} := Cardinal.lift.{v, w} κ
  have hκ'_le : κ' ≤ κL := Cardinal.lift_le.2 hκ_ge
  have : IsCardinalLocallyPresentable M κL := IsCardinalLocallyPresentable.of_le M hκ'_le
  have hK_lt' : HasCardinalLT (Arrow K) κL := hK_lt.of_le hκ'_le
  have : CategoryTheory.IsFiltered I := isFiltered_of_isCardinalFiltered I κL
  have : IsConnected I := CategoryTheory.IsFiltered.isConnected I
  have hWI : (weakEquivalences M).IsStableUnderColimitsOfShape I :=
    hW κ (hτ₀_le.trans hκ_ge) I
  have hacc := hdata κL
    (fun a ↦ isCardinalPresentable_monotone _ hκ'_le _
      ((hL_char a.1.hom).mp (L_inj.le_isoClosure _ a.2)).1)
    (fun a ↦ isCardinalPresentable_monotone _ hκ'_le _
      ((hL_char a.1.hom).mp (L_inj.le_isoClosure _ a.2)).2.1)
  have := Functor.preservesColimitsOfShape_of_isCardinalAccessible (factorizationDiagram data) κL I
  have := preservesColimitsOfShape_lim_of_isCardinalFiltered (M := M) κL hK_lt' I
  let Wfun : (K₀ ⥤ M) ⥤ (K ⥤ M) := (Functor.whiskeringLeft K K₀ M).obj eK.functor
  let X' : I ⥤ K ⥤ M := X ⋙ Wfun
  let cX' : Cocone X' := Wfun.mapCocone cX
  have hcX' : IsColimit cX' := isColimitOfPreserves Wfun hcX
  let π' : P ⋙ Functor.const K ⟶ X' :=
    { app := fun j ↦ ((Cone.mk (P.obj j) (π.app j)).whisker eK.functor).π
      naturality := fun {i j} m ↦ by
        ext k
        exact congrArg (fun t ↦ t.app (eK.functor.obj k)) (π.naturality m) }
  let hT : IsTerminal ((Functor.const K).obj (⊤_ M)) := Functor.isTerminalConst K terminalIsTerminal
  let T : (K ⥤ M) ⥤ Arrow (K ⥤ M) :=
    { obj := fun F ↦ Arrow.mk (hT.from F)
      map := fun f ↦ Arrow.homMk f (𝟙 _) (hT.hom_ext _ _) }
  have hTc : IsColimit (T.mapCocone cX') :=
    Comma.fstSndJointlyReflectColimit hcX' (isColimitConstCocone I ((Functor.const K).obj (⊤_ M)))
  have hZc : IsColimit (data.Z.mapCocone (T.mapCocone cX')) :=
    isColimitOfPreserves (factorizationDiagram data ⋙ (evaluation _ _).obj 1) hTc
  have hlimc : IsColimit (lim.mapCocone (data.Z.mapCocone (T.mapCocone cX'))) :=
    isColimitOfPreserves lim hZc
  let rep (F : K ⥤ M) : InjectiveFibrantReplacement F :=
    { diagram := data.Z.obj (T.obj F)
      hom := data.i.app (T.obj F)
      weakEquivalence := (hLsat.le _ (data.hi (T.obj F))).2
      fibrant := by
        have h := hLrlp.le _ (data.hp (T.obj F))
        change injectiveFibrations K M (hT.from _)
        rwa [hT.hom_ext (hT.from _) (data.p.app (T.obj F))] }
  let φ : P ⟶ X' ⋙ T ⋙ data.Z ⋙ lim :=
    { app := fun j ↦ (rep (X'.obj j)).comparison ((Cone.mk (P.obj j) (π.app j)).whisker eK.functor)
      naturality := fun {j j'} g ↦ by
        apply limit.hom_ext
        intro k
        have h₁ : P.map g ≫ (π'.app j').app k = (π'.app j).app k ≫ (X'.map g).app k := by
          simpa using congrArg (fun t ↦ t.app k) (π'.naturality g)
        have h₂ : (X'.map g).app k ≫ (data.i.app (T.obj (X'.obj j'))).app k =
            (data.i.app (T.obj (X'.obj j))).app k ≫ (data.Z.map (T.map (X'.map g))).app k :=
          congrArg (fun t ↦ t.app k) (data.i.naturality (T.map (X'.map g)))
        dsimp only [rep]
        simp only [Functor.comp_map, lim_map, Category.assoc, limMap_π,
          InjectiveFibrantReplacement.comparison, limit.lift_π, limit.lift_π_assoc,
          Cone.postcompose_obj_π, NatTrans.comp_app, Functor.const_obj_obj]
        rw [reassoc_of% h₁, h₂] }
  have hφ (j : I) : weakEquivalences M (φ.app j) :=
    (weakEquivalence_iff _).1
      ((isHomotopyLimit_iff_of_injectiveReplacement hI₁ hG_rlp _ (rep (X'.obj j))).1
        ((isHomotopyLimit_whiskerEquiv_lift_iff eK (X.obj j) (Cone.mk (P.obj j) (π.app j))).1 (hP j)))
  rw [isHomotopyLimit_whiskerEquiv_lift_iff eK cX.pt c,
    isHomotopyLimit_iff_of_injectiveReplacement hI₁ hG_rlp _ (rep cX'.pt), weakEquivalence_iff]
  refine hWI.condition P _ (Cocone.mk c.pt ι) _ hι hlimc φ hφ _ fun j ↦ ?_
  apply limit.hom_ext
  intro k
  have hcomm' : ι.app j ≫ (c.whisker eK.functor).π.app k =
      (π'.app j).app k ≫ (cX'.ι.app j).app k := hcomm j (eK.functor.obj k)
  have h₂ : (cX'.ι.app j).app k ≫ (data.i.app (T.obj cX'.pt)).app k =
      (data.i.app (T.obj (X'.obj j))).app k ≫ (data.Z.map (T.map (cX'.ι.app j))).app k :=
    congrArg (fun t ↦ t.app k) (data.i.naturality (T.map (cX'.ι.app j)))
  dsimp only [rep, φ, Functor.mapCocone_pt, Functor.comp_obj]
  simp only [Functor.mapCocone_ι_app, lim_map, Category.assoc,
    InjectiveFibrantReplacement.comparison, limit.lift_π, Cone.postcompose_obj_π, NatTrans.comp_app]
  rw [reassoc_of% hcomm', h₂]
  simp
  rfl

/-- **General `w`-small-rank homotopy-limit stability theorem** in universe `max w v`:
let `M` be a combinatorial model category in universe `max w v` whose local presentability rank,
generating trivial-cofibration endpoint rank, and weak-equivalence colimit-stability rank are
bounded by `Cardinal.lift.{v, w}` of `w`-small cardinals `(σ₀, μ₀, τ₀)`. Then for any `w`-small
indexing category `K₀`, there exists a `w`-small stability threshold `κ_stab : Cardinal.{w}` such
that homotopy limit cones over `K₀ ⥤ M` are stable under `(max w v)`-small
`Cardinal.lift.{v, w} κ`-filtered colimits for every regular `κ ≥ κ_stab`. -/
theorem exists_isHomotopyLimit_stable_cardinalFiltered_of_smallRank
    {M : Type u'} [Category.{max w v} M] [ModelCategory M] [IsLocallyPresentable.{max w v} M]
    (σ₀ : Cardinal.{w}) [Fact σ₀.IsRegular]
    [letI : Fact (Cardinal.lift.{v, w} σ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalLocallyPresentable M (Cardinal.lift.{v, w} σ₀)]
    (I₁ : MorphismProperty M) [IsSmall.{max w v} I₁] (hI₁ : I₁.rlp = trivialFibrations M)
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (G : MorphismProperty M) [IsSmall.{max w v} G]
    (hGsat : weakSaturation.{max w v} G = trivialCofibrations M)
    (hGpres :
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ a : G.toSet,
        IsCardinalPresentable a.1.left (Cardinal.lift.{v, w} μ₀) ∧
        IsCardinalPresentable a.1.right (Cardinal.lift.{v, w} μ₀))
    (τ₀ : Cardinal.{w})
    (hW : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], τ₀ ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)],
        (weakEquivalences M).IsStableUnderColimitsOfShape I)
    (K₀ : Type w) [SmallCategory K₀]
    [HasLimitsOfSize.{max w v, max w v} M] [HasLimitsOfSize.{w, w} M] :
    ∃ κ_stab : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ_stab ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
        (X : I ⥤ K₀ ⥤ M) (cX : Cocone X), IsColimit cX →
        ∀ (P : I ⥤ M) (π : P ⋙ Functor.const K₀ ⟶ X) (c : Cone cX.pt)
          (ι : P ⟶ (Functor.const I).obj c.pt), IsColimit (Cocone.mk c.pt ι) →
          (∀ j k, ι.app j ≫ c.π.app k = (π.app j).app k ≫ (cX.ι.app j).app k) →
          (∀ j, IsHomotopyLimit (Cone.mk (P.obj j) (π.app j))) → IsHomotopyLimit c := by
  exact ⟨stabilityThreshold K₀ σ₀ μ₀ τ₀,
    isHomotopyLimit_stable_cardinalFiltered_of_smallRank σ₀ I₁ hI₁ μ₀ G hGsat hGpres τ₀ hW K₀⟩

/-- The explicit original-universe bound for homotopy limit cones at the top element. -/
private theorem isHomotopyLimit_topCone_stable_of_smallRank
    {M : Type u'} [Category.{max w v} M] [ModelCategory M] [IsLocallyPresentable.{max w v} M]
    (σ₀ : Cardinal.{w}) [Fact σ₀.IsRegular]
    [letI : Fact (Cardinal.lift.{v, w} σ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalLocallyPresentable M (Cardinal.lift.{v, w} σ₀)]
    (I₁ : MorphismProperty M) [IsSmall.{max w v} I₁] (hI₁ : I₁.rlp = trivialFibrations M)
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (G : MorphismProperty M) [IsSmall.{max w v} G]
    (hGsat : weakSaturation.{max w v} G = trivialCofibrations M)
    (hGpres :
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ a : G.toSet,
        IsCardinalPresentable a.1.left (Cardinal.lift.{v, w} μ₀) ∧
        IsCardinalPresentable a.1.right (Cardinal.lift.{v, w} μ₀))
    (τ₀ : Cardinal.{w})
    (hW : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], τ₀ ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)],
        (weakEquivalences M).IsStableUnderColimitsOfShape I)
    (A : Type w) [PartialOrder A] [OrderTop A]
    [HasLimitsOfSize.{max w v, max w v} M] [HasLimitsOfSize.{w, w} M] :
    ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], stabilityThreshold (BelowTop A)ᵒᵖ σ₀ μ₀ τ₀ ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
        (Z : I ⥤ Aᵒᵖ ⥤ M) (c : Cocone Z), IsColimit c →
        (∀ j, IsHomotopyLimit (topCone (Z.obj j))) → IsHomotopyLimit (topCone c.pt) := by
  have h := isHomotopyLimit_stable_cardinalFiltered_of_smallRank
    σ₀ I₁ hI₁ μ₀ G hGsat hGpres τ₀ hW (BelowTop A)ᵒᵖ
  intro κ _ hκ I _ _ Z c hc hZ
  let R := (Functor.whiskeringLeft _ _ M).obj (belowTopInclusion (A := A)).op
  let E := (evaluation Aᵒᵖ M).obj (op (⊤ : A))
  let π : (Z ⋙ E) ⋙ Functor.const (BelowTop A)ᵒᵖ ⟶ Z ⋙ R :=
    { app j := (topCone (Z.obj j)).π
      naturality j j' g := by
        ext k
        exact ((Z.map g).naturality _).symm }
  exact h κ hκ I (Z ⋙ R) (R.mapCocone c) (isColimitOfPreserves R hc)
    (Z ⋙ E) π (topCone c.pt) (E.mapCocone c).ι (isColimitOfPreserves E hc)
    (fun j k ↦ ((c.ι.app j).naturality _).symm) hZ

/-- **`w`-small-rank `topCone` stability theorem** in `Aᵒᵖ ⥤ M` (matching the exact `hstab`
interface of `IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit`). -/
theorem exists_isHomotopyLimit_topCone_stable_of_smallRank
    {M : Type u'} [Category.{max w v} M] [ModelCategory M] [IsLocallyPresentable.{max w v} M]
    (σ₀ : Cardinal.{w}) [Fact σ₀.IsRegular]
    [letI : Fact (Cardinal.lift.{v, w} σ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalLocallyPresentable M (Cardinal.lift.{v, w} σ₀)]
    (I₁ : MorphismProperty M) [IsSmall.{max w v} I₁] (hI₁ : I₁.rlp = trivialFibrations M)
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (G : MorphismProperty M) [IsSmall.{max w v} G]
    (hGsat : weakSaturation.{max w v} G = trivialCofibrations M)
    (hGpres :
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ a : G.toSet,
        IsCardinalPresentable a.1.left (Cardinal.lift.{v, w} μ₀) ∧
        IsCardinalPresentable a.1.right (Cardinal.lift.{v, w} μ₀))
    (τ₀ : Cardinal.{w})
    (hW : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], τ₀ ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)],
        (weakEquivalences M).IsStableUnderColimitsOfShape I)
    (A : Type w) [PartialOrder A] [OrderTop A]
    [HasLimitsOfSize.{max w v, max w v} M] [HasLimitsOfSize.{w, w} M] :
    ∃ κ_stab : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ_stab ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
        (Z : I ⥤ Aᵒᵖ ⥤ M) (c : Cocone Z), IsColimit c →
        (∀ j, IsHomotopyLimit (topCone (Z.obj j))) → IsHomotopyLimit (topCone c.pt) := by
  exact ⟨stabilityThreshold (BelowTop A)ᵒᵖ σ₀ μ₀ τ₀,
    isHomotopyLimit_topCone_stable_of_smallRank σ₀ I₁ hI₁ μ₀ G hGsat hGpres τ₀ hW A⟩

end SmallRankStability

/-! ### Part 2: Shared-small-core presentable enlargement -/

section SharedCore

private theorem exists_smallModel_of_small_arrow
    (J : Type*) [Category* J] (hsmallArrow : Small.{w} (Arrow J)) :
    ∃ (J₀ : Type w) (_ : SmallCategory J₀), Nonempty (J₀ ≌ J) := by
  have hsmallObj : Small.{w} J :=
    small_of_injective (f := fun j : J ↦ CategoryTheory.Arrow.mk (𝟙 j)) fun _ _ h ↦ congrArg Comma.left h
  have hsmallHom (x y : J) : Small.{w} (x ⟶ y) :=
    small_of_injective (f := fun f : x ⟶ y ↦ CategoryTheory.Arrow.mk f) fun f g h ↦ by
      cases h; rfl
  let J₀ := Shrink.{w} J
  let : SmallCategory J₀ :=
    { Hom := fun x y ↦ Shrink.{w} ((equivShrink.{w} J).symm x ⟶ (equivShrink.{w} J).symm y)
      id := fun x ↦ equivShrink.{w} _ (𝟙 _)
      comp := fun f g ↦ equivShrink.{w} _ ((equivShrink.{w} _).symm f ≫ (equivShrink.{w} _).symm g)
      id_comp := fun f ↦ by simp only [Equiv.symm_apply_apply, Category.id_comp, Equiv.apply_symm_apply]
      comp_id := fun f ↦ by simp only [Equiv.symm_apply_apply, Category.comp_id, Equiv.apply_symm_apply]
      assoc := fun f g h ↦ by simp only [Equiv.symm_apply_apply, Category.assoc] }
  let eqJ : J₀ ⥤ J :=
    { obj := (equivShrink.{w} J).symm
      map := fun f ↦ (equivShrink.{w} _).symm f
      map_id := fun _ ↦ (equivShrink.{w} _).symm_apply_apply _
      map_comp := fun _ _ ↦ (equivShrink.{w} _).symm_apply_apply _ }
  let hff : eqJ.FullyFaithful :=
    { preimage := fun f ↦ equivShrink.{w} _ f
      map_preimage := fun f ↦ (equivShrink.{w} _).symm_apply_apply f
      preimage_map := fun f ↦ (equivShrink.{w} _).apply_symm_apply f }
  have : eqJ.Full := hff.full
  have : eqJ.Faithful := hff.faithful
  have : eqJ.EssSurj := ⟨fun j ↦ ⟨equivShrink.{w} J j, ⟨eqToIso ((equivShrink.{w} J).symm_apply_apply j)⟩⟩⟩
  have : eqJ.IsEquivalence := {}
  exact ⟨J₀, inferInstance, ⟨eqJ.asEquivalence⟩⟩

private theorem small_arrow_of_hasCardinalLT_lift
    {κ : Cardinal.{w}} (J : Type (max w v)) [SmallCategory J]
    (hJ : HasCardinalLT (Arrow J) (Cardinal.lift.{v, w} κ)) :
    Small.{w} (Arrow J) := by
  have hlt : Cardinal.mk (Arrow J) < Cardinal.lift.{v, w} κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ
  obtain ⟨β, -, hβ⟩ := Cardinal.lt_lift_iff.1 hlt
  have heq : Cardinal.mk (Arrow J) = Cardinal.mk (ULift.{v, w} β.out) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_out]; exact hβ.symm
  obtain ⟨eA⟩ := Cardinal.eq.1 heq
  exact ⟨β.out, ⟨eA.trans Equiv.ulift⟩⟩

theorem small_max_of_small {X : Type*} [Small.{w} X] : Small.{max w v} X :=
  small_of_injective (f := fun x : X ↦ ULift.up.{v, w} (equivShrink.{w} X x))
    fun _ _ e ↦ (equivShrink.{w} X).injective (congrArg ULift.down e)

private theorem isStrongGenerator_iff_isoClosure {C : Type*} [Category C]
    {P Q : ObjectProperty C} (hPQ : P.isoClosure = Q.isoClosure) :
    P.IsStrongGenerator ↔ Q.IsStrongGenerator := by
  have aux : ∀ {A B : ObjectProperty C}, A.isoClosure ≤ B.isoClosure →
      A.IsStrongGenerator → B.IsStrongGenerator := fun {A B} hAB hA ↦ by
    rw [ObjectProperty.isStrongGenerator_iff] at hA ⊢
    refine ⟨fun X Y f g h ↦ hA.1 f g fun G hG u ↦ ?_, fun X Y f _ h ↦ hA.2 f fun G hG u ↦ ?_⟩
    · obtain ⟨G', hG', ⟨e⟩⟩ := hAB G (ObjectProperty.le_isoClosure A G hG)
      have := h G' hG' (e.inv ≫ u)
      simpa only [Category.assoc, Iso.cancel_iso_inv_left] using this
    · obtain ⟨G', hG', ⟨e⟩⟩ := hAB G (ObjectProperty.le_isoClosure A G hG)
      obtain ⟨v, hv⟩ := h G' hG' (e.inv ≫ u)
      exact ⟨e.hom ≫ v, by
        dsimp only at hv ⊢
        rw [Category.assoc, hv, Iso.hom_inv_id_assoc]⟩
  exact ⟨aux hPQ.le, aux hPQ.symm.le⟩

/-- A **shared-small-core presentable enlargement** (Low, *Universes for category theory*,
Definition 3.4): a fully faithful, `w`-small-cocontinuous functor `F : C ⥤ C'` between a
`w`-locally presentable category `C` and a `(max w v)`-cocomplete category `C'` carrying a
`w`-small `rank`-presentable strong generator of `C` to a `Cardinal.lift.{v, w} rank`-presentable
strong generator of `C'`. -/
structure SharedSmallCore {C : Type u} {C' : Type u'}
    [Category.{w} C] [Category.{max w v} C']
    [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} C']
    (F : C ⥤ C') where
  /-- Full faithfulness of the enlargement functor. -/
  fullyFaithful : F.FullyFaithful
  /-- Preservation of all `w`-small colimits. -/
  preservesColimits : PreservesColimitsOfSize.{w, w} F
  /-- The shared `w`-small regular presentability rank. -/
  rank : Cardinal.{w}
  [rank_regular : Fact rank.IsRegular]
  /-- The shared `w`-small strong generator of `C`. -/
  generator : ObjectProperty C
  [generator_small : ObjectProperty.Small.{w} generator]
  generator_strong : generator.IsStrongGenerator
  generator_presentable : generator ≤ isCardinalPresentable C rank
  /-- The image of the same generator is a strong generator of `C'`. -/
  image_strong : (generator.map F).IsStrongGenerator
  /-- Every generator image is `Cardinal.lift.{v, w} rank`-presentable in `C'`. -/
  image_presentable :
    letI : Fact (Cardinal.lift.{v, w} rank).IsRegular := ⟨Cardinal.IsRegular.lift rank_regular.out⟩
    generator.map F ≤ isCardinalPresentable C' (Cardinal.lift.{v, w} rank)

attribute [instance] SharedSmallCore.generator_small

namespace SharedSmallCore

-- Enable rank regularity where a shared core supplies the rank.
attribute [scoped instance] rank_regular

variable {C : Type u} {C' : Type u'} [Category.{w} C] [Category.{max w v} C']
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} C']
  {F : C ⥤ C'} (h : SharedSmallCore F)

include h

/-- Strict image property `ofObj (fun x : Subtype h.generator ↦ F.obj x.1)` in `C'`. -/
abbrev imageGen : ObjectProperty C' :=
  ObjectProperty.ofObj (fun x : Subtype h.generator ↦ F.obj x.1)

theorem imageGen_isoClosure_eq : h.imageGen.isoClosure = h.generator.map F := by
  ext Y
  constructor
  · rintro ⟨_, ⟨x⟩, ⟨e⟩⟩
    exact ⟨x.1, x.2, ⟨e.symm⟩⟩
  · rintro ⟨X, hX, ⟨e⟩⟩
    exact ⟨F.obj X, (ObjectProperty.ofObj.mk (⟨X, hX⟩ : Subtype h.generator) : h.imageGen (F.obj X)),
      ⟨e.symm⟩⟩

theorem imageGen_isStrongGenerator : h.imageGen.IsStrongGenerator := by
  refine (isStrongGenerator_iff_isoClosure ?_).2 h.image_strong
  rw [h.imageGen_isoClosure_eq, ObjectProperty.isoClosure_eq_self]

theorem imageGen_small : ObjectProperty.Small.{max w v} h.imageGen := by
  have : Small.{max w v} (Subtype h.generator) := small_max_of_small.{w, v}
  infer_instance

theorem imageGen_presentable :
    letI : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    h.imageGen ≤ isCardinalPresentable C' (Cardinal.lift.{v, w} h.rank) := by
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  rintro _ ⟨x⟩
  exact h.image_presentable _ (ObjectProperty.prop_map_obj h.generator F x.2)

/-- The enlarged category `C'` is locally `Cardinal.lift.{v, w} h.rank`-presentable. -/
theorem isCardinalLocallyPresentable_target :
    letI : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalLocallyPresentable C' (Cardinal.lift.{v, w} h.rank) := by
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : LocallySmall.{max w v} C' := locallySmall_self C'
  exact (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C' _).2
    ⟨h.imageGen, h.imageGen_small, h.imageGen_isStrongGenerator, h.imageGen_presentable⟩

/-- The source category `C` is locally `h.rank`-presentable. -/
theorem isCardinalLocallyPresentable_source :
    IsCardinalLocallyPresentable C h.rank :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C h.rank).2
    ⟨h.generator, h.generator_small, h.generator_strong, h.generator_presentable⟩

/-- `F` sends every `μ`-presentable object of `C` (for regular `μ ≥ h.rank`) to a
`Cardinal.lift.{v, w} μ`-presentable object of `C'`. -/
theorem isCardinalPresentable_obj (μ : Cardinal.{w}) [Fact μ.IsRegular] (hμ : h.rank ≤ μ)
    (X : C) [IsCardinalPresentable X μ] :
    letI : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalPresentable (F.obj X) (Cardinal.lift.{v, w} μ) := by
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : LocallySmall.{max w v} C' := locallySmall_self C'
  have : PreservesColimitsOfSize.{w, w} F := h.preservesColimits
  have hS_pres : h.generator ≤ isCardinalPresentable C μ := fun Y hY ↦
    isCardinalPresentable_monotone C hμ Y (h.generator_presentable Y hY)
  let Q : ObjectProperty C := (isCardinalPresentable C' (Cardinal.lift.{v, w} μ)).inverseImage F
  have hQ : h.generator.colimitsCardinalClosure μ ≤ Q := by
    refine h.generator.colimitsCardinalClosure_le μ (Q := Q) ?_ ?_
    · intro J _ hJ
      refine ⟨fun Y ⟨p⟩ ↦ ?_⟩
      let eJ := AsSmall.equiv.{w, w, v} (C := J)
      let D' : AsSmall.{v} J ⥤ C' := eJ.inverse ⋙ (p.diag ⋙ F)
      have hc' : IsColimit ((F.mapCocone p.cocone).whisker eJ.inverse) :=
        (Functor.Final.isColimitWhiskerEquiv eJ.inverse _).2
          (isColimitOfPreserves F p.isColimit)
      have hJ' : HasCardinalLT (Arrow (AsSmall.{v} J)) (Cardinal.lift.{v, w} μ) := by
        rw [hasCardinalLT_iff_cardinal_mk_lt]
        have heq : Cardinal.mk (Arrow (AsSmall.{v} J)) =
            Cardinal.lift.{v, w} (Cardinal.mk (Arrow J)) := by
          rw [← Cardinal.mk_uLift]
          exact Cardinal.eq.2 ⟨
            { toFun := fun a ↦ ULift.up (Arrow.mk (eJ.inverse.map a.hom))
              invFun := fun a ↦ Arrow.mk (eJ.functor.map a.down.hom)
              left_inv := fun ⟨⟨l⟩, ⟨r⟩, ⟨f⟩⟩ ↦ rfl
              right_inv := fun ⟨⟨l, r, f⟩⟩ ↦ rfl }⟩
        rw [heq]
        exact Cardinal.lift_lt.2 ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ)
      have hobj (j : AsSmall.{v} J) : IsCardinalPresentable (D'.obj j) (Cardinal.lift.{v, w} μ) :=
        p.prop_diag_obj (eJ.inverse.obj j)
      exact isCardinalPresentable_of_isColimit _ hc' (Cardinal.lift.{v, w} μ) hJ'
    · intro Y hY
      exact isCardinalPresentable_monotone C' (Cardinal.lift_le.2 hμ) (F.obj Y)
        (h.image_presentable (F.obj Y) (ObjectProperty.prop_map_obj h.generator F hY))
  rw [← IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable h.generator_strong hS_pres] at hQ
  exact hQ X inferInstance

/-- The essential image of `F` is closed under all colimits whose indexing category has a
`w`-small arrow type. -/
theorem essImage_closedUnderSmallColimits
    {J : Type*} [Category* J] (hJ : Small.{w} (Arrow J))
    (D : J ⥤ C') (c : Cocone D) (hc : IsColimit c) (hD : ∀ j, F.essImage (D.obj j)) :
    F.essImage c.pt := by
  have : PreservesColimitsOfSize.{w, w} F := h.preservesColimits
  obtain ⟨J₀, _, ⟨eJ⟩⟩ := exists_smallModel_of_small_arrow J hJ
  let ff := h.fullyFaithful
  let obj0 (j : J₀) : C := (hD (eJ.functor.obj j)).choose
  let iso0 (j : J₀) : F.obj (obj0 j) ≅ D.obj (eJ.functor.obj j) :=
    (hD (eJ.functor.obj j)).choose_spec.some
  let D₀ : J₀ ⥤ C :=
    { obj := obj0
      map := fun {i j} f ↦ ff.preimage
        ((iso0 i).hom ≫ D.map (eJ.functor.map f) ≫ (iso0 j).inv)
      map_id := fun j ↦ by
        apply ff.map_injective
        rw [F.map_id, ff.map_preimage, eJ.functor.map_id, D.map_id,
          Category.id_comp, Iso.hom_inv_id]
      map_comp := fun {i j k} f g ↦ by
        apply ff.map_injective
        rw [F.map_comp, ff.map_preimage, ff.map_preimage, ff.map_preimage,
          eJ.functor.map_comp, D.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc] }
  let eD : D₀ ⋙ F ≅ eJ.functor ⋙ D :=
    NatIso.ofComponents iso0 fun {i j} f ↦ by
      change F.map (ff.preimage _) ≫ (iso0 j).hom = _
      rw [ff.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
  have hc0 : IsColimit (F.mapCocone (colimit.cocone D₀)) :=
    isColimitOfPreserves F (colimit.isColimit D₀)
  have hc1 : IsColimit ((Cocone.precompose eD.hom).obj (c.whisker eJ.functor)) :=
    (IsColimit.precomposeHomEquiv eD _).2 ((Functor.Final.isColimitWhiskerEquiv eJ.functor _).2 hc)
  exact ⟨colimit D₀, ⟨hc0.coconePointUniqueUpToIso hc1⟩⟩

/-- Every `Cardinal.lift.{v, w} κ`-presentable object of `C'` (for regular `κ ≥ h.rank`) lies in
the essential image of `F`. -/
theorem mem_essImage_of_isCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : h.rank ≤ κ) (Y : C')
    [letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalPresentable Y (Cardinal.lift.{v, w} κ)] :
    F.essImage Y := by
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : LocallySmall.{max w v} C' := locallySmall_self C'
  have hS_pres : h.imageGen ≤ isCardinalPresentable C' (Cardinal.lift.{v, w} κ) := fun Z hZ ↦
    isCardinalPresentable_monotone C' (Cardinal.lift_le.2 hκ) Z (h.imageGen_presentable Z hZ)
  let Q : ObjectProperty C' := F.essImage
  have hQ : h.imageGen.colimitsCardinalClosure (Cardinal.lift.{v, w} κ) ≤ Q := by
    refine h.imageGen.colimitsCardinalClosure_le (Cardinal.lift.{v, w} κ) (Q := Q) ?_ ?_
    · intro J _ hJ
      refine ⟨fun Z ⟨p⟩ ↦ h.essImage_closedUnderSmallColimits
        (small_arrow_of_hasCardinalLT_lift J hJ) p.diag p.cocone p.isColimit p.prop_diag_obj⟩
    · rintro _ ⟨x⟩
      exact ⟨x.1, ⟨Iso.refl _⟩⟩
  have : ObjectProperty.Small.{max w v} h.imageGen := h.imageGen_small
  rw [← IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
    h.imageGen_isStrongGenerator hS_pres] at hQ
  exact hQ Y inferInstance

/-- `F` reflects `Cardinal.lift.{v, w} κ`-presentability back to `κ`-presentability in `C`. -/
theorem isCardinalPresentable_of_obj (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : C)
    [letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalPresentable (F.obj X) (Cardinal.lift.{v, w} κ)] :
    IsCardinalPresentable X κ := by
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : LocallySmall.{max w v} C' := locallySmall_self C'
  have : PreservesColimitsOfSize.{w, w} F := h.preservesColimits
  let ff := h.fullyFaithful
  apply IsCardinalPresentable.mk
  intro J _ _ D c hc
  let eJ := AsSmall.equiv.{w, w, v} (C := J)
  have : EssentiallySmall.{max w v} (AsSmall.{v} J) := essentiallySmall_of_small
  have : IsCardinalFiltered (AsSmall.{v} J) (Cardinal.lift.{v, w} κ) :=
    isCardinalFiltered_of_equivalence_lift eJ.symm κ
  have hcL : IsColimit ((F.mapCocone c).whisker eJ.inverse) :=
    (Functor.Final.isColimitWhiskerEquiv eJ.inverse _).2 (isColimitOfPreserves F hc)
  constructor
  · intro g
    obtain ⟨j, k, hk⟩ := IsCardinalPresentable.exists_hom_of_isColimit (Cardinal.lift.{v, w} κ)
      hcL (F.map g)
    refine ⟨eJ.inverse.obj j, ff.preimage k, ff.map_injective ?_⟩
    rw [F.map_comp, ff.map_preimage]; exact hk
  · intro j g₁ g₂ heq
    obtain ⟨k, m, hm⟩ := IsCardinalPresentable.exists_eq_of_isColimit' (Cardinal.lift.{v, w} κ)
      hcL (i := eJ.functor.obj j) (F.map g₁) (F.map g₂)
      (by
        change F.map g₁ ≫ F.map (c.ι.app j) = F.map g₂ ≫ F.map (c.ι.app j)
        rw [← F.map_comp, ← F.map_comp, heq])
    refine ⟨eJ.inverse.obj k, eJ.inverse.map m, ff.map_injective ?_⟩
    rw [F.map_comp, F.map_comp]; exact hm

/-- Every `Cardinal.lift.{v, w} κ`-presentable arrow of `C'` (for regular `κ ≥ h.rank`) is
isomorphic to `F.mapArrow.obj b₀` for a `κ`-presentable arrow `b₀` of `C`. -/
theorem mem_essImage_mapArrow_of_isCardinalPresentable (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hκ : h.rank ≤ κ) (B : Arrow C')
    [letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      IsCardinalPresentable B (Cardinal.lift.{v, w} κ)] :
    ∃ b₀ : Arrow C, IsCardinalPresentable b₀ κ ∧ Nonempty (F.mapArrow.obj b₀ ≅ B) := by
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := h.isCardinalLocallyPresentable_target
  have : IsCardinalLocallyPresentable C' (Cardinal.lift.{v, w} κ) :=
    IsCardinalLocallyPresentable.of_le C' (Cardinal.lift_le.2 hκ)
  have hL : IsCardinalPresentable B.left (Cardinal.lift.{v, w} κ) :=
    Functor.le_inverseImage_isCardinalPresentable (Arrow.leftFunc : Arrow C' ⥤ C') _ B inferInstance
  have hR : IsCardinalPresentable B.right (Cardinal.lift.{v, w} κ) :=
    Functor.le_inverseImage_isCardinalPresentable (Arrow.rightFunc : Arrow C' ⥤ C') _ B inferInstance
  obtain ⟨X₀, ⟨eX⟩⟩ := h.mem_essImage_of_isCardinalPresentable κ hκ B.left
  obtain ⟨Y₀, ⟨eY⟩⟩ := h.mem_essImage_of_isCardinalPresentable κ hκ B.right
  have : IsCardinalPresentable (F.obj X₀) (Cardinal.lift.{v, w} κ) :=
    isCardinalPresentable_of_iso eX.symm _
  have : IsCardinalPresentable (F.obj Y₀) (Cardinal.lift.{v, w} κ) :=
    isCardinalPresentable_of_iso eY.symm _
  have : IsCardinalPresentable X₀ κ := h.isCardinalPresentable_of_obj κ X₀
  have : IsCardinalPresentable Y₀ κ := h.isCardinalPresentable_of_obj κ Y₀
  let ff := h.fullyFaithful
  let f₀ : X₀ ⟶ Y₀ := ff.preimage (eX.hom ≫ B.hom ≫ eY.inv)
  refine ⟨Arrow.mk f₀, Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) f₀, ⟨?_⟩⟩
  exact Arrow.isoMk eX eY (by
    change eX.hom ≫ B.hom = F.map f₀ ≫ eY.hom
    rw [ff.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Hom types between objects in `F.essImage` are `w`-small. -/
theorem small_hom_of_mem_essImage {X Y : C'} (hX : F.essImage X) (hY : F.essImage Y) :
    Small.{w} (X ⟶ Y) := by
  obtain ⟨X₀, ⟨eX⟩⟩ := hX
  obtain ⟨Y₀, ⟨eY⟩⟩ := hY
  exact ⟨X₀ ⟶ Y₀, ⟨{
    toFun := fun f ↦ h.fullyFaithful.preimage (eX.hom ≫ f ≫ eY.inv)
    invFun := fun g ↦ eX.inv ≫ F.map g ≫ eY.hom
    left_inv := fun f ↦ by
      dsimp only
      rw [h.fullyFaithful.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    right_inv := fun g ↦ by
      dsimp only
      apply h.fullyFaithful.map_injective
      rw [h.fullyFaithful.map_preimage]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] }⟩⟩

private theorem mem_essImage_smallObject_Z_of_right_or_epi
    (K' : MorphismProperty C') (hKsm : Small.{w} K'.toSet)
    (hKess : ∀ a : K'.toSet, F.essImage a.1.left ∧ F.essImage a.1.right)
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (hCard :
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      letI : OrderBot (Cardinal.lift.{v, w} μ₀).ord.ToType :=
        cardinalIterationOrderBot (Cardinal.lift.{v, w} μ₀)
      K'.IsCardinalForSmallObjectArgument (Cardinal.lift.{v, w} μ₀))
    (f : Arrow C') (hfL : F.essImage f.left)
    (hfR : F.essImage f.right ∨ ∀ a : K'.toSet, Epi a.1.hom) :
    letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI : OrderBot (Cardinal.lift.{v, w} μ₀).ord.ToType :=
      cardinalIterationOrderBot (Cardinal.lift.{v, w} μ₀)
    letI : K'.IsCardinalForSmallObjectArgument (Cardinal.lift.{v, w} μ₀) := hCard
    F.essImage ((SmallObject.functorialFactorizationData K' (Cardinal.lift.{v, w} μ₀)).Z.obj f) := by
  have : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  let : OrderBot (Cardinal.lift.{v, w} μ₀).ord.ToType :=
    cardinalIterationOrderBot (Cardinal.lift.{v, w} μ₀)
  have : K'.IsCardinalForSmallObjectArgument (Cardinal.lift.{v, w} μ₀) := hCard
  have : LocallySmall.{max w v} C' := locallySmall_self C'
  have hsmallOrd : Small.{w} (Cardinal.lift.{v, w} μ₀).ord.ToType := by
    have hmk : Cardinal.mk (Cardinal.lift.{v, w} μ₀).ord.ToType = Cardinal.mk (ULift.{v, w} μ₀.out) := by
      rw [Cardinal.mk_toType, Cardinal.card_ord, Cardinal.mk_uLift, Cardinal.mk_out]
    obtain ⟨e⟩ := Cardinal.eq.1 hmk
    exact ⟨μ₀.out, ⟨e.trans Equiv.ulift⟩⟩
  have hsmallPosetArrow : ∀ (T : Type (max w v)) [PartialOrder T], Small.{w} T → Small.{w} (Arrow T) := by
    intro T _ _
    refine small_of_injective (f := fun a : Arrow T ↦ (a.left, a.right)) ?_
    rintro ⟨x₁, y₁, f₁⟩ ⟨x₂, y₂, f₂⟩ hpair
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    cases Subsingleton.elim f₁ f₂
    rfl
  -- Step 1: One-step cell attachment preserves `F.essImage` on the source (and fixes the target).
  have hDiscAll := SmallObject.hasColimitsOfShape_discrete K' (Cardinal.lift.{v, w} μ₀)
  let rightInImageOrEpi (g : Arrow C') : Prop := F.essImage g.right ∨ ∀ a : K'.toSet, Epi a.1.hom
  have rightInImageOrEpi_of_iso {g g' : Arrow C'} (e : g ≅ g') :
      rightInImageOrEpi g → rightInImageOrEpi g' :=
    Or.imp_left (Functor.essImage.ofIso (Arrow.rightFunc.mapIso e))
  have hstep : ∀ g : Arrow C', F.essImage g.left → rightInImageOrEpi g →
      F.essImage ((SmallObject.functor K'.homFamily).obj g).left ∧
        rightInImageOrEpi ((SmallObject.functor K'.homFamily).obj g) := by
    intro g hgL hgR
    refine ⟨?_, hgR⟩
    have hDiscG : HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex K'.homFamily g.hom)) C' :=
      hDiscAll g.left g.right g.hom
    have : HasCoproduct (SmallObject.functorObjSrcFamily K'.homFamily g.hom) := hDiscG.has_colimit _
    have : HasCoproduct (SmallObject.functorObjTgtFamily K'.homFamily g.hom) := hDiscG.has_colimit _
    have hIdxSmall : Small.{w} (SmallObject.FunctorObjIndex K'.homFamily g.hom) := by
      have (a : K'.toSet) : Small.{w} (a.1.left ⟶ g.left) :=
        h.small_hom_of_mem_essImage (hKess a).1 hgL
      rcases hgR with hgR | hEpi
      · have (a : K'.toSet) : Small.{w} (a.1.right ⟶ g.right) :=
          h.small_hom_of_mem_essImage (hKess a).2 hgR
        refine small_of_injective
          (f := fun x : SmallObject.FunctorObjIndex K'.homFamily g.hom ↦
            (⟨x.i, x.t, x.b⟩ : Σ a : K'.toSet, (a.1.left ⟶ g.left) × (a.1.right ⟶ g.right))) ?_
        rintro ⟨i₁, t₁, b₁, w₁⟩ ⟨i₂, t₂, b₂, w₂⟩ heq
        simp only [Sigma.mk.injEq] at heq
        rcases heq with ⟨rfl, hp⟩
        cases eq_of_heq hp
        rfl
      · refine small_of_injective
          (f := fun x : SmallObject.FunctorObjIndex K'.homFamily g.hom ↦
            (⟨x.i, x.t⟩ : Σ a : K'.toSet, a.1.left ⟶ g.left)) ?_
        rintro ⟨i₁, t₁, b₁, w₁⟩ ⟨i₂, t₂, b₂, w₂⟩ heq
        simp only [Sigma.mk.injEq] at heq
        rcases heq with ⟨rfl, ht⟩
        cases eq_of_heq ht
        let : Epi (K'.homFamily i₁) := hEpi i₁
        have hb : b₁ = b₂ := (cancel_epi _).1 (w₁.symm.trans w₂)
        subst b₂
        rfl
    have hDiscSmall : Small.{w} (Arrow (Discrete (SmallObject.FunctorObjIndex K'.homFamily g.hom))) := by
      refine small_of_injective (f := fun a : Arrow (Discrete _) ↦ a.left.as) ?_
      rintro ⟨⟨x₁⟩, ⟨y₁⟩, ⟨⟨rfl⟩⟩⟩ ⟨⟨x₂⟩, ⟨y₂⟩, ⟨⟨rfl⟩⟩⟩ hx
      dsimp at hx
      subst hx
      rfl
    have hSrcCop : F.essImage (∐ SmallObject.functorObjSrcFamily K'.homFamily g.hom) :=
      h.essImage_closedUnderSmallColimits hDiscSmall
        (Discrete.functor (SmallObject.functorObjSrcFamily K'.homFamily g.hom))
        (Cofan.mk (∐ SmallObject.functorObjSrcFamily K'.homFamily g.hom)
          (Sigma.ι (SmallObject.functorObjSrcFamily K'.homFamily g.hom)))
        (coproductIsCoproduct (SmallObject.functorObjSrcFamily K'.homFamily g.hom))
        (fun x : Discrete (SmallObject.FunctorObjIndex K'.homFamily g.hom) ↦ (hKess x.as.i).1)
    have hTgtCop : F.essImage (∐ SmallObject.functorObjTgtFamily K'.homFamily g.hom) :=
      h.essImage_closedUnderSmallColimits hDiscSmall
        (Discrete.functor (SmallObject.functorObjTgtFamily K'.homFamily g.hom))
        (Cofan.mk (∐ SmallObject.functorObjTgtFamily K'.homFamily g.hom)
          (Sigma.ι (SmallObject.functorObjTgtFamily K'.homFamily g.hom)))
        (coproductIsCoproduct (SmallObject.functorObjTgtFamily K'.homFamily g.hom))
        (fun x : Discrete (SmallObject.FunctorObjIndex K'.homFamily g.hom) ↦ (hKess x.as.i).2)
    have hSpanSmall : Small.{w} (Arrow WalkingSpan) :=
      ⟨ULift.{w, 0} (Arrow WalkingSpan), ⟨Equiv.ulift.symm⟩⟩
    exact h.essImage_closedUnderSmallColimits hSpanSmall _ (colimit.cocone _) (colimit.isColimit _)
      (fun s ↦ by cases s with | none => exact hSrcCop | some b => cases b <;> assumption)
  -- Step 2: Transfinite induction along `(Cardinal.lift.{v, w} μ₀).ord.ToType`.
  let S := SmallObject.succStruct K' (Cardinal.lift.{v, w} μ₀)
  let Φ := S.iterationFunctor (Cardinal.lift.{v, w} μ₀).ord.ToType
  have hstage (j : (Cardinal.lift.{v, w} μ₀).ord.ToType) :
      F.essImage ((Φ.obj j).obj f).left ∧ rightInImageOrEpi ((Φ.obj j).obj f) := by
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      rw [hj.eq_bot]
      let e := (S.iterationFunctorObjBotIso (Cardinal.lift.{v, w} μ₀).ord.ToType).app f
      exact ⟨Functor.essImage.ofIso (Arrow.leftFunc.mapIso e).symm
               (show F.essImage (Arrow.leftFunc.obj (S.X₀.obj f)) from hfL),
             rightInImageOrEpi_of_iso e.symm hfR⟩
    | succ j hj ih =>
      let e := (S.iterationFunctorObjSuccIso j hj).app f
      have hs := hstep ((Φ.obj j).obj f) ih.1 ih.2
      exact ⟨Functor.essImage.ofIso (Arrow.leftFunc.mapIso e).symm
               (show F.essImage (Arrow.leftFunc.obj ((S.succ (Φ.obj j)).obj f)) from hs.1),
             rightInImageOrEpi_of_iso e.symm hs.2⟩
    | isSuccLimit j hj ih =>
      have hIioSmall : Small.{w} (Set.Iio j) := small_of_injective Subtype.val_injective
      have hIioArrow : Small.{w} (Arrow (Set.Iio j)) := hsmallPosetArrow (Set.Iio j) hIioSmall
      have hc : IsColimit (((evaluation _ _).obj f).mapCocone ((Set.principalSegIio j).cocone Φ)) :=
        isColimitOfPreserves ((evaluation _ _).obj f) (Φ.isColimitOfIsWellOrderContinuous j hj)
      exact ⟨h.essImage_closedUnderSmallColimits hIioArrow _ _
          (isColimitOfPreserves Arrow.leftFunc hc) (fun k ↦ (ih k.1 k.2).1), by
        by_cases hEpi : ∀ a : K'.toSet, Epi a.1.hom
        · exact Or.inr hEpi
        · exact Or.inl (h.essImage_closedUnderSmallColimits hIioArrow _ _
            (isColimitOfPreserves Arrow.rightFunc hc)
            (fun k ↦ (ih k.1 k.2).2.resolve_right hEpi))⟩
  -- Step 3: Final colimit over `(Cardinal.lift.{v, w} μ₀).ord.ToType`.
  have hOrdArrow : Small.{w} (Arrow (Cardinal.lift.{v, w} μ₀).ord.ToType) :=
    hsmallPosetArrow (Cardinal.lift.{v, w} μ₀).ord.ToType hsmallOrd
  have hcAll : IsColimit (((evaluation _ _).obj f).mapCocone (colimit.cocone Φ)) :=
    isColimitOfPreserves ((evaluation _ _).obj f) (colimit.isColimit Φ)
  exact h.essImage_closedUnderSmallColimits hOrdArrow _ _
    (isColimitOfPreserves Arrow.leftFunc hcAll) (fun j ↦ (hstage j).1)

/-- For a `w`-small generating family with endpoints in `F.essImage`, the small object
factorization at a lifted old regular rank preserves `F.essImage` on the middle object
when both endpoints of the factored arrow are in the image. -/
theorem mem_essImage_smallObject_Z
    (K' : MorphismProperty C') (hKsm : Small.{w} K'.toSet)
    (hKess : ∀ a : K'.toSet, F.essImage a.1.left ∧ F.essImage a.1.right)
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (hCard :
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      letI : OrderBot (Cardinal.lift.{v, w} μ₀).ord.ToType :=
        cardinalIterationOrderBot (Cardinal.lift.{v, w} μ₀)
      K'.IsCardinalForSmallObjectArgument (Cardinal.lift.{v, w} μ₀))
    (f : Arrow C') (hfL : F.essImage f.left) (hfR : F.essImage f.right) :
    letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI : OrderBot (Cardinal.lift.{v, w} μ₀).ord.ToType :=
      cardinalIterationOrderBot (Cardinal.lift.{v, w} μ₀)
    letI : K'.IsCardinalForSmallObjectArgument (Cardinal.lift.{v, w} μ₀) := hCard
    F.essImage ((SmallObject.functorialFactorizationData K' (Cardinal.lift.{v, w} μ₀)).Z.obj f) :=
  h.mem_essImage_smallObject_Z_of_right_or_epi K' hKsm hKess μ₀ hCard f hfL (Or.inl hfR)

/-- For an epimorphic generating family, the small object factorization at a lifted old
regular rank preserves `F.essImage` on the middle object when the source is in the image.
Each attaching square is determined by its generator and its top arrow. -/
theorem mem_essImage_smallObject_Z_of_epi
    (K' : MorphismProperty C') (hKsm : Small.{w} K'.toSet)
    (hKess : ∀ a : K'.toSet, F.essImage a.1.left ∧ F.essImage a.1.right)
    (hEpi : ∀ a : K'.toSet, Epi a.1.hom)
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (hCard :
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      letI : OrderBot (Cardinal.lift.{v, w} μ₀).ord.ToType :=
        cardinalIterationOrderBot (Cardinal.lift.{v, w} μ₀)
      K'.IsCardinalForSmallObjectArgument (Cardinal.lift.{v, w} μ₀))
    (f : Arrow C') (hfL : F.essImage f.left) :
    letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI : OrderBot (Cardinal.lift.{v, w} μ₀).ord.ToType :=
      cardinalIterationOrderBot (Cardinal.lift.{v, w} μ₀)
    letI : K'.IsCardinalForSmallObjectArgument (Cardinal.lift.{v, w} μ₀) := hCard
    F.essImage ((SmallObject.functorialFactorizationData K' (Cardinal.lift.{v, w} μ₀)).Z.obj f) :=
  h.mem_essImage_smallObject_Z_of_right_or_epi K' hKsm hKess μ₀ hCard f hfL (Or.inr hEpi)

end SharedSmallCore

end SharedCore

/-! ### Part 3: Lifting `SharedSmallCore` along `changeBaseLift J` -/

section ChangeBaseCore

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  (J : S ⥤ S') [J.Monoidal]

/-- The target of the add-object cell comparison identifies the raised point. -/
def changeBaseLift_pointIso :
    (changeBaseLift.{w, v} J).obj (point.{w, w, u} S) ≅ point.{max w v, max w v, u'} S' :=
  Arrow.rightFunc.mapIso (changeBaseLift_addObject_arrowIso.{w, v} J).symm

/-- The source of the add-object cell comparison identifies the raised empty category. -/
def changeBaseLift_emptyIso :
    (changeBaseLift.{w, v} J).obj (empty.{w, w, u} S) ≅ empty.{max w v, max w v, u'} S' :=
  Arrow.leftFunc.mapIso (changeBaseLift_addObject_arrowIso.{w, v} J).symm

variable [HasInitial S] [HasInitial S']
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [PreservesColimit (Functor.empty.{0} S) J]

/-- A shared-small-core presentable enlargement `SharedSmallCore J` on the base monoidal category
lifts automatically to `SharedSmallCore (changeBaseLift.{w, v} J)` on enriched categories. -/
def SharedSmallCore.liftEnriched
    [IsLocallyPresentable.{w} S] [HasColimitsOfSize.{max w v, max w v} S']
    [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
    [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
    [∀ X : S', PreservesColimitsOfSize.{max w v, max w v} (tensorLeft X)]
    [∀ X : S', PreservesColimitsOfSize.{max w v, max w v} (tensorRight X)]
    [HasColimitsOfSize.{max w v, max w v} (EnrichedCat.{max w v, u', max w v} S')]
    (h : SharedSmallCore J) :
    letI : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} S) :=
      EnrichedCocompleteness.locallyPresentable
    SharedSmallCore (changeBaseLift.{w, v} J) := by
  let : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} S) :=
    EnrichedCocompleteness.locallyPresentable
  have : Fact h.rank.IsRegular := h.rank_regular
  have : Fact (Cardinal.lift.{v, w} h.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
  have : Small.{w} (Option (Subtype h.generator)) :=
    small_of_injective ((equivShrink.{w} (Subtype h.generator)).optionCongr).injective
  have hIsoEq :
      (ObjectProperty.ofObj (generatorFamily h.generator)).map (changeBaseLift.{w, v} J) =
      (ObjectProperty.ofObj (generatorFamily h.imageGen)).isoClosure := by
    ext C'
    constructor
    · rintro ⟨_, ⟨_ | K⟩, ⟨e⟩⟩
      · exact ⟨point S', (⟨none⟩ : ObjectProperty.ofObj (generatorFamily h.imageGen) _),
          ⟨e.symm ≪≫ changeBaseLift_pointIso J⟩⟩
      · exact ⟨_,
          ObjectProperty.ofObj.mk (some (⟨J.obj K.1, ObjectProperty.ofObj.mk K⟩ : Subtype h.imageGen)),
          ⟨e.symm ≪≫ (changeBaseLift_walkingArrowIso J K.1).symm⟩⟩
    · rintro ⟨_, ⟨_ | ⟨_, ⟨K⟩⟩⟩, ⟨e⟩⟩
      · exact ⟨point S, (⟨none⟩ : ObjectProperty.ofObj (generatorFamily h.generator) _),
          ⟨changeBaseLift_pointIso J ≪≫ e.symm⟩⟩
      · exact ⟨walkingArrow K.1,
          (⟨some K⟩ : ObjectProperty.ofObj (generatorFamily h.generator) _),
          ⟨(changeBaseLift_walkingArrowIso J K.1).symm ≪≫ e.symm⟩⟩
  refine
    { fullyFaithful := fullyFaithful_changeBaseLift J h.fullyFaithful
      preservesColimits := preservesColimitsOfSize_changeBaseLift J
      rank := h.rank
      rank_regular := h.rank_regular
      generator := ObjectProperty.ofObj (generatorFamily h.generator)
      generator_small := inferInstance
      generator_strong := generatorFamily_isStrongGenerator h.generator_strong
      generator_presentable := by
        rintro _ ⟨_ | K⟩
        · exact point_isCardinalPresentable h.rank
        · have : IsCardinalPresentable K.1 h.rank := h.generator_presentable K.1 K.2
          exact walking_isCardinalPresentable h.rank K.1
      image_strong := by
        rw [hIsoEq]
        refine (isStrongGenerator_iff_isoClosure ?_).1
          (generatorFamily_isStrongGenerator h.imageGen_isStrongGenerator)
        ext C'
        constructor
        · exact fun hC ↦ ⟨C', hC, ⟨Iso.refl C'⟩⟩
        · rintro ⟨Y, ⟨Z, hZ, ⟨e1⟩⟩, ⟨e2⟩⟩
          exact ⟨Z, hZ, ⟨e2 ≪≫ e1⟩⟩
      image_presentable := by
        rintro C' ⟨_, ⟨_ | K⟩, ⟨e⟩⟩
        · have : IsCardinalPresentable (point.{max w v, max w v, u'} S')
              (Cardinal.lift.{v, w} h.rank) := point_isCardinalPresentable _
          exact isCardinalPresentable_of_iso ((changeBaseLift_pointIso J).symm ≪≫ e) _
        · have : IsCardinalPresentable (J.obj K.1) (Cardinal.lift.{v, w} h.rank) :=
            h.imageGen_presentable _ ⟨K⟩
          have : IsCardinalPresentable (walkingArrow (J.obj K.1)) (Cardinal.lift.{v, w} h.rank) :=
            walking_isCardinalPresentable _ _
          exact isCardinalPresentable_of_iso (changeBaseLift_walkingArrowIso J K.1 ≪≫ e) _ }

end ChangeBaseCore

section SmallObjectAndSurjectivity

open CategoryTheory.SmallObject

section SmallObjectZAccessible

variable {C : Type*} [Category.{w} C] [HasColimitsOfSize.{w, w} C]
  {I : Type*} {A B : I → C} (f : ∀ i, A i ⟶ B i)
  [∀ {X S : C} (p : X ⟶ S), HasColimitsOfShape (Discrete (FunctorObjIndex f p)) C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {J : Type w} [SmallCategory J] [IsCardinalFiltered J κ]

private noncomputable def soCell {p : Arrow C} {i : I} (s : CategoryTheory.Arrow.mk (f i) ⟶ p) :
    B i ⟶ functorObj f p.hom :=
  haveI : HasCoproduct (functorObjTgtFamily f p.hom) := HasColimitsOfShape.has_colimit _
  Sigma.ι (functorObjTgtFamily f p.hom) ⟨i, s.left, s.right, s.w⟩ ≫ ρFunctorObj f p.hom

@[reassoc]
private theorem soCell_naturality {p q : Arrow C} {i : I} (s : CategoryTheory.Arrow.mk (f i) ⟶ p)
    (m : p ⟶ q) : soCell f s ≫ functorMap f m = soCell f (s ≫ m) := by
  have : HasCoproduct (functorObjTgtFamily f p.hom) := HasColimitsOfShape.has_colimit _
  have : HasCoproduct (functorObjTgtFamily f q.hom) := HasColimitsOfShape.has_colimit _
  simp [soCell, functorMap, ι_functorMapTgt_assoc f m i s.left s.right s.w _ rfl _ rfl]

@[reassoc]
private theorem soCell_boundary {p : Arrow C} {i : I} (s : CategoryTheory.Arrow.mk (f i) ⟶ p) :
    f i ≫ soCell f s = s.left ≫ ιFunctorObj f p.hom :=
  FunctorObjIndex.comm f p.hom ⟨i, s.left, s.right, s.w⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesColimit_cellAttachment_local
    (hκ : ∀ i, IsCardinalPresentable (CategoryTheory.Arrow.mk (f i)) κ) (D : J ⥤ Arrow C) :
    PreservesColimit D (SmallObject.functor f) := by
  have : EssentiallySmall.{w} J := essentiallySmall_of_small
  constructor
  intro c hc
  refine ⟨Comma.fstSndJointlyReflectColimit (L := 𝟭 C) (R := 𝟭 C) ?_ ?_⟩
  · let hleft := isColimitOfPreserves Arrow.leftFunc hc
    have homColimit (i : I) : IsColimit ((coyoneda.obj (op (CategoryTheory.Arrow.mk (f i)))).mapCocone c) := by
      let := hκ i
      let := preservesColimitsOfShape_of_isCardinalPresentable (CategoryTheory.Arrow.mk (f i)) κ J
      exact isColimitOfPreserves _ hc
    let F := D ⋙ SmallObject.functor f ⋙ Arrow.leftFunc
    change IsColimit ((SmallObject.functor f ⋙ Arrow.leftFunc).mapCocone c)
    let leftCocone (s : Cocone F) : Cocone (D ⋙ Arrow.leftFunc) :=
      ⟨s.pt, Functor.whiskerLeft D (Functor.whiskerRight (ε f) Arrow.leftFunc) ≫ s.ι⟩
    have left_fac (s : Cocone F) (j : J) :
        (c.ι.app j).left ≫ hleft.desc (leftCocone s) =
          ιFunctorObj f (D.obj j).hom ≫ s.ι.app j := hleft.fac (leftCocone s) j
    let cellCocone (s : Cocone F) (i : I) :
        Cocone (D ⋙ coyoneda.obj (op (CategoryTheory.Arrow.mk (f i)))) :=
      ⟨B i ⟶ s.pt, { app := fun j ↦ TypeCat.ofHom (fun t ↦ soCell f (i := i) t ≫ s.ι.app j)
                     naturality := fun j j' e ↦ by
                       ext t
                       change soCell f (t ≫ D.map e) ≫ s.ι.app j' = soCell f t ≫ s.ι.app j
                       rw [← soCell_naturality_assoc]
                       exact congrArg (soCell f t ≫ ·) (s.w e) }⟩
    let liftCell (s : Cocone F) (i : I) := (homColimit i).desc (cellCocone s i)
    have liftCell_fac (s : Cocone F) {i : I} {j : J} (t : CategoryTheory.Arrow.mk (f i) ⟶ D.obj j) :
        liftCell s i (t ≫ c.ι.app j) = soCell f t ≫ s.ι.app j :=
      ConcreteCategory.congr_hom ((homColimit i).fac (cellCocone s i) j) t
    let lift (s : Cocone F) : functorObj f c.pt.hom ⟶ s.pt :=
      haveI : HasCoproduct (functorObjTgtFamily f c.pt.hom) := HasColimitsOfShape.has_colimit _
      haveI : HasCoproduct (functorObjSrcFamily f c.pt.hom) := HasColimitsOfShape.has_colimit _
      pushout.desc (hleft.desc (leftCocone s)) (Sigma.desc (fun x ↦
        liftCell s x.i (Arrow.homMk x.t x.b x.w))) (by
          ext x
          rcases x with ⟨i, t, b, w⟩
          let p : CategoryTheory.Arrow.mk (f i) ⟶ c.pt := Arrow.homMk t b w
          let := hκ i
          obtain ⟨j, q, hq⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc p
          simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_comp_desc]
          change p.left ≫ hleft.desc (leftCocone s) = f i ≫ liftCell s i p
          rw [← hq, liftCell_fac, soCell_boundary_assoc]
          change (q.left ≫ (c.ι.app j).left) ≫ hleft.desc (leftCocone s) =
            q.left ≫ ιFunctorObj f (D.obj j).hom ≫ s.ι.app j
          rw [Category.assoc, left_fac])
    refine { desc := lift, fac := ?_, uniq := ?_ }
    · intro s j
      have : HasCoproduct (functorObjTgtFamily f (D.obj j).hom) := HasColimitsOfShape.has_colimit _
      have : HasCoproduct (functorObjTgtFamily f c.pt.hom) := HasColimitsOfShape.has_colimit _
      change functorMap f (c.ι.app j) ≫ lift s = s.ι.app j
      apply pushout.hom_ext
      · change ιFunctorObj f (D.obj j).hom ≫ functorMap f (c.ι.app j) ≫ lift s = _
        rw [ιFunctorObj_naturality_assoc]
        change (c.ι.app j).left ≫ pushout.inl _ _ ≫ pushout.desc _ _ _ = _
        rw [pushout.inl_desc, left_fac]
      · ext x
        rcases x with ⟨i, t, b, w⟩
        let q : CategoryTheory.Arrow.mk (f i) ⟶ D.obj j := Arrow.homMk t b w
        let ιj : D.obj j ⟶ c.pt := c.ι.app j
        have eq : soCell f q ≫ functorMap f ιj ≫ lift s = soCell f q ≫ s.ι.app j := by
          rw [soCell_naturality_assoc f q ιj]
          change (Sigma.ι _ _ ≫ pushout.inr _ _) ≫ pushout.desc _ _ _ = _
          rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
          exact liftCell_fac s q
        simpa only [soCell, q, ιj, Arrow.homMk_left, Arrow.homMk_right, Category.assoc] using! eq
    · intro s m hm
      have : HasCoproduct (functorObjTgtFamily f c.pt.hom) := HasColimitsOfShape.has_colimit _
      have hstage (j : J) : functorMap f (c.ι.app j) ≫ m = s.ι.app j := hm j
      apply pushout.hom_ext
      · change ιFunctorObj f c.pt.hom ≫ m = pushout.inl _ _ ≫ pushout.desc _ _ _
        rw [pushout.inl_desc]
        apply hleft.hom_ext
        intro j
        change (c.ι.app j).left ≫ ιFunctorObj f c.pt.hom ≫ m = _
        rw [← ιFunctorObj_naturality_assoc, hstage]
        exact (left_fac s j).symm
      · ext x
        rcases x with ⟨i, t, b, w⟩
        let p : CategoryTheory.Arrow.mk (f i) ⟶ c.pt := Arrow.homMk t b w
        let := hκ i
        obtain ⟨j, q, hq⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc p
        have eval : soCell f p ≫ lift s = liftCell s i p := by
          change (Sigma.ι (functorObjTgtFamily f c.pt.hom) ⟨i, t, b, w⟩ ≫
            pushout.inr _ _) ≫ pushout.desc _ _ _ = _
          rw [Category.assoc, pushout.inr_desc, Sigma.ι_comp_desc]
        have eq : soCell f p ≫ m = soCell f p ≫ lift s := by
          rw [eval, ← hq, ← soCell_naturality_assoc, hstage, liftCell_fac]
        simpa only [soCell, p, Arrow.homMk_left, Arrow.homMk_right, Category.assoc] using! eq
  · change IsColimit (Arrow.rightFunc.mapCocone c)
    exact isColimitOfPreserves Arrow.rightFunc hc

private theorem preservesColimit_colimit_functors_local
    {C : Type*} [Category.{w} C] {J K : Type w} [SmallCategory J] [SmallCategory K]
    [HasColimitsOfShape K C] (D : J ⥤ C) (F : K ⥤ C ⥤ C) (h : ∀ k, PreservesColimit D (F.obj k)) :
    PreservesColimit D (colimit F) := by
  let : PreservesColimit D F.flip := preservesColimit_of_evaluation F.flip D h
  let : PreservesColimit D (F.flip ⋙ colim) := inferInstance
  exact preservesColimit_of_natIso D (colimitFlipIsoCompColim F.flip).symm

private theorem preservesColimit_iteration_local
    {C : Type*} [Category.{w} C] {J K : Type w} [SmallCategory J]
    [LinearOrder K] [OrderBot K] [SuccOrder K] [WellFoundedLT K] [HasIterationOfShape K C]
    (D : J ⥤ C) {F : C ⥤ C} (ε : 𝟭 C ⟶ F) (hF : ∀ G : J ⥤ C, PreservesColimit G F) :
    PreservesColimit D ((SuccStruct.ofNatTrans ε).iteration K) := by
  let Φ := SuccStruct.ofNatTrans ε
  have h (k : K) : PreservesColimit D ((Φ.iterationFunctor K).obj k) := by
    induction k using SuccOrder.limitRecOn with
    | isMin k hk =>
      rw [show k = ⊥ from le_antisymm (hk bot_le) bot_le]
      let : PreservesColimit D Φ.X₀ := inferInstanceAs (PreservesColimit D (𝟭 C))
      exact preservesColimit_of_natIso D (Φ.iterationFunctorObjBotIso K).symm
    | succ k hk ih =>
      let := ih
      let := hF (D ⋙ (Φ.iterationFunctor K).obj k)
      have inst : PreservesColimit D (Φ.succ ((Φ.iterationFunctor K).obj k)) :=
        inferInstanceAs (PreservesColimit D (((Φ.iterationFunctor K).obj k) ⋙ F))
      exact preservesColimit_of_natIso D (Φ.iterationFunctorObjSuccIso k hk).symm
    | isSuccLimit k hk ih =>
      let := hasColimitsOfShape_of_isSuccLimit C k hk
      let G := (Set.principalSegIio k).monotone.functor ⋙ Φ.iterationFunctor K
      let c := (Set.principalSegIio k).cocone (Φ.iterationFunctor K)
      let hc := (Φ.iterationFunctor K).isColimitOfIsWellOrderContinuous k hk
      let := preservesColimit_colimit_functors_local D G (fun j ↦ ih j.1 j.2)
      exact preservesColimit_of_natIso D (colimit.isoColimitCocone ⟨c, hc⟩)
  exact preservesColimit_colimit_functors_local D _ h

/-- Accessibility of the middle object functor `(SmallObject.functorialFactorizationData G κ).Z`. -/
private theorem isCardinalAccessible_smallObject_Z
    {C : Type*} [Category.{w} C] [HasColimitsOfSize.{w, w} C]
    (G : MorphismProperty C) [IsSmall.{w} G] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hA : ∀ a : G.toSet, IsCardinalPresentable a.1.left κ)
    (hB : ∀ a : G.toSet, IsCardinalPresentable a.1.right κ)
    [letI : OrderBot κ.ord.ToType := cardinalIterationOrderBot κ;
      G.IsCardinalForSmallObjectArgument κ] :
    letI : OrderBot κ.ord.ToType := cardinalIterationOrderBot κ
    (SmallObject.functorialFactorizationData G κ).Z.IsCardinalAccessible κ := by
  let : OrderBot κ.ord.ToType := cardinalIterationOrderBot κ
  refine ⟨fun J _ _ ↦ ?_⟩
  have : LocallySmall.{w} C := locallySmall_self C
  let := SmallObject.hasColimitsOfShape_discrete G κ
  have hArrow (a : G.toSet) : IsCardinalPresentable (CategoryTheory.Arrow.mk (G.homFamily a)) κ := by
    let := hA a
    let := hB a
    exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) (G.homFamily a)
  have hIteration : PreservesColimitsOfShape J (iteration G κ) := by
    constructor
    intro D
    exact preservesColimit_iteration_local D (ε G.homFamily)
      (preservesColimit_cellAttachment_local G.homFamily hArrow)
  change PreservesColimitsOfShape J (iteration G κ ⋙ Arrow.leftFunc)
  infer_instance

end SmallObjectZAccessible

/-- Adaptation of `CardinalSurjectivity.exists_small_surjectivity_presentation` at an explicit
regular cardinal `κ` with `μ.SharplyLT κ`. -/
private theorem exists_surjectivity_presentation_at
    {C : Type*} [Category.{w} C]
    {I : Type w} {μ : Cardinal.{w}} [Fact μ.IsRegular]
    (F G : I → C ⥤ Type w) (α : ∀ i, F i ⟶ G i)
    [∀ i, (F i).IsCardinalAccessible μ] [∀ i, (G i).IsCardinalAccessible μ]
    [IsCardinalAccessibleCategory C μ]
    {κ : Cardinal.{w}} [Fact κ.IsRegular] (hκ : μ.SharplyLT κ)
    (hI : HasCardinalLT I κ)
    (hG : ∀ {X : C}, IsCardinalPresentable X μ → ∀ i, HasCardinalLT ((G i).obj X) κ)
    {X : C} (hX : ∀ i, Function.Surjective ((α i).app X)) :
    ∃ (J : Type w) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ),
      ((isCardinalPresentable C κ) ⊓
        (fun Y : C ↦ ∀ i, Function.Surjective ((α i).app Y))).colimitsOfShape J X := by
  classical
  let P : ObjectProperty C := fun Y ↦ ∀ i, Function.Surjective ((α i).app Y)
  obtain ⟨J₀, _, _, ⟨p₀⟩⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C μ).exists_colimitsOfShape X
  obtain ⟨J, _, hJ, e, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ μ
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J μ
  let p := p₀.reindex e
  have hstep (j : J) (i : I) (y : (G i).obj (p.diag.obj j)) :
      ∃ (k : J) (e' : j ⟶ k) (x : (F i).obj (p.diag.obj k)),
        (α i).app (p.diag.obj k) x = (G i).map (p.diag.map e') y := by
    obtain ⟨x, hx⟩ := hX i ((G i).map (p.ι.app j) y)
    let := (F i).preservesColimitsOfShape_of_isCardinalAccessible μ J
    let := (G i).preservesColimitsOfShape_of_isCardinalAccessible μ J
    obtain ⟨l, z, hz⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (F i) p.isColimit) x
    have heq : (G i).map (p.ι.app l) ((α i).app (p.diag.obj l) z) =
        (G i).map (p.ι.app j) y :=
      (congr_hom ((α i).naturality (p.ι.app l)) z).symm.trans
        ((congrArg ((α i).app X) hz).trans hx)
    obtain ⟨k, a, b, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff
      (p.diag ⋙ G i) (isColimitOfPreserves (G i) p.isColimit)).1 heq
    exact ⟨k, b, (F i).map (p.diag.map a) z,
      (congr_hom ((α i).naturality (p.diag.map a)) z).trans hk⟩
  let liftAt (j : J) (i : I) (y : (G i).obj (p.diag.obj j)) := (hstep j i y).choose
  let K := Subtype (IsCardinalFilteredAndHasCardinalLT μ κ J)
  let L : K ⥤ C := functor μ κ p
  let good := { A : K // P (L.obj A) }
  have exists_good (A : Set J) (hA : HasCardinalLT A κ) : ∃ B : good, A ⊆ B.val.val := by
    let requested (B : Set J) := B ∪ Set.range
      (fun t : (Σ j : B, Σ i : I, (G i).obj (p.diag.obj j.val)) ↦ liftAt t.1.val t.2.1 t.2.2)
    have hrequested (B : Set J) (hB : HasCardinalLT B κ) : HasCardinalLT (requested B) κ := by
      refine hasCardinalLT_union
        ((Cardinal.IsRegular.aleph0_le (show μ.IsRegular from Fact.out)).trans hκ.le)
        hB (HasCardinalLT.of_surjective ?_ _ Set.rangeFactorization_surjective)
      exact hasCardinalLT_sigma _ _ hB fun j ↦ hasCardinalLT_sigma _ _ hI (hG (p.prop_diag_obj j.val))
    have chooseNext (B : Set J) (hB : HasCardinalLT B κ) :
        ∃ B' : Set J, requested B ⊆ B' ∧ IsCardinalFiltered B' μ ∧ HasCardinalLT B' κ :=
      hκ.exists_isCardinalFiltered_set (requested B) (hrequested B hB)
    let next (B : Set J) := if hB : HasCardinalLT B κ then (chooseNext B hB).choose else B
    have next_spec (B : Set J) (hB : HasCardinalLT B κ) :
        requested B ⊆ next B ∧ IsCardinalFiltered (next B) μ ∧ HasCardinalLT (next B) κ := by
      have e' : next B = (chooseNext B hB).choose := dite_eq_left hB
      rw [e']; exact (chooseNext B hB).choose_spec
    have hnext (B : Set J) : B ≤ next B := by
      by_cases hB : HasCardinalLT B κ
      · exact Set.subset_union_left.trans (next_spec B hB).1
      · simp [next, hB]
    let stages (n : μ.ord.ToType) := supTransfiniteIterate next n A
    have hmono : Monotone stages := supTransfiniteIterate_monotone _ hnext
    have hsmall (n : μ.ord.ToType) : HasCardinalLT (stages n) κ := by
      induction n using SuccOrder.limitRecOn with
      | isMin n hn =>
        have := Cardinal.nonempty_ord_toType (c := μ) (Cardinal.IsRegular.ne_zero Fact.out)
        let := WellFoundedLT.toOrderBot μ.ord.ToType
        simpa [stages, hn.eq_bot] using hA
      | succ n hn ih =>
        dsimp only [stages]
        rw [supTransfiniteIterate_succ_of_not_isMax _ _ hn]
        exact (next_spec _ ih).2.2
      | isSuccLimit n hn ih =>
        dsimp only [stages]
        rw [supTransfiniteIterate_limit _ _ hn, Set.iSup_eq_iUnion]
        exact hasCardinalLT_iUnion _
          (HasCardinalLT.of_injective (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ.lt)
            _ Subtype.val_injective) (fun j ↦ ih _ j.prop)
    have hμ : μ.IsRegular := Fact.out
    let : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ.aleph0_le
    let B := ⋃ n, stages n
    have hstep' (n : μ.ord.ToType) : stages (Order.succ n) = next (stages n) :=
      supTransfiniteIterate_succ _ _ _
    have hAB : A ⊆ B := by
      have := Cardinal.nonempty_ord_toType (c := μ) hμ.ne_zero
      let := WellFoundedLT.toOrderBot μ.ord.ToType
      exact (by simp [stages] : A ⊆ stages ⊥).trans (Set.subset_iUnion _ _)
    have hBfilt : IsCardinalFiltered B μ :=
      isCardinalFiltered_preorder _ _ (fun Z f hZ ↦ by
        have hZ' := (hasCardinalLT_iff_cardinal_mk_lt _ _).2 hZ
        have (z : Z) : ∃ n, (f z).val ∈ stages n := Set.mem_iUnion.1 (f z).prop
        choose n hn using this
        let l := IsCardinalFiltered.max n hZ'
        let : IsCardinalFiltered (stages (Order.succ l)) μ :=
          hstep' l ▸ (next_spec _ (hsmall l)).2.1
        let v (z : Z) : stages (Order.succ l) :=
          ⟨(f z).val, hmono ((leOfHom (IsCardinalFiltered.toMax n hZ' z)).trans (Order.le_succ l)) (hn z)⟩
        let z0 := IsCardinalFiltered.max v hZ'
        exact ⟨⟨z0.val, Set.subset_iUnion _ _ z0.prop⟩, fun z ↦ leOfHom (IsCardinalFiltered.toMax v hZ' z)⟩)
    have hBsmall : HasCardinalLT B κ :=
      hasCardinalLT_iUnion _ (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ.lt) hsmall
    let B' : K := ⟨B, hBfilt, hBsmall⟩
    have hB' : P (L.obj B') := by
      let : IsCardinalFiltered B'.val μ := B'.prop.1
      let : CategoryTheory.IsFiltered B'.val := isFiltered_of_isCardinalFiltered B'.val μ
      have : EssentiallySmall.{w} B'.val := essentiallySmall_of_small
      let : HasColimitsOfShape B'.val C := HasCardinalFilteredColimits.hasColimitsOfShape C μ B'.val
      intro i y
      let := (G i).preservesColimitsOfShape_of_isCardinalAccessible μ B'.val
      let E := B'.val.mono_coe.functor ⋙ p.diag
      obtain ⟨j, z, hz⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves (G i) (colimit.isColimit E)) y
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 j.prop
      have hmem : liftAt j.val i z ∈ stages (Order.succ n) := by
        rw [hstep']
        exact (next_spec _ (hsmall n)).1 (Or.inr ⟨⟨⟨j.val, hn⟩, i, z⟩, rfl⟩)
      obtain ⟨e', x, hx⟩ := (hstep j.val i z).choose_spec
      let k' : B'.val := ⟨liftAt j.val i z, Set.subset_iUnion _ _ hmem⟩
      refine ⟨(F i).map (colimit.ι E k') x, ?_⟩
      calc _ = (G i).map (colimit.ι E k') ((α i).app (E.obj k') x) :=
              congr_hom ((α i).naturality (colimit.ι E k')) x
           _ = (G i).map (colimit.ι E j) z := by
              change (G i).map (colimit.ι E k') ((α i).app (p.diag.obj (liftAt j.val i z)) x) = _
              rw [hx]
              exact congr_hom (((G i).map_comp (E.map (homOfLE (leOfHom e') : j ⟶ k'))
                (colimit.ι E k')).symm.trans
                ((G i).congr_map (colimit.w E (homOfLE (leOfHom e') : j ⟶ k')))) z
           _ = y := hz
    exact ⟨⟨B', hB'⟩, hAB⟩
  let : IsCardinalFiltered good κ := isCardinalFiltered_preorder good κ (fun Z A hA ↦ by
    obtain ⟨B, hB⟩ := exists_good (⋃ z, (A z).val.val)
      (hasCardinalLT_iUnion _ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hA)
        (fun z ↦ (A z).val.prop.2))
    exact ⟨B, fun z ↦ (Set.subset_iUnion (fun z ↦ (A z).val.val) z).trans hB⟩)
  let : CategoryTheory.IsFiltered good := isFiltered_of_isCardinalFiltered good κ
  let : IsDirectedOrder good := CategoryTheory.IsFiltered.isDirectedOrder good
  let hmon : Monotone (Subtype.val : good → K) := fun _ _ h ↦ h
  let : hmon.functor.Final := (Monotone.final_functor_iff hmon).2 fun B ↦ exists_good B.val B.prop.2
  let D : good ⥤ C := hmon.functor ⋙ L
  let c : Cocone D := (cocone μ κ p).whisker hmon.functor
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv _ _).symm (isColimit μ κ p)
  refine ⟨good, inferInstance, inferInstance, ⟨⟨D, c.ι, hc⟩, fun B ↦ ⟨?_, B.prop⟩⟩⟩
  let E := B.val.val.mono_coe.functor ⋙ p.diag
  let (b : B.val.val) : IsCardinalPresentable (E.obj b) κ := by
    let : IsCardinalPresentable (E.obj b) μ := p.prop_diag_obj b.val
    exact isCardinalPresentable_of_le _ hκ.le
  exact isCardinalPresentable_of_isColimit _ (colimit.isColimit E) κ
    ((hasCardinalLT_arrow_iff_of_isThin _ _
      ((Cardinal.IsRegular.aleph0_le (show μ.IsRegular from Fact.out)).trans hκ.le)).2 B.val.prop.2)

end SmallObjectAndSurjectivity

/-! ### Part 4: Compatible same-model enlargement and `w`-small stability rank -/

section CompatibleEnlargement

/-- A **compatible same-model enlargement** of an excellent Cartesian model category `S` to an
excellent Cartesian model category `S'` along a strong monoidal functor `J : S ⥤ S'`
(Low, *The heart of a combinatorial model category*, Remark 5.15):
1. `J` is a `SharedSmallCore` presentable enlargement;
2. `S` has `w`-small generating cofibrations `I₀` and generating trivial cofibrations `J₀` whose
   `J`-images generate the cofibrations and trivial cofibrations of `S'`. -/
structure CompatibleModelEnlargement
    {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
    [CartesianMonoidalCategory S] [SymmetricCategory S] [ModelCategory S]
    [CartesianMonoidalCategory S'] [SymmetricCategory S'] [ModelCategory S']
    (hS : IsExcellentModelCategory S) (hS' : IsExcellentModelCategory S')
    (J : S ⥤ S') [J.Monoidal] where
  /-- Shared-small-core presentable enlargement data on `J : S ⥤ S'`. -/
  core :
    letI := hS.isLocallyPresentable
    letI := hS'.isLocallyPresentable
    SharedSmallCore J
  /-- Shared `w`-small generating cofibrations of `S`. -/
  I₀ : MorphismProperty S
  [I₀_small : IsSmall.{w} I₀]
  /-- Shared `w`-small generating trivial cofibrations of `S`. -/
  J₀ : MorphismProperty S
  [J₀_small : IsSmall.{w} J₀]
  /-- `I₀` generates the cofibrations of `S`. -/
  cofibrations_source : cofibrations S = weakSaturation.{w} I₀
  /-- `J(I₀)` generates the cofibrations of `S'`. -/
  cofibrations_target :
    cofibrations S' = weakSaturation.{max w v} (MorphismProperty.ofHoms fun a : I₀.toSet ↦ J.map a.1.hom)
  /-- `J₀` generates the trivial cofibrations of `S`. -/
  trivialCofibrations_source : trivialCofibrations S = weakSaturation.{w} J₀
  /-- `J(J₀)` generates the trivial cofibrations of `S'`. -/
  trivialCofibrations_target :
    trivialCofibrations S' = weakSaturation.{max w v} (MorphismProperty.ofHoms fun a : J₀.toSet ↦ J.map a.1.hom)

attribute [instance] CompatibleModelEnlargement.I₀_small CompatibleModelEnlargement.J₀_small

namespace CompatibleModelEnlargement

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [CartesianMonoidalCategory S] [SymmetricCategory S] [ModelCategory S]
  [CartesianMonoidalCategory S'] [SymmetricCategory S'] [ModelCategory S']
  {hS : IsExcellentModelCategory S} {hS' : IsExcellentModelCategory S'}
  {J : S ⥤ S'} [J.Monoidal] (h : CompatibleModelEnlargement hS hS' J)

include h

/-- `J` preserves `w`-small colimits (from `h.core`). -/
theorem preservesColimits : PreservesColimitsOfSize.{w, w} J :=
  letI := hS.isLocallyPresentable
  letI := hS'.isLocallyPresentable
  h.core.preservesColimits

/-- Target generating cofibrations `J(I₀)` in `S'`. -/
abbrev I' : MorphismProperty S' :=
  MorphismProperty.ofHoms (fun a : h.I₀.toSet ↦ J.map a.1.hom)

/-- Target generating trivial cofibrations `J(J₀)` in `S'`. -/
abbrev J' : MorphismProperty S' :=
  MorphismProperty.ofHoms (fun a : h.J₀.toSet ↦ J.map a.1.hom)

theorem small_I'_toSet : Small.{w} h.I'.toSet := by
  have : Small.{w} h.I₀.toSet := inferInstance
  exact small_of_surjective
    (f := fun a : h.I₀.toSet ↦ (⟨Arrow.mk (J.map a.1.hom), ⟨a⟩⟩ : h.I'.toSet))
    (by
      rintro ⟨⟨X, Y, f⟩, hf⟩
      obtain ⟨a, ha⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
      exact ⟨a, Subtype.ext ha.symm⟩)

theorem small_J'_toSet : Small.{w} h.J'.toSet := by
  have : Small.{w} h.J₀.toSet := inferInstance
  exact small_of_surjective
    (f := fun a : h.J₀.toSet ↦ (⟨Arrow.mk (J.map a.1.hom), ⟨a⟩⟩ : h.J'.toSet))
    (by
      rintro ⟨⟨X, Y, f⟩, hf⟩
      obtain ⟨a, ha⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
      exact ⟨a, Subtype.ext ha.symm⟩)

theorem isSmall_I' : IsSmall.{max w v} h.I' :=
  have := h.small_I'_toSet; ⟨small_max_of_small.{w, v}⟩

theorem isSmall_J' : IsSmall.{max w v} h.J' :=
  have := h.small_J'_toSet; ⟨small_max_of_small.{w, v}⟩

omit h in
/-- Any functor preserving `w`-small colimits sends `weakSaturation.{w} K₀` into
`weakSaturation.{max w v} (ofHoms (F.map ∘ K₀))`. -/
private theorem weakSaturation_map_le
    {C : Type*} {C' : Type*} [Category.{w} C] [Category.{max w v} C']
    [HasColimitsOfSize.{w, w} C] [IsLocallyPresentable.{max w v} C']
    (F : C ⥤ C') [PreservesColimitsOfSize.{w, w} F]
    (K₀ : MorphismProperty C) (K' : MorphismProperty C') [IsSmall.{max w v} K']
    (hK : ∀ a : K₀.toSet, weakSaturation.{max w v} K' (F.map a.1.hom)) :
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakSaturation.{w} K₀ f → weakSaturation.{max w v} K' (F.map f) := by
  have : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
  let P : MorphismProperty C := (weakSaturation.{max w v} K').inverseImage F
  have hllp : weakSaturation.{max w v} K' = K'.rlp.llp :=
    weakSaturation_eq_llp_rlp_of_isLocallyPresentable K'
  have hP_retract : P.IsStableUnderRetracts := by
    have : (weakSaturation.{max w v} K').IsStableUnderRetracts := by rw [hllp]; infer_instance
    exact { of_retract := fun r hg ↦ (weakSaturation.{max w v} K').of_retract (r.map F) hg }
  have hP_po : P.IsStableUnderCobaseChange := by
    have : (weakSaturation.{max w v} K').IsStableUnderCobaseChange := by rw [hllp]; infer_instance
    exact { of_isPushout := fun sq hf ↦ (weakSaturation.{max w v} K').of_isPushout (sq.map F) hf }
  have hP_tc : P.IsStableUnderTransfiniteComposition.{w} := by
    have hsat : (weakSaturation.{max w v} K').IsStableUnderTransfiniteComposition.{w} := by
      rw [hllp]; infer_instance
    exact
      { isStableUnderTransfiniteCompositionOfShape := fun K _ _ _ _ ↦
          { le := fun _ _ _ ⟨t⟩ ↦ by
              have : PreservesWellOrderContinuousOfShape K F := ⟨fun j hj ↦ by
                let : Nonempty (Set.Iio j) := ⟨⟨⊥, hj.bot_lt⟩⟩
                infer_instance⟩
              exact (hsat.isStableUnderTransfiniteCompositionOfShape K).le _
                ⟨{ toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape.map F
                   map_mem := fun j hj ↦ t.map_mem j hj }⟩ } }
  have : IsWeaklySaturated.{w} P :=
    (isWeaklySaturated_iff_of_hasCoproducts P).2 ⟨hP_po, hP_tc, hP_retract⟩
  have hK0_P : K₀ ≤ P := fun _ _ f hf ↦ hK ⟨Arrow.mk f, hf⟩
  exact weakSaturation_le (W := P) hK0_P

/-- `J` preserves cofibrations. -/
theorem preserves_cofibrations {X Y : S} (f : X ⟶ Y) (hf : cofibrations S f) :
    cofibrations S' (J.map f) := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  have : PreservesColimitsOfSize.{w, w} J := h.core.preservesColimits
  have := h.isSmall_I'
  rw [h.cofibrations_source] at hf
  rw [h.cofibrations_target]
  exact weakSaturation_map_le J h.I₀ h.I'
    (fun a ↦ le_weakSaturation h.I' _ ⟨a⟩) f hf

/-- `J` preserves trivial cofibrations. -/
theorem preserves_trivialCofibrations {X Y : S} (f : X ⟶ Y) (hf : trivialCofibrations S f) :
    trivialCofibrations S' (J.map f) := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  have : PreservesColimitsOfSize.{w, w} J := h.core.preservesColimits
  have := h.isSmall_J'
  rw [h.trivialCofibrations_source] at hf
  rw [h.trivialCofibrations_target]
  exact weakSaturation_map_le J h.J₀ h.J'
    (fun a ↦ le_weakSaturation h.J' _ ⟨a⟩) f hf

/-- `J` preserves and reflects fibrations. -/
theorem fibrations_map_iff {X Y : S} (p : X ⟶ Y) :
    fibrations S' (J.map p) ↔ fibrations S p := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  let ff := h.core.fullyFaithful
  rw [← trivialCofibrations_rlp (C := S'), h.trivialCofibrations_target, rlp_weakSaturation.{max w v},
      ← trivialCofibrations_rlp (C := S), h.trivialCofibrations_source, rlp_weakSaturation.{w}]
  constructor
  · intro hp A B i hi
    have hl := hp (J.map i) (MorphismProperty.ofHoms.mk (⟨CategoryTheory.Arrow.mk i, hi⟩ : h.J₀.toSet))
    constructor
    intro f g sq
    let sq' : CommSq (J.map f) (J.map i) (J.map p) (J.map g) :=
      ⟨by rw [← J.map_comp, ← J.map_comp, sq.w]⟩
    obtain ⟨m⟩ := (hl.sq_hasLift sq').exists_lift
    refine CommSq.HasLift.mk' ⟨ff.preimage m.l,
      ff.map_injective (by rw [J.map_comp, ff.map_preimage]; exact m.fac_left),
      ff.map_injective (by rw [J.map_comp, ff.map_preimage]; exact m.fac_right)⟩
  · intro hp A B i hi
    rcases hi with ⟨a⟩
    constructor
    intro f g sq
    let f₀ := ff.preimage f
    let g₀ := ff.preimage g
    have sq₀ : CommSq f₀ a.1.hom p g₀ :=
      ⟨ff.map_injective (by rw [J.map_comp, J.map_comp, ff.map_preimage, ff.map_preimage]; exact sq.w)⟩
    obtain ⟨m⟩ := ((hp a.1.hom a.2).sq_hasLift sq₀).exists_lift
    refine CommSq.HasLift.mk' ⟨J.map m.l,
      by rw [← J.map_comp, m.fac_left, ff.map_preimage],
      by rw [← J.map_comp, m.fac_right, ff.map_preimage]⟩

/-- `J` preserves and reflects trivial fibrations. -/
theorem trivialFibrations_map_iff {X Y : S} (p : X ⟶ Y) :
    trivialFibrations S' (J.map p) ↔ trivialFibrations S p := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  let ff := h.core.fullyFaithful
  rw [← cofibrations_rlp (C := S'), h.cofibrations_target, rlp_weakSaturation.{max w v},
      ← cofibrations_rlp (C := S), h.cofibrations_source, rlp_weakSaturation.{w}]
  constructor
  · intro hp A B i hi
    have hl := hp (J.map i) (MorphismProperty.ofHoms.mk (⟨CategoryTheory.Arrow.mk i, hi⟩ : h.I₀.toSet))
    constructor
    intro f g sq
    let sq' : CommSq (J.map f) (J.map i) (J.map p) (J.map g) :=
      ⟨by rw [← J.map_comp, ← J.map_comp, sq.w]⟩
    obtain ⟨m⟩ := (hl.sq_hasLift sq').exists_lift
    refine CommSq.HasLift.mk' ⟨ff.preimage m.l,
      ff.map_injective (by rw [J.map_comp, ff.map_preimage]; exact m.fac_left),
      ff.map_injective (by rw [J.map_comp, ff.map_preimage]; exact m.fac_right)⟩
  · intro hp A B i hi
    rcases hi with ⟨a⟩
    constructor
    intro f g sq
    let f₀ := ff.preimage f
    let g₀ := ff.preimage g
    have sq₀ : CommSq f₀ a.1.hom p g₀ :=
      ⟨ff.map_injective (by rw [J.map_comp, J.map_comp, ff.map_preimage, ff.map_preimage]; exact sq.w)⟩
    obtain ⟨m⟩ := ((hp a.1.hom a.2).sq_hasLift sq₀).exists_lift
    refine CommSq.HasLift.mk' ⟨J.map m.l,
      by rw [← J.map_comp, m.fac_left, ff.map_preimage],
      by rw [← J.map_comp, m.fac_right, ff.map_preimage]⟩

/-- `J` preserves and reflects weak equivalences. -/
theorem weakEquivalences_map_iff {X Y : S} (f : X ⟶ Y) :
    weakEquivalences S' (J.map f) ↔ weakEquivalences S f := by
  let fac := MorphismProperty.factorizationData (trivialCofibrations S) (fibrations S) f
  have hi' : weakEquivalences S' (J.map fac.i) := (h.preserves_trivialCofibrations fac.i fac.hi).2
  have hp' : fibrations S' (J.map fac.p) := (h.fibrations_map_iff fac.p).2 fac.hp
  have hfac' : J.map fac.i ≫ J.map fac.p = J.map f := by rw [← J.map_comp, fac.fac]
  constructor
  · intro hf'
    have hpw' : weakEquivalences S' (J.map fac.p) :=
      (weakEquivalences S').of_precomp (J.map fac.i) (J.map fac.p) hi' (hfac'.symm ▸ hf')
    have hptf : trivialFibrations S fac.p := (h.trivialFibrations_map_iff fac.p).1 ⟨hp', hpw'⟩
    rw [← fac.fac]
    exact (weakEquivalences S).comp_mem _ _ fac.hi.2 hptf.2
  · intro hf
    have hpw : weakEquivalences S fac.p :=
      (weakEquivalences S).of_precomp fac.i fac.p fac.hi.2 (fac.fac.symm ▸ hf)
    have hptf' : trivialFibrations S' (J.map fac.p) :=
      (h.trivialFibrations_map_iff fac.p).2 ⟨fac.hp, hpw⟩
    rw [← hfac']
    exact (weakEquivalences S').comp_mem _ _ hi' hptf'.2

/-- `J` preserves fibrant objects (since `S` and `S'` are Cartesian monoidal and `J` is strong
monoidal, `J` preserves the terminal object `𝟙_ S`). -/
theorem isFibrant_map {X : S} [IsFibrant X] : IsFibrant (J.obj X) := by
  have hTermS : IsTerminal (𝟙_ S) := isTerminalTensorUnit
  have hTermS' : IsTerminal (𝟙_ S') := isTerminalTensorUnit
  have hTermJ : IsTerminal (J.obj (𝟙_ S)) :=
    hTermS'.ofIso (asIso (η J)).symm
  have hfib : fibrations S (hTermS.from X) := by
    rw [← fibration_iff]
    exact (isFibrant_iff_of_isTerminal (hTermS.from X) hTermS).1 inferInstance
  have hfib' : Fibration (J.map (hTermS.from X)) :=
    (fibration_iff _).2 ((h.fibrations_map_iff _).2 hfib)
  exact (isFibrant_iff_of_isTerminal (J.map (hTermS.from X)) hTermJ).2 hfib'

/-- `J` sends a very good cylinder of `X` in `S` to a very good cylinder of `J.obj X` in `S'`. -/
def mapCylinder {X : S} (P : Cylinder X) : Cylinder (J.obj X) where
  I := J.obj P.I
  i₀ := J.map P.i₀
  i₁ := J.map P.i₁
  π := J.map P.π
  i₀_π := by rw [← J.map_comp, P.i₀_π, J.map_id]
  i₁_π := by rw [← J.map_comp, P.i₁_π, J.map_id]
  weakEquivalence_π :=
    (weakEquivalence_iff _).2 ((h.weakEquivalences_map_iff P.π).2 ((weakEquivalence_iff _).1 P.weakEquivalence_π))

theorem isVeryGood_mapCylinder {X : S} (P : Cylinder X)
    [HasBinaryCoproduct X X] [HasBinaryCoproduct (J.obj X) (J.obj X)]
    [P.IsVeryGood] :
    (h.mapCylinder P).IsVeryGood := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  have : PreservesColimitsOfSize.{w, w} J := h.core.preservesColimits
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have hf : Fibration (h.mapCylinder P).π :=
    (fibration_iff _).2 ((h.fibrations_map_iff P.π).2 ((fibration_iff _).1 inferInstance))
  have hc : Cofibration (h.mapCylinder P).i := by
    have hcomp : (h.mapCylinder P).i = (coprodComparison J X X) ≫ J.map P.i := by
      apply coprod.hom_ext
      · rw [Precylinder.inl_i, inl_coprodComparison_assoc, ← J.map_comp, Precylinder.inl_i]
        rfl
      · rw [Precylinder.inr_i, inr_coprodComparison_assoc, ← J.map_comp, Precylinder.inr_i]
        rfl
    have : PreservesColimit (pair X X) J := inferInstance
    have : IsIso (coprodComparison J X X) := inferInstance
    have : Cofibration (J.map P.i) :=
      (cofibration_iff _).2 (h.preserves_cofibrations P.i ((cofibration_iff _).1 inferInstance))
    rw [hcomp]
    infer_instance
  have : (h.mapCylinder P).IsGood := ⟨hc⟩
  exact ⟨hf⟩

theorem map_inverts_weakEquivalences [(weakEquivalences S').IsMonoidal] :
    (weakEquivalences S).IsInvertedBy (J ⋙ homotopyBase S') := by
  intro X Y f hf
  exact Localization.inverts (weakEquivalences S').Q (weakEquivalences S') (J.map f)
    ((h.weakEquivalences_map_iff f).2 hf)

section HomotopyAndEnriched

variable [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [(weakEquivalences S').IsMonoidal]

/-- The induced strong monoidal functor `Ho(S) ⥤ Ho(S')` between homotopy categories. -/
def localizedMap : localizedModelBase S ⥤ localizedModelBase S' :=
  Localization.lift (J ⋙ homotopyBase S') h.map_inverts_weakEquivalences (homotopyBase S)

instance localizedMapLifting :
    Localization.Lifting (homotopyBase S) (weakEquivalences S) (J ⋙ homotopyBase S')
      h.localizedMap :=
  Localization.liftingLift _ _ _

instance localizedMapMonoidal : h.localizedMap.Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp (homotopyBase S) (weakEquivalences S)
    h.localizedMap (J ⋙ homotopyBase S')

/-- The monoidal comparison isomorphism `homotopyBase S ⋙ h.localizedMap ≅ J ⋙ homotopyBase S'`. -/
def localizedMapIso :
    homotopyBase S ⋙ h.localizedMap ≅ J ⋙ homotopyBase S' :=
  Localization.fac (J ⋙ homotopyBase S') h.map_inverts_weakEquivalences (homotopyBase S)

instance localizedMapIsoMonoidal : h.localizedMapIso.hom.IsMonoidal :=
  Localization.Monoidal.lifting_isMonoidal (homotopyBase S) (weakEquivalences S)
    h.localizedMap (J ⋙ homotopyBase S')

omit [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)] in
/-- The induced functor `Ho(S) ⥤ Ho(S')` is fully faithful. -/
theorem localizedMap_map_bijective (X Y : S) :
    Function.Bijective
      (fun φ : (homotopyBase S).obj X ⟶ (homotopyBase S).obj Y ↦ h.localizedMap.map φ) := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  have : HasFiniteColimits S := hasFiniteColimits_of_hasColimitsOfSize S
  have : HasFiniteColimits S' := hasFiniteColimits_of_hasColimitsOfSize S'
  let := hS.allCofibrant X
  let := hS'.allCofibrant (J.obj X)
  let ff := h.core.fullyFaithful
  -- Reduce to a fibrant target `R` via a fibrant replacement `r : Y ↣~ R` in `S`.
  have hTermS : IsTerminal (𝟙_ S) := isTerminalTensorUnit
  let fac := MorphismProperty.factorizationData (trivialCofibrations S) (fibrations S) (hTermS.from Y)
  let R := fac.Z
  have : IsFibrant R :=
    (isFibrant_iff_of_isTerminal fac.p hTermS).2 ((fibration_iff _).2 fac.hp)
  have : IsFibrant (J.obj R) := h.isFibrant_map
  have hrW : weakEquivalences S fac.i := fac.hi.2
  have : IsIso ((homotopyBase S).map fac.i) :=
    Localization.inverts (weakEquivalences S).Q (weakEquivalences S) fac.i hrW
  have : IsIso (h.localizedMap.map ((homotopyBase S).map fac.i)) := inferInstance
  -- Bijectivity at `(X, R)`:
  have hbijR : Function.Bijective
      (fun φ : (homotopyBase S).obj X ⟶ (homotopyBase S).obj R ↦ h.localizedMap.map φ) := by
    let eX := h.localizedMapIso.app X
    let eR := h.localizedMapIso.app R
    suffices hbij' : Function.Bijective
        (fun φ : (homotopyBase S).obj X ⟶ (homotopyBase S).obj R ↦
          eX.inv ≫ h.localizedMap.map φ ≫ eR.hom) by
      have hIsoBij : Function.Bijective
          (fun ψ : h.localizedMap.obj ((homotopyBase S).obj X) ⟶
              h.localizedMap.obj ((homotopyBase S).obj R) ↦ eX.inv ≫ ψ ≫ eR.hom) :=
        ⟨fun a b hab ↦ by
          dsimp only at hab
          have := (cancel_epi eX.inv).1 hab
          exact (cancel_mono eR.hom).1 this,
         fun c ↦ ⟨eX.hom ≫ c ≫ eR.inv, by simp⟩⟩
      exact ⟨fun a b hab ↦ hbij'.1 (by dsimp only at hab ⊢; rw [hab]), fun y ↦ by
        obtain ⟨x, hx⟩ := hbij'.2 (eX.inv ≫ y ≫ eR.hom)
        exact ⟨x, hIsoBij.1 hx⟩⟩
    have hnat (g : X ⟶ R) :
        eX.inv ≫ h.localizedMap.map ((homotopyBase S).map g) ≫ eR.hom =
          (homotopyBase S').map (J.map g) := by
      have hn := h.localizedMapIso.hom.naturality g
      change h.localizedMap.map ((homotopyBase S).map g) ≫ eR.hom =
        eX.hom ≫ (homotopyBase S').map (J.map g) at hn
      rw [hn, Iso.inv_hom_id_assoc]
    constructor
    · intro φ₁ φ₂ heq
      obtain ⟨f₁, hf₁⟩ := map_surjective_of_isLocalization (weakEquivalences S).Q X R φ₁
      obtain ⟨f₂, hf₂⟩ := map_surjective_of_isLocalization (weakEquivalences S).Q X R φ₂
      rw [← hf₁, ← hf₂] at heq ⊢
      change eX.inv ≫ h.localizedMap.map ((homotopyBase S).map f₁) ≫ eR.hom =
        eX.inv ≫ h.localizedMap.map ((homotopyBase S).map f₂) ≫ eR.hom at heq
      rw [hnat f₁, hnat f₂] at heq
      have : HasBinaryCoproduct X X :=
        ((hasColimitsOfSizeShrink.{0, 0, w, w} S).has_colimits_of_shape _).has_colimit _
      have : HasBinaryCoproduct (J.obj X) (J.obj X) :=
        ((hasColimitsOfSizeShrink.{0, 0, max w v, max w v} S').has_colimits_of_shape _).has_colimit _
      obtain ⟨P₀, hP₀⟩ := Cylinder.exists_very_good X
      have : P₀.IsVeryGood := hP₀
      have : (h.mapCylinder P₀).IsVeryGood := h.isVeryGood_mapCylinder P₀
      obtain ⟨hl⟩ := exists_fixedCylinderHomotopy (Y := J.obj R) (h.mapCylinder P₀) heq
      let hl₀ : P₀.LeftHomotopy f₁ f₂ :=
        { h := ff.preimage hl.h
          h₀ := ff.map_injective (by rw [J.map_comp, ff.map_preimage]; exact hl.h₀)
          h₁ := ff.map_injective (by rw [J.map_comp, ff.map_preimage]; exact hl.h₁) }
      exact (LeftHomotopyRel.iff_map_eq (weakEquivalences S).Q X R).1 ⟨P₀, ⟨hl₀⟩⟩
    · intro ψ
      obtain ⟨g', hg'⟩ := map_surjective_of_isLocalization (weakEquivalences S').Q (J.obj X) (J.obj R) ψ
      refine ⟨(homotopyBase S).map (ff.preimage g'), ?_⟩
      dsimp only
      rw [hnat, ff.map_preimage]
      exact hg'
  -- Transfer bijectivity from `(X, R)` back to `(X, Y)`.
  constructor
  · intro φ₁ φ₂ heq
    dsimp only at heq
    have h1 : φ₁ ≫ (homotopyBase S).map fac.i = φ₂ ≫ (homotopyBase S).map fac.i :=
      hbijR.1 (by dsimp only; rw [h.localizedMap.map_comp, h.localizedMap.map_comp, heq])
    exact (cancel_mono ((homotopyBase S).map fac.i)).1 h1
  · intro ψ
    obtain ⟨φR, hφR⟩ := hbijR.2 (ψ ≫ h.localizedMap.map ((homotopyBase S).map fac.i))
    dsimp only at hφR
    refine ⟨φR ≫ inv ((homotopyBase S).map fac.i), ?_⟩
    dsimp only
    apply (cancel_mono (h.localizedMap.map ((homotopyBase S).map fac.i))).1
    rw [← h.localizedMap.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hφR]

omit [(weakEquivalences S).IsMonoidal] [(weakEquivalences S').IsMonoidal] in
/-- `changeBaseLift J` preserves enriched cofibrations. -/
theorem cofibrations_changeBaseLift
    {C D : EnrichedCat.{w, u, w} S} {f : C ⟶ D}
    (hf : enrichedCofibrations S f) :
    enrichedCofibrations S' ((changeBaseLift.{w, v} J).map f) := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  have := hS.preservesColimits_tensorLeft
  have := hS.preservesColimits_tensorRight
  have := hS'.preservesColimits_tensorLeft
  have := hS'.preservesColimits_tensorRight
  have : PreservesColimitsOfSize.{w, w} J := h.core.preservesColimits
  obtain ⟨ι, A, B, i, hiEq⟩ := (isSmall_iff_eq_ofHoms.{w} h.I₀).1 h.I₀_small
  exact enrichedCofibrations_changeBaseLift.{w, v} J i (hiEq ▸ h.cofibrations_source.symm)
    (fun g hg ↦ (cofibration_iff _).2 (h.preserves_cofibrations g ((cofibration_iff _).1 hg))) hf

/-- For any `C : EnrichedCat S`, the induced homotopy-category comparison functor
`ho(C) ⥤ ho((changeBaseLift J).obj C)` is bijective on objects (via `ULift`) and fully faithful,
hence an equivalence. -/
private def homotopyComparison (C : EnrichedCat.{w, u, w} S) :
    ForgetEnrichment (localizedModelBase S) (TransportEnrichment (homotopyBase S) C) ⥤
      ForgetEnrichment (localizedModelBase S')
        (TransportEnrichment (homotopyBase S') ((changeBaseLift.{w, v} J).obj C)) where
  obj x := ForgetEnrichment.of (localizedModelBase S')
    (C := TransportEnrichment (homotopyBase S') ((changeBaseLift.{w, v} J).obj C))
    (ULift.up (ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) x))
  map {x y} f :=
    let a : C := ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) x
    let b : C := ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) y
    ForgetEnrichment.homOf (localizedModelBase S')
      (C := TransportEnrichment (homotopyBase S') ((changeBaseLift.{w, v} J).obj C))
      (ε h.localizedMap ≫ h.localizedMap.map
        (ForgetEnrichment.homTo (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) f) ≫
        h.localizedMapIso.hom.app (a ⟶[S] b))
  map_id x := by
    let a : C := ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) x
    dsimp only
    rw [ForgetEnrichment.homTo_id]
    have h1 : ε h.localizedMap ≫ h.localizedMap.map
        (eId (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) a) ≫
        h.localizedMapIso.hom.app (a ⟶[S] a) =
        eId (localizedModelBase S')
          (C := TransportEnrichment (homotopyBase S') ((changeBaseLift.{w, v} J).obj C))
          (ULift.up a) := by
      change ε h.localizedMap ≫ h.localizedMap.map
          (ε (homotopyBase S) ≫ (homotopyBase S).map (eId S (C := C) a)) ≫
          h.localizedMapIso.hom.app (a ⟶[S] a) =
        ε (homotopyBase S') ≫ (homotopyBase S').map (ε J ≫ J.map (eId S (C := C) a))
      have hnat := h.localizedMapIso.hom.naturality (eId S (C := C) a)
      change h.localizedMap.map ((homotopyBase S).map (eId S (C := C) a)) ≫
        h.localizedMapIso.hom.app (a ⟶[S] a) =
        h.localizedMapIso.hom.app (𝟙_ S) ≫ (homotopyBase S').map (J.map (eId S (C := C) a)) at hnat
      have hunit := NatTrans.IsMonoidal.unit (τ := h.localizedMapIso.hom)
      change (ε h.localizedMap ≫ h.localizedMap.map (ε (homotopyBase S))) ≫
        h.localizedMapIso.hom.app (𝟙_ S) =
        ε (homotopyBase S') ≫ (homotopyBase S').map (ε J) at hunit
      rw [h.localizedMap.map_comp, Category.assoc, hnat, ← Category.assoc, ← Category.assoc,
        hunit, Category.assoc, (homotopyBase S').map_comp]
    rw [h1, ForgetEnrichment.homOf_eId]
  map_comp {x y z} f g := by
    let a : C := ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) x
    let b : C := ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) y
    let c : C := ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) z
    let f' : 𝟙_ (localizedModelBase S) ⟶ (homotopyBase S).obj (a ⟶[S] b) :=
      ForgetEnrichment.homTo (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) f
    let g' : 𝟙_ (localizedModelBase S) ⟶ (homotopyBase S).obj (b ⟶[S] c) :=
      ForgetEnrichment.homTo (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) g
    dsimp only
    rw [ForgetEnrichment.homTo_comp, ← ForgetEnrichment.homOf_comp]
    apply congrArg (ForgetEnrichment.homOf (localizedModelBase S')
      (C := TransportEnrichment (homotopyBase S') ((changeBaseLift.{w, v} J).obj C)))
    change ε h.localizedMap ≫ h.localizedMap.map
        (((λ_ (𝟙_ (localizedModelBase S))).inv ≫ (f' ⊗ₘ g')) ≫
          μ (homotopyBase S) (a ⟶[S] b) (b ⟶[S] c) ≫ (homotopyBase S).map (eComp S a b c)) ≫
        h.localizedMapIso.hom.app (a ⟶[S] c) =
      (λ_ (𝟙_ (localizedModelBase S'))).inv ≫
        ((ε h.localizedMap ≫ h.localizedMap.map f' ≫ h.localizedMapIso.hom.app (a ⟶[S] b)) ⊗ₘ
         (ε h.localizedMap ≫ h.localizedMap.map g' ≫ h.localizedMapIso.hom.app (b ⟶[S] c))) ≫
        μ (homotopyBase S') (J.obj (a ⟶[S] b)) (J.obj (b ⟶[S] c)) ≫
        (homotopyBase S').map (μ J (a ⟶[S] b) (b ⟶[S] c) ≫ J.map (eComp S a b c))
    have hnat := h.localizedMapIso.hom.naturality (eComp S a b c)
    change h.localizedMap.map ((homotopyBase S).map (eComp S a b c)) ≫
      h.localizedMapIso.hom.app (a ⟶[S] c) =
      h.localizedMapIso.hom.app ((a ⟶[S] b) ⊗ (b ⟶[S] c)) ≫
      (homotopyBase S').map (J.map (eComp S a b c)) at hnat
    have hten := NatTrans.IsMonoidal.tensor (τ := h.localizedMapIso.hom) (a ⟶[S] b) (b ⟶[S] c)
    change (μ h.localizedMap _ _ ≫ h.localizedMap.map (μ (homotopyBase S) _ _)) ≫
      h.localizedMapIso.hom.app ((a ⟶[S] b) ⊗ (b ⟶[S] c)) =
      (h.localizedMapIso.hom.app (a ⟶[S] b) ⊗ₘ h.localizedMapIso.hom.app (b ⟶[S] c)) ≫
      μ (homotopyBase S') _ _ ≫ (homotopyBase S').map (μ J _ _) at hten
    have hten_assoc {Z : localizedModelBase S'}
        (k : (homotopyBase S').obj (J.obj ((a ⟶[S] b) ⊗ (b ⟶[S] c))) ⟶ Z) :
        μ h.localizedMap _ _ ≫ h.localizedMap.map (μ (homotopyBase S) _ _) ≫
          h.localizedMapIso.hom.app ((a ⟶[S] b) ⊗ (b ⟶[S] c)) ≫ k =
        (h.localizedMapIso.hom.app (a ⟶[S] b) ⊗ₘ h.localizedMapIso.hom.app (b ⟶[S] c)) ≫
          μ (homotopyBase S') _ _ ≫ (homotopyBase S').map (μ J _ _) ≫ k := by
      rw [← Category.assoc (μ h.localizedMap _ _), ← Category.assoc _ _ k, hten]
      simp only [Category.assoc]
    rw [Category.assoc (λ_ (𝟙_ (localizedModelBase S))).inv,
      h.localizedMap.map_comp, h.localizedMap.map_comp, h.localizedMap.map_comp,
      Category.assoc, Category.assoc, Category.assoc, hnat]
    rw [← Category.assoc (ε h.localizedMap), ← Functor.LaxMonoidal.left_unitality_inv]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_assoc h.localizedMap f' g', hten_assoc,
      leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      (homotopyBase S').map_comp]
    simp only [Category.assoc]

omit [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)] in
private theorem homotopyComparison_isEquivalence (C : EnrichedCat.{w, u, w} S) :
    (h.homotopyComparison C).IsEquivalence := by
  let TC := TransportEnrichment (homotopyBase S) C
  let TC' := TransportEnrichment (homotopyBase S') ((changeBaseLift.{w, v} J).obj C)
  have hff : (h.homotopyComparison C).FullyFaithful :=
    { preimage := fun {x y} g ↦
        let a : C := ForgetEnrichment.to (localizedModelBase S) (C := TC) x
        let b : C := ForgetEnrichment.to (localizedModelBase S) (C := TC) y
        let g' : h.localizedMap.obj (𝟙_ (localizedModelBase S)) ⟶
            h.localizedMap.obj ((homotopyBase S).obj (a ⟶[S] b)) :=
          η h.localizedMap ≫ ForgetEnrichment.homTo (localizedModelBase S') (C := TC') g ≫
            h.localizedMapIso.inv.app (a ⟶[S] b)
        let u := (h.localizedMap_map_bijective (𝟙_ S) _).2
          (h.localizedMap.map (η (homotopyBase S)) ≫ g')
        ForgetEnrichment.homOf (localizedModelBase S) (C := TC) (ε (homotopyBase S) ≫ u.choose)
      map_preimage := fun {x y} g ↦ by
        let a : C := ForgetEnrichment.to (localizedModelBase S) (C := TC) x
        let b : C := ForgetEnrichment.to (localizedModelBase S) (C := TC) y
        rw [← ForgetEnrichment.homOf_homTo (localizedModelBase S') (C := TC') g]
        dsimp only [homotopyComparison]
        apply congrArg (ForgetEnrichment.homOf (localizedModelBase S') (C := TC'))
        rw [ForgetEnrichment.homTo_homOf]
        let g' := η h.localizedMap ≫ ForgetEnrichment.homTo (localizedModelBase S') (C := TC') g ≫
          h.localizedMapIso.inv.app (a ⟶[S] b)
        let u := (h.localizedMap_map_bijective (𝟙_ S) _).2
          (h.localizedMap.map (η (homotopyBase S)) ≫ g')
        have hu : h.localizedMap.map u.choose = h.localizedMap.map (η (homotopyBase S)) ≫ g' :=
          u.choose_spec
        rw [h.localizedMap.map_comp, hu, ← h.localizedMap.map_comp_assoc,
          Functor.Monoidal.ε_η, h.localizedMap.map_id, Category.id_comp]
        dsimp only [g']
        rw [← Category.assoc, Functor.Monoidal.ε_η_assoc, Category.assoc,
          Iso.inv_hom_id_app]
        exact Category.comp_id _
      preimage_map := fun {x y} f ↦ by
        let a : C := ForgetEnrichment.to (localizedModelBase S) (C := TC) x
        let b : C := ForgetEnrichment.to (localizedModelBase S) (C := TC) y
        rw [← ForgetEnrichment.homOf_homTo (localizedModelBase S) (C := TC) f]
        dsimp only [homotopyComparison]
        apply congrArg (ForgetEnrichment.homOf (localizedModelBase S) (C := TC))
        rw [ForgetEnrichment.homTo_homOf]
        let g' := η h.localizedMap ≫
          (ε h.localizedMap ≫ h.localizedMap.map
            (ForgetEnrichment.homTo (localizedModelBase S) (C := TC) f) ≫
            h.localizedMapIso.hom.app (a ⟶[S] b)) ≫
          h.localizedMapIso.inv.app (a ⟶[S] b)
        have hg' : g' = h.localizedMap.map
            (ForgetEnrichment.homTo (localizedModelBase S) (C := TC) f) := by
          dsimp only [g']
          rw [← Category.assoc, Functor.Monoidal.η_ε_assoc, Category.assoc,
            Iso.hom_inv_id_app]
          exact Category.comp_id _
        let u := (h.localizedMap_map_bijective (𝟙_ S) _).2
          (h.localizedMap.map (η (homotopyBase S)) ≫ g')
        have hu_spec : h.localizedMap.map u.choose = h.localizedMap.map (η (homotopyBase S)) ≫ g' :=
          u.choose_spec
        have hu : u.choose = η (homotopyBase S) ≫
            ForgetEnrichment.homTo (localizedModelBase S) (C := TC) f :=
          (h.localizedMap_map_bijective (𝟙_ S) _).1 (by
            dsimp only
            rw [hu_spec, h.localizedMap.map_comp, hg'])
        change ε (homotopyBase S) ≫ u.choose =
          ForgetEnrichment.homTo (localizedModelBase S) (C := TC) f
        rw [hu, Functor.Monoidal.ε_η_assoc] }
  have : (h.homotopyComparison C).Full := hff.full
  have : (h.homotopyComparison C).Faithful := hff.faithful
  have : (h.homotopyComparison C).EssSurj := ⟨fun y ↦
    ⟨ForgetEnrichment.of (localizedModelBase S) (C := TC)
      (ForgetEnrichment.to (localizedModelBase S') (C := TC') y).down,
      ⟨Iso.refl _⟩⟩⟩
  exact {}

omit [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)] in
/-- `changeBaseLift J` preserves and reflects enriched weak equivalences. -/
theorem enrichedWeakEquivalences_changeBaseLift_iff
    {C D : EnrichedCat.{w, u, w} S} (F : C ⟶ D) :
    enrichedWeakEquivalences S' ((changeBaseLift.{w, v} J).map F) ↔
      enrichedWeakEquivalences S F := by
  have hhom : (∀ x y : (changeBaseLift.{w, v} J).obj C,
      WeakEquivalence (((changeBaseLift.{w, v} J).map F).map x y)) ↔
      (∀ x y : C, WeakEquivalence (F.map x y)) := by
    constructor
    · intro h1 x y
      exact (weakEquivalence_iff _).2 ((h.weakEquivalences_map_iff (F.map x y)).1
        ((weakEquivalence_iff _).1 (h1 (ULift.up x) (ULift.up y))))
    · intro h1 ⟨x⟩ ⟨y⟩
      exact (weakEquivalence_iff _).2 ((h.weakEquivalences_map_iff (F.map x y)).2
        ((weakEquivalence_iff _).1 (h1 x y)))
  let U₀ := (transport (homotopyBase S) F).forget
  let U₁ := (transport (homotopyBase S') ((changeBaseLift.{w, v} J).map F)).forget
  let TC := h.homotopyComparison C
  let TD := h.homotopyComparison D
  have : TC.IsEquivalence := h.homotopyComparison_isEquivalence C
  have : TD.IsEquivalence := h.homotopyComparison_isEquivalence D
  have hcomm : U₀ ⋙ TD = TC ⋙ U₁ := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
    simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]
    apply congrArg (ForgetEnrichment.homOf (localizedModelBase S')
      (C := TransportEnrichment (homotopyBase S') ((changeBaseLift.{w, v} J).obj D)))
    simp only [U₀, U₁, TC, TD, homotopyComparison, transport, EnrichedFunctor.forget_map,
      ForgetEnrichment.homTo_homOf]
    change ε h.localizedMap ≫ h.localizedMap.map
        (ForgetEnrichment.homTo (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) f ≫
          (homotopyBase S).map (F.map _ _)) ≫
        h.localizedMapIso.hom.app _ =
      (ε h.localizedMap ≫ h.localizedMap.map
        (ForgetEnrichment.homTo (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) f) ≫
        h.localizedMapIso.hom.app _) ≫ (homotopyBase S').map (J.map (F.map _ _))
    have hnat := h.localizedMapIso.hom.naturality
      (F.map (ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) x)
        (ForgetEnrichment.to (localizedModelBase S) (C := TransportEnrichment (homotopyBase S) C) y))
    change h.localizedMap.map ((homotopyBase S).map (F.map _ _)) ≫ h.localizedMapIso.hom.app _ =
      h.localizedMapIso.hom.app _ ≫ (homotopyBase S').map (J.map (F.map _ _)) at hnat
    rw [h.localizedMap.map_comp, Category.assoc, Category.assoc, Category.assoc, hnat]
  have hess : U₁.EssSurj ↔ U₀.EssSurj := by
    constructor
    · intro h1
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨x', ⟨e'⟩⟩ := h1.mem_essImage (TD.obj y)
      obtain ⟨x, ⟨ex⟩⟩ := Functor.EssSurj.mem_essImage (F := TC) x'
      have e : TD.obj (U₀.obj x) ≅ TD.obj y :=
        (eqToIso (congrArg (fun G : _ ⥤ _ ↦ G.obj x) hcomm)) ≪≫ U₁.mapIso ex ≪≫ e'
      exact ⟨x, ⟨TD.preimageIso e⟩⟩
    · intro h0
      refine ⟨fun y' ↦ ?_⟩
      obtain ⟨y, ⟨ey⟩⟩ := Functor.EssSurj.mem_essImage (F := TD) y'
      obtain ⟨x, ⟨ex⟩⟩ := h0.mem_essImage y
      have e : U₁.obj (TC.obj x) ≅ y' :=
        (eqToIso (congrArg (fun G : _ ⥤ _ ↦ G.obj x) hcomm.symm)) ≪≫ TD.mapIso ex ≪≫ ey
      exact ⟨TC.obj x, ⟨e⟩⟩
  exact and_congr hhom hess

omit h in
private theorem exists_source_trivialGenerators_of_rank_ge (σ : Cardinal.{w}) :
    letI := hS.enrichedModel
    ∃ (μ : Cardinal.{w}) (_ : Fact μ.IsRegular), σ ≤ μ ∧
      ∃ (G₀ : MorphismProperty (EnrichedCat.{w, u, w} S)) (_ : IsSmall.{w} G₀),
      trivialCofibrations (EnrichedCat.{w, u, w} S) = weakSaturation.{w} G₀ ∧
      ∀ a : G₀.toSet, IsCardinalPresentable a.1.left μ ∧ IsCardinalPresentable a.1.right μ := by
  let := hS.enrichedModel
  let := hS.isLocallyPresentable_enrichedCat
  obtain ⟨G₀, hG₀sm, hG₀⟩ := hS.exists_enrichedModel.choose_spec.2.2.2.1
  let ep : G₀.toSet ⊕ G₀.toSet → EnrichedCat.{w, u, w} S :=
    Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right)
  obtain ⟨μ₀, _, hμ₀⟩ := (ObjectProperty.ofObj ep).le_isCardinalPresentable.{w}
  let μ := Order.succ (max (max σ μ₀) Cardinal.aleph0.{w})
  have hμ : Fact μ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have hle : μ₀ ≤ μ := (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  refine ⟨μ, hμ, (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _)),
    G₀, hG₀sm, hG₀, fun a ↦ ?_⟩
  exact ⟨isCardinalPresentable_monotone _ hle _ (hμ₀ _ ⟨Sum.inl a⟩),
    isCardinalPresentable_monotone _ hle _ (hμ₀ _ ⟨Sum.inr a⟩)⟩

omit h [SymmetricCategory S'] in
/-- Every native enriched weak equivalence is a filtered colimit of images of
original enriched weak equivalences up to arrow isomorphism. The filteredness
rank can be chosen above a given original cardinal. -/
theorem _root_.HigherToposTheory.EnrichedModel.SharedSmallCore.enrichedWeakEquivalences_imagePresentation
    (hS : IsExcellentModelCategory S)
    [IsLocallyPresentable.{max w v} S']
    [∀ X : S', PreservesColimitsOfSize.{max w v, max w v} (tensorLeft X)]
    [∀ X : S', PreservesColimitsOfSize.{max w v, max w v} (tensorRight X)]
    [IsLocallyPresentable.{max w v} (EnrichedCat.{max w v, u', max w v} S')]
    (core : letI := hS.isLocallyPresentable; SharedSmallCore J)
    (I₀ J₀ : MorphismProperty S) [IsSmall.{w} I₀] [IsSmall.{w} J₀]
    (hI₀ : cofibrations S = weakSaturation.{w} I₀)
    (hI' : cofibrations S' =
      weakSaturation.{max w v} (MorphismProperty.ofHoms fun a : I₀.toSet ↦ J.map a.1.hom))
    (hJ' : trivialCofibrations S' =
      weakSaturation.{max w v} (MorphismProperty.ofHoms fun a : J₀.toSet ↦ J.map a.1.hom))
    (hBaseWeak : weakEquivalences S ≤ (weakEquivalences S').inverseImage J)
    (hWeak : ∀ {C D : EnrichedCat.{w, u, w} S} (f : C ⟶ D),
      enrichedWeakEquivalences S' ((changeBaseLift.{w, v} J).map f) ↔
        enrichedWeakEquivalences S f)
    (σ : Cardinal.{w}) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular), σ ≤ κ ∧
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (f : EnrArrow (V := S')), enrichedWeakEquivalences S' f.hom →
        ∃ (K : Type (max w v)) (_ : PartialOrder K)
          (_ : IsCardinalFiltered K (Cardinal.lift.{v, w} κ)),
          (show ObjectProperty (EnrArrow (V := S')) from fun a ↦
            ∃ g : EnrArrow (V := S), enrichedWeakEquivalences S g.hom ∧
              Nonempty ((changeBaseLift.{w, v} J).mapArrow.obj g ≅ a)).colimitsOfShape K f := by
  have := hS.isLocallyPresentable
  have := hS.preservesColimits_tensorLeft
  have := hS.preservesColimits_tensorRight
  have : PreservesColimitsOfSize.{w, w} J := core.preservesColimits
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have : HasFiniteColimits S := hasFiniteColimits_of_hasColimitsOfSize S
  have : HasFiniteColimits S' := hasFiniteColimits_of_hasColimitsOfSize S'
  have hLP0 : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} S) := hS.isLocallyPresentable_enrichedCat
  let L := changeBaseLift.{w, v} J
  let hCoreL : SharedSmallCore L := core.liftEnriched
  have : Fact hCoreL.rank.IsRegular := hCoreL.rank_regular
  have : PreservesColimitsOfSize.{w, w} L := hCoreL.preservesColimits
  let I' := MorphismProperty.ofHoms (fun a : I₀.toSet ↦ J.map a.1.hom)
  let J' := MorphismProperty.ofHoms (fun a : J₀.toSet ↦ J.map a.1.hom)
  have hJ'small : Small.{w} J'.toSet := by dsimp only [J']; infer_instance
  have : IsSmall.{max w v} I' := by
    have : Small.{max w v} I₀.toSet := small_max_of_small.{w, v}
    dsimp only [I']; infer_instance
  have : IsSmall.{max w v} J' := ⟨small_max_of_small.{w, v}⟩
  have hCofMap {X Y : S} (f : X ⟶ Y) (hf : Cofibration f) : Cofibration (J.map f) := by
    apply (cofibration_iff _).2
    rw [hI']
    exact weakSaturation_map_le J I₀ I' (fun a ↦ le_weakSaturation I' _ ⟨a⟩) f
      (hI₀ ▸ (cofibration_iff _).1 hf)
  -- Step 1: Choose a `w`-small regular cardinal `μ_test ≥ core.rank` dominating all endpoints of
  -- `I₀`, `J₀`, `𝟙_ S`, and a very good cylinder `P₀` of `𝟙_ S`.
  have : IsCofibrant (𝟙_ S) := hS.allCofibrant (𝟙_ S)
  have : IsCofibrant (𝟙_ S') :=
    (isCofibrant_iff_of_isInitial (J.map (initial.to (𝟙_ S)) ≫ η J)
      (initialIsInitial.isInitialObj J _)).2 (by
        have : Cofibration (J.map (initial.to (𝟙_ S))) := hCofMap _ inferInstance
        infer_instance)
  have : HasBinaryCoproduct (𝟙_ S) (𝟙_ S) :=
    ((hasColimitsOfSizeShrink.{0, 0, w, w} S).has_colimits_of_shape _).has_colimit _
  have : HasBinaryCoproduct (J.obj (𝟙_ S)) (J.obj (𝟙_ S)) :=
    ((hasColimitsOfSizeShrink.{0, 0, max w v, max w v} S').has_colimits_of_shape _).has_colimit _
  have : HasBinaryCoproduct (𝟙_ S') (𝟙_ S') :=
    ((hasColimitsOfSizeShrink.{0, 0, max w v, max w v} S').has_colimits_of_shape _).has_colimit _
  obtain ⟨P₀, hP₀⟩ := Cylinder.exists_very_good (𝟙_ S)
  have : P₀.IsVeryGood := hP₀
  let epBase : ((I₀.toSet ⊕ I₀.toSet) ⊕ (J₀.toSet ⊕ J₀.toSet)) ⊕ Bool → S :=
    Sum.elim
      (Sum.elim (Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right))
        (Sum.elim (fun a ↦ a.1.left) (fun a ↦ a.1.right)))
      (fun b ↦ if b then (𝟙_ S) else P₀.I)
  obtain ⟨ρ₀, hρ₀_reg, hρ₀⟩ := (ObjectProperty.ofObj epBase).le_isCardinalPresentable.{w}
  let μ_test : Cardinal.{w} := Order.succ (max (max (max core.rank σ) ρ₀) Cardinal.aleph0.{w})
  have hμt_reg : Fact μ_test.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have hminRank : max core.rank σ ≤ μ_test :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have hrank_le : core.rank ≤ μ_test := (le_max_left _ _).trans hminRank
  have hρ₀_le : ρ₀ ≤ μ_test :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  let μ' : Cardinal.{max w v} := Cardinal.lift.{v, w} μ_test
  have hμ'_reg : Fact μ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hEP_S (x : _) : IsCardinalPresentable (epBase x) μ_test :=
    isCardinalPresentable_monotone S hρ₀_le _ (hρ₀ _ ⟨x⟩)
  have hEP_S' (x : _) : IsCardinalPresentable (J.obj (epBase x)) μ' := by
    have := hEP_S x
    exact core.isCardinalPresentable_obj μ_test hrank_le (epBase x)
  -- Transport the old cylinder to the new unit using the monoidal unit isomorphism.
  let P : Cylinder (𝟙_ S') :=
    { I := J.obj P₀.I
      i₀ := ε J ≫ J.map P₀.i₀
      i₁ := ε J ≫ J.map P₀.i₁
      π := J.map P₀.π ≫ η J
      i₀_π := by rw [Category.assoc, ← J.map_comp_assoc, P₀.i₀_π, J.map_id,
        Category.id_comp, Functor.Monoidal.ε_η]
      i₁_π := by rw [Category.assoc, ← J.map_comp_assoc, P₀.i₁_π, J.map_id,
        Category.id_comp, Functor.Monoidal.ε_η]
      weakEquivalence_π := by
        have : WeakEquivalence (J.map P₀.π) := (weakEquivalence_iff _).2
          (hBaseWeak _ ((weakEquivalence_iff _).1 P₀.weakEquivalence_π))
        infer_instance }
  have : P.IsGood := ⟨by
    have hPi : P.i = coprod.map (ε J) (ε J) ≫ coprodComparison J _ _ ≫ J.map P₀.i := by
      apply coprod.hom_ext
      · rw [Precylinder.inl_i, coprod.inl_map_assoc, inl_coprodComparison_assoc,
          ← J.map_comp, Precylinder.inl_i]
      · rw [Precylinder.inr_i, coprod.inr_map_assoc, inr_coprodComparison_assoc,
          ← J.map_comp, Precylinder.inr_i]
    have : Cofibration (J.map P₀.i) := hCofMap _ inferInstance
    have : IsIso (coprodComparison J (𝟙_ S) (𝟙_ S)) := inferInstance
    rw [hPi]; infer_instance⟩
  have hUnit'_pres : IsCardinalPresentable (𝟙_ S') μ' := by
    have : IsCardinalPresentable (J.obj (𝟙_ S)) μ' := hEP_S' (.inr true)
    exact isCardinalPresentable_of_iso (asIso (η J)) μ'
  have hPI'_pres : IsCardinalPresentable P.I μ' := hEP_S' (.inr false)
  -- Step 2: Small-object factorization `d'` for `J'` at `μ'` preserving `J.essImage`.
  have hJ'A : ∀ a : J'.toSet, IsCardinalPresentable a.1.left μ' := by
    rintro ⟨⟨X, Y, f⟩, hf⟩
    obtain ⟨a₀, ha₀⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
    have : IsCardinalPresentable (Arrow.leftFunc.obj (CategoryTheory.Arrow.mk (J.map a₀.1.hom))) μ' :=
      hEP_S' (.inl (.inr (.inl a₀)))
    exact isCardinalPresentable_of_iso (Arrow.leftFunc.mapIso (eqToIso ha₀)).symm μ'
  have hJ'B : ∀ a : J'.toSet, IsCardinalPresentable a.1.right μ' := by
    rintro ⟨⟨X, Y, f⟩, hf⟩
    obtain ⟨a₀, ha₀⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
    have : IsCardinalPresentable (Arrow.rightFunc.obj (CategoryTheory.Arrow.mk (J.map a₀.1.hom))) μ' :=
      hEP_S' (.inl (.inr (.inr a₀)))
    exact isCardinalPresentable_of_iso (Arrow.rightFunc.mapIso (eqToIso ha₀)).symm μ'
  let : OrderBot μ'.ord.ToType := cardinalIterationOrderBot μ'
  have hJ'card : J'.IsCardinalForSmallObjectArgument μ' :=
    { preservesColimit := fun {A _ _ _} i hi _ _ ↦ by
        let : IsCardinalPresentable A μ' := hJ'A ⟨CategoryTheory.Arrow.mk i, hi⟩
        let := preservesColimitsOfShape_of_isCardinalPresentable A μ' μ'.ord.ToType
        infer_instance }
  let d_mathlib := SmallObject.functorialFactorizationData J' μ'
  have hJ'rlp : J'.rlp = fibrations S' := by
    rw [← rlp_weakSaturation.{max w v}, ← hJ', trivialCofibrations_rlp]
  let d' : FunctorialFactorizationData (trivialCofibrations S') (fibrations S') :=
    { Z := d_mathlib.Z
      i := d_mathlib.i
      p := d_mathlib.p
      fac := d_mathlib.fac
      hi := fun a ↦ by
        rw [hJ', weakSaturation_eq_llp_rlp_of_isLocallyPresentable J']
        exact d_mathlib.hi a
      hp := fun a ↦ hJ'rlp ▸ d_mathlib.hp a }
  have : d'.Z.IsCardinalAccessible μ' := isCardinalAccessible_smallObject_Z J' μ' hJ'A hJ'B
  have : (rightFactor d').IsCardinalAccessible μ' := rightFactor_accessible d'
  have : (localizedPoints (𝟙_ S')).IsCardinalAccessible μ' := localizedPoints_accessible d' (𝟙_ S') P
  -- `d'.Z` preserves `J.essImage`!
  have hd'_ess (f : Arrow S') (hL : J.essImage f.left) (hR : J.essImage f.right) :
      J.essImage (d'.Z.obj f) := by
    have hJ'ess : ∀ a : J'.toSet, J.essImage a.1.left ∧ J.essImage a.1.right := by
      rintro ⟨⟨X, Y, g⟩, hg⟩
      obtain ⟨a₀, ha₀⟩ := (MorphismProperty.ofHoms_iff _ _).1 hg
      exact ⟨⟨a₀.1.left, ⟨(Arrow.leftFunc.mapIso (eqToIso ha₀)).symm⟩⟩,
             ⟨a₀.1.right, ⟨(Arrow.rightFunc.mapIso (eqToIso ha₀)).symm⟩⟩⟩
    exact core.mem_essImage_smallObject_Z J' hJ'small hJ'ess μ_test hJ'card f hL hR
  -- Step 3: Build the `w`-small surjectivity test family `(testF, testG, testθ)` on `EnrArrow S'`.
  let Idx := ULift.{v, w} (Option (Shrink.{w} I₀.toSet))
  let idxArrow (a : Shrink.{w} I₀.toSet) : Arrow S' :=
    Arrow.mk (J.map ((equivShrink.{w} I₀.toSet).symm a).1.hom)
  let testF : Idx → EnrArrow (V := S') ⥤ Type (max w v)
    | ⟨none⟩ => witnesses (V := S')
    | ⟨some a⟩ => homTestSource d' (idxArrow a)
  let testG : Idx → EnrArrow (V := S') ⥤ Type (max w v)
    | ⟨none⟩ => targetObjects (V := S')
    | ⟨some a⟩ => homTestTarget d' (idxArrow a)
  let testθ : ∀ t : Idx, testF t ⟶ testG t
    | ⟨none⟩ => essSurjTest (V := S')
    | ⟨some a⟩ => homTest d' (idxArrow a)
  have hF_acc (t : Idx) : (testF t).IsCardinalAccessible μ' := by
    rcases t with ⟨_ | a⟩
    · exact witnesses_accessible (V := S')
    · let a₀ := (equivShrink.{w} I₀.toSet).symm a
      have : IsCardinalPresentable (idxArrow a).right μ' := hEP_S' (.inl (.inl (.inr a₀)))
      have : (lifts (idxArrow a)).IsCardinalAccessible μ' := lifts_accessible (idxArrow a)
      exact homTotal_accessible (rightFactor d' ⋙ lifts (idxArrow a))
  have hG_acc (t : Idx) : (testG t).IsCardinalAccessible μ' := by
    rcases t with ⟨_ | a⟩
    · refine ⟨fun K _ _ ↦ ?_⟩
      let : CategoryTheory.IsFiltered K := isFiltered_of_isCardinalFiltered K μ'
      exact comp_preservesColimitsOfShape Arrow.rightFunc objects
    · let a₀ := (equivShrink.{w} I₀.toSet).symm a
      have : IsCardinalPresentable (idxArrow a).left μ' := hEP_S' (.inl (.inl (.inl a₀)))
      have : IsCardinalPresentable (idxArrow a).right μ' := hEP_S' (.inl (.inl (.inr a₀)))
      have : (squares (idxArrow a)).IsCardinalAccessible μ' := squares_accessible (idxArrow a)
      exact homTotal_accessible (rightFactor d' ⋙ squares (idxArrow a))
  have hI'rlp : I'.rlp = trivialFibrations S' := by
    rw [← rlp_weakSaturation.{max w v}, ← hI', cofibrations_rlp]
  have htest_iff (f : EnrArrow (V := S')) :
      enrichedWeakEquivalences S' f.hom ↔ ∀ t : Idx, Function.Surjective ((testθ t).app f) := by
    constructor
    · rintro ⟨h1, h2⟩ ⟨_ | a⟩
      · exact (essSurjTest_iff f).2 h2
      · let a₀ := (equivShrink.{w} I₀.toSet).symm a
        exact (homTests_iff d' I' hI'rlp f).2 h1 ⟨idxArrow a, ⟨a₀⟩⟩
    · intro hsurj
      refine ⟨(homTests_iff d' I' hI'rlp f).1 ?_, (essSurjTest_iff f).1 (hsurj ⟨none⟩)⟩
      rintro ⟨⟨X, Y, g⟩, hg⟩
      obtain ⟨a₀, ha₀⟩ := (MorphismProperty.ofHoms_iff _ _).1 hg
      have h1 := hsurj ⟨some (equivShrink.{w} I₀.toSet a₀)⟩
      have heq : idxArrow (equivShrink.{w} I₀.toSet a₀) = CategoryTheory.Arrow.mk g := by
        dsimp only [idxArrow]
        rw [(equivShrink.{w} I₀.toSet).symm_apply_apply]
        exact ha₀.symm
      change Function.Surjective ((homTest d' (CategoryTheory.Arrow.mk g)).app f)
      rw [← heq]
      exact h1
  -- Step 4: Every `(testG t).obj (L.mapArrow.obj b₀)` is `w`-small!
  have hG_small (b₀ : EnrArrow (V := S)) (t : Idx) :
      Small.{w} ((testG t).obj (L.mapArrow.obj b₀)) := by
    rcases t with ⟨_ | a⟩
    · change Small.{w} (ULift.{v, w} (b₀.right : Type w))
      exact ⟨b₀.right, ⟨Equiv.ulift⟩⟩
    · change Small.{w} (Σ p : (ULift.{v, w} b₀.left) × (ULift.{v, w} b₀.left),
        (idxArrow a ⟶ (rightFactor d').obj
          (CategoryTheory.Arrow.mk (J.map (b₀.hom.map p.1.down p.2.down)))))
      have hPairs : Small.{w} ((ULift.{v, w} b₀.left) × (ULift.{v, w} b₀.left)) :=
        ⟨b₀.left × b₀.left, ⟨Equiv.ulift.prodCongr Equiv.ulift⟩⟩
      have hFib (p : (ULift.{v, w} b₀.left) × (ULift.{v, w} b₀.left)) :
          Small.{w} (idxArrow a ⟶ (rightFactor d').obj
            (CategoryTheory.Arrow.mk (J.map (b₀.hom.map p.1.down p.2.down)))) := by
        let m_p : Arrow S' := CategoryTheory.Arrow.mk (J.map (b₀.hom.map p.1.down p.2.down))
        have hZess : J.essImage ((rightFactor d').obj m_p).left :=
          hd'_ess m_p ⟨_, ⟨Iso.refl _⟩⟩ ⟨_, ⟨Iso.refl _⟩⟩
        have hSL : Small.{w} ((idxArrow a).left ⟶ ((rightFactor d').obj m_p).left) :=
          core.small_hom_of_mem_essImage ⟨_, ⟨Iso.refl _⟩⟩ hZess
        have hSR : Small.{w} ((idxArrow a).right ⟶ ((rightFactor d').obj m_p).right) :=
          core.small_hom_of_mem_essImage ⟨_, ⟨Iso.refl _⟩⟩ ⟨_, ⟨Iso.refl _⟩⟩
        have : Small.{w} (((idxArrow a).left ⟶ ((rightFactor d').obj m_p).left) ×
            ((idxArrow a).right ⟶ ((rightFactor d').obj m_p).right)) :=
          @small_prod _ _ hSL hSR
        exact small_of_injective
          (f := fun m : idxArrow a ⟶ (rightFactor d').obj m_p ↦ (m.left, m.right))
          (fun m₁ m₂ hm ↦ Arrow.hom_ext _ _ (congrArg Prod.fst hm) (congrArg Prod.snd hm))
      exact @small_sigma _ _ hPairs hFib
  -- Step 5: Pick `w`-small regular `κ₀` with `μ'.SharplyLT (Cardinal.lift.{v, w} κ₀)` dominating
  -- `Idx` and all `(testG t).obj (L.mapArrow.obj (rep₀ q))` for `μ_test`-presentable arrows `rep₀`!
  have : Fact (Cardinal.lift.{v, w} hCoreL.rank).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := hCoreL.isCardinalLocallyPresentable_source
  have := hCoreL.isCardinalLocallyPresentable_target
  have : IsCardinalLocallyPresentable (EnrichedCat.{w, u, w} S) μ_test :=
    IsCardinalLocallyPresentable.of_le _ (show hCoreL.rank ≤ μ_test from hrank_le)
  have : IsCardinalLocallyPresentable (EnrArrow (V := S)) μ_test := {}
  have : IsCardinalLocallyPresentable (EnrichedCat.{max w v, u', max w v} S') μ' :=
    IsCardinalLocallyPresentable.of_le _
      (Cardinal.lift_le.2 (show hCoreL.rank ≤ μ_test from hrank_le))
  have : IsCardinalLocallyPresentable (EnrArrow (V := S')) μ' := {}
  let P₀Arr : ObjectProperty (EnrArrow (V := S)) := isCardinalPresentable _ μ_test
  have : ObjectProperty.EssentiallySmall.{w} P₀Arr := inferInstance
  obtain ⟨ι_rep, rep₀, hrep₀⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{w} P₀Arr
  let θ₀ : Cardinal.{w} :=
    max (max μ_test (Cardinal.mk (Option (Shrink.{w} I₀.toSet))))
      (max (⨆ q : ι_rep × Option (Shrink.{w} I₀.toSet),
        have := hG_small (rep₀ q.1) ⟨q.2⟩
        Cardinal.mk (Shrink.{w} ((testG ⟨q.2⟩).obj (L.mapArrow.obj (rep₀ q.1)))))
        Cardinal.aleph0.{w})
  have hμt_θ₀ : μ_test ≤ θ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hω_θ₀ : Cardinal.aleph0.{w} ≤ θ₀ := (le_max_right _ _).trans (le_max_right _ _)
  let κ₀ : Cardinal.{w} := Order.succ (2 ^ θ₀)
  have hκ₀_reg : Fact κ₀.IsRegular := ⟨Cardinal.isRegular_succ (hω_θ₀.trans (Cardinal.cantor _).le)⟩
  let κ' : Cardinal.{max w v} := Cardinal.lift.{v, w} κ₀
  have hκ'_reg : Fact κ'.IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hκ'_eq : κ' = Order.succ (2 ^ Cardinal.lift.{v, w} θ₀) := by
    dsimp only [κ', κ₀]
    rw [Cardinal.lift_succ, Cardinal.lift_power, Cardinal.lift_ofNat]
  have hκ'_sharp : μ'.SharplyLT κ' := by
    have h1 : μ' ≤ Cardinal.lift.{v, w} θ₀ := Cardinal.lift_le.2 hμt_θ₀
    have h2 : Cardinal.aleph0.{max w v} ≤ Cardinal.lift.{v, w} θ₀ := by
      rw [← Cardinal.lift_aleph0.{v, w}]; exact Cardinal.lift_le.2 hω_θ₀
    have hs := Cardinal.SharplyLT.succ_two_pow_of_le h1 h2
    have : Fact (Order.succ ((2 : Cardinal.{max w v}) ^ Cardinal.lift.{v, w} θ₀)).IsRegular :=
      ⟨Cardinal.isRegular_succ (h2.trans (Cardinal.cantor _).le)⟩
    have hcast : ∀ {a b : Cardinal.{max w v}} [Fact a.IsRegular] [Fact b.IsRegular],
        a = b → μ'.SharplyLT a → μ'.SharplyLT b := by
      rintro a _ _ _ rfl h; exact h
    exact hcast hκ'_eq.symm hs
  have hIdx_lt : HasCardinalLT Idx κ' := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_uLift]
    refine Cardinal.lift_lt.2 ?_
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt
      ((Cardinal.cantor θ₀).trans (Order.lt_succ _))
  have hG_bound : ∀ {B : EnrArrow (V := S')}, IsCardinalPresentable B μ' →
      ∀ t : Idx, HasCardinalLT ((testG t).obj B) κ' := by
    intro B hB t
    obtain ⟨b₀, hb₀_pres, ⟨eB⟩⟩ :=
      hCoreL.mem_essImage_mapArrow_of_isCardinalPresentable μ_test hrank_le B
    have hmem : (ObjectProperty.ofObj rep₀).isoClosure b₀ := hrep₀ ▸ hb₀_pres
    obtain ⟨_, ⟨j⟩, ⟨ej⟩⟩ := hmem
    rcases t with ⟨t⟩
    let eTot : (testG ⟨t⟩).obj (L.mapArrow.obj (rep₀ j)) ≅ (testG ⟨t⟩).obj B :=
      (testG ⟨t⟩).mapIso (L.mapArrow.mapIso ej.symm ≪≫ eB)
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hmk1 : Cardinal.mk ((testG ⟨t⟩).obj B) =
        Cardinal.mk ((testG ⟨t⟩).obj (L.mapArrow.obj (rep₀ j))) :=
      Cardinal.eq.2 ⟨eTot.toEquiv.symm⟩
    have := hG_small (rep₀ j) ⟨t⟩
    have hmk2 : Cardinal.mk ((testG ⟨t⟩).obj (L.mapArrow.obj (rep₀ j))) =
        Cardinal.lift.{v, w}
          (Cardinal.mk (Shrink.{w} ((testG ⟨t⟩).obj (L.mapArrow.obj (rep₀ j))))) := by
      rw [← Cardinal.mk_uLift]
      exact Cardinal.eq.2 ⟨(equivShrink.{w} _).trans Equiv.ulift.symm⟩
    rw [hmk1, hmk2]
    refine Cardinal.lift_lt.2 ?_
    have hle : Cardinal.mk (Shrink.{w} ((testG ⟨t⟩).obj (L.mapArrow.obj (rep₀ j)))) ≤ θ₀ :=
      ((le_ciSup Cardinal.bddAbove_of_small (j, t)).trans (le_max_left _ _)).trans (le_max_right _ _)
    exact hle.trans_lt ((Cardinal.cantor θ₀).trans (Order.lt_succ _))
  have hμκ : μ_test ≤ κ₀ :=
    hμt_θ₀.trans ((Cardinal.cantor θ₀).le.trans (Order.le_succ _))
  refine ⟨κ₀, hκ₀_reg, (le_max_right _ _).trans (hminRank.trans hμκ), ?_⟩
  intro f hf
  obtain ⟨K, hK, hKκ, ⟨pres⟩⟩ := exists_surjectivity_presentation_at
    testF testG testθ hκ'_sharp hIdx_lt hG_bound ((htest_iff f).1 hf)
  refine ⟨K, hK, hKκ, ⟨pres.ofLE ?_⟩⟩
  intro a ha
  let : IsCardinalPresentable a κ' := ha.1
  obtain ⟨b, _, ⟨e⟩⟩ := hCoreL.mem_essImage_mapArrow_of_isCardinalPresentable
    κ₀ (hrank_le.trans hμκ) a
  have hb : enrichedWeakEquivalences S' (L.map b.hom) :=
    ((enrichedWeakEquivalences S').arrow_iso_iff e).2 ((htest_iff a).2 ha.2)
  exact ⟨b, (hWeak b.hom).1 hb, ⟨e⟩⟩

omit h [SymmetricCategory S'] in
/-- The lifted original trivial-cofibration generators generate the native enriched model
when its classes are the enriched cofibrations and Dwyer–Kan weak equivalences.
The target assumptions are local presentability, colimit-preserving tensors,
the shared base generators and the indicated class comparisons. -/
theorem _root_.HigherToposTheory.EnrichedModel.SharedSmallCore.exists_smallPresentable_trivialGenerators_enrichedCat_of_source_rank
    (hS : IsExcellentModelCategory S)
    [IsLocallyPresentable.{max w v} S']
    [∀ X : S', PreservesColimitsOfSize.{max w v, max w v} (tensorLeft X)]
    [∀ X : S', PreservesColimitsOfSize.{max w v, max w v} (tensorRight X)]
    [IsLocallyPresentable.{max w v} (EnrichedCat.{max w v, u', max w v} S')]
    (core : letI := hS.isLocallyPresentable; SharedSmallCore J)
    (I₀ J₀ : MorphismProperty S) [IsSmall.{w} I₀] [IsSmall.{w} J₀]
    (hI₀ : cofibrations S = weakSaturation.{w} I₀)
    (hI' : cofibrations S' =
      weakSaturation.{max w v} (MorphismProperty.ofHoms fun a : I₀.toSet ↦ J.map a.1.hom))
    (hJ' : trivialCofibrations S' =
      weakSaturation.{max w v} (MorphismProperty.ofHoms fun a : J₀.toSet ↦ J.map a.1.hom))
    (hBaseWeak : weakEquivalences S ≤ (weakEquivalences S').inverseImage J)
    (hWeak : ∀ {C D : EnrichedCat.{w, u, w} S} (f : C ⟶ D),
      enrichedWeakEquivalences S' ((changeBaseLift.{w, v} J).map f) ↔
        enrichedWeakEquivalences S f)
    (native : ModelCategory (EnrichedCat.{max w v, u', max w v} S'))
    (hNativeCof : letI := native; cofibrations (EnrichedCat.{max w v, u', max w v} S') =
      enrichedCofibrations S')
    (hNativeWeak : letI := native; weakEquivalences (EnrichedCat.{max w v, u', max w v} S') =
      enrichedWeakEquivalences S')
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (hrank_μ₀ : letI := hS.isLocallyPresentable; core.rank ≤ μ₀)
    (G₀ : MorphismProperty (EnrichedCat.{w, u, w} S)) [IsSmall.{w} G₀]
    (hG₀ : letI := hS.enrichedModel
      trivialCofibrations (EnrichedCat.{w, u, w} S) = weakSaturation.{w} G₀)
    (hG₀pres : ∀ a : G₀.toSet, IsCardinalPresentable a.1.left μ₀ ∧
      IsCardinalPresentable a.1.right μ₀) :
    letI := native
    ∃ (G : MorphismProperty (EnrichedCat.{max w v, u', max w v} S'))
      (_ : MorphismProperty.IsSmall.{max w v} G),
      G = MorphismProperty.ofHoms (fun g : G₀.toSet ↦ (changeBaseLift.{w, v} J).map g.1.hom) ∧
      trivialCofibrations (EnrichedCat.{max w v, u', max w v} S') = weakSaturation.{max w v} G ∧
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ a : G.toSet,
        IsCardinalPresentable a.1.left (Cardinal.lift.{v, w} μ₀) ∧
        IsCardinalPresentable a.1.right (Cardinal.lift.{v, w} μ₀) := by
  let := hS.enrichedModel
  let := native
  have := hS.isLocallyPresentable
  have := hS.preservesColimits_tensorLeft
  have := hS.preservesColimits_tensorRight
  have : PreservesColimitsOfSize.{w, w} J := core.preservesColimits
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have : HasFiniteColimits S := hasFiniteColimits_of_hasColimitsOfSize S
  have : HasFiniteColimits S' := hasFiniteColimits_of_hasColimitsOfSize S'
  have hLP0 : IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} S) := hS.isLocallyPresentable_enrichedCat
  let L := changeBaseLift.{w, v} J
  let hCoreL : SharedSmallCore L := core.liftEnriched
  have : Fact hCoreL.rank.IsRegular := hCoreL.rank_regular
  have : PreservesColimitsOfSize.{w, w} L := hCoreL.preservesColimits
  let I' := MorphismProperty.ofHoms (fun a : I₀.toSet ↦ J.map a.1.hom)
  let J' := MorphismProperty.ofHoms (fun a : J₀.toSet ↦ J.map a.1.hom)
  have hJ'small : Small.{w} J'.toSet := by dsimp only [J']; infer_instance
  have : IsSmall.{max w v} I' := by
    have : Small.{max w v} I₀.toSet := small_max_of_small.{w, v}
    dsimp only [I']; infer_instance
  have : IsSmall.{max w v} J' := ⟨small_max_of_small.{w, v}⟩
  have hCofMap {X Y : S} (f : X ⟶ Y) (hf : Cofibration f) : Cofibration (J.map f) := by
    apply (cofibration_iff _).2
    rw [hI']
    exact weakSaturation_map_le J I₀ I' (fun a ↦ le_weakSaturation I' _ ⟨a⟩) f
      (hI₀ ▸ (cofibration_iff _).1 hf)
  obtain ⟨ι, A, B, i₀_fam, hiEq⟩ := (isSmall_iff_eq_ofHoms.{w} I₀).1 inferInstance
  let : Fact hCoreL.rank.IsRegular := hCoreL.rank_regular
  let : IsCardinalLocallyPresentable (EnrichedCat.{w, u, w} S) hCoreL.rank :=
    hCoreL.isCardinalLocallyPresentable_source
  let : IsCardinalLocallyPresentable (EnrArrow (V := S)) hCoreL.rank := {}
  let : IsLocallyPresentable.{w} (EnrArrow (V := S)) :=
    ⟨⟨hCoreL.rank, inferInstance, inferInstance⟩⟩
  have hfactor (i₀ : EnrArrow (V := S)) (p : EnrArrow (V := S'))
      (hp : enrichedWeakEquivalences S' p.hom) (f : L.mapArrow.obj i₀ ⟶ p) :
      ∃ (b : EnrArrow (V := S)) (_ : enrichedWeakEquivalences S b.hom)
        (l : L.mapArrow.obj i₀ ⟶ L.mapArrow.obj b) (r : L.mapArrow.obj b ⟶ p),
        l ≫ r = f := by
    have hi₀ : IsPresentable.{w} i₀ := inferInstance
    obtain ⟨σ, _, hi₀⟩ := hi₀.exists_cardinal
    let σ' := max hCoreL.rank σ
    obtain ⟨κ, _, hσκ, hP⟩ := core.enrichedWeakEquivalences_imagePresentation hS I₀ J₀
      hI₀ hI' hJ' hBaseWeak hWeak σ'
    let : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    have hRank : hCoreL.rank ≤ κ := (le_max_left _ _).trans hσκ
    let : IsCardinalLocallyPresentable (EnrichedCat.{w, u, w} S) κ :=
      IsCardinalLocallyPresentable.of_le _ hRank
    obtain ⟨K, _, _, ⟨pres⟩⟩ := hP p hp
    have : EssentiallySmall.{max w v} K := essentiallySmall_of_small
    have hSource : IsCardinalPresentable i₀ κ :=
      isCardinalPresentable_of_le i₀ ((le_max_right _ _).trans hσκ)
    let : IsCardinalPresentable (L.mapArrow.obj i₀) (Cardinal.lift.{v, w} κ) := by
      have : IsCardinalPresentable i₀.left κ :=
        Functor.le_inverseImage_isCardinalPresentable (Arrow.leftFunc : EnrArrow (V := S) ⥤ _) _ i₀ hSource
      have : IsCardinalPresentable i₀.right κ :=
        Functor.le_inverseImage_isCardinalPresentable (Arrow.rightFunc : EnrArrow (V := S) ⥤ _) _ i₀ hSource
      have : IsCardinalPresentable (L.obj i₀.left) (Cardinal.lift.{v, w} κ) :=
        hCoreL.isCardinalPresentable_obj κ hRank _
      have : IsCardinalPresentable (L.obj i₀.right) (Cardinal.lift.{v, w} κ) :=
        hCoreL.isCardinalPresentable_obj κ hRank _
      exact Comma.isCardinalPresentable_mk (F₁ := 𝟭 _) (F₂ := 𝟭 _)
        (X₁ := L.obj i₀.left) (X₂ := L.obj i₀.right) (L.map i₀.hom)
    obtain ⟨j, l, hl⟩ := IsCardinalPresentable.exists_hom_of_isColimit
      (Cardinal.lift.{v, w} κ) pres.isColimit f
    obtain ⟨b, hb, ⟨e⟩⟩ := pres.prop_diag_obj j
    exact ⟨b, hb, l ≫ e.inv, e.hom ≫ pres.ι.app j, by
      rw [Category.assoc, Iso.inv_hom_id_assoc, hl]⟩
  -- Step 7: Lift generating trivial cofibrations `G₀` of `Cat_S` along `L` and verify
  -- `trivialCofibrations (Cat_{S'}) = weakSaturation.{max w v} G` with `w`-small-presentable endpoints!
  let G : MorphismProperty (EnrichedCat.{max w v, u', max w v} S') :=
    MorphismProperty.ofHoms (fun g : G₀.toSet ↦ L.map g.1.hom)
  have hG_small : MorphismProperty.IsSmall.{max w v} G := by
    have : Small.{w} G₀.toSet := inferInstance
    have : Small.{max w v} G₀.toSet := small_max_of_small.{w, v}
    infer_instance
  have : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hG_pres : ∀ a : G.toSet,
      IsCardinalPresentable a.1.left (Cardinal.lift.{v, w} μ₀) ∧
      IsCardinalPresentable a.1.right (Cardinal.lift.{v, w} μ₀) := by
    rintro ⟨⟨X, Y, f⟩, hf⟩
    obtain ⟨g₀, hg₀⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
    have : IsCardinalPresentable g₀.1.left μ₀ := (hG₀pres g₀).1
    have : IsCardinalPresentable g₀.1.right μ₀ := (hG₀pres g₀).2
    have hL' : IsCardinalPresentable (Arrow.leftFunc.obj (Arrow.mk (L.map g₀.1.hom)))
        (Cardinal.lift.{v, w} μ₀) :=
      hCoreL.isCardinalPresentable_obj μ₀ hrank_μ₀ g₀.1.left
    have hR' : IsCardinalPresentable (Arrow.rightFunc.obj (Arrow.mk (L.map g₀.1.hom)))
        (Cardinal.lift.{v, w} μ₀) :=
      hCoreL.isCardinalPresentable_obj μ₀ hrank_μ₀ g₀.1.right
    exact ⟨isCardinalPresentable_of_iso (Arrow.leftFunc.mapIso (eqToIso hg₀)).symm _,
           isCardinalPresentable_of_iso (Arrow.rightFunc.mapIso (eqToIso hg₀)).symm _⟩
  have hG_le : G ≤ trivialCofibrations (EnrichedCat.{max w v, u', max w v} S') := by
    intro X Y f hf
    obtain ⟨g₀, hg₀⟩ := (MorphismProperty.ofHoms_iff _ _).1 hf
    rw [(trivialCofibrations _).arrow_mk_iso_iff (eqToIso hg₀)]
    have hg0_tc : trivialCofibrations (EnrichedCat.{w, u, w} S) g₀.1.hom := by
      rw [hG₀]; exact le_weakSaturation G₀ _ g₀.2
    refine ⟨?_, ?_⟩
    · rw [hNativeCof]
      exact enrichedCofibrations_changeBaseLift.{w, v} J i₀_fam (hiEq ▸ hI₀.symm)
        hCofMap (hS.enrichedModel_cofibrations ▸ hg0_tc.1)
    · rw [hNativeWeak, hWeak]
      exact hS.enrichedModel_weakEquivalences ▸ hg0_tc.2
  have hsat_le : weakSaturation.{max w v} G ≤
      trivialCofibrations (EnrichedCat.{max w v, u', max w v} S') := by
    rw [← fibrations_llp (C := EnrichedCat.{max w v, u', max w v} S')]
    intro A B f hf X Y p hp
    have hrlp : (trivialCofibrations _).rlp p := by rwa [trivialCofibrations_rlp]
    exact (weakSaturation_le_llp_rlp G f hf) p fun _ _ g hg ↦ hrlp g (hG_le g hg)
  have hL_sat : ∀ ⦃A B : EnrichedCat.{w, u, w} S⦄ (f : A ⟶ B),
      weakSaturation.{w} G₀ f → weakSaturation.{max w v} G (L.map f) :=
    weakSaturation_map_le L G₀ G (fun a ↦ le_weakSaturation G _ ⟨a⟩)
  -- `G.rlp ⊓ W ≤ trivialFibrations`:
  have hrlp_W : G.rlp ⊓ weakEquivalences (EnrichedCat.{max w v, u', max w v} S') ≤
      trivialFibrations (EnrichedCat.{max w v, u', max w v} S') := by
    intro X Y p ⟨hp_rlp, hp_we⟩
    have hp_enr : enrichedWeakEquivalences S' p := hNativeWeak ▸ hp_we
    let ι' := ULift.{v, w} ι
    let i'_fam (k : ι') : J.obj (A k.down) ⟶ J.obj (B k.down) := J.map (i₀_fam k.down)
    have hofI' : MorphismProperty.ofHoms i'_fam = I' := by
      ext U V g
      dsimp only [I']
      rw [MorphismProperty.ofHoms_iff, MorphismProperty.ofHoms_iff]
      constructor
      · rintro ⟨⟨k⟩, hk⟩
        have hik : I₀ (i₀_fam k) := hiEq ▸ MorphismProperty.ofHoms.mk k
        exact ⟨⟨CategoryTheory.Arrow.mk (i₀_fam k), hik⟩, hk⟩
      · rintro ⟨a, ha⟩
        obtain ⟨k, hk⟩ := (MorphismProperty.ofHoms_iff i₀_fam a.1.hom).1 (hiEq ▸ a.2)
        exact ⟨ULift.up k, ha.trans (congrArg J.mapArrow.obj hk)⟩
    let I_enr' := sourceCofibrationGenerators i'_fam
    have hI_enr' : cofibrations (EnrichedCat.{max w v, u', max w v} S') =
        weakSaturation.{max w v} I_enr' := by
      rw [hNativeCof,
        ← weakSaturation_eq_enrichedCofibrations i'_fam (by rw [hofI']; exact hI'.symm)]
    rw [← cofibrations_rlp, hI_enr', rlp_weakSaturation.{max w v}]
    intro C₁ C₂ i hi
    have hgen : ∃ (A₀ B₀ : EnrichedCat.{w, u, w} S) (i₀ : A₀ ⟶ B₀),
        (letI := hS.enrichedModel; Cofibration i₀) ∧
        Nonempty (L.mapArrow.obj (CategoryTheory.Arrow.mk i₀) ≅ CategoryTheory.Arrow.mk i) := by
      rcases hi with _ | ⟨k⟩
      · refine ⟨_, _, addObject S, ?_, ⟨(changeBaseLift_addObject_arrowIso J).symm⟩⟩
        · let := hS.enrichedModel
          rw [cofibration_iff, hS.enrichedModel_cofibrations,
            ← weakSaturation_eq_enrichedCofibrations i₀_fam (hiEq ▸ hI₀.symm)]
          exact le_weakSaturation _ _ (MorphismProperty.ofHoms.mk none)
      · refine ⟨_, _, walkingArrowMap (i₀_fam k.down), ?_,
          ⟨(changeBaseLift_walkingArrowMap_arrowIso J (i₀_fam k.down)).symm⟩⟩
        · let := hS.enrichedModel
          rw [cofibration_iff, hS.enrichedModel_cofibrations,
            ← weakSaturation_eq_enrichedCofibrations i₀_fam (hiEq ▸ hI₀.symm)]
          exact le_weakSaturation _ _ (MorphismProperty.ofHoms.mk (some k.down))
    obtain ⟨A₀, B₀, i₀, hi₀_cof, ⟨ei⟩⟩ := hgen
    constructor
    intro f g sq
    let sq' : L.mapArrow.obj (Arrow.mk i₀) ⟶ Arrow.mk p := ei.hom ≫ Arrow.homMk f g sq.w
    obtain ⟨b₀, hb₀_we, l, r, hlr⟩ := hfactor (Arrow.mk i₀) (Arrow.mk p) hp_enr sq'
    let ff := hCoreL.fullyFaithful
    let lL : A₀ ⟶ b₀.left := ff.preimage l.left
    let lR : B₀ ⟶ b₀.right := ff.preimage l.right
    have hl_comm : i₀ ≫ lR = lL ≫ b₀.hom := ff.map_injective (by
      rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage]
      exact (Arrow.w l).symm)
    let P₀_po := pushout i₀ lL
    let hP₀_po : P₀_po ⟶ b₀.right := pushout.desc lR b₀.hom hl_comm
    let fac := MorphismProperty.factorizationData
      (cofibrations (EnrichedCat.{w, u, w} S))
      (trivialFibrations (EnrichedCat.{w, u, w} S)) hP₀_po
    have hpo_cof : letI := hS.enrichedModel; Cofibration (pushout.inr i₀ lL) :=
      (cofibration_iff _).2 ((cofibrations _).of_isPushout (IsPushout.of_hasPushout i₀ lL).flip
        ((cofibration_iff _).1 hi₀_cof))
    let j₀ : b₀.left ⟶ fac.Z := pushout.inr i₀ lL ≫ fac.i
    have hj₀_cof : letI := hS.enrichedModel; Cofibration j₀ := by
      have : Cofibration fac.i := (cofibration_iff _).2 fac.hi
      infer_instance
    have hj₀_we : letI := hS.enrichedModel; WeakEquivalence j₀ := by
      have hfac_eq : j₀ ≫ fac.p = b₀.hom := by
        dsimp only [j₀]; rw [Category.assoc, fac.fac, pushout.inr_desc]
      have hb₀_w : WeakEquivalence b₀.hom :=
        (weakEquivalence_iff _).2 (hS.enrichedModel_weakEquivalences.symm ▸ hb₀_we)
      have hfp_w : WeakEquivalence fac.p := (weakEquivalence_iff _).2 fac.hp.2
      exact (weakEquivalence_iff _).2
        ((weakEquivalences _).of_postcomp j₀ fac.p ((weakEquivalence_iff _).1 hfp_w)
          (hfac_eq.symm ▸ (weakEquivalence_iff _).1 hb₀_w))
    have hj₀_sat : weakSaturation.{w} G₀ j₀ := by
      rw [← hG₀]; exact ⟨(cofibration_iff _).1 hj₀_cof, (weakEquivalence_iff _).1 hj₀_we⟩
    have hLj₀_sat : weakSaturation.{max w v} G (L.map j₀) := hL_sat j₀ hj₀_sat
    have hp_sat_rlp : (weakSaturation.{max w v} G).rlp p :=
      (rlp_weakSaturation.{max w v} G).symm ▸ hp_rlp
    let sqLift : CommSq r.left (L.map j₀) p (L.map fac.p ≫ r.right) :=
      ⟨by
        rw [← Category.assoc, ← L.map_comp]
        have hfac_eq : j₀ ≫ fac.p = b₀.hom := by
          dsimp only [j₀]; rw [Category.assoc, fac.fac, pushout.inr_desc]
        rw [hfac_eq]
        exact Arrow.w r⟩
    obtain ⟨m⟩ := ((hp_sat_rlp _ hLj₀_sat).sq_hasLift sqLift).exists_lift
    refine CommSq.HasLift.mk' ⟨ei.inv.right ≫ L.map (pushout.inl i₀ lL ≫ fac.i) ≫ m.l, ?_, ?_⟩
    · have h1 : f = ei.inv.left ≫ l.left ≫ r.left := by
        have h' := congrArg Arrow.Hom.left hlr
        change l.left ≫ r.left = ei.hom.left ≫ f at h'
        rw [h', ← Category.assoc, show ei.inv.left ≫ ei.hom.left = 𝟙 C₁ from
          congrArg Arrow.Hom.left ei.inv_hom_id]
        exact (Category.id_comp f).symm
      have h2 : i ≫ ei.inv.right = ei.inv.left ≫ L.map i₀ := (Arrow.w ei.inv).symm
      rw [← Category.assoc, ← Category.assoc, h2, Category.assoc, Category.assoc,
        ← Category.assoc (L.map i₀), ← L.map_comp, ← Category.assoc i₀, pushout.condition,
        Category.assoc, L.map_comp, Category.assoc, m.fac_left, ← Category.assoc, ff.map_preimage,
        Category.assoc]
      exact h1.symm
    · have h1 : g = ei.inv.right ≫ l.right ≫ r.right := by
        have h' := congrArg Arrow.Hom.right hlr
        change l.right ≫ r.right = ei.hom.right ≫ g at h'
        rw [h', ← Category.assoc, show ei.inv.right ≫ ei.hom.right = 𝟙 C₂ from
          congrArg Arrow.Hom.right ei.inv_hom_id]
        exact (Category.id_comp g).symm
      rw [Category.assoc, Category.assoc, m.fac_right, ← Category.assoc (L.map _),
        ← L.map_comp, Category.assoc, fac.fac, pushout.inl_desc, ff.map_preimage]
      exact h1.symm
  -- Retract argument: `trivialCofibrations ≤ weakSaturation.{max w v} G`.
  have hle_sat : trivialCofibrations (EnrichedCat.{max w v, u', max w v} S') ≤
      weakSaturation.{max w v} G := by
    intro X Y i hi
    have := hasFunctorialFactorization_smallObject G
    let fac := MorphismProperty.factorizationData (weakSaturation.{max w v} G) G.rlp i
    have hg_we : weakEquivalences (EnrichedCat.{max w v, u', max w v} S') fac.i :=
      (hsat_le _ fac.hi).2
    have hq_we : weakEquivalences (EnrichedCat.{max w v, u', max w v} S') fac.p :=
      (weakEquivalences _).of_precomp fac.i fac.p hg_we (fac.fac.symm ▸ hi.2)
    have hq_tf : trivialFibrations (EnrichedCat.{max w v, u', max w v} S') fac.p :=
      hrlp_W _ ⟨fac.hp, hq_we⟩
    have hlift : HasLiftingProperty i fac.p :=
      (trivialFibrations_llp (C := EnrichedCat.{max w v, u', max w v} S') ▸ hi.1) _ hq_tf
    let sq : CommSq fac.i i fac.p (𝟙 Y) := ⟨by rw [fac.fac, Category.comp_id]⟩
    obtain ⟨m⟩ := (hlift.sq_hasLift sq).exists_lift
    let ret : RetractArrow i fac.i :=
      { i := Arrow.homMk (𝟙 X) m.l ((Category.id_comp fac.i).trans m.fac_left.symm)
        r := Arrow.homMk (𝟙 X) fac.p ((Category.id_comp i).trans fac.fac.symm)
        retract := Arrow.hom_ext _ _ (Category.id_comp _) m.fac_right }
    exact (weakSaturation.{max w v} G).of_retract ret fac.hi
  exact ⟨G, hG_small, rfl, le_antisymm hle_sat hsat_le, hG_pres⟩

private theorem exists_smallPresentable_trivialGenerators_enrichedCat_of_source_rank
    (μ₀ : Cardinal.{w}) [Fact μ₀.IsRegular]
    (hrank_μ₀ : letI := hS.isLocallyPresentable; letI := hS'.isLocallyPresentable; h.core.rank ≤ μ₀)
    (G₀ : MorphismProperty (EnrichedCat.{w, u, w} S)) [IsSmall.{w} G₀]
    (hG₀ : letI := hS.enrichedModel
      trivialCofibrations (EnrichedCat.{w, u, w} S) = weakSaturation.{w} G₀)
    (hG₀pres : ∀ a : G₀.toSet, IsCardinalPresentable a.1.left μ₀ ∧
      IsCardinalPresentable a.1.right μ₀) :
    letI := hS'.enrichedModel
    ∃ (G : MorphismProperty (EnrichedCat.{max w v, u', max w v} S'))
      (_ : MorphismProperty.IsSmall.{max w v} G),
      trivialCofibrations (EnrichedCat.{max w v, u', max w v} S') =
        weakSaturation.{max w v} G ∧
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ a : G.toSet,
        IsCardinalPresentable a.1.left (Cardinal.lift.{v, w} μ₀) ∧
        IsCardinalPresentable a.1.right (Cardinal.lift.{v, w} μ₀) := by
  let := hS'.isLocallyPresentable
  let := hS'.preservesColimits_tensorLeft
  let := hS'.preservesColimits_tensorRight
  let := hS'.isLocallyPresentable_enrichedCat
  obtain ⟨G, hG, -, hSat, hPres⟩ :=
    h.core.exists_smallPresentable_trivialGenerators_enrichedCat_of_source_rank hS
      h.I₀ h.J₀ h.cofibrations_source h.cofibrations_target h.trivialCofibrations_target
      (fun _ _ f hf ↦ (h.weakEquivalences_map_iff f).2 hf)
      (fun f ↦ h.enrichedWeakEquivalences_changeBaseLift_iff f) hS'.enrichedModel
      hS'.enrichedModel_cofibrations hS'.enrichedModel_weakEquivalences μ₀ hrank_μ₀ G₀ hG₀ hG₀pres
  exact ⟨G, hG, hSat, hPres⟩

/-- **`w`-small-presentable generating trivial cofibrations of `EnrichedCat S'`** for any
compatible same-model enlargement `h : CompatibleModelEnlargement hS hS' J`:
lifting the `w`-small generating trivial cofibrations of `EnrichedCat S` along
`changeBaseLift.{w, v} J` yields a generating set `G` for `trivialCofibrations (EnrichedCat S')`
whose endpoints are `Cardinal.lift.{v, w} μ₀`-presentable for a `w`-small regular cardinal
`μ₀ : Cardinal.{w}`. -/
theorem exists_smallPresentable_trivialGenerators_enrichedCat :
    letI := hS'.enrichedModel
    ∃ (μ₀ : Cardinal.{w}) (_ : Fact μ₀.IsRegular)
      (G : MorphismProperty (EnrichedCat.{max w v, u', max w v} S'))
      (_ : MorphismProperty.IsSmall.{max w v} G),
      trivialCofibrations (EnrichedCat.{max w v, u', max w v} S') =
        weakSaturation.{max w v} G ∧
      letI : Fact (Cardinal.lift.{v, w} μ₀).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ a : G.toSet,
        IsCardinalPresentable a.1.left (Cardinal.lift.{v, w} μ₀) ∧
        IsCardinalPresentable a.1.right (Cardinal.lift.{v, w} μ₀) := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  obtain ⟨μ₀, hμ₀_reg, hle, G₀, _, hG₀, hG₀pres⟩ :=
    exists_source_trivialGenerators_of_rank_ge (hS := hS) h.core.rank
  exact ⟨μ₀, hμ₀_reg,
    h.exists_smallPresentable_trivialGenerators_enrichedCat_of_source_rank μ₀ hle G₀ hG₀ hG₀pres⟩

omit h in
private theorem preservesInitial_of_preservesSmallColimits.{s}
    {V : Type*} [Category.{s} V] (F : V ⥤ V) [PreservesColimitsOfSize.{s, s} F] :
    PreservesColimit (Functor.empty.{0} V) F := by
  let : PreservesColimitsOfSize.{0, 0} F := preservesSmallestColimits_of_preservesColimits F
  infer_instance

omit h in
/-- A common upper bound for the shared-core ranks gives one stability threshold for
all compatible enlargements of the original model category and poset. The generating
trivial cofibration endpoints are bounded in the original enriched model before the
target category is supplied. -/
theorem exists_uniform_small_stabilityCardinal_of_core_bound
    (σ : Cardinal.{w}) (A : Type w) [PartialOrder A] [OrderTop A] :
    ∃ κ_stab : Cardinal.{w},
      ∀ (T : Type u') [Category.{max w v} T] [CartesianMonoidalCategory T] [SymmetricCategory T]
        [ModelCategory T] (L : S ⥤ T) [L.Monoidal] (hT : IsExcellentModelCategory T)
        (e : CompatibleModelEnlargement hS hT L),
      letI := hS.isLocallyPresentable
      letI := hT.isLocallyPresentable
      e.core.rank ≤ σ →
      letI := hT.preservesColimits_tensorLeft
      letI := hT.preservesColimits_tensorRight
      letI : ∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X) := fun X ↦ by
        let : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
          preservesSmallestColimits_of_preservesColimits (tensorLeft X)
        infer_instance
      letI : ∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X) := fun X ↦ by
        let : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
          preservesSmallestColimits_of_preservesColimits (tensorRight X)
        infer_instance
      letI := hT.weakEquivalences_isMonoidal
      letI := hT.enrichedModel
      letI := hT.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} T)
      letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} T) :=
        hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
      ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ_stab ≤ κ →
        letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
        ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
          (Z : I ⥤ Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} T) (c : Cocone Z),
          IsColimit c → (∀ j, IsHomotopyLimit (topCone (Z.obj j))) →
            IsHomotopyLimit (topCone c.pt) := by
  obtain ⟨μ, hμ, hσ, G₀, _, hG₀, hG₀pres⟩ := exists_source_trivialGenerators_of_rank_ge (hS := hS) σ
  refine ⟨stabilityThreshold (BelowTop A)ᵒᵖ μ μ Cardinal.aleph0.{w}, ?_⟩
  intro T _ _ _ _ L _ hT e he
  have := hS.isLocallyPresentable
  have := hT.isLocallyPresentable
  have := hS.preservesColimits_tensorLeft
  have := hS.preservesColimits_tensorRight
  have := hT.preservesColimits_tensorLeft
  have := hT.preservesColimits_tensorRight
  have : ∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X) :=
    fun X ↦ preservesInitial_of_preservesSmallColimits (tensorLeft X)
  have : ∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X) :=
    fun X ↦ preservesInitial_of_preservesSmallColimits (tensorRight X)
  have := hT.weakEquivalences_isMonoidal
  let M := EnrichedCat.{max w v, u', max w v} T
  let := hT.enrichedModel
  let := hT.isLocallyPresentable_enrichedCat
  let := hasLimitsOfSize_of_isLocallyPresentable (C := M)
  let : HasLimitsOfSize.{w, w} M := hasLimitsOfSizeShrink.{w, w, max w v, max w v} M
  have : PreservesColimitsOfSize.{w, w} L := e.preservesColimits
  have : PreservesColimitsOfSize.{0, 0} L := preservesSmallestColimits_of_preservesColimits L
  have := hS.isLocallyPresentable_enrichedCat
  have := hT.hasColimitsOfSize_enrichedCat
  let core := e.core.liftEnriched
  have : Fact (Cardinal.lift.{v, w} core.rank).IsRegular := ⟨Cardinal.IsRegular.lift core.rank_regular.out⟩
  have : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := core.isCardinalLocallyPresentable_target
  have hle : core.rank ≤ μ := he.trans hσ
  have : IsCardinalLocallyPresentable M (Cardinal.lift.{v, w} μ) :=
    IsCardinalLocallyPresentable.of_le M (Cardinal.lift_le.2 hle)
  obtain ⟨I₁, -, _, -, hI₁, -⟩ := hT.enrichedModel_exists_rlpGenerators
  obtain ⟨G, _, hGsat, hGpres⟩ :=
    e.exists_smallPresentable_trivialGenerators_enrichedCat_of_source_rank μ hle G₀ hG₀ hG₀pres
  have hW : ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], Cardinal.aleph0.{w} ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)],
        (weakEquivalences M).IsStableUnderColimitsOfShape I := by
    intro κ _ _ I _ _
    have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    have : CategoryTheory.IsFiltered I := isFiltered_of_isCardinalFiltered I (Cardinal.lift.{v, w} κ)
    have : (weakEquivalences T).IsStableUnderFilteredColimits.{max w v, max w v} :=
      hT.weakEquivalences_isStableUnderFilteredColimits
    change (weakEquivalences (EnrichedCat.{max w v, u', max w v} T)).IsStableUnderColimitsOfShape I
    rw [hT.enrichedModel_weakEquivalences]
    exact (enrichedWeakEquivalences_stableUnderFilteredColimits (V := T)).isStableUnderColimitsOfShape I
  exact isHomotopyLimit_topCone_stable_of_smallRank
    μ I₁ hI₁ μ G hGsat.symm hGpres Cardinal.aleph0.{w} hW A

/-- **Discharges the `hstab` hypothesis of `IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit`
for any compatible same-model enlargement `h : CompatibleModelEnlargement hS hS' J`.**

For any `w`-small poset `A` with a top element, there exists a `w`-small stability threshold
`κ_stab : Cardinal.{w}` such that homotopy limit cones at `⊤` in `Aᵒᵖ ⥤ Cat_{S'}` are stable under
`(max w v)`-small `Cardinal.lift.{v, w} κ`-filtered colimits for all regular `κ ≥ κ_stab`. -/
theorem exists_small_stabilityCardinal
    {A : Type w} [PartialOrder A] [OrderTop A] :
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    ∃ κ_stab : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ_stab ≤ κ →
      letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
      ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
        (Z : I ⥤ Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} S') (c : Cocone Z),
        IsColimit c → (∀ j, IsHomotopyLimit (topCone (Z.obj j))) →
          IsHomotopyLimit (topCone c.pt) := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  obtain ⟨κ_stab, hκ⟩ :=
    exists_uniform_small_stabilityCardinal_of_core_bound.{w, v, u, u'} (hS := hS) h.core.rank A
  exact ⟨κ_stab, hκ S' J hS' h le_rfl⟩

/-- **Universe-enlarged HTT Corollary A.3.6.18 for a compatible same-model enlargement** (with
transported localization interval): discharges `hstab` via `exists_small_stabilityCardinal`,
leaving only the disjoint `hlift` hypothesis (owned by the sibling homotopy-limit-lifting scope). -/
theorem largeLocalizedDiagram_isHomotopyLimit
    [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
    [MonoidalClosed S]
    (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C))
    (hlift :
      letI := hS.enrichedModel
      letI := hS.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
      letI := hS'.enrichedModel
      letI := hS'.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
      letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
        hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
      ∀ (D : Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S),
        IsHomotopyLimit (topCone D) → IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{w, v} J))) :
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    letI := hS'.hasColimitsOfSize_enrichedCat
    letI : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP
      (liftLocalizationInterval.{w, v} J i))) := by
  have : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  exact hS.largeLocalizedDiagram_isHomotopyLimit hS' J 𝒜 hA hAe C hP i e he hi hwe hb
    hlift h.exists_small_stabilityCardinal

/-- **Interval-independent universe-enlarged HTT Corollary A.3.6.18 for a compatible same-model
enlargement**: discharges `hstab` AND both interval-preservation comparisons (`hi_lift`, `hwe_lift`)
via `CompatibleModelEnlargement`, leaving only the disjoint `hlift` hypothesis. -/
theorem largeLocalizedDiagram_isHomotopyLimit_of_interval
    [IsMonoidalModelCategory S] [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
    [MonoidalClosed S]
    (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E' : EnrichedCat.{max w v, u', max w v} S'}
    (i' : walkingArrow (𝟙_ S') ⟶ E') (e' : E' ⟶ walkingIsomorphism.{max w v} S')
    (he' : i' ≫ e' = walkingArrowToIsomorphism.{max w v} S')
    (hi' : letI := hS'.enrichedModel; Cofibration i')
    (hwe' : letI := hS'.enrichedModel; WeakEquivalence e')
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C))
    (hlift :
      letI := hS.enrichedModel
      letI := hS.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
      letI := hS'.enrichedModel
      letI := hS'.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
      letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
        hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
      ∀ (D : Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S),
        IsHomotopyLimit (topCone D) → IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{w, v} J))) :
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    letI := hS'.hasColimitsOfSize_enrichedCat
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP i')) := by
  have : PreservesColimitsOfSize.{w, w} J := h.preservesColimits
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  let d :=
    letI := hS.enrichedModel
    MorphismProperty.factorizationData
      (cofibrations (EnrichedCat.{w, u, w} S))
      (trivialFibrations (EnrichedCat.{w, u, w} S))
      (walkingArrowToIsomorphism.{w} S)
  have hi : letI := hS.enrichedModel; Cofibration d.i := by
    let := hS.enrichedModel; exact (cofibration_iff _).2 d.hi
  have hwe : letI := hS.enrichedModel; WeakEquivalence d.p := by
    let := hS.enrichedModel; exact (weakEquivalence_iff _).2 d.hp.2
  have hi_lift : letI := hS'.enrichedModel; Cofibration ((changeBaseLift.{w, v} J).map d.i) := by
    let := hS'.enrichedModel
    rw [cofibration_iff, hS'.enrichedModel_cofibrations]
    exact h.cofibrations_changeBaseLift (hS.enrichedModel_cofibrations ▸ d.hi)
  have hwe_lift : letI := hS'.enrichedModel; WeakEquivalence ((changeBaseLift.{w, v} J).map d.p) := by
    let := hS'.enrichedModel
    rw [weakEquivalence_iff, hS'.enrichedModel_weakEquivalences,
      h.enrichedWeakEquivalences_changeBaseLift_iff]
    exact hS.enrichedModel_weakEquivalences ▸ d.hp.2
  exact hS.largeLocalizedDiagram_isHomotopyLimit_of_interval hS' J 𝒜 hA hAe C hP
    d.i d.p d.fac hi hwe hi_lift hwe_lift i' e' he' hi' hwe' hb
    hlift h.exists_small_stabilityCardinal

end HomotopyAndEnriched

end CompatibleModelEnlargement

end CompatibleEnlargement

end

end HigherToposTheory.EnrichedModel
