module

public import HigherToposTheory.Chapter6.CoveringSievePlusConstruction
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.FiberwiseKanExtension
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentEndpointProbe
import HigherToposTheory.Chapter5.FilteredColimitLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits
import HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.FilteredPosets
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import all HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.PointedSectionSpaces
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan

/-!
# Left exactness of the covering-sieve plus construction

Formalization of [HTT Remark 6.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599)
(April 9, 2017, printed p. 581): for any small ∞-category `C` equipped with a Grothendieck
topology `J`, the covering-sieve plus endofunctor
`CoveringSievePlus.plus J : presheaves C ⟶ presheaves C` is left exact (`isLeftExact_plus J`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.CoveringSievePlus
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.LeftKanExtension
open HigherToposTheory.FullInclusionKanExtension (terminalSectionSpaceIso)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Uniqueness of left adjoints and homotopy invariance of left exactness -/

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertex {C D : SSet.{u}} (F : C ⟶ D) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C D F)) =
      fst C (Δ[0] : SSet.{u}) ≫ F := by
  apply curry_injective
  rw [curry_uncurry]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

private def isTerminal_T_point :
    IsTerminal (AdjointFunctorCategories.T (Δ[0] : SSet.{u})) := by
  refine IsTerminal.ofUniqueHom (fun X ↦
    { app := fun d ↦ ↾fun _ ↦ opObjEquiv.symm
        ((stdSimplex.objEquiv).symm (SimplexCategory.const _ ⦋0⦌ 0))
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _
        apply opObjEquiv.injective; apply stdSimplex.objEquiv.injective
        ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _) }) ?_
  intro X f
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply opObjEquiv.injective; apply stdSimplex.objEquiv.injective
  ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

/-- The map `Δ[0] ⨿ Δ[0] ⟶ coherentIso` picking out the two endpoints `x₀, x₁` is a monomorphism. -/
private theorem mono_coherentIso_endpoints :
    Mono (coprod.desc (SSet.const SSet.coherentIso.x₀.{u})
      (SSet.const SSet.coherentIso.x₁.{u}) : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ SSet.coherentIso.{u}) := by
  rw [NatTrans.mono_iff_mono_app]
  intro ⟨d⟩
  rw [mono_iff_injective]
  let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ SSet.coherentIso.{u} :=
    coprod.desc (SSet.const SSet.coherentIso.x₀.{u}) (SSet.const SSet.coherentIso.x₁.{u})
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op d)
  let hc : IsColimit (ev.mapCocone (BinaryCofan.mk (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _)
      (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _))) :=
    isColimitOfPreserves ev (coprodIsCoprod (Δ[0] : SSet.{u}) Δ[0])
  have hval (x : ((Δ[0] : SSet.{u}) ⨿ Δ[0]).obj (op d)) :
      (∃ a, (coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app (op d) a = x ∧
        (i.app (op d) x).obj 0 = WalkingIso.zero) ∨
      (∃ b, (coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app (op d) b = x ∧
        (i.app (op d) x).obj 0 = WalkingIso.one) := by
    obtain ⟨⟨j⟩, a, ha⟩ := Types.jointly_surjective_of_isColimit hc x
    cases j with
    | left =>
      let a' : (Δ[0] : SSet.{u}).obj (op d) := a
      left
      refine ⟨a', ha, ?_⟩
      rw [← ha]
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inl_desc
        (SSet.const SSet.coherentIso.x₀.{u} : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u})
        (SSet.const SSet.coherentIso.x₁.{u} : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u})) (op d)) a'
      rw [NatTrans.comp_app, types_comp_apply] at h1
      change (i.app (op d) ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app (op d) a')).obj 0 = _
      change (i.app (op d) ((coprod.inl : (Δ[0] : SSet.{u}) ⟶ _).app (op d) a')) = _ at h1
      rw [h1]; rfl
    | right =>
      let a' : (Δ[0] : SSet.{u}).obj (op d) := a
      right
      refine ⟨a', ha, ?_⟩
      rw [← ha]
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (coprod.inr_desc
        (SSet.const SSet.coherentIso.x₀.{u} : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u})
        (SSet.const SSet.coherentIso.x₁.{u} : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso.{u})) (op d)) a'
      rw [NatTrans.comp_app, types_comp_apply] at h1
      change (i.app (op d) ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app (op d) a')).obj 0 = _
      change (i.app (op d) ((coprod.inr : (Δ[0] : SSet.{u}) ⟶ _).app (op d) a')) = _ at h1
      rw [h1]; rfl
  intro x y hxy
  have hsub : Subsingleton ((Δ[0] : SSet.{u}).obj (op d)) :=
    ⟨fun a b ↦ stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _⟩
  rcases hval x with ⟨a₁, rfl, hx⟩ | ⟨b₁, rfl, hx⟩ <;>
  rcases hval y with ⟨a₂, rfl, hy⟩ | ⟨b₂, rfl, hy⟩
  · rw [Subsingleton.elim a₁ a₂]
  · exfalso; exact (by decide : WalkingIso.zero ≠ WalkingIso.one)
      (hx.symm.trans ((congrArg (fun z ↦ z.obj 0) hxy).trans hy))
  · exfalso; exact (by decide : WalkingIso.one ≠ WalkingIso.zero)
      (hx.symm.trans ((congrArg (fun z ↦ z.obj 0) hxy).trans hy))
  · rw [Subsingleton.elim b₁ b₂]

/-- Any two left adjoints to the same right adjoint are homotopic in the functor quasicategory
(consequence of HTT Proposition 5.2.6.2). -/
theorem areHomotopic_of_isQuasicategoryLeftAdjoint {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    {L₁ L₂ : C ⟶ D} {G : D ⟶ C}
    (h₁ : IsQuasicategoryLeftAdjoint L₁ G) (h₂ : IsQuasicategoryLeftAdjoint L₂ G) :
    AreHomotopic L₁ L₂ := by
  open AdjointFunctorCategories in
  let hFib := TwistedAttachment.endpointFibrations (C := C) (D := D)
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (functorSimplicialSet D C).Quasicategory := functorSimplicialSet_quasicategory D C
  let : (FunLeft C D : SSet.{u}).Quasicategory := quasicategory_fullSubcategory _
  let : (FunRight D C : SSet.{u}).Quasicategory := quasicategory_fullSubcategory _
  let : (FunRight D C : SSet.{u}).op.Quasicategory := quasicategory_op
  let l₁v : (FunLeft C D : SSet.{u}) _⦋0⦌ :=
    ⟨(functorSimplicialSetVertexEquiv C D).symm L₁,
      (mem_fullSubcategory_obj_zero _ _).2 ⟨G, by
        change IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv C D ((functorSimplicialSetVertexEquiv C D).symm L₁)) G
        rwa [Equiv.apply_symm_apply]⟩⟩
  let l₂v : (FunLeft C D : SSet.{u}) _⦋0⦌ :=
    ⟨(functorSimplicialSetVertexEquiv C D).symm L₂,
      (mem_fullSubcategory_obj_zero _ _).2 ⟨G, by
        change IsQuasicategoryLeftAdjoint
          (functorSimplicialSetVertexEquiv C D ((functorSimplicialSetVertexEquiv C D).symm L₂)) G
        rwa [Equiv.apply_symm_apply]⟩⟩
  let gv : (FunRight D C : SSet.{u}).op _⦋0⦌ :=
    opObjEquiv.symm ⟨(functorSimplicialSetVertexEquiv D C).symm G,
      (mem_fullSubcategory_obj_zero _ _).2 ⟨L₁, by
        change IsQuasicategoryLeftAdjoint L₁
          (functorSimplicialSetVertexEquiv D C ((functorSimplicialSetVertexEquiv D C).symm G))
        rwa [Equiv.apply_symm_apply]⟩⟩
  have hRightIso : ∀ (p₁ p₂ : (Paired C D) _⦋0⦌),
      (rightEndpoint C D).app (op ⦋0⦌) p₁ = gv →
      (rightEndpoint C D).app (op ⦋0⦌) p₂ = gv →
      Nonempty (HomotopyCategory.mk ((leftEndpoint C D).app (op ⦋0⦌) p₁) ≅
        HomotopyCategory.mk ((leftEndpoint C D).app (op ⦋0⦌) p₂)) := by
    intro p₁ p₂ hp₁ hp₂
    let i : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ SSet.coherentIso.{u} :=
      coprod.desc (SSet.const SSet.coherentIso.x₀.{u}) (SSet.const SSet.coherentIso.x₁.{u})
    let : Mono i := mono_coherentIso_endpoints
    let f : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Paired C D :=
      coprod.desc (SSet.const p₁) (SSet.const p₂)
    have hsq : CommSq f i (rightEndpoint C D) (SSet.const gv) := ⟨by
      apply coprod.hom_ext
      · rw [← Category.assoc, coprod.inl_desc, SSet.const_comp, hp₁,
          ← Category.assoc, coprod.inl_desc, SSet.comp_const]
      · rw [← Category.assoc, coprod.inr_desc, SSet.const_comp, hp₂,
          ← Category.assoc, coprod.inr_desc, SSet.comp_const]⟩
    obtain ⟨l⟩ := ((hFib.2 i inferInstance).sq_hasLift hsq).exists_lift
    have hl0 : l.l.app (op ⦋0⦌) SSet.coherentIso.x₀ = p₁ := by
      have h : coprod.inl ≫ i ≫ l.l = coprod.inl ≫ f := congrArg (coprod.inl ≫ ·) l.fac_left
      rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc, SSet.const_comp] at h
      have hy := congrArg SSet.yonedaEquiv h
      rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy
    have hl1 : l.l.app (op ⦋0⦌) SSet.coherentIso.x₁ = p₂ := by
      have h : coprod.inr ≫ i ≫ l.l = coprod.inr ≫ f := congrArg (coprod.inr ≫ ·) l.fac_left
      rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc, SSet.const_comp] at h
      have hy := congrArg SSet.yonedaEquiv h
      rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hy
    let : IsIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u}) :=
      (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩
    let isoP := (SSet.mapHomotopyCategory (l.l ≫ leftEndpoint C D)).mapIso
      (asIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u}))
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk,
      NatTrans.comp_app, types_comp_apply, types_comp_apply, hl0, hl1] at isoP
    exact ⟨isoP⟩
  let mkPairedVertex : ∀ (L : C ⟶ D) (hL : IsQuasicategoryLeftAdjoint L G)
      (lv : (FunLeft C D : SSet.{u}) _⦋0⦌)
      (hlv : lv.val = (functorSimplicialSetVertexEquiv C D).symm L),
      ∃ p : (Paired C D) _⦋0⦌,
        (leftEndpoint C D).app (op ⦋0⦌) p = lv ∧
        (rightEndpoint C D).app (op ⦋0⦌) p = gv := by
    intro L hL lv hlv
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L G).1 hL
    let lMap : (Δ[0] : SSet.{u}) ⟶ (FunLeft C D : SSet.{u}) := SSet.const lv
    let rMap : (Δ[0] : SSet.{u}) ⟶ (FunRight D C : SSet.{u}).op := SSet.const gv
    have hLAt : ∀ a : (Δ[0] : SSet.{u}) ⟶ Δ[0], leftAt lMap a = L := by
      intro a
      have ha : a = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
      subst ha
      dsimp only [leftAt, leftFamily, atPoint]
      have hli : lMap ≫ (FunLeft C D).ι = SSet.yonedaEquiv.symm lv.val := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]; rfl
      rw [hli, hlv, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      change lift (𝟙 C) (stdSimplex.isTerminalObj₀.from C ≫ 𝟙 Δ[0]) ≫
        uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C D L)) = L
      rw [uncurry_yonedaEquiv_symm_functionSpaceVertex, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, Category.id_comp]
    have hRAt : ∀ a : (Δ[0] : SSet.{u}) ⟶ Δ[0], rightAt rMap a = G := by
      intro a
      have ha : a = 𝟙 Δ[0] := stdSimplex.isTerminalObj₀.hom_ext _ _
      subst ha
      dsimp only [rightAt, rightFamily, atPoint]
      have hri : opFunctor.map rMap ≫ opFunctorCompOpFunctorIso.hom.app _ ≫ (FunRight D C).ι =
          (stdSimplex.opIso ⦋0⦌).hom ≫
            SSet.yonedaEquiv.symm (functionSpaceVertexEquiv D C G) := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        change _ = (functorSimplicialSet D C).map _ (functionSpaceVertexEquiv D C G)
        rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
        rfl
      rw [hri, uncurry_natural_left, uncurry_yonedaEquiv_symm_functionSpaceVertex]
      rw [← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
        CartesianMonoidalCategory.lift_fst, Category.id_comp]
    have hComp : composite lMap rMap = fst C (T Δ[0]) ≫ L ≫ G := by
      have hinv : fst C (T Δ[0]) ≫ atPoint C (twistedPoint ≫ Tmap (𝟙 Δ[0])) = 𝟙 (C ⊗ T Δ[0]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [atPoint]
        · exact isTerminal_T_point.hom_ext _ _
      calc composite lMap rMap
          = (fst C (T Δ[0]) ≫ atPoint C (twistedPoint ≫ Tmap (𝟙 Δ[0]))) ≫ composite lMap rMap := by
            rw [hinv, Category.id_comp]
        _ = fst C (T Δ[0]) ≫ leftAt lMap (𝟙 Δ[0]) ≫ rightAt rMap (𝟙 Δ[0]) := by
            rw [Category.assoc, composite_at]
        _ = fst C (T Δ[0]) ≫ L ≫ G := by rw [hLAt, hRAt]
    let fam : Families C D Δ[0] :=
      { left := lMap
        right := rMap
        unitFamily :=
          { h := (fst C (T Δ[0]) ▷ (Δ[1] : SSet.{u})) ≫ η.h
            h₀ := by
              change IntervalCorrespondence.intervalFace _ 0 ≫ _ = fst C (T Δ[0])
              rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
              change fst C (T Δ[0]) ≫ SSet.ι₀ ≫ η.h = fst C (T Δ[0])
              rw [η.h₀, Category.comp_id]
            h₁ := by
              change IntervalCorrespondence.intervalFace _ 1 ≫ _ = composite lMap rMap
              rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
              change fst C (T Δ[0]) ≫ SSet.ι₁ ≫ η.h = composite lMap rMap
              rw [η.h₁, hComp]
            rel := by
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext
              rintro ⟨⟨_, h⟩, _⟩; exact False.elim h } }
    have hFam : fam.IsPointwiseUnit := by
      intro a
      have hunit : (fam.unit a).h = η.h := by
        change (atPoint C (twistedPoint ≫ Tmap a) ▷ (Δ[1] : SSet.{u})) ≫
          (fst C (T Δ[0]) ▷ (Δ[1] : SSet.{u})) ≫ η.h = η.h
        rw [← MonoidalCategory.comp_whiskerRight_assoc, atPoint_fst, id_whiskerRight,
          Category.id_comp]
      change IsUniversalUnit (leftAt lMap a) (rightAt rMap a) (fam.unit a).h
      rw [hunit]
      rw [hLAt a, hRAt a]
      exact ⟨η, rfl, hη⟩
    refine ⟨⟨fam, hFam⟩, ?_, ?_⟩
    · exact SSet.yonedaEquiv_const lv
    · exact SSet.yonedaEquiv_const gv
  obtain ⟨p₁, hp₁l, hp₁r⟩ := mkPairedVertex L₁ h₁ l₁v rfl
  obtain ⟨p₂, hp₂l, hp₂r⟩ := mkPairedVertex L₂ h₂ l₂v rfl
  obtain ⟨iso⟩ := hRightIso p₁ p₂ hp₁r hp₂r
  rw [hp₁l, hp₂l] at iso
  have hIsoFun := (SSet.mapHomotopyCategory (FunLeft C D).ι).mapIso iso
  exact ⟨hIsoFun⟩

/-- Left exactness is invariant under homotopy of functors (dual of HTT Proposition 5.3.2.4(3)). -/
theorem IsLeftExact.of_areHomotopic {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {F F' : C ⟶ D} (hF : IsLeftExact F) (h : AreHomotopic F F') :
    IsLeftExact F' := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : (functorSimplicialSet C D).Quasicategory := functorSimplicialSet_quasicategory C D
  let : (functorSimplicialSet C.op D.op).Quasicategory := functorSimplicialSet_quasicategory C.op D.op
  change IsKappaLeftExact F Cardinal.aleph0.{u + 1} at hF
  change IsKappaLeftExact F' Cardinal.aleph0.{u + 1}
  rw [isKappaLeftExact_iff_op] at hF ⊢
  refine hF.of_functionSpaceIsoClass_eq ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_)
  obtain ⟨iso⟩ := h
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at iso
  let e := functionSpaceOpIso C D
  have hOpIso : Nonempty (HomotopyCategory.mk (opObjEquiv.symm (functionSpaceVertexEquiv C D F)) ≅
      HomotopyCategory.mk (opObjEquiv.symm (functionSpaceVertexEquiv C D F'))) :=
    ⟨((opToOpHomotopy ((ihom C).obj D)).mapIso iso.op).symm⟩
  obtain ⟨isoOp⟩ := hOpIso
  let iso' := (SSet.mapHomotopyCategory e.hom).mapIso isoOp
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at iso'
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  rw [← functionSpaceOpIso_vertex F, ← functionSpaceOpIso_vertex F']
  exact ⟨iso'⟩

/-! ### Section 2: Left exactness of `sourceRestriction` and `projectionRightExtension` -/

theorem admitsFiniteColimits_presheaves_op (A : SSet.{u}) :
    AdmitsFiniteColimits (presheaves A).op :=
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ by
    let : FunctorToTypes.Small.{u} K :=
      small_simplicialSet_of_hasCardinalLT (hasCardinalLT_of_finite K.N Cardinal.aleph0.{u} le_rfl)
    obtain ⟨q, hq, hlim⟩ := (exists_limitAndColimitDiagrams_presheaves p).1
    let q' : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ presheaves A := q
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q', hq⟩,
      (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hlim

/-- Restriction along any simplicial map `f : A ⟶ B` is left exact on presheaves. -/
theorem isLeftExact_restrict {A B : SSet.{u}} (f : A ⟶ B) :
    IsLeftExact (CoveringSievePlus.restrict f) := by
  let : (presheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (presheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_presheaves_op B)]
  intro K _ q hq
  rw [isLimitDiagram_presheaves_iff] at hq ⊢
  intro x
  rw [Category.assoc]
  have hev : CoveringSievePlus.restrict f ≫ evalAtVertex x spaces.{u} =
      evalAtVertex (((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f)).app (op ⦋0⦌) x)
        spaces.{u} := by
    unfold CoveringSievePlus.restrict
    exact evalAtVertex_pre _ x
  rw [hev]
  exact hq _

theorem isLeftExact_sourceRestriction {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsLeftExact (CoveringSievePlus.sourceRestriction J) :=
  isLeftExact_restrict (CoveringSievePlus.source J)

theorem isLeftExact_projectionRightExtension {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsLeftExact (CoveringSievePlus.projectionRightExtension J) := by
  let : (presheaves (plusSite J)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (presheaves (covInfinityCat J)).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_presheaves_op _)]
  intro K _ q hq
  exact (projectionRightExtension_isRightAdjoint J).isLimitDiagram_comp q hq

/-! ### Section 3: CoCartesian fibrations under opposite and `uliftFunctor`, and filteredness of fibers -/

private abbrev U := SSet.uliftFunctor.{u + 1, u}

/-- If `p : X ⟶ S` is a Cartesian fibration, then `opFunctor.map p : X.op ⟶ S.op` is a
coCartesian fibration. -/
theorem isCocartesianFibration_op_of_isCartesian {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) : IsCocartesianFibration (opFunctor.map p) := by
  rw [isCocartesianFibration_iff_shared, cocartesianFibrations_iff_op_cartesianFibrations,
    ← isCartesianFibration_iff_shared]
  have hPb : IsPullback (opFunctorCompOpFunctorIso.hom.app X) (opFunctor.map (opFunctor.map p))
      p (opFunctorCompOpFunctorIso.hom.app S) :=
    IsPullback.of_horiz_isIso ⟨opFunctorCompOpFunctorIso.hom.naturality p⟩
  exact isCartesianFibration_of_isPullback hPb hp

/-- If `p : X ⟶ S` is a coCartesian fibration, then `opFunctor.map p : X.op ⟶ S.op` is a
Cartesian fibration. -/
theorem isCartesianFibration_op_of_isCocartesian {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) : IsCartesianFibration (opFunctor.map p) := by
  rw [isCartesianFibration_iff_shared]
  rw [isCocartesianFibration_iff_shared, cocartesianFibrations_iff_op_cartesianFibrations] at hp
  exact hp

private theorem uliftStdIso_hom_map {m n : SimplexCategory} (f : m ⟶ n) :
    U.map (stdSimplex.map f) ≫ (uliftStdIso.{u, u + 1} n).hom =
      (uliftStdIso.{u, u + 1} m).hom ≫ stdSimplex.map f := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem uliftStdIso_inv_map {m n : SimplexCategory} (f : m ⟶ n) :
    stdSimplex.map f ≫ (uliftStdIso.{u, u + 1} n).inv =
      (uliftStdIso.{u, u + 1} m).inv ≫ U.map (stdSimplex.map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, uliftStdIso_hom_map, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

private theorem uliftHornIso_inv_ι (n : ℕ) (k : Fin (n + 1)) :
    (horn n k).ι ≫ (uliftStdIso.{u, u + 1} ⦋n⦌).inv =
      (uliftHornIso.{u, u + 1} n k).inv ≫ U.map (horn n k).ι := by
  rw [Iso.comp_inv_eq, Category.assoc, ← uliftHornIso_ι, Iso.inv_hom_id_assoc]

private theorem ulift_firstOuterHornInitialEdge (n : ℕ) :
    U.map (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n) ≫
        (uliftHornIso.{u, u + 1} (0 + n + 2) 0).hom =
      (uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫
        LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n := by
  apply (cancel_mono (horn (0 + n + 2) 0).ι).1
  rw [Category.assoc, Category.assoc]
  have hι : (uliftHornIso.{u, u + 1} (0 + n + 2) 0).hom ≫ (horn (0 + n + 2) 0).ι =
      U.map (horn (0 + n + 2) 0).ι ≫ (uliftStdIso.{u, u + 1} ⦋0 + n + 2⦌).hom :=
    (uliftHornIso_ι (0 + n + 2) 0).symm
  rw [hι, ← U.map_comp_assoc,
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n,
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι n,
    uliftStdIso_hom_map]

/-- `SSet.uliftFunctor` preserves `IsCocartesianFibration`. -/
theorem isCocartesianFibration_ulift {E S : SSet.{u}} {p : E ⟶ S}
    (hp : IsCocartesianFibration p) :
    IsCocartesianFibration ((SSet.uliftFunctor.{u + 1, u}).map p) := by
  let ff : U.FullyFaithful := fullyFaithfulSSetULift
  rw [isCocartesianFibration_iff_shared] at hp ⊢
  constructor
  · intro A B i hi
    simp only [innerHornInclusions_eq_iSup, iSup_iff] at hi
    obtain ⟨n, ⟨k, h0, hn⟩⟩ := hi
    refine ⟨fun {f g} sq ↦ ?_⟩
    let f₀ := ff.preimage ((uliftHornIso.{u, u + 1} (n + 2) k).hom ≫ f)
    let g₀ := ff.preimage ((uliftStdIso.{u, u + 1} ⦋n + 2⦌).hom ≫ g)
    have sq' : CommSq f₀ (horn (n + 2) k).ι p g₀ := ⟨by
      apply ff.map_injective
      simp only [Functor.map_comp, f₀, g₀, ff.map_preimage]
      have hι : (uliftHornIso.{u, u + 1} (n + 2) k).hom ≫ (horn (n + 2) k).ι =
          U.map (horn (n + 2) k).ι ≫ (uliftStdIso.{u, u + 1} ⦋n + 2⦌).hom :=
        (uliftHornIso_ι (n + 2) k).symm
      rw [Category.assoc, sq.w, ← Category.assoc, hι, Category.assoc]⟩
    have hmem : innerHornInclusions.{u} (horn (n + 2) k).ι := .intro k h0 hn
    have hL : sq'.HasLift := (hp.1 _ hmem).sq_hasLift sq'
    obtain ⟨l₀⟩ := hL.exists_lift
    let l : (Δ[n + 2] : SSet.{u + 1}) ⟶ U.obj E :=
      (uliftStdIso.{u, u + 1} ⦋n + 2⦌).inv ≫ U.map l₀.l
    refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
    · dsimp only [l]
      rw [← Category.assoc, uliftHornIso_inv_ι, Category.assoc, ← U.map_comp, l₀.fac_left,
        ff.map_preimage, Iso.inv_hom_id_assoc]
    · dsimp only [l]
      rw [Category.assoc, ← U.map_comp, l₀.fac_right, ff.map_preimage, Iso.inv_hom_id_assoc]
  · intro x b hx
    let x₀ : (Δ[0] : SSet.{u}) ⟶ E := ff.preimage ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ x)
    let b₀ : (Δ[1] : SSet.{u}) ⟶ S := ff.preimage ((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ b)
    have hx₀ : x₀ ≫ p = stdSimplex.δ (1 : Fin 2) ≫ b₀ := by
      apply ff.map_injective
      simp only [Functor.map_comp, x₀, b₀, ff.map_preimage]
      have hδ : (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ stdSimplex.δ (1 : Fin 2) =
          U.map (stdSimplex.δ (1 : Fin 2)) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom :=
        (uliftStdIso_hom_map (SimplexCategory.δ (1 : Fin 2))).symm
      rw [Category.assoc, hx, ← Category.assoc, hδ, Category.assoc]
    obtain ⟨e₀, he₀_src, he₀_proj, he₀_cocart⟩ := hp.2 x₀ b₀ hx₀
    let e : (Δ[1] : SSet.{u + 1}) ⟶ U.obj E := (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ U.map e₀
    refine ⟨e, ?_, ?_, ?_⟩
    · dsimp only [e]
      have hδ : stdSimplex.δ (1 : Fin 2) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).inv =
          (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫ U.map (stdSimplex.δ (1 : Fin 2)) :=
        uliftStdIso_inv_map (SimplexCategory.δ (1 : Fin 2))
      rw [← Category.assoc, hδ, Category.assoc, ← U.map_comp, he₀_src,
        ff.map_preimage, Iso.inv_hom_id_assoc]
    · dsimp only [e]
      rw [Category.assoc, ← U.map_comp, he₀_proj, ff.map_preimage, Iso.inv_hom_id_assoc]
    · rw [LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn] at he₀_cocart ⊢
      intro n f g sq hedge
      let f₀ : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ E :=
        ff.preimage ((uliftHornIso.{u, u + 1} (0 + n + 2) 0).hom ≫ f)
      let g₀ : (Δ[0 + n + 2] : SSet.{u}) ⟶ S :=
        ff.preimage ((uliftStdIso.{u, u + 1} ⦋0 + n + 2⦌).hom ≫ g)
      have hsq₀ : CommSq f₀ (horn (0 + n + 2) 0).ι p g₀ := ⟨by
        apply ff.map_injective
        simp only [Functor.map_comp, f₀, g₀, ff.map_preimage]
        have hι : (uliftHornIso.{u, u + 1} (0 + n + 2) 0).hom ≫ (horn (0 + n + 2) 0).ι =
            U.map (horn (0 + n + 2) 0).ι ≫ (uliftStdIso.{u, u + 1} ⦋0 + n + 2⦌).hom :=
          (uliftHornIso_ι (0 + n + 2) 0).symm
        rw [Category.assoc, sq.w, ← Category.assoc, hι, Category.assoc]⟩
      have hEdge₀ : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ f₀ = e₀ := by
        apply ff.map_injective
        simp only [Functor.map_comp, f₀, ff.map_preimage]
        rw [← Category.assoc, ulift_firstOuterHornInitialEdge, Category.assoc, hedge]
        simp [e]
      obtain ⟨l₀⟩ := (he₀_cocart n hsq₀ hEdge₀).exists_lift
      let l : (Δ[0 + n + 2] : SSet.{u + 1}) ⟶ U.obj E :=
        (uliftStdIso.{u, u + 1} ⦋0 + n + 2⦌).inv ≫ U.map l₀.l
      refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
      · dsimp only [l]
        rw [← Category.assoc, uliftHornIso_inv_ι, Category.assoc, ← U.map_comp, l₀.fac_left,
          ff.map_preimage, Iso.inv_hom_id_assoc]
      · dsimp only [l]
        rw [Category.assoc, ← U.map_comp, l₀.fac_right, ff.map_preimage, Iso.inv_hom_id_assoc]

/-- The nerve of the opposite of the covering-sieve poset `CovCat.Fiber J_h c` is `ℵ₀`-filtered. -/
private theorem isKappaFiltered_nerve_op_covFiber {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (c : C _⦋0⦌) :
    HigherToposTheory.IsKappaFiltered
      (nerve (ULift.{u + 1} (CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J)
        (HomotopyCategory.mk c))ᵒᵈ)) Cardinal.aleph0.{u} := by
  let J_h := infinityGrothendieckTopologyEquivHomotopy C J
  let P := ULift.{u + 1} (CovCat.Fiber J_h (HomotopyCategory.mk c))ᵒᵈ
  rw [isKappaFiltered_iff_shared]
  refine isKappaFiltered_nerve_of_upperBounds Cardinal.isRegular_aleph0 fun S hS ↦ ?_
  have hFin : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
  have hSetFin : S.Finite := Set.finite_coe_iff.1 hFin
  let F : Finset P := hSetFin.toFinset
  suffices ∃ b : P, ∀ a ∈ F, a ≤ b by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, fun a ha ↦ hb a (hSetFin.mem_toFinset.2 ha)⟩
  classical
  induction F using Finset.induction with
  | empty =>
    exact ⟨ULift.up (OrderDual.toDual ⟨⊤, J_h.top_mem _⟩), fun _ h ↦ by simp at h⟩
  | @insert x s _ ih =>
    obtain ⟨b, hb⟩ := ih
    let xS : CovCat.Fiber J_h (HomotopyCategory.mk c) := OrderDual.ofDual x.down
    let bS : CovCat.Fiber J_h (HomotopyCategory.mk c) := OrderDual.ofDual b.down
    let m : CovCat.Fiber J_h (HomotopyCategory.mk c) :=
      ⟨xS.1 ⊓ bS.1, J_h.intersection_covering xS.2 bS.2⟩
    refine ⟨ULift.up (OrderDual.toDual m), fun a ha ↦ ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | has
    · exact show m.1 ≤ xS.1 from inf_le_left
    · exact show m.1 ≤ (OrderDual.ofDual a.down).1 from
        le_trans inf_le_right (hb a has)

/-- Isomorphism `(nerve A).op ≅ nerve Aᵒᵈ` for any partial order `A`. -/
private def nerveOpIsoOrderDual (A : Type u) [PartialOrder A] :
    (nerve A).op ≅ nerve Aᵒᵈ where
  hom :=
    { app := fun ⟨d⟩ ↦ ↾fun x ↦
        let y : ComposableArrows A d.len := opObjEquiv x
        { obj := fun i ↦ OrderDual.toDual (y.obj i.rev)
          map := fun {i j} f ↦ homOfLE (show y.obj j.rev ≤ y.obj i.rev from
            leOfHom (y.map (homOfLE (Fin.rev_le_rev.2 (leOfHom f))))) }
      naturality := fun ⟨d₁⟩ ⟨d₂⟩ f ↦ by
        apply ConcreteCategory.hom_ext; intro x
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        dsimp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
        change OrderDual.toDual ((opObjEquiv x).obj ((SimplexCategory.rev.map f.unop).toOrderHom i.rev)) =
          OrderDual.toDual ((opObjEquiv x).obj (f.unop.toOrderHom i).rev)
        congr 2
        rw [SimplexCategory.rev_map_apply, Fin.rev_rev]; rfl }
  inv :=
    { app := fun ⟨d⟩ ↦ ↾fun x ↦ opObjEquiv.symm
        { obj := fun i ↦ OrderDual.ofDual (x.obj i.rev)
          map := fun {i j} f ↦ homOfLE (show OrderDual.ofDual (x.obj i.rev) ≤
            OrderDual.ofDual (x.obj j.rev) from
            leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom f))))) }
      naturality := fun ⟨d₁⟩ ⟨d₂⟩ f ↦ by
        apply ConcreteCategory.hom_ext; intro x
        apply opObjEquiv.injective
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        dsimp only [types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
        rw [Equiv.apply_symm_apply]
        change OrderDual.ofDual (x.obj (f.unop.toOrderHom i.rev)) =
          OrderDual.ofDual (x.obj ((SimplexCategory.rev.map f.unop).toOrderHom i).rev)
        congr 2
        rw [SimplexCategory.rev_map_apply, Fin.rev_rev]; rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
    apply opObjEquiv.injective
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change (opObjEquiv x).obj i.rev.rev = (opObjEquiv x).obj i
    rw [Fin.rev_rev]
  inv_hom_id := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change x.obj i.rev.rev = x.obj i
    rw [Fin.rev_rev]

/-- Isomorphism `U.obj (nerve A) ≅ nerve (ULift.{u + 1} A)` for any partial order `A`. -/
private def uliftNerveIso (A : Type u) [PartialOrder A] :
    U.obj (nerve A) ≅ nerve (ULift.{u + 1} A) where
  hom :=
    { app := fun ⟨d⟩ ↦ ↾fun x ↦
        { obj := fun i ↦ ULift.up (x.down.obj i)
          map := fun {i j} f ↦ homOfLE (show ULift.up (x.down.obj i) ≤ ULift.up (x.down.obj j) from
            leOfHom (x.down.map f)) }
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
  inv :=
    { app := fun ⟨d⟩ ↦ ↾fun x ↦ ULift.up
        { obj := fun i ↦ (x.obj i).down
          map := fun {i j} f ↦ homOfLE (show (x.obj i).down ≤ (x.obj j).down from
            @leOfHom (ULift.{u + 1} A) _ (x.obj i) (x.obj j) (x.map f)) }
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        exact congrArg ULift.up (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)) }
  hom_inv_id := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
    exact congrArg ULift.up (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
  inv_hom_id := by
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The strict fiber of `U.map (opFunctor.map (covForget J))` over any vertex `b` of `U.obj C.op`
is `ℵ₀`-filtered. -/
private theorem isKappaFiltered_ulift_op_covForget_fiber {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (b : (U.obj C.op) _⦋0⦌) :
    HigherToposTheory.IsKappaFiltered
      (FiberwiseKanMap.Fiber (U.map (opFunctor.map (covForget J))) b) Cardinal.aleph0.{u} := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let c : C _⦋0⦌ := opObjEquiv b.down
  let pc : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  have hb : ULift.up (opObjEquiv.symm c) = b := by
    cases b with | up b' => exact congrArg ULift.up (Equiv.symm_apply_apply _ _)
  let pb₀ : IsPullback (pullback.fst (covForget J) pc)
      (pullback.snd (covForget J) pc) (covForget J) pc :=
    IsPullback.of_hasPullback (covForget J) pc
  let pbOp := pb₀.map opFunctor
  have pb₁ : IsPullback (U.map (opFunctor.map (pullback.fst (covForget J) pc)))
      (U.map (opFunctor.map (pullback.snd (covForget J) pc)))
      (U.map (opFunctor.map (covForget J))) (U.map (opFunctor.map pc)) := by
    apply IsPullback.of_forall_isPullback_app
    intro d
    exact (pbOp.map ((evaluation _ _).obj d)).map CategoryTheory.uliftFunctor.{u + 1, u}
  have hConst : (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
      U.map ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map pc) =
      SSet.const b := by
    have h1 : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map pc =
        SSet.const (opObjEquiv.symm c) := by
      apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
      apply opObjEquiv.injective
      change pc.app (op d) (opObjEquiv (((stdSimplex.opIso ⦋0⦌).inv).app (op d) x)) =
        C.map (SimplexCategory.const d ⦋0⦌ 0).op c
      have hconst_d : ∀ y : (Δ[0] : SSet.{u}).obj (op d),
          pc.app (op d) y = C.map (SimplexCategory.const d ⦋0⦌ 0).op c := fun _ ↦ rfl
      exact hconst_d _
    rw [h1]
    apply SSet.hom_ext; intro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
    change ULift.up ((SSet.const (opObjEquiv.symm c)).app (op d) _) =
      ULift.up (C.op.map (SimplexCategory.const d ⦋0⦌ 0).op b.down)
    congr 1
  let ePt : (Δ[0] : SSet.{u + 1}) ≅ U.obj (Δ[0] : SSet.{u}).op :=
    (uliftStdIso.{u, u + 1} ⦋0⦌).symm ≪≫ U.mapIso (stdSimplex.opIso ⦋0⦌).symm
  have hPb : IsPullback (U.map (opFunctor.map (pullback.fst (covForget J) pc)))
      (U.map (opFunctor.map (pullback.snd (covForget J) pc)) ≫ ePt.inv)
      (U.map (opFunctor.map (covForget J))) (SSet.const b) := by
    refine pb₁.of_iso (Iso.refl _) (Iso.refl _) ePt.symm (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    rw [Iso.eq_inv_comp]
    dsimp only [ePt]
    rw [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      ← U.map_comp]
    exact hConst.symm
  let isoFib : FiberwiseKanMap.Fiber (U.map (opFunctor.map (covForget J))) b ≅
      nerve (ULift.{u + 1} (CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J)
        (HomotopyCategory.mk c))ᵒᵈ) :=
    hPb.isoPullback.symm ≪≫ U.mapIso (opFunctor.mapIso (covInfinityCatFiberIso J c)) ≪≫
      U.mapIso (nerveOpIsoOrderDual _) ≪≫ uliftNerveIso _
  let : InnerFibration isoFib.hom := ⟨innerFibrations.of_isIso isoFib.hom⟩
  let : (FiberwiseKanMap.Fiber (U.map (opFunctor.map (covForget J))) b).Quasicategory :=
    quasicategory_of_innerFibration isoFib.hom
  exact (isKappaFiltered_iff_of_categoricalEquivalence
    (SSet.categoricalEquivalences.of_isIso isoFib.hom)).2 (isKappaFiltered_nerve_op_covFiber J c)

/-! ### Section 4: Left exactness of `forgetLeftExtension J` (HTT Remark 6.2.2.11) -/

private theorem small_commaLink_local {Q : SSet.{u + 1}} [hQ : FunctorToTypes.Small.{u} Q]
    (P : ObjectProperty Q.HomotopyCategory) (x : Q _⦋0⦌) :
    FunctorToTypes.Small.{u} (commaLink P x) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let i := (fullSubcategory Q P).ι
    let σ := SSet.yonedaEquiv.symm x
    let p := simplicialOvercategoryProjection σ
    let e := simplicialOvercategoryHomEquiv σ (Δ[n] : SSet.{u + 1})
    let j := simplicialJoinStdIso.{u + 1} n 0
    let : Small.{u} (Q _⦋n⦌) := hQ _
    let : Small.{u} ((fullSubcategory Q P : SSet.{u + 1}) _⦋n⦌) :=
      small_of_injective Subtype.val_injective
    let : Small.{u} (Q _⦋n + 0 + 1⦌) := hQ _
    refine small_of_injective (f := fun (z : (commaLink P x) _⦋n⦌) ↦
      (SSet.yonedaEquiv (j.inv ≫ (e (SSet.yonedaEquiv.symm z ≫ pullback.fst p i)).val),
        (pullback.snd p i).app (op ⦋n⦌) z)) ?_
    intro a b h
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply e.injective; apply Subtype.ext
      exact (cancel_epi j.inv).1 (SSet.yonedaEquiv.injective (congrArg Prod.fst h))
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg Prod.snd h

private theorem small_cylinder_local {A B : SSet.{u + 1}} [FunctorToTypes.Small.{u} A]
    [hB : FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    FunctorToTypes.Small.{u} (LeftExtensionCylinder δ) := by
  intro d
  let L := LeftExtensionCylinder δ
  let hA : FunctorToTypes.Small.{u} (A ⊗ (Δ[1] : SSet.{u + 1})) := small_tensor_stdSimplex A 1
  let : Small.{u} ((A ⊗ (Δ[1] : SSet.{u + 1})).obj d) := hA d
  let : Small.{u} (B.obj d) := hB d
  let f : (A ⊗ (Δ[1] : SSet.{u + 1})).obj d ⊕ B.obj d → L.obj d :=
    Sum.elim ((LeftExtensionCylinder.prismIn δ).app d) ((LeftExtensionCylinder.targetIn δ).app d)
  apply small_of_surjective (f := f)
  intro x
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ :=
    Types.eq_or_eq_of_isPushout ((LeftExtensionCylinder.isPushout δ).map ((evaluation _ _).obj d)) x
  · exact ⟨Sum.inl y, hy⟩
  · exact ⟨Sum.inr y, hy⟩

private theorem exists_small_leftKanFamily_spaces {A B : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} A] [FunctorToTypes.Small.{u} B] (δ : A ⟶ B) :
    ∃ (Q : SSet.{u + 1}) (_ : Q.Quasicategory) (_ : FunctorToTypes.Small.{u} Q)
      (p : Q ⟶ Δ[1]) (k : LeftExtensionCylinder δ ⟶ Q)
      (_ : innerAnodyneExtensions k) (_ : k ≫ p = LeftExtensionCylinder.projection δ)
      (l : (ihom A).obj spaces.{u} ⟶ zeroFiberLeftKanDiagrams p spaces.{u}),
      l ≫ diagramRestriction p spaces.{u} k = 𝟙 _ := by
  let L := LeftExtensionCylinder δ
  let : FunctorToTypes.Small.{u} L := small_cylinder_local δ
  let S := FunctorToTypes.shrink.{u} L
  let eS := simplicialShrinkLiftIso L
  let Q₀ := quasicategoryReplacement.obj S
  let Q := U.obj Q₀
  let k : L ⟶ Q := eS.inv ≫ U.map (quasicategoryReplacementUnit.app S)
  have hi : innerAnodyneExtensions k :=
    innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso eS.inv)
      (innerAnodyneExtensions_ulift (innerAnodyneExtensions_quasicategoryReplacementUnit S))
  let : Q.Quasicategory := (quasicategory_ulift_iff Q₀).2 inferInstance
  let : FunctorToTypes.Small.{u} Q := fun d ↦ small_ulift (Q₀.obj d)
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection δ) k
      (terminal.from (Δ[1] : SSet.{u + 1})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u + 1})) :=
    hi _ (mem_innerFibrations _)
  let p : Q ⟶ Δ[1] := sq.lift
  have hk : k ≫ p = LeftExtensionCylinder.projection δ := sq.fac_left
  let D := spaces.{u}
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hExt : HasPointwiseExtensions (zeroVertices p) (terminal.from D) (terminal.from Q) := by
    intro F hF
    apply (exists_pointwiseRelativeLeftKanExtension_iff (zeroVertices p) F (terminal.from D)
      (terminal.from Q) ((quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance) hF).2
    intro x
    let : FunctorToTypes.Small.{u} (commaLink (zeroVertices p) x) :=
      small_commaLink_local (zeroVertices p) x
    obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_spaces
      (linkProjection (fullSubcategory Q (zeroVertices p)).ι (SSet.yonedaEquiv.symm x) ≫ F)
    refine ⟨q, hq, terminal.hom_ext _ _, ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    exact hcol
  let P := zeroVertices p
  let f := terminal.from D
  let G := terminal.from Q
  let X := pointwiseExtensions P f G
  let j := (fullSubcategory Q P).ι
  let r := sectionSpaceRestriction j f G
  let e := terminalSectionSpaceIso (D := D) G
  let e₀ := terminalSectionSpaceIso (D := D) (j ≫ G)
  let q := e₀.hom ≫ (pre (sourceComparison k hk)).app D
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have hq : trivialKanFibrations q :=
    trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e₀.hom)
      (trivial_of_innerAnodyne_pre (innerAnodyne_sourceComparison k hk hi))
  have hr : trivialKanFibrations (X.ι ≫ r) := by
    change trivialKanFibrations ((pointwiseExtensions P f G).ι ≫
      sectionSpaceRestriction (fullSubcategory Q P).ι f G)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations_pointwiseRestriction P f G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P f G hExt).hom)
  have hm : trivialKanFibrations ((X.ι ≫ r) ≫ q) := trivialKanFibrations.comp_mem _ _ hr hq
  have hrlp : (monomorphisms SSet.{u + 1}).rlp ((X.ι ≫ r) ≫ q) := by
    change SSet.modelCategoryQuillen.I.rlp _ at hm
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  let liftFam : (X : SSet.{u + 1}) ⟶ zeroFiberLeftKanDiagrams p D :=
    Subcomplex.lift (X.ι ≫ e.hom) (by
      apply range_le_fullSubcategory_of_vertices
      intro z
      let w := X.ι.app (op ⦋0⦌) z
      have hw := (mem_pointwiseExtensions_vertex P f G w).1 z.property
      change IsLeftKanFromZeroFiber p ((functionSpaceVertexEquiv Q D).symm (e.hom.app (op ⦋0⦌) w))
      change IsLeftKanFromZeroFiber p ((functionSpaceVertexEquiv Q D).symm
        ((pullback.fst ((ihom Q).map f) (functionSpaceDiagramPoint G)).app (op ⦋0⦌) w))
      rw [← strictSectionVertex_projection f G, Equiv.symm_apply_apply]
      exact (isLeftKanFromZeroFiber_iff_pointwise p _).2 (hw.prefix_eq.symm ▸ hw))
  refine ⟨Q, inferInstance, inferInstance, p, k, hi, hk, s ≫ liftFam, ?_⟩
  have hcomp : e.hom ≫ (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D = r ≫ q := by
    change e.hom ≫ _ = r ≫ e₀.hom ≫ _
    rw [← NatTrans.comp_app, ← pre_map, ← sourceComparison_ι k hk, pre_map, NatTrans.comp_app,
      ← Category.assoc, ← FullInclusionKanExtension.terminalSectionSpaceIso_restriction j G,
      Category.assoc]
  unfold diagramRestriction cylinderFamily
  simp only [Category.assoc, liftFam]
  change s ≫ (Subcomplex.lift (X.ι ≫ e.hom) _ ≫ (fullSubcategory _ _).ι) ≫
    (pre k).app D ≫ (pre (LeftExtensionCylinder.sourceIn δ)).app D = _
  rw [Subcomplex.lift_ι, Category.assoc X.ι, hcomp, ← Category.assoc X.ι]
  rwa [Category.assoc] at hs

/-- Strict isomorphism `LeftExtensionCylinder (t : K ⟶ Δ[0]) ≅ fatJoin K Δ[0]`. -/
private def leftExtensionCylinderPointIsoFatJoin (K : SSet.{u}) :
    LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K) ≅ fatJoin K (Δ[0] : SSet.{u}) := by
  let t := stdSimplex.isTerminalObj₀.from K
  let isoK : K ⊗ (Δ[0] : SSet.{u}) ≅ K :=
    { hom := fst K Δ[0]
      inv := lift (𝟙 K) t
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp }
  let hom : LeftExtensionCylinder t ⟶ fatJoin K (Δ[0] : SSet.{u}) :=
    (LeftExtensionCylinder.isPushout t).desc
      ((isoK.inv ▷ (Δ[1] : SSet.{u})) ≫ fatJoinCylinder K Δ[0])
      (fatJoinInr K Δ[0]) (by
        rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ι₁_fatJoinCylinder, ← Category.assoc]
        exact congrArg (· ≫ fatJoinInr K Δ[0]) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let inv : fatJoin K (Δ[0] : SSet.{u}) ⟶ LeftExtensionCylinder t :=
    fatJoin.desc (LeftExtensionCylinder.sourceIn t)
      ((isoK.hom ▷ (Δ[1] : SSet.{u})) ≫ LeftExtensionCylinder.prismIn t)
      (LeftExtensionCylinder.targetIn t)
      (by
        rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ← LeftExtensionCylinder.sourceIn])
      (by
        rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, LeftExtensionCylinder.timeOne_prismIn,
          ← Category.assoc]
        exact congrArg (· ≫ LeftExtensionCylinder.targetIn t) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine ⟨hom, inv, ?_, ?_⟩
  · apply (LeftExtensionCylinder.isPushout t).hom_ext
    · rw [← Category.assoc, (LeftExtensionCylinder.isPushout t).inl_desc, Category.assoc,
        fatJoin.cylinder_desc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
        isoK.inv_hom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, (LeftExtensionCylinder.isPushout t).inr_desc, fatJoin.inr_desc,
        Category.comp_id]
  · apply fatJoin.hom_ext
    · rw [← Category.assoc, fatJoin.inl_desc, LeftExtensionCylinder.sourceIn, Category.assoc,
        (LeftExtensionCylinder.isPushout t).inl_desc, ← Category.assoc, SSet.ι₀_comp,
        Category.assoc, ι₀_fatJoinCylinder, ← Category.assoc]
      have h1 : isoK.inv ≫ fst K Δ[0] = 𝟙 K := isoK.inv_hom_id
      rw [h1, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, fatJoin.cylinder_desc, Category.assoc,
        (LeftExtensionCylinder.isPushout t).inl_desc, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, isoK.hom_inv_id, id_whiskerRight,
        Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, fatJoin.inr_desc, (LeftExtensionCylinder.isPushout t).inr_desc,
        Category.comp_id]

private theorem transposeFamily_apply_vertex {A B C : SSet.{u}}
    (f : A ⟶ (ihom B).obj C) (b : B _⦋0⦌) :
    (functionSpaceVertexEquiv A C).symm ((transposeFamily f).app (op ⦋0⦌) b) =
      f ≫ evalAtVertex b C := by
  rw [← transposeFamily_apply, transposeFamily_twice]

/-- For a left Kan extension `β : LeftExtension (K ⟶ T) F` where `T` is terminal (`T ≅ Δ[0]`) and
`K` is a `u`-small `κ`-filtered quasicategory, the pointwise colimit cone in `Fun(L◃, spaces)`
shows that if every `F(k)` is a limit diagram in `spaces`, so is the target `β.target`. -/
private theorem isLimitDiagram_target_of_isLeftKan_toTerminal
    {K T L : SSet.{u + 1}} [K.Quasicategory] [FunctorToTypes.Small.{u} K]
    (hT : IsTerminal T) {κ : Cardinal.{u}} (hK : HigherToposTheory.IsKappaFiltered K κ)
    (hL : HasCardinalLT L.N κ)
    {F : K ⟶ (ihom (simplicialLeftCone L)).obj spaces.{u}}
    (β : LeftExtension (hT.from K) F) (hβ : β.IsLeftKan)
    (hF : ∀ k : K _⦋0⦌, IsLimitDiagram ((functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm
      (F.app (op ⦋0⦌) k))) :
    ∀ t : T _⦋0⦌, IsLimitDiagram ((functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm
      (β.target.app (op ⦋0⦌) t)) := by
  intro t
  let D := (ihom (simplicialLeftCone L)).obj spaces.{u}
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let eT : T ≅ (Δ[0] : SSet.{u + 1}) := hT.uniqueUpToIso stdSimplex.isTerminalObj₀
  let : FunctorToTypes.Small.{u} T := fun d ↦
    small_of_injective (f := fun _ : T.obj d ↦ PUnit.unit) fun x y _ ↦
      (mono_iff_injective (eT.hom.app d)).1 inferInstance
        (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  let Cyl := LeftExtensionCylinder (hT.from K)
  let : FunctorToTypes.Small.{u} Cyl := small_cylinder_local (hT.from K)
  let S := FunctorToTypes.shrink.{u} Cyl
  let eS := simplicialShrinkLiftIso Cyl
  let Q₀ := quasicategoryReplacement.obj S
  let Q := U.obj Q₀
  let k : Cyl ⟶ Q := eS.inv ≫ U.map (quasicategoryReplacementUnit.app S)
  have hi : innerAnodyneExtensions k :=
    innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions.of_isIso eS.inv)
      (innerAnodyneExtensions_ulift (innerAnodyneExtensions_quasicategoryReplacementUnit S))
  let : Mono k := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  let : Q.Quasicategory := (quasicategory_ulift_iff Q₀).2 inferInstance
  let : FunctorToTypes.Small.{u} Q := fun _ ↦ small_ulift _
  let : (Δ[1] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 1
  let sq : CommSq (LeftExtensionCylinder.projection (hT.from K)) k
      (terminal.from (Δ[1] : SSet.{u + 1})) (terminal.from Q) := ⟨terminal.hom_ext _ _⟩
  let : HasLiftingProperty k (terminal.from (Δ[1] : SSet.{u + 1})) :=
    hi _ (mem_innerFibrations _)
  let p : Q ⟶ Δ[1] := sq.lift
  have hk : k ≫ p = LeftExtensionCylinder.projection (hT.from K) := sq.fac_left
  obtain ⟨G, hGk, hGkan⟩ :=
    hβ.exists_factorization_diagram p k hi.categoricalEquivalence hk
  let y : Q _⦋0⦌ := (LeftExtensionCylinder.targetIn (hT.from K) ≫ k).app (op ⦋0⦌) t
  let cylIso : Cyl ≅ LeftExtensionCylinder (stdSimplex.isTerminalObj₀.from K) :=
    { hom := (LeftExtensionCylinder.isPushout (hT.from K)).desc
        (LeftExtensionCylinder.prismIn _) (eT.hom ≫ LeftExtensionCylinder.targetIn _) (by
          rw [LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc]
          exact congrArg (· ≫ LeftExtensionCylinder.targetIn _)
            (stdSimplex.isTerminalObj₀.hom_ext _ _))
      inv := (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).desc
        (LeftExtensionCylinder.prismIn _) (eT.inv ≫ LeftExtensionCylinder.targetIn _) (by
          rw [LeftExtensionCylinder.timeOne_prismIn, ← Category.assoc]
          exact congrArg (· ≫ LeftExtensionCylinder.targetIn _) (hT.hom_ext _ _))
      hom_inv_id := by
        apply (LeftExtensionCylinder.isPushout (hT.from K)).hom_ext
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inl_desc,
            (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inl_desc,
            Category.comp_id]
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc,
            Category.assoc, (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc,
            Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).hom_ext
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inl_desc,
            (LeftExtensionCylinder.isPushout (hT.from K)).inl_desc, Category.comp_id]
        · rw [← Category.assoc, (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc,
            Category.assoc, (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc,
            Iso.inv_hom_id_assoc, Category.comp_id] }
  let toCone : Cyl ⟶ simplicialRightCone K :=
    cylIso.hom ≫ (leftExtensionCylinderPointIsoFatJoin K).hom ≫ fatJoinComparison K Δ[0]
  have : IsIso cylIso.hom := Iso.isIso_hom cylIso
  have hToCone : SSet.categoricalEquivalences toCone :=
    SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso cylIso.hom)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso (leftExtensionCylinderPointIsoFatJoin K).hom)
        (categoricalEquivalences_fatJoinComparison K Δ[0]))
  let : (Δ[0] : SSet.{u + 1}).Quasicategory := quasicategory_stdSimplex 0
  let : (LeanFormalizations.Quasicategories.simplicialJoin K (Δ[0] : SSet.{u + 1})).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K Δ[0]
  let : (simplicialRightCone K).Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_simplicialJoin K Δ[0]
  let fac := factorizationData (monomorphisms SSet.{u + 1}) (monomorphisms SSet.{u + 1}).rlp toCone
  let : Mono fac.i := fac.hi
  let : InnerFibration fac.p := ⟨fun _ _ j hj ↦ fac.hp j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : fac.Z.Quasicategory := quasicategory_of_innerFibration fac.p
  have hi_cat : SSet.categoricalEquivalences fac.i :=
    SSet.categoricalEquivalences.of_postcomp fac.i fac.p
      (SSet.categoricalEquivalence_of_rlp_monomorphisms fac.hp) (fac.fac.symm ▸ hToCone)
  let sqLift : CommSq k fac.i (terminal.from Q) (terminal.from fac.Z) := ⟨terminal.hom_ext _ _⟩
  have hQCat := (quasicategory_iff_categoricalFibrations_terminal_from Q).1 inferInstance
  obtain ⟨liftZ⟩ := ((hQCat fac.i ⟨inferInstance, hi_cat⟩).sq_hasLift sqLift).exists_lift
  have hLiftZ_cat : SSet.categoricalEquivalences liftZ.l :=
    SSet.categoricalEquivalences.of_precomp fac.i liftZ.l hi_cat
      (liftZ.fac_left.symm ▸ hi.categoricalEquivalence)
  let vZ : fac.Z _⦋0⦌ := (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i).app (op ⦋0⦌) t
  have hvZ_p : fac.p.app (op ⦋0⦌) vZ = LeanFormalizations.Quasicategories.rightConeApex K := by
    have hcomp : LeftExtensionCylinder.targetIn (hT.from K) ≫ toCone =
        eT.hom ≫ simplicialJoinInr K (Δ[0] : SSet.{u + 1}) := by
      dsimp only [toCone]
      have h1 : LeftExtensionCylinder.targetIn (hT.from K) ≫ cylIso.hom =
          eT.hom ≫ LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) :=
        (LeftExtensionCylinder.isPushout (hT.from K)).inr_desc _ _ _
      have h2 : LeftExtensionCylinder.targetIn (stdSimplex.isTerminalObj₀.from K) ≫
          (leftExtensionCylinderPointIsoFatJoin K).hom = fatJoinInr K Δ[0] :=
        (LeftExtensionCylinder.isPushout (stdSimplex.isTerminalObj₀.from K)).inr_desc _ _ _
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (LeftExtensionCylinder.targetIn _),
        h2, fatJoinInr_comparison]
    change (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i ≫ fac.p).app (op ⦋0⦌) t = _
    rw [fac.fac, hcomp]
    have ht0 : eT.hom.app (op ⦋0⦌) t = stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    change (simplicialJoinInr K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌) (eT.hom.app (op ⦋0⦌) t) = _
    rw [ht0]; rfl
  have hvZ_l : liftZ.l.app (op ⦋0⦌) vZ = y := by
    change (LeftExtensionCylinder.targetIn (hT.from K) ≫ fac.i ≫ liftZ.l).app (op ⦋0⦌) t = _
    rw [liftZ.fac_left]
  have hy_hfinal : SimplicialMap.IsHFinal y := by
    have hApex : SimplicialMap.IsHFinal (LeanFormalizations.Quasicategories.rightConeApex K) :=
      (SimplicialMap.isHFinal_iff_isFinal (LeanFormalizations.Quasicategories.rightConeApex K)).2
        (isFinal_rightConeApex K)
    have hZ : SimplicialMap.IsHFinal vZ :=
      (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences fac.p).2
          (SSet.categoricalEquivalence_of_rlp_monomorphisms fac.hp)) vZ).1 (hvZ_p.symm ▸ hApex)
    have hW := (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences liftZ.l).2 hLiftZ_cat)
      vZ).2 hZ
    rwa [hvZ_l] at hW
  have hy_final : LeanFormalizations.Quasicategories.IsFinal Q y :=
    (SimplicialMap.isHFinal_iff_isFinal y).1 hy_hfinal
  have hProj_rlp : (monomorphisms SSet.{u + 1}).rlp
      (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y)) := by
    have hSh := (isFinal_iff_rlp_leftJoinExtensionsProjection y).1 hy_final
    have hEqProj : ∀ {a b : (Δ[0] : SSet.{u + 1}) ⟶ Q} (hab : a = b),
        (eqToIso (congrArg leftJoinExtensions hab)).hom ≫ leftJoinExtensionsProjection b =
          leftJoinExtensionsProjection a := by
      rintro a _ rfl; simp
    have hIso : Arrow.mk (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y)) ≅
        Arrow.mk (leftJoinExtensionsProjection (SSet.const y)) :=
      Arrow.isoMk
        (simplicialOvercategoryIsoShared (SSet.yonedaEquiv.symm y) ≪≫
          eqToIso (congrArg leftJoinExtensions (SSet.yonedaEquiv_symm_zero y)))
        (Iso.refl Q) (by
          simp only [Arrow.mk_hom, Iso.trans_hom, Iso.refl_hom, Category.assoc]
          rw [hEqProj (SSet.yonedaEquiv_symm_zero y), simplicialOvercategoryIsoShared_projection]
          exact (Category.comp_id _).symm)
    exact ((monomorphisms SSet.{u + 1}).rlp.arrow_mk_iso_iff hIso).2 hSh
  let I_y := relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm y)
  let π_y : I_y ⟶ zeroFiber p := linkProjection (zeroFiberInclusion p) (SSet.yonedaEquiv.symm y)
  have hπ_rlp : (monomorphisms SSet.{u + 1}).rlp π_y :=
    (monomorphisms SSet.{u + 1}).rlp.of_isPullback
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection (SSet.yonedaEquiv.symm y))
        (zeroFiberInclusion p)) hProj_rlp
  have hπ_cat : SSet.categoricalEquivalences π_y :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms hπ_rlp
  let : FunctorToTypes.Small.{u} I_y := by
    let : FunctorToTypes.Small.{u} (commaLink (zeroVertices p) y) :=
      small_commaLink_local (zeroVertices p) y
    intro d
    let : Small.{u} ((commaLink (zeroVertices p) y).obj d) := inferInstance
    exact small_of_injective ((mono_iff_injective ((zeroFiberCommaIso p y).hom.app d)).1 inferInstance)
  let : (fullSubcategory Q (zeroVertices p) : SSet.{u + 1}).Quasicategory :=
    quasicategory_fullSubcategory (zeroVertices p)
  let : InnerFibration (zeroFiberIsoFullSubcategory p).hom :=
    ⟨innerFibrations.of_isIso (zeroFiberIsoFullSubcategory p).hom⟩
  let : (zeroFiber p).Quasicategory :=
    quasicategory_of_innerFibration (zeroFiberIsoFullSubcategory p).hom
  let : InnerFibration π_y := ⟨fun _ _ j hj ↦ hπ_rlp j (innerHornInclusions_le_monomorphisms j hj)⟩
  let : I_y.Quasicategory := quasicategory_of_innerFibration π_y
  let sFull := sourceComparison k hk
  have hsFull_cat : SSet.categoricalEquivalences sFull :=
    (innerAnodyne_sourceComparison k hk hi).categoricalEquivalence
  let sZero : K ⟶ zeroFiber p := sFull ≫ (zeroFiberIsoFullSubcategory p).inv
  have hsZero_cat : SSet.categoricalEquivalences sZero :=
    SSet.categoricalEquivalences.comp_mem _ _ hsFull_cat (SSet.categoricalEquivalences.of_isIso _)
  have hI_y_filt : HigherToposTheory.IsKappaFiltered I_y κ := by
    have hZero_filt : HigherToposTheory.IsKappaFiltered (zeroFiber p) κ :=
      (isKappaFiltered_iff_of_categoricalEquivalence hsZero_cat).1 hK
    exact (isKappaFiltered_iff_of_categoricalEquivalence hπ_cat).2 hZero_filt
  let q_y : simplicialRightCone I_y ⟶ D := zeroFiberCone p G y
  have hq_y_colim : IsColimitDiagram q_y := hGkan y
  have hq_y_pt : ∀ x : (simplicialLeftCone L) _⦋0⦌,
      IsColimitDiagram (q_y ≫ evalAtVertex x spaces.{u}) :=
    (isColimitDiagram_functorSpaces_iff q_y).1 hq_y_colim
  have hq_y_base : ∀ a : I_y _⦋0⦌,
      IsLimitDiagram ((functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm
        ((simplicialRightConeDiagram.app I_y ≫ q_y).app (op ⦋0⦌) a)) := by
    intro a
    let z : (zeroFiber p) _⦋0⦌ := π_y.app (op ⦋0⦌) a
    have hza : (simplicialRightConeDiagram.app I_y ≫ q_y).app (op ⦋0⦌) a =
        (zeroFiberInclusion p ≫ G).app (op ⦋0⦌) z := by
      have h1 : simplicialRightConeDiagram.app I_y ≫ q_y = π_y ≫ zeroFiberInclusion p ≫ G :=
        zeroFiberCone_inl p G y
      rw [h1, NatTrans.comp_app, types_comp_apply]; rfl
    have hEss : (SSet.mapHomotopyCategory sZero).IsEquivalence :=
      isEquivalence_hoFunctor_map_of_categoricalEquivalences hsZero_cat
    obtain ⟨k₀', ⟨isoZ⟩⟩ := Functor.EssSurj.mem_essImage (F := SSet.mapHomotopyCategory sZero)
      (HomotopyCategory.mk z)
    obtain ⟨k₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective k₀'
    have hk₀ : HomotopyCategory.objEquiv.symm k₀ = HomotopyCategory.mk k₀ :=
      HomotopyCategory.objEquiv.injective (by simp)
    rw [hk₀, mapHomotopyCategory_obj_mk] at isoZ
    have hIsoD : HomotopyCategory.mk ((sZero ≫ zeroFiberInclusion p ≫ G).app (op ⦋0⦌) k₀) ≅
        HomotopyCategory.mk ((zeroFiberInclusion p ≫ G).app (op ⦋0⦌) z) := by
      have := (SSet.mapHomotopyCategory (zeroFiberInclusion p ≫ G)).mapIso isoZ
      simpa only [mapHomotopyCategory_obj_mk, NatTrans.comp_app, types_comp_apply] using this
    have hsZero_F : sZero ≫ zeroFiberInclusion p ≫ G = F := by
      dsimp only [sZero, sFull]
      rw [Category.assoc, zeroFiberIsoFullSubcategory_inv_inclusion_assoc,
        sourceComparison_ι_assoc k hk]
      change LeftExtensionCylinder.sourceIn (hT.from K) ≫ k ≫ G = F
      rw [hGk, β.sourceIn_toCylinder]
    rw [hsZero_F] at hIsoD
    have hHom : AreHomotopic
        ((functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm (F.app (op ⦋0⦌) k₀))
        ((functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm
          ((simplicialRightConeDiagram.app I_y ≫ q_y).app (op ⦋0⦌) a)) := by
      rw [hza, AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨hIsoD⟩
    exact (isLimitDiagram_iff_of_areHomotopic hHom).1 (hF k₀)
  have hLim := hI_y_filt.isLimitDiagram_comp_of_pointwise_colimitDiagram hL
    (𝟙 (simplicialLeftCone L)) q_y
    (fun x ↦ by simpa only [NatTrans.id_app, types_id_apply] using hq_y_pt x)
    (fun a ↦ by
      have h1 : 𝟙 (simplicialLeftCone L) ≫
          (functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm
            ((simplicialRightConeDiagram.app I_y ≫ q_y).app (op ⦋0⦌) a) =
          (functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm
            ((simplicialRightConeDiagram.app I_y ≫ q_y).app (op ⦋0⦌) a) := Category.id_comp _
      rw [h1]
      exact hq_y_base a)
  have hLim' : IsLimitDiagram
      ((functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm (colimitConeApex q_y)) := by
    have h1 : 𝟙 (simplicialLeftCone L) ≫
        (functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm (colimitConeApex q_y) =
        (functionSpaceVertexEquiv (simplicialLeftCone L) spaces.{u}).symm (colimitConeApex q_y) :=
      Category.id_comp _
    rwa [h1] at hLim
  have hApex : colimitConeApex q_y = β.target.app (op ⦋0⦌) t := by
    change SSet.yonedaEquiv (simplicialJoinInr I_y Δ[0] ≫ zeroFiberCone p G y) = _
    rw [zeroFiberCone_inr, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (LeftExtensionCylinder.targetIn (hT.from K) ≫ k ≫ G).app (op ⦋0⦌) t = _
    rw [hGk, β.targetIn_toCylinder]
  rwa [hApex] at hLim'

/-- **HTT Remark 6.2.2.11 (`ρ!` is left exact).** -/
theorem isLeftExact_forgetLeftExtension {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsLeftExact (CoveringSievePlus.forgetLeftExtension J) := by
  let A := U.obj (covInfinityCat J).op
  let B := U.obj C.op
  let : (covInfinityCat J).Quasicategory := quasicategory_covInfinityCat J
  let : (covInfinityCat J).op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : A.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : FunctorToTypes.Small.{u} A := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{u} B := fun _ ↦ small_ulift _
  let δ : A ⟶ B := U.map (opFunctor.map (covForget J))
  have hδ : IsCocartesianFibration δ :=
    isCocartesianFibration_ulift (isCocartesianFibration_op_of_isCartesian (isCartesianFibration_covForget J))
  obtain ⟨Q, hQ, hQsmall, p, k, hi, hk, l, hl⟩ := exists_small_leftKanFamily_spaces δ
  let : Q.Quasicategory := hQ
  let : FunctorToTypes.Small.{u} Q := hQsmall
  let L₀ : presheaves (covInfinityCat J) ⟶ presheaves C :=
    (l ≫ cylinderFamily p spaces.{u} k) ≫ (pre (LeftExtensionCylinder.targetIn δ)).app spaces.{u}
  have hL₀_adj : IsQuasicategoryLeftAdjoint L₀ (CoveringSievePlus.forgetRestriction J) :=
    leftKanExtension_isLeftAdjoint hi hk l hl
  have hL₀_le : IsLeftExact L₀ := by
    let : (presheaves (covInfinityCat J)).Quasicategory := functorSimplicialSet_quasicategory _ _
    let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
    rw [isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_presheaves_op _)]
    intro K _ q hq
    let Kcone := simplicialLeftCone K
    let D := (ihom Kcone).obj spaces.{u}
    let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
    let G : Q ⟶ D := transposeFamily (q ≫ l ≫ (fullSubcategory _ (zeroFiberLeftKanObjects p spaces.{u})).ι)
    have hG_eval : ∀ v : Kcone _⦋0⦌, G ≫ evalAtVertex v spaces.{u} =
        (functionSpaceVertexEquiv Q spaces.{u}).symm
          ((l.app (op ⦋0⦌) (q.app (op ⦋0⦌) v)).val) := by
      intro v
      dsimp only [G]
      rw [transposeFamily_apply]
      rfl
    have hG_kan : IsLeftKanFromZeroFiber p G := by
      intro x
      let I_x := relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm x)
      let : FunctorToTypes.Small.{u} I_x := by
        let : FunctorToTypes.Small.{u} (commaLink (zeroVertices p) x) :=
          small_commaLink_local (zeroVertices p) x
        intro d
        let : Small.{u} ((commaLink (zeroVertices p) x).obj d) := inferInstance
        exact small_of_injective ((mono_iff_injective ((zeroFiberCommaIso p x).hom.app d)).1 inferInstance)
      exact (@isColimitDiagram_functorSpaces_iff I_x Kcone _ (zeroFiberCone p G x)).2 fun v ↦ by
        rw [zeroFiberCone, Category.assoc, hG_eval v]
        let y := l.app (op ⦋0⦌) (q.app (op ⦋0⦌) v)
        have hy : IsLeftKanFromZeroFiber p ((functionSpaceVertexEquiv Q spaces.{u}).symm y.val) :=
          (mem_fullSubcategory_obj_zero (zeroFiberLeftKanObjects p spaces.{u}) y.val).1 y.property
        exact hy x
    have hkG_src : LeftExtensionCylinder.sourceIn δ ≫ (k ≫ G) = transposeFamily q := by
      rw [← transposeFamily_twice (LeftExtensionCylinder.sourceIn δ ≫ (k ≫ G)),
        ← transposeFamily_twice (transposeFamily q)]
      congr 1
      rw [transposeFamily_pre, transposeFamily_pre, transposeFamily_twice, transposeFamily_twice]
      change q ≫ l ≫ diagramRestriction p spaces.{u} k = q
      rw [hl]
      exact Category.comp_id q
    have hkG_tgt : LeftExtensionCylinder.targetIn δ ≫ (k ≫ G) = transposeFamily (q ≫ L₀) := by
      rw [← transposeFamily_twice (LeftExtensionCylinder.targetIn δ ≫ (k ≫ G)),
        ← transposeFamily_twice (transposeFamily (q ≫ L₀))]
      congr 1
      rw [transposeFamily_pre, transposeFamily_pre, transposeFamily_twice, transposeFamily_twice]
      rfl
    let α : LeftExtension δ (transposeFamily q) := LeftExtension.ofCylinder (k ≫ G) hkG_src
    have hα_tgt : α.target = transposeFamily (q ≫ L₀) := by
      rw [LeftExtension.ofCylinder_target, hkG_tgt]
    have hα_cyl : α.toCylinder = k ≫ G := by
      apply (LeftExtensionCylinder.isPushout δ).hom_ext
      · rw [LeftExtension.prismIn_toCylinder, LeftExtension.ofCylinder_edge,
          Equiv.symm_apply_apply, uncurry_curry]
      · rw [LeftExtension.targetIn_toCylinder, LeftExtension.ofCylinder_target]
    have hα_kan : α.IsLeftKan := by
      change IsLeftKanExtensionAlong α.toCylinder
      rw [hα_cyl]
      exact ⟨⟨Q, hQ, p, k, hi.categoricalEquivalence, hk, G, rfl, hG_kan⟩⟩
    have hId_cocart : IsCocartesianFibration (𝟙 B) :=
      (isCocartesianFibration_iff_shared (𝟙 B)).2
        (cocartesianFibrations_of_leftFibrations (𝟙 B) (leftFibrations.id_mem B))
    have hPres : ∀ e, IsCocartesianEdge δ e → IsCocartesianEdge (𝟙 B) (e ≫ δ) := fun e _ ↦
      (isCocartesianEdge_iff_shared (𝟙 B) (e ≫ δ)).2
        (isCocartesianEdge_of_leftFibrations (𝟙 B) (leftFibrations.id_mem B) (e ≫ δ))
    have hFibKan := (α.isLeftKan_iff_strictFibers (w := Category.comp_id δ) hδ hId_cocart hPres).1 hα_kan
    rw [isLimitDiagram_presheaves_iff]
    intro b
    let β := FiberwiseKanMap.restrictExtension (Category.comp_id δ) b α
    have hβ_kan : β.IsLeftKan := hFibKan b
    have hT : IsTerminal (FiberwiseKanMap.Fiber (𝟙 B) b) :=
      stdSimplex.isTerminalObj₀.ofIso (asIso (pullback.snd (𝟙 B) (SSet.const b))).symm
    have hK_filt : HigherToposTheory.IsKappaFiltered (FiberwiseKanMap.Fiber δ b) Cardinal.aleph0.{u} :=
      isKappaFiltered_ulift_op_covForget_fiber J b
    let : (FiberwiseKanMap.Fiber δ b).Quasicategory := hK_filt.1
    have : Mono (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B) := stdSimplex.isTerminalObj₀.mono_from _
    let : FunctorToTypes.Small.{u} (FiberwiseKanMap.Fiber δ b) := fun d ↦ by
      let : Small.{u} (A.obj d) := inferInstance
      exact small_of_injective ((mono_iff_injective ((FiberwiseKanMap.fiberIn δ b).app d)).1
        inferInstance)
    have hFrom : FiberwiseKanMap.fiberMap (Category.comp_id δ) b = hT.from _ := hT.hom_ext _ _
    let transportLeftExt : ∀ {X Y Z : SSet.{u + 1}} [Z.Quasicategory] {g₁ g₂ : X ⟶ Y} {F₀ : X ⟶ Z}
        (hg : g₁ = g₂) (e : LeftExtension g₁ F₀),
        { e' : LeftExtension g₂ F₀ // e'.target = e.target ∧ (e.IsLeftKan → e'.IsLeftKan) } := by
      intro X Y Z _ g₁ g₂ F₀ hg e
      subst hg
      exact ⟨e, rfl, id⟩
    obtain ⟨β', hβ'_tgt_eq, hβ'_kan_imp⟩ := transportLeftExt hFrom β
    have hβ'_kan : β'.IsLeftKan := hβ'_kan_imp hβ_kan
    have hBase : ∀ k₀ : (FiberwiseKanMap.Fiber δ b) _⦋0⦌,
        IsLimitDiagram ((functionSpaceVertexEquiv Kcone spaces.{u}).symm
          ((FiberwiseKanMap.fiberIn δ b ≫ transposeFamily q).app (op ⦋0⦌) k₀)) := by
      intro k₀
      have h1 : (functionSpaceVertexEquiv Kcone spaces.{u}).symm
          ((FiberwiseKanMap.fiberIn δ b ≫ transposeFamily q).app (op ⦋0⦌) k₀) =
          q ≫ evalAtVertex ((FiberwiseKanMap.fiberIn δ b).app (op ⦋0⦌) k₀) spaces.{u} := by
        rw [NatTrans.comp_app, types_comp_apply]
        exact transposeFamily_apply_vertex (A := Kcone) (B := A) (C := spaces.{u}) q _
      rw [h1]
      exact (isLimitDiagram_presheaves_iff q).1 hq _
    let tb : (FiberwiseKanMap.Fiber (𝟙 B) b) _⦋0⦌ :=
      (hT.uniqueUpToIso stdSimplex.isTerminalObj₀).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hRes := isLimitDiagram_target_of_isLeftKan_toTerminal hT hK_filt
      (hasCardinalLT_of_finite K.N Cardinal.aleph0.{u} le_rfl) β' hβ'_kan hBase tb
    have hTgt_eq : β'.target.app (op ⦋0⦌) tb =
        (transposeFamily (q ≫ L₀)).app (op ⦋0⦌) b := by
      rw [hβ'_tgt_eq, FiberwiseKanMap.restrictExtension_target, hα_tgt, NatTrans.comp_app,
        types_comp_apply]
      congr 1
      have hcond := ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := 𝟙 B) (g := SSet.const b)) (op ⦋0⦌)) tb
      simpa using hcond
    change IsLimitDiagram ((functionSpaceVertexEquiv Kcone spaces.{u}).symm
      (β'.target.app (op ⦋0⦌) tb)) at hRes
    rw [hTgt_eq] at hRes
    have hEval : (functionSpaceVertexEquiv Kcone spaces.{u}).symm
        ((transposeFamily (q ≫ L₀)).app (op ⦋0⦌) b) = (q ≫ L₀) ≫ evalAtVertex b spaces.{u} :=
      transposeFamily_apply_vertex (A := Kcone) (B := B) (C := spaces.{u}) (q ≫ L₀) b
    rwa [hEval] at hRes
  exact hL₀_le.of_areHomotopic
    (areHomotopic_of_isQuasicategoryLeftAdjoint hL₀_adj (forgetLeftExtension_isLeftAdjoint J))

/-- **HTT Remark 6.2.2.11.** For any small ∞-category `C` equipped with a Grothendieck topology `J`,
the covering-sieve plus functor `CoveringSievePlus.plus J : presheaves C ⟶ presheaves C` is
left exact. -/
theorem isLeftExact_plus {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    IsLeftExact (CoveringSievePlus.plus J) :=
  (isLeftExact_sourceRestriction J).comp
    ((isLeftExact_projectionRightExtension J).comp (isLeftExact_forgetLeftExtension J))

end

end HigherToposTheory
