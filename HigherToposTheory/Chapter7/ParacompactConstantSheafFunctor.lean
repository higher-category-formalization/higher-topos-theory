module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.UniversalArrowLeftAdjoint
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.ParacompactBasisUniversalArrow
public import HigherToposTheory.Chapter7.DirectImageSheaves
public import HigherToposTheory.Chapter7.ConstantRealizationProduct
public import HigherToposTheory.Chapter7.RelativeSheafificationMappingSpace
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.StrictPresheafMappingComparison
public import Mathlib.Topology.Homotopy.Basic

import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import HigherToposTheory.Chapter5.ConsecutiveCocartesianLifts
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter7.BasisSheaves
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SpacesPointClasses
import HigherToposTheory.Chapter7.StrictSheafPresentations
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.BasisSheaves
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import all HigherToposTheory.Chapter7.StrictPresheafMappingComparison
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.Topology.UnitInterval

/-!
# Constant sheaves of spaces on a paracompact space (HTT Theorem 7.1.0.1, first step)

Let `X` be a paracompact Hausdorff space and `Γ : Shv(X; 𝒮) ⟶ 𝒮` the global sections functor
([HTT Theorem 7.1.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=708), April 9, 2017,
printed p. 690, and its proof in §7.1.5). For every Kan complex `K`, the value of any left adjoint
of `Γ` (such as `constantSheafFunctor` of `InverseImageSheaves`) at `K` is equivalent to the sheaf of continuous sections of the trivial bundle
`X × |K| ⟶ X` (`homotopyIso_leftAdjoint_sheafGlobalSections_of_kan`). For a specified adjunction
`adj : L ⊣ Γ` on homotopy categories, `leftAdjointConstantSectionsIso` is the equivalence adjoint
to the constant sections `σ ↦ ((x, t) ↦ (x, |σ|(t)))`, which form a universal arrow
(`isUniversalArrow_constantSectionsSheafEdge`).

The universal arrow `K ⟶ Γ(Sing_X(X × |K|))` is obtained by restricting sheaves on `X` to the
basis of open `F_σ` subsets and applying `exists_basis_universalArrow_of_kan`, which rests on the
mapping-space form of HTT Theorem 7.1.4.3 and the constant-presheaf case of HTT
Proposition 7.1.5.1. Its identification with the constant sections follows windshower's offered
repair on the review of HTT Theorem 7.1.0.1.
-/

public section

open CategoryTheory Convexity EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.PointwiseKanExtension
open HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse rightMappingSpaceMap_comp rightMappingSpacePostcompose
    toKanHomotopyCategory quasicategory_op)
open scoped Simplicial unitInterval SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Restriction `Shv(ULift X; 𝒮) ⟶ Fun(ULift (nerve B).op, 𝒮)` and `constantSheafFunctor` -/

section ConstantSheafLeftAdjoint

private theorem isIso_rightMappingSpaceMap_op_fullSubcategory_ι {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (x y : (fullSubcategory C P : SSet.{u}).op _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (opFunctor.map (fullSubcategory C P).ι) x y) := by
  let F := fullSubcategory C P
  let P' : ObjectProperty C.op.HomotopyCategory :=
    fun z ↦ P (HomotopyCategory.mk (opObjEquiv (HomotopyCategory.objEquiv z)))
  let F' := fullSubcategory C.op P'
  have hMem (n : SimplexCategoryᵒᵖ) (s : (opFunctor.obj F).obj n) :
      opObjEquiv.symm s.val ∈ F'.obj n := by
    rw [mem_fullSubcategory_obj]
    intro v
    have hv := (mem_fullSubcategory_obj P s.val).1 s.property (SimplexCategory.rev.map v)
    change P (HomotopyCategory.mk (opObjEquiv (C.op.map v.op (opObjEquiv.symm s.val))))
    have heq : opObjEquiv (C.op.map v.op (opObjEquiv.symm s.val)) =
        C.map (SimplexCategory.rev.map v).op s.val := rfl
    rw [heq]
    exact hv
  let hom : (opFunctor.obj F : SSet.{u}) ⟶ (F' : SSet.{u}) :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦ ⟨opObjEquiv.symm s.val, hMem n s⟩
      naturality := fun _ _ _ ↦ rfl }
  have hMemInv (n : SimplexCategoryᵒᵖ) (s : (F' : SSet.{u}).obj n) :
      opObjEquiv s.val ∈ F.obj n := by
    rw [mem_fullSubcategory_obj]
    intro v
    have hv := (mem_fullSubcategory_obj P' s.val).1 s.property (SimplexCategory.rev.map v)
    have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map v) = v :=
      SimplexCategory.rev_map_rev_map v
    change P (HomotopyCategory.mk (C.map v.op (opObjEquiv s.val)))
    have heq : C.map v.op (opObjEquiv s.val) =
        opObjEquiv (C.op.map (SimplexCategory.rev.map v).op s.val) := by
      change C.map v.op (opObjEquiv s.val) =
        C.map (SimplexCategory.rev.map (SimplexCategory.rev.map v)).op (opObjEquiv s.val)
      rw [hrev]
      rfl
    rw [heq]
    exact hv
  let inv : (F' : SSet.{u}) ⟶ (opFunctor.obj F : SSet.{u}) :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦ opObjEquiv.symm ⟨opObjEquiv s.val, hMemInv n s⟩
      naturality := fun _ _ _ ↦ rfl }
  let e : (opFunctor.obj F : SSet.{u}) ≅ (F' : SSet.{u}) :=
    { hom := hom, inv := inv, hom_inv_id := rfl, inv_hom_id := rfl }
  have hfac : opFunctor.map F.ι = e.hom ≫ F'.ι := rfl
  rw [hfac, rightMappingSpaceMap_comp]
  have : IsIso e.hom := Iso.isIso_hom e
  have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y) :=
    isIso_rightMappingSpaceMap_of_iso e.hom x y
  have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap F'.ι
      (e.hom.app (Opposite.op ⦋0⦌) x) (e.hom.app (Opposite.op ⦋0⦌) y)) :=
    isIso_rightMappingSpaceMap_fullSubcategory_ι P' _ _
  infer_instance

private theorem isIso_rightMappingSpaceMap_op_of_trivialKanFibration {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (p : A ⟶ B) (hp : trivialKanFibrations p)
    (x y : A.op _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map p) x y)) := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  have hp_triv_op : trivialKanFibrations (opFunctor.map p) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp ⊢
    intro K L i hi
    let : Mono i := hi
    have hiOp : monomorphisms SSet.{u} (SSet.opFunctor.map i) :=
      inferInstanceAs (Mono (SSet.opEquivalence.{u}.functor.map i))
    have h1 : HasLiftingProperty (SSet.opFunctor.map i) p := hp _ hiOp
    have h2 : HasLiftingProperty (SSet.opFunctor.map (SSet.opFunctor.map i))
        (SSet.opFunctor.map p) :=
      (SSet.opEquivalence.{u}.functor.hasLiftingProperty_iff_of_isEquivalence
        (SSet.opFunctor.map i) p).2 h1
    let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map i)) ≅ Arrow.mk i :=
      Arrow.isoMk (SSet.opEquivalence.{u}.counitIso.app K)
        (SSet.opEquivalence.{u}.counitIso.app L)
        (SSet.opEquivalence.{u}.counitIso.hom.naturality i).symm
    exact (HasLiftingProperty.iff_of_arrow_iso_left e (SSet.opFunctor.map p)).1 h2
  have hce : categoricalEquivalences (opFunctor.map p) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms,
      ← categoricalFibrations_inf_categoricalEquivalences] at hp_triv_op
    exact hp_triv_op.2
  have hInv : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map p) x y) :=
    ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      (opFunctor.map p)).1 hce).2 x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      ((opFunctor.map p).app (Opposite.op ⦋0⦌) x)
      ((opFunctor.map p).app (Opposite.op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hInv

/-- A sheaf on `ULift X` restricts to a basis sheaf on `liftedParacompactOpens X`. -/
private theorem isBasisSheaf_of_isSheaf_paracompact {X : TopCat.{u}}
    {F : nerve (Opens (ULift.{u + 1} X))ᵒᵖ ⟶ spaces.{u}} (hF : IsSheaf F) :
    IsBasisSheaf (liftedParacompactOpens X)
      (basisInclusion (liftedParacompactOpens X) ≫ F) := by
  intro U S hSlow hSle hScov
  let B' := liftedParacompactOpens X
  have hinf : ∀ V ∈ B', ∀ W ∈ B', V ⊓ W ∈ B' := by
    intro V hV W hW
    change ((Homeomorph.ulift.opensCongr (V ⊓ W) : Opens X) : Set X) ∈ paracompactOpenBasis X
    rw [map_inf]
    exact inter_mem_paracompactOpenBasis hV hW
  let Sopen : Set (Opens (ULift.{u + 1} X)) := {W | ∃ V ∈ S, W ≤ V.1}
  have hSopen : IsCoveringSieve U.1 Sopen := by
    refine ⟨fun W₁ W₂ hle ⟨V, hVS, hW⟩ ↦ ⟨V, hVS, hle.trans hW⟩,
      fun W ⟨V, hVS, hW⟩ ↦ hW.trans (hSle V hVS), fun x hx ↦ ?_⟩
    obtain ⟨V, hVS, hxV⟩ := Set.mem_iUnion₂.1 (hScov hx)
    exact Set.mem_iUnion₂.2 ⟨V.1, ⟨V, hVS, le_rfl⟩, hxV⟩
  have hLim_open : IsLimitDiagram (posetCone (· ∈ Sopen) U.1 ≫ F) := hF U.1 Sopen hSopen
  let SB : Set (Opens (ULift.{u + 1} X)) := {W | ∃ hW : W ∈ B', (⟨W, hW⟩ : B') ∈ S}
  have hLim_SB : IsLimitDiagram (posetCone (· ∈ SB) U.1 ≫ F) := by
    refine (isLimitDiagram_posetCone_iff_of_subset F (Q₁ := (· ∈ Sopen)) (Q₀ := (· ∈ SB))
      (fun W _ ⟨hW, hWS⟩ ↦ ⟨⟨W, hW⟩, hWS, le_rfl⟩)
      fun W _ ⟨V, hVS, hWV⟩ ↦ ⟨⟨V.1, hSle V hVS, ⟨V.2, hVS⟩, hWV⟩, .inr fun W₁ h₁ W₂ h₂ ↦ ?_⟩).2
      hLim_open
    obtain ⟨hW₁B, hW₁S⟩ := h₁.2.1
    obtain ⟨hW₂B, hW₂S⟩ := h₂.2.1
    have hinfB : W₁ ⊓ W₂ ∈ B' := hinf W₁ hW₁B W₂ hW₂B
    have hinfS : (⟨W₁ ⊓ W₂, hinfB⟩ : B') ∈ S :=
      hSlow (show (⟨W₁ ⊓ W₂, hinfB⟩ : B') ≤ ⟨W₁, hW₁B⟩ from Subtype.mk_le_mk.2 inf_le_left) hW₁S
    exact ⟨W₁ ⊓ W₂, ⟨inf_le_left.trans h₁.1, ⟨hinfB, hinfS⟩, le_inf h₁.2.2 h₂.2.2⟩,
      inf_le_left, inf_le_right⟩
  let eSub : nerve (posetSubBelow (· ∈ S) U)ᵒᵖ ≅ nerve (posetSubBelow (· ∈ SB) U.1)ᵒᵖ :=
    { hom := nerveMap
        { obj := fun w ↦ op ⟨w.unop.1.1, w.unop.2.1, w.unop.1.2, w.unop.2.2⟩
          map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
      inv := nerveMap
        { obj := fun w ↦ op ⟨⟨w.unop.1, w.unop.2.2.1⟩, w.unop.2.1, w.unop.2.2.2⟩
          map := fun f ↦ (homOfLE (leOfHom f.unop)).op }
      hom_inv_id := by
        apply nerve_thin_hom_ext; intro _
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply nerve_thin_hom_ext; intro _
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
  have hConeEq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eSub.hom) ≫
        posetCone (· ∈ SB) U.1 =
      posetCone (· ∈ S) U ≫ basisInclusion B' := by
    apply nerve_join_hom_ext
    · intro _
      rw [← Category.assoc, joinInl_map, Category.id_comp, posetCone_inl, ← Category.assoc,
        posetCone_inl, SSet.const_comp]; rfl
    · intro _
      rw [← Category.assoc, joinInr_map, Category.assoc, posetCone_inr, ← Category.assoc,
        posetCone_inr]; rfl
  have hConeF : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ eSub.hom) ≫
        (posetCone (· ∈ SB) U.1 ≫ F) =
      posetCone (· ∈ S) U ≫ (basisInclusion B' ≫ F) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hConeEq).trans (Category.assoc _ _ _))
  have h := (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (SSet.opFunctor.mapIso eSub).hom) (posetCone (· ∈ SB) U.1 ≫ F)).1 hLim_SB
  rw [hConeF] at h
  exact h

/-- Universal arrow for `Γ : Shv(ULift X; 𝒮) ⟶ 𝒮` at any Kan complex `K`. -/
private theorem exists_sheafGlobalSections_universalArrow {X : TopCat.{u}}
    [T2Space X] [ParacompactSpace X] (K : KanCat.{u}) :
    let Γ := sheafGlobalSections (ULift.{u + 1} X) spaces.{u}
    let pK := trivialRealizationOver X K.obj
    ∃ u : Edge (spaces.ofKan K) (Γ.app (op ⦋0⦌) (relativeSingularSheaf pK)),
      u.edge = (constantSectionsEdge X K).edge ∧
      IsUniversalArrow Γ (spaces.ofKan K) (relativeSingularSheaf pK) u := by
  intro Γ pK
  let B := paracompactOpens X
  let B' := liftedParacompactOpens X
  let N := nerve (Opens (ULift.{u + 1} X))ᵒᵖ
  let P := posetObjProp (fun V : Opens (ULift.{u + 1} X) ↦ V ∈ B')
  let S := (SSet.uliftFunctor.{u + 1, u}).obj (nerve B).op
  let RK := relativeSingularBasisPresheaf B pK
  let vRK := functionSpaceVertexEquiv S spaces.{u}
    ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve RK (relativeSingularBasisPresheaf_kan pK))
  let evTop := evalAtVertex (posetOpTopVertex B) spaces.{u}
  let : ((ihom N).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom S).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : ((ihom S).obj spaces.{u}).op.Quasicategory := quasicategory_op
  let : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).op.Quasicategory :=
    quasicategory_op
  let eS : S ≅ (fullSubcategory N P : SSet.{u + 1}) :=
    (uliftNerveOpPosetIso B) ≪≫
      (nerveOpLiftIso (liftedParacompactOpensIso X)).symm ≪≫
      posetFullIso (fun V : Opens (ULift.{u + 1} X) ↦ V ∈ B')
  let jB : S ⟶ N := eS.hom ≫ (fullSubcategory N P).ι
  have hjB : jB = (uliftNerveOpPosetIso B).hom ≫
      (nerveOpLiftIso (liftedParacompactOpensIso X)).inv ≫ basisInclusion B' := by
    dsimp only [jB, eS]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [posetFullIso_hom_ι]
  let resB : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      (ihom S).obj spaces.{u} :=
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫ (pre jB).app spaces.{u}
  -- Check `resB ≫ evTop = Γ`.
  have hTopV : jB.app (Opposite.op ⦋0⦌) (posetOpTopVertex B) =
      posetOpVertex (⊤ : Opens (ULift.{u + 1} X)) := by
    rw [hjB]
    change (basisInclusion B').app (Opposite.op ⦋0⦌)
      ((nerveOpLiftIso (liftedParacompactOpensIso X)).inv.app (Opposite.op ⦋0⦌)
        ((uliftNerveOpPosetIso B).hom.app (Opposite.op ⦋0⦌) (posetOpTopVertex B))) = _
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi
    apply congrArg Opposite.op
    ext x
    exact iff_of_true trivial trivial
  have hResEv : resB ≫ evTop = Γ := by
    dsimp only [resB, evTop, Γ, sheafGlobalSections, sheafEvaluation]
    rw [Category.assoc, evalAtVertex_pre, hTopV]
  -- Check `resB` sends `relativeSingularSheaf pK` to `vRK`.
  have hResRK : resB.app (Opposite.op ⦋0⦌) (relativeSingularSheaf pK) = vRK := by
    change ((pre jB).app spaces.{u}).app (Opposite.op ⦋0⦌) (relativeSingularSheaf pK).val = vRK
    have hdiag : (functionSpaceVertexEquiv N spaces.{u}) (sheafDiagram (relativeSingularSheaf pK)) =
        (relativeSingularSheaf pK).val := Equiv.apply_symm_apply _ _
    rw [← hdiag, functionSpaceVertexEquiv_pre, hjB, Category.assoc, Category.assoc]
    change functionSpaceVertexEquiv S spaces.{u}
        ((uliftNerveOpPosetIso B).hom ≫
          (nerveOpLiftIso (liftedParacompactOpensIso X)).inv ≫
          (basisInclusion B' ≫ sheafDiagram (relativeSingularSheaf pK))) = vRK
    dsimp only [relativeSingularSheaf]
    rw [basisInclusion_comp_sheafDiagram_sheafOfBasis]
    dsimp only [relativeSingularBasisDiagram, strictPresheafDiagram]
    rw [Iso.inv_hom_id_assoc]
  -- Check `resB` induces isomorphisms on opposite right mapping spaces in `toKanHomotopyCategory`.
  have hinf : ∀ V ∈ B', ∀ W ∈ B', V ⊓ W ∈ B' := by
    intro V hV W hW
    change ((Homeomorph.ulift.opensCongr (V ⊓ W) : Opens X) : Set X) ∈ paracompactOpenBasis X
    rw [map_inf]
    exact inter_mem_paracompactOpenBasis hV hW
  have hle : sheavesOfSpace (ULift.{u + 1} X) spaces.{u} ≤ pointwiseRightExtensions N P spaces.{u} := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    exact fun v ↦ IsSheaf.isPointwiseRightKanExtension_basis (isBasis_liftedParacompactOpens X) hinf (hx v)
  have hResFac : resB = Subcomplex.homOfLE hle ≫ pointwiseRightRestriction N P spaces.{u} ≫
      (commaLimitDiagrams N P spaces.{u}).ι ≫ (pre eS.hom).app spaces.{u} := by
    dsimp only [resB, jB]
    rw [MonoidalClosed.pre_map, NatTrans.comp_app, pointwiseRightRestriction_ι_assoc,
      Subcomplex.homOfLE_ι_assoc]
  have hResFF (G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map resB)
          (opObjEquiv.symm G) (opObjEquiv.symm (relativeSingularSheaf pK)))) := by
    rw [hResFac, opFunctor.map_comp, opFunctor.map_comp, opFunctor.map_comp,
      rightMappingSpaceMap_comp, rightMappingSpaceMap_comp, rightMappingSpaceMap_comp,
      toKanHomotopyCategory.map_comp, toKanHomotopyCategory.map_comp, toKanHomotopyCategory.map_comp]
    have h1 : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map (Subcomplex.homOfLE hle))
        (opObjEquiv.symm G) (opObjEquiv.symm (relativeSingularSheaf pK))) := by
      have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (opFunctor.map (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι)
          (opObjEquiv.symm G) (opObjEquiv.symm (relativeSingularSheaf pK))) :=
        isIso_rightMappingSpaceMap_op_fullSubcategory_ι _ _ _
      have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (opFunctor.map (pointwiseRightExtensions N P spaces.{u}).ι)
          ((opFunctor.map (Subcomplex.homOfLE hle)).app (Opposite.op ⦋0⦌) (opObjEquiv.symm G))
          ((opFunctor.map (Subcomplex.homOfLE hle)).app (Opposite.op ⦋0⦌)
            (opObjEquiv.symm (relativeSingularSheaf pK)))) :=
        isIso_rightMappingSpaceMap_op_fullSubcategory_ι _ _ _
      have hcomp : LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (opFunctor.map (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι)
          (opObjEquiv.symm G) (opObjEquiv.symm (relativeSingularSheaf pK)) =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (opFunctor.map (Subcomplex.homOfLE hle))
          (opObjEquiv.symm G) (opObjEquiv.symm (relativeSingularSheaf pK)) ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (opFunctor.map (pointwiseRightExtensions N P spaces.{u}).ι)
          ((opFunctor.map (Subcomplex.homOfLE hle)).app (Opposite.op ⦋0⦌) (opObjEquiv.symm G))
          ((opFunctor.map (Subcomplex.homOfLE hle)).app (Opposite.op ⦋0⦌)
            (opObjEquiv.symm (relativeSingularSheaf pK))) := by
        rw [← rightMappingSpaceMap_comp]
        rfl
      have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (opFunctor.map (Subcomplex.homOfLE hle))
          (opObjEquiv.symm G) (opObjEquiv.symm (relativeSingularSheaf pK)) ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap
          (opFunctor.map (pointwiseRightExtensions N P spaces.{u}).ι) _ _) := by
        rw [← hcomp]; infer_instance
      exact IsIso.of_isIso_comp_right _ (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map (pointwiseRightExtensions N P spaces.{u}).ι) _ _)
    have h4 : IsIso (opFunctor.map ((pre eS.hom).app spaces.{u})) := by
      let isoPre : (ihom (fullSubcategory N P : SSet.{u + 1})).obj spaces.{u} ≅
          (ihom S).obj spaces.{u} :=
        { hom := (pre eS.hom).app spaces.{u}
          inv := (pre eS.inv).app spaces.{u}
          hom_inv_id := by
            rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
              MonoidalClosed.pre_id, NatTrans.id_app]
          inv_hom_id := by
            rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
              MonoidalClosed.pre_id, NatTrans.id_app] }
      exact (opFunctor.mapIso isoPre).isIso_hom
    refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_))
    · exact isIso_rightMappingSpaceMap_op_of_trivialKanFibration
        (pointwiseRightRestriction N P spaces.{u})
        (trivialKanFibrations_pointwiseRightRestriction N P spaces.{u}) _ _
    · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
      exact isIso_rightMappingSpaceMap_op_fullSubcategory_ι _ _ _
    · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
      exact isIso_rightMappingSpaceMap_of_iso _ _ _
  -- Obtain the basis-level universal arrow `u0 : K ⟶ evTop vRK`.
  obtain ⟨u0, hu0e, hu0⟩ := exists_basis_universalArrow_of_kan (X := X) K
  have hEvRK : evTop.app (Opposite.op ⦋0⦌) vRK = Γ.app (Opposite.op ⦋0⦌) (relativeSingularSheaf pK) := by
    rw [← hResRK, ← hResEv]; rfl
  let u : Edge (spaces.ofKan K) (Γ.app (Opposite.op ⦋0⦌) (relativeSingularSheaf pK)) :=
    Edge.mk u0.edge u0.src_eq (u0.tgt_eq.trans hEvRK)
  refine ⟨u, hu0e, fun G ↦ ?_⟩
  -- Rectify `basisInclusion B' ≫ sheafDiagram G` to a strict Kan basis sheaf `G_strict`.
  let G_B : nerve B'ᵒᵖ ⟶ spaces.{u} := basisInclusion B' ≫ sheafDiagram G
  have hGB_basis : IsBasisSheaf B' G_B := isBasisSheaf_of_isSheaf_paracompact (isSheaf_sheafDiagram G)
  obtain ⟨Gs, hGs, hHomot⟩ := exists_strictPresheafDiagram_areHomotopic
    (liftedParacompactOpensIso X) G_B
  have hGs_basis : IsBasisSheaf B' (strictPresheafDiagram (liftedParacompactOpensIso X) Gs hGs) := by
    intro U T hTlow hTle hTcov
    exact (isLimitDiagram_iff_of_areHomotopic (hHomot.comp_left _)).1 (hGB_basis U T hTlow hTle hTcov)
  have hResG_diag : (functionSpaceVertexEquiv S spaces.{u}).symm (resB.app (Opposite.op ⦋0⦌) G) =
      (uliftNerveOpPosetIso B).hom ≫ (nerveOpLiftIso (liftedParacompactOpensIso X)).inv ≫ G_B := by
    apply (functionSpaceVertexEquiv S spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    change ((pre jB).app spaces.{u}).app (Opposite.op ⦋0⦌) G.val = _
    have hdiag : functionSpaceVertexEquiv N spaces.{u} (sheafDiagram G) = G.val :=
      Equiv.apply_symm_apply _ _
    rw [← hdiag, functionSpaceVertexEquiv_pre, hjB, Category.assoc, Category.assoc]
  let vGs := functionSpaceVertexEquiv S spaces.{u}
    ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve Gs hGs)
  have hHomotS : AreHomotopic
      ((functionSpaceVertexEquiv S spaces.{u}).symm (resB.app (Opposite.op ⦋0⦌) G))
      ((uliftNerveOpPosetIso B).hom ≫ strictKanDiagramNerve Gs hGs) := by
    rw [hResG_diag]
    have h1 := hHomot.comp_left ((uliftNerveOpPosetIso B).hom ≫
      (nerveOpLiftIso (liftedParacompactOpensIso X)).inv)
    dsimp only [strictPresheafDiagram] at h1
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h1
    exact h1
  have hIsoG : Nonempty (HomotopyCategory.mk (resB.app (Opposite.op ⦋0⦌) G) ≅ HomotopyCategory.mk vGs) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply] at hHomotS
    exact hHomotS
  have hEvIso : IsIso (toKanHomotopyCategory.map
      (UniversalMappingMap evTop (spaces.ofKan K) vRK (resB.app (Opposite.op ⦋0⦌) G) u0)) :=
    (isIso_universalMappingMap_iff_of_iso evTop (spaces.ofKan K) vRK u0 hIsoG).2
      (hu0 Gs hGs hGs_basis)
  -- Compose with `rightMappingSpaceMap (opFunctor.map resB)`.
  have hGen : ∀ (g : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u})
      (_ : resB ≫ evTop = g) (y : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (uy : Edge (spaces.ofKan K) (g.app (Opposite.op ⦋0⦌) y))
      (uy' : Edge (spaces.ofKan K) (evTop.app (Opposite.op ⦋0⦌) (resB.app (Opposite.op ⦋0⦌) y)))
      (_ : uy'.edge = uy.edge),
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map resB)
          (opObjEquiv.symm G) (opObjEquiv.symm y))) →
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap evTop (spaces.ofKan K)
        (resB.app (Opposite.op ⦋0⦌) y) (resB.app (Opposite.op ⦋0⦌) G) uy')) →
      IsIso (toKanHomotopyCategory.map (UniversalMappingMap g (spaces.ofKan K) y G uy)) := by
    rintro g rfl y uy uy' huy h1 h2
    obtain rfl : uy' = uy := Edge.ext huy
    have e : UniversalMappingMap (resB ≫ evTop) (spaces.ofKan K) y G uy' =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map resB)
          (opObjEquiv.symm G) (opObjEquiv.symm y) ≫
        UniversalMappingMap evTop (spaces.ofKan K) (resB.app (Opposite.op ⦋0⦌) y)
          (resB.app (Opposite.op ⦋0⦌) G) uy' := by
      dsimp only [UniversalMappingMap]
      rw [← Category.assoc]
      congr 1
      exact rightMappingSpaceMap_comp (opFunctor.map resB) (opFunctor.map evTop) _ _
    rw [e, Functor.map_comp]
    exact IsIso.comp_isIso' h1 h2
  have htr : ∀ {a b : ((ihom S).obj spaces.{u}) _⦋0⦌} (hab : a = b)
      (ua : Edge (spaces.ofKan K) (evTop.app (Opposite.op ⦋0⦌) a))
      (ub : Edge (spaces.ofKan K) (evTop.app (Opposite.op ⦋0⦌) b)) (_ : ua.edge = ub.edge),
      IsIso (toKanHomotopyCategory.map
        (UniversalMappingMap evTop (spaces.ofKan K) a (resB.app (Opposite.op ⦋0⦌) G) ua)) →
      IsIso (toKanHomotopyCategory.map
        (UniversalMappingMap evTop (spaces.ofKan K) b (resB.app (Opposite.op ⦋0⦌) G) ub)) := by
    rintro a _ rfl ua ub h hI
    obtain rfl := Edge.ext h
    exact hI
  let u' : Edge (spaces.ofKan K)
      (evTop.app (Opposite.op ⦋0⦌) (resB.app (Opposite.op ⦋0⦌) (relativeSingularSheaf pK))) :=
    Edge.mk u0.edge u0.src_eq (u0.tgt_eq.trans (by rw [hResRK]))
  exact hGen Γ hResEv (relativeSingularSheaf pK) u u' rfl (hResFF G)
    (htr hResRK.symm u0 u' rfl hEvIso)

/-- The edge `K ⟶ Γ(Sing_X(X × |K|))` of `spaces` given by the constant sections
`σ ↦ ((x, t) ↦ (x, |σ|(t)))` (`constantSectionsEdge`), with its target written as the global
sections of the sheaf `relativeSingularSheaf (trivialRealizationOver X K)`. -/
@[expose] def constantSectionsSheafEdge (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] (K : KanCat.{u}) :
    Edge (spaces.ofKan K) ((sheafGlobalSections (ULift.{u + 1} X) spaces.{u}).app (op ⦋0⦌)
      (relativeSingularSheaf (trivialRealizationOver X K.obj))) :=
  Edge.mk (constantSectionsEdge X K).edge (constantSectionsEdge X K).src_eq (by
    obtain ⟨u, hue, -⟩ := exists_sheafGlobalSections_universalArrow (X := X) K
    rw [← hue]
    exact u.tgt_eq)

/-- `constantSectionsSheafEdge X K` has the simplex of `constantSectionsEdge X K`. -/
theorem constantSectionsSheafEdge_edge (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    (K : KanCat.{u}) : (constantSectionsSheafEdge X K).edge = (constantSectionsEdge X K).edge :=
  rfl

/-- **The constant sections form a universal arrow.** For a paracompact Hausdorff space `X` and a
Kan complex `K`, the edge `K ⟶ Γ(Sing_X(X × |K|))` of constant sections is a universal arrow for
the global sections functor `Γ : Shv(X; 𝒮) ⟶ 𝒮`. -/
theorem isUniversalArrow_constantSectionsSheafEdge (X : TopCat.{u}) [T2Space X]
    [ParacompactSpace X] (K : KanCat.{u}) :
    IsUniversalArrow (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) (spaces.ofKan K)
      (relativeSingularSheaf (trivialRealizationOver X K.obj)) (constantSectionsSheafEdge X K) := by
  obtain ⟨u, hue, hu⟩ := exists_sheafGlobalSections_universalArrow (X := X) K
  obtain rfl : u = constantSectionsSheafEdge X K := Edge.ext hue
  exact hu

/-- For a specified adjunction `adj : L ⊣ Γ` on homotopy categories, the morphism
`L(K) ⟶ Sing_X(X × |K|)` in `ho(Shv(X; 𝒮))` which corresponds under `adj` to the constant sections
`K ⟶ Γ(Sing_X(X × |K|))`. -/
@[expose] def leftAdjointConstantSectionsHom (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {L : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory L ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}))
    (K : KanCat.{u}) :
    HomotopyCategory.mk (L.app (op ⦋0⦌) (spaces.ofKan K)) ⟶
      HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K.obj)) :=
  (adj.homEquiv (HomotopyCategory.mk (spaces.ofKan K))
    (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K.obj)))).symm
    (HomotopyCategory.homMk (constantSectionsSheafEdge (TopCat.of X) K))

/-- `leftAdjointConstantSectionsHom X adj K` is an isomorphism in `ho(Shv(X; 𝒮))`. -/
theorem isIso_leftAdjointConstantSectionsHom (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {L : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory L ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}))
    (K : KanCat.{u}) : IsIso (leftAdjointConstantSectionsHom X adj K) :=
  isIso_homEquiv_symm_of_bijective adj _ (bijective_homMk_comp_map_of_universalArrow _ _
    (isUniversalArrow_constantSectionsSheafEdge (TopCat.of X) K))

/-- The equivalence `L(K) ≅ Sing_X(X × |K|)` in `ho(Shv(X; 𝒮))` adjoint, under the specified
adjunction `adj : L ⊣ Γ`, to the constant sections `K ⟶ Γ(Sing_X(X × |K|))`. -/
@[expose] def leftAdjointConstantSectionsIso (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {L : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory L ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}))
    (K : KanCat.{u}) :
    HomotopyCategory.mk (L.app (op ⦋0⦌) (spaces.ofKan K)) ≅
      HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K.obj)) :=
  haveI := isIso_leftAdjointConstantSectionsHom X adj K
  asIso (leftAdjointConstantSectionsHom X adj K)

/-- **Characterization of `leftAdjointConstantSectionsIso`.** Under `adj`, it corresponds to the
constant sections `K ⟶ Γ(Sing_X(X × |K|))`; this determines it, since `adj.homEquiv` is a
bijection. -/
theorem leftAdjointConstantSectionsIso_spec (X : Type u) [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X]
    {L : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory L ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}))
    (K : KanCat.{u}) :
    adj.homEquiv (HomotopyCategory.mk (spaces.ofKan K))
        (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K.obj)))
        (leftAdjointConstantSectionsIso X adj K).hom =
      HomotopyCategory.homMk (constantSectionsSheafEdge (TopCat.of X) K) :=
  Equiv.apply_symm_apply _ _

/-- For ANY left adjoint `L ⊣ Γ` on a paracompact Hausdorff space `X` and any Kan complex `K`,
`L(K)` is equivalent in `Shv(X; 𝒮)` to the sheaf `relativeSingularSheaf (trivialRealizationOver X K)`
of continuous sections of `X × |K| ⟶ X`. -/
theorem homotopyIso_leftAdjoint_sheafGlobalSections_of_kan (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {L : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}))
    (K : KanCat.{u}) :
    Nonempty (HomotopyCategory.mk (L.app (op ⦋0⦌) (spaces.ofKan K)) ≅
      HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K.obj))) := by
  obtain ⟨u, -, hu⟩ := exists_sheafGlobalSections_universalArrow (X := TopCat.of X) K
  exact homotopyIso_leftAdjoint_of_universalArrow hL u hu

end ConstantSheafLeftAdjoint

end

end HigherToposTheory
