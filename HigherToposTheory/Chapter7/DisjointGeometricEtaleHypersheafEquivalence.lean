module

public import HigherToposTheory.Chapter7.DisjointGeometricEtaleRestrictionLocalization
public import HigherToposTheory.Chapter6.LocalModelStructure.ConnectivityComparison
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter6.HypercompleteModelPresentation

/-! Literal restriction of affine étale hypersheaves to the disjoint geometric basis. -/

@[expose] public noncomputable section

open CategoryTheory Limits SSet Opposite HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.LocalEquivalences
open HigherToposTheory.HoyoisFullDHI
open scoped Simplicial
attribute [local instance] HigherToposTheory.kanQuillenModelCategory diagramSimplicialEnrichment

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u
variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction itself is an equivalence on the hypercomplete model of the actual affine étale
site. The comparison factors through the local model using its original injective comparison. -/
theorem hypersheafRestriction_categoricalEquivalence :
    categoricalEquivalences (hypersheafRestriction K) := by
  let J := smallAffineTopology K
  let A := fixedGlobalSectionsSiteData J
  let C := SmallAffineEtale K
  let R := affinePresheafRestriction K
  let X := bifibrantNerve A.I
  let : (bifibrantNerve A.I).Quasicategory :=
    HigherToposTheory.LocalModelStructure.bifibrantNerve_quasicategory C A.I A.hIcof A.hIw
  let : X.Quasicategory := ‹(bifibrantNerve A.I).Quasicategory›
  let θ : X ⟶ presheaves (nerve C) := injectivePresheafComparison C A.I A.hIcof A.hIw
  let E := θ ≫ R
  let iro := bifibrantNerveIso J A.M A.I A.hMcof A.hMw A.hIcof A.hIw
  let D := fullSubcategory X (fullNervePredicate (BifibrantFor A.M) (BifibrantFor A.I))
  let δ : D.toSSet ⟶ X := D.ι
  let : D.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hδ : SimplicialMap.IsFullyFaithful δ := isFullyFaithful_fullSubcategory_ι _
  have hθ := injectivePresheafComparison_categoricalEquivalence C A.I A.hIcof A.hIw
  obtain ⟨ψ, hθψ₀, hψθ₀⟩ := (categoricalEquivalences_iff_exists_inverse θ).1 hθ
  have hψ : categoricalEquivalences ψ :=
    (categoricalEquivalences_iff_exists_inverse ψ).2 ⟨θ, hψθ₀, hθψ₀⟩
  have hadjθ := isQuasicategoryLeftAdjoint_of_areHomotopic_id
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hθψ₀)
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hψθ₀)
  obtain ⟨T, hadjR, hT⟩ := affinePresheafRestriction_isLocalizationFunctor K
  let G := T ≫ ψ
  have hadj : IsQuasicategoryLeftAdjoint E G :=
    isQuasicategoryLeftAdjoint_comp θ R ψ T hadjθ hadjR
  have hG : SimplicialMap.IsFullyFaithful G := hT.comp (categoricalEquivalences.fullyFaithful hψ)
  have hW : localEquivalenceEdges J A.I = invertedArrows E := by
    ext e
    exact (affinePresheafRestriction_inverts_iff K A.I A.hIcof A.hIw e).symm.trans
      (isIso_homMk_iff_nonempty_invStruct _)

  have hd (x : X _⦋0⦌) :
      fullNervePredicate (BifibrantFor A.M) (BifibrantFor A.I) (HomotopyCategory.mk x) ↔
        IsLocal (invertedArrows E) x := by
    rw [← hW]
    exact (fullNervePredicate_bifibrantFor A.M A.I (A.hMcof.trans A.hIcof.symm)
      (HomotopyCategory.mk x)).trans
      (isFibrant_local_iff_isLocal_nerve J A.M A.I A.hMcof A.hMw A.hIcof A.hIw x)
  have hRange : Subcomplex.range G ≤ (fullSubcategory X
      (fullNervePredicate (BifibrantFor A.M) (BifibrantFor A.I))) :=
    range_le_fullSubcategory_of_vertices _ _ fun z ↦
      (hd _).2 (isLocal_invertedArrows_rightAdjoint hadj z)
  let Gd := Subcomplex.lift G hRange
  have hGd : Gd ≫ δ = G := Subcomplex.lift_ι _ _
  have hGdCE : categoricalEquivalences Gd := by
    refine categoricalEquivalences_of_isFullyFaithful ?_ ⟨fun y ↦ ?_⟩
    · exact SimplicialMap.IsFullyFaithful.of_comp (hGd.symm ▸ hG) hδ
    · induction y using HomotopyCategory.rec with
      | mk y =>
        obtain ⟨z, ⟨ez⟩⟩ :=
          (isLocal_invertedArrows_iff_mem_essImage hadj hG y.val).1 ((hd y.val).1 ((mem_fullSubcategory_obj_zero _ _).1 y.2))
        have hz : δ.app (op ⦋0⦌) (Gd.app (op ⦋0⦌) z) = G.app (op ⦋0⦌) z :=
          congrArg (fun a ↦ a.app (op ⦋0⦌) z) hGd
        have ei : HomotopyCategory.mk (δ.app (op ⦋0⦌) (Gd.app (op ⦋0⦌) z)) ≅
            HomotopyCategory.mk (δ.app (op ⦋0⦌) y) :=
          eqToIso (congrArg HomotopyCategory.mk hz) ≪≫ ez.symm
        obtain ⟨h⟩ := hδ.ordinary
        let := h.full
        let := h.faithful
        exact ⟨HomotopyCategory.mk z, ⟨(mapHomotopyCategory δ).preimageIso ei⟩⟩
  obtain ⟨Φ, hΦ, hΦce⟩ := exists_categoricalEquivalence_hypercompletion_localModel_unconditional
    J A.M A.I A.hMcof A.hMw A.hIcof A.hIw
  let Q := Gd ≫ iro.inv ≫ Φ
  have hQ : categoricalEquivalences Q :=
    categoricalEquivalences.comp_mem _ _ hGdCE
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hΦce)
  have hQI : Q ≫ hypersheafRestriction K = G ≫ E := by
    have hIso : iro.hom ≫ δ = bifibrantNerveInclusion J A.M A.I A.hMcof A.hMw A.hIcof A.hIw :=
      bifibrantNerveIso_hom_ι J A.M A.I A.hMcof A.hMw A.hIcof A.hIw
    have hIso' : iro.inv ≫ bifibrantNerveInclusion J A.M A.I A.hMcof A.hMw A.hIcof A.hIw = δ := by
      rw [← hIso, Iso.inv_hom_id_assoc]
    change Q ≫ (hypercompletion (EtaleSheaves K)).ι ≫
      (SiteSheaves.sheavesOnSite (nerveTopology J)).ι ≫ R = G ≫ E
    have hΦ' : Φ ≫ (hypercompletion (EtaleSheaves K)).ι ≫
        (SiteSheaves.sheavesOnSite (nerveTopology J)).ι ≫ R =
        bifibrantNerveInclusion J A.M A.I A.hMcof A.hMw A.hIcof A.hIw ≫ θ ≫ R := by
      simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ R) hΦ
    dsimp only [Q]
    simp only [Category.assoc]
    rw [hΦ']
    change Gd ≫ iro.inv ≫ bifibrantNerveInclusion J A.M A.I A.hMcof A.hMw A.hIcof A.hIw ≫ E =
      G ≫ E
    rw [← Category.assoc iro.inv, hIso', ← Category.assoc Gd, hGd]
  have hcomp : categoricalEquivalences (G ≫ E) :=
    categoricalEquivalences_of_areHomotopic (hadj.areHomotopic_counit hG).symm
      (categoricalEquivalences.of_isIso (𝟙 _))
  exact categoricalEquivalences.of_precomp _ _ hQ (hQI.symm ▸ hcomp)

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
