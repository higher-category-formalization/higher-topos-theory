module

public import HigherToposTheory.Chapter3.MarkedPushoutFibrantDescentExact
public import HigherToposTheory.Chapter3.MarkedBergnerPushoutCofibrantSpan
public import HigherToposTheory.Chapter3.MarkedBergnerLocalizedRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public import HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan
public import HigherToposTheory.Chapter3.MarkedLocalizedCofibrantSpanTransport
import all HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan
import all HigherToposTheory.Chapter3.MarkedBergnerLocalizedRestriction
import all HigherToposTheory.Chapter3.MarkedModelRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedLocalizedPushoutOverlap
import all HigherToposTheory.Chapter3.MarkedLocalizedCofibrantSpanTransport

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable [ModelCategory MarkedSSet.{u}] [ModelCategory SmallSimplicialCategory.{u}]
  [IsLocallyPresentable.{u} MarkedSSet.{u}] [absoluteCartesianEquivalences.{u}.IsStableUnderRetracts]
  (M : ∀ B : SmallSimplicialCategory.{u}, ModelCategory (Dg B))

/-- A fibrant global object in the original marked localization, with local
isomorphisms whose restriction realizes the prescribed overlap isomorphism. -/
private theorem exists_markedFibrantPushoutDesc_one_cofibration_realizing_iso
    (hLP : IsLeftProper SmallSimplicialCategory.{u})
    (hSC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    (hSW : weakEquivalences SmallSimplicialCategory.{u} = bergnerWeakEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hC : ∀ B : SmallSimplicialCategory.{u}, letI := M B; HomotopicalAlgebra.cofibrations (Dg B) = projectiveCofibrations B)
    (hF : ∀ B : SmallSimplicialCategory.{u}, letI := M B; fibrations (Dg B) = projectiveFibrations B)
    (hW : ∀ B : SmallSimplicialCategory.{u}, letI := M B; weakEquivalences (Dg B) = projectiveWeakEquivalences B)
    (hT : ∀ B : SmallSimplicialCategory.{u}, letI := M B; trivialFibrations (Dg B) = projectiveTrivialFibrations B)
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I] (hI : I.rlp = MarkedSSet.cofibrations.rlp)
    {A B C P : SmallSimplicialCategory.{u}} {i : A ⟶ B} {j : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P}
    (s : IsPushout i j l r) (hi : weakSaturation.{u} bergnerGenerators i)
    (F : Dg B) (G : Dg C) :
    letI (X : SmallSimplicialCategory.{u}) : ModelCategory (Dg X) := M X
    IsFibrant F → IsFibrant G →
    ∀ e : (weakEquivalences (Dg A)).Q.obj ((restrict i).obj F) ≅
      (weakEquivalences (Dg A)).Q.obj ((restrict j).obj G),
    ∃ (H : Dg P) (eB : (weakEquivalences (Dg B)).Q.obj ((restrict l).obj H) ≅ (weakEquivalences (Dg B)).Q.obj F)
      (eC : (weakEquivalences (Dg C)).Q.obj ((restrict r).obj H) ≅ (weakEquivalences (Dg C)).Q.obj G),
      IsFibrant H ∧
        markedLocalizedRestrictMap i (hW A) (hW B) eB.hom ≫ e.hom =
        localizedOverlap s H ≫ markedLocalizedRestrictMap j (hW A) (hW C) eC.hom := by
  let (X : SmallSimplicialCategory.{u}) : ModelCategory (Dg X) := M X
  intro hF₀ hG₀ e
  obtain ⟨C', j₁, j₂, l', r', t, hj₁, hj₂, ht, s', hj, hl, hr⟩ :=
    exists_cellularSpan_of_pushout hLP hSC hSW s hi
  let X := pushout i j₁
  let G' := (restrict j₂).obj G
  let : IsFibrant F := hF₀
  let : IsFibrant G := hG₀
  let : IsFibrant G' := isFibrant_restrict_of_originalClasses j₂ hMF (hF C') (hF C) G
  let : IsFibrant ((restrict i).obj F) := isFibrant_restrict_of_originalClasses i hMF (hF A) (hF B) F
  let : IsFibrant ((restrict j₁).obj G') :=
    isFibrant_restrict_of_originalClasses j₁ hMF (hF A) (hF C') G'
  let QA := (weakEquivalences (Dg A)).Q
  have hG : (restrict j₁).obj G' = (restrict j).obj G :=
    (restrict_obj_comp_eq j₁ j₂ G).trans (congrArg (fun k ↦ (restrict k).obj G) hj)
  let e' := e ≪≫ QA.mapIso (eqToIso hG.symm)
  obtain ⟨K, f, g, hK, hf, hg, hExact⟩ := exists_markedFibrantPushoutDesc_realizing_iso s' hi hj₁ hMF
    (hF X) (hT A) (hT B) (hT C') (hF B) (hF C') F G' e'
  obtain ⟨H, hH, ⟨eH⟩⟩ := exists_fibrantLift_of_bergnerWeakEquivalence t
    (hC X) (hC P) (hF X) (hF P) (hW X) (hW P) I hI ht K
  let QB := (weakEquivalences (Dg B)).Q
  let QC := (weakEquivalences (Dg C)).Q
  let QC' := (weakEquivalences (Dg C')).Q
  have hLeft : (restrict l').obj ((restrict t).obj H) = (restrict l).obj H :=
    (restrict_obj_comp_eq l' t H).trans (congrArg (fun k ↦ (restrict k).obj H) hl)
  have hRight : (restrict r').obj ((restrict t).obj H) = (restrict j₂).obj ((restrict r).obj H) :=
    (restrict_obj_comp_eq r' t H).trans ((congrArg (fun k ↦ (restrict k).obj H) hr).trans
      (restrict_obj_comp_eq j₂ r H).symm)
  let eB := QB.mapIso (eqToIso hLeft.symm) ≪≫ markedLocalizedRestrictIso l' (hW B) (hW X) eH ≪≫
    localIso_of_projectiveTrivialFibration (hT B) f hf
  let eC' := QC'.mapIso (eqToIso hRight.symm) ≪≫ markedLocalizedRestrictIso r' (hW C') (hW X) eH ≪≫
    localIso_of_projectiveTrivialFibration (hT C') g hg
  let R := markedModelRestriction j₂ (hW C') (hW C)
  let Rf := markedModelRestriction_fac j₂ (hW C') (hW C)
  let : R.IsEquivalence := markedModelRestriction_isEquivalence_of_bergnerWeakEquivalence j₂
    (hW C') (hW C) (hC C') (hC C) (hF C') (hF C) I hI hj₂
  let eC : QC.obj ((restrict r).obj H) ≅ QC.obj G :=
    R.preimageIso (Rf.app ((restrict r).obj H) ≪≫ eC' ≪≫ (Rf.app G).symm)
  refine ⟨H, eB, eC, hH, ?_⟩
  have hcomp : QA.map ((restrict i).map f) ≫ e.hom ≫
      QA.map (eqToHom (localCompositeTransport hj G).symm) =
        localizedOverlap s' K ≫ QA.map ((restrict j₁).map g) := by
    change QA.map ((restrict i).map f) ≫ e.hom ≫ QA.map (eqToHom hG.symm) = _
    exact hExact
  have hc : markedLocalizedRestrictMap j₂ (hW C') (hW C) eC.hom = eC'.hom := by
    have h : R.map eC.hom = (Rf.app ((restrict r).obj H) ≪≫ eC' ≪≫ (Rf.app G).symm).hom :=
      R.map_preimage _
    change Rf.inv.app ((restrict r).obj H) ≫ R.map eC.hom ≫ Rf.hom.app G = eC'.hom
    rw [h]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.app_inv, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hc' : markedLocalizedRestrictMap j₂ (hW C') (hW C) eC.hom =
      QC'.map (eqToHom (localRightTransport hr H).symm) ≫
        markedLocalizedRestrictMap r' (hW C') (hW X) eH.hom ≫ QC'.map g := by
    rw [hc]
    change eC'.hom = _
    have h : (markedLocalizedRestrictIso r' (hW C') (hW X) eH).hom =
        markedLocalizedRestrictMap r' (hW C') (hW X) eH.hom := by
      unfold markedLocalizedRestrictIso markedLocalizedRestrictMap
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom]
    simp only [eC', Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
    rw [h]
    simp only [markedLocalizedRestrictMap, Category.assoc]
    rfl
  have heB : eB.hom = QB.map (eqToHom (localLeftTransport hl H).symm) ≫
      markedLocalizedRestrictMap l' (hW B) (hW X) eH.hom ≫ QB.map f := by
    have h : (markedLocalizedRestrictIso l' (hW B) (hW X) eH).hom =
        markedLocalizedRestrictMap l' (hW B) (hW X) eH.hom := by
      unfold markedLocalizedRestrictIso markedLocalizedRestrictMap
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom]
    simp only [eB, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
    rw [h]
    simp only [markedLocalizedRestrictMap, Category.assoc]
    rfl
  rw [heB]
  exact localizedCofibrantSpanTransport (hW A) (hW B) (hW C) (hW C') (hW X) s s'
    hl hr hj H K F G eH.hom f g e.hom eC.hom hcomp hc'

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
