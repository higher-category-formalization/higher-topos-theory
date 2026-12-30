module

public import HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
public import HigherToposTheory.Chapter3.MarkedSharpSliceSuccessorLift
public import HigherToposTheory.Chapter3.MarkedDiagramSequentialFibrantStep
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedSharpSliceSuccessorLift
import all HigherToposTheory.Chapter3.MarkedOriginalFibrantImage
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem exactSuccessorCancellation {C : Type*} [Category C] {X H U F G : C}
    (a : X ⟶ H) (c : H ⟶ U) (t : U ⟶ F) (e : F ≅ G) (g : X ⟶ F)
    (h₁ : a ≫ c ≫ t ≫ e.hom = g ≫ e.hom) : a ≫ c ≫ t = g := by
  apply (cancel_mono e.hom).1
  simpa only [Category.assoc] using h₁

/-- A compatible successor in the original marked essential image.
The new diagram is fibrant, its transition is a projective trivial
fibration, and the two slice maps agree on the nose after the original
unstraightening base-change comparison. -/
private theorem exists_originalEssentialImage_compatibleSuccessor
    (M : MarkedOriginalObjectModelData.{u})
    [ModelCategory SmallSimplicialCategory.{u}]
    (hBC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} bergnerGenerators)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (hA : M.Criterion A) (hB : M.Criterion B)
    (X : MarkedSSetOver B) (F : MarkedRealizedDiagram A) :
    letI := M.slice B; letI := M.projective (coherentRealization.obj A)
    letI := M.projective (coherentRealization.obj B)
    IsFibrant X → IsFibrant F →
    ∀ g : sharpMappingPullback X i ⟶ unstraightenedGlobal F, IsCartesianEquivalence g →
      ∃ (H : MarkedRealizedDiagram B) (k : X ⟶ unstraightenedGlobal H) (t : realizedLocalDiagram i H ⟶ F),
        IsFibrant H ∧ IsCartesianEquivalence k ∧ projectiveTrivialFibrations (coherentRealization.obj A) t ∧
        sharpPullbackMap k i ≫ (canonicalUnstraighteningIso i H).hom ≫ (markedUn (S := A)).map t = g := by
  let (S : SSet.{u}) : ModelCategory (MarkedSSetOver S) := M.slice S
  let (C : SmallSimplicialCategory.{u}) : ModelCategory (MarkedSimplicialPresheafDiagram C) := M.projective C
  intro hX hF g hg
  let : IsFibrant X := hX
  let : IsFibrant F := hF
  let : IsCofibrant X := M.slice_all_cofibrant B X
  let U := markedUn (S := A)
  let V := markedUn (S := B)
  let Q := Q[MarkedSSetOver A]
  let Q' := Q[MarkedSSetOver B]
  let P := markedCanonicalBaseChange_isQuillenAdjunction i (M.pullQuillen i)
  obtain ⟨G, f, hG, hf⟩ := exists_weakEquivalence_rightFibrantImage (M.quillen B) hB X
  let : IsFibrant G := hG
  let : IsFibrant (unstraightenedGlobal G) := (M.quillen B).isFibrant_rightObj G
  let : IsFibrant (realizedLocalDiagram i G) := (M.restrictQuillen i).isFibrant_rightObj G
  let : IsFibrant (unstraightenedGlobal F) := (M.quillen A).isFibrant_rightObj F
  let : WeakEquivalence f := hf
  have hfi : WeakEquivalence (sharpPullbackMap f i) :=
    P.map_fibrant_weakEquivalence f
  let : IsIso (Q.map (sharpPullbackMap f i)) := (weakEquivalence_iff_localization_isIso _).1 hfi
  have hg' : WeakEquivalence g := by
    apply (weakEquivalence_iff g).2
    rw [M.slice_weak A]
    exact hg
  let : IsIso (Q.map g) := (weakEquivalence_iff_localization_isIso g).1 hg'
  let cG := canonicalUnstraighteningIso i G
  let z := asIso (Q.map g)
  let v := asIso (Q.map (sharpPullbackMap f i)) ≪≫ Q.mapIso cG
  obtain ⟨e, he⟩ := exists_fibrantLocalizedIso_preimage (M.quillen A) hA (z.symm ≪≫ v)
  let eU := fibrantLocalizedIso (M.quillen A) e
  have heU : eU = z.symm ≪≫ v := Iso.ext he
  have hgv : Q.map g ≫ eU.hom = v.hom := by
    change (z ≪≫ eU).hom = v.hom
    rw [heU, Iso.self_symm_id_assoc]
  have hi : weakSaturation.{u} bergnerGenerators (coherentRealization.map i) := by
    rw [← hBC, ← trivialFibrations_llp, trivialFibrations_eq_generating_rlp hBC]
    exact realization_llp_of_mono i
  let hTA := M.projective_trivialFibrations (coherentRealization.obj A)
  let hTB := M.projective_trivialFibrations (coherentRealization.obj B)
  obtain ⟨H, r, t, hH, hr, ht, hExact⟩ := exists_markedSequentialFibrantStep (coherentRealization.map i) hi
    hTA hTB F G e
  let : IsFibrant H := hH
  let : IsFibrant (unstraightenedGlobal H) := (M.quillen B).isFibrant_rightObj H
  let : IsFibrant (realizedLocalDiagram i H) := (M.restrictQuillen i).isFibrant_rightObj H
  have hr' := (M.quillen B).map_trivialFibration r (hTB.symm ▸ hr)
  have ht' := (M.quillen A).map_trivialFibration t (hTA.symm ▸ ht)
  let cH := canonicalUnstraighteningIso i H
  let : IsIso (Q'.map f) := (weakEquivalence_iff_localization_isIso _).1 hf
  let : IsIso (Q'.map (V.map r)) := Localization.inverts Q' (weakEquivalences (MarkedSSetOver B)) _ hr'.2
  let ex := asIso (Q'.map f) ≪≫ (asIso (Q'.map (V.map r))).symm
  obtain ⟨k, hk, hkQ⟩ := exists_weakEquivalence_representingLocalizedIso ex
  have hkCart : IsCartesianEquivalence k := by
    change cartesianEquivalences B k
    exact M.slice_weak B ▸ (weakEquivalence_iff k).1 hk
  have hkr : Q'.map k ≫ Q'.map (V.map r) = Q'.map f := by
    rw [hkQ]
    change ((ex ≪≫ asIso (Q'.map (V.map r))).hom) = _
    simp only [ex, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, asIso_hom]
  have hki : Q.map (sharpPullbackMap k i) ≫ Q.map (sharpPullbackMap (V.map r) i) =
      Q.map (sharpPullbackMap f i) := by
    have w := congrArg (fibrantLocalizedMap P) hkr
    rw [fibrantLocalizedMap_comp, fibrantLocalizedMap_map, fibrantLocalizedMap_map, fibrantLocalizedMap_map] at w
    exact w
  have hn : Q.map (sharpPullbackMap (V.map r) i) ≫ Q.map cG.hom =
      Q.map cH.hom ≫ Q.map (U.map ((realizedRestriction i).map r)) := by
    have h := congrArg Q.map (canonicalUnstraighteningIso_naturality i r)
    simpa only [Q.map_comp] using h
  have hExactU : Q.map (U.map t) ≫ eU.hom = Q.map (U.map ((realizedRestriction i).map r)) :=
    fibrantLocalizedMap_span (M.quillen A) t _ e.hom hExact
  have hMatch : Q.map (sharpPullbackMap k i ≫ cH.hom ≫ U.map t) = Q.map g := by
    rw [Q.map_comp, Q.map_comp]
    apply exactSuccessorCancellation (e := eU)
    rw [hExactU, ← hn, ← Category.assoc, hki, hgv]
    rfl
  let u := cH.hom ≫ U.map t
  have hu : trivialFibrations (MarkedSSetOver A) u :=
    (trivialFibrations (MarkedSSetOver A)).comp_mem _ _
      ((trivialFibrations (MarkedSSetOver A)).of_isIso _) ht'
  obtain ⟨k', hk', hStrict⟩ := exists_successor_compatibleCartesianMap i (M.slice_cofibrations A)
    (M.slice_cofibrations B) (M.slice_weak A) (M.slice_weak B) (M.slice_all_cofibrant A)
    (M.slice_all_cofibrant B) (M.slice_markedAnodyne (unstraightenedGlobal H) inferInstance) u hu k hkCart g hMatch
  exact ⟨H, k', t, hH, hk', ht, hStrict⟩

end
end HigherToposTheory
