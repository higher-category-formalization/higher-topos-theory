module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
public import HigherToposTheory.Chapter4.OppositeSectionSpaces
import all HigherToposTheory.Chapter4.SectionSpaceGluing
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.FibrationDuality
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Colimit cones classified by right fibrations

The opposite of the actual right cone is a left cone on the opposite shape.
The section test of HTT Corollary 3.3.3.3 transfers to restriction on the original
right fibration along the original base inclusion.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem sectionSpaceBaseChange_restriction_along
    {E S X A B : SSet.{u}} (p : E ⟶ S) (f : X ⟶ S) (q : B ⟶ X) (i : A ⟶ B) :
    sectionSpaceRestriction i p (q ≫ f) ≫
      sectionSpaceBaseChange p f (i ≫ q) (i ≫ q ≫ f) (Category.assoc _ _ _) =
    sectionSpaceBaseChange p f q (q ≫ f) rfl ≫
      sectionSpaceRestriction i (pullback.snd p f) q := by
  apply sectionSpace_hom_ext
  rw [sectionSpaceBaseChange_val, sectionSpaceHomEquiv_comp_restriction, sectionSpaceBaseChange_unit]
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
    have h := sectionSpaceHomEquiv_comp_restriction p (q ≫ f) i (𝟙 (sectionSpace p (q ≫ f)))
    rwa [Category.id_comp] at h
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, CartesianMonoidalCategory.whiskerRight_fst_assoc]

private theorem sectionSpaceBaseChange_restriction_iff
    {E S X A B : SSet.{u}} (p : E ⟶ S) (f : X ⟶ S) (q : B ⟶ X) (i : A ⟶ B) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction i p (q ≫ f)) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction i (pullback.snd p f) q) := by
  let a := asIso (sectionSpaceBaseChange p f q (q ≫ f) rfl)
  let b := asIso (sectionSpaceBaseChange p f (i ≫ q) (i ≫ q ≫ f) (Category.assoc _ _ _))
  have w : sectionSpaceRestriction i p (q ≫ f) ≫ b.hom =
      a.hom ≫ sectionSpaceRestriction i (pullback.snd p f) q :=
    sectionSpaceBaseChange_restriction_along p f q i
  refine ⟨hasSimplicialHomotopyInverse_of_arrowIso a b w, ?_⟩
  apply hasSimplicialHomotopyInverse_of_arrowIso a.symm b.symm
  change _ ≫ b.inv = a.inv ≫ _
  apply (cancel_mono b.hom).1
  rw [Category.assoc, b.inv_hom_id, Category.comp_id, Category.assoc]
  rw [w, a.inv_hom_id_assoc]

private def sectionSpaceShapeIso {E X A B : SSet.{u}} (p : E ⟶ X) (q : B ⟶ X) (e : A ≅ B) :
    sectionSpace p q ≅ sectionSpace p (e.hom ≫ q) where
  hom := sectionSpaceRestriction e.hom p q
  inv := sectionSpaceRestrictTo p e.inv (e.inv_hom_id_assoc q)
  hom_inv_id := by
    rw [← sectionSpaceRestrictTo_rfl, sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr p e.inv_hom_id _ (Category.id_comp q)).trans
      (sectionSpaceRestrictTo_id p q _)
  inv_hom_id := by
    rw [← sectionSpaceRestrictTo_rfl, sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr p e.hom_inv_id _ (Category.id_comp _)).trans
      (sectionSpaceRestrictTo_id p _ _)

private theorem geometric_sectionSpaceRestriction_oppositeCone {E X K : SSet.{u}}
    (p : E ⟶ X) (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) p q) ↔
    simplicialGeometricWeakEquivalences
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K.op) (opFunctor.map p)
        (oppositeCoconeDiagram q)) := by
  let O := SSet.opFunctor.{u}
  let e := (oppositeUnderJoinSimplexIso K ⦋0⦌).symm
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let j := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) K.op
  let p' := O.map p
  let q' := oppositeCoconeDiagram q
  have h : j ≫ e.hom = O.map i := by
    apply (cancel_mono e.inv).1
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    exact (oppositeUnderJoinSimplexIso_fixed K ⦋0⦌).symm
  let a := sectionSpaceShapeIso p' (O.map q) e
  have w : j ≫ q' = O.map i ≫ O.map q := by
    change j ≫ e.hom ≫ O.map q = _
    rw [← Category.assoc, h]
  have hn : a.hom ≫ sectionSpaceRestrictTo p' j w = sectionSpaceRestriction (O.map i) p' (O.map q) := by
    change sectionSpaceRestrictTo p' e.hom rfl ≫ sectionSpaceRestrictTo p' j w = _
    rw [sectionSpaceRestrictTo_comp]
    exact (sectionSpaceRestrictTo_congr p' h _ rfl).trans (sectionSpaceRestrictTo_rfl _ _ _)
  rw [geometric_sectionSpaceRestriction_iff_op]
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction (O.map i) p' (O.map q)) ↔
    simplicialGeometricWeakEquivalences (sectionSpaceRestriction j p' q')
  rw [← hn, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
    sectionSpaceRestrictTo_eq, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  rfl

/-- The covariant form of an original classifier valued in the opposite of spaces. -/
def oppositeSpacesClassifier {X : SSet.{u + 1}} (f : X ⟶ spaces.{u}.op) : X.op ⟶ spaces.{u} :=
  SSet.opFunctor.map f ≫ (SSet.opFunctorCompOpFunctorIso.app (spaces.{u})).hom

/-- The classification of a right fibration by a specified classifier into opposite
spaces, expressed over the opposite of the original base. -/
abbrev RightFibrationClassifiedBy {E X : SSet.{u + 1}} (p : E ⟶ X) (f : X ⟶ spaces.{u}.op) : Prop :=
  LeftFibrationCovariantZigzag (Over.mk (SSet.opFunctor.map p))
    (Over.mk (pullback.snd pointedSpacesProjection (oppositeSpacesClassifier f)))

/-- The opposite of the literal composite cocone agrees with the limit diagram
for the opposite of the supplied classifier. -/
theorem oppositeCoconeDiagram_spacesClassifier {K X : SSet.{u + 1}}
    (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ X) (f : X ⟶ spaces.{u}.op) :
    oppositeCoconeDiagram (q ≫ f) ≫ (SSet.opFunctorCompOpFunctorIso.app (spaces.{u})).hom =
      oppositeCoconeDiagram q ≫ oppositeSpacesClassifier f := by
  rw [oppositeCoconeDiagram_postcomp, Category.assoc, oppositeSpacesClassifier]

/-- The colimit test in the printed opposite of spaces is exactly the section
restriction test on the actual right fibration over the original cone. -/
theorem isColimitDiagram_iff_classifiedRightSectionRestriction
    {E X K : SSet.{u + 1}} (p : E ⟶ X) (hp : rightFibrations p)
    (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ X) (f : X ⟶ spaces.{u}.op) (hf : RightFibrationClassifiedBy p f) :
    IsColimitDiagram (q ≫ f) ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialRightConeDiagram.app K) p q) := by
  let i := simplicialRightConeDiagram.app K
  let j := simplicialLeftConeDiagram.app K.op
  let r := sectionSpaceRestriction i p q
  let r' := sectionSpaceRestriction j (SSet.opFunctor.map p) (oppositeCoconeDiagram q)
  have hp' := (rightFibrations_iff_op_leftFibrations p).1 hp
  let : (sectionSpace p q).KanComplex := kanComplex_sectionSpace_right hp q
  let : (sectionSpace p (i ≫ q)).KanComplex := kanComplex_sectionSpace_right hp _
  let : (sectionSpace (SSet.opFunctor.map p) (oppositeCoconeDiagram q)).KanComplex :=
    kanComplex_sectionSpace_left hp' _
  let : (sectionSpace (SSet.opFunctor.map p) (j ≫ oppositeCoconeDiagram q)).KanComplex :=
    kanComplex_sectionSpace_left hp' _
  have hGeometry : HasSimplicialHomotopyInverse r' ↔ HasSimplicialHomotopyInverse r := by
    have hk {A B : SSet.{u + 1}} [A.KanComplex] [B.KanComplex] (m : A ⟶ B) :
        simplicialGeometricWeakEquivalences m ↔ HasSimplicialHomotopyInverse m :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map m).trans
        (isIso_toKanHomotopyCategory_map_iff_of_kan m)
    have hkr := @hk _ _ (kanComplex_sectionSpace_right hp q) (kanComplex_sectionSpace_right hp _) r
    have hkr' := @hk _ _ (kanComplex_sectionSpace_left hp' _) (kanComplex_sectionSpace_left hp' _) r'
    rw [← hkr, ← hkr']
    exact (geometric_sectionSpaceRestriction_oppositeCone p q).symm
  calc
    IsColimitDiagram (q ≫ f) ↔ IsLimitDiagram (oppositeCoconeDiagram (q ≫ f)) :=
      isColimitDiagram_iff_isLimitDiagram_opposite _
    _ ↔ IsLimitDiagram (oppositeCoconeDiagram (q ≫ f) ≫
        (SSet.opFunctorCompOpFunctorIso.app (spaces.{u})).hom) :=
      isLimitDiagram_iff_postcomp_iso _ _
    _ ↔ IsLimitDiagram (oppositeCoconeDiagram q ≫ oppositeSpacesClassifier f) := by
      rw [oppositeCoconeDiagram_spacesClassifier]
    _ ↔ HasSimplicialHomotopyInverse (sectionSpaceRestriction j pointedSpacesProjection
        (oppositeCoconeDiagram q ≫ oppositeSpacesClassifier f)) :=
      isLimitDiagram_iff_pointedSectionRestriction _
    _ ↔ HasSimplicialHomotopyInverse (sectionSpaceRestriction j
        (pullback.snd pointedSpacesProjection (oppositeSpacesClassifier f)) (oppositeCoconeDiagram q)) :=
      sectionSpaceBaseChange_restriction_iff _ _ _ _
    _ ↔ HasSimplicialHomotopyInverse r' := (hf.sectionRestriction_iff _ _).symm
    _ ↔ HasSimplicialHomotopyInverse r := hGeometry

/-- Lift the original cone to the right cone on the lifted indexing simplicial set. -/
def uliftRightConeDiagram {K X : SSet.{u}} (q : simplicialRightCone K ⟶ X) :
    simplicialRightCone ((SSet.uliftFunctor.{v, u}).obj K) ⟶ (SSet.uliftFunctor.{v, u}).obj X :=
  (uliftJoinStdIso.{u, v} K ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map q

/-- The diagram of the lifted right cone is the lift of the original diagram. -/
@[reassoc]
theorem uliftRightConeDiagram_restrict {K X : SSet.{u}} (q : simplicialRightCone K ⟶ X) :
    simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj K) ≫ uliftRightConeDiagram.{u, v} q =
      (SSet.uliftFunctor.{v, u}).map (simplicialRightConeDiagram.app K ≫ q) := by
  let L := SSet.uliftFunctor.{v, u}
  let e := uliftJoinStdIso.{u, v} K ⦋0⦌
  let i := simplicialRightConeDiagram.app K
  let j := simplicialRightConeDiagram.app (L.obj K)
  have h : L.map i ≫ e.hom = j := uliftJoinStdIso_inl.{u, v} K ⦋0⦌
  change j ≫ e.inv ≫ L.map q = L.map (i ≫ q)
  rw [← h, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

/-- The section criterion in a working universe containing the original base,
index and total space. The classifier is composed with the lifted original
right cone, and the test uses the section restriction in the original universe. -/
theorem isColimitDiagram_iff_classifiedRightSectionRestriction_native {E X K : SSet.{u}}
    (p : E ⟶ X) (hp : rightFibrations p)
    (q : simplicialRightCone K ⟶ X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ spaces.{max u v}.op)
    (hf : RightFibrationClassifiedBy ((SSet.uliftFunctor.{max u v + 1, u}).map p) f) :
    IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f) ↔
      HasSimplicialHomotopyInverse
        (sectionSpaceRestriction (simplicialRightConeDiagram.app K) p q) := by
  let L' := SSet.uliftFunctor.{max u v + 1, u}
  let i := simplicialRightConeDiagram.app K
  let q' := uliftRightConeDiagram.{u, max u v + 1} q
  let i' := simplicialRightConeDiagram.app (L'.obj K)
  let p' := L'.map p
  let r := sectionSpaceRestriction i p q
  let r' := sectionSpaceRestriction i' p' q'
  have hp' : rightFibrations p' := rightFibrations_ulift hp
  refine (isColimitDiagram_iff_classifiedRightSectionRestriction p' hp' q' f hf).trans ?_
  let e := uliftJoinStdIso.{u, max u v + 1} K ⦋0⦌
  have hq : L'.map q ≫ (Iso.refl (L'.obj X)).hom = e.hom ≫ q' := by
    dsimp only [q', uliftRightConeDiagram, Iso.refl_hom]
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  have hi : L'.map i ≫ e.hom = (Iso.refl (L'.obj K)).hom ≫ i' := by
    rw [Iso.refl_hom, Category.id_comp]
    exact uliftJoinStdIso_inl K ⦋0⦌
  let a := uliftSectionSpaceIso.{u, max u v + 1} p q e (Iso.refl _) q' hq
  let b := uliftSectionSpaceIso.{u, max u v + 1} p (i ≫ q) (Iso.refl _) (Iso.refl _)
    (i' ≫ q') (by simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      using (uliftRightConeDiagram_restrict.{u, max u v + 1} q).symm)
  let s := sectionSpaceRestriction i' (p' ≫ (Iso.refl _).hom) q'
  have ha : L'.map r ≫ b.hom = a.hom ≫ s :=
    uliftSectionSpaceIso_restriction.{u, max u v + 1} i p q (Iso.refl _) e (Iso.refl _) i' q' hi hq
  have hr' : simplicialGeometricWeakEquivalences s ↔ simplicialGeometricWeakEquivalences r' := by
    dsimp only [s, r', Iso.refl_hom]
    rw [Category.comp_id]
  have hGeo : simplicialGeometricWeakEquivalences r' ↔ simplicialGeometricWeakEquivalences r := by
    rw [← hr', ← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso a.hom s,
      ← ha, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso,
      simplicialGeometricWeakEquivalences_uliftFunctor_map_iff]
  have hk := @geometric_iff_homotopyInverse _ _
    (kanComplex_sectionSpace_right hp q) (kanComplex_sectionSpace_right hp _) r
  have hk' := @geometric_iff_homotopyInverse _ _
    (kanComplex_sectionSpace_right hp' q') (kanComplex_sectionSpace_right hp' _) r'
  exact (hk'.symm.trans hGeo).trans hk

end

end HigherToposTheory
