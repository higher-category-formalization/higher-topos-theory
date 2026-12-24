module

public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter4.KappaSmallColimits
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
public import HigherToposTheory.Chapter5.SiftedSpaceLimits
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.PointedLimitSectionCriterion
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter2.OppositeColimitDiagrams
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

/-!
# Presheaves that preserve finite products

[HTT Definition 5.5.8.8 and Proposition 5.5.8.10
(2), (4)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=525), April 2017, printed pp. 507-508.

For a small ∞-category `C` the ∞-category `P_Σ(C)` is the full subcategory of the presheaves on
`C` spanned by the functors `Cᵒᵖ ⟶ 𝒮` that preserve finite products. The definition uses the
presheaves in which the printed Yoneda embedding takes its values, and finite sets of objects are
lifted to the universe of those presheaves. The book assumes that `C` has finite coproducts. The
definition and part (2) do not need this.

Both statements of part (2) follow from the Yoneda lemma for cones. Let `q` be a cocone in `C` and
let `F` be a presheaf. Then `F` carries the opposite cone of `q` to a limit cone exactly when maps
from the represented cocone into `F` satisfy the section test for a colimit. For a representable
presheaf the test is the limit property of the cone in `Cᵒᵖ`. For `F` in `P_Σ(C)` it is the
colimit property of the represented cocone in `P_Σ(C)`.

Part (4) holds because colimits of presheaves are computed at each object and sifted colimits of
spaces commute with finite products.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- A map of simplicial sets preserves finite products if it carries every product diagram on a
finite set of objects to a product diagram. -/
@[expose]
def PreservesFiniteProductCones {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (A : Type u) [Finite A] (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ X),
    IsProductDiagram q → IsProductDiagram (q ≫ F)

/-- Preservation of finite products is invariant under equivalence of space-valued functors. -/
theorem preservesFiniteProductCones_iff_of_areHomotopic {X : SSet.{u + 1}}
    {F G : X ⟶ spaces.{u}} (h : AreHomotopic F G) :
    PreservesFiniteProductCones F ↔ PreservesFiniteProductCones G :=
  forall₄_congr fun _ _ q _ ↦ isLimitDiagram_iff_of_areHomotopic_spaces (h.comp_left q)

/-- The presheaves on `C` that carry finite coproducts of `C` to finite products of spaces. -/
@[expose]
def productPreservingPresheafObjects (C : SSet.{u}) :
    ObjectProperty (printedPresheaves C).HomotopyCategory := fun F ↦
  PreservesFiniteProductCones
    ((functionSpaceVertexEquiv _ _).symm (HomotopyCategory.objEquiv F))

/-- HTT Definition 5.5.8.8. For a small ∞-category `C` with finite coproducts, `P_Σ(C)` is the
full subcategory of the presheaves on `C` spanned by the functors `Cᵒᵖ ⟶ 𝒮` that preserve finite
products. -/
abbrev productPreservingPresheaves (C : SSet.{u}) : (printedPresheaves C).Subcomplex :=
  fullSubcategory (printedPresheaves C) (productPreservingPresheafObjects C)

theorem productPreservingPresheafObjects_mk {C : SSet.{u}}
    (F : (SSet.uliftFunctor.{u + 1, u}).obj C.op ⟶ spaces.{u}) :
    productPreservingPresheafObjects C (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) ↔
      PreservesFiniteProductCones F := by
  change PreservesFiniteProductCones _ ↔ _
  erw [Equiv.symm_apply_apply]

namespace ProductPreservingPresheaves

set_option backward.isDefEq.respectTransparency false

private abbrev W := simplicialGeometricWeakEquivalences.{u}

private abbrev U := SSet.uliftFunctor.{u + 1, u}

private abbrev underProjection {X : SSet.{u}} (x : X _⦋0⦌) :=
  simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private abbrev overProjection {X : SSet.{u}} (x : X _⦋0⦌) :=
  simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private theorem leftFibrations_underProjection {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    leftFibrations (underProjection x) :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

private theorem double_op_restrict {K J J' : SSet.{u}} (i : K ⟶ J) (e : J.op ≅ J')
    {i' : K.op ⟶ J'} (h : opFunctor.map i ≫ e.hom = i') :
    i ≫ (opFunctorCompOpFunctorIso.app J).inv ≫ opFunctor.map e.hom =
      (opFunctorCompOpFunctorIso.app K).inv ≫ opFunctor.map i' := by
  subst h
  rw [opFunctor.map_comp]
  exact opFunctorCompOpFunctorIso.inv.naturality_assoc i _

private theorem double_op_diagram {J J' X : SSet.{u}} (e : J.op ≅ J') (q : J ⟶ X) :
    ((opFunctorCompOpFunctorIso.app J).inv ≫ opFunctor.map e.hom) ≫
      opFunctor.map (e.inv ≫ opFunctor.map q) ≫ (opFunctorCompOpFunctorIso.app X).hom = q := by
  rw [opFunctor.map_comp, Category.assoc, Category.assoc, ← opFunctor.map_comp_assoc,
    Iso.hom_inv_id, opFunctor.map_id, Category.id_comp]
  have h : opFunctor.map (opFunctor.map q) ≫ (opFunctorCompOpFunctorIso.app X).hom =
    (opFunctorCompOpFunctorIso.app J).hom ≫ q := opFunctorCompOpFunctorIso.hom.naturality q
  rw [h, Iso.inv_hom_id_assoc]

/-- The section test for a cocone and an object is the section test for the opposite cone. -/
private theorem overSections_iff_opUnder {K X : SSet.{u}} (z : X _⦋0⦌)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X) :
    W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection z) q) ↔
      W (sectionSpaceRestriction (simplicialLeftConeDiagram.app K.op)
        (underProjection (opObjEquiv.symm z)) (oppositeCoconeDiagram q)) := by
  let q' := oppositeCoconeDiagram q
  let k := (opFunctorCompOpFunctorIso.app X).hom
  have hw : (pointSliceOppositeIso z).hom ≫ overProjection z =
      opFunctor.map (underProjection (opObjEquiv.symm z)) ≫ k := pointSliceOppositeIso_projection z
  have pb : IsPullback (pointSliceOppositeIso z).hom
      (opFunctor.map (underProjection (opObjEquiv.symm z))) (overProjection z) k :=
    IsPullback.of_horiz_isIso ⟨hw⟩
  let e₀ := oppositeUnderJoinSimplexIso K ⦋0⦌
  let a := (opFunctorCompOpFunctorIso.app K).symm
  let b := (opFunctorCompOpFunctorIso.app (simplicialJoin K (Δ[0] : SSet.{u}))).symm ≪≫
    opFunctor.mapIso e₀
  have hi : simplicialJoinInl K Δ[0] ≫ b.hom =
      a.hom ≫ opFunctor.map (simplicialLeftConeDiagram.app K.op) :=
    double_op_restrict (simplicialJoinInl K (Δ[0] : SSet.{u})) e₀
      (oppositeUnderJoinSimplexIso_fixed K ⦋0⦌)
  have hq : b.hom ≫ opFunctor.map q' ≫ k = q := double_op_diagram e₀ q
  have h₁ := geometric_sectionSpaceRestriction_iff_op (underProjection (opObjEquiv.symm z)) q'
    (simplicialLeftConeDiagram.app K.op)
  have h₂ := LocalEquivalences.geometric_restrict_reparametrize
    (opFunctor.map (underProjection (opObjEquiv.symm z))) (opFunctor.map q') b a _ _ hi
  have h₃ := LocalEquivalences.geometric_restrict_of_baseChange pb (b.hom ≫ opFunctor.map q')
    (simplicialJoinInl K Δ[0])
  rw [Category.assoc, hq] at h₃
  exact (h₁.trans (h₂.trans h₃)).symm

/-- A fully faithful functor preserves and reflects the section test for the objects under a
given object. -/
private theorem underSections_iff_of_isFullyFaithful {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {k : X ⟶ Y} (hk : SimplicialMap.IsFullyFaithful k) (x : X _⦋0⦌)
    {A B : SSet.{u}} (b : B ⟶ X) (i : A ⟶ B) :
    W (sectionSpaceRestriction i (underProjection x) b) ↔
      W (sectionSpaceRestriction i (underProjection (k.app (op ⦋0⦌) x)) (b ≫ k)) := by
  let p := underProjection x
  let p' := underProjection (k.app (op ⦋0⦌) x)
  have hp : leftFibrations p := leftFibrations_underProjection x
  have hp' : leftFibrations p' := leftFibrations_underProjection _
  have pb := IsPullback.of_hasPullback p' k
  let l := simplicialUndercategoryChange (r := SSet.const (k.app (op ⦋0⦌) x))
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (𝟙 _) k (by rw [Category.id_comp, SSet.const_comp])
  have hl : l ≫ p' = p ≫ k := simplicialUndercategoryChange_projection _ _ _ _
  let f : Over.mk p ⟶ Over.mk (pullback.snd p' k) :=
    Over.homMk (pullback.lift l p hl) (pullback.lift_snd _ _ _)
  have hQ : leftFibrations (pullback.snd p' k) := leftFibrations.of_isPullback pb hp'
  have hf : LeftFibrationCovariantZigzag (Over.mk p) (Over.mk (pullback.snd p' k)) := by
    refine LeftFibrationCovariantZigzag.of_vertexFibres f hp hQ fun v ↦ ?_
    obtain ⟨y, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
    rw [SSet.yonedaEquiv_symm_zero]
    have hxy :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
        k).1 hk x y
    have h :=
      (simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace
        k x y).2 hxy
    let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
    let v' : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const (k.app (op ⦋0⦌) y)
    have hv : v ≫ k = v' := SSet.const_comp _ _
    have sq := ((IsPullback.of_hasPullback (pullback.snd p' k) v).flip.paste_vert pb.flip).flip
    rw [hv] at sq
    refine (W.cancel_right_of_respectsIso _ sq.isoPullback.hom).1 ?_
    have hf' : ((Over.pullback v).map f).left ≫ pullback.fst (pullback.snd p' k) v =
        pullback.fst p v ≫ pullback.lift l p hl := pullback.lift_fst _ _ _
    have hs : ((Over.pullback v).map f).left ≫ pullback.snd (pullback.snd p' k) v =
        pullback.snd p v := pullback.lift_snd _ _ _
    let S₀ := simplicialUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) v
    let T₀ := simplicialUndercategoryFiber
      (SSet.const (k.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ Y) v'
    let g₀ : S₀ ⟶ T₀ := ((Over.pullback v).map f).left ≫ sq.isoPullback.hom
    have h' := simplicialGeometricWeakEquivalences_of_homotopyInverse h
    suffices hg : g₀ = simplicialUndercategoryFiberChange _ (𝟙 _) k _ v hv from
      (congrArg (fun t : S₀ ⟶ T₀ ↦ W t) hg).mpr h'
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.isoPullback_hom_fst).trans ?_)
      rw [reassoc_of% hf', pullback.lift_fst]
      exact (simplicialUndercategoryFiberChange_fst _ _ _ _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.isoPullback_hom_snd).trans ?_)
      rw [hs]
      exact (simplicialUndercategoryFiberChange_snd _ _ _ _ _ _).symm
  exact (LocalEquivalences.geometric_restrict_of_leftZigzag hp hQ hf b i).trans
    (LocalEquivalences.geometric_restrict_of_baseChange pb b i)

/-- The opposite of a cocone in the source of the printed Yoneda embedding. -/
private def presheafCone {C : SSet.{u}} {K : SSet.{u + 1}}
    (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ U.{u}.obj C) :
    simplicialLeftCone K.op ⟶ U.{u}.obj C.op :=
  oppositeCoconeDiagram q ≫ (liftedOpposite C).inv

/-- The Yoneda lemma for cones: a presheaf carries a cone in `Cᵒᵖ` to a limit cone exactly when
maps into it satisfy the section test for the represented cone. -/
private theorem isLimitDiagram_presheaf_iff {C : SSet.{u}} {K : SSet.{u + 1}}
    (r : simplicialLeftCone K ⟶ U.{u}.obj C.op) (F : U.{u}.obj C.op ⟶ spaces.{u}) :
    IsLimitDiagram (r ≫ F) ↔
      W (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (underProjection (opObjEquiv.symm (functionSpaceVertexEquiv _ _ F)))
        (r ≫ printedOppositeYonedaEmbedding C)) := by
  let P := printedOppositeYonedaRepresentedFamily C F
  let Q : Over (U.{u}.obj C.op) := Over.mk (pullback.snd pointedSpacesProjection F)
  let : (printedPresheaves C).op.Quasicategory := quasicategory_op
  have hP : leftFibrations P.hom := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) (leftFibrations_underProjection _)
  have hQ : leftFibrations Q.hom := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have h₁ := LocalEquivalences.geometric_restrict_of_baseChange
    (IsPullback.of_hasPullback pointedSpacesProjection F) r (simplicialLeftConeDiagram.app K)
  have h₂ := LocalEquivalences.geometric_restrict_of_leftZigzag hP hQ
    (printedOppositeYonedaRepresentedFamily_zigzag_of_original C F) r
    (simplicialLeftConeDiagram.app K)
  have h₃ := LocalEquivalences.geometric_restrict_of_baseChange
    (IsPullback.of_hasPullback
      (underProjection (opObjEquiv.symm (functionSpaceVertexEquiv _ _ F)))
      (printedOppositeYonedaEmbedding C)) r (simplicialLeftConeDiagram.app K)
  exact ((isLimitDiagram_iff_pointedSectionRestriction (r ≫ F)).trans
    (LocalEquivalences.geometric_restrict_iff_of_left
      leftFibrations_pointedSpacesProjection _ _)).trans (h₁.symm.trans (h₂.symm.trans h₃))

/-- The Yoneda lemma for cocones: a presheaf carries the opposite of a cocone in `C` to a limit
cone exactly when maps into it satisfy the section test for the represented cocone. -/
private theorem isLimitDiagram_presheafCone_iff {C : SSet.{u}} {K : SSet.{u + 1}}
    (q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ U.{u}.obj C) (F : U.{u}.obj C.op ⟶ spaces.{u}) :
    IsLimitDiagram (presheafCone q ≫ F) ↔
      W (sectionSpaceRestriction (simplicialJoinInl K Δ[0])
        (overProjection (functionSpaceVertexEquiv _ _ F)) (q ≫ printedYonedaEmbedding C)) := by
  have h₁ : presheafCone q ≫ printedOppositeYonedaEmbedding C =
      oppositeCoconeDiagram (q ≫ printedYonedaEmbedding C) := by
    rw [presheafCone, printedOppositeYonedaEmbedding, Category.assoc, Iso.inv_hom_id_assoc,
      oppositeCoconeDiagram_postcomp]
  have h₂ := isLimitDiagram_presheaf_iff (presheafCone q) F
  rw [h₁] at h₂
  exact h₂.trans (overSections_iff_opUnder _ _).symm

private theorem isLimitDiagram_presheafCone {C : SSet.{u}} {K : SSet.{u + 1}}
    {q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ U.{u}.obj C} (hq : IsColimitDiagram q) :
    IsLimitDiagram (presheafCone q) :=
  (isLimitDiagram_iff_postcomp_iso _ (liftedOpposite C).symm).1
    ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq)

/-- Colimits in a full subcategory are tested by maps in the ambient category into the objects of
the subcategory. -/
private theorem isColimitDiagram_fullSubcategory_iff {X K : SSet.{u}} [X.Quasicategory]
    (P : ObjectProperty X.HomotopyCategory)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ (fullSubcategory X P : SSet.{u})) :
    IsColimitDiagram q ↔ ∀ y : (fullSubcategory X P : SSet.{u}) _⦋0⦌,
      W (sectionSpaceRestriction (simplicialJoinInl K Δ[0]) (overProjection y.val)
        (q ≫ (fullSubcategory X P).ι)) := by
  let : (fullSubcategory X P : SSet.{u}).op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  rw [isColimitDiagram_iff_representableSectionRestriction]
  refine forall_congr' fun y ↦ ?_
  have hk := SimplicialMap.isFullyFaithful_op (isFullyFaithful_fullSubcategory_ι P)
  have h := underSections_iff_of_isFullyFaithful hk (opObjEquiv.symm y) (oppositeCoconeDiagram q)
    (simplicialLeftConeDiagram.app K.op)
  rw [← oppositeCoconeDiagram_postcomp] at h
  exact ((LocalEquivalences.geometric_restrict_iff_of_right
    ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection _)) _ _).trans
        (overSections_iff_opUnder y q)).trans (h.trans (overSections_iff_opUnder y.val _).symm)

/-- A finite family has the same product cones over its discrete diagram and over the opposite of
that diagram. -/
private theorem isLimitDiagram_op_discrete_iff {A : Type u} {X : SSet.{u}}
    (r : simplicialLeftCone (nerve (Discrete A)).op ⟶ X) :
    IsLimitDiagram r ↔ IsProductDiagram
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (discreteNerveOpIso A).inv) ≫ r) :=
  isLimitDiagram_iff_of_iso (discreteNerveOpIso A).symm r

private theorem isLimitDiagram_presheafCone_comp {C : SSet.{u}} {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶ U.{u}.obj C}
    (hq : IsCoproductDiagram q) {F : U.{u}.obj C.op ⟶ spaces.{u}}
    (hF : PreservesFiniteProductCones F) : IsLimitDiagram (presheafCone q ≫ F) := by
  rw [isLimitDiagram_op_discrete_iff, ← Category.assoc]
  exact hF A _ ((isLimitDiagram_op_discrete_iff _).1 (isLimitDiagram_presheafCone hq))

/-- Every cone in `Cᵒᵖ` is the opposite of a cocone in `C`. -/
private theorem exists_presheafCone_eq {C : SSet.{u}} {K : SSet.{u + 1}}
    (r : simplicialLeftCone K.op ⟶ U.{u}.obj C.op) :
    ∃ q : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ U.{u}.obj C, presheafCone q = r := by
  let e₀ := oppositeUnderJoinSimplexIso K ⦋0⦌
  refine ⟨SSet.opEquivalence.functor.preimage (e₀.hom ≫ r ≫ (liftedOpposite C).hom), ?_⟩
  change (e₀.inv ≫ SSet.opEquivalence.functor.map _) ≫ _ = r
  rw [Functor.map_preimage, Iso.inv_hom_id_assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- A presheaf preserves finite products exactly when it carries the opposite of every finite
coproduct cocone of `C` to a limit cone. -/
private theorem preservesFiniteProductCones_iff {C : SSet.{u}}
    (F : U.{u}.obj C.op ⟶ spaces.{u}) :
    PreservesFiniteProductCones F ↔ ∀ (A : Type (u + 1)) [Finite A]
      (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶ U.{u}.obj C),
      IsCoproductDiagram q → IsLimitDiagram (presheafCone q ≫ F) := by
  refine ⟨fun hF A _ q hq ↦ isLimitDiagram_presheafCone_comp hq hF, fun h A _ r hr ↦ ?_⟩
  let e := discreteNerveOpIso A
  obtain ⟨q, hq⟩ := exists_presheafCone_eq
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ e.hom) ≫ r)
  have hr' : IsLimitDiagram (presheafCone q) := by
    rw [hq]
    exact (isLimitDiagram_iff_of_iso e r).1 hr
  have hq' : IsCoproductDiagram q := (isColimitDiagram_iff_isLimitDiagram_opposite q).2
    ((isLimitDiagram_iff_postcomp_iso _ (liftedOpposite C).symm).2 hr')
  have := h A q hq'
  rw [hq, Category.assoc] at this
  exact (isLimitDiagram_iff_of_iso e (r ≫ F)).2 this

end ProductPreservingPresheaves

open ProductPreservingPresheaves

/-- HTT Proposition 5.5.8.10 (2), first part. The presheaf represented by an object of a small
∞-category carries every limit cone of `Cᵒᵖ`, in particular every finite product, to a limit
cone. -/
theorem isLimitDiagram_representedPresheaf {C : SSet.{u}} [C.Quasicategory] (c : C _⦋0⦌)
    {K : SSet.{u + 1}} {r : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C.op}
    (hr : IsLimitDiagram r) :
    IsLimitDiagram (r ≫ (functionSpaceVertexEquiv _ _).symm
      ((printedYonedaEmbedding C).app (op ⦋0⦌) (ULift.up c))) := by
  let : C.op.Quasicategory := quasicategory_op
  let : (U.{u}.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let : (U.{u}.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (U.{u}.obj C).op.Quasicategory := quasicategory_op
  let : (printedPresheaves C).op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_presheaf_iff, Equiv.apply_symm_apply]
  have hk : SimplicialMap.IsFullyFaithful (printedOppositeYonedaEmbedding C) :=
    SimplicialMap.IsFullyFaithful.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (liftedOpposite C).hom)).1
      (SimplicialMap.isFullyFaithful_op (printedYonedaEmbedding_isFullyFaithful C))
  exact (underSections_iff_of_isFullyFaithful hk (ULift.up (opObjEquiv.symm c)) r _).1
    ((LocalEquivalences.geometric_restrict_iff_of_left (leftFibrations_underProjection _) _ _).1
      ((isLimitDiagram_iff_representableSectionRestriction r).1 hr _))

/-- HTT Proposition 5.5.8.10 (2), first part. Every representable presheaf preserves finite
products. -/
theorem productPreservingPresheafObjects_printedYoneda {C : SSet.{u}} [C.Quasicategory]
    (c : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌) :
    productPreservingPresheafObjects C
      (HomotopyCategory.mk ((printedYonedaEmbedding C).app (op ⦋0⦌) c)) :=
  fun _ _ _ hr ↦ isLimitDiagram_representedPresheaf c.down hr

/-- HTT Proposition 5.5.8.10 (2). The Yoneda embedding factors through `P_Σ(C)`. -/
def productPreservingYoneda (C : SSet.{u}) [C.Quasicategory] :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (productPreservingPresheaves C : SSet.{u + 1}) :=
  Subcomplex.lift (printedYonedaEmbedding C) (range_le_fullSubcategory_of_vertices _ _
    productPreservingPresheafObjects_printedYoneda)

@[reassoc (attr := simp)]
theorem productPreservingYoneda_ι (C : SSet.{u}) [C.Quasicategory] :
    productPreservingYoneda C ≫ (productPreservingPresheaves C).ι = printedYonedaEmbedding C :=
  Subcomplex.lift_ι _ _

/-- HTT Proposition 5.5.8.10 (2), second part. The functor `C ⟶ P_Σ(C)` carries every finite
coproduct of `C` to a coproduct. -/
theorem isCoproductDiagram_productPreservingYoneda {C : SSet.{u}} [C.Quasicategory]
    {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj C} (hq : IsCoproductDiagram q) :
    IsCoproductDiagram (q ≫ productPreservingYoneda C) := by
  refine (isColimitDiagram_fullSubcategory_iff _ _).2 fun y ↦ ?_
  rw [Category.assoc, productPreservingYoneda_ι]
  have hy := (mem_fullSubcategory_obj_zero _ y.val).1 y.property
  have h := (isLimitDiagram_presheafCone_iff q _).1 (isLimitDiagram_presheafCone_comp hq hy)
  rwa [Equiv.apply_symm_apply] at h

/-- HTT Proposition 5.5.8.10 (4). The full subcategory `P_Σ(C)` is stable under sifted colimits of
presheaves. Here `K` is sifted when it has a vertex and its diagonal is cofinal. -/
theorem productPreservingPresheafObjects_colimitConeApex {C : SSet.{u}} [C.Quasicategory]
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hv : Nonempty (K _⦋0⦌))
    (hd : IsCofinal (lift (𝟙 K) (𝟙 K))) {q : simplicialRightCone K ⟶ printedPresheaves C}
    (hq : IsColimitDiagram q)
    (h : ∀ k : K _⦋0⦌, productPreservingPresheafObjects C
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    productPreservingPresheafObjects C (HomotopyCategory.mk (colimitConeApex q)) := by
  let : C.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C.op).Quasicategory :=
    (quasicategory_ulift_iff C.op).2 inferInstance
  exact fun A _ r hr ↦ isProductDiagram_colimitConeApex_of_sifted hv hd hq r fun k ↦ h k A r hr

end

end HigherToposTheory
