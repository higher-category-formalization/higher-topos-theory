module

public import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import all HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter5.AccessibleFunctorSmallGeneration
import HigherToposTheory.Chapter5.CompactRankLimitClosure
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.IndObjectCharacterizations
import HigherToposTheory.Chapter5.LiteralAccessibleFunctorDetermination
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.PresheafPresentability
import all HigherToposTheory.Chapter6.ColimitStableSubcategoryTopoi
import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter7.SmallProObjects

/-!
# Small cofiltered presentations of pro-spaces

The construction preceding
[HTT Remark 7.1.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=734)
uses small cofiltered diagrams of spaces. A sufficiently large compact rank
makes a small model of the compact objects into a finite-limit category.
An accessible left exact functor restricts to an Ind-object on its opposite.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LeftExactInfinityCategories HigherToposTheory.LiteralAccessibleFunctorDetermination
open LeanFormalizations.Quasicategories (IsKappaSmall quasicategory_op quasicategory_ulift_iff)
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private abbrev compactSpaceObjects (κ : Cardinal.{u}) :=
  kappaCompactObjects.{u + 1, u, u} spaces.{u} κ

private theorem exists_finiteLimitCompactRank {F : spaces.{u} ⟶ spaces.{u}}
    (hF : IsAccessibleFunctor.{u} F) :
    ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} F τ ∧
      IsStableUnderFiniteLimits (fun x : spaces.{u}.HomotopyCategory ↦
        IsKappaCompactObject.{u + 1, u, u} τ (HomotopyCategory.objEquiv x)) := by
  obtain ⟨κ, hκ⟩ := hF
  obtain ⟨M, hMq, e, he⟩ := isAccessibleQuasicategory_spaces.{u}.exists_smallModel_kappaCompactObjects κ
  let : M.Quasicategory := hMq
  let : (L.obj M).Quasicategory := (quasicategory_ulift_iff M).2 hMq
  let : FunctorToTypes.Small.{u} (L.obj M) := fun _ ↦ small_of_injective ULift.down_injective
  obtain ⟨τ, hτ, hlt, hsharp, hMτ⟩ :=
    FunctorAccessibility.exists_sharpCardinalForSmallShape (L.obj M) hκ.isRegular
  refine ⟨τ, ((isSmallKappaContinuous_iff_isKappaContinuousOfSize F κ).2 hκ).of_le hτ hlt.le, ?_⟩
  intro K _ q hq hBase
  exact IsKappaCompactObject.of_isLimitDiagram_of_isKappaAccessibleQuasicategory
    (isKappaAccessibleQuasicategory_spaces hκ.isRegular) hτ
    (hκ.isRegular.aleph0_le.trans_lt hlt) hsharp
    ⟨L.obj M, inferInstance, e, hMτ, he⟩
    (hasCardinalLT_of_finite K.N κ hκ.isRegular.aleph0_le) q hq hBase

set_option backward.isDefEq.respectTransparency false in
private theorem finiteLimitCompactStage {τ : Cardinal.{u}}
    (hτ : IsStableUnderFiniteLimits (fun x : spaces.{u}.HomotopyCategory ↦
      IsKappaCompactObject.{u + 1, u, u} τ (HomotopyCategory.objEquiv x))) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory)
      (e : L.obj A ⟶ (compactSpaceObjects τ : SSet.{u + 1})),
      categoricalEquivalences e ∧ AdmitsFiniteColimits A.op ∧
        IsLeftExact (e ≫ (compactSpaceObjects τ).ι) := by
  obtain ⟨A, hA, e, he⟩ := isAccessibleQuasicategory_spaces.{u}.exists_smallModel_kappaCompactObjects τ
  let : A.Quasicategory := hA
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 hA
  let : (compactSpaceObjects τ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (L.obj A).op.Quasicategory := quasicategory_op
  let : (compactSpaceObjects τ : SSet.{u + 1}).op.Quasicategory := quasicategory_op
  have hfin := hτ.admitsFiniteColimits_op admitsFiniteColimits_op_spaces
  have hLift : AdmitsFiniteColimits (L.obj A.op) :=
    (RTopPullbacks.admitsFiniteColimits_iff_of_categoricalEquivalences
      ((SSet.categoricalEquivalences_op_iff e).2 he)).2 hfin
  exact ⟨A, hA, e, he, admitsFiniteColimits_of_uliftFunctor hLift,
    isLeftExact_comp (isLeftExact_of_categoricalEquivalences he)
      (hτ.isLeftExact_ι admitsFiniteColimits_op_spaces)⟩

private abbrev valueLift := SSet.uliftFunctor.{u + 2, u + 1}

set_option backward.isDefEq.respectTransparency false in
private theorem presheavesValueLift_pre {A B : SSet.{u + 1}} (j : A ⟶ B) :
    valueLift.map ((MonoidalClosed.pre (opFunctor.map j)).app spaces.{u}) ≫ presheavesValueLift A =
      presheavesValueLift B ≫ (MonoidalClosed.pre (valueLift.map (opFunctor.map j))).app spaces.{u + 1} := by
  unfold presheavesValueLift
  rw [← Category.assoc, simplicialULiftExpComparison_pre, Category.assoc, Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem coherentSmallYonedaRestriction {A : SSet.{u}} [A.Quasicategory]
    (j : L.obj A ⟶ spaces.{u}.op) (hj : SimplicialMap.IsFullyFaithful j) :
    AreHomotopic
      (j ≫ spacesCorepresentableFamily.{u} ≫
        (MonoidalClosed.pre (opFunctor.map j ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom)).app spaces.{u})
      (printedYonedaEmbedding A) := by
  let D := spaces.{u}.op
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : D.Quasicategory := quasicategory_op
  let Y := locallySmallYonedaEmbedding D spacesOp_locallySmall
  have hpre :
      spacesCorepresentableFamily.{u} ≫
        (MonoidalClosed.pre (opFunctor.map j ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom)).app spaces.{u} =
      Y ≫ (MonoidalClosed.pre (opFunctor.map j)).app spaces.{u} := by
    unfold spacesCorepresentableFamily Y
    rw [Category.assoc, ← NatTrans.comp_app, ← pre_map]
    simp [D]
  rw [hpre]
  apply areHomotopic_of_uliftFunctor_map
  apply areHomotopic_of_comp_presheavesValueLift (L.obj A)
  simp only [Functor.map_comp, Category.assoc, presheavesValueLift_pre]
  have hY := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D spacesOp_locallySmall
  change AreHomotopic (valueLift.map Y ≫ presheavesValueLift D) (printedYonedaEmbedding D) at hY
  have h := (hY.comp_right ((MonoidalClosed.pre (valueLift.map (opFunctor.map j))).app spaces.{u + 1})).comp_left (valueLift.map j)
  exact h.trans ((areHomotopic_printedYonedaEmbedding_of_isFullyFaithful hj).symm.trans
    (areHomotopic_printedYonedaEmbedding_ulift A))

set_option backward.isDefEq.respectTransparency false in
private theorem smallYonedaRestriction {A : SSet.{u}} [A.Quasicategory]
    (j : L.obj A ⟶ spaces.{u}) (hj : SimplicialMap.IsFullyFaithful j) :
    AreHomotopic
      (opFunctor.map j ≫ spacesCorepresentableFamily.{u} ≫
        (MonoidalClosed.pre j).app spaces.{u} ≫ (functorsIsoPresheavesOp A).hom)
      (printedYonedaEmbedding A.op) := by
  let : A.op.Quasicategory := quasicategory_op
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have h := coherentSmallYonedaRestriction (A := A.op) (opFunctor.map j)
    (SimplicialMap.isFullyFaithful_op hj)
  have he : opFunctor.map (opFunctor.map j) ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom =
      L.map (opFunctorCompOpFunctorIso.app A).hom ≫ j := by
    exact (opFunctorCompOpFunctorIso.hom.naturality j)
  rw [he, pre_map, NatTrans.comp_app] at h
  have hIso : (functorsIsoPresheavesOp A).hom =
      (MonoidalClosed.pre (L.map (opFunctorCompOpFunctorIso.app A).hom)).app spaces.{u} := rfl
  rw [hIso]
  simpa only [Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
private theorem continuous_colimit_of_corepresentables {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (d : K ⟶ spaces.{u}.op)
    (hd : ∀ k, IsKappaCompactObject.{u + 1, u, u} κ (opObjEquiv (d.app (op ⦋0⦌) k)))
    (q : simplicialRightCone K ⟶ (ihom spaces.{u}).obj spaces.{u})
    (hbase : simplicialRightConeDiagram.app K ≫ q = d ≫ spacesCorepresentableFamily.{u})
    (hq : IsColimitDiagram q) :
    IsSmallKappaContinuous.{u + 1, u, u}
      ((functionSpaceVertexEquiv _ _).symm (colimitConeApex q)) κ := by
  refine ⟨(isKappaAccessibleQuasicategory_spaces hκ).1, inferInstance, ?_⟩
  intro J _ hJ c hc
  refine isColimitDiagram_comp_of_pointwise c q
    (fun x ↦ (isColimitDiagram_functorSpaces_iff q).1 hq _) fun k ↦ ?_
  rw [hbase]
  have h := spacesCorepresentableFamily_corepresented (d.app (op ⦋0⦌) k)
  exact (h.isColimitDiagram_compactTestCone_iff c).1 ((hd k).2 hJ c hc)

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_corepresentableColimit_restrict {A : SSet.{u}} [A.Quasicategory]
    (j : L.obj A ⟶ spaces.{u}) (hj : SimplicialMap.IsFullyFaithful j)
    {K : SSet.{u}} (p : K ⟶ A.op) (F : spaces.{u} ⟶ spaces.{u})
    (q : simplicialRightCone (L.obj K) ⟶ (ihom spaces.{u}).obj spaces.{u})
    (hqbase : simplicialRightConeDiagram.app (L.obj K) ≫ q =
      (L.map p ≫ opFunctor.map j) ≫ spacesCorepresentableFamily.{u})
    (hq : IsColimitDiagram q)
    (r : simplicialRightCone (L.obj K) ⟶ printedPresheaves A.op)
    (hp : simplicialRightConeDiagram.app (L.obj K) ≫ r = L.map p ≫ printedYonedaEmbedding A.op)
    (hr : IsColimitDiagram r) (htip : colimitConeApex r = presheafOpOfFunctor (j ≫ F)) :
    AreHomotopic (j ≫ (functionSpaceVertexEquiv _ _).symm (colimitConeApex q)) (j ≫ F) := by
  let : FunctorToTypes.Small.{u} (L.obj K) := fun _ ↦ small_of_injective ULift.down_injective
  let G := (functionSpaceVertexEquiv _ _).symm (colimitConeApex q)
  let r₀ := (functorsIsoPresheavesOp A).hom
  let R := (MonoidalClosed.pre j).app spaces.{u} ≫ r₀
  have hqR : IsColimitDiagram (q ≫ R) := by
    have hp' : IsColimitDiagram (q ≫ (MonoidalClosed.pre j).app spaces.{u}) :=
      isColimitDiagram_spaceFamily_pre j hq
    rw [← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso r₀) _).2 hp'
  have hSameBase : AreHomotopic (simplicialRightConeDiagram.app (L.obj K) ≫ q ≫ R)
      (simplicialRightConeDiagram.app (L.obj K) ≫ r) := by
    rw [hp, ← Category.assoc, hqbase]
    simpa only [R, r₀, Category.assoc] using (smallYonedaRestriction j hj).comp_left (L.map p)
  have hGx : colimitConeApex (q ≫ R) = presheafOpOfFunctor (j ≫ G) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app (L.obj K) ≫ q ≫ R) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    change R.app (op ⦋0⦌) (colimitConeApex q) = _
    have hGv : colimitConeApex q = functionSpaceVertexEquiv _ _ G :=
      (Equiv.apply_symm_apply _ _).symm
    rw [hGv]
    change (functorsIsoPresheavesOp A).hom.app (op ⦋0⦌)
      (((MonoidalClosed.pre j).app spaces.{u}).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ G)) = _
    rw [functionSpaceVertexEquiv_pre]
  have hIso := nonempty_iso_colimitConeApex_of_areHomotopic_base hqR hr
    (by simpa only [Category.assoc] using hSameBase)
  rw [hGx, htip] at hIso
  let ff := (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso r₀)).ordinary.some
  have hMap (H : L.obj A ⟶ spaces.{u}) :
      (mapHomotopyCategory r₀).obj (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ H)) =
        HomotopyCategory.mk (presheafOpOfFunctor H) := rfl
  obtain ⟨i⟩ := hIso
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨ff.preimageIso (eqToIso (hMap _) ≪≫ i ≪≫ eqToIso (hMap _).symm)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_compactStage {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{u}} {F G : spaces.{u} ⟶ spaces.{u}}
    (hG : IsSmallKappaContinuous.{u + 1, u, u} G κ)
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ)
    (e : L.obj A ⟶ (compactSpaceObjects κ : SSet.{u + 1})) (he : categoricalEquivalences e)
    (h : AreHomotopic ((e ≫ (compactSpaceObjects κ).ι) ≫ G) ((e ≫ (compactSpaceObjects κ).ι) ≫ F)) :
    AreHomotopic G F := by
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (compactSpaceObjects κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  apply areHomotopic_of_areHomotopic_restrict_kappaCompact_of_isIndKappaAccessible
    (isIndKappaAccessible_spaces hF.domain.isRegular) hG hF
  -- The small compact model is equivalent to the full subcategory.
  obtain ⟨v, _, hv⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hv' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hv
  have h₁ := hv'.comp_right ((compactSpaceObjects κ).ι ≫ G)
  have h₂ := hv'.comp_right ((compactSpaceObjects κ).ι ≫ F)
  simp only [Category.id_comp] at h₁ h₂
  exact (h₁.symm.trans (by simpa only [Category.assoc] using h.comp_left v)).trans h₂

set_option backward.isDefEq.respectTransparency false in
private theorem exists_small_corepresentableCocone {F : spaces.{u} ⟶ spaces.{u}}
    {κ : Cardinal.{u}} (hF : IsProSpace F) (hκF : IsSmallKappaContinuous.{u + 1, u, u} F κ)
    {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A.op)
    (e : L.obj A ⟶ (compactSpaceObjects κ : SSet.{u + 1})) (he : categoricalEquivalences e)
    (hlex : IsLeftExact (e ≫ (compactSpaceObjects κ).ι)) :
    ∃ (K : SSet.{u}) (d : L.obj K ⟶ spaces.{u}.op)
      (q : simplicialRightCone (L.obj K) ⟶ (ihom spaces.{u}).obj spaces.{u}),
      IsKappaFiltered K Cardinal.aleph0.{u} ∧
      simplicialRightConeDiagram.app (L.obj K) ≫ q = d ≫ spacesCorepresentableFamily.{u} ∧
      IsColimitDiagram q ∧ colimitConeApex q = functionSpaceVertexEquiv _ _ F := by
  let : A.op.Quasicategory := quasicategory_op
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (compactSpaceObjects κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let j := e ≫ (compactSpaceObjects κ).ι
  have hj : SimplicialMap.IsFullyFaithful j := AccessibleLocalization.isFullyFaithful_comp
    (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences he)
    (isFullyFaithful_fullSubcategory_ι _)
  let x := presheafOpOfFunctor (j ≫ F)
  have hx : IsIndObject A.op Cardinal.aleph0.{u} x :=
    (isIndObject_op_iff_isLeftExact hA (j ≫ F)).2 (isLeftExact_comp hlex hF.isLeftExact)
  obtain ⟨K, p, r, hK, hp, hr, htip⟩ :=
    (isIndObject_iff_exists_filteredYonedaColimit Cardinal.isRegular_aleph0 x).1 hx
  let : FunctorToTypes.Small.{u} (L.obj K) := fun _ ↦ small_of_injective ULift.down_injective
  let d : L.obj K ⟶ spaces.{u}.op := L.map p ≫ opFunctor.map j
  obtain ⟨q, hqbase, hq⟩ := exists_colimitDiagram_functorSpaces (d ≫ spacesCorepresentableFamily.{u})
  let G := (functionSpaceVertexEquiv _ _).symm (colimitConeApex q)
  have hG : IsSmallKappaContinuous.{u + 1, u, u} G κ := by
    refine continuous_colimit_of_corepresentables hκF.domain.isRegular d (fun k ↦ ?_) q hqbase hq
    change IsKappaCompactObject.{u + 1, u, u} κ (j.app (op ⦋0⦌) ((L.map p).app (op ⦋0⦌) k))
    exact (mem_fullSubcategory_obj_zero _ _).1 (e.app (op ⦋0⦌) ((L.map p).app (op ⦋0⦌) k)).property
  have hGF : AreHomotopic G F := areHomotopic_of_compactStage hG hκF e he
    (areHomotopic_corepresentableColimit_restrict j hj p F q hqbase hq r hp hr htip)
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hGF
  obtain ⟨hIso⟩ := hGF
  have hGv : functionSpaceVertexEquiv _ _ G = q.app (op ⦋0⦌) (simplicialRightConeVertex (L.obj K)) :=
    Equiv.apply_symm_apply _ _
  let : (functorSimplicialSet spaces.{u} spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨s, hs, hst, hsb⟩ := LocalEquivalences.exists_colimitCone_with_apex q hq
    (functionSpaceVertexEquiv _ _ F) (hIso.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk hGv))
  exact ⟨K, d, s, hK, hsb.trans hqbase, hs, hst⟩

/-- The mapping functor of an original pro-space is the colimit of the covariant
corepresentables of a small cofiltered space diagram. -/
theorem exists_filteredCorepresentableCocone {F : spaces.{u} ⟶ spaces.{u}} (hF : IsProSpace F) :
    ∃ (K : SSet.{u}) (d : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u}.op)
      (q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ (ihom spaces.{u}).obj spaces.{u}),
      IsKappaFiltered K Cardinal.aleph0.{u} ∧
      simplicialRightConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj K) ≫ q = d ≫ spacesCorepresentableFamily.{u} ∧
      IsColimitDiagram q ∧ colimitConeApex q = functionSpaceVertexEquiv _ _ F := by
  obtain ⟨κ, hκF, hκ⟩ := exists_finiteLimitCompactRank hF.isAccessible
  obtain ⟨A, hA, e, he, hfin, hex⟩ := finiteLimitCompactStage hκ
  let : A.Quasicategory := hA
  exact exists_small_corepresentableCocone hF hκF hfin e he hex

/-- A presentation of a Book pro-space by a small cofiltered diagram of actual spaces.
The diagram of pro-spaces is induced by the coherent representable embedding. -/
structure CofilteredProSpacePresentation (x : proSpaces.{u} _⦋0⦌) where
  /-- The cofiltered index lives in the universe of small spaces. -/
  index : SSet.{u}
  /-- Cofilteredness in the variance of the space diagram. -/
  filteredOpposite : IsKappaFiltered index.op Cardinal.aleph0.{u}
  /-- The stages and transitions as a single simplicial map into spaces. -/
  diagram : (SSet.uliftFunctor.{u + 1, u}).obj index ⟶ spaces.{u}
  /-- The actual cone in the pro-space quasicategory. -/
  cone : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj index) ⟶ proSpaces.{u}
  /-- The cone restricts to the entire representable diagram. -/
  cone_base : simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{u + 1, u}).obj index) ≫ cone =
    diagram ≫ spacesToProSpaces
  /-- The supplied pro-space is its vertex. -/
  cone_apex : cone.app (op ⦋0⦌)
    (simplicialLeftConeVertex ((SSet.uliftFunctor.{u + 1, u}).obj index)) = x
  /-- The cone satisfies the limit universal property in the original pro-space quasicategory. -/
  isLimit : IsLimitDiagram cone

set_option backward.isDefEq.respectTransparency false in
/-- Every original pro-space has a small cofiltered presentation by spaces, as used in the
construction preceding HTT Remark 7.1.6.15. -/
theorem exists_cofilteredProSpacePresentation (x : proSpaces.{u} _⦋0⦌) :
    Nonempty (CofilteredProSpacePresentation x) := by
  obtain ⟨F, hF, rfl⟩ := exists_eq_proVertex x
  obtain ⟨K, d, q, hK, hq, hcol, htip⟩ := exists_filteredCorepresentableCocone hF
  obtain ⟨c, hc, hlim, hcpt⟩ := exists_limitDiagram_of_corepresentableCocone d q hq hcol hF htip
  exact ⟨⟨K.op, (isKappaFiltered_iff_of_iso (opFunctorCompOpFunctorIso.app K) _).2 hK,
    opFunctor.map d ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom, c, hc, hcpt, hlim⟩⟩

/-- A choice of a small cofiltered presentation of the given pro-space. -/
def cofilteredProSpacePresentation (x : proSpaces.{u} _⦋0⦌) : CofilteredProSpacePresentation x :=
  (exists_cofilteredProSpacePresentation x).some

end

end HigherToposTheory.ToposShape
