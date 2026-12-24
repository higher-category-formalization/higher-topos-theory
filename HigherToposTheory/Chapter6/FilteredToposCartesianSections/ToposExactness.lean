module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.ContinuousFunctorLimits
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.FunctorFilteredColimits
public import HigherToposTheory.Chapter7.LeftExactFilteredColimits

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactObjectRetracts
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter6.ProductInfinityTopos
import all HigherToposTheory.Chapter7.FunctorFilteredColimits

/-!
# Exactness, small limits, compactness, and right-adjoint accessibility in ∞-topoi

This submodule establishes the ∞-topos exactness and accessibility properties used in the proof of
HTT Proposition 6.3.3.3 (`FilteredToposCartesianSections`):

1. **Small limits** (`IsInfinityTopos.exists_limitDiagram_small`,
   `IsInfinityTopos.admitsSmallLimits`): every ∞-topos admits all `u`-small limits.
2. **HTT Example 7.3.4.7** (`IsInfinityTopos.hasLeftExactFilteredColimits`): filtered colimits in
   any ∞-topos are left exact.
3. **Exchange of `τ`-filtered colimits and `τ`-small limits**
   (`IsInfinityTopos.isColimitDiagram_vertex_of_isLimitDiagram`): for any regular cardinal `τ` at
   least the accessibility cardinal of an ∞-topos `Y`, `τ`-filtered colimits commute with
   `τ`-small limits in `Y`.
4. **Object compactness** (`IsInfinityTopos.exists_isKappaCompactObject`): every object of an
   ∞-topos is `τ`-compact for some regular cardinal `τ : Cardinal.{u}`.
5. **Accessibility of right adjoints**
   (`IsInfinityTopos.exists_isKappaContinuousOfSize_rightAdjoint`): every right adjoint
   `G : Y₁ ⟶ Y₂` between ∞-topoi preserves small `τ`-filtered colimits for some regular cardinal
   `τ : Cardinal.{u}`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_op)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u v w

namespace HigherToposTheory.FilteredToposCartesianSections

noncomputable section

/-! ### Helper lemmas for `IsKappaContinuousOfSize` and `IsInfinityTopos` -/

/-- Monotonicity of `IsKappaContinuousOfSize` in the regular cardinal `κ`. -/
theorem isKappaContinuousOfSize_of_le {C D : SSet.{v}} {F : C ⟶ D}
    {κ τ : Cardinal.{u}} (hF : IsKappaContinuousOfSize F κ) (hτ : τ.IsRegular) (h : κ ≤ τ) :
    IsKappaContinuousOfSize F τ where
  sourceQuasicategory := hF.sourceQuasicategory
  targetQuasicategory := hF.targetQuasicategory
  isRegular := hτ
  exists_colimit hK d := hF.exists_colimit (IsKappaFiltered.of_le hK hF.isRegular h) d
  preserves_colimit hK c hc := hF.preserves_colimit (IsKappaFiltered.of_le hK hF.isRegular h) c hc

set_option backward.isDefEq.respectTransparency false in
/-- Composition of `κ`-continuous functors is `κ`-continuous. -/
theorem isKappaContinuousOfSize_comp {C D E : SSet.{v}} {F : C ⟶ D} {G : D ⟶ E}
    {κ : Cardinal.{u}} (hF : IsKappaContinuousOfSize F κ) (hG : IsKappaContinuousOfSize G κ) :
    IsKappaContinuousOfSize (F ≫ G) κ where
  sourceQuasicategory := hF.sourceQuasicategory
  targetQuasicategory := hG.targetQuasicategory
  isRegular := hF.isRegular
  exists_colimit hK d := hF.exists_colimit hK d
  preserves_colimit hK c hc := by
    rw [← Category.assoc]
    exact hG.preserves_colimit hK (c ≫ F) (hF.preserves_colimit hK c hc)

/-- A functor homotopic to a `κ`-continuous functor is `κ`-continuous. -/
theorem isKappaContinuousOfSize_of_areHomotopic {C D : SSet.{v}} {F G : C ⟶ D}
    {κ : Cardinal.{u}} (hF : IsKappaContinuousOfSize F κ) (h : AreHomotopic F G) :
    IsKappaContinuousOfSize G κ where
  sourceQuasicategory := hF.sourceQuasicategory
  targetQuasicategory := hF.targetQuasicategory
  isRegular := hF.isRegular
  exists_colimit hK d := hF.exists_colimit hK d
  preserves_colimit hK c hc := by
    let : C.Quasicategory := hF.sourceQuasicategory
    let : D.Quasicategory := hF.targetQuasicategory
    exact (isColimitDiagram_iff_of_areHomotopic (h.comp_left c)).1 (hF.preserves_colimit hK c hc)

/-- Conversion between `IsKappaContinuousOfSize` and `IsSmallKappaContinuous`. -/
theorem isKappaContinuousOfSize_iff_isSmallKappaContinuous {C D : SSet.{v}} {F : C ⟶ D}
    {κ : Cardinal.{u}} :
    IsKappaContinuousOfSize F κ ↔ IsSmallKappaContinuous.{v, u, u} F κ := by
  constructor
  · intro h
    exact ⟨⟨h.sourceQuasicategory, h.isRegular, fun hK d ↦ h.exists_colimit hK d⟩,
      h.targetQuasicategory, fun hK c hc ↦ h.preserves_colimit hK c hc⟩
  · intro h
    exact ⟨h.domain.quasicategory, h.codomain, h.domain.isRegular,
      fun hK d ↦ h.domain.exists_colimit hK d, fun hK c hc ↦ h.preserves_colimit hK c hc⟩

/-- Monotonicity of `IsKappaCompactObject` in the regular cardinal `κ`. -/
theorem isKappaCompactObject_of_le {C : SSet.{v}} {κ τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ) {x : C _⦋0⦌}
    (hx : IsKappaCompactObject.{v, u, w} κ x) :
    IsKappaCompactObject.{v, u, w} τ x :=
  ⟨⟨hx.1.quasicategory, hτ, fun hK d ↦ hx.1.exists_colimit (IsKappaFiltered.of_le hK hx.1.isRegular hκτ) d⟩,
    fun hK c hc ↦ hx.2 (IsKappaFiltered.of_le hK hx.1.isRegular hκτ) c hc⟩

set_option backward.isDefEq.respectTransparency false in
/-- Unpack an `IsInfinityTopos.{u, u + 1} Y` directly into a presentation by `printedPresheaves C`. -/
theorem exists_printedPresheaf_presentation {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory)
      (L : printedPresheaves C ⟶ Y) (R : Y ⟶ printedPresheaves C),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L ∧
      ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize R κ := by
  let : Y.Quasicategory := hY.quasicategory
  have hYCol : AdmitsSmallColimits.{u, u + 1} Y :=
    HigherToposTheory.IsInfinityTopos.admitsSmallColimits.{u, u + 1} hY
  obtain ⟨C, hC, L₀, R₀, hAdj₀, hR₀, hL₀, κ, hκ₀⟩ := hY
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} (printedPresheaves C)
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := hκ₀.sourceQuasicategory
  let : (printedPresheaves C).Quasicategory := inferInstance
  let L : printedPresheaves C ⟶ Y := e.inv ≫ L₀
  let R : Y ⟶ printedPresheaves C := R₀ ≫ e.hom
  have hAdjE : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (e.inv_hom_id ▸ AreHomotopic.refl _) (e.hom_inv_id ▸ AreHomotopic.refl _)
  have hAdj : IsQuasicategoryLeftAdjoint L R :=
    isQuasicategoryLeftAdjoint_comp e.inv L₀ e.hom R₀ hAdjE hAdj₀
  have hR : SimplicialMap.IsFullyFaithful R :=
    hR₀.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
  have hL : IsLeftExact L :=
    (isLeftExact_of_isIso e.inv).comp hL₀
  have hRκ : IsKappaContinuousOfSize R κ := by
    refine ⟨inferInstance, inferInstance, hκ₀.isRegular,
      fun hK d ↦ hYCol d,
      fun hK c hc ↦ ?_⟩
    rw [show c ≫ R = (c ≫ R₀) ≫ e.hom from (Category.assoc c R₀ e.hom).symm]
    refine (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) (c ≫ R₀)).2 ?_
    exact hAdj₀.isColimitDiagram_comp_right hR₀ (hκ₀.exists_colimit hK)
      (hκ₀.preserves_colimit hK) c hc
  exact ⟨C, hC, L, R, hAdj, hR, hL, κ, hRκ⟩

/-! ### 1. Small limits in an ∞-topos -/

/-- Every ∞-topos admits limits of all `u`-small simplicial shapes. -/
theorem IsInfinityTopos.exists_limitDiagram_small {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (d : K ⟶ Y) :
    ∃ c : simplicialLeftCone K ⟶ Y,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c := by
  let : Y.Quasicategory := hY.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, -⟩ := exists_printedPresheaf_presentation hY
  exact ReflectiveTargetLimits.exists_target_limit hAdj hR
    (fun b ↦ (exists_limitAndColimitDiagrams_presheaves b).1) d

set_option backward.isDefEq.respectTransparency false in
/-- Every ∞-topos admits all `u`-small limits (`AdmitsSmallColimits.{u} Y.op`). -/
theorem IsInfinityTopos.admitsSmallLimits {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    AdmitsSmallColimits.{u, u + 1} Y.op := by
  let : Y.Quasicategory := hY.quasicategory
  let : Y.op.Quasicategory := quasicategory_op
  intro K _ d
  let : FunctorToTypes.Small.{u} K.op := fun n ↦
    small_of_injective (SSet.opObjEquiv (X := K) (n := n)).injective
  let eK : K.op.op ≅ K := SSet.opFunctorCompOpFunctorIso.app K
  let d' : K.op ⟶ Y := SSet.opEquivalence.fullyFaithfulFunctor.preimage (eK.hom ≫ d)
  have hd' : SSet.opFunctor.map d' = eK.hom ≫ d :=
    SSet.opEquivalence.fullyFaithfulFunctor.map_preimage (eK.hom ≫ d)
  obtain ⟨q, hqBase, hqLim⟩ := IsInfinityTopos.exists_limitDiagram_small hY d'
  let c' : simplicialRightCone K ⟶ Y.op :=
    simplicialRightConeFunctor.map eK.inv ≫ oppositeLimitConeDiagram q
  have hc'Col : IsColimitDiagram c' :=
    ((isCofinal_of_isIso eK.inv).isColimitDiagram_reindex_iff _).2
      ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hqLim)
  have hc'Base : simplicialRightConeDiagram.app K ≫ c' = d := by
    dsimp only [c', oppositeLimitConeDiagram]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app K.op.op),
      simplicialLeftConeOpIso_inv_diagram, ← SSet.opFunctor.map_comp, hqBase, hd',
      Iso.inv_hom_id_assoc]
  exact ⟨c', hc'Base, hc'Col⟩

/-! ### 2. Filtered colimits in an ∞-topos are left exact (HTT Example 7.3.4.7) -/

private theorem areHomotopic_ihom_map {I C D : SSet.{v}} [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) :
    AreHomotopic ((ihom I).map f) ((ihom I).map g) := by
  let J := SSet.coherentIso.{v}
  let : J.KanComplex := coherentIso_kanComplex
  let : ((ihom I).obj D).Quasicategory := functorSimplicialSet_quasicategory I D
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  let K : ((ihom I).obj C) ⊗ J ⟶ (ihom I).obj D :=
    curry ((α_ I ((ihom I).obj C) J).inv ≫ (MonoidalClosed.uncurry (𝟙 ((ihom I).obj C)) ▷ J) ≫ H)
  have hK (x : J _⦋0⦌) :
      CartesianMonoidalCategory.lift (𝟙 ((ihom I).obj C)) (SSet.const x) ≫ K =
        (ihom I).map (CartesianMonoidalCategory.lift (𝟙 C) (SSet.const x) ≫ H) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_ihom_map]
    simp only [← Category.assoc]
    congr 1
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
    ⟨K, (hK _).trans (congrArg (ihom I).map h₀), (hK _).trans (congrArg (ihom I).map h₁)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 7.3.4.7.** Filtered colimits in any ∞-topos are left exact. -/
theorem IsInfinityTopos.hasLeftExactFilteredColimits {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    HasLeftExactFilteredColimits.{u + 1, u} Y := by
  let : Y.Quasicategory := hY.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, hL, -⟩ := exists_printedPresheaf_presentation hY
  let P := printedPresheaves C
  let : P.Quasicategory := inferInstance
  have hPFin : AdmitsFiniteColimits P.op := by
    refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ ?_
    obtain ⟨c, hc, hLim⟩ := (exists_limitAndColimitDiagrams_presheaves d).1
    refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨c, hc⟩, ?_⟩
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  have hPFilt : HasLeftExactFilteredColimits.{u + 1, u} P :=
    FunctorFilteredColimits.hasLeftExactFilteredColimits_functorCategory _ spaces.{u}
      admitsFiniteColimits_op_spaces FunctorFilteredColimits.hasLeftExactFilteredColimits_spaces
  have hYFin : AdmitsFiniteColimits Y.op := hY.admitsFiniteColimits_op
  intro I _ hI
  obtain ⟨M⟩ := hPFilt I hI
  obtain ⟨s, hs⟩ := exists_colimitDiagramSection_of_colimits (K := I) (X := Y)
    fun d : I ⟶ Y ↦ HigherToposTheory.IsInfinityTopos.admitsSmallColimits.{u, u + 1} hY d
  let J := simplicialRightCone I
  let : ((ihom I).obj Y).Quasicategory := functorSimplicialSet_quasicategory I Y
  let : ((ihom I).obj P).Quasicategory := functorSimplicialSet_quasicategory I P
  -- Compare `colimitFunctorFromSection s` with `(ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L`.
  let g : (ihom I).obj Y ⟶ (ihom J).obj Y :=
    (ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I P).ι ≫ (ihom J).map L
  let r : J ⟶ (ihom ((ihom I).obj Y)).obj Y := transposeFamily g
  have hr (x : ((ihom I).obj Y) _⦋0⦌) : IsColimitDiagram (r ≫ evalAtVertex x Y) := by
    dsimp only [r, g]
    rw [transposeFamily_apply, ← diagramVertexEquiv_eq]
    have hx : functorSimplicialSetVertexEquiv J Y
        (((ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I P).ι ≫ (ihom J).map L).app (op ⦋0⦌) x) =
        functorSimplicialSetVertexEquiv J P
          (((ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I P).ι).app (op ⦋0⦌) x) ≫ L := by
      exact (vertexEquiv_post (A := J)
        (((ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I P).ι).app (op ⦋0⦌) x) L).symm
    change IsColimitDiagram (functorSimplicialSetVertexEquiv J Y
      (((ihom I).map R ≫ M.chooseCone ≫ (colimitDiagrams I P).ι ≫ (ihom J).map L).app (op ⦋0⦌) x))
    rw [hx]
    exact hAdj.isColimitDiagram_comp _
      ((mem_colimitDiagrams_vertex _).1 (M.chooseCone.app (op ⦋0⦌) (((ihom I).map R).app (op ⦋0⦌) x)).property)
  have hbase : transposeFamily (simplicialRightConeDiagram.app I ≫ r) = (ihom I).map (R ≫ L) := by
    rw [transposeFamily_pre, transposeFamily_twice]
    dsimp only [g]
    have hnat : (ihom J).map L ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app Y =
        (MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app P ≫ (ihom I).map L :=
      ((MonoidalClosed.pre (simplicialRightConeDiagram.app I)).naturality L).symm
    have hres : (colimitDiagrams I P).ι ≫ (MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app P =
        colimitDiagramRestriction I P := colimitDiagramRestriction_eq.symm
    rw [Category.assoc, Category.assoc, Category.assoc, hnat, ← Category.assoc (colimitDiagrams I P).ι,
      hres, ← Category.assoc M.chooseCone, M.restrict_chooseCone,
      Category.id_comp, ← CategoryTheory.Functor.map_comp]
  have hApex1 : AreHomotopic (g ≫ evalAtVertex (coneApex I) Y)
      ((ihom I).map (R ≫ L) ≫ colimitFunctorFromSection s) := by
    have h := areHomotopic_apex_transpose hs r hr
    rw [hbase, colimitConeApex_eq_app_coneApex, ← transposeFamily_apply, transposeFamily_twice] at h
    exact h
  have hApex2 : AreHomotopic ((ihom I).map (R ≫ L) ≫ colimitFunctorFromSection s)
      (colimitFunctorFromSection s) := by
    have hRL : AreHomotopic ((ihom I).map (R ≫ L)) (𝟙 ((ihom I).obj Y)) := by
      have h1 := areHomotopic_ihom_map (I := I) (hAdj.areHomotopic_counit hR)
      rwa [CategoryTheory.Functor.map_id] at h1
    simpa only [Category.id_comp] using hRL.comp_right (colimitFunctorFromSection s)
  have hApexEq : g ≫ evalAtVertex (coneApex I) Y =
      (ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, Category.assoc, ihom_map_comp_evalAtVertex,
      ← Category.assoc (colimitDiagrams I P).ι, ← Category.assoc M.chooseCone,
      ← colimitFunctor_eq_apex M.chooseCone]
  have hHom : AreHomotopic ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L)
      (colimitFunctorFromSection s) :=
    hApexEq ▸ hApex1.trans hApex2
  have hRLeft : IsLeftExact ((ihom I).map R) := by
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteLimits_functor I Y hYFin) _).2 fun K _ q hq ↦ ?_
    refine (isFiniteLimitDiagram_functor_iff hPFin _).2 fun i ↦ ?_
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    exact hAdj.isLimitDiagram_comp _ ((isFiniteLimitDiagram_functor_iff hYFin q).1 hq i)
  have hCompLeft : IsLeftExact ((ihom I).map R ≫ colimitFunctorFromSection M.chooseCone ≫ L) :=
    hRLeft.comp (M.leftExact.comp hL)
  refine ⟨⟨s, hs, ?_⟩⟩
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteLimits_functor I Y hYFin) _).2 fun K _ q hq ↦ ?_
  exact (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left q)).1
    ((isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteLimits_functor I Y hYFin) _).1 hCompLeft K q hq)

/-! ### 3. Exchange of `τ`-filtered colimits and `τ`-small limits in an ∞-topos -/

set_option backward.isDefEq.respectTransparency false in
/-- In an ∞-topos `Y` presented by a `κ`-continuous right adjoint `R : Y ⟶ printedPresheaves C`,
for every regular cardinal `τ ≥ κ`, `τ`-filtered colimits commute with `τ`-small limits in `Y`. -/
theorem isColimitDiagram_vertex_of_isLimitDiagram_of_presentation
    {Y : SSet.{u + 1}} [Y.Quasicategory] {C : SSet.{u}}
    {L : printedPresheaves C ⟶ Y} {R : Y ⟶ printedPresheaves C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    {τ : Cardinal.{u}} (hRτ : IsKappaContinuousOfSize R τ)
    {K M : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u} M]
    (hK : IsKappaFiltered K τ) (hM : HasCardinalLT M.N τ)
    (q : simplicialLeftCone M ⟶ (ihom (simplicialRightCone K)).obj Y)
    (hq : ∀ x : (simplicialRightCone K) _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex x Y))
    (hc : ∀ m : M _⦋0⦌, IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) Y).symm
        (q.app (op ⦋0⦌) (leftConeBaseVertex m)))) :
    IsColimitDiagram
      ((functionSpaceVertexEquiv (simplicialRightCone K) Y).symm
        (q.app (op ⦋0⦌) (simplicialLeftConeVertex M))) := by
  let P := printedPresheaves C
  let : P.Quasicategory := inferInstance
  let cApex : simplicialRightCone K ⟶ Y :=
    (functionSpaceVertexEquiv (simplicialRightCone K) Y).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex M))
  have hApexR : IsColimitDiagram (cApex ≫ R) := by
    refine (isColimitDiagram_functorSpaces_iff (cApex ≫ R)).2 fun a ↦ ?_
    let F : Y ⟶ spaces.{u} := R ≫ evalAtVertex a spaces.{u}
    let q' : simplicialLeftCone M ⟶ (ihom (simplicialRightCone K)).obj spaces.{u} :=
      q ≫ (ihom (simplicialRightCone K)).map F
    have hvertex (v : (simplicialLeftCone M) _⦋0⦌) :
        (functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm (q'.app (op ⦋0⦌) v) =
          (functionSpaceVertexEquiv (simplicialRightCone K) Y).symm (q.app (op ⦋0⦌) v) ≫ F := by
      dsimp only [q']
      change (functionSpaceVertexEquiv (simplicialRightCone K) spaces.{u}).symm
        (((ihom (simplicialRightCone K)).map F).app (op ⦋0⦌) (q.app (op ⦋0⦌) v)) = _
      exact (vertexEquiv_post (A := simplicialRightCone K) (q.app (op ⦋0⦌) v) F)
    have hRes := hK.isColimitDiagram_vertex_of_isLimitDiagram hM q'
      (fun x ↦ by
        dsimp only [q', F]
        rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
        have h1 : IsLimitDiagram ((q ≫ evalAtVertex x Y) ≫ R) := hAdj.isLimitDiagram_comp _ (hq x)
        rw [← Category.assoc]
        exact (isLimitDiagram_functor_iff ((q ≫ evalAtVertex x Y) ≫ R) (fun b ↦ by
          obtain ⟨c, hcb, _, hcl⟩ := exists_limitDiagram_spaces (K := M)
            ((simplicialLeftConeDiagram.app M ≫ (q ≫ evalAtVertex x Y) ≫ R) ≫
              evalAtVertex b spaces.{u})
          exact ⟨c, hcb, hcl⟩)).1 h1 a)
      (fun m ↦ by
        rw [hvertex (leftConeBaseVertex m)]
        dsimp only [F]
        rw [← Category.assoc]
        exact (isColimitDiagram_functorSpaces_iff _).1 (hRτ.preserves_colimit hK _ (hc m)) a)
    rw [hvertex (simplicialLeftConeVertex M)] at hRes
    simpa only [cApex, F, Category.assoc] using hRes
  have hApexRL : IsColimitDiagram ((cApex ≫ R) ≫ L) := hAdj.isColimitDiagram_comp _ hApexR
  have hHom : AreHomotopic ((cApex ≫ R) ≫ L) cApex := by
    rw [Category.assoc]
    simpa only [Category.comp_id] using (hAdj.areHomotopic_counit hR).comp_left cApex
  exact (isColimitDiagram_iff_of_areHomotopic hHom).1 hApexRL

/-! ### 4. Every object of an ∞-topos is `τ`-compact for some regular cardinal `τ` -/

private theorem isKappaCompactObject_of_isCompletelyCompact {C : SSet.{u + 1}}
    {κ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    {x : C _⦋0⦌} (hx : IsCompletelyCompact.{u, u + 1} x) :
    IsKappaCompactObject.{u + 1, u, u} κ x := by
  let : C.Quasicategory := hC.quasicategory
  refine ⟨hC, fun hK c hc ↦ ?_⟩
  apply (compactTestCone_iff_geometric x c).2
  have hz := (zigzag_pullback c (fixedSource_zigzag_pointUnder x)).geometric_restriction_iff
    (simplicialRightConeDiagram.app _)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hz
  exact hz.1 (hx c hc)

set_option backward.isDefEq.respectTransparency false in
/-- Every object of an ∞-topos `Y` is `τ`-compact for some regular cardinal `τ : Cardinal.{u}`. -/
theorem IsInfinityTopos.exists_isKappaCompactObject {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) (y : Y _⦋0⦌) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ IsKappaCompactObject.{u + 1, u, u} τ y := by
  let : Y.Quasicategory := hY.quasicategory
  obtain ⟨C, _, L, R, hAdj, hR, _, κ, hRκ⟩ := exists_printedPresheaf_presentation hY
  let P := printedPresheaves C
  let : P.Quasicategory := inferInstance
  let Py : P _⦋0⦌ := R.app (op ⦋0⦌) y
  let J : SSet.{u + 1} := printedYonedaDensityIndex C Py
  let : FunctorToTypes.Small.{u} J := printedYonedaDensityIndex_degreewiseSmall C Py
  have : Small.{u} J.N := small_of_injective (β := Σ n : ℕ, J _⦋n⦌)
    (f := fun x ↦ ⟨x.dim, x.simplex⟩) fun x y h ↦ by
      rw [SSet.N.ext_iff]
      exact congrArg (fun p : Σ n : ℕ, J _⦋n⦌ ↦ (SSet.S.mk p.2 : J.S)) h
  let μ : Cardinal.{u} := max κ (Cardinal.mk (Shrink.{u} J.N))
  let τ : Cardinal.{u} := Order.succ (max Cardinal.aleph0 μ)
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκτ : κ ≤ τ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  have hJlt : HasCardinalLT J.N τ := by
    rw [hasCardinalLT_iff_of_equiv (equivShrink.{u} J.N), hasCardinalLT_iff_cardinal_mk_lt]
    exact ((le_max_right κ _).trans (le_max_right Cardinal.aleph0 _)).trans_lt (Order.lt_succ _)
  have hPCol : HasSmallKappaFilteredColimits.{u + 1, u, u} P τ :=
    ⟨inferInstance, hτReg, fun _ d ↦ (exists_limitAndColimitDiagrams_presheaves d).2⟩
  have hPyCompact : IsKappaCompactObject.{u + 1, u, u} τ Py := by
    have hApex := IsKappaCompactObject.of_isColimitDiagram_smallCardinal hPCol hJlt
      (printedYonedaDensityCone C Py) (isColimitDiagram_printedYonedaDensityCone C Py)
      (fun k ↦ by
        rw [densityCone_vertex C Py k]
        exact isKappaCompactObject_of_isCompletelyCompact hPCol
          (isCompletelyCompact_printedYonedaVertex _))
    have hApexEq : colimitConeApex (printedYonedaDensityCone C Py) = Py := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ printedYonedaDensityCone C Py) = Py
      rw [printedYonedaDensityCone_apex C Py, SSet.yonedaEquiv_const]
    exact hApexEq ▸ hApex
  have hRτ : IsKappaContinuousOfSize R τ := isKappaContinuousOfSize_of_le hRκ hτReg hκτ
  have hLRyCompact : IsKappaCompactObject.{u + 1, u, u} τ (L.app (op ⦋0⦌) Py) :=
    hAdj.isKappaCompactObject_image (isKappaContinuousOfSize_iff_isSmallKappaContinuous.1 hRτ)
      hPyCompact
  -- `L (R y) ≅ y` in `Y.HomotopyCategory`, so `y` is a retract of `L (R y)`.
  have hRL : AreHomotopic (R ≫ L) (𝟙 Y) := hAdj.areHomotopic_counit hR
  obtain ⟨e⟩ := hRL
  let e₀ := (SSet.mapHomotopyCategory (evalAtVertex y Y)).mapIso e
  have hLhs : (SSet.mapHomotopyCategory (evalAtVertex y Y)).obj
      (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv Y Y).symm (R ≫ L))) =
      HomotopyCategory.mk (L.app (op ⦋0⦌) Py) := by
    rw [mapHomotopyCategory_obj_mk, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      evalAtVertex_app_functionSpaceVertexEquiv]
    rfl
  have hRhs : (SSet.mapHomotopyCategory (evalAtVertex y Y)).obj
      (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv Y Y).symm (𝟙 Y))) =
      HomotopyCategory.mk y := by
    rw [mapHomotopyCategory_obj_mk, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      evalAtVertex_app_functionSpaceVertexEquiv]
    rfl
  let hIso : HomotopyCategory.mk y ≅ HomotopyCategory.mk (L.app (op ⦋0⦌) Py) :=
    eqToIso hRhs.symm ≪≫ e₀.symm ≪≫ eqToIso hLhs
  exact ⟨τ, hτReg, hLRyCompact.of_retract ⟨hIso.hom, hIso.inv, hIso.hom_inv_id⟩⟩

/-! ### 5. Every right adjoint between ∞-topoi is accessible -/

private theorem isColimitDiagram_evalAtVertex_iff_compactTestCone
    {Y₁ : SSet.{u + 1}} [Y₁.Quasicategory] {C₂ : SSet.{u}}
    {F' : printedPresheaves C₂ ⟶ Y₁} {G' : Y₁ ⟶ printedPresheaves C₂}
    (hAdj' : IsQuasicategoryLeftAdjoint F' G')
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ Y₁) (a : C₂ _⦋0⦌) :
    IsColimitDiagram ((c ≫ G') ≫ evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}) ↔
      IsColimitDiagram (compactTestCone (F'.app (op ⦋0⦌) (printedYonedaVertex a)) c) := by
  let ev := evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}
  let T := Over.mk pointedSpacesProjection.{u}
  have hz1 : LeftFibrationCovariantZigzag
      ((Over.pullback (c ≫ G')).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (printedYonedaVertex a) : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C₂))))
      ((Over.pullback ((c ≫ G') ≫ ev)).obj T) :=
    Relation.EqvGen.trans _ _ _
      (zigzag_pullback (c ≫ G') (printedYonedaEvaluation_corepresentable a))
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp (c ≫ G') ev).app T).symm
        (leftFibration_pullback leftFibrations_pointedSpacesProjection ((c ≫ G') ≫ ev)))
  have h1 := hz1.geometric_restriction_iff (simplicialRightConeDiagram.app K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at h1
  have h2 := (adjunctionSliceComparison hAdj' (printedYonedaVertex a) c).geometric_restriction_iff
    (simplicialRightConeDiagram.app K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at h2
  exact (isColimitDiagram_iff_geometric_pointedBaseInclusion ((c ≫ G') ≫ ev)).trans
    (h1.symm.trans (h2.symm.trans (compactTestCone_iff_geometric _ c).symm))

set_option backward.isDefEq.respectTransparency false in
/-- Every right adjoint `G : Y₁ ⟶ Y₂` between ∞-topoi is accessible: there exists a regular
cardinal `τ : Cardinal.{u}` such that `G` preserves all `u`-small `τ`-filtered colimits. -/
theorem IsInfinityTopos.exists_isKappaContinuousOfSize_rightAdjoint
    {Y₁ Y₂ : SSet.{u + 1}} (hY₁ : IsInfinityTopos.{u, u + 1} Y₁)
    (hY₂ : IsInfinityTopos.{u, u + 1} Y₂) {F : Y₂ ⟶ Y₁} {G : Y₁ ⟶ Y₂}
    (hAdj : IsQuasicategoryLeftAdjoint F G) :
    ∃ τ : Cardinal.{u}, IsKappaContinuousOfSize G τ := by
  let : Y₁.Quasicategory := hY₁.quasicategory
  let : Y₂.Quasicategory := hY₂.quasicategory
  obtain ⟨C₂, _, L₂, R₂, hAdj₂, hR₂, _, κ₂, hR₂κ⟩ := exists_printedPresheaf_presentation hY₂
  let F' : printedPresheaves C₂ ⟶ Y₁ := L₂ ≫ F
  let G' : Y₁ ⟶ printedPresheaves C₂ := G ≫ R₂
  have hAdj' : IsQuasicategoryLeftAdjoint F' G' :=
    isQuasicategoryLeftAdjoint_comp L₂ F R₂ G hAdj₂ hAdj
  choose τa hτaReg hτaComp using fun a : C₂ _⦋0⦌ ↦
    IsInfinityTopos.exists_isKappaCompactObject hY₁ (F'.app (op ⦋0⦌) (printedYonedaVertex a))
  let τ : Cardinal.{u} := Order.succ (max Cardinal.aleph0 (max κ₂ (⨆ a : C₂ _⦋0⦌, τa a)))
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hτa_le (a : C₂ _⦋0⦌) : τa a ≤ τ :=
    (le_ciSup (Cardinal.bddAbove_of_small) a).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (Order.le_succ _)))
  refine ⟨τ, inferInstance, inferInstance, hτReg,
    fun _ d ↦ HigherToposTheory.IsInfinityTopos.admitsSmallColimits.{u, u + 1} hY₁ d,
    fun hK c hc ↦ ?_⟩
  have hCG' : IsColimitDiagram (c ≫ G') := by
    refine (isColimitDiagram_functorSpaces_iff (c ≫ G')).2 fun s ↦ ?_
    obtain ⟨s', rfl⟩ := ULift.up_surjective s
    obtain ⟨a, rfl⟩ := SSet.opObjEquiv.symm.surjective s'
    change IsColimitDiagram ((c ≫ G') ≫ evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u})
    rw [isColimitDiagram_evalAtVertex_iff_compactTestCone hAdj' c a]
    exact (isKappaCompactObject_of_le hτReg (hτa_le a) (hτaComp a)).2 hK c hc
  have hCGL : IsColimitDiagram ((c ≫ G') ≫ L₂) := hAdj₂.isColimitDiagram_comp _ hCG'
  have hHom : AreHomotopic ((c ≫ G') ≫ L₂) (c ≫ G) := by
    have h1 : (c ≫ G') ≫ L₂ = (c ≫ G) ≫ (R₂ ≫ L₂) := by
      dsimp only [G']; simp only [Category.assoc]
    rw [h1]
    simpa only [Category.comp_id] using (hAdj₂.areHomotopic_counit hR₂).comp_left (c ≫ G)
  exact (isColimitDiagram_iff_of_areHomotopic hHom).1 hCGL

end

end HigherToposTheory.FilteredToposCartesianSections
