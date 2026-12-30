module

public import HigherToposTheory.Chapter7.CoherentHypercoverCofiltered
public import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CofinalPushouts
import HigherToposTheory.Chapter5.FilteredContractible
public import HigherToposTheory.Chapter1.FullSubcategory
import HigherToposTheory.Chapter4.RightAnodyneJoins
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

public import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import all HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter7.CoherentSpaceSheaves
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# The bounded coherent hypercover index

The full subcomplex on decoded representatives is small in the site universe.
Its inclusion after lifting is initial for inverse diagrams, and its opposite is
cofinal for mapping-space colimits. Both comparisons preserve and reflect the
limit or colimit property at the original cone or cocone point.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (IsLeftCofinal IsKappaSmall isKappaSmall_aleph0_iff
   leftAnodyneExtensions_le_anodyneExtensions leftAnodyneExtensions_simplicialJoinInl_point)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HypercoverInitiality

open HypercoverIndex CoherentHypercoverIndex
open scoped HigherToposTheory.HypercoverExInfinity

universe u
noncomputable section

variable {D : SSet.{u}}

/-- Each finite diagram has a left cone with its vertex among the chosen objects. -/
private def HasSelectedCones (P : ObjectProperty D.HomotopyCategory) : Prop :=
  ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ f : K ⟶ D, ∃ c : simplicialLeftCone K ⟶ D,
    simplicialLeftConeDiagram.app K ≫ c = f ∧
      P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c)))

/-- An ambient cone can be moved along an incoming edge at its vertex. -/
private theorem hasSelectedCones_of_refinement [D.Quasicategory]
    (P : ObjectProperty D.HomotopyCategory)
    (hCone : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ f : K ⟶ D,
      ∃ c : simplicialLeftCone K ⟶ D, simplicialLeftConeDiagram.app K ≫ c = f)
    (hRefine : ∀ x : Δ[0] ⟶ D, ∃ e : Δ[1] ⟶ D,
      stdSimplex.δ (0 : Fin 2) ≫ e = x ∧
        P (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)))) :
    HasSelectedCones P := by
  intro K hK f
  obtain ⟨c, hc⟩ := hCone hK f
  let liftVertex := (simplicialOvercategoryHomEquiv f (Δ[0] : SSet.{u})).symm ⟨c, hc⟩
  let π := simplicialOvercategoryProjection f
  obtain ⟨e, he, hsel⟩ := hRefine (liftVertex ≫ π)
  let sq : CommSq liftVertex (stdSimplex.δ (0 : Fin 2)) π e := ⟨he.symm⟩
  have hπ := (isRightFibration_iff_rightFibrations π).1
    (isRightFibration_simplicialOvercategoryProjection f)
  obtain ⟨l⟩ :=
    ((LeanFormalizations.Quasicategories.rightAnodyneExtensions_terminalEndpoint π hπ).sq_hasLift sq).exists_lift
  let c' := simplicialOvercategoryHomEquiv f (Δ[0] : SSet.{u}) (stdSimplex.δ (1 : Fin 2) ≫ l.l)
  refine ⟨c'.val, c'.property, ?_⟩
  have he' : simplicialLeftConePoint.app K ≫ c'.val = stdSimplex.δ (1 : Fin 2) ≫ e := by
    change simplicialJoinInl Δ[0] K ≫ c'.val = _
    rw [← simplicialOvercategoryProjection_homEquiv f (stdSimplex.δ (1 : Fin 2) ≫ l.l)]
    change (stdSimplex.δ (1 : Fin 2) ≫ l.l) ≫ π = _
    rw [Category.assoc, l.fac_right]
  rw [he']
  exact hsel

set_option backward.isDefEq.respectTransparency false in
private theorem exists_commaCone (P : ObjectProperty D.HomotopyCategory) (hP : HasSelectedCones P)
    (d : Δ[0] ⟶ D) {K : SSet.{u}} (hK : K.Finite)
    (f : K ⟶ pullback (fullSubcategory D P).ι (simplicialOvercategoryProjection d)) :
    ∃ g : simplicialLeftCone K ⟶
        pullback (fullSubcategory D P).ι (simplicialOvercategoryProjection d),
      simplicialLeftConeDiagram.app K ≫ g = f := by
  let A := fullSubcategory D P
  let π := simplicialOvercategoryProjection d
  let f₁ := f ≫ pullback.fst A.ι π
  let f₂ := f ≫ pullback.snd A.ι π
  let a := (simplicialOvercategoryHomEquiv d K f₂).val
  have ha : simplicialJoinInr K Δ[0] ≫ a = d :=
    (simplicialOvercategoryHomEquiv d K f₂).property
  have hb : simplicialJoinInl K Δ[0] ≫ a = f₁ ≫ A.ι := by
    rw [← simplicialOvercategoryProjection_homEquiv d f₂]
    simpa only [f₁, f₂, Category.assoc] using
      congrArg (f ≫ ·) (pullback.condition (f := A.ι) (g := π)).symm
  have hfinite : (simplicialJoin K (Δ[0] : SSet.{u})).Finite :=
    (isKappaSmall_aleph0_iff.{u,u} _).1 (IsKappaSmall.join le_rfl
      ((isKappaSmall_aleph0_iff.{u,u} K).2 hK) ((isKappaSmall_aleph0_iff.{u,u} Δ[0]).2 inferInstance))
  obtain ⟨q, hq, hp⟩ := hP hfinite a
  change simplicialJoinInr Δ[0] (simplicialJoin K Δ[0]) ≫ q = a at hq
  let L := simplicialJoin (Δ[0] : SSet.{u}) K
  let e := (simplicialJoinAssocIso (Δ[0] : SSet.{u}) K Δ[0]).hom ≫ q
  let b := simplicialJoinInl L Δ[0] ≫ e
  have hePoint : simplicialJoinInr L Δ[0] ≫ e = d := by
    dsimp only [L, e]
    rw [inr_simplicialJoinAssocIso_hom_assoc, hq, ha]
  have hbBase : simplicialLeftConeDiagram.app K ≫ b = f₁ ≫ A.ι := by
    change (simplicialJoinInr Δ[0] K ≫ simplicialJoinInl L Δ[0]) ≫ e = f₁ ≫ A.ι
    rw [show simplicialJoinInr Δ[0] K ≫ simplicialJoinInl L Δ[0] =
      simplicialJoinInl K Δ[0] ≫ simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] K ×ₘ 𝟙 Δ[0])
      by exact (simplicialJoinInl_naturality _ _).symm]
    dsimp only [e]
    rw [Category.assoc, mapInr_simplicialJoinAssocIso_hom_assoc, hq, hb]
  have hbPoint : simplicialLeftConePoint.app K ≫ b =
      simplicialLeftConePoint.app (simplicialJoin K Δ[0]) ≫ q := by
    change simplicialJoinInl Δ[0] K ≫ simplicialJoinInl L Δ[0] ≫ e = _
    dsimp only [L, e]
    rw [inl_simplicialJoinAssocIso_hom_assoc, ← Category.assoc, simplicialJoinInl_naturality,
      Category.id_comp]
    rfl
  have hRange : Subcomplex.range b ≤ A := by
    apply simplicialJoin_range_le_fullSubcategory P
    · apply range_le_fullSubcategory_of_vertices P
      intro x
      have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        SSet.stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst x
      change P (SSet.HomotopyCategory.mk (((simplicialLeftConePoint.app K ≫ b).app _)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))))
      rw [hbPoint, ← SSet.yonedaEquiv_comp, Category.id_comp]
      exact hp
    · change Subcomplex.range (simplicialLeftConeDiagram.app K ≫ b) ≤ A
      rw [hbBase]
      rintro n _ ⟨x, rfl⟩
      exact (f₁.app n x).property
  let g₁ := Subcomplex.lift b hRange
  let g₂ := (simplicialOvercategoryHomEquiv d L).symm ⟨e, hePoint⟩
  have he : (simplicialOvercategoryHomEquiv d L g₂).val = e :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hg₂ : g₂ ≫ π = b := by
    rw [simplicialOvercategoryProjection_homEquiv, he]
  refine ⟨pullback.lift g₁ g₂ ((Subcomplex.lift_ι _ _).trans hg₂.symm), ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    apply (cancel_mono A.ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact hbBase
  · rw [Category.assoc, pullback.lift_snd]
    apply (simplicialOvercategoryHomEquiv d K).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality]
    change (simplicialJoinBifunctor.map (simplicialJoinInr Δ[0] K ×ₘ 𝟙 Δ[0])) ≫
      (simplicialOvercategoryHomEquiv d L g₂).val = a
    rw [he]
    dsimp only [e]
    rw [mapInr_simplicialJoinAssocIso_hom_assoc, hq]

/-- Initiality uses weak contractibility of the actual point-comma simplicial sets. -/
private theorem isLeftCofinal_of_selectedCones [D.Quasicategory]
    (P : ObjectProperty D.HomotopyCategory) (hP : HasSelectedCones P) :
    IsLeftCofinal (fullSubcategory D P).ι := by
  apply (isLeftCofinal_iff_isWeaklyContractible_pullback _).2
  intro d
  apply isWeaklyContractible_of_finite_factorization
  intro K hK
  obtain ⟨g, hg⟩ := exists_commaCone P hP (SSet.const d) hK K.ι
  refine ⟨simplicialLeftCone K, simplicialLeftConeDiagram.app K, g, ?_, hg⟩
  exact isWeaklyContractible_of_anodyne_vertex (simplicialJoinInl (Δ[0] : SSet.{u}) K)
    (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_simplicialJoinInl_point K))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_boundedCone {D : SSet.{u}} (P : ObjectProperty D.HomotopyCategory)
    (h : HasSelectedCones P) {K : SSet.{u}} (hK : K.Finite)
    (f : K ⟶ (fullSubcategory D P : SSet.{u})) :
    ∃ c : simplicialLeftCone K ⟶ (fullSubcategory D P : SSet.{u}),
      simplicialLeftConeDiagram.app K ≫ c = f := by
  let A := fullSubcategory D P
  obtain ⟨c, hc, hpt⟩ := h hK (f ≫ A.ι)
  have hRange : Subcomplex.range c ≤ A := by
    apply simplicialJoin_range_le_fullSubcategory P
    · apply range_le_fullSubcategory_of_vertices P
      intro x
      have hx : x = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) :=
        SSet.stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      subst x
      change P (SSet.HomotopyCategory.mk (((simplicialLeftConePoint.app K ≫ c).app _)
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))))
      rwa [← SSet.yonedaEquiv_comp, Category.id_comp]
    · change Subcomplex.range (simplicialLeftConeDiagram.app K ≫ c) ≤ A
      rw [hc]
      rintro n _ ⟨x, rfl⟩
      exact (f.app n x).property
  refine ⟨Subcomplex.lift c hRange, (cancel_mono A.ι).1 ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι, hc]

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (H : ObjectClass J X)

/-- Objects obtained by decoding the same-universe bounded representatives. -/
def IsCoded : ObjectProperty (IndexNerve H).HomotopyCategory :=
  fun v ↦ ∃ i : BoundedSplitHypercover.Index J X,
    simplicialNerveVertex (complete (decode H i)) = HomotopyCategory.objEquiv v

abbrev boundedInclusion :=
  (fullSubcategory (IndexNerve H) (IsCoded H)).ι

/-- An actual incoming edge with bounded source, supplied by a refinement arrow over the base. -/
theorem incoming_bounded_edge (x : (Δ[0] : SSet.{u + 1}) ⟶ IndexNerve H) :
    ∃ e : (Δ[1] : SSet.{u + 1}) ⟶ IndexNerve H,
      stdSimplex.δ (0 : Fin 2) ≫ e = x ∧
        IsCoded H (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))) := by
  let a := simplicialNerveVertexEquiv (KanIndex H) (SSet.yonedaEquiv x)
  obtain ⟨i, ⟨r⟩⟩ := exists_bounded_refinement (show Index H from a)
  let edge := simplicialNerveEdge (C := KanIndex H) (show complete (decode H i) ⟶ a from r)
  let e := SSet.yonedaEquiv.symm edge.edge
  refine ⟨e, SSet.yonedaEquiv.injective ?_, ⟨i, ?_⟩⟩
  · rw [stdSimplex.yonedaEquiv_δ_comp, show SSet.yonedaEquiv e = edge.edge from Equiv.apply_symm_apply _ _]
    exact edge.tgt_eq.trans ((simplicialNerveVertexEquiv (KanIndex H)).symm_apply_apply _)
  · change simplicialNerveVertex (complete (decode H i)) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)
    rw [stdSimplex.yonedaEquiv_δ_comp, show SSet.yonedaEquiv e = edge.edge from Equiv.apply_symm_apply _ _]
    exact edge.src_eq.symm

private theorem ambientFiniteCones :
    ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ f : K ⟶ IndexNerve H,
      ∃ c : simplicialLeftCone K ⟶ IndexNerve H, simplicialLeftConeDiagram.app K ≫ c = f := by
  intro K hK f
  let F := SSet.opFunctor.{u + 1}
  let : F.IsEquivalence := inferInstanceAs (SSet.opEquivalence.functor.IsEquivalence)
  let : (IndexNerve H).op.Quasicategory := quasicategory_op
  have hFilt : HigherToposTheory.IsFiltered (IndexNerve H).op :=
    ambient_op_filtered H
  let : K.op.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u + 1,u + 1} _).1
    ((isKappaSmall_op_iff K _).2
      ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u + 1,u + 1} K).2 hK))
  obtain ⟨c, hc⟩ := ((isFiltered_iff _).1 hFilt).2 ‹K.op.Finite› (F.map f)
  let q := F.preimage ((simplicialLeftConeOpIso K).hom ≫ c)
  refine ⟨q, F.map_injective ?_⟩
  rw [F.map_comp, show F.map q = (simplicialLeftConeOpIso K).hom ≫ c from F.map_preimage _,
    ← simplicialLeftConeOpIso_inv_diagram, Category.assoc, Iso.inv_hom_id_assoc, hc]

private theorem selectedCones : HasSelectedCones (IsCoded H) :=
  hasSelectedCones_of_refinement _ (ambientFiniteCones H) (incoming_bounded_edge H)

private abbrev CodedObject :=
  {a : KanIndex H // ∃ i : BoundedSplitHypercover.Index J X, complete (decode H i) = a}

private instance : Small.{u} (CodedObject H) := by
  let label (i : BoundedSplitHypercover.Index J X) : CodedObject H :=
    ⟨complete (decode H i), ⟨i, rfl⟩⟩
  apply small_of_surjective (f := label)
  rintro ⟨a, i, rfl⟩
  exact ⟨i, rfl⟩

private abbrev Domain (n : SimplexCategoryᵒᵖ) :=
  SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))

private def objectLabels (n : SimplexCategoryᵒᵖ)
    (F : (fullSubcategory (IndexNerve H) (IsCoded H) : SSet.{u + 1}).obj n)
    (x : Domain.{u} n) : CodedObject H := by
  let v := SimplexCategory.const ⦋0⦌ n.unop x.as.down
  refine ⟨F.val.obj x, ?_⟩
  obtain ⟨i, hi⟩ := F.property v
  refine ⟨i, ?_⟩
  have eqObj := congrArg (simplicialNerveVertexEquiv (KanIndex H)) hi
  exact eqObj

/-- The full subcomplex of decoded hypercovers is small in every simplicial degree. -/
instance small_bounded : FunctorToTypes.Small.{u}
    (fullSubcategory (IndexNerve H) (IsCoded H) : SSet.{u + 1}) := by
  intro n
  let F := objectLabels H n
  let β := Domain.{u} n → CodedObject H
  let : ∀ b : β, Small.{u} {x // F x = b} := fun b ↦
    small_of_fixed_objects (fun x : {x // F x = b} ↦ x.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun a b x ↦ by
        have e := a.property.trans b.property.symm
        exact congrArg Subtype.val (congrFun e x))
  exact Small.mk ⟨_, ⟨(Equiv.sigmaFiberEquiv F).symm.trans (equivShrink _)⟩⟩

/-- An index living entirely in the site universe. Its lift retains the actual full subcomplex. -/
abbrev SmallBoundedIndex : SSet.{u} :=
  FunctorToTypes.shrink.{u} (fullSubcategory (IndexNerve H) (IsCoded H) : SSet.{u + 1})

def smallIndexIso :
    (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H) ≅
      (fullSubcategory (IndexNerve H) (IsCoded H) : SSet.{u + 1}) :=
  simplicialShrinkLiftIso _

/-- The actual inclusion after presenting the source in the site universe. -/
abbrev smallInclusion : (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex H) ⟶ IndexNerve H :=
  (smallIndexIso H).hom ≫ boundedInclusion H

/-- The bounded full index in the site universe is initial after lifting. -/
theorem coherent_small_initial : IsLeftCofinal (smallInclusion H) := by
  have h₁ := isLeftCofinal_of_selectedCones (IsCoded H) (selectedCones H)
  apply (isLeftCofinal_iff_isCofinal_opFunctor _).2
  change IsCofinal (SSet.opFunctor.map ((smallIndexIso H).hom ≫ boundedInclusion H))
  rw [Functor.map_comp]
  exact (isCofinal_of_isIso _).comp ((isLeftCofinal_iff_isCofinal_opFunctor _).1 h₁)

/-- The opposite inclusion is cofinal for mapping-space colimits. -/
theorem coherent_small_op_cofinal : IsCofinal (SSet.opFunctor.map (smallInclusion H)) :=
  (isLeftCofinal_iff_isCofinal_opFunctor _).1 (coherent_small_initial H)

/-- The bounded index is cofiltered already in the site universe. -/
theorem smallBoundedIndex_op_filtered : HigherToposTheory.IsFiltered (SmallBoundedIndex H).op := by
  let A : SSet.{u + 1} := fullSubcategory (IndexNerve H) (IsCoded H)
  let F := SSet.opFunctor.{u + 1}
  let : F.IsEquivalence := inferInstanceAs (SSet.opEquivalence.functor.IsEquivalence)
  have hSelected := selectedCones H
  let : A.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  let : A.op.Quasicategory := quasicategory_op
  have hFilt : IsKappaFiltered A.op Cardinal.aleph0.{u} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
    intro K hK f
    let κ := Cardinal.aleph0.{u}
    have hFinite : K.op.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff.{u+1,u} _).1
      ((isKappaSmall_op_iff K κ).2 hK)
    let f' := F.preimage (SSet.opFunctorCompOpFunctorIso.hom.app K ≫ f)
    have hf' : F.map f' = SSet.opFunctorCompOpFunctorIso.hom.app K ≫ f := F.map_preimage _
    obtain ⟨c, hc⟩ := exists_boundedCone (IsCoded H) hSelected hFinite f'
    let e := (simplicialLeftConeOpIso K.op).symm
    let i := simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.inv.app K)
    refine ⟨i ≫ e.hom ≫ F.map c, ?_⟩
    rw [← Category.assoc, ← Category.assoc, ← simplicialRightConeDiagram.naturality,
      Category.assoc, Category.assoc]
    change SSet.opFunctorCompOpFunctorIso.inv.app K ≫
      simplicialRightConeDiagram.app K.op.op ≫ (simplicialLeftConeOpIso K.op).inv ≫ F.map c = f
    rw [simplicialLeftConeOpIso_inv_diagram_assoc, ← F.map_comp, hc, hf',
      Iso.inv_hom_id_app_assoc]
  let e := SSet.opFunctor.mapIso (smallIndexIso H)
  have hLift : IsKappaFiltered (SSet.uliftFunctor.{u + 1, u}.obj (SmallBoundedIndex H).op)
      Cardinal.aleph0.{u} := (isKappaFiltered_iff_of_iso e _).2 hFilt
  exact (isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff _ _).1
      ((isKappaFiltered_iff_shared _ _).1 hLift))

/-- Inverse diagrams retain their limit property under the bounded inclusion. -/
theorem inverse_limit_restrict_iff {D : SSet.{u + 1}} [D.Quasicategory]
    (q : simplicialLeftCone (IndexNerve H) ⟶ D) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialLeftConeFunctor.map (smallInclusion H) ≫ q) :=
  isLimitDiagram_restrict_iff_of_op_cofinal (coherent_small_op_cofinal H) q

/-- Restriction to the opposite bounded index preserves and reflects the colimit
of any supplied mapping-space diagram, with the original cocone point. -/
theorem mapping_colimit_restrict_iff {D : SSet.{u + 1}} [D.Quasicategory]
    (q : simplicialRightCone (IndexNerve H).op ⟶ D) :
    IsColimitDiagram q ↔
      IsColimitDiagram (simplicialRightConeFunctor.map (SSet.opFunctor.map (smallInclusion H)) ≫ q) :=
  isColimitDiagram_restrict_iff (coherent_small_op_cofinal H) q

end

end HigherToposTheory.HypercoverInitiality
