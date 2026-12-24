module

public import HigherToposTheory.Chapter5.AccessibleFunctorFiberTransport
public import HigherToposTheory.Chapter5.IndDensityClassifierComparison
public import HigherToposTheory.Chapter5.CompactYonedaInInd
import all HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import all HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import all HigherToposTheory.Chapter4.PointedSectionSpaces

/-!
# Small slices of original functor categories in the Ind model

The labels of a cone on a simplex of the actual generator functor category
are fixed at its vertices by the base simplex and the tip. Two successive
transpositions identify those labels in the value universe of spaces.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (functionSpaceDiagramPoint)
open scoped CategoryTheory.MonoidalCategory Simplicial

universe u v

namespace HigherToposTheory.FunctorAccessibility

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem small_fixed_functor_cones
    {O K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} O] [FunctorToTypes.Small.{u} K]
    (j : C ⟶ (ihom O).obj spaces.{u}) [Mono j] (n : ℕ)
    (b : (Δ[n] : SSet.{u + 1}) ⟶ (ihom K).obj C) (p : (Δ[0] : SSet.{u + 1}) ⟶ (ihom K).obj C) :
    Small.{u} {c : simplicialRightCone (Δ[n] : SSet.{u + 1}) ⟶ (ihom K).obj C //
      simplicialRightConeDiagram.app (Δ[n] : SSet.{u + 1}) ≫ c = b ∧
      simplicialRightConePoint.app (Δ[n] : SSet.{u + 1}) ≫ c = p} := by
  classical
  let T := (Δ[n] : SSet.{u + 1})
  let R := simplicialRightCone T
  let Q := {c : R ⟶ (ihom K).obj C //
    simplicialRightConeDiagram.app T ≫ c = b ∧ simplicialRightConePoint.app T ≫ c = p}
  by_cases hQ : Nonempty Q
  · let c₀ := Classical.choice hQ
    let : FunctorToTypes.Small.{u} R := fun d ↦
      small_of_injective (((simplicialJoinStdIso.{u + 1} n 0).app d).toEquiv.injective)
    let : FunctorToTypes.Small.{u} (K ⊗ R) := fun d ↦ inferInstanceAs (Small.{u} (K.obj d × R.obj d))
    let : FunctorToTypes.Small.{u} (O ⊗ (K ⊗ R)) :=
      fun d ↦ inferInstanceAs (Small.{u} (O.obj d × (K ⊗ R).obj d))
    have hc (c : Q) (y : R _⦋0⦌) : c.val.app (op ⦋0⦌) y = c₀.val.app (op ⦋0⦌) y := by
      rcases simplicialJoin_vertex_mem_range T (Δ[0] : SSet.{u + 1}) y with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (c.property.1.trans c₀.property.1.symm) (op ⦋0⦌)) z
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (c.property.2.trans c₀.property.2.symm) (op ⦋0⦌)) z
    let G (c : Q) : O ⊗ (K ⊗ R) ⟶ spaces.{u} := uncurry (uncurry c.val ≫ j)
    let f : (O ⊗ (K ⊗ R)) _⦋0⦌ → spaces.{u} _⦋0⦌ := (G c₀).app (op ⦋0⦌)
    let := small_maps_to_spaces_fixed_vertices f
    let encode (c : Q) : {g : O ⊗ (K ⊗ R) ⟶ spaces.{u} //
        ∀ x : (O ⊗ (K ⊗ R)) _⦋0⦌, g.app (op ⦋0⦌) x = f x} :=
      ⟨G c, fun ⟨s, k, y⟩ ↦ by
        change (G c).app (op ⦋0⦌) (s, (k, y)) = (G c₀).app (op ⦋0⦌) (s, (k, y))
        dsimp only [G]
        rw [uncurry_app_vertex, uncurry_app_vertex]
        change (evalAtVertex s spaces).app (op ⦋0⦌)
            (j.app (op ⦋0⦌) ((uncurry c.val).app (op ⦋0⦌) (k, y))) =
          (evalAtVertex s spaces).app (op ⦋0⦌)
            (j.app (op ⦋0⦌) ((uncurry c₀.val).app (op ⦋0⦌) (k, y)))
        rw [uncurry_app_vertex, uncurry_app_vertex, hc]⟩
    apply small_of_injective (f := encode)
    intro c c' h
    apply Subtype.ext
    apply uncurry_injective
    apply (cancel_mono j).1
    exact uncurry_injective (congrArg Subtype.val h)
  · let : IsEmpty Q := not_nonempty_iff.mp hQ
    exact small_of_injective (f := fun _ : Q ↦ PUnit.unit) fun c _ _ ↦ isEmptyElim c

set_option backward.isDefEq.respectTransparency false in
/-- The literal comma over a functor in a subcategory of presheaves
is degreewise small when the parameter and generator have small degrees. -/
theorem degreewiseSmall_joinDiagramComma_of_monoToPresheaves
    {O K B C : SSet.{u + 1}} [FunctorToTypes.Small.{u} O] [FunctorToTypes.Small.{u} K]
    [FunctorToTypes.Small.{u} B]
    (j : C ⟶ (ihom O).obj spaces.{u}) [Mono j] (i : B ⟶ C) (F : K ⟶ C) :
    FunctorToTypes.Small.{u} (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)) := by
  rintro ⟨⟨n⟩⟩
  let D := (ihom K).obj B
  let J := (ihom K).map i
  let p := functionSpaceDiagramPoint F
  let π := simplicialOvercategoryProjection p
  let S := joinComma J p
  let T := (Δ[n] : SSet.{u + 1})
  let : FunctorToTypes.Small.{u} D := degreewiseSmall_functorSimplicialSet K B
  let : Small.{u} (D _⦋n⦌) := ‹FunctorToTypes.Small.{u} D› (op ⦋n⦌)
  let E (b : D _⦋n⦌) := {c : simplicialRightCone T ⟶ (ihom K).obj C //
    simplicialRightConeDiagram.app T ≫ c = SSet.yonedaEquiv.symm b ≫ J ∧
    simplicialRightConePoint.app T ≫ c = p}
  let (b : D _⦋n⦌) : Small.{u} (E b) := small_fixed_functor_cones j n _ p
  let encode (z : S _⦋n⦌) : Σ b, E b := by
    let az : T ⟶ S := SSet.yonedaEquiv.symm z
    let b := (pullback.snd π J).app (op ⦋n⦌) z
    let w := simplicialOvercategoryHomEquiv p T (az ≫ pullback.fst π J)
    refine ⟨b, w.val, ?_, w.property⟩
    change simplicialJoinInl T Δ[0] ≫ w.val = _
    rw [← simplicialOvercategoryProjection_homEquiv, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.yonedaEquiv_symm_comp]
  apply small_of_injective (f := encode)
  intro z z' h
  have h₀ : (encode z).1 = (encode z').1 := congrArg Sigma.fst h
  have h₁ : (encode z).2.val = (encode z').2.val :=
    congrArg (fun p : Σ b, E b ↦ p.2.val) h
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · exact (simplicialOvercategoryHomEquiv p T).injective (Subtype.ext h₁)
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h₀

/-- The comma for the literal printed Ind-Yoneda inclusion and the original
parameter has small degrees in the value universe. -/
theorem degreewiseSmall_joinDiagramComma_printedIndYoneda {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (F : K ⟶ (indObjects A κ : SSet.{u + 1})) :
    FunctorToTypes.Small.{u} (joinComma ((ihom K).map (printedIndYoneda A hκ)) (functionSpaceDiagramPoint F)) := by
  let (B : SSet.{u}) : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj B) := fun d ↦
    small_of_injective (ULift.down_injective : Function.Injective (ULift.down : ULift.{u + 1} (B.obj d) → B.obj d))
  exact degreewiseSmall_joinDiagramComma_of_monoToPresheaves (indObjects A κ).ι (printedIndYoneda A hκ) F

/-- Shrinking the literal Ind-Yoneda functor comma gives a small model
whose universe lift is isomorphic to that original comma. -/
theorem exists_smallModel_joinDiagramComma_printedIndYoneda {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (F : K ⟶ (indObjects A κ : SSet.{u + 1})) :
    ∃ B : SSet.{u}, Nonempty ((SSet.uliftFunctor.{u + 1, u}).obj B ≅
      joinComma ((ihom K).map (printedIndYoneda A hκ)) (functionSpaceDiagramPoint F)) := by
  let D := joinComma ((ihom K).map (printedIndYoneda A hκ)) (functionSpaceDiagramPoint F)
  let : FunctorToTypes.Small.{u} D := degreewiseSmall_joinDiagramComma_printedIndYoneda hκ F
  exact ⟨FunctorToTypes.shrink.{u} D, ⟨simplicialShrinkLiftIso D⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_indColimit_over {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} {J : SSet.{u + 1}}
    (d : J ⟶ (indObjects A κ : SSet.{u + 1}))
    (c : simplicialRightCone J ⟶ printedPresheaves A)
    (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ (indObjects A κ).ι)
    (hc : IsColimitDiagram c)
    (hApex : IsIndObject A κ (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c))) :
    ∃ b : simplicialRightCone J ⟶ (indObjects A κ : SSet.{u + 1}),
      simplicialRightConeDiagram.app J ≫ b = d ∧ b ≫ (indObjects A κ).ι = c ∧ IsColimitDiagram b := by
  let i := (indObjects A κ).ι
  let P : ObjectProperty (printedPresheaves A).HomotopyCategory :=
    fun F ↦ IsIndObject A κ (SSet.HomotopyCategory.objEquiv F)
  let x : (indObjects A κ : SSet.{u + 1}) _⦋0⦌ :=
    ⟨_, (mem_indObjects_obj_zero _ _ _).2 hApex⟩
  have htip : simplicialRightConePoint.app J ≫ c = SSet.const x ≫ i := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  have hrange : Subcomplex.range c ≤ fullSubcategory (printedPresheaves A) P := by
    apply simplicialJoin_range_le_fullSubcategory
    · change Subcomplex.range (simplicialRightConeDiagram.app J ≫ c) ≤ _
      rw [hbase]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
    · change Subcomplex.range (simplicialRightConePoint.app J ≫ c) ≤ _
      rw [htip]
      exact (Subfunctor.range_comp_le _ _).trans (by rw [Subfunctor.range_ι])
  let b : simplicialRightCone J ⟶ (indObjects A κ : SSet.{u + 1}) := Subcomplex.lift c hrange
  have hb : b ≫ i = c := Subcomplex.lift_ι _ _
  have hbBase : simplicialRightConeDiagram.app J ≫ b = d :=
    (cancel_mono i).1 (by rw [Category.assoc, hb, hbase])
  refine ⟨b, hbBase, hb, ?_⟩
  let a := (simplicialUndercategoryVertexEquiv d).symm ⟨b, hbBase⟩
  have ha : IsInfinityColimit d a := by
    apply isInfinityColimit_of_fullSubcategory P d a
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    have he : (simplicialUndercategoryVertexEquiv d a).val = b :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    rw [he]
    exact hb.symm ▸ hc
  simpa only [isInfinityColimit_iff_isColimitDiagram, a, Equiv.apply_symm_apply] using ha

/-- The Book's relative small-colimit hypothesis holds in the printed
Ind-subcategory, with the original value and cardinal universes. -/
theorem hasSmallKappaFilteredColimits_indObjects (A : SSet.{u}) [A.Quasicategory]
    (κ : Cardinal.{v}) : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u}
      (indObjects A κ : SSet.{u + 1}) κ := by
  intro L _ hL p
  obtain ⟨c, hb, hc⟩ := exists_colimitDiagram_functorSpaces (p ≫ (indObjects A κ).ι)
  obtain ⟨b, hb', _, hcol⟩ := exists_indColimit_over p c hb hc
    ((mem_indObjects_obj_zero _ _ _).1 (mem_indObjects_colimitApex hL p c hb hc))
  exact ⟨b, hb', hcol⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual density cone lifts through the printed Ind inclusion and ends
at the original Ind vertex. Its literal density index is small and filtered. -/
theorem exists_filteredDensityCone_printedIndYoneda {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : (indObjects A κ : SSet.{u + 1}) _⦋0⦌) :
    let J := printedYonedaDensityIndex A x.val
    IsKappaFiltered J κ ∧ FunctorToTypes.Small.{u} J ∧
      ∃ c : simplicialRightCone J ⟶ (indObjects A κ : SSet.{u + 1}),
        simplicialRightConeDiagram.app J ≫ c =
          printedYonedaDensityProjection A x.val ≫ printedIndYoneda A hκ ∧
        simplicialRightConePoint.app J ≫ c = SSet.const x ∧
        c ≫ (indObjects A κ).ι = printedYonedaDensityCone A x.val ∧ IsColimitDiagram c := by
  let J := printedYonedaDensityIndex A x.val
  let c := printedYonedaDensityCone A x.val
  let i := (indObjects A κ).ι
  let d := printedYonedaDensityProjection A x.val ≫ printedIndYoneda A hκ
  have hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ i := by
    rw [printedYonedaDensityCone_diagram, Category.assoc, printedIndYoneda_ι]
  have htip : simplicialRightConePoint.app J ≫ c = SSet.const x ≫ i := by
    rw [printedYonedaDensityCone_apex, SSet.const_comp]
    rfl
  have hx : IsIndObject A κ x.val := (mem_indObjects_obj_zero _ _ _).1 x.property
  have hApex : IsIndObject A κ (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c)) := by
    rw [printedYonedaDensityCone_apex, SSet.yonedaEquiv_const]
    exact hx
  obtain ⟨b, hbBase, hb, hcol⟩ := exists_indColimit_over d c hbase
    (isColimitDiagram_printedYonedaDensityCone A x.val) hApex
  have hbTip : simplicialRightConePoint.app J ≫ b = SSet.const x :=
    (cancel_mono i).1 (by rw [Category.assoc, hb, htip])
  exact ⟨hx.isKappaFiltered_printedYonedaDensityIndex,
    printedYonedaDensityIndex_degreewiseSmall _ _, b, hbBase, hbTip, hb, hcol⟩

set_option backward.isDefEq.respectTransparency false in
/-- A small model of the generator subcategory gives a cofinal small
presentation of the original functor comma. The index maps to the original
comma by the two literal pullback projections. -/
theorem exists_smallCofinal_joinDiagramComma_of_smallModel
    {O K B D C : SSet.{u + 1}} [FunctorToTypes.Small.{u} O] [FunctorToTypes.Small.{u} K]
    [FunctorToTypes.Small.{u} B] [B.Quasicategory] [D.Quasicategory] [C.Quasicategory]
    (j : C ⟶ (ihom O).obj spaces.{u}) [Mono j] (i : D ⟶ C) (F : K ⟶ C)
    (g : B ⟶ D) (hg : categoricalEquivalences g) {τ : Cardinal.{v}}
    (hFilter : IsKappaFiltered (joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)) τ)
    (hColim : IsColimitDiagram (joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F))) :
    let S := joinComma ((ihom K).map i) (functionSpaceDiagramPoint F)
    ∃ (T : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} T) (r : T ⟶ S),
      IsKappaFiltered T τ ∧ IsCofinal r ∧
        IsColimitDiagram (simplicialRightConeFunctor.map r ≫
          joinCommaCone ((ihom K).map i) (functionSpaceDiagramPoint F)) := by
  let p := functionSpaceDiagramPoint F
  let π := simplicialOvercategoryProjection p
  let i' := (ihom K).map i
  let g' := (ihom K).map g
  let f' := (ihom K).map (g ≫ i)
  let T := joinComma f' p
  have hEq : f' = g' ≫ i' := Functor.map_comp _ _ _
  let r : T ⟶ joinComma i' p := pullback.lift (pullback.fst π f') (pullback.snd π f' ≫ g') (by
    rw [Category.assoc, ← hEq, pullback.condition])
  have hπ := quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection p)
  let : T.Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback π f') hπ).1
  let : (joinComma i' p).Quasicategory := hFilter.1
  have hr : categoricalEquivalences r :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback π f').flip (IsPullback.of_hasPullback π i').flip hπ hπ
      ((Category.comp_id _).trans hEq) (by simp)
      (hg.ihom_map K) (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
      (pullback.lift_snd _ _ _) ((pullback.lift_fst _ _ _).trans (Category.comp_id _).symm)
  have hcof : IsCofinal r :=
    isCofinal_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hr)
  exact ⟨T, degreewiseSmall_joinDiagramComma_of_monoToPresheaves j (g ≫ i) F, r,
    (isKappaFiltered_iff_of_categoricalEquivalence hr).2 hFilter, hcof,
    (hcof.isColimitDiagram_reindex_iff _).2 hColim⟩

/-- Pointwise colimits on the original functor quasicategory with
relative small indexing shapes. -/
theorem hasSmallKappaFilteredColimits_functorInd (A : SSet.{u}) [A.Quasicategory]
    (K : SSet.{u + 1}) (κ : Cardinal.{v}) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u}
      ((ihom K).obj (indObjects A κ : SSet.{u + 1})) κ := by
  let : (indObjects A κ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  intro L _ hL d
  exact exists_colimitDiagram_functorSimplicialSet d (fun x ↦
    hasSmallKappaFilteredColimits_indObjects A κ hL (d ≫ evalAtVertex x _))

end

end HigherToposTheory.FunctorAccessibility
