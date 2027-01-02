module

public import HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
public import HigherToposTheory.Chapter6.EffectiveGroupoidResolution
public import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import HigherToposTheory.Chapter4.InfinityColimitComparison
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The self-pullback of a coequalizer augmentation

[HTT Proposition 6.1.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=575)
(April 2017, printed pp. 557 and 559–560).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories (mono_inr)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SimplicialObjectRestriction (FaceCospan cospanSquareCorner)

private abbrev IntervalOrder := ULift.{u} (Fin 2)

private def intervalCospan : FaceCospan.{u} ⥤ IntervalOrder.{u} :=
  AsSmall.down ⋙ cospan (homOfLE (show (⟨0⟩ : IntervalOrder.{u}) ≤ ⟨1⟩ by decide))
    (homOfLE (show (⟨0⟩ : IntervalOrder.{u}) ≤ ⟨1⟩ by decide))

/-- The cospan obtained by using the same supplied arrow on each leg. -/
noncomputable def selfPullbackCospanIndex : nerve FaceCospan.{u} ⟶ (Δ[1] : SSet.{u}) :=
  nerveMap intervalCospan ≫ (stdSimplex.isoNerve 1).inv

private noncomputable def augmentationFunctor :
    IntervalOrder.{u} ⥤ (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  ULift.orderIso.monotone.functor ⋙ ComposableArrows.mk₁
    ((AsSmall.up.map (WithInitial.homTo ⦋0⦌)).op)

set_option backward.isDefEq.respectTransparency false in
private theorem augmentationFunctor_nerve :
    (stdSimplex.isoNerve 1).hom ≫ nerveMap augmentationFunctor.{u} =
      augmentedSimplicialObjectAugmentation.{u} := by
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv ((stdSimplex.isoNerve 1).hom ≫ nerveMap augmentationFunctor.{u}) =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ ((AsSmall.up.map (WithInitial.homTo ⦋0⦌)).op) :
        (nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ) _⦋1⦌))
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem selfPullbackCospanIndex_augmentation :
    selfPullbackCospanIndex.{u} ≫ augmentedSimplicialObjectAugmentation =
      nerveMap augmentationCospanFunctor.{u} := by
  rw [selfPullbackCospanIndex, ← augmentationFunctor_nerve, Category.assoc,
    Iso.inv_hom_id_assoc]
  change nerveMap (intervalCospan.{u} ⋙ augmentationFunctor.{u}) = _
  congr 1
  apply CategoryTheory.Functor.ext
  case h_obj => rintro ⟨_ | (_ | _)⟩ <;> rfl
  case h_map =>
    rintro ⟨a⟩ ⟨b⟩ ⟨g⟩
    change WidePullbackShape.Hom a b at g
    cases g with
    | id =>
      change (intervalCospan ⋙ augmentationFunctor).map (𝟙 (AsSmall.up.obj a)) =
        eqToHom _ ≫ augmentationCospanFunctor.map (𝟙 (AsSmall.up.obj a)) ≫ eqToHom _
      simp
    | term k => cases k <;> rfl

/-- The base of the Čech square is the original augmentation used on both legs. -/
theorem augmentationPullbackSquare_base {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ augmentationPullbackSquare V =
      selfPullbackCospanIndex ≫ (augmentedSimplicialObjectAugmentation ≫ V) := by
  rw [augmentationPullbackSquare, ← Category.assoc, augmentationPullbackSquareIndex_inr,
    ← Category.assoc, selfPullbackCospanIndex_augmentation]

private theorem exists_homotopic_extension {A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) [Mono i] (q : B ⟶ C) {b : A ⟶ C} (h : AreHomotopic (i ≫ q) b) :
    ∃ q' : B ⟶ C, i ≫ q' = b ∧ AreHomotopic q q' := by
  exact AreHomotopic.exists_extension_of_mono i q h

private theorem isLimitDiagram_postcomp_iff_of_same_base
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q r : simplicialLeftCone K ⟶ C} (hq : IsLimitDiagram q) (hr : IsLimitDiagram r)
    (h : simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q = simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ r) :
    IsLimitDiagram (q ≫ F) ↔ IsLimitDiagram (r ≫ F) := by
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) K
  let p := i ≫ q
  let vertex (a : simplicialLeftCone K ⟶ C) (ha : i ≫ a = p) :=
    (simplicialOvercategoryVertexEquiv p).symm ⟨a, ha⟩
  have hTerminal (a : simplicialLeftCone K ⟶ C) (ha : i ≫ a = p) (hA : IsLimitDiagram a) :
      Nonempty (Limits.IsTerminal (SSet.HomotopyCategory.mk (vertex a ha))) := by
    apply SimplicialMap.IsHFinal.isTerminal_homotopyCategory
    rw [← isInfinityLimit_iff_isHFinal, isInfinityLimit_iff_isLimitDiagram]
    simpa only [vertex, Equiv.apply_symm_apply] using hA
  obtain ⟨hx⟩ := hTerminal q rfl hq
  obtain ⟨hy⟩ := hTerminal r h.symm hr
  let G := simplicialOvercategoryPostcomp p F
  let e : SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (vertex q rfl)) ≅
      SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) (vertex r h.symm)) :=
    eqToIso (SSet.mapHomotopyCategory_obj_mk G _).symm ≪≫
      (SSet.mapHomotopyCategory G).mapIso (hx.uniqueUpToIso hy) ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk G _)
  have hMap (a : simplicialLeftCone K ⟶ C) (ha : i ≫ a = p) :
      (simplicialOvercategoryVertexEquiv (p ≫ F) (G.app (op ⦋0⦌) (vertex a ha))).val =
        a ≫ F := by
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact congrArg (fun z => z.val ≫ F) ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  have he := SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e
  rw [← isInfinityLimit_iff_isHFinal, ← isInfinityLimit_iff_isHFinal,
    isInfinityLimit_iff_isLimitDiagram, isInfinityLimit_iff_isLimitDiagram,
    hMap q rfl, hMap r h.symm] at he
  exact he

private theorem isLimitDiagram_postcomp_iff_of_base_homotopy
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q r : simplicialLeftCone K ⟶ C} (hq : IsLimitDiagram q) (hr : IsLimitDiagram r)
    (h : AreHomotopic (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q)
      (simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ r)) :
    IsLimitDiagram (q ≫ F) ↔ IsLimitDiagram (r ≫ F) := by
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) K
  let : Mono i := mono_inr _ _
  obtain ⟨q', hb, he⟩ := exists_homotopic_extension i q h
  exact (isLimitDiagram_iff_of_areHomotopic (he.comp_right F)).trans
    (isLimitDiagram_postcomp_iff_of_same_base F
      ((isLimitDiagram_iff_of_areHomotopic he).1 hq) hr hb)

private theorem isLeftExactAt_of_vertex_homotopy {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {x y : C _⦋0⦌}
    (hF : IsLeftExactAt F x)
    (h : AreHomotopic (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) (SSet.const y)) :
    IsLeftExactAt F y := by
  intro q hq hy
  let i : (Δ[0] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) :=
    SSet.const cospanSquareCorner
  let : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  have hi : i ≫ q = SSet.const y := by
    rw [show i = SSet.const cospanSquareCorner from rfl, SSet.const_comp, hy]
  obtain ⟨q', hx, he⟩ := exists_homotopic_extension i q (hi.symm ▸ h.symm)
  have hx' : q'.app (op ⦋0⦌) cospanSquareCorner = x := by
    have hx' := congrArg SSet.yonedaEquiv hx
    rwa [SSet.yonedaEquiv_comp, show i = SSet.const cospanSquareCorner from rfl,
      SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hx'
  exact (isLimitDiagram_iff_of_areHomotopic (he.comp_right F)).2
    (hF q' ((isLimitDiagram_iff_of_areHomotopic he).1 hq) hx')

open GroupoidResolution
open LeanFormalizations.Quasicategories.PointwiseIsomorphisms (evaluation_precomposition)
open SSet.HomotopyCategory (homMk)

private theorem areHomotopic_of_iso_diagram_edge {K C : SSet.{u}} [C.Quasicategory]
    {a b : K ⟶ C} {e : ((ihom K).obj C) _⦋1⦌}
    (ha : ((ihom K).obj C).δ 1 e = functionSpaceVertexEquiv K C a)
    (hb : ((ihom K).obj C).δ 0 e = functionSpaceVertexEquiv K C b)
    (he : IsIso (homMk (SSet.Edge.mk' e))) : AreHomotopic a b := by
  apply (areHomotopic_iff_exists_equivalenceEdge a b).2
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨e, ha, hb, he⟩

private theorem augmentationUnit_homotopy {C : SSet.{u}} [C.Quasicategory]
    {U : AugmentedParallelPair.index.{u} ⟶ C}
    (e : LeftExtension AugmentedParallelPair.indexInclusion U) (he : e.IsLeftKan) :
    AreHomotopic (AugmentedParallelPair.augmentationIndex ≫ U)
      (augmentedSimplicialObjectAugmentation ≫ e.target) := by
  let a := AugmentedParallelPair.augmentationUnit e
  apply areHomotopic_of_iso_diagram_edge a.src_eq a.tgt_eq
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct a).1
    (AugmentedParallelPair.isIso_augmentationUnit_of_isLeftKan e he)
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq rfl⟩

private theorem augmentation_homotopy_of_exhibits {C : SSet.{u}} [C.Quasicategory]
    (hR : HasSimplicialRealizations C) (hL : HasZeroTruncationLimits C)
    {f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C}
    (hf : ExhibitsGroupoidResolution f) :
    AreHomotopic (augmentedSimplicialObjectAugmentation ≫ endpointDiagram f 1)
      (augmentedSimplicialObjectAugmentation ≫ endpointDiagram f 0) := by
  let a := augmentedSimplicialObjectAugmentation.{u}
  let p := (pre a).app C
  let E := SSet.Edge.mk' (SSet.yonedaEquiv (f ≫ p))
  have hEnds (i : Fin 2) : ((ihom (Δ[1] : SSet.{u})).obj C).δ i E.edge =
      functionSpaceVertexEquiv _ C (a ≫ endpointDiagram f i) := by
    rw [SSet.Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    have hv : functionSpaceVertexEquiv _ C (endpointDiagram f i) =
        SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := Equiv.apply_symm_apply _ _
    rw [← hv, functionSpaceVertexEquiv_pre]
  apply areHomotopic_of_iso_diagram_edge (hEnds 1) (hEnds 0)
  apply (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff E).2
  intro v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  let ev := LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    (Δ[1] : SSet.{u}) C (stdSimplex.obj₀Equiv.symm i)
  have he : (E.map ev).edge =
      SSet.yonedaEquiv (componentAt f (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) := by
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc,
      evaluation_precomposition]
    rfl
  have hComp := hf.isIso_augmentation_and_degreeZero hR hL
  have hi : IsIso (homMk (SSet.Edge.mk' ((E.map ev).edge))) := by
    rw [he]
    fin_cases i
    · exact hComp.2
    · exact hComp.1
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hi
  exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨inv.ofEq rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem augmentation_source {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) :
    (stdSimplex.δ (1 : Fin 2)) ≫ (augmentedSimplicialObjectAugmentation ≫ V) =
      SSet.const (SSet.yonedaEquiv (V.forget.degree 0)) := by
  rw [V.forget_degree 0, ← Category.assoc, show augmentedSimplicialObjectAugmentation =
    augmentationEdgeMap.{u} from rfl, stdSimplex.δ_comp_yonedaEquiv_symm,
    augmentationEdge_δ_one, SSet.yonedaEquiv_symm_zero, SSet.const_comp,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rfl

private theorem parallelPair_augmentation_source {C : SSet.{u}}
    (U : AugmentedParallelPair.index.{u} ⟶ C) :
    (stdSimplex.δ (1 : Fin 2)) ≫ (AugmentedParallelPair.augmentationIndex ≫ U) =
      SSet.const (U.app (op ⦋0⦌) (AugmentedParallelPair.augmentationEndpoint 0)) := by
  rw [← Category.assoc, stdSimplex.δ_one_eq_const, SSet.const_comp,
    AugmentedParallelPair.augmentationIndex_vertex, SSet.const_comp]

private theorem degreewiseSmall_of_countablySmall {K : SSet.{u}}
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K (Cardinal.aleph.{u} 1)) :
    FunctorToTypes.Small.{0} K := by
  intro d
  let : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  obtain ⟨⟨n⟩⟩ := d
  have h := hasCardinalLT_degree_of_isKappaSmall hK n
  have : Countable (K _⦋n⦌) := Cardinal.mk_le_aleph0_iff.1
    (Cardinal.lt_aleph_one_iff.1 ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 h))
  infer_instance

/-- **HTT Proposition 6.1.4.2.** A functor preserving small colimits between
the given quasicategories with effective groupoid objects preserves the
supplied self-pullback of a coequalizer augmentation if it is left exact at
the degree-zero vertex. The source needs small colimits and the small limits
used for Čech extensions. The conclusion uses the entire supplied cone. -/
theorem isLimitDiagram_coequalizer_selfPullback
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hColim : PresheafAmbient.AdmitsSmallColimits.{0, u} C)
    (hLimits : HasZeroTruncationLimits C)
    (hF : PresheafAmbient.PreservesSmallColimits.{0, u} F)
    (hC : ∀ U : SimplicialObjectIn C, IsGroupoidObject U → IsEffectiveGroupoid U)
    (hD : ∀ U : SimplicialObjectIn D, IsGroupoidObject U → IsEffectiveGroupoid U)
    {U : AugmentedParallelPair.index.{u} ⟶ C}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hExact : IsLeftExactAt F (U.app (op ⦋0⦌) (AugmentedParallelPair.augmentationEndpoint 0)))
    {q : simplicialLeftCone (nerve FaceCospan.{u}) ⟶ C} (hq : IsLimitDiagram q)
    (hqBase : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ q =
      selfPullbackCospanIndex ≫ (AugmentedParallelPair.augmentationIndex ≫ U)) :
    IsLimitDiagram (q ≫ F) := by
  have hCountably : AugmentedParallelPair.AdmitsCountableColimits C := by
    intro K hK p
    let : FunctorToTypes.Small.{0} K := degreewiseSmall_of_countablySmall hK
    exact hColim p
  let : FunctorToTypes.Small.{0} ((simplexCategoryNerve.{u}).op) := by
    let j := simplicialJoinInl ((simplexCategoryNerve.{u}).op) (Δ[0] : SSet.{u})
    let : Mono j := LeanFormalizations.Quasicategories.mono_inl _ _
    let : IsIso simplicialObjectAugmentationIso.{u}.hom := inferInstance
    exact degreewiseSmall_of_countablySmall
      (AugmentedParallelPair.countablySmall_augmentedIndex.of_mono
        (j ≫ simplicialObjectAugmentationIso.hom))
  have hRealizations : HasSimplicialRealizations C := by
    intro W
    obtain ⟨c, hc, h⟩ := hColim W
    let c' : simplicialJoin ((simplexCategoryNerve.{u}).op) (Δ[0] : SSet.{u}) ⟶ C := c
    let V := (augmentedSimplicialObjectConeEquiv C).symm c'
    have heq : augmentedSimplicialObjectConeEquiv C V = c' := Equiv.apply_symm_apply _ _
    refine ⟨V, ?_, ?_⟩
    · rw [← augmentedSimplicialObjectConeEquiv_inl, heq]
      exact hc
    · exact heq.symm ▸ h
  obtain ⟨e, he⟩ := AugmentedParallelPair.exists_leftKanExtension_indexInclusion hCountably U
  have hV : IsResolution e.target :=
    (AugmentedParallelPair.isGeometricRealization_of_isLeftKan_coequalizer hCountably hU e he).2
  obtain ⟨f, hs, hf⟩ := exists_exhibitsGroupoidResolution_of_effective hLimits hC e.target hV
  let W := endpointDiagram f 0
  have hAug : AreHomotopic (AugmentedParallelPair.augmentationIndex ≫ U)
      (augmentedSimplicialObjectAugmentation ≫ W) :=
    (augmentationUnit_homotopy e he).trans (hs ▸ augmentation_homotopy_of_exhibits hRealizations hLimits hf)
  have hZero := hAug.comp_left (stdSimplex.δ (1 : Fin 2))
  rw [parallelPair_augmentation_source, augmentation_source] at hZero
  have hWF : IsGroupoidObject (AugmentedSimplicialObjectIn.forget (W ≫ F)) := by
    rw [AugmentedSimplicialObjectIn.forget_eq, ← Category.assoc, ← AugmentedSimplicialObjectIn.forget_eq]
    exact hf.target.2.comp_of_isLeftExactAt (isLeftExactAt_of_vertex_homotopy hExact hZero)
  have hRF : IsResolution (W ≫ F) := by
    have hMapped := hF (K := (simplexCategoryNerve.{u}).op)
      (augmentedSimplicialObjectConeEquiv C W) hf.target.1
    simpa only [IsResolution, augmentedSimplicialObjectConeEquiv_apply, Category.assoc] using hMapped
  have hSq : IsLimitDiagram (augmentationPullbackSquare W) :=
    ((isCechNerve_iff W).1 (hf.target.isCechNerve (hC W.forget hf.target.2))).2
  have hImage : IsLimitDiagram (augmentationPullbackSquare W ≫ F) := by
    rw [← augmentationPullbackSquare_comp]
    exact ((isCechNerve_iff (W ≫ F)).1
      (IsGroupoidResolution.isCechNerve ⟨hRF, hWF⟩ (hD _ hWF))).2
  apply (isLimitDiagram_postcomp_iff_of_base_homotopy F hq hSq ?_).2 hImage
  rw [hqBase, augmentationPullbackSquare_base]
  exact hAug.comp_left _

end HigherToposTheory
