module

public import HigherToposTheory.Chapter7.SpaceRationalChartReadback
public import HigherToposTheory.Chapter7.IrreducibleSheafShapeComparison
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.PresheafRecognition
import all HigherToposTheory.Chapter7.IrreducibleSheafShapeComparison
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.SpaceRationalChartReadback
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# Compact-open inverse-image readback over a point

For the map from an irreducible chart to its one-point image, the actual
inverse image has the canonical wide-neighborhood readback on each nonempty
open. Via the comparison of open sites, the support map of the original
irreducible-space model sends every stage and the apex to the whole point.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet TopCat TopologicalSpace
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

open IrreducibleSpaceShape

noncomputable section

variable {X Y : TopCat.{u}} (p : X ⟶ Y) (K : Opens X)

/-- The support map on the lifted opens of the original chart. -/
abbrev pointChartSupport (X : TopCat.{u}) :=
  ((Homeomorph.ulift.{u + 1, u}.opensCongr.trans ULift.orderIso.symm).monotone.functor :
    Opens (ULift.{u + 1} X) ⥤ ULift.{u + 1} (Opens X)) ⋙ supportOpens X

private theorem nerve_hom_ext_of_thin {D : Type (u + 1)} [SmallCategory D]
    [Quiver.IsThin D] {I : SSet.{u + 1}} {f g : I ⟶ nerve D}
    (h : ∀ z : I _⦋0⦌, f.app (op ⦋0⦌) z = g.app (op ⦋0⦌) z) : f = g := by
  ext d z i
  cases d with | op d =>
  cases d with | mk n =>
  let v : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  have hf := ConcreteCategory.congr_hom (f.naturality v.op) z
  have hg := ConcreteCategory.congr_hom (g.naturality v.op) z
  exact congrArg (fun c : ComposableArrows D 0 ↦ c.obj 0)
    (hf.symm.trans ((h _).trans hg))

private theorem nerve_join_hom_ext_of_thin {D : Type (u + 1)} [SmallCategory D]
    [Quiver.IsThin D] {I J : SSet.{u + 1}} {f g : simplicialJoin I J ⟶ nerve D}
    (hl : simplicialJoinInl I J ≫ f = simplicialJoinInl I J ≫ g)
    (hr : simplicialJoinInr I J ≫ f = simplicialJoinInr I J ≫ g) : f = g := by
  apply nerve_hom_ext_of_thin
  intro z
  rcases simplicialJoin_vertex_mem_range I J z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact congrArg (fun h : I ⟶ nerve D ↦ h.app (op ⦋0⦌) x) hl
  · exact congrArg (fun h : J ⟶ nerve D ↦ h.app (op ⦋0⦌) y) hr

set_option backward.isDefEq.respectTransparency false in
/-- The original support map on opens sends the whole wide-neighborhood cone
of a nonempty domain to the vertex of the whole point. -/
theorem spaceWideNeighborhoodIndexCone_pointSupport (hK : (K : Set X).Nonempty) :
    nerveCoconeDiagram (I := AsSmall.{u + 1} (WideNeighborhoods p K)ᵒᵖ)
      (spaceWideNeighborhoodIndexCone p K) ≫ nerveMap (pointChartSupport X).op =
      SSet.const (nerveVertex (op (ULift.up.{u + 1, u} (⊤ : Opens Point.{u})))) := by
  let c := nerveCoconeDiagram (I := AsSmall.{u + 1} (WideNeighborhoods p K)ᵒᵖ)
    (spaceWideNeighborhoodIndexCone p K)
  let t := nerveMap (pointChartSupport X).op
  let a : simplicialRightCone (nerve (AsSmall.{u + 1} (WideNeighborhoods p K)ᵒᵖ)) ⟶ _ :=
    SSet.const (nerveVertex (op (ULift.up.{u + 1, u} (⊤ : Opens Point.{u}))))
  have hl : simplicialJoinInl _ _ ≫ (c ≫ t) = simplicialJoinInl _ _ ≫ a := by
    dsimp only [c, a]
    rw [nerveCoconeDiagram_inl_assoc, SSet.comp_const]
    apply nerve_hom_ext_of_thin
    intro z
    rw [const_app_zero_vertex]
    let W := (AsSmall.down.obj (nerveEquiv z)).unop
    apply ComposableArrows.ext₀
    change op ((supportOpens X).obj ⟨Homeomorph.ulift.opensCongr
      (Homeomorph.ulift.opensCongr.symm W.val)⟩) = _
    rw [OrderIso.apply_symm_apply, supportOpens_obj_nonempty X W.val
      (hK.mono (W.property.le p))]
    rfl
  have hr : simplicialJoinInr _ _ ≫ (c ≫ t) = simplicialJoinInr _ _ ≫ a := by
    dsimp only [c, a]
    rw [nerveCoconeDiagram_inr_assoc, SSet.comp_const, SSet.yonedaEquiv_symm_comp]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    apply ComposableArrows.ext₀
    change op ((supportOpens X).obj ⟨Homeomorph.ulift.opensCongr
      (Homeomorph.ulift.opensCongr.symm K)⟩) = _
    rw [OrderIso.apply_symm_apply, supportOpens_obj_nonempty X K hK]
    rfl
  exact nerve_join_hom_ext_of_thin hl hr

private theorem openSiteIso_support (X : TopCat.{u}) :
    (openSiteIso (Homeomorph.ulift.{u + 1, u} (X := X))).hom ≫
        SSet.opFunctor.map (nerveMap (supportOpens X)) =
      nerveMap (pointChartSupport X).op ≫ (nerveOpIso _).hom := by
  rw [nerveMap_op_comp_nerveOpIso_hom]
  unfold openSiteIso
  change ((nerveOpIso _).hom ≫
    SSet.opFunctor.map (NecklaceCubes.nerveIsoOfOrderIso _).hom) ≫ _ = _
  rw [NecklaceCubes.nerveIsoOfOrderIso_hom, Category.assoc, ← SSet.opFunctor.map_comp]
  rfl

private theorem sheafDiagram_transportedFromPoint [IrreducibleSpace X]
    (B : (OpenSheaves Point.{u} : SSet.{u + 1}) _⦋0⦌) :
    sheafDiagram ((fromPoint X ≫ (sheafSiteIso
      (Homeomorph.ulift.{u + 1, u} (X := X))).hom).app (op ⦋0⦌) B) =
    (nerveMap (pointChartSupport X).op ≫ (nerveOpIso _).hom) ≫
      (functionSpaceVertexEquiv _ spaces.{u}).symm B.val := by
  let i := (openSiteIso (Homeomorph.ulift.{u + 1, u} (X := X))).hom
  let j := SSet.opFunctor.map (nerveMap (supportOpens X))
  have hι : (fromPoint X ≫ (sheafSiteIso
      (Homeomorph.ulift.{u + 1, u} (X := X))).hom) ≫
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι =
      (OpenSheaves Point.{u}).ι ≫ ((pre j).app spaces.{u}) ≫ ((pre i).app spaces.{u}) := by
    rw [Category.assoc, sheafSiteIso_hom_ι, fromPoint_ι_assoc]
    rfl
  change (functionSpaceVertexEquiv _ spaces.{u}).symm
    (((fromPoint X ≫ (sheafSiteIso (Homeomorph.ulift.{u + 1, u} (X := X))).hom) ≫
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι).app (op ⦋0⦌) B) = _
  rw [hι]
  change (functionSpaceVertexEquiv _ spaces.{u}).symm
    (((pre i).app spaces.{u}).app (op ⦋0⦌)
      (((pre j).app spaces.{u}).app (op ⦋0⦌) B.val)) = _
  rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv _ spaces.{u}) B.val,
    functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply,
    ← Category.assoc, openSiteIso_support]
  simp only [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_pointSupportReadback [IrreducibleSpace X]
    (B : (OpenSheaves Point.{u} : SSet.{u + 1}) _⦋0⦌) (hK : (K : Set X).Nonempty) :
    IsColimitDiagram (spaceWideNeighborhoodReadback p K
      ((fromPoint X ≫ (sheafSiteIso
        (Homeomorph.ulift.{u + 1, u} (X := X))).hom).app (op ⦋0⦌) B)) := by
  unfold spaceWideNeighborhoodReadback
  rw [sheafDiagram_transportedFromPoint, ← Category.assoc, ← Category.assoc,
    spaceWideNeighborhoodIndexCone_pointSupport p K hK, Category.assoc, SSet.const_comp]
  let W : WideNeighborhoods p K := ⟨⊤, fun _ _ ↦ Opens.mem_top _⟩
  let : Nonempty (WideNeighborhoods p K)ᵒᵖ := ⟨op W⟩
  let : CategoryTheory.IsFiltered (WideNeighborhoods p K)ᵒᵖ := ⟨⟩
  exact isColimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_nerve_of_isFiltered _

/-- On a one-point target, the canonical compact-open comparison is a colimit
for the actual chosen inverse image on every nonempty open of an irreducible
chart. In particular the test open may be a proper, non-saturated rational
domain. The comparison uses the restriction maps of the actual pullback. -/
theorem isColimitDiagram_spaceDirectImageReadback_pullback_point [IrreducibleSpace X]
    [Subsingleton Y] (hK : (K : Set X).Nonempty)
    (B : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (spaceDirectImageReadback p K
      ((spaceReadbackInverseImage p).app (op ⦋0⦌) B)) := by
  let : Nonempty (ULift.{u + 1} Y) := by
    obtain ⟨x, _⟩ := hK
    exact ⟨⟨p x⟩⟩
  let Γ := sheafGlobalSections (ULift.{u + 1} Y) spaces.{u}
  let c := constantSheafFunctor (ULift.{u + 1} Y)
  let A := Γ.app (op ⦋0⦌) B
  let L := spaceReadbackInverseImage p
  let F := (spacePullback X ≫ (sheafSiteIso
    (Homeomorph.ulift.{u + 1, u} (X := X))).hom).app (op ⦋0⦌) A
  have hΓ := isCategoricalEquivalence_sheafGlobalSections (X := ULift.{u + 1} Y)
  obtain ⟨adj⟩ := (constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} Y)).nonempty_adjunction
  have hB : Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) A) ≅ HomotopyCategory.mk B) := by
    have hFullyFaithful := (SimplicialMap.isGeometricEquivalence_iff _).1 hΓ
    obtain ⟨ff⟩ := hFullyFaithful.1.ordinary
    let : (mapHomotopyCategory Γ).Full := ff.full
    let : (mapHomotopyCategory Γ).Faithful := ff.faithful
    have h : (mapHomotopyCategory c).obj ((mapHomotopyCategory Γ).obj (HomotopyCategory.mk B)) =
        HomotopyCategory.mk (c.app (op ⦋0⦌) A) :=
      (congrArg (mapHomotopyCategory c).obj (mapHomotopyCategory_obj_mk Γ B)).trans
        (mapHomotopyCategory_obj_mk c A)
    exact ⟨(eqToIso h).symm ≪≫ asIso (adj.counit.app (HomotopyCategory.mk B))⟩
  obtain ⟨eB⟩ := hB
  have hLF : Nonempty (HomotopyCategory.mk ((c ≫ L).app (op ⦋0⦌) A) ≅
      HomotopyCategory.mk F) :=
    ((areHomotopic_constantSheafFunctor_sheafPullback
      (uliftContinuousMap.{u, u + 1} p.hom)).trans
      (areHomotopic_spacePullback_sheafSiteIso_constantSheafFunctor
        (Homeomorph.ulift.{u + 1, u} (X := X))).symm).nonempty_iso_app A
  obtain ⟨eLF⟩ := hLF
  have e : HomotopyCategory.mk (L.app (op ⦋0⦌) B) ≅ HomotopyCategory.mk F :=
    (eqToIso (mapHomotopyCategory_obj_mk L B)).symm ≪≫
      (mapHomotopyCategory L).mapIso eB.symm ≪≫
      eqToIso (mapHomotopyCategory_obj_mk L (c.app (op ⦋0⦌) A)) ≪≫ eLF
  apply (spaceDirectImageReadback_iff_of_iso p K e).2
  have hc : IsClosedMap p := fun _ _ ↦ isClosed_discrete _
  exact (isColimitDiagram_spaceDirectImageReadback_iff p K hc F).2
    (isColimitDiagram_pointSupportReadback p K (spaceAsPointSheaf.app (op ⦋0⦌) A) hK)

set_option backward.isDefEq.respectTransparency false in
/-- A saturated test open is terminal among its wide neighborhoods in the
restriction direction. The canonical readback cone is therefore a colimit. -/
theorem isColimitDiagram_spaceWideNeighborhoodReadback_saturated
    (hK : IsWideNeighborhood p K K) {C : SSet.{u + 1}} [C.Quasicategory]
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (spaceWideNeighborhoodReadback p K F) := by
  let J := AsSmall.{u + 1} (WideNeighborhoods p K)ᵒᵖ
  let w : J := AsSmall.up.obj (op (⟨K, hK⟩ : WideNeighborhoods p K))
  have hw : IsTerminal w := IsTerminal.ofUniqueHom
    (fun j ↦ AsSmall.up.map (homOfLE ((AsSmall.down.obj j).unop.property.le p)).op)
    (fun _ _ ↦ ULift.ext (Subsingleton.elim _ _))
  let i : (Δ[0] : SSet.{u + 1}) ⟶ nerve J := SSet.const (nerveVertex w)
  have hi : IsCofinal i := by
    apply isCofinal_of_isRightAnodyne
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal w).2 ⟨hw⟩).rightAnodyneExtensions_point
  apply (isColimitDiagram_restrict_iff hi _).2
  let c := nerveCoconeDiagram (I := J) (spaceWideNeighborhoodIndexCone p K)
  let v := nerveVertex (op (Homeomorph.ulift.{u + 1, u}.opensCongr.symm K))
  let j := simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
  have hj : j ≫ c = SSet.const v := by
    have hl : simplicialJoinInl Δ[0] Δ[0] ≫ (j ≫ c) =
        simplicialJoinInl Δ[0] Δ[0] ≫ SSet.const v := by
      dsimp only [j]
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, nerveCoconeDiagram_inl,
        SSet.comp_const, SSet.const_comp]
      rfl
    have hr : simplicialJoinInr Δ[0] Δ[0] ≫ (j ≫ c) =
        simplicialJoinInr Δ[0] Δ[0] ≫ SSet.const v := by
      dsimp only [j]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, nerveCoconeDiagram_inr,
        SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
      rfl
    exact nerve_join_hom_ext_of_thin hl hr

  change IsColimitDiagram (j ≫ c ≫ sheafDiagram F)
  rw [← Category.assoc, hj, SSet.const_comp]
  exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex _) _

set_option backward.isDefEq.respectTransparency false in
/-- Over a one-point image, wide neighborhoods of a nonempty open are the
whole space, so the actual restriction diagram is constant at global sections. -/
theorem spaceWideNeighborhoodReadback_base_eq_const_of_subsingleton [Subsingleton Y]
    (hK : (K : Set X).Nonempty) {C : SSet.{u + 1}}
    (F : (sheavesOfSpace (ULift.{u + 1} X) C : SSet.{u + 1}) _⦋0⦌) :
    simplicialRightConeDiagram.app _ ≫ spaceWideNeighborhoodReadback p K F =
      SSet.const (sheafValue F ⊤) := by
  let J := AsSmall.{u + 1} (WideNeighborhoods p K)ᵒᵖ
  let c := nerveCoconeDiagram (I := J) (spaceWideNeighborhoodIndexCone p K)
  have hb : simplicialJoinInl _ _ ≫ c =
      SSet.const (nerveVertex (op (⊤ : Opens (ULift.{u + 1} X)))) := by
    dsimp only [c]
    rw [nerveCoconeDiagram_inl]
    apply nerve_hom_ext_of_thin
    intro z
    rw [const_app_zero_vertex]
    let W := (AsSmall.down.obj (nerveEquiv z)).unop
    have hW : W.val = ⊤ := top_unique fun x _ ↦ by
      obtain ⟨y, hy⟩ := hK
      exact W.property ⟨y, hy, Subsingleton.elim _ _⟩
    apply ComposableArrows.ext₀
    change op (Homeomorph.ulift.opensCongr.symm W.val) = op ⊤
    rw [hW, OrderIso.map_top]
  change simplicialJoinInl _ _ ≫ c ≫ sheafDiagram F = _
  rw [← Category.assoc, hb, SSet.const_comp]
  rfl

/-- Over a one-point image, a sheaf with local sections on the test domain and
no global sections fails readback along the direct-image germ cone. -/
theorem not_isColimitDiagram_spaceDirectImageReadback_of_sections [Subsingleton Y]
    (hK : (K : Set X).Nonempty)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (ht : IsEmpty ((sheafSections F ⊤) _⦋0⦌))
    (hk : Nonempty ((sheafSections F (Homeomorph.ulift.{u + 1, u}.opensCongr.symm K)) _⦋0⦌)) :
    ¬ IsColimitDiagram (spaceDirectImageReadback p K F) := by
  let J := AsSmall.{u + 1} (WideNeighborhoods p K)ᵒᵖ
  let A := sheafValue F ⊤
  let a : simplicialRightCone (nerve J) ⟶ spaces.{u} := SSet.const A
  let W : WideNeighborhoods p K := ⟨⊤, fun _ _ ↦ Opens.mem_top _⟩
  let : Nonempty (WideNeighborhoods p K)ᵒᵖ := ⟨op W⟩
  let : CategoryTheory.IsFiltered (WideNeighborhoods p K)ᵒᵖ := ⟨⟩
  have ha : IsColimitDiagram a :=
    isColimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_nerve_of_isFiltered A
  have hc : IsClosedMap p := fun _ _ ↦ isClosed_discrete _
  intro h
  have hWide := (isColimitDiagram_spaceDirectImageReadback_iff p K hc F).1 h
  have hb : simplicialRightConeDiagram.app _ ≫ spaceWideNeighborhoodReadback p K F =
      simplicialRightConeDiagram.app _ ≫ a := by
    rw [spaceWideNeighborhoodReadback_base_eq_const_of_subsingleton p K hK F]
    exact (SSet.comp_const _ _).symm
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hWide ha (by rw [hb]; exact AreHomotopic.refl _)
  have haA : colimitConeApex a = A := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ SSet.const A) = A
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  rw [haA, spaceWideNeighborhoodReadback_apex] at e
  obtain ⟨f, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.hom
  obtain ⟨g⟩ := (nonempty_edge_onePointSpace_iff _).2 hk
  exact not_nonempty_iff.2 ht ((nonempty_edge_onePointSpace_iff _).1 ⟨g.comp f⟩)

/-- The chosen inverse image on an irreducible point chart has readback on
every test open, including the empty open. -/
theorem isColimitDiagram_spaceDirectImageReadback_pullback_point_all [IrreducibleSpace X]
    [Subsingleton Y]
    (B : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (spaceDirectImageReadback p K
      ((spaceReadbackInverseImage p).app (op ⦋0⦌) B)) := by
  by_cases h : (K : Set X).Nonempty
  · exact isColimitDiagram_spaceDirectImageReadback_pullback_point p K h B
  have hK : K = ⊥ := Opens.ext (Set.not_nonempty_iff_eq_empty.mp h)
  subst K
  have hbot : IsWideNeighborhood p ⊥ ⊥ := by
    simp [IsWideNeighborhood]
  exact (isColimitDiagram_spaceDirectImageReadback_iff p ⊥
    (fun _ _ ↦ isClosed_discrete _) _).2
    (isColimitDiagram_spaceWideNeighborhoodReadback_saturated p ⊥ hbot _)

end

end HigherToposTheory.SpectralQuotientSheafDescent
