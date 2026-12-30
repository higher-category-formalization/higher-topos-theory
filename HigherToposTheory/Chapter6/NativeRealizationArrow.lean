module

public import HigherToposTheory.Chapter6.PointedRealizationTransport
public import HigherToposTheory.Chapter6.RealizationArrowComparison
import all HigherToposTheory.Chapter4.NativeColimitSpaceTotalHomotopyType
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import HigherToposTheory.Chapter1.SingularWeakEquivalences

/-!
# The native realization arrow of a strict transformation

HTT Lemma 6.5.3.10, pp. 679–680. Compare two transformations of colimit
cones restricting to the same transformation of diagrams, then compute the
strict side on the individual projective cocone legs.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity

local notation "L" => toKanHomotopyCategory
local notation "P" => pointedSpacesProjection

private theorem descend {X Y X' Y' : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : (L).obj ((SSet.uliftFunctor.{u+1,u}).obj X) ≅ (L).obj ((SSet.uliftFunctor.{u+1,u}).obj X'))
    (j : (L).obj ((SSet.uliftFunctor.{u+1,u}).obj Y) ≅ (L).obj ((SSet.uliftFunctor.{u+1,u}).obj Y'))
    (h : i.hom ≫ (L).map ((SSet.uliftFunctor.{u+1,u}).map g) =
      (L).map ((SSet.uliftFunctor.{u+1,u}).map f) ≫ j.hom) :
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge f).edge)
      (SSet.yonedaEquiv.symm (spacesEdge g).edge) := by
  obtain ⟨a, ha⟩ := exists_nativeKanMap i.hom
  obtain ⟨b, hb⟩ := exists_nativeKanMap j.hom
  have wa := (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff a).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (by rw [ha]; infer_instance))
  have wb := (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff b).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      (by rw [hb]; infer_instance))
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ wa
  have := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ wb
  apply areHomotopic_spacesEdge_of_localized_square _ _ (asIso ((L).map a)) (asIso ((L).map b))
  rw [asIso_hom, asIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  apply nativeKanMap_eq_of_lift
  simp only [Functor.map_comp, ha, hb, h]

variable {K : SSet.{u+1}}

private theorem transport_change {q r q' r' : K ⟶ spaces.{u}}
    {G G' : K ⊗ Δ[1] ⟶ spaces.{u}} (h₀ : SSet.ι₀ ≫ G = q) (h₁ : SSet.ι₁ ≫ G = r)
    (h₀' : SSet.ι₀ ≫ G' = q') (h₁' : SSet.ι₁ ≫ G' = r') (e : G = G')
    (a : pullback P q = pullback P q') (b : pullback P r = pullback P r') :
    (L).map (eqToHom a) ≫ pointedPrismTransport q' r' G' h₀' h₁' =
      pointedPrismTransport q r G h₀ h₁ ≫ (L).map (eqToHom b) := by
  subst G' q r q' r'
  simp

/-- The actual complex at a cone apex, before universe lift. -/
abbrev coneKan (c : simplicialRightCone K ⟶ spaces.{u}) :=
  spaces.vertexEquiv (colimitConeApex (K := K) c)

/-- An apex side written in the convention `Δ[0] ⊗ Δ[1]`. -/
abbrev apexSide {c e : simplicialRightCone K ⟶ spaces.{u}}
    (f : (coneKan c).obj ⟶ (coneKan e).obj) :=
  snd (Δ[0] : SSet.{u+1}) Δ[1] ≫ SSet.yonedaEquiv.symm
    (@spacesEdge _ _ (coneKan c).property (coneKan e).property f).edge

variable [FunctorToTypes.Small.{u} K]
  {c e c' e' : simplicialRightCone K ⟶ spaces.{u}}
  (hc : IsColimitDiagram c) (he : IsColimitDiagram e)
  (hc' : IsColimitDiagram c') (he' : IsColimitDiagram e')
  (T T' : simplicialRightCone K ⊗ Δ[1] ⟶ spaces.{u})
  (h₀ : SSet.ι₀ ≫ T = c) (h₁ : SSet.ι₁ ≫ T = e)
  (h₀' : SSet.ι₀ ≫ T' = c') (h₁' : SSet.ι₁ ≫ T' = e')
  (hbase : (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ T =
    (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫ T')
  (f : (coneKan c).obj ⟶ (coneKan e).obj) (g : (coneKan c').obj ⟶ (coneKan e').obj)
  (hf : (simplicialRightConePoint.app K ▷ Δ[1]) ≫ T = apexSide (c := c) (e := e) f)
  (hg : (simplicialRightConePoint.app K ▷ Δ[1]) ≫ T' = apexSide (c := c') (e := e') g)

section

include hc he hc' he' h₀ h₁ h₀' h₁' hbase hf hg

/-- Two actual transformations of colimit cones over the same prism have
 equivalent apex arrows. The vertical equivalences are computed through
 the common pointed totals, not supplied as a commuting square. -/
theorem areHomotopic_apex_of_same_prism :
    AreHomotopic (SSet.yonedaEquiv.symm (@spacesEdge _ _ (coneKan c).property (coneKan e).property f).edge)
      (SSet.yonedaEquiv.symm (@spacesEdge _ _ (coneKan c').property (coneKan e').property g).edge) := by
  let d := simplicialRightConeDiagram.app K
  have a : pullback P (d ≫ c) = pullback P (d ≫ c') := by
    have h := congrArg (SSet.ι₀ ≫ ·) hbase
    rw [SSet.ι₀_comp_assoc, SSet.ι₀_comp_assoc, h₀, h₀'] at h
    exact congrArg (fun t ↦ pullback P t) h
  have b : pullback P (d ≫ e) = pullback P (d ≫ e') := by
    have h := congrArg (SSet.ι₁ ≫ ·) hbase
    rw [SSet.ι₁_comp_assoc, SSet.ι₁_comp_assoc, h₁, h₁'] at h
    exact congrArg (fun t ↦ pullback P t) h
  have h : (L).map (eqToHom a) ≫ pointedBaseTransport c' e' T' h₀' h₁' =
      pointedBaseTransport c e T h₀ h₁ ≫ (L).map (eqToHom b) :=
    transport_change (by rw [SSet.ι₀_comp_assoc, h₀]) (by rw [SSet.ι₁_comp_assoc, h₁])
      (by rw [SSet.ι₀_comp_assoc, h₀']) (by rw [SSet.ι₁_comp_assoc, h₁']) hbase a b
  let i := pointedColimitApexTotalIso c hc ≪≫ (L).mapIso (eqToIso a)
  let j := pointedColimitApexTotalIso e he ≪≫ (L).mapIso (eqToIso b)
  apply @descend _ _ _ _ (coneKan c).property (coneKan e).property (coneKan c').property
    (coneKan e').property f g (i ≪≫ (pointedColimitApexTotalIso c' hc').symm)
    (j ≪≫ (pointedColimitApexTotalIso e' he').symm)
  apply (cancel_mono (pointedColimitApexTotalIso e' he').hom).1
  simp only [i, j, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← pointedColimitApexTotalIso_transport c' e' T' h₀' h₁' hc' he' g hg, Iso.inv_hom_id_assoc,
    h, ← Category.assoc, pointedColimitApexTotalIso_transport c e T h₀ h₁ hc he f hf, Category.assoc]

open BisimplicialDiagonal

attribute [local instance] kanReplacementFunctor_kanComplex

/-- The strict transformation has leg maps into the represented strict
apexes. It suffices to check the strict cocone squares *before* taking
colimits and that the two induced endpoint comparisons are weak equivalences.
The other extension `T` of the prism is arbitrary. -/
theorem areHomotopic_native_realizationEdge {F G : Diagram.{u}} (q : F ⟶ G)
    (p : projectiveResolution F ⟶ projectiveResolution G)
    (hp : p ≫ projectiveResolutionTo G = projectiveResolutionTo F ≫ q)
    (a : projectiveResolution F ⟶ (Functor.const _).obj (coneKan c').obj)
    (b : projectiveResolution G ⟶ (Functor.const _).obj (coneKan e').obj)
    (legs : ∀ k, a.app k ≫ g = p.app k ≫ b.app k)
    (wa : simplicialGeometricWeakEquivalences (colimit.desc _ ⟨_, a⟩))
    (wb : simplicialGeometricWeakEquivalences (colimit.desc _ ⟨_, b⟩)) :
    AreHomotopic (SSet.yonedaEquiv.symm (@spacesEdge _ _ (coneKan c).property (coneKan e).property f).edge)
      (SSet.yonedaEquiv.symm (realizationEdge q).edge) := by
  refine (areHomotopic_apex_of_same_prism hc he hc' he' T T' h₀ h₁ h₀' h₁' hbase f g hf hg).trans ?_
  refine AreHomotopic.trans ?_ (areHomotopic_projectiveColimit_realizationEdge q p hp)
  let i := colimit.desc _ (⟨_, a⟩ : Cocone (projectiveResolution F))
  let j := colimit.desc _ (⟨_, b⟩ : Cocone (projectiveResolution G))
  have h : i ≫ g = colimMap p ≫ j := by
    apply colimit.hom_ext
    intro k
    dsimp only [i, j]
    rw [colimit.ι_desc_assoc, ← Category.assoc, show colimit.ι _ k ≫ colimMap p = p.app k ≫ colimit.ι _ k from colimit.ι_map p k, Category.assoc, colimit.ι_desc]
    exact legs k
  let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
  have hu (X : SSet.{u}) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    (η.app X) (cgGeometricRealization_unit_weakEquivalence X)
  have : IsIso ((L).map i) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ wa
  have : IsIso ((L).map j) := isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ wb
  apply AreHomotopic.symm
  apply @areHomotopic_spacesEdge_of_localized_square _ _ _ _ (kanReplacementFunctor_kanComplex _)
    (kanReplacementFunctor_kanComplex _) (coneKan c').property (coneKan e').property _ _
    ((asIso ((L).map (η.app (colimit (projectiveResolution F))))).symm ≪≫ asIso ((L).map i))
    ((asIso ((L).map (η.app (colimit (projectiveResolution G))))).symm ≪≫ asIso ((L).map j))
  apply (cancel_epi ((L).map (η.app (colimit (projectiveResolution F))))).1
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.hom_inv_id_assoc]
  rw [← Category.assoc ((L).map (η.app _)), ← Functor.map_comp (L) (η.app _),
    ← η.naturality, Functor.id_map, Functor.map_comp,
    Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp, h]

end

open HomotopicalAlgebra BisimplicialDiagonal

attribute [local instance] kanReplacementFunctor_kanComplex

private theorem exists_resolution_lift {F G : Diagram.{u}} (q : F ⟶ G) :
    ∃ p : projectiveResolution F ⟶ projectiveResolution G,
      p ≫ projectiveResolutionTo G = projectiveResolutionTo F ≫ q := by
  let : ModelCategory SmallDiagram.{u} := projectiveKanQuillenModelCategory _
  refine ⟨reindex.inverse.map (CofibrantObject.HoCat.resolutionMap (reindex.functor.map q)), ?_⟩
  unfold projectiveResolutionTo projectiveResolution
  rw [ ← Category.assoc, ← Functor.map_comp,
    CofibrantObject.HoCat.resolutionMap_fac, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (reindex.unitIso.inv.naturality q)

/-- The endpoint test may be made directly on the diagonal of the original
strict cocone. The induced map on the projective colimit is then weak. -/
theorem resolvedDesc_weak {F : Diagram.{u}} {Y : SSet.{u}}
    (a : F ⟶ (Functor.const _).obj Y)
    (ha : simplicialGeometricWeakEquivalences (augmentation F ≫ colimit.desc F ⟨Y, a⟩)) :
    simplicialGeometricWeakEquivalences
      (colimit.desc _ ⟨Y, projectiveResolutionTo F ≫ a⟩) := by
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply simplicialGeometricWeakEquivalences.of_precomp _ _ (augmentation_projectiveResolution_weak F)
  have h : augmentation (projectiveResolution F) ≫ colimit.desc _ ⟨Y, projectiveResolutionTo F ≫ a⟩ =
      diagonal.map (projectiveResolutionTo F) ≫ augmentation F ≫ colimit.desc F ⟨Y, a⟩ := by
    apply NatTrans.ext
    funext n
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, diagonal_map_app]
    change (colimit.ι (projectiveResolution F) n).app n ≫ _ = _ ≫ (colimit.ι F n).app n ≫ _
    rw [← NatTrans.comp_app, ← NatTrans.comp_app (colimit.ι F n), colimit.ι_desc, colimit.ι_desc]
    rfl
  rw [h]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (diagonal_projectiveResolutionTo_weak F) ha

include hc he hc' he' h₀ h₁ h₀' h₁' hbase hf hg

/-- Version on the original strict cocones, with no choice of projective lift
or comparisons out of the resolution. The endpoint maps are evaluated on
diagonal simplices by the original cocone legs. -/
theorem areHomotopic_native_of_strict_cocones {F G : Diagram.{u}} (q : F ⟶ G)
    (a : F ⟶ (Functor.const _).obj (coneKan c').obj)
    (b : G ⟶ (Functor.const _).obj (coneKan e').obj)
    (legs : ∀ k, a.app k ≫ g = q.app k ≫ b.app k)
    (wa : simplicialGeometricWeakEquivalences (augmentation F ≫ colimit.desc F ⟨_, a⟩))
    (wb : simplicialGeometricWeakEquivalences (augmentation G ≫ colimit.desc G ⟨_, b⟩)) :
    AreHomotopic (SSet.yonedaEquiv.symm (@spacesEdge _ _ (coneKan c).property (coneKan e).property f).edge)
      (SSet.yonedaEquiv.symm (realizationEdge q).edge) := by
  obtain ⟨p, hp⟩ := exists_resolution_lift q
  refine areHomotopic_native_realizationEdge hc he hc' he' T T' h₀ h₁ h₀' h₁' hbase f g hf hg
    q p hp _ _ ?_ (resolvedDesc_weak a wa) (resolvedDesc_weak b wb)
  intro k
  rw [NatTrans.comp_app, NatTrans.comp_app, Category.assoc, legs,
    ← Category.assoc, ← Category.assoc, ← NatTrans.comp_app p, hp, NatTrans.comp_app]

end HigherToposTheory.RealizationConnectivity
