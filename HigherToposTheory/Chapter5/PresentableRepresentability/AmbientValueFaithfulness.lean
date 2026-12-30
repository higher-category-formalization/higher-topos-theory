module

import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientValues
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet SimplicialThickening
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v u w

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev vertexOperator (d : SimplexCategory) (i : Fin (d.len+1)) :=
  (SimplexCategory.const ⦋0⦌ d i).op

private abbrev HasUniqueSimplexLiftsWithVertices {X Y : SSet.{v}} (f : X ⟶ Y) : Prop :=
  ∀ (d : SimplexCategory) (b : Y.obj (op d)) (a : Fin (d.len+1) → X _⦋0⦌),
    (∀ i, f.app (op ⦋0⦌) (a i) = Y.map (vertexOperator d i) b) →
    ∃! c : X.obj (op d), f.app (op d) c = b ∧ ∀ i, X.map (vertexOperator d i) c = a i

set_option backward.isDefEq.respectTransparency false in
private theorem existsUnique_lift_with_vertices {X Y T : SSet.{v}} {f : X ⟶ Y}
    (hf : HasUniqueSimplexLiftsWithVertices f)
    (b : T ⟶ Y) (a : T _⦋0⦌ → X _⦋0⦌)
    (ha : ∀ x, f.app (op ⦋0⦌) (a x) = b.app (op ⦋0⦌) x) :
    ∃! c : T ⟶ X, c ≫ f = b ∧ ∀ x, c.app (op ⦋0⦌) x = a x := by
  classical
  have h (d : SimplexCategoryᵒᵖ) (s : T.obj d) :=
    hf d.unop (b.app d s) (fun i ↦ a (T.map (vertexOperator d.unop i) s))
      (fun i ↦ (ha _).trans (ConcreteCategory.congr_hom (b.naturality (vertexOperator d.unop i)) s))
  let c : T ⟶ X :=
    { app d := ↾fun s ↦ (h d s).exists.choose
      naturality {d e} g := by
        apply ConcreteCategory.hom_ext
        intro s
        apply (h e (T.map g s)).unique ((h e _).exists.choose_spec)
        constructor
        · change f.app e (X.map g ((h d s).exists.choose)) = _
          rw [← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply,
            (h d s).exists.choose_spec.1, ← ConcreteCategory.comp_apply, ← b.naturality]
          rfl
        · intro i
          change X.map (vertexOperator e.unop i) (X.map g ((h d s).exists.choose)) = _
          have hg : g ≫ vertexOperator e.unop i = vertexOperator d.unop (g.unop.toOrderHom i) :=
            (op_comp).symm.trans (congrArg Quiver.Hom.op (SimplexCategory.const_comp ..))
          rw [← ConcreteCategory.comp_apply, ← X.map_comp, hg, (h d s).exists.choose_spec.2,
            ← ConcreteCategory.comp_apply, ← T.map_comp, hg] }
  have hc : c ≫ f = b := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    exact (h d s).exists.choose_spec.1
  have hv (x : T _⦋0⦌) : c.app (op ⦋0⦌) x = a x := by
    have hx := (h (op ⦋0⦌) x).exists.choose_spec.2 0
    simpa [vertexOperator, c] using hx
  refine ⟨c, ⟨hc, hv⟩, ?_⟩
  rintro k ⟨hk, hkv⟩
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply (h d s).unique ?_ (h d s).exists.choose_spec
  refine ⟨congrArg (fun g : T ⟶ Y ↦ g.app d s) hk, fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (k.naturality (vertexOperator d.unop i)) s).symm.trans (hkv _)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_rightMappingSpaceMap_of_uniqueLifts {X Y : SSet.{v}}
    {f : X ⟶ Y} (hf : HasUniqueSimplexLiftsWithVertices f) (x y : X _⦋0⦌) :
    IsIso (rightMappingSpaceMap f x y) := by
  classical
  apply isIso_of_yoneda_map_bijective
  intro A
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let j := HigherToposTheory.simplicialJoinInl A Δ[0]
  let k := HigherToposTheory.simplicialJoinInr A Δ[0]
  let a (z : (HigherToposTheory.simplicialJoin A Δ[0]) _⦋0⦌) :=
    if z ∈ Set.range (j.app (op ⦋0⦌)) then x else y
  have h₀ (z : A _⦋0⦌) : a (j.app (op ⦋0⦌) z) = x := ite_eq_left ⟨z, rfl⟩
  have h₁ (z : (Δ[0] : SSet.{v}) _⦋0⦌) : a (k.app (op ⦋0⦌) z) = y :=
    ite_eq_right (rightCone_apex_not_old A z)
  rw [Function.bijective_iff_existsUnique]
  intro t
  let b := rightMappingSpaceHomEquiv A x' y' t
  have hb (z : (HigherToposTheory.simplicialJoin A Δ[0]) _⦋0⦌) :
      f.app (op ⦋0⦌) (a z) = b.val.app (op ⦋0⦌) z := by
    rcases simplicialJoin_vertex_mem_range A Δ[0] z with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [h₀]
      simpa only [const_app_zero, NatTrans.comp_app, ConcreteCategory.comp_apply] using
        (congrArg (fun g : A ⟶ Y ↦ g.app (op ⦋0⦌) z) b.property.1).symm
    · rw [h₁]
      simpa only [const_app_zero, NatTrans.comp_app, ConcreteCategory.comp_apply] using
        (congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ Y ↦ g.app (op ⦋0⦌) z) b.property.2).symm
  obtain ⟨c, ⟨hc, hcv⟩, huniq⟩ := existsUnique_lift_with_vertices hf b.val a hb
  have hj : j ≫ c = const x := by
    apply (existsUnique_lift_with_vertices hf (const x') (fun _ : A _⦋0⦌ ↦ x) (fun z ↦ (const_app_zero _ z).symm)).unique
    · exact ⟨by rw [Category.assoc, hc]; exact b.property.1, fun z ↦ (hcv _).trans (h₀ z)⟩
    · exact ⟨const_comp _ _, const_app_zero _⟩
  have hk : k ≫ c = const y := by
    apply (existsUnique_lift_with_vertices hf (const y') (fun _ : (Δ[0] : SSet.{v}) _⦋0⦌ ↦ y)
      (fun z ↦ (const_app_zero _ z).symm)).unique
    · exact ⟨by rw [Category.assoc, hc]; exact b.property.2, fun z ↦ (hcv _).trans (h₁ z)⟩
    · exact ⟨const_comp _ _, const_app_zero _⟩
  let s := (rightMappingSpaceHomEquiv A x y).symm ⟨c, hj, hk⟩
  refine ⟨s, ?_, ?_⟩
  · apply (rightMappingSpaceHomEquiv A x' y').injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv, show s = (rightMappingSpaceHomEquiv A x y).symm ⟨c, hj, hk⟩
      from rfl, Equiv.apply_symm_apply]
    exact hc
  · intro s' hs'
    have ht := rightMappingSpaceMap_homEquiv f x y s'
    rw [hs'] at ht
    let c' := rightMappingSpaceHomEquiv A x y s'
    apply (rightMappingSpaceHomEquiv A x y).injective
    rw [show s = (rightMappingSpaceHomEquiv A x y).symm ⟨c, hj, hk⟩ from rfl, Equiv.apply_symm_apply]
    apply Subtype.ext
    refine huniq _ ⟨ht.symm, fun z ↦ ?_⟩
    rcases simplicialJoin_vertex_mem_range A Δ[0] z with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hz := congrArg (fun g : A ⟶ X ↦ g.app (op ⦋0⦌) z) c'.property.1
      exact (hz.trans (const_app_zero x z)).trans (h₀ z).symm
    · have hz := congrArg (fun g : (Δ[0] : SSet.{v}) ⟶ X ↦ g.app (op ⦋0⦌) z) c'.property.2
      exact (hz.trans (const_app_zero y z)).trans (h₁ z).symm

set_option backward.isDefEq.respectTransparency false in
private theorem ambientSpacesValueLift_apply_precomp (d : SimplexCategory)
    (s : ((SSet.uliftFunctor.{(max u w)+1,u+1}).obj spaces.{u}).obj (op d)) :
    (uliftOrdinalEnrichedFunctor.{u,w} d.len).comp SSet.{max u w}
      (ambientSpacesValueLift.{u,w}.app (op d) s) =
    (enrichedFunctorTransport SSet.uliftFunctor.{w,u} s.down).comp _ ambientKanLift.{u,w} := by
  have h := (spacesOrdinalPrecomp.{u,w} d).apply_symm_apply
    ((enrichedFunctorTransport SSet.uliftFunctor.{w,u} s.down).comp _ ambientKanLift.{u,w})
  rw [spacesOrdinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h
  exact h

private theorem ambientSpacesValueLift_vertex
    (x : ((SSet.uliftFunctor.{(max u w)+1,u+1}).obj spaces.{u}) _⦋0⦌) :
    spaces.vertexEquiv (ambientSpacesValueLift.{u,w}.app (op ⦋0⦌) x) =
      ambientKanLift.{u,w}.obj (spaces.vertexEquiv x.down) :=
  congrArg (fun F ↦ F.obj ⟨⟨0⟩⟩) (ambientSpacesValueLift_apply_precomp.{u,w} ⦋0⦌ x)

set_option backward.isDefEq.respectTransparency false in
private theorem ambientSpacesValueLift_uniqueSimplexLifts :
    HasUniqueSimplexLiftsWithVertices ambientSpacesValueLift.{u,w} := by
  intro d b a h
  let I := uliftOrdinalEnrichedFunctor.{u,w} d.len
  let g (i : TransportEnrichment SSet.uliftFunctor.{w,u} (SimplicialThickening (ULift.{u} (Fin (d.len+1))))) :=
    spaces.vertexEquiv (a i.as.down).down
  have hg (i) : ambientKanLift.{u,w}.obj (g i) = (I.comp _ b).obj i := by
    have hi := congrArg spaces.vertexEquiv (h i.as.down)
    rw [ambientSpacesValueLift_vertex.{u,w}] at hi
    exact hi
  have hHom (x y : TransportEnrichment SSet.uliftFunctor.{w,u} KanCat.{u}) :
      IsIso (ambientKanLift.{u,w}.map x y) := isIso_simplicialULiftExpComparison x.obj y.obj
  obtain ⟨F, ⟨hF₀, hF₁⟩, huniq⟩ :=
    existsUnique_enrichedLift ambientKanLift.{u,w} hHom (I.comp _ b) g hg
  let E := enrichedFunctorTransportEquiv SSet.uliftFunctor.{w,u} fullyFaithfulSSetULift
    (C := SimplicialThickening (ULift.{u} (Fin (d.len+1)))) (D := KanCat.{u})
  let s : ((SSet.uliftFunctor.{(max u w)+1,u+1}).obj spaces.{u}).obj (op d) := ULift.up (E.symm F)
  have hs : enrichedFunctorTransport SSet.uliftFunctor.{w,u} s.down = F := E.apply_symm_apply _
  refine ⟨s, ⟨?_, ?_⟩, ?_⟩
  · apply (spacesOrdinalPrecomp.{u,w} d).injective
    simp only [spacesOrdinalPrecomp, EnrichedFunctor.precompEquiv_apply]
    rw [ambientSpacesValueLift_apply_precomp.{u,w}, hs, hF₁]
  · intro i
    apply ULift.down_injective
    apply spaces.vertexEquiv.injective
    exact (congrArg (fun G ↦ G.obj ⟨⟨i⟩⟩) hs).trans (congrFun hF₀ ⟨⟨i⟩⟩)
  · intro t ht
    apply ULift.down_injective
    apply E.injective
    change enrichedFunctorTransport SSet.uliftFunctor.{w,u} t.down = enrichedFunctorTransport SSet.uliftFunctor.{w,u} s.down
    rw [hs]
    apply huniq
    constructor
    · funext i
      exact congrArg (fun v ↦ spaces.vertexEquiv v.down) (ht.2 i.as.down)
    · rw [← ambientSpacesValueLift_apply_precomp.{u,w}, ht.1]

/-- The larger classifier retains the entire mapping space between each
pair of original values. -/
theorem fullyFaithful_ambientSpacesValueLift :
    SimplicialMap.IsFullyFaithful ambientSpacesValueLift.{u,w} := by
  let : ((SSet.uliftFunctor.{(max u w)+1,u+1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 spaces.quasicategory
  apply (fullyFaithful_iff_geometric _).2
  intro x y
  let : IsIso (rightMappingSpaceMap ambientSpacesValueLift.{u,w} x y) :=
    isIso_rightMappingSpaceMap_of_uniqueLifts ambientSpacesValueLift_uniqueSimplexLifts x y
  exact simplicialGeometricWeakEquivalences.of_isIso _

set_option backward.isDefEq.respectTransparency false in
private theorem uniqueSimplexLifts_liftedNerveMap
    {B : SmallSimplicialCategory.{u}} {D : Type (u+1)} [Category.{u} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{u} B D) (hF : ∀ x y, IsIso (F.map x y)) :
    HasUniqueSimplexLiftsWithVertices (liftedSimplicialNerveMap F) := by
  intro d b a h
  let g (i : SimplicialThickening (ULift.{u} (Fin (d.len+1)))) :=
    coherentNerveVertexEquiv B (a i.as.down).down
  have hg (i : SimplicialThickening (ULift.{u} (Fin (d.len+1)))) :
      F.obj (g i) = b.obj i := by
    obtain ⟨⟨i⟩⟩ := i
    rw [show g ⟨⟨i⟩⟩ = (a i).down.obj ⟨⟨0⟩⟩ from coherentNerveVertexEquiv_eval _]
    exact congrArg (simplicialNerveVertexEquiv D) (h i)
  obtain ⟨c, ⟨he, hc⟩, hu⟩ := existsUnique_enrichedLift F hF b g hg
  refine ⟨ULift.up c, ⟨hc, fun i ↦ ?_⟩, fun k hk ↦ ?_⟩
  · apply ULift.down_injective
    apply (coherentNerveVertexEquiv B).injective
    rw [coherentNerveVertexEquiv_eval]
    exact congrFun he ⟨⟨i⟩⟩
  · apply ULift.down_injective
    apply hu
    refine ⟨funext (fun i ↦ ?_), hk.1⟩
    have hi := congrArg (fun t ↦ coherentNerveVertexEquiv B t.down) (hk.2 i.as.down)
    rw [coherentNerveVertexEquiv_eval] at hi
    exact hi

set_option backward.isDefEq.respectTransparency false in
private theorem uniqueSimplexLifts_iso_comp {X Y Z : SSet.{v}} (e : X ≅ Y) {f : Y ⟶ Z}
    (hf : HasUniqueSimplexLiftsWithVertices f) : HasUniqueSimplexLiftsWithVertices (e.hom ≫ f) := by
  intro d b a ha
  obtain ⟨c, ⟨hc, hcv⟩, hu⟩ := hf d b (fun i ↦ e.hom.app (op ⦋0⦌) (a i)) ha
  refine ⟨e.inv.app (op d) c, ⟨?_, ?_⟩, ?_⟩
  · change f.app (op d) (e.hom.app (op d) (e.inv.app (op d) c)) = b
    rw [Iso.inv_hom_id_app_apply, hc]
  · intro i
    rw [← ConcreteCategory.comp_apply, ← e.inv.naturality, ConcreteCategory.comp_apply, hcv,
      Iso.hom_inv_id_app_apply]
  · intro s hs
    apply (e.app (op d)).toEquiv.injective
    change e.hom.app (op d) s = e.hom.app (op d) (e.inv.app (op d) c)
    rw [Iso.inv_hom_id_app_apply]
    apply hu
    refine ⟨hs.1, fun i ↦ ?_⟩
    rw [← ConcreteCategory.comp_apply, ← e.hom.naturality, ConcreteCategory.comp_apply, hs.2]

private theorem uniqueSimplexLifts_ulift {X Y : SSet.{v}} {f : X ⟶ Y}
    (hf : HasUniqueSimplexLiftsWithVertices f) :
    HasUniqueSimplexLiftsWithVertices ((SSet.uliftFunctor.{w,v}).map f) := by
  intro d b a ha
  obtain ⟨c, ⟨hc, hcv⟩, hu⟩ := hf d b.down (fun i ↦ (a i).down)
    (fun i ↦ congrArg ULift.down (ha i))
  refine ⟨ULift.up c, ⟨ULift.down_injective hc, fun i ↦ ULift.down_injective (hcv i)⟩, fun z hz ↦ ?_⟩
  exact ULift.down_injective (hu z.down ⟨congrArg ULift.down hz.1, fun i ↦ congrArg ULift.down (hz.2 i)⟩)

private theorem uniqueSimplexLifts_spacesValueUniverseLift :
    HasUniqueSimplexLiftsWithVertices spacesValueUniverseLift.{u} :=
  uniqueSimplexLifts_iso_comp
    (((SSet.uliftFunctor.{u+2,u+1}).mapIso (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u})).symm)
    (uniqueSimplexLifts_liftedNerveMap kanValueUniverseLift kanValueUniverseLift_isIso_map)

private theorem fullyFaithful_lift_spacesValueUniverseLift :
    SimplicialMap.IsFullyFaithful ((SSet.uliftFunctor.{w,u+2}).map spacesValueUniverseLift.{u}) := by
  let : ((SSet.uliftFunctor.{u+2,u+1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 spaces.quasicategory
  let : ((SSet.uliftFunctor.{w,u+2}).obj ((SSet.uliftFunctor.{u+2,u+1}).obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : ((SSet.uliftFunctor.{w,u+2}).obj spaces.{u+1}).Quasicategory :=
    (quasicategory_ulift_iff _).2 spaces.quasicategory
  apply (fullyFaithful_iff_geometric _).2
  intro x y
  let : IsIso (rightMappingSpaceMap ((SSet.uliftFunctor.{w,u+2}).map spacesValueUniverseLift.{u}) x y) :=
    isIso_rightMappingSpaceMap_of_uniqueLifts
      (uniqueSimplexLifts_ulift uniqueSimplexLifts_spacesValueUniverseLift) x y
  exact simplicialGeometricWeakEquivalences.of_isIso _

end
end HigherToposTheory.PresentableRepresentability
