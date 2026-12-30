module

import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter2.RightFibrationEquivalences
import all HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.NerveTriangleLifts
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification

/-!
# Cancellation of Cartesian lifts and transport of the band condition through triangles
-/

section
open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.RelativeBandFunctor
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace SignObstruction
private theorem stripTransport {C : Type*} [Category* C] {a b a' b' : C}
    (ha : a = a') (hb : b = b') (s : a ⟶ b)
    (h : IsIso (eqToHom ha.symm ≫ s ≫ eqToHom hb)) : IsIso s := by
  subst a' b'
  simpa using h

theorem checkVerticalCancellation {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {a b : RelativeBand hX} (s : a ⟶ b)
    (hs : IsIso ((relativeBandToBase hX).map s))
    (v : a ⟶ a) (he : v ≫ s = s) : v = 𝟙 a := by
  let := quasicategory_discreteArrowCart hX
  have hm := stripTransport a.mapTarget_obj_arrowVertex b.mapTarget_obj_arrowVertex
    ((SSet.mapHomotopyCategory (discreteArrowCartTarget X)).map s.hom) hs
  obtain ⟨e, heq, _⟩ := s.isGroupHom
  have hi : IsIso s.hom := by
    rw [← heq, SSet.mapHomotopyCategory_map_homMk] at hm
    rw [← heq]
    exact isIso_homMk_of_isRightFibration (discreteArrowCartTarget X)
      (isRightFibration_discreteArrowCartTarget hX) e hm
  apply RelativeBand.Hom.ext
  apply (cancel_mono s.hom).mp
  exact congrArg (fun f : a ⟶ b => f.hom) (he.trans (Category.id_comp s).symm)

theorem checkOrdinaryProjection {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {a b : RelativeBand hX}
    (w : a ⟶ b) (v : a ⟶ a) (hv : v ≠ 𝟙 a)
    (hbase : (relativeBandToBase hX).map v = 𝟙 ((relativeBandToBase hX).obj a))
    (hfix : v ≫ w = w) : ¬ (relativeBandToBase hX).IsPreFibered := by
  intro hpf
  let p := relativeBandToBase hX
  obtain ⟨d, t, ht⟩ := CategoryTheory.IsPreFibered.exists_isCartesian p (a := b) rfl (p.map w)
  have hl : p.IsHomLift (𝟙 (p.obj a)) v := by
    rw [← show p.map v = 𝟙 (p.obj a) from hbase]
    infer_instance
  let s := Functor.IsCartesian.map p (p.map w) t w
  have hs : s ≫ t = w := Functor.IsCartesian.fac p (p.map w) t w
  have hi : IsIso (p.map s) := by
    rw [CategoryTheory.IsHomLift.fac' p (𝟙 (p.obj a)) s]
    infer_instance
  exact hv (checkVerticalCancellation hX s hi v
    (Functor.IsCartesian.ext p (p.map w) t (v ≫ s) s (by rw [Category.assoc, hs, hfix])))

example {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {a b : RelativeBand hX}
    (w : a ⟶ b) (v : a ⟶ a) (hv : v ≠ 𝟙 a)
    (hbase : (relativeBandToBase hX).map v = 𝟙 ((relativeBandToBase hX).obj a))
    (hfix : v ≫ w = w) : ¬ (relativeBandToBase hX).IsFibered := by
  intro hf
  exact checkOrdinaryProjection hX w v hv hbase hfix inferInstance

end SignObstruction

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.RelativeBandFunctor
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace SignObstruction
noncomputable section

def negateZ : Discrete ℤ ⥤ Discrete ℤ :=
  Discrete.functor (fun n ↦ Discrete.mk (-n))

def readZ : π₀ (nerve (Discrete ℤ)) → ℤ :=
  π₀.lift (fun x ↦ (nerveEquiv x).as) fun x y e ↦ by
    have h₀ : e.edge.obj 0 = nerveEquiv x := congrArg nerveEquiv e.src_eq
    have h₁ : e.edge.obj 1 = nerveEquiv y := congrArg nerveEquiv e.tgt_eq
    rw [← h₀, ← h₁]
    exact Discrete.eq_of_hom (e.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

theorem negateZ_moves_one :
    let c := π₀.mk (X := nerve (Discrete ℤ)) (nerveEquiv.symm (Discrete.mk 1))
    mapπ₀ (nerveMap negateZ) c ≠ c := by
  intro c h
  have he := congrArg readZ h
  change (-1 : ℤ) = 1 at he
  exact (by decide : (-1 : ℤ) ≠ 1) he

theorem negation_not_id {x : spaces.{0} _⦋0⦌} (e : Edge x x)
    (i : (spaces.vertexEquiv x).obj ≅ nerve (Discrete ℤ))
    (hn : i.inv ≫ (spacesHom e).hom ≫ i.hom = nerveMap negateZ) :
    homMk e ≠ 𝟙 _ := by
  intro h
  have hp := mapπ₀_spacesHom_eq_of_homMk_eq (h.trans (HomotopyCategory.homMk_id x).symm)
  rw [spacesHom_id] at hp
  apply negateZ_moves_one
  rw [← hn, mapπ₀_comp_apply, mapπ₀_comp_apply, hp]
  change mapπ₀ i.hom (mapπ₀ (𝟙 _) (mapπ₀ i.inv _)) = _
  rw [mapπ₀_id_apply, ← mapπ₀_comp_apply, i.inv_hom_id, mapπ₀_id_apply]

def sourceEval : discreteArrowCart spaces.{0} ⟶ spaces.{0} :=
  discreteArrowCartIncl spaces.{0} ≫ arrowEndpoint spaces.{0} 0

theorem band_negation {hX : IsInfinityTopos.{0, 1} spaces.{0}}
    (a : RelativeBand hX) (s : Edge a.arrowVertex a.arrowVertex)
    (hg : IsGroupPullbackHom hX a a (homMk s))
    (i : (spaces.vertexEquiv (sourceEval.app (op ⦋0⦌) a.arrowVertex)).obj ≅
      nerve (Discrete ℤ))
    (hn : i.inv ≫ (spacesHom (s.map sourceEval)).hom ≫ i.hom = nerveMap negateZ)
    (ht : s.map (discreteArrowCartTarget spaces.{0}) =
      Edge.id ((discreteArrowCartTarget spaces.{0}).app (op ⦋0⦌) a.arrowVertex)) :
    ∃ v : a ⟶ a, v.hom = homMk s ∧ v ≠ 𝟙 a ∧
      (relativeBandToBase hX).map v = 𝟙 ((relativeBandToBase hX).obj a) := by
  let v : a ⟶ a := ⟨homMk s, hg⟩
  refine ⟨v, rfl, ?_, ?_⟩
  · intro he
    have he' : homMk s = 𝟙 _ := congrArg (fun f : a ⟶ a ↦ f.hom) he
    apply negation_not_id (s.map sourceEval) i hn
    rw [← SSet.mapHomotopyCategory_map_homMk, he', CategoryTheory.Functor.map_id]
    rfl
  · change eqToHom a.mapTarget_obj_arrowVertex.symm ≫
      (SSet.mapHomotopyCategory (discreteArrowCartTarget spaces.{0})).map (homMk s) ≫
      eqToHom a.mapTarget_obj_arrowVertex = 𝟙 _
    rw [SSet.mapHomotopyCategory_map_homMk, ht, HomotopyCategory.homMk_id]
    change eqToHom a.mapTarget_obj_arrowVertex.symm ≫ 𝟙 _ ≫ eqToHom a.mapTarget_obj_arrowVertex = 𝟙 _
    rw [Category.id_comp, eqToHom_trans, eqToHom_refl]

end
end SignObstruction

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (cylinderMappingFiberVertexEquiv
  cylinderMappingFiberComponentsEquiv cylinderMappingFiberComponentsEquiv_mk)
open scoped Simplicial

namespace HigherToposTheory.RelativeBandFunctor.PrismPath

private theorem restrictFull {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    {x y : (fullSubcategory C P : SSet.{u}) _⦋0⦌} (f g : Edge x y)
    (h : homMk (f.map (fullSubcategory C P).ι) = homMk (g.map (fullSubcategory C P).ι)) :
    homMk f = homMk g := by
  let : (fullSubcategory C P : SSet.{u}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  apply ff.map_injective
  rwa [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]

private theorem restrictCart {C S : SSet.{u}} [C.Quasicategory]
    {p : C ⟶ S} (hp : IsCartesianFibration p)
    {x y : (cartesianEdgeSubcomplex p : SSet.{u}) _⦋0⦌} (f g : Edge x y)
    (h : homMk (f.map (cartesianEdgeSubcomplex p).ι) =
      homMk (g.map (cartesianEdgeSubcomplex p).ι)) : homMk f = homMk g := by
  let i := (cartesianEdgeSubcomplex p).ι
  have hc : homMk (f.map i) ≫ homMk ((Edge.id y).map i) = homMk (g.map i) := by
    rw [Edge.map_id, HomotopyCategory.homMk_id, Category.comp_id]
    exact h
  obtain ⟨t⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hc
  have mem : t.simplex ∈ (cartesianEdgeSubcomplex p).obj (op ⦋2⦌) := by
    apply (mem_cartesianEdgeSubcomplex_iff _).2
    intro a
    rcases stdSimplex_two_edge_cases a with ha | rfl | rfl | rfl
    · exact hp.isCartesianEdge_comp_of_apply_eq a ha _
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
      have H := (mem_cartesianEdgeSubcomplex_iff _).1 (Edge.id y).edge.property (𝟙 _)
      rw [Category.id_comp] at H
      exact H
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
      have H := (mem_cartesianEdgeSubcomplex_iff _).1 g.edge.property (𝟙 _)
      rw [Category.id_comp] at H
      exact H
    · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
      have H := (mem_cartesianEdgeSubcomplex_iff _).1 f.edge.property (𝟙 _)
      rw [Category.id_comp] at H
      exact H
  let s : Edge.CompStruct f (Edge.id y) g :=
    Edge.CompStruct.mk ⟨t.simplex, mem⟩ (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁)
  have hs := HomotopyCategory.homMk_comp_homMk s
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at hs

private theorem ambient {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f g : Edge x y)
    (H : Edge ((cylinderMappingFiberVertexEquiv x y).symm f)
      ((cylinderMappingFiberVertexEquiv x y).symm g)) : homMk f = homMk g := by
  have h := congrArg (cylinderMappingFiberComponentsEquiv x y) (π₀.sound H)
  rwa [cylinderMappingFiberComponentsEquiv_mk, cylinderMappingFiberComponentsEquiv_mk,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

set_option maxHeartbeats 800000 in
/-- The path lives in the ambient arrow mapping space. Its target evaluation can
move through a loop, even when the two square endpoints have the same base edge. -/
theorem band_eq_of_prism {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {a b : RelativeBand hX} (u₁ u₂ : a ⟶ b)
    (f g : Edge a.arrowVertex b.arrowVertex) (hf : homMk f = u₁.hom) (hg : homMk g = u₂.hom)
    (H : Edge ((cylinderMappingFiberVertexEquiv _ _).symm (f.map (discreteArrowCartIncl X)))
      ((cylinderMappingFiberVertexEquiv _ _).symm (g.map (discreteArrowCartIncl X)))) :
    u₁ = u₂ := by
  apply RelativeBand.Hom.ext
  rw [← hf, ← hg]
  have hp : IsCartesianFibration (arrowClassTarget (truncatedArrows X 2)) :=
    isCartesianFibration_truncatedArrowTarget 2 fun p ↦ by
      obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩
  have := hp.innerFibration
  let : (truncatedArrowFullSubcategory X 2 : SSet.{u+1}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (arrowClassTarget (truncatedArrows X 2))
  apply restrictCart hp f g
  let i := (truncatedArrowPullbackSubcategory X 2).ι
  exact restrictFull (fun x ↦ arrowVertexEquiv X (HomotopyCategory.objEquiv x) ∈
    truncatedArrows X 2) (f.map i) (g.map i) (ambient _ _ H)

end HigherToposTheory.RelativeBandFunctor.PrismPath

namespace SignObstruction
theorem sign_obstruction {hX : IsInfinityTopos.{0, 1} spaces.{0}}
    (a : RelativeBand hX) (s : Edge a.arrowVertex a.arrowVertex)
    (hg : IsGroupPullbackHom hX a a (homMk s))
    (i : (spaces.vertexEquiv (sourceEval.app (op ⦋0⦌) a.arrowVertex)).obj ≅
      nerve (Discrete ℤ))
    (hn : i.inv ≫ (spacesHom (s.map sourceEval)).hom ≫ i.hom = nerveMap negateZ)
    (ht : s.map (discreteArrowCartTarget spaces.{0}) =
      Edge.id ((discreteArrowCartTarget spaces.{0}).app (op ⦋0⦌) a.arrowVertex))
    {b : RelativeBand hX} (w : a ⟶ b)
    (f g : Edge a.arrowVertex b.arrowVertex)
    (hf : homMk f = homMk s ≫ w.hom) (hg' : homMk g = w.hom)
    (H : Edge ((cylinderMappingFiberVertexEquiv _ _).symm (f.map (discreteArrowCartIncl spaces.{0})))
      ((cylinderMappingFiberVertexEquiv _ _).symm (g.map (discreteArrowCartIncl spaces.{0})))) :
    ¬ (relativeBandToBase hX).IsPreFibered := by
  obtain ⟨v, hv, hne, hbase⟩ := band_negation a s hg i hn ht
  refine checkOrdinaryProjection hX w v hne hbase ?_
  apply PrismPath.band_eq_of_prism (v ≫ w) w f g _ hg' H
  change homMk f = v.hom ≫ w.hom
  rw [hv, hf]
end SignObstruction

namespace HigherToposTheory.RelativeBandFunctor.PrismPath
set_option maxHeartbeats 800000 in
theorem band_eq_of_ambient {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {a b : RelativeBand hX} (v w : a ⟶ b)
    (h : (SSet.mapHomotopyCategory (discreteArrowCartIncl X)).map v.hom =
      (SSet.mapHomotopyCategory (discreteArrowCartIncl X)).map w.hom) :
    v = w := by
  obtain ⟨f, hf, _⟩ := v.isGroupHom
  obtain ⟨g, hg, _⟩ := w.isGroupHom
  rw [← hf, ← hg, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk] at h
  apply RelativeBand.Hom.ext
  rw [← hf, ← hg]
  have hp : IsCartesianFibration (arrowClassTarget (truncatedArrows X 2)) :=
    isCartesianFibration_truncatedArrowTarget 2 fun p ↦ by
      obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram (horn 2 2) p
      exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
        (isInfinityLimit_iff_isLimitDiagram p _).2 (by simpa using hlim)⟩
  have := hp.innerFibration
  let : (truncatedArrowFullSubcategory X 2 : SSet.{u+1}).Quasicategory :=
    SSet.quasicategory_of_innerFibration (arrowClassTarget (truncatedArrows X 2))
  apply restrictCart hp f g
  let i := (truncatedArrowPullbackSubcategory X 2).ι
  exact restrictFull (fun x ↦ arrowVertexEquiv X (HomotopyCategory.objEquiv x) ∈
    truncatedArrows X 2) (f.map i) (g.map i) h
end HigherToposTheory.RelativeBandFunctor.PrismPath

namespace SignObstruction
theorem obstruction_of_ambient {hX : IsInfinityTopos.{0, 1} spaces.{0}}
    (a : RelativeBand hX) (s : Edge a.arrowVertex a.arrowVertex)
    (hg : IsGroupPullbackHom hX a a (homMk s))
    (i : (spaces.vertexEquiv (sourceEval.app (op ⦋0⦌) a.arrowVertex)).obj ≅
      nerve (Discrete ℤ))
    (hn : i.inv ≫ (spacesHom (s.map sourceEval)).hom ≫ i.hom = nerveMap negateZ)
    (ht : s.map (discreteArrowCartTarget spaces.{0}) =
      Edge.id ((discreteArrowCartTarget spaces.{0}).app (op ⦋0⦌) a.arrowVertex))
    {b : RelativeBand hX} (w : a ⟶ b)
    (H : homMk (s.map (discreteArrowCartIncl spaces.{0})) ≫
      (SSet.mapHomotopyCategory (discreteArrowCartIncl spaces.{0})).map w.hom =
      (SSet.mapHomotopyCategory (discreteArrowCartIncl spaces.{0})).map w.hom) :
    ¬ (relativeBandToBase hX).IsPreFibered := by
  obtain ⟨v, hv, hne, hbase⟩ := band_negation a s hg i hn ht
  refine checkOrdinaryProjection hX w v hne hbase ?_
  apply PrismPath.band_eq_of_ambient
  change (SSet.mapHomotopyCategory (discreteArrowCartIncl spaces.{0})).map (v.hom ≫ w.hom) = _
  rw [CategoryTheory.Functor.map_comp, hv, SSet.mapHomotopyCategory_map_homMk]
  exact H
end SignObstruction

end

section
open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    boundaryLastVertex componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    componentSubcomplex_kanComplex cylinderMappingFiberComponentsEquiv_mk
    cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv
    cylinderToPrefixPointJoin_zero_comp_std exists_edge_of_homotopyCategory_hom
    factors_componentSubcomplex_iff hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    leftMappingSpace leftMappingSpaceHomEquiv leftMappingSpaceHomEquiv_naturality
    leftMappingSpaceMap leftMappingSpaceMap_comp leftMappingSpaceMap_homEquiv
    leftMappingSpaceMap_id leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber_computation leftMappingSpace_kanComplex
    mem_componentSubcomplex_iff mem_componentSubcomplex_obj_zero rightFibrations)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section
variable {X : SSet.{u + 1}} [X.Quasicategory]
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
-- Adapt the triangle argument of full_fixedBandToBase to arbitrary bands.
theorem cancelGroup (hX : IsInfinityTopos.{u, u + 1} X)
    {a b c : RelativeBand hX} (α : HomotopyCategory.mk a.arrowVertex ⟶ HomotopyCategory.mk b.arrowVertex)
    (w : b ⟶ c) (z : a ⟶ c) (hα_comp : α ≫ w.hom = z.hom) :
    IsGroupPullbackHom hX a b α := by
    let : (discreteArrowCart X).Quasicategory := quasicategory_discreteArrowCart hX
    let : (sliceAt X a.base).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X b.base).Quasicategory := quasicategory_simplicialOvercategory _
    let : (sliceAt X c.base).Quasicategory := quasicategory_simplicialOvercategory _
    obtain ⟨s₁, hs₁⟩ : ∃ s : Edge a.arrowVertex b.arrowVertex, homMk s = α :=
      exists_edge_of_homotopyCategory_hom α
    obtain ⟨s₂, hs₂⟩ : ∃ s : Edge b.arrowVertex c.arrowVertex, homMk s = w.hom :=
      exists_edge_of_homotopyCategory_hom w.hom
    obtain ⟨s₁₂, hs₁₂⟩ : ∃ s : Edge a.arrowVertex c.arrowVertex, homMk s = z.hom :=
      exists_edge_of_homotopyCategory_hom z.hom
    have htri : homMk s₁ ≫ homMk s₂ = homMk s₁₂ := by rw [hs₁, hs₂, hs₁₂, hα_comp]
    obtain ⟨σ⟩ :=
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq htri
    obtain ⟨P₁⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
      ((s₁.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex)
    obtain ⟨P₂⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
      ((s₂.map (discreteArrowCartTarget X)).ofEq
        b.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex)
    obtain ⟨P₁₂⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
      ((s₁₂.map (discreteArrowCartTarget X)).ofEq
        a.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex)
    refine ⟨s₁, hs₁, P₁, ?_⟩
    let := sliceHomotopyCart hX a.base
    let := sliceHomotopyCart hX b.base
    let := sliceHomotopyCart hX c.base
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₁.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P₁
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₂.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P₂
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory P₁₂.functor) :=
      preservesFiniteProducts_slicePullbackFunctor hX P₁₂
    let : (SSet.mapHomotopyCategory P₁.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let : (SSet.mapHomotopyCategory P₂.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let : (SSet.mapHomotopyCategory P₁₂.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let := a.sliceGrpObj
    let := b.sliceGrpObj
    let := c.sliceGrpObj
    let mC2 : MonObj (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex)) :=
      (SSet.mapHomotopyCategory P₂.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)
    let mY1 : MonObj (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) b.sliceVertex)) :=
      (SSet.mapHomotopyCategory P₁.functor).monObjObj (HomotopyCategory.mk b.sliceVertex)
    let mC12 : MonObj (HomotopyCategory.mk
        (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex))) :=
      (SSet.mapHomotopyCategory P₁.functor).monObjObj
        (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex))
    let mC12' : MonObj (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex)) :=
      (SSet.mapHomotopyCategory P₁₂.functor).monObjObj (HomotopyCategory.mk c.sliceVertex)
    have hmon₂ : @IsMonHom _ _ _ (HomotopyCategory.mk b.sliceVertex)
        (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex)) _ mC2
        (sliceMapOfEdge s₂ P₂) :=
      isMonHom_sliceMapOfEdge_of_isGroupPullbackHom w.isGroupHom s₂ hs₂ P₂
    have hmon₁₂ : @IsMonHom _ _ _ (HomotopyCategory.mk a.sliceVertex)
        (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex)) _ mC12'
        (sliceMapOfEdge s₁₂ P₁₂) :=
      isMonHom_sliceMapOfEdge_of_isGroupPullbackHom z.isGroupHom s₁₂ hs₁₂ P₁₂
    have hEqComp := sliceMapOfEdge_comp σ P₁ P₂ P₁₂
    have : IsIso (sliceMapOfEdge s₂ P₂) := isIso_sliceMapOfEdge s₂ P₂
    let e₁ : Edge a.base b.base := (s₁.map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex b.discreteArrowCartTarget_arrowVertex
    let e₂ : Edge b.base c.base := (s₂.map (discreteArrowCartTarget X)).ofEq
      b.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex
    let e₁₂ : Edge a.base c.base := (s₁₂.map (discreteArrowCartTarget X)).ofEq
      a.discreteArrowCartTarget_arrowVertex c.discreteArrowCartTarget_arrowVertex
    let αBase : Edge.CompStruct e₁ e₂ e₁₂ :=
      Edge.CompStruct.mk ((discreteArrowCartTarget X).app (op ⦋2⦌) σ.simplex)
        (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 2, σ.d₂]; rfl)
        (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 0, σ.d₀]; rfl)
        (by rw [← SSet.δ_naturality_apply (discreteArrowCartTarget X) 1, σ.d₁]; rfl)
    let rightIso : HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) b.sliceVertex) ≅
        HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex) :=
      (SSet.mapHomotopyCategory P₁.functor).mapIso (asIso (sliceMapOfEdge s₂ P₂)) ≪≫
        SlicePullback.compIso αBase P₁ P₂ P₁₂ c.sliceVertex
    have hmon2' : @IsMonHom _ _ _ (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) b.sliceVertex))
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex)))
        mY1 mC12 (homotopyCategoryMap P₁.functor (sliceMapOfEdge s₂ P₂)) :=
      @Functor.map.instIsMonHom _ _ _ _ _ _ (SSet.mapHomotopyCategory P₁.functor) _
        (HomotopyCategory.mk b.sliceVertex)
        (HomotopyCategory.mk (P₂.functor.app (op ⦋0⦌) c.sliceVertex))
        _ mC2 (sliceMapOfEdge s₂ P₂) hmon₂
    have hmon3 : @IsMonHom _ _ _
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) (P₂.functor.app (op ⦋0⦌) c.sliceVertex)))
        (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex))
        mC12 mC12' (SlicePullback.compIso αBase P₁ P₂ P₁₂ c.sliceVertex).hom :=
      isMonHom_compIso_hom hX αBase P₁ P₂ P₁₂ c.sliceVertex
    have hRightMon : @IsMonHom _ _ _
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) b.sliceVertex))
        (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex))
        mY1 mC12' rightIso.hom :=
      @isMonHom_comp' _ _ _ _ _ _ mY1 mC12 mC12' _ _ hmon2' hmon3
    have hRightInv : @IsMonHom _ _ _
        (HomotopyCategory.mk (P₁₂.functor.app (op ⦋0⦌) c.sliceVertex))
        (HomotopyCategory.mk (P₁.functor.app (op ⦋0⦌) b.sliceVertex))
        mC12' mY1 rightIso.inv :=
      @isMonHom_inv_of_iso _ _ _ _ _ _ _ rightIso hRightMon
    have hfact : sliceMapOfEdge s₁ P₁ = sliceMapOfEdge s₁₂ P₁₂ ≫ rightIso.inv := by
      rw [← hEqComp, Category.assoc]
      change sliceMapOfEdge s₁ P₁ = sliceMapOfEdge s₁ P₁ ≫ (rightIso.hom ≫ rightIso.inv)
      rw [Iso.hom_inv_id, Category.comp_id]
    rw [hfact]
    exact @isMonHom_comp' _ _ _ _ _ _ _ mC12' mY1 _ _ hmon₁₂ hRightInv
end
end HigherToposTheory.RelativeBandFunctor

end
