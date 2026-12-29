module

import all HigherToposTheory.Chapter6.SpacesRelativeHomotopyExactness
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter6.SpacesArrowShapeModel
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.OriginalHemisphereKanExactness
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Chapter6.RelativeHomotopyKanBoundary
import HigherToposTheory.Foundations.SimplicialHomotopyExactSequence
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundary
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.RelativeSphereCoordinates
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.PullbackConeComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedSphereTarget
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereCoordinates
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter6.ArrowShapeLimits

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
variable {x : spaces.{u} _⦋0⦌}
    {a b c : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})) _⦋0⦌}
    (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections x)

def actFiber (l : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :=
  fiberπ₀Map (exists_edge_homMk_eq l).choose s

theorem actEdge (l : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (g : Edge a b)
    (h : homMk g = l) : actFiber s l = fiberπ₀Map g s :=
  fiberπ₀Map_eq_of_homMk_eq ((exists_edge_homMk_eq l).choose_spec.trans h.symm) s

theorem actComp (l : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    (m : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) (z : π₀ (pointSliceFiber a s)) :
    actFiber s (l ≫ m) z = actFiber s m (actFiber s l z) := by
  obtain ⟨e,he⟩ := exists_edge_homMk_eq l
  obtain ⟨f,hf⟩ := exists_edge_homMk_eq m
  obtain ⟨g,hg⟩ := exists_edge_homMk_eq (l ≫ m)
  obtain ⟨w⟩ := compStruct_of_homMk_comp_eq ((congrArg₂ CategoryStruct.comp he hf).trans hg.symm)
  rw [actEdge s _ g hg,actEdge s _ e he,actEdge s _ f hf,fiberπ₀Map_comp w]
  rfl

end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] kanComplex_liftedY fibration_liftedSpacesHom_inst
local instance : ModelCategory SSet.{u+1} := kanQuillenModelCategory
variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]
    (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) (S : RelativeHomotopySeq (spacesEdgeOfHom p))
open SimplicialHomotopyGroup
variable (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X))

attribute [local instance] quasicategory_simplicialOvercategory

theorem readPullLeg {R : SSet.{u+1}} (r : R _⦋0⦌) {n : ℕ}
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    (z : π₀ (pointSliceFiber (pullV p r Q) s))
    (k : Equator (n+1) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (n+1)) = r) :
    actFiber s (pullLeg r Q S.cones k hk) z = srcRaw p E S s r Q z k hk :=
  congrFun (actEdge s _ (pullCone p E S r (n+1) Q k hk s).choose
    (pullCone p E S r (n+1) Q k hk s).choose_spec.1) z

theorem readRelLeg {R : SSet.{u+1}} (r : R _⦋0⦌) {n : ℕ}
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R)))
    (z : π₀ (pointSliceFiber (relV p r Q) s))
    (k : Equator n ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex n) = r) :
    actFiber s (relLeg S.cones n Q r k hk) z = tgtRaw p E S s r Q z k hk := by
  let g := fibJoinToArrowEdge p S n
  have hg := homMk_fibJoinToArrowEdge p S n
  apply (fiberπ₀Map_bijective_of_isIso g (by unfold g; rw [hg]; infer_instance) s).1
  have w := (relCone p E S r n Q k hk s).choose_spec
  refine Eq.trans ?_ (w.2 z).choose_spec.1.symm
  refine (congrFun (actEdge s _ g hg).symm _).trans ?_
  rw [← actComp,relLeg,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact congrFun (actEdge s _ _ w.1) z

end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] kanComplex_liftedY fibration_liftedSpacesHom_inst
local instance : ModelCategory SSet.{u+1} := kanQuillenModelCategory
variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]
    (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) (S : RelativeHomotopySeq (spacesEdgeOfHom p))
open SimplicialHomotopyGroup
variable (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X))

attribute [local instance] quasicategory_simplicialOvercategory

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem thirdAction {m : ℕ} {W R W' R' : SSet.{u+1}} [R.KanComplex] [R'.KanComplex]
    {r : R _⦋0⦌} {r' : R' _⦋0⦌}
    {i₁ i₂ : Equator (m+2) ⟶ W} {j : W ⟶ R} {c : Equator (m+2) ⟶ R}
    {i₁' i₂' : Equator (m+1) ⟶ W'} {j' : W' ⟶ R'} {c' : Equator (m+1) ⟶ R'}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (h' : IsSphereComultiplication i₁' i₂' j' r' c')
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    (Q' : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R')))
    (z : π₀ (pointSliceFiber (pullV p r Q) s))
    (z' : π₀ (pointSliceFiber (relV p r' Q') s)) :
    let A := fun k hk => actFiber s (pullLeg r Q S.cones (n := m+1) k hk ≫ S.cones.rawδ (m+1)) z
    let B := fun k hk => actFiber s (relLeg S.cones (m+1) Q' r' k hk) z'
    B (i₁' ≫ j') h'.inl_app = A (i₁ ≫ j) h.inl_app →
    B (i₂' ≫ j') h'.inr_app = A (i₂ ≫ j) h.inr_app →
    B c' h'.comul_app = A c h.comul_app := by
  obtain ⟨E⟩ := exists_arrowFiber_sectionEquivalence (spacesEdgeOfHom p)
  obtain ⟨g,hg⟩ := exists_edge_homMk_eq (S.cones.rawδ (m+1))
  intro A B
  have hu (k : Equator (m+2) ⟶ R) (hk : k.app (op ⦋0⦌) (boundaryLastVertex (m+2)) = r) :
      A k hk = fiberπ₀Map g s (srcRaw p E S s r Q z k hk) := by
    unfold A
    rw [actComp,actEdge s _ g hg,readPullLeg p E S s r Q z k hk]
  have hv (k : Equator (m+1) ⟶ R') (hk : k.app (op ⦋0⦌) (boundaryLastVertex (m+1)) = r') :
      B k hk = tgtRaw p E S s r' Q' z' k hk := readRelLeg p E S s r' Q' z' k hk
  simp only [hu,hv]
  exact rawThird p E S s h h' Q Q' z z' g hg

end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] kanComplex_liftedY fibration_liftedSpacesHom_inst
local instance : ModelCategory SSet.{u+1} := kanQuillenModelCategory
variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]
    (E : ArrowFiberEquivalence (spacesEdgeOfHom p)) (S : RelativeHomotopySeq (spacesEdgeOfHom p))
open SimplicialHomotopyGroup
variable (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (spaces.ofKan X))

attribute [local instance] quasicategory_simplicialOvercategory
theorem realizeBundle {D : SSet.{u+1}} [D.Quasicategory] (hX : IsInfinityTopos.{u,u+1} D)
    {x y : D _⦋0⦌} {f : Edge x y} (B : ArrowConeBundle f) :
    ∃ S : RelativeHomotopySeq f, S.cones = B := by
  have mkT : ∀ {s : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ D)) _⦋0⦌}
      (σ : Edge (overcategoryVertex (Edge.id x)) s), Nonempty (PointedZeroTruncData σ) := fun σ ↦ by
    obtain ⟨t, τ, hτ, -⟩ := hX.exists_isLocalizationMorphism_overcategory (n := 0) (by simp) _
    obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom (homMk σ ≫ homMk τ)
    exact ⟨⟨⟨t, b⟩, τ, hτ, hb.symm⟩⟩
  exact ⟨⟨B, fun n ↦ (mkT _).some, fun n ↦ (mkT _).some, fun n ↦ (mkT _).some⟩,rfl⟩
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem bundleThird (B₀ : ArrowConeBundle (spacesEdgeOfHom p)) {m : ℕ} {W R W' R' : SSet.{u+1}} [R.KanComplex] [R'.KanComplex]
    {r : R _⦋0⦌} {r' : R' _⦋0⦌}
    {i₁ i₂ : Equator (m+2) ⟶ W} {j : W ⟶ R} {c : Equator (m+2) ⟶ R}
    {i₁' i₂' : Equator (m+1) ⟶ W'} {j' : W' ⟶ R'} {c' : Equator (m+1) ⟶ R'}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (h' : IsSphereComultiplication i₁' i₂' j' r' c')
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (incl r)))
    (Q' : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj (stdSimplex.isTerminalObj₀.from R')))
    (z : π₀ (pointSliceFiber (pullV p r Q) s))
    (z' : π₀ (pointSliceFiber (relV p r' Q') s)) :
    let A := fun k hk => actFiber s (pullLeg r Q B₀ (n := m+1) k hk ≫ B₀.rawδ (m+1)) z
    let B := fun k hk => actFiber s (relLeg B₀ (m+1) Q' r' k hk) z'
    B (i₁' ≫ j') h'.inl_app = A (i₁ ≫ j) h.inl_app →
    B (i₂' ≫ j') h'.inr_app = A (i₂ ≫ j) h.inr_app →
    B c' h'.comul_app = A c h.comul_app := by
  obtain ⟨S₀,rfl⟩ := realizeBundle isInfinityTopos_spaces B₀
  exact thirdAction p S₀ s h h' Q Q' z z'
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
def ComponentThird {x y : spaces.{u} _⦋0⦌} (e : Edge x y) : Prop :=
  ∀ (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections x)
    (B₀ : ArrowConeBundle e) {m : ℕ} {W R W' R' : SSet.{u+1}} [R.KanComplex] [R'.KanComplex]
    {r : R _⦋0⦌} {r' : R' _⦋0⦌}
    {i₁ i₂ : Equator (m+2) ⟶ W} {j : W ⟶ R} {c : Equator (m+2) ⟶ R}
    {i₁' i₂' : Equator (m+1) ⟶ W'} {j' : W' ⟶ R'} {c' : Equator (m+1) ⟶ R'}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (h' : IsSphereComultiplication i₁' i₂' j' r' c')
    (Q : EdgeLimitCone e (arrowShapeProj (incl r)))
    (Q' : EdgeLimitCone e (arrowShapeProj (stdSimplex.isTerminalObj₀.from R')))
    (z : π₀ (pointSliceFiber (Q.eval (pv r) (arrowShapeProj_zero_app _ _)) s))
    (z' : π₀ (pointSliceFiber (Q'.eval (av r') (arrowShapeProj_zero_app _ _)) s)),
    let A := fun k hk => actFiber s (pullLeg r Q B₀ (n := m+1) k hk ≫ B₀.rawδ (m+1)) z
    let B := fun k hk => actFiber s (relLeg B₀ (m+1) Q' r' k hk) z'
    B (i₁' ≫ j') h'.inl_app = A (i₁ ≫ j) h.inl_app →
    B (i₂' ≫ j') h'.inr_app = A (i₂ ≫ j) h.inr_app →
    B c' h'.comul_app = A c h.comul_app

theorem componentThird_fibration {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom] :
    ComponentThird (spacesEdgeOfHom p) := by
  intro s B m W R W' R' _ _ r r' i₁ i₂ j c i₁' i₂' j' c' h h' Q Q' z z'
  exact bundleThird p s B h h' Q Q' z z'
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
theorem actSquare {x : spaces.{u} _⦋0⦌}
    {a b c a' b' c' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u})) _⦋0⦌}
    (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections x)
    (z : π₀ (pointSliceFiber a s))
    (g : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b)
    {l : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c}
    {r : HomotopyCategory.mk a ⟶ HomotopyCategory.mk c}
    {l' : HomotopyCategory.mk b' ⟶ HomotopyCategory.mk c'}
    {r' : HomotopyCategory.mk a' ⟶ HomotopyCategory.mk c'}
    {ha : a = a'} {hb : b = b'} {hc : c = c'}
    (hl : l ≫ eqToHom (congrArg HomotopyCategory.mk hc) =
      eqToHom (congrArg HomotopyCategory.mk hb) ≫ l')
    (hr : r ≫ eqToHom (congrArg HomotopyCategory.mk hc) =
      eqToHom (congrArg HomotopyCategory.mk ha) ≫ r') :
    (actFiber s (g ≫ l) z = actFiber s r z ↔
      actFiber s l' (actFiber s (eqToHom (congrArg HomotopyCategory.mk hb)) (actFiber s g z)) =
      actFiber s r' (actFiber s (eqToHom (congrArg HomotopyCategory.mk ha)) z)) := by
  subst c'
  rw [eqToHom_refl, Category.comp_id] at hl hr
  rw [← actComp s _ l', ← actComp s _ r', ← hl, ← hr, actComp]
end
end HigherToposTheory.RelativeHomotopySequence
end

section
open CategoryTheory Limits Simplicial SSet Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
universe u
namespace HigherToposTheory.RelativeHomotopySequence
open SSet.HomotopyCategory
noncomputable section
attribute [local instance] quasicategory_simplicialOvercategory
open ArrowConeBundle
set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
theorem testThird {C : SSet.{u+1}} [C.Quasicategory]
    {x y : C _⦋0⦌} {e : Edge x y}
    (F : C ⟶ spaces.{u}) (hF : ∀ {K : SSet.{u+1}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u+1}) K ⟶ C),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F))
    (hTest : ComponentThird (e.map F))
    (B : ArrowConeBundle e) {m : ℕ} {W R W' R' : SSet.{u+1}} [R.KanComplex] [R'.KanComplex]
    {r : R _⦋0⦌} {r' : R' _⦋0⦌}
    {i₁ i₂ : Equator (m+2) ⟶ W} {j : W ⟶ R} {c : Equator (m+2) ⟶ R}
    {i₁' i₂' : Equator (m+1) ⟶ W'} {j' : W' ⟶ R'} {c' : Equator (m+1) ⟶ R'}
    (h : IsSphereComultiplication i₁ i₂ j r c)
    (h' : IsSphereComultiplication i₁' i₂' j' r' c')
    (Q : EdgeLimitCone e (arrowShapeProj (pc r)))
    (Q' : EdgeLimitCone e (arrowShapeProj (stdSimplex.isTerminalObj₀.from R')))
    (hQ : IsLimitDiagram (Q.cone ≫ F)) (hQ' : IsLimitDiagram (Q'.cone ≫ F))
    (g : HomotopyCategory.mk (Q.eval (pv r) (arrowShapeProj_zero_app _ _)) ⟶
      HomotopyCategory.mk (Q'.eval (av r') (arrowShapeProj_zero_app _ _)))
    (s : (Δ[0] : SSet.{u+1}) ⟶ spacesBaseSections (F.app (op ⦋0⦌) x))
    (z : π₀ (pointSliceFiber ((pointSliceMap F x).app (op ⦋0⦌)
      (Q.eval (pv r) (arrowShapeProj_zero_app _ _))) s)) :
    let L := fun k hk => pullLeg r Q B (n := m+1) k hk ≫ B.rawδ (m+1)
    let T := fun k hk => g ≫ relLeg B (m+1) Q' r' k hk
    let M := mapHomotopyCategory (pointSliceMap F x)
    T (i₁' ≫ j') h'.inl_app = L (i₁ ≫ j) h.inl_app →
    T (i₂' ≫ j') h'.inr_app = L (i₂ ≫ j) h.inr_app →
    actFiber s (M.map (T c' h'.comul_app)) z = actFiber s (M.map (L c h.comul_app)) z := by
  intro L T M h₁ h₂
  let _ := finite_fibJoinShape.{u+1} (m+1)
  have H := fun (k : Equator (m+2) ⟶ R) hk (k' : Equator (m+1) ⟶ R') hk' =>
    actSquare s z (M.map g)
      (ha := Q.eval_map F hQ (pv r) (arrowShapeProj_zero_app _ _))
      (hb := Q'.eval_map F hQ' (av r') (arrowShapeProj_zero_app _ _))
      (hc := (B.fibJoin (m+1)).eval_map F (hF _ (B.fibJoin (m+1)).isLimit)
        (fibJoinBase (m+1)) (fibJoinBase_proj _))
      (mapRelLeg B F hF r' Q' hQ' k' hk') (mapPullBoundary B F hF r Q hQ k hk)
  unfold T at h₁ h₂ ⊢
  rw [M.map_comp]
  apply (H c h.comul_app c' h'.comul_app).2
  apply hTest s (B.map F hF) h h' (Q.map F hQ) (Q'.map F hQ')
  · apply (H (i₁ ≫ j) h.inl_app (i₁' ≫ j') h'.inl_app).1
    erw [← M.map_comp, h₁]
  · apply (H (i₂ ≫ j) h.inr_app (i₂' ≫ j') h'.inr_app).1
    erw [← M.map_comp, h₂]
end
end HigherToposTheory.RelativeHomotopySequence
end
