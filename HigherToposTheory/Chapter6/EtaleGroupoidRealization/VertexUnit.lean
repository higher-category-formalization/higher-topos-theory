module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter6.UniversalFiberTransport
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjection
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnitNaturality
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComponent
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-! HTT 6.3.5.13 (b″), p. 625. Evaluate the forward chart on the given
fiber inclusion in the terminal shift comparison of Keima Akasaka
(Hub #4060, comment 8021263839). -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial
universe u v

namespace HigherToposTheory.ShiftSection
open MarkedSSet MarkedSimplicialPresheafDiagram
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {T S : SSet.{v}} {B D : SmallSimplicialCategory.{v}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)
  (F : MarkedSimplicialPresheafDiagram D)

private theorem test_precomp {X : MarkedSSetOver T}
    (g : X ⟶ (coherentMarkedUnstraighteningFunctor φ).obj ((restrict i).obj F)) :
    unstraighteningLabelProjectionTest p i φ ψ h F X
      ((Over.map (sharp.map p)).map g ≫ unstraighteningLabelProjection p i φ ψ h F) =
      ((coherentMarkedStraighteningAdjunction φ).homEquiv X _).symm g := by
  rw [Adjunction.homEquiv_counit, ← unstraighteningLabelProjectionTest_projection p i φ ψ h F]
  unfold unstraighteningLabelProjectionTest
  rw [(coherentMarkedStraighteningFunctor ψ).map_comp, Category.assoc, Functor.map_comp, ← Category.assoc,
    ← markedBaseChangeUnit_natural, Category.assoc]

include h in
private theorem unitLabel (X : MarkedSSetOver T) (s : Δ[0] ⟶ X.left.obj) :
    straighteningLabel (X.hom.hom ≫ p) ψ (SSet.yonedaEquiv s) =
      i.obj (straighteningLabel X.hom.hom φ (SSet.yonedaEquiv s)) := by
  unfold straighteningLabel straighteningRealizedVertex
  rw [NatTrans.comp_app, types_comp_apply, ← vertex_map]
  exact congrArg (fun f : coherentRealization.obj T ⟶ D ↦ f.obj
    (straighteningRealizedVertex (X.hom.hom.app _ (SSet.yonedaEquiv s)))) h

/-- Base change preserves the joined generator with its original label cast. -/
private theorem joinedUnit (X : MarkedSSetOver T) (s : Δ[0] ⟶ X.left.obj) :
    straighteningJoinedVertex X.hom.hom φ s ≫
      (component (markedBaseChangeUnit p i φ ψ h X)
        (straighteningLabel X.hom.hom φ (SSet.yonedaEquiv s))).hom =
    straighteningJoinedVertex (X.hom.hom ≫ p) ψ s ≫
      eqToHom (congrArg (coherentStraighteningPresheaf (X.hom.hom ≫ p) ψ).value
        (unitLabel p i φ ψ h X s)) := by
  let r := X.hom.hom
  have w : straighteningJoinedOrdinalSimplex r φ s ≫ originalBaseChangeConeMap r p i φ ψ h =
      straighteningJoinedOrdinalSimplex (r ≫ p) ψ s := by
    unfold straighteningJoinedOrdinalSimplex straighteningJoinedSimplex
    rw [Category.assoc, Category.assoc, originalBaseChangeConeMap_inl]
  have hc := homMap_comp w (joinedOrdinal_vertex_zero r φ s) (joinedOrdinal_vertex_last r φ s)
    (originalBaseChangeConeMap_old r p i φ ψ h _) (originalBaseChangeConeMap_apex r p i φ ψ h)
    ((joinedOrdinal_vertex_zero (r ≫ p) ψ s).trans
      (congrArg (coherentRelativeConeBase (r ≫ p) ψ).obj (unitLabel p i φ ψ h X s)))
    (joinedOrdinal_vertex_last (r ≫ p) ψ s)
  rw [markedBaseChangeUnit_component]
  unfold straighteningJoinedVertex
  rw [Category.assoc, hc, Category.assoc]
  simp [homMap, Category.assoc, eqToHom_trans]
  rfl

end

local notation "I₀" => straighteningPointIdentity

private abbrev unitOver (M : MarkedSSet.{v}) :
    overPointFunctor.obj M ⟶ (coherentMarkedUnstraighteningFunctor I₀).obj
      (markedPointConstantDiagram M) :=
  Over.homMk (markedPointUnitComparison M) (isTerminalSharpPoint.hom_ext _ _)

private abbrev unitTranspose (M : MarkedSSet.{v}) :=
  ((coherentMarkedStraighteningAdjunction I₀).homEquiv _ _).symm (unitOver M)

private theorem unitNaturality {M : MarkedSSet.{v}} (f : M ⟶ M) :
    (coherentMarkedStraighteningFunctor I₀).map (overPointFunctor.map f) ≫ unitTranspose M =
      unitTranspose M ≫ markedPointConstantDiagramMap f := by
  unfold unitTranspose
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  exact Over.OverMorphism.ext (markedPointUnitComparison_naturality f)

private theorem joinedFixed {X S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (r : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (m : Over.mk r ⟶ Over.mk r)
    (s : Δ[0] ⟶ X) (hs : s ≫ m.left = s) :
    straighteningJoinedVertex r φ s ≫ SimplicialPresheafDiagram.component
      ((coherentStraighteningFunctor φ).map m) (straighteningLabel r φ (SSet.yonedaEquiv s)) =
      straighteningJoinedVertex r φ s := by
  let L := coherentRelativeConeMap m.left (show m.left ≫ r = r from Over.w m) φ
  have w : straighteningJoinedOrdinalSimplex r φ s ≫ L =
      straighteningJoinedOrdinalSimplex r φ s := by
    unfold straighteningJoinedOrdinalSimplex L
    rw [Category.assoc, straighteningJoinedSimplex_naturality, hs]
  have hx : L.obj ((coherentRelativeConeBase r φ).obj (straighteningLabel r φ (SSet.yonedaEquiv s))) =
      (coherentRelativeConeBase r φ).obj (straighteningLabel r φ (SSet.yonedaEquiv s)) :=
    congrArg (fun k : B ⟶ coherentRelativeCone r φ ↦ k.obj (straighteningLabel r φ (SSet.yonedaEquiv s)))
      (coherentRelativeConeMap_base m.left (show m.left ≫ r = r from Over.w m) φ)
  have hy := coherentRelativeConeMap_apex φ m.left (show m.left ≫ r = r from Over.w m)
  rw [coherentStraighteningFunctor_map_component]
  change straighteningJoinedVertex r φ s ≫ homMap L hx hy = _
  unfold straighteningJoinedVertex
  rw [Category.assoc, homMap_comp w (joinedOrdinal_vertex_zero r φ s)
    (joinedOrdinal_vertex_last r φ s) hx hy (joinedOrdinal_vertex_zero r φ s)
      (joinedOrdinal_vertex_last r φ s)]

/-- Naturality for the constant endomorphism at `s` forces the transposed
unit to take the joined generator at `s` to `s` itself. -/
private theorem unitPoint (M : MarkedSSet.{v}) (s : Δ[0] ⟶ M.obj) :
    let r := (isTerminalSharpPoint.from M).hom
    straighteningJoinedVertex r I₀ s ≫ SimplicialPresheafDiagram.component
      (unitTranspose M).hom (straighteningLabel r I₀ (SSet.yonedaEquiv s)) = s := by
  intro r
  let f : M ⟶ M := ⟨SSet.const (SSet.yonedaEquiv s), fun {e} _ ↦ by
    rw [SSet.comp_const]
    exact M.const_mem _⟩
  let m : Over.mk r ⟶ Over.mk r := Over.homMk f.hom (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let b := straighteningLabel r I₀ (SSet.yonedaEquiv s)
  have h := congrArg (fun a ↦ SimplicialPresheafDiagram.component (MarkedSimplicialPresheafDiagram.Hom.hom a) b) (unitNaturality f)
  change SimplicialPresheafDiagram.component
    ((coherentStraighteningFunctor I₀).map m ≫ (unitTranspose M).hom) b =
    SimplicialPresheafDiagram.component
      ((unitTranspose M).hom ≫ (markedPointConstantDiagramMap f).hom) b at h
  rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
    pointConstantMap_component] at h
  have hs : s ≫ m.left = s := by
    change s ≫ SSet.const (SSet.yonedaEquiv s) = _
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hh := congrArg (straighteningJoinedVertex r I₀ s ≫ ·) h
  rw [← Category.assoc, joinedFixed r I₀ m s hs, ← Category.assoc] at hh
  exact hh.trans ((SSet.comp_const _ _).trans ((SSet.comp_const s _).symm.trans hs))

section
variable {T S : SSet.{v}} {B D : SmallSimplicialCategory.{v}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)
  (F : MarkedSimplicialPresheafDiagram D)

private theorem vertexCast {P Q : SimplicialPresheafDiagram D} (a : P ⟶ Q)
    {b c : D} (e : b = c) (s : Δ[0] ⟶ P.presheaf.value b) :
    (s ≫ eqToHom (congrArg P.presheaf.value e)) ≫ SimplicialPresheafDiagram.component a c =
      (s ≫ SimplicialPresheafDiagram.component a b) ≫ eqToHom (congrArg Q.presheaf.value e) := by
  subst c
  simp

private theorem test_vertex (X : MarkedSSetOver T)
    (m : (Over.map (sharp.map p)).obj X ⟶ (coherentMarkedUnstraighteningFunctor ψ).obj F)
    (s : Δ[0] ⟶ X.left.obj) :
    straighteningJoinedVertex X.hom.hom φ s ≫
      (component (unstraighteningLabelProjectionTest p i φ ψ h F X m)
        (straighteningLabel X.hom.hom φ (SSet.yonedaEquiv s))).hom =
    transposedVertex (X.hom.hom ≫ p) ψ F.diagram ((forgetOver S).map m) s ≫
      eqToHom (congrArg F.diagram.presheaf.value (unitLabel p i φ ψ h X s)) := by
  unfold unstraighteningLabelProjectionTest
  rw [comp_component', markedRestrict_component, MarkedSSet.comp_hom, ← Category.assoc,
    joinedUnit, ← Adjunction.homEquiv_counit, component_hom,
    coherentMarkedStraighteningAdjunction_homEquiv_symm_hom]
  exact vertexCast _ (unitLabel p i φ ψ h X s) _

end

section
variable {S : SSet.{v}} {D : SmallSimplicialCategory.{v}}
    {ψ : coherentRealization.obj S ⟶ D} (x : straighteningBasePoint.{v} ⟶ S)
    {l : coherentRealization.obj straighteningBasePoint.{v} ⟶ D}
    (h : coherentRealization.map x ≫ ψ = 𝟙 _ ≫ l)
    (F : MarkedSimplicialPresheafDiagram D) {M : MarkedSSet.{v}}
    (κ : markedPointConstantDiagram M ⟶ (restrict l).obj F)

private abbrev chartOver :
    (Over.map (sharp.map x)).obj (overPointFunctor.obj M) ⟶
      (coherentMarkedUnstraighteningFunctor ψ).obj F :=
  Over.homMk (vertexMap x h F κ) (vertexMap_hom x h F κ)

private theorem test_chart :
    unstraighteningLabelProjectionTest x l I₀ ψ h F (overPointFunctor.obj M)
      (chartOver x h F κ) = unitTranspose M ≫ κ := by
  let g := unitOver M ≫ (coherentMarkedUnstraighteningFunctor I₀).map κ
  have he : chartOver x h F κ =
      (Over.map (sharp.map x)).map g ≫ unstraighteningLabelProjection x l I₀ ψ h F := by
    apply Over.OverMorphism.ext
    exact (Category.assoc _ _ _).symm
  rw [he, test_precomp]
  exact (coherentMarkedStraighteningAdjunction I₀).homEquiv_naturality_right_symm _ _

private theorem chartPoint (s : Δ[0] ⟶ M.obj) :
    let r := (isTerminalSharpPoint.from M).hom
    transposedVertex (r ≫ x) ψ F.diagram ((forgetOver S).map (chartOver x h F κ)) s ≫
      eqToHom (congrArg F.diagram.presheaf.value (unitLabel x l I₀ ψ h (overPointFunctor.obj M) s)) =
    s ≫ (component κ (straighteningLabel r I₀ (SSet.yonedaEquiv s))).hom := by
  intro r
  refine (test_vertex x l I₀ ψ h F (overPointFunctor.obj M) (chartOver x h F κ) s).symm.trans ?_
  rw [test_chart, comp_component', MarkedSSet.comp_hom, ← Category.assoc,
    component_hom]
  exact congrArg (· ≫ (component κ _).hom) (unitPoint M s)

end

private theorem undoTransport {M N : MarkedSSet.{v}} {A : SSet.{v}}
    (a : Δ[0] ⟶ A) (s : Δ[0] ⟶ M.obj) (e : A = N.obj) (d : M = N)
    (h : a ≫ eqToHom e = s ≫ (eqToHom d).hom) (k : A = M.obj) :
    a ≫ eqToHom k = s := by
  subst N A
  simpa using h

section
variable (x : Δ[0] ⟶ ambientOppositeCatInfinity.{u})

private abbrev fiberBase := stdSimplex.isTerminalObj₀.from (vertexValue x).obj ≫ x

private theorem fiberLabel (s : Δ[0] ⟶ (vertexValue x).obj) :
    straighteningLabel (fiberBase x) HigherToposTheory.ambientLabel (SSet.yonedaEquiv s) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x) := by
  let l := coherentRealization.map x ≫ HigherToposTheory.ambientLabel
  exact (unitLabel x l I₀ HigherToposTheory.ambientLabel (label_id_comp x _)
    (overPointFunctor.obj (vertexValue x)) s).trans
      ((congrArg l.obj (pointObject_unique _)).trans (label_point_obj x))

/-- The original transpose at a model point evaluates to that very point after
transport from the joined vertex label to the classifier vertex. -/
private theorem transposedVertex_universalFiberInclusion (s : Δ[0] ⟶ (vertexValue x).obj) :
    transposedVertex (fiberBase x) HigherToposTheory.ambientLabel ambientMarkedEvaluation.diagram
      (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)) s ≫
      eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value (fiberLabel x s)) = s := by
  let l := coherentRealization.map x ≫ HigherToposTheory.ambientLabel
  let X := overPointFunctor.obj (vertexValue x)
  let b := straighteningLabel X.hom.hom I₀ (SSet.yonedaEquiv s)
  obtain ⟨d, hd⟩ := isTransport_vertexDiagramIso x b
  have hc := chartPoint x (label_id_comp x _) ambientMarkedEvaluation (vertexDiagramIso x).hom s
  dsimp only at hc
  have hc' := hc.trans (congrArg (fun f ↦ s ≫ MarkedSSet.Hom.hom f) hd)
  exact undoTransport _ s
    (congrArg ambientMarkedEvaluation.diagram.presheaf.value
      (unitLabel x l I₀ HigherToposTheory.ambientLabel (label_id_comp x _) X s)) d hc'
    (congrArg ambientMarkedEvaluation.diagram.presheaf.value (fiberLabel x s))

private theorem vertexOfProjection {p : (vertexValue x).obj ⟶ ambientOppositeCatInfinity.{u}}
    (m : Over.mk p ⟶ ambientUniversalProjection.{u})
    (hm : m.left = universalFiberInclusion x) (s : Δ[0] ⟶ (vertexValue x).obj)
    (e : straighteningLabel p HigherToposTheory.ambientLabel (SSet.yonedaEquiv s) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)) :
    transposedVertex p HigherToposTheory.ambientLabel ambientMarkedEvaluation.diagram m s ≫
      eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value e) = s := by
  have hp : p = fiberBase x := (Over.w m).symm.trans
    ((congrArg (· ≫ ambientUniversalProjection.hom) hm).trans (universalFiberInclusion_comp x))
  subst p
  have he : m = Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x) :=
    Over.OverMorphism.ext hm
  subst m
  exact transposedVertex_universalFiberInclusion x s

end

/-- Project the actual pullback chart to the universal family. The classifier
may vary over the whole base, while its restriction here is constant at `a`. -/
private theorem transposedVertex_modelIn_fst {S : SSet.{u + 1}}
    (χ : S ⟶ ambientOppositeCatInfinity.{u}) (a : S _⦋0⦌)
    (s : Δ[0] ⟶ (vertexValue (SSet.const (χ.app _ a))).obj) :
    let x := (SSet.const (χ.app _ a) : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    let j := pullback.lift (universalFiberInclusion x) (SSet.const a)
      (show universalFiberInclusion x ≫ ambientUniversalProjection.hom = SSet.const a ≫ χ by
        rw [universalFiberInclusion_comp, SSet.const_comp]
        exact SSet.comp_const _ _)
    let p := (SSet.const (χ.app _ a) : (vertexValue x).obj ⟶ ambientOppositeCatInfinity.{u})
    let m : Over.mk p ⟶ ambientUniversalProjection.{u} :=
      Over.homMk (j ≫ pullback.fst _ χ) (by
        rw [pullback.lift_fst, universalFiberInclusion_comp]
        exact SSet.comp_const _ _)
    let e : straighteningLabel p HigherToposTheory.ambientLabel (SSet.yonedaEquiv s) =
        coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x) :=
      (congrArg (fun q ↦ straighteningLabel q HigherToposTheory.ambientLabel (SSet.yonedaEquiv s))
        (show p = fiberBase x from (SSet.comp_const _ _).symm)).trans (fiberLabel x s)
    transposedVertex p HigherToposTheory.ambientLabel ambientMarkedEvaluation.diagram m s ≫
      eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value e) = s := by
  intro x j p m e
  exact vertexOfProjection x m (pullback.lift_fst _ _ _) s e

end
end HigherToposTheory.ShiftSection
