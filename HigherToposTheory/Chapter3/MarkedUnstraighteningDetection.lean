module

public import HigherToposTheory.Chapter1.SimplicialOrdinaryAction
public import HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
public import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
public import HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
public import HigherToposTheory.Chapter3.CartesianEquivalenceCharacterization
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.MarkedPushoutProducts
import all HigherToposTheory.Chapter3.MarkedTriangleRestrictions
import all HigherToposTheory.Chapter3.SharpRightAnodyne
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Tactic.TFAE

/-!
# Detection of weak equivalences by marked unstraightening

[HTT Lemma 3.2.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=206)
(April 9, 2017, printed pp. 188–189). For an essentially surjective simplicial
functor `φ : ℭ[S] ⟶ B` and projectively fibrant marked diagrams `F, G` on `B`,
a map `p : F ⟶ G` is an objectwise Cartesian equivalence whenever
`Un⁺_φ(p)` is a Cartesian equivalence over `S`.

The fiber of `Un⁺_φ(F)` over a vertex `s : Δ[0] ⟶ S` is identified naturally
with `U(F(φ(s)))` by passing the source- and target-change isomorphisms of
Proposition 3.2.1.4 to right adjoints. We also record the adjoint fiber
comparison map `ψ_s^X : T(X_s) ⟶ (St⁺_φ X)(φ(s))` and its mate compatibility
for use in Lemma 3.2.3.3 and Proposition 3.2.3.4.
-/

universe u

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.EnrichedCategory
  Opposite SSet MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Projective fibrancy and evaluation -/

namespace MarkedSimplicialPresheafDiagram

variable {B : SmallSimplicialCategory.{u}}

/-- Evaluation of a marked simplicial presheaf diagram at a fixed object. -/
@[expose] def evaluateAt (b : B) : MarkedSimplicialPresheafDiagram B ⥤ MarkedSSet.{u} where
  obj F := F.value b
  map a := MarkedSimplicialPresheafDiagram.component a b
  map_id F := MarkedSSet.hom_ext
    ((component_hom (𝟙 F) b).trans (SimplicialPresheafDiagram.component_id F.diagram b))
  map_comp f g := MarkedSSet.hom_ext
    ((component_hom (f ≫ g) b).trans
      ((SimplicialPresheafDiagram.component_comp f.hom g.hom b).trans
        (congrArg₂ (· ≫ ·) (component_hom f b).symm (component_hom g b).symm)))

/-- A marked simplicial presheaf diagram is projectively fibrant when each value is fibrant
in the absolute Cartesian model category of marked simplicial sets. -/
@[expose] def IsProjectivelyFibrant (F : MarkedSimplicialPresheafDiagram B) : Prop :=
  ∀ b : B, (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
    (MarkedSSet.isTerminalSharpPoint.from (F.value b))

/-- The constant marked diagram at a fixed marked simplicial set. -/
@[expose] def constDiagram (B : SmallSimplicialCategory.{u}) (M : MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram B where
  diagram := ⟨SimplicialPresheaf.const B M.obj⟩
  marked _ := M.marked
  const_mem _ := M.const_mem
  action_mem {x y} g {e} he := by
    change (SimplicialPresheaf.const B M.obj).translateSimplex (x := x) (y := y) g e ∈ M.marked
    have h : (SimplicialPresheaf.const B M.obj).translateSimplex g e = e :=
      (SimplicialPresheaf.translateSimplex_eq _ g e).trans
        ((congrArg (lift g e ≫ ·) (SimplicialPresheaf.const_action _ _ x y)).trans (lift_snd _ _))
    exact h.symm ▸ he

/-- The terminal marked diagram over `B`, constant at the maximally marked point. -/
@[expose] def terminalDiagram (B : SmallSimplicialCategory.{u}) :
    MarkedSimplicialPresheafDiagram B :=
  constDiagram B (MarkedSSet.sharp.obj (Δ[0] : SSet.{u}))

/-- The unique morphism from any marked diagram into `terminalDiagram B`. -/
def toTerminalDiagram (F : MarkedSimplicialPresheafDiagram B) :
    F ⟶ terminalDiagram B where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value x))
    (fun _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
  map_mem _ _ _ := trivial

/-- `terminalDiagram B` is terminal in `MarkedSimplicialPresheafDiagram B`. -/
def isTerminalDiagram (B : SmallSimplicialCategory.{u}) :
    IsTerminal (terminalDiagram B) :=
  IsTerminal.ofUniqueHom toTerminalDiagram fun F a ↦ by
    apply Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The component of `toTerminalDiagram F` at `b` is the unique map to the sharp point. -/
theorem component_toTerminalDiagram (F : MarkedSimplicialPresheafDiagram B) (b : B) :
    component (toTerminalDiagram F) b = MarkedSSet.isTerminalSharpPoint.from (F.value b) :=
  MarkedSSet.isTerminalSharpPoint.hom_ext _ _

/-- A marked diagram is projectively fibrant iff its map to `terminalDiagram B` is a
projective fibration. -/
theorem isProjectivelyFibrant_iff_projectiveFibration (F : MarkedSimplicialPresheafDiagram B) :
    F.IsProjectivelyFibrant ↔ projectiveFibrations B (toTerminalDiagram F) := by
  constructor
  · intro h b
    rw [component_toTerminalDiagram]
    exact h b
  · intro h b
    have hb := h b
    rwa [component_toTerminalDiagram] at hb

end MarkedSimplicialPresheafDiagram

/-! ## Essential surjectivity invariance of objectwise Cartesian equivalences -/

section EssentialSurjectivity

variable {B : SmallSimplicialCategory.{u}}

/-- The marked action of a 0-simplex of a Hom simplicial set on a marked presheaf diagram. -/
private def diagramVertexAction (F : MarkedSimplicialPresheafDiagram B) {x y : B}
    (f : (x ⟶[SSet.{u}] y) _⦋0⦌) : F.value y ⟶ F.value x :=
  lift (MarkedSSet.isTerminalSharpPoint.from (F.value y) ≫
    MarkedSSet.sharp.map (SSet.yonedaEquiv.symm f)) (𝟙 (F.value y)) ≫ F.action x y

private theorem diagramVertexAction_naturality {F G : MarkedSimplicialPresheafDiagram B}
    (p : F ⟶ G) {x y : B} (f : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    diagramVertexAction F f ≫ MarkedSimplicialPresheafDiagram.component p x =
      MarkedSimplicialPresheafDiagram.component p y ≫ diagramVertexAction G f := by
  apply MarkedSSet.hom_ext
  let py := SimplicialPresheafDiagram.component p.hom y
  have hL : lift (stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value y) ≫
        SSet.yonedaEquiv.symm f) (𝟙 (F.diagram.presheaf.value y)) ≫
      ((x ⟶[SSet.{u}] y) ◁ py) =
      py ≫ lift (stdSimplex.isTerminalObj₀.from (G.diagram.presheaf.value y) ≫
        SSet.yonedaEquiv.symm f) (𝟙 (G.diagram.presheaf.value y)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
      rw [← Category.assoc]
      exact congrArg (· ≫ SSet.yonedaEquiv.symm f) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp [py]
  calc
    (diagramVertexAction F f ≫ MarkedSimplicialPresheafDiagram.component p x).hom
      = lift (stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value y) ≫
          SSet.yonedaEquiv.symm f) (𝟙 (F.diagram.presheaf.value y)) ≫
        (F.diagram.presheaf.action x y ≫ SimplicialPresheafDiagram.component p.hom x) := by
          change (lift _ (𝟙 _) ≫ F.diagram.presheaf.action x y) ≫ _ = _
          rw [Category.assoc]
          rfl
    _ = (lift (stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value y) ≫
          SSet.yonedaEquiv.symm f) (𝟙 _) ≫ ((x ⟶[SSet.{u}] y) ◁ py)) ≫
          G.diagram.presheaf.action x y := by
          rw [SimplicialPresheaf.Transformation.action_naturality, Category.assoc]
    _ = (MarkedSimplicialPresheafDiagram.component p y ≫ diagramVertexAction G f).hom := by
          rw [hL, Category.assoc]
          rfl

private theorem diagramVertexAction_id (F : MarkedSimplicialPresheafDiagram B) (x : B) :
    diagramVertexAction F ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit) = 𝟙 (F.value x) := by
  apply MarkedSSet.hom_ext
  change lift (stdSimplex.isTerminalObj₀.from _ ≫
      SSet.yonedaEquiv.symm ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit)) (𝟙 _) ≫
    F.diagram.presheaf.action x x = 𝟙 _
  have hId : stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value x) ≫
      SSet.yonedaEquiv.symm ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit) =
      toUnit _ ≫ eId SSet.{u} x := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    change (SSet.yonedaEquiv.symm ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit)).app d _ =
      (eId SSet.{u} x).app d PUnit.unit
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_app]
    have hnat := ConcreteCategory.congr_hom
      ((eId SSet.{u} x).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) PUnit.unit
    exact hnat.symm
  rw [hId]
  have hunit : lift (toUnit (F.diagram.presheaf.value x) ≫ eId SSet.{u} x)
      (𝟙 (F.diagram.presheaf.value x)) =
      (λ_ (F.diagram.presheaf.value x)).inv ≫ eId SSet.{u} x ▷ F.diagram.presheaf.value x := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerRight_fst]
      congr 1
      exact isTerminalTensorUnit.hom_ext (toUnit _)
        ((λ_ (F.diagram.presheaf.value x)).inv ≫ fst _ _)
    · simp
  rw [hunit, Category.assoc]
  exact F.diagram.presheaf.action_id x

private theorem diagramVertexAction_comp (F : MarkedSimplicialPresheafDiagram B) {x y z : B}
    (f : (x ⟶[SSet.{u}] y) _⦋0⦌) (g : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    diagramVertexAction F ((eComp SSet.{u} x y z).app (op ⦋0⦌) (f, g)) =
      diagramVertexAction F g ≫ diagramVertexAction F f := by
  apply MarkedSSet.hom_ext
  let t := stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value z)
  have hfg : SSet.yonedaEquiv.symm ((eComp SSet.{u} x y z).app (op ⦋0⦌) (f, g)) =
      lift (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g) ≫ eComp SSet.{u} x y z := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    apply congrArg ((eComp SSet.{u} x y z).app (op ⦋0⦌))
    apply Prod.ext
    · have h1 : (SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g))).1 =
          SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g) ≫ fst _ _) :=
        (SSet.yonedaEquiv_comp (lift (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g))
          (fst (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z))).symm
      rw [h1, lift_fst, Equiv.apply_symm_apply]
    · have h2 : (SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g))).2 =
          SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g) ≫ snd _ _) :=
        (SSet.yonedaEquiv_comp (lift (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm g))
          (snd (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z))).symm
      rw [h2, lift_snd, Equiv.apply_symm_apply]
  let h : F.diagram.presheaf.value z ⟶
      ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) ⊗ F.diagram.presheaf.value z :=
    lift (lift (t ≫ SSet.yonedaEquiv.symm f) (t ≫ SSet.yonedaEquiv.symm g)) (𝟙 _)
  have hL : lift (t ≫ SSet.yonedaEquiv.symm ((eComp SSet.{u} x y z).app (op ⦋0⦌) (f, g))) (𝟙 _) =
      h ≫ eComp SSet.{u} x y z ▷ F.diagram.presheaf.value z := by
    rw [hfg]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc, comp_lift_assoc]
    · simp [h]
  have hR : (lift (t ≫ SSet.yonedaEquiv.symm g) (𝟙 _) ≫ F.diagram.presheaf.action y z) ≫
      lift (stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value y) ≫ SSet.yonedaEquiv.symm f)
        (𝟙 _) =
      h ≫ (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (F.diagram.presheaf.value z)).hom ≫
        ((x ⟶[SSet.{u}] y) ◁ F.diagram.presheaf.action y z) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, Category.assoc, Category.assoc, whiskerLeft_fst,
        associator_hom_fst]
      change ((lift (t ≫ SSet.yonedaEquiv.symm g) (𝟙 _) ≫ F.diagram.presheaf.action y z) ≫
          stdSimplex.isTerminalObj₀.from _) ≫ SSet.yonedaEquiv.symm f =
        ((h ≫ fst _ _ ≫ fst _ _))
      rw [lift_fst_assoc, lift_fst]
      exact congrArg (· ≫ SSet.yonedaEquiv.symm f) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, Category.assoc,
        whiskerLeft_snd, ← Category.assoc, ← Category.assoc]
      congr 1
  have hcomp := congrArg ((α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (F.diagram.presheaf.value z)).hom ≫ ·)
    (F.diagram.presheaf.action_comp x y z)
  simp only [Iso.hom_inv_id_assoc] at hcomp
  change lift (t ≫ SSet.yonedaEquiv.symm ((eComp SSet.{u} x y z).app (op ⦋0⦌) (f, g))) (𝟙 _) ≫
      F.diagram.presheaf.action x z =
    (lift (t ≫ SSet.yonedaEquiv.symm g) (𝟙 _) ≫ F.diagram.presheaf.action y z) ≫
      lift (stdSimplex.isTerminalObj₀.from (F.diagram.presheaf.value y) ≫ SSet.yonedaEquiv.symm f)
        (𝟙 _) ≫ F.diagram.presheaf.action x y
  rw [hL, Category.assoc, hcomp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc h, ← hR, Category.assoc]

private theorem markedAnodyne_sharpEndpointOne_whiskerRight (M : MarkedSSet.{u}) :
    MarkedSSet.markedAnodyne
      (MarkedSSet.sharp.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ M) := by
  let j := MarkedSSet.sharp.map (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
  have hj : MarkedSSet.markedAnodyne j := by
    let e : MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) ≅ MarkedSSet.flat.obj (Δ[0] : SSet.{u}) :=
      { hom := ⟨𝟙 _, fun {a} _ ↦ by
          refine ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩
          exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
        inv := MarkedSSet.flatToSharp.app (Δ[0] : SSet.{u})
        hom_inv_id := MarkedSSet.hom_ext (Category.id_comp _)
        inv_hom_id := MarkedSSet.hom_ext (Category.id_comp _) }
    have hEq : j = e.hom ≫ (MarkedSSet.flatHomEquiv (Δ[0] : SSet.{u})
        (MarkedSSet.sharp.obj (Δ[1] : SSet.{u}))).symm (stdSimplex.δ (0 : Fin 2)) :=
      MarkedSSet.hom_ext (Category.id_comp _).symm
    have : IsIso e.hom := e.isIso_hom
    rw [hEq]
    exact (MarkedSSet.markedAnodyne.cancel_left_of_respectsIso e.hom _).2
      MarkedSSet.markedAnodyne_terminalVertexToSharpEdge
  have hM : MarkedSSet.cofibrations (initial.to M) := by
    rw [MarkedSSet.cofibrations_iff]
    let : PreservesColimits MarkedSSet.forget :=
      MarkedSSet.sharpAdjunction.leftAdjoint_preservesColimits
    let hInit : IsInitial (⊥_ MarkedSSet.{u}).obj :=
      initialIsInitial.isInitialObj MarkedSSet.forget _
    let e : (⊥_ MarkedSSet.{u}).obj ≅ ⊥_ SSet.{u} := hInit.uniqueUpToIso initialIsInitial
    have hcomp : (initial.to M).hom = e.hom ≫ initial.to M.obj := hInit.hom_ext _ _
    rw [hcomp]
    infer_instance
  let P := Functor.PushoutObjObj.ofIsInitialRight (MonoidalCategory.curriedTensor MarkedSSet.{u})
    j (initial.to M) initialIsInitial
  exact (MarkedSSet.markedAnodyne_pushoutProduct_iff P).1 (MarkedSSet.markedAnodyne_pushoutProduct hj hM)

private theorem diagramVertexAction_edge_localization_eq [ModelCategory MarkedSSet.{u}]
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (F : MarkedSimplicialPresheafDiagram B) {x y : B} {f g : (x ⟶[SSet.{u}] y) _⦋0⦌}
    (e : Edge f g) :
    let Q := (weakEquivalences MarkedSSet.{u}).Q
    Q.map (diagramVertexAction F f) = Q.map (diagramVertexAction F g) := by
  intro Q
  let M := F.value y
  let ι₀ : M ⟶ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ M :=
    lift (MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map (stdSimplex.δ (1 : Fin 2))) (𝟙 M)
  let ι₁ : M ⟶ MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ M :=
    lift (MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map (stdSimplex.δ (0 : Fin 2))) (𝟙 M)
  let p : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ M ⟶ M := snd _ _
  have h₀p : ι₀ ≫ p = 𝟙 M := lift_snd _ _
  have h₁p : ι₁ ≫ p = 𝟙 M := lift_snd _ _
  let eM : M ≅ MarkedSSet.sharp.obj (Δ[0] : SSet.{u}) ⊗ M :=
    { hom := lift (MarkedSSet.isTerminalSharpPoint.from M) (𝟙 M)
      inv := snd _ _
      hom_inv_id := lift_snd _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
        · simp }
  have hι₁ : ι₁ = eM.hom ≫ MarkedSSet.sharp.map (stdSimplex.δ (0 : Fin 2)) ▷ M := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ι₁, eM]
    · simp [ι₁, eM]
  have hι₁W : weakEquivalences MarkedSSet.{u} ι₁ := by
    rw [hι₁]
    have : IsIso eM.hom := eM.isIso_hom
    exact (weakEquivalences MarkedSSet.{u}).comp_mem _ _
      ((weakEquivalences MarkedSSet.{u}).of_isIso eM.hom)
      (hW.symm ▸ MarkedSSet.absoluteCartesianEquivalences_of_markedAnodyne _
        (markedAnodyne_sharpEndpointOne_whiskerRight M))
  have : IsIso (Q.map ι₁) := Localization.inverts Q (weakEquivalences MarkedSSet.{u}) ι₁ hι₁W
  have : IsIso (Q.map p) := (isIso_comp_left_iff (Q.map ι₁) (Q.map p)).1 (by
    rw [← Q.map_comp, h₁p, Q.map_id]; infer_instance)
  have hEq : Q.map ι₀ = Q.map ι₁ := by
    rw [← cancel_mono (Q.map p), ← Q.map_comp, ← Q.map_comp, h₀p, h₁p]
  let H : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ M ⟶ F.value x :=
    MarkedSSet.sharp.map (SSet.yonedaEquiv.symm e.edge) ▷ M ≫ F.action x y
  have hsrc : ι₀ ≫ H = diagramVertexAction F f := by
    change (ι₀ ≫ MarkedSSet.sharp.map (SSet.yonedaEquiv.symm e.edge) ▷ M) ≫ F.action x y =
      lift (MarkedSSet.isTerminalSharpPoint.from M ≫
        MarkedSSet.sharp.map (SSet.yonedaEquiv.symm f)) (𝟙 M) ≫ F.action x y
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [ι₀, Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
      rw [← MarkedSSet.sharp.map_comp, e.δ_one_yonedaEquiv_symm]
    · simp [ι₀]
  have htgt : ι₁ ≫ H = diagramVertexAction F g := by
    change (ι₁ ≫ MarkedSSet.sharp.map (SSet.yonedaEquiv.symm e.edge) ▷ M) ≫ F.action x y =
      lift (MarkedSSet.isTerminalSharpPoint.from M ≫
        MarkedSSet.sharp.map (SSet.yonedaEquiv.symm g)) (𝟙 M) ≫ F.action x y
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [ι₁, Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst]
      rw [← MarkedSSet.sharp.map_comp, e.δ_zero_yonedaEquiv_symm]
    · simp [ι₁]
  calc
    Q.map (diagramVertexAction F f) = Q.map (ι₀ ≫ H) := congrArg Q.map hsrc.symm
    _ = Q.map ι₀ ≫ Q.map H := Q.map_comp ι₀ H
    _ = Q.map ι₁ ≫ Q.map H := congrArg (· ≫ Q.map H) hEq
    _ = Q.map (ι₁ ≫ H) := (Q.map_comp ι₁ H).symm
    _ = Q.map (diagramVertexAction F g) := congrArg Q.map htgt

private theorem diagramVertexAction_eq_of_π₀_eq [ModelCategory MarkedSSet.{u}]
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    (F : MarkedSimplicialPresheafDiagram B) {x y : B} {f g : (x ⟶[SSet.{u}] y) _⦋0⦌}
    (h : π₀.mk f = π₀.mk g) :
    let Q := (weakEquivalences MarkedSSet.{u}).Q
    Q.map (diagramVertexAction F f) = Q.map (diagramVertexAction F g) := by
  let Q := (weakEquivalences MarkedSSet.{u}).Q
  let desc : π₀ (x ⟶[SSet.{u}] y) → (Q.obj (F.value y) ⟶ Q.obj (F.value x)) :=
    π₀.lift (fun a ↦ Q.map (diagramVertexAction F a))
      (fun _ _ e ↦ diagramVertexAction_edge_localization_eq hW F e)
  exact congrArg desc h

private theorem absoluteCartesianEquivalences_diagramVertexAction_of_isIso
    (F : MarkedSimplicialPresheafDiagram B) {x y : B}
    (i : (of x : ComponentCategory B) ≅ of y)
    (f : (x ⟶[SSet.{u}] y) _⦋0⦌) (hf : homMk f = i.hom) :
    MarkedSSet.absoluteCartesianEquivalences (diagramVertexAction F f) := by
  obtain ⟨M, _, hW, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let := M
  obtain ⟨g, hg⟩ := homMk_surjective y x i.inv
  have hfg : π₀.mk ((eComp SSet.{u} x y x).app (op ⦋0⦌) (f, g)) =
      π₀.mk ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit) := by
    have h1 : homMk ((eComp SSet.{u} x y x).app (op ⦋0⦌) (f, g)) =
        homMk ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit) := by
      rw [← homMk_comp, hf, hg, i.hom_inv_id, homMk_id]
    exact congrArg (homEquiv x x) h1
  have hgf : π₀.mk ((eComp SSet.{u} y x y).app (op ⦋0⦌) (g, f)) =
      π₀.mk ((eId SSet.{u} y).app (op ⦋0⦌) PUnit.unit) := by
    have h1 : homMk ((eComp SSet.{u} y x y).app (op ⦋0⦌) (g, f)) =
        homMk ((eId SSet.{u} y).app (op ⦋0⦌) PUnit.unit) := by
      rw [← homMk_comp, hf, hg, i.inv_hom_id, homMk_id]
    exact congrArg (homEquiv y y) h1
  let Q := (weakEquivalences MarkedSSet.{u}).Q
  have h1 : Q.map (diagramVertexAction F g) ≫ Q.map (diagramVertexAction F f) = 𝟙 _ := by
    rw [← Q.map_comp, ← diagramVertexAction_comp,
      diagramVertexAction_eq_of_π₀_eq hW F hfg, diagramVertexAction_id, Q.map_id]
  have h2 : Q.map (diagramVertexAction F f) ≫ Q.map (diagramVertexAction F g) = 𝟙 _ := by
    rw [← Q.map_comp, ← diagramVertexAction_comp,
      diagramVertexAction_eq_of_π₀_eq hW F hgf, diagramVertexAction_id, Q.map_id]
  have hIso : IsIso (Q.map (diagramVertexAction F f)) := ⟨⟨Q.map (diagramVertexAction F g), h2, h1⟩⟩
  rw [← hW, ← weakEquivalence_iff]
  exact (weakEquivalence_iff_localization_isIso _).2 hIso

/-- If `φ : C ⟶ B` is essentially surjective on homotopy categories, then an objectwise
Cartesian equivalence of marked diagrams on `B` can be tested on the image of `φ`. -/
theorem isObjectwiseCartesianEquivalence_of_essSurj
    {C : SmallSimplicialCategory.{u}} (φ : C ⟶ B)
    (hφ : SimplicialFunctor.IsEssentiallySurjective φ)
    {F G : MarkedSimplicialPresheafDiagram B} (p : F ⟶ G)
    (h : ∀ c : C, MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component p (φ.obj c))) :
    ∀ b : B, MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component p b) := by
  obtain ⟨M, _, hW, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
  let := M
  intro b
  obtain ⟨c, ⟨i⟩⟩ := hφ.mem_essImage (of b)
  obtain ⟨f, hf⟩ := homMk_surjective (φ.obj c) b i.hom
  have hF := absoluteCartesianEquivalences_diagramVertexAction_of_isIso F i f hf
  have hG := absoluteCartesianEquivalences_diagramVertexAction_of_isIso G i f hf
  have hnat := diagramVertexAction_naturality p f
  have hcomp : MarkedSSet.absoluteCartesianEquivalences
      (diagramVertexAction F f ≫ MarkedSimplicialPresheafDiagram.component p (φ.obj c)) := by
    rw [← hW] at hF h ⊢
    exact (weakEquivalences MarkedSSet.{u}).comp_mem _ _ hF (h c)
  rw [hnat] at hcomp
  rw [← hW] at hG hcomp ⊢
  exact (weakEquivalences MarkedSSet.{u}).of_postcomp _ _ hG hcomp

end EssentialSurjectivity

/-! ## Fiber identification for marked unstraightening and the comparison map `ψ_s^X` -/

section FiberComparison

/-- The constant marked diagram functor over the realized standard point. -/
def markedPointConstantFunctor :
    MarkedSSet.{u} ⥤ MarkedSimplicialPresheafDiagram
      (coherentRealization.obj (straighteningBasePoint : SSet.{u})) where
  obj := markedPointConstantDiagram
  map := markedPointConstantDiagramMap
  map_id M := MarkedSimplicialPresheafDiagram.Hom.ext (by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change _ = SimplicialPresheafDiagram.component (𝟙 _) x
    rw [SimplicialPresheafDiagram.component_id]
    exact pointConstantMap_component (𝟙 M) x)
  map_comp f g := MarkedSimplicialPresheafDiagram.Hom.ext (by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    exact (pointConstantMap_component (f ≫ g) x).trans
      (((SimplicialPresheafDiagram.component_comp (markedPointConstantDiagramMap f).hom
        (markedPointConstantDiagramMap g).hom x).trans
          (congrArg₂ (· ≫ ·) (pointConstantMap_component f x)
            (pointConstantMap_component g x))).symm))

private abbrev B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u})

private theorem pointEvaluation_unit_isIso (F : MarkedSimplicialPresheafDiagram B₀.{u}) :
    IsIso (pointEvaluationAdjunction.{u}.unit.app F) := by
  let comp : ∀ x : B₀.{u}, (pointConstant.obj (pointEvaluation.obj F)).diagram.presheaf.value x ⟶
      F.diagram.presheaf.value x :=
    fun x ↦ eqToHom (congrArg F.diagram.presheaf.value (pointObject_unique x)).symm
  have ha : ∀ x y : B₀.{u},
      (pointConstant.obj (pointEvaluation.obj F)).diagram.presheaf.action x y ≫ comp x =
        (x ⟶[SSet.{u}] y) ◁ comp y ≫ F.diagram.presheaf.action x y := by
    intro x y
    have hx := pointObject_unique x
    have hy := pointObject_unique y
    subst x; subst y
    change (SimplicialPresheaf.const B₀.{u} (F.value straighteningPointObject).obj).action _ _ ≫
        𝟙 _ = _ ◁ 𝟙 _ ≫ F.diagram.presheaf.action _ _
    rw [SimplicialPresheaf.const_action, pointAction_eq_snd, Category.comp_id,
      whiskerLeft_id, Category.id_comp]
    rfl
  let e : pointConstant.obj (pointEvaluation.obj F) ⟶ F :=
    { hom := SimplicialPresheaf.Transformation.ofAction comp ha
      map_mem := fun x a he ↦ by
        have hx := pointObject_unique x
        subst x
        have h := SimplicialPresheaf.Transformation.mapValue_ofAction comp ha
          straighteningPointObject
        change a ≫ SimplicialPresheaf.Transformation.mapValue _ _ ∈ _
        rw [h]
        have hcomp : a ≫ comp straighteningPointObject = a := by
          dsimp only [comp]
          rw [eqToHom_refl, Category.comp_id]
        rw [hcomp]
        exact he }
  have h1 : SimplicialPresheafDiagram.component (pointEvaluationAdjunction.{u}.unit.app F).hom
      straighteningPointObject = 𝟙 _ := by
    change SimplicialPresheafDiagram.component (pointEvaluationAssemble (𝟙 _)).hom
      straighteningPointObject = 𝟙 _
    rw [pointEvaluationAssemble_component]
    simp [pointEvaluationMap]
    rfl
  have h2 : SimplicialPresheafDiagram.component e.hom straighteningPointObject = 𝟙 _ :=
    (SimplicialPresheaf.Transformation.mapValue_ofAction comp ha straighteningPointObject).trans
      (by simp [comp])
  refine ⟨e, ?_, ?_⟩
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    have hx := pointObject_unique x
    subst x
    change SimplicialPresheafDiagram.component ((pointEvaluationAdjunction.{u}.unit.app F).hom ≫ e.hom) _ =
      SimplicialPresheafDiagram.component (𝟙 _) _
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id,
      h1, h2, Category.id_comp]
    rfl
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    have hx := pointObject_unique x
    subst x
    change SimplicialPresheafDiagram.component (e.hom ≫ (pointEvaluationAdjunction.{u}.unit.app F).hom) _ =
      SimplicialPresheafDiagram.component (𝟙 _) _
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id,
      h1, h2, Category.id_comp]
    rfl

private theorem pointEvaluation_counit_isIso (M : MarkedSSet.{u}) :
    IsIso (pointEvaluationAdjunction.{u}.counit.app M) := by
  have h : pointEvaluationAdjunction.{u}.counit.app M = 𝟙 M :=
    MarkedSSet.hom_ext
      ((MarkedSimplicialPresheafDiagram.component_hom _ _).trans
        (SimplicialPresheafDiagram.component_id _ _))
  rw [h]
  exact inferInstanceAs (IsIso (𝟙 M))

/-- Evaluation at the unique object of `ℭ[Δ[0]]` is an equivalence of categories. -/
private def pointEvaluationEquivalence :
    MarkedSimplicialPresheafDiagram B₀.{u} ≌ MarkedSSet.{u} :=
  have : IsIso pointEvaluationAdjunction.{u}.unit :=
    (NatTrans.isIso_iff_isIso_app _).2 pointEvaluation_unit_isIso
  have : IsIso pointEvaluationAdjunction.{u}.counit :=
    (NatTrans.isIso_iff_isIso_app _).2 pointEvaluation_counit_isIso
  pointEvaluationAdjunction.{u}.toEquivalence

/-- The constant-diagram functor over the realized point is left adjoint to evaluation. -/
private def pointConstantAdjunction : markedPointConstantFunctor.{u} ⊣ pointEvaluation.{u} :=
  pointEvaluationEquivalence.{u}.symm.toAdjunction

/-- Inclusion of a marked simplicial set as the fiber over a vertex `s : Δ[0] ⟶ S`. -/
@[expose] def markedVertexInclusion {S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S) :
    MarkedSSet.{u} ⥤ MarkedSSetOver S :=
  MarkedSSet.overPointFunctor ⋙ Over.map (MarkedSSet.sharp.map s)

/-- Strict marked fiber over a vertex `s : Δ[0] ⟶ S`. -/
@[expose] def markedVertexFiber {S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S) :
    MarkedSSetOver S ⥤ MarkedSSet.{u} :=
  Over.pullback (MarkedSSet.sharp.map s) ⋙ Over.forget (MarkedSSet.sharp.obj (Δ[0] : SSet.{u}))

/-- Inclusion at a vertex is left adjoint to taking the strict marked fiber. -/
def markedVertexAdjunction {S : SSet.{u}} (s : (Δ[0] : SSet.{u}) ⟶ S) :
    markedVertexInclusion s ⊣ markedVertexFiber s :=
  markedOverPointAdjunction.comp (Over.mapPullbackAdj (MarkedSSet.sharp.map s))

/-- The target object in `B` associated to a vertex `s : Δ[0] ⟶ S` along `φ : ℭ[S] ⟶ B`. -/
abbrev vertexLabel {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) : B :=
  (coherentRealization.map s ≫ φ).obj straighteningPointObject

theorem vertexLabel_eq {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    vertexLabel φ s = φ.obj (vertex coherentRealization coherentRealizationObjectsIso
      (SSet.yonedaEquiv s)) := by
  change φ.obj ((coherentRealization.map s).obj straighteningPointObject) = _
  rw [pointObject_map s]

/-- The point-base comparison of Proposition 3.2.1.4: straightening after inclusion at `s`
agrees naturally with left Kan extension of `T` along `{s} ⟶ ℭ[S] ⟶ B`. -/
def markedStraighteningVertexIso {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    markedVertexInclusion s ⋙ coherentMarkedStraighteningFunctor φ ≅
      markedPointStraighteningFunctor ⋙ markedPointConstantFunctor ⋙
        MarkedSimplicialPresheafDiagram.extend (coherentRealization.map s ≫ φ) := by
  let j : B₀.{u} ⟶ B := coherentRealization.map s ≫ φ
  let e₁ := Functor.isoWhiskerLeft MarkedSSet.overPointFunctor
    (coherentMarkedStraighteningSourceChange s φ)
  let e₂ := Functor.isoWhiskerLeft MarkedSSet.overPointFunctor
    (eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp j).symm) ≪≫
      coherentMarkedStraighteningTargetChange (𝟙 B₀.{u}) j)
  let e₃ := Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (MarkedSSet.overPointFunctor ⋙
        coherentMarkedStraighteningFunctor straighteningPointIdentity)
      pointEvaluationEquivalence.{u}.unitIso ≪≫
      Functor.isoWhiskerRight pointStraighteningIso markedPointConstantFunctor)
    (MarkedSimplicialPresheafDiagram.extend j)
  exact Functor.associator _ _ _ ≪≫ e₁ ≪≫ e₂ ≪≫
    (Functor.associator _ _ _).symm ≪≫ e₃ ≪≫ Functor.associator _ _ _

/-- The right adjoint of `markedPointConstantFunctor ⋙ extend j` is evaluation at `j.obj b₀`. -/
private def restrictEvaluateIso {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map s ≫ φ) ⋙ pointEvaluation ≅
      MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun a ↦ by
    apply MarkedSSet.hom_ext
    change SimplicialPresheafDiagram.component
        ((SimplicialPresheafDiagram.restrict _).map a.hom) straighteningPointObject ≫ 𝟙 _ =
      𝟙 _ ≫ SimplicialPresheafDiagram.component a.hom (vertexLabel φ s)
    rw [SimplicialPresheafDiagram.restrict_component, Category.comp_id, Category.id_comp])

private def pointExtendRightAdjunction {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    markedPointConstantFunctor ⋙
        MarkedSimplicialPresheafDiagram.extend (coherentRealization.map s ≫ φ) ⊣
      MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s) :=
  (pointConstantAdjunction.comp
    (MarkedSimplicialPresheafDiagram.extendAdjunction (coherentRealization.map s ≫ φ))).ofNatIsoRight
      (restrictEvaluateIso φ s)

/-- The composite adjunction on the left of the vertex fiber square. -/
private def leftCompositeAdj {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    markedVertexInclusion s ⋙ coherentMarkedStraighteningFunctor φ ⊣
      coherentMarkedUnstraighteningFunctor φ ⋙ markedVertexFiber s :=
  (markedVertexAdjunction s).comp (coherentMarkedStraighteningAdjunction φ)

/-- The composite adjunction on the right of the vertex fiber square. -/
private def rightCompositeAdj {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    markedPointStraighteningFunctor ⋙ markedPointConstantFunctor ⋙
        MarkedSimplicialPresheafDiagram.extend (coherentRealization.map s ≫ φ) ⊣
      MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s) ⋙
        markedPointUnstraighteningFunctor :=
  markedPointStraighteningAdjunction.comp (pointExtendRightAdjunction φ s)

/-- HTT Lemma 3.2.3.2 (fiber identification). Taking the strict fiber of marked
unstraightening over a vertex `s` is naturally isomorphic to `U` applied to the value at `φ(s)`. -/
def coherentMarkedUnstraighteningFiberIso {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    coherentMarkedUnstraighteningFunctor φ ⋙ markedVertexFiber s ≅
      MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s) ⋙
        markedPointUnstraighteningFunctor :=
  ((leftCompositeAdj φ s).ofNatIsoLeft (markedStraighteningVertexIso φ s)).rightAdjointUniq
    (rightCompositeAdj φ s)

/-- HTT §3.2.3 (before Lemma 3.2.3.3). The canonical comparison map
`ψ_s^X : T(X_s) ⟶ St⁺_φ(X)(φ(s))` induced by `St⁺_φ(i_! X_s) ≃ j_! T(X_s)`. -/
def markedStraighteningFiberComparison {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj S ⟶ B) (s : (Δ[0] : SSet.{u}) ⟶ S) (X : MarkedSSetOver S) :
    markedPointStraighteningFunctor.obj ((markedVertexFiber s).obj X) ⟶
      ((coherentMarkedStraighteningFunctor φ).obj X).value (vertexLabel φ s) :=
  (pointExtendRightAdjunction φ s).homEquiv _ _
    (((markedStraighteningVertexIso φ s).inv.app ((markedVertexFiber s).obj X)) ≫
      (coherentMarkedStraighteningFunctor φ).map ((markedVertexAdjunction s).counit.app X))

/-- Naturality of `ψ_s^X` in `X : MarkedSSetOver S`. -/
theorem markedStraighteningFiberComparison_naturality {S : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    (s : (Δ[0] : SSet.{u}) ⟶ S) {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    markedPointStraighteningFunctor.map ((markedVertexFiber s).map f) ≫
        markedStraighteningFiberComparison φ s Y =
      markedStraighteningFiberComparison φ s X ≫
        MarkedSimplicialPresheafDiagram.component
          ((coherentMarkedStraighteningFunctor φ).map f) (vertexLabel φ s) := by
  unfold markedStraighteningFiberComparison
  change markedPointStraighteningFunctor.map ((markedVertexFiber s).map f) ≫
      (pointExtendRightAdjunction φ s).homEquiv _ _ _ =
    (pointExtendRightAdjunction φ s).homEquiv _ _ _ ≫
      (MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s)).map
        ((coherentMarkedStraighteningFunctor φ).map f)
  rw [← (pointExtendRightAdjunction φ s).homEquiv_naturality_left,
    ← (pointExtendRightAdjunction φ s).homEquiv_naturality_right]
  congr 1
  have hnat := (markedStraighteningVertexIso φ s).inv.naturality ((markedVertexFiber s).map f)
  have hcounit := (markedVertexAdjunction s).counit.naturality f
  calc
    (markedPointConstantFunctor ⋙
        MarkedSimplicialPresheafDiagram.extend (coherentRealization.map s ≫ φ)).map
        (markedPointStraighteningFunctor.map ((markedVertexFiber s).map f)) ≫
        (markedStraighteningVertexIso φ s).inv.app ((markedVertexFiber s).obj Y) ≫
        (coherentMarkedStraighteningFunctor φ).map ((markedVertexAdjunction s).counit.app Y)
      = ((markedStraighteningVertexIso φ s).inv.app ((markedVertexFiber s).obj X) ≫
          (coherentMarkedStraighteningFunctor φ).map
            ((markedVertexInclusion s).map ((markedVertexFiber s).map f))) ≫
          (coherentMarkedStraighteningFunctor φ).map ((markedVertexAdjunction s).counit.app Y) := by
            rw [← Category.assoc]
            exact congrArg (· ≫ _) hnat
    _ = (markedStraighteningVertexIso φ s).inv.app ((markedVertexFiber s).obj X) ≫
          (coherentMarkedStraighteningFunctor φ).map
            ((markedVertexAdjunction s).counit.app X ≫ f) := by
            rw [Category.assoc, ← Functor.map_comp]
            exact congrArg (_ ≫ (coherentMarkedStraighteningFunctor φ).map ·) hcounit
    _ = _ := by rw [Functor.map_comp, Category.assoc]

/-- Mate compatibility between `markedStraighteningFiberComparison` and
`coherentMarkedUnstraighteningFiberIso`: for `a : St⁺_φ(X) ⟶ F` with adjoint
`j : X ⟶ Un⁺_φ(F)`, the `T ⊣ U` transpose of `j_s : X_s ⟶ (Un⁺_φ F)_s ≅ U(F(φ(s)))`
factors as `T(X_s) --ψ_s^X--> St⁺_φ(X)(φ(s)) --a_{φ(s)}--> F(φ(s))`. -/
theorem markedPointStraighteningAdjunction_symm_fiberMap {S : SSet.{u}}
    {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    (s : (Δ[0] : SSet.{u}) ⟶ S) (X : MarkedSSetOver S)
    (F : MarkedSimplicialPresheafDiagram B)
    (a : (coherentMarkedStraighteningFunctor φ).obj X ⟶ F) :
    (markedPointStraighteningAdjunction.homEquiv ((markedVertexFiber s).obj X)
      (F.value (vertexLabel φ s))).symm
        ((markedVertexFiber s).map ((coherentMarkedStraighteningAdjunction φ).homEquiv X F a) ≫
          (coherentMarkedUnstraighteningFiberIso φ s).hom.app F) =
      markedStraighteningFiberComparison φ s X ≫
        MarkedSimplicialPresheafDiagram.component a (vertexLabel φ s) := by
  let L₁ := leftCompositeAdj φ s
  let L₁' := L₁.ofNatIsoLeft (markedStraighteningVertexIso φ s)
  let R₁ := rightCompositeAdj φ s
  let e := coherentMarkedUnstraighteningFiberIso φ s
  let Xs := (markedVertexFiber s).obj X
  let g := ((markedStraighteningVertexIso φ s).inv.app Xs) ≫
    (coherentMarkedStraighteningFunctor φ).map ((markedVertexAdjunction s).counit.app X) ≫ a
  have hhom : (R₁.homEquiv Xs F) g =
      (L₁'.homEquiv Xs F) g ≫ e.hom.app F := by
    change R₁.homEquiv Xs F g = L₁'.homEquiv Xs F g ≫ (L₁'.rightAdjointUniq R₁).hom.app F
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc]
    have hnat := (L₁'.rightAdjointUniq R₁).hom.naturality g
    rw [hnat, ← Category.assoc, Adjunction.unit_rightAdjointUniq_hom_app]
  have hL₁ : L₁'.homEquiv Xs F g =
      (markedVertexFiber s).map ((coherentMarkedStraighteningAdjunction φ).homEquiv X F a) := by
    dsimp only [L₁', L₁, leftCompositeAdj, g]
    rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Iso.hom_inv_id_app_assoc,
      Adjunction.comp_homEquiv]
    change (markedVertexAdjunction s).homEquiv Xs ((coherentMarkedUnstraighteningFunctor φ).obj F)
      ((coherentMarkedStraighteningAdjunction φ).homEquiv ((markedVertexInclusion s).obj Xs) F
        ((coherentMarkedStraighteningFunctor φ).map ((markedVertexAdjunction s).counit.app X) ≫ a)) = _
    rw [(coherentMarkedStraighteningAdjunction φ).homEquiv_naturality_left,
      (markedVertexAdjunction s).homEquiv_naturality_right]
    have hc : (markedVertexAdjunction s).homEquiv Xs X ((markedVertexAdjunction s).counit.app X) =
        𝟙 Xs := by
      rw [Adjunction.homEquiv_unit]
      exact (markedVertexAdjunction s).right_triangle_components X
    exact (congrArg (· ≫ _) hc).trans (Category.id_comp _)
  have hR₁ : (markedPointStraighteningAdjunction.homEquiv Xs (F.value (vertexLabel φ s))).symm
      (R₁.homEquiv Xs F g) = (pointExtendRightAdjunction φ s).homEquiv _ F g := by
    dsimp only [R₁, rightCompositeAdj]
    rw [Adjunction.comp_homEquiv]
    exact (markedPointStraighteningAdjunction.homEquiv Xs (F.value (vertexLabel φ s))).symm_apply_apply _
  rw [← hL₁, ← hhom, hR₁]
  unfold markedStraighteningFiberComparison
  change (pointExtendRightAdjunction φ s).homEquiv _ F _ =
    (pointExtendRightAdjunction φ s).homEquiv _ _ _ ≫
      (MarkedSimplicialPresheafDiagram.evaluateAt (vertexLabel φ s)).map a
  rw [← (pointExtendRightAdjunction φ s).homEquiv_naturality_right, Category.assoc]

end FiberComparison

/-! ## Fibrancy of marked unstraightening and HTT Lemma 3.2.3.2 -/

section Lemma3232

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

/-- Marked unstraightening of a projectively fibrant diagram lifts against all marked anodyne
maps over the base, hence is a naturally marked Cartesian fibration. -/
theorem rlp_markedAnodyne_coherentMarkedUnstraightening
    (φ : coherentRealization.obj S ⟶ B)
    {F : MarkedSimplicialPresheafDiagram B} (hF : F.IsProjectivelyFibrant) :
    MarkedSSet.markedAnodyne.rlp ((coherentMarkedUnstraighteningFunctor φ).obj F).hom := by
  let U := coherentMarkedUnstraighteningFunctor φ
  let : PreservesLimits U := (coherentMarkedStraighteningAdjunction φ).rightAdjoint_preservesLimits
  let t : F ⟶ MarkedSimplicialPresheafDiagram.terminalDiagram B :=
    MarkedSimplicialPresheafDiagram.toTerminalDiagram F
  have ht : MarkedSimplicialPresheafDiagram.projectiveFibrations B t :=
    (MarkedSimplicialPresheafDiagram.isProjectivelyFibrant_iff_projectiveFibration F).1 hF
  have hT : IsTerminal (U.obj (MarkedSimplicialPresheafDiagram.terminalDiagram B)) :=
    (MarkedSimplicialPresheafDiagram.isTerminalDiagram B).isTerminalObj U _
  have hTop : IsTerminal (Over.mk (𝟙 (MarkedSSet.sharp.obj S))) := Over.mkIdTerminal
  let e : U.obj (MarkedSimplicialPresheafDiagram.terminalDiagram B) ≅
      Over.mk (𝟙 (MarkedSSet.sharp.obj S)) :=
    IsTerminal.uniqueUpToIso hT hTop
  intro A C j hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let g : C ⟶ MarkedSSet.sharp.obj S := b
  let j' : Over.mk (j ≫ g) ⟶ Over.mk g := Over.homMk j rfl
  have ha : a ≫ (U.obj F).hom = j ≫ g := sq.w
  let a' : Over.mk (j ≫ g) ⟶ U.obj F := Over.homMk a ha
  let bTop : Over.mk g ⟶ Over.mk (𝟙 (MarkedSSet.sharp.obj S)) :=
    Over.homMk g (Category.comp_id g)
  let b' : Over.mk g ⟶ U.obj (MarkedSimplicialPresheafDiagram.terminalDiagram B) :=
    bTop ≫ e.inv
  have sq' : CommSq a' j' (U.map t) b' := ⟨hT.hom_ext _ _⟩
  have hlift : HasLiftingProperty j' (U.map t) :=
    ((coherentMarkedStraighteningAdjunction φ).hasLiftingProperty_iff j' t).1
      (coherentMarkedStraightening_map_projectiveTrivialCofibration φ j' hj t ht)
  obtain ⟨l⟩ := (hlift.sq_hasLift sq').exists_lift
  refine ⟨⟨l.l.left, congrArg Over.Hom.left l.fac_left, ?_⟩⟩
  have hw := Over.w l.l
  change l.l.left ≫ (U.obj F).hom = g at hw
  exact hw

/-- Pullback of a map between naturally marked Cartesian fibrations to a vertex fiber
is an absolute Cartesian equivalence when the base-change map on underlying simplicial sets
is a categorical equivalence. -/
theorem absoluteCartesianEquivalences_vertexFiber_of_cartesianEquivalence
    {X Y : MarkedSSetOver S}
    (hX : MarkedSSet.markedAnodyne.rlp X.hom)
    (hY : MarkedSSet.markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : MarkedSSet.IsCartesianEquivalence f)
    (s : (Δ[0] : SSet.{u}) ⟶ S) :
    MarkedSSet.absoluteCartesianEquivalences ((markedVertexFiber s).map f) := by
  obtain ⟨hp, hmX⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural X.left X.hom.hom).1 hX
  obtain ⟨hq, hmY⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Y.left Y.hom.hom).1 hY
  let X' := MarkedSSetOver.mk (MarkedSSet.natural X.hom.hom hp) X.hom.hom
  let Y' := MarkedSSetOver.mk (MarkedSSet.natural Y.hom.hom hq) Y.hom.hom
  let eX : X ≅ X' := Over.isoMk (eqToIso hmX) (MarkedSSet.hom_ext (by
    change (MarkedSSet.forget.map (eqToHom hmX)) ≫ X.hom.hom = X.hom.hom
    rw [eqToHom_map]; exact Category.id_comp _))
  let eY : Y ≅ Y' := Over.isoMk (eqToIso hmY) (MarkedSSet.hom_ext (by
    change (MarkedSSet.forget.map (eqToHom hmY)) ≫ Y.hom.hom = Y.hom.hom
    rw [eqToHom_map]; exact Category.id_comp _))
  let f' : X' ⟶ Y' := eX.inv ≫ f ≫ eY.hom
  have hf' : MarkedSSet.IsCartesianEquivalence f' :=
    (MarkedSSet.cartesianEquivalences S).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eX.inv)
      ((MarkedSSet.cartesianEquivalences S).comp_mem _ _ hf
        (MarkedSSet.isCartesianEquivalence_of_isIso eY.hom))
  have hfibAll : ∀ t : (Δ[0] : SSet.{u}) ⟶ S, SimplicialMap.IsCategoricalEquivalence
      (baseChangeMap (r := f'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w f')) t) :=
    ((MarkedSSet.cartesianEquivalence_tfae hp hq f').out 1 3).1 hf'
  have hfib := hfibAll s
  -- Identify the marked vertex fibers of X' and Y' with the naturally marked pullbacks over Δ[0].
  let pX' := pullback.snd X.hom.hom s
  let pY' := pullback.snd Y.hom.hom s
  have hpX' : IsCartesianFibration pX' :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback X.hom.hom s) hp
  have hpY' : IsCartesianFibration pY' :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Y.hom.hom s) hq
  let pbX := MarkedSSet.isPullback_naturalHom_of_isPullback
    (IsPullback.of_hasPullback X.hom.hom s) hp
  let pbY := MarkedSSet.isPullback_naturalHom_of_isPullback
    (IsPullback.of_hasPullback Y.hom.hom s) hq
  let isoX : (Over.pullback (MarkedSSet.sharp.map s)).obj X' ≅
      MarkedSSetOver.mk (MarkedSSet.natural pX' hpX') pX' :=
    Over.isoMk (pbX.isoPullback.symm) (by
      change pbX.isoPullback.inv ≫ MarkedSSet.naturalHom pX' hpX' =
        pullback.snd X'.hom (MarkedSSet.sharp.map s)
      exact pbX.isoPullback_inv_snd)
  let isoY : (Over.pullback (MarkedSSet.sharp.map s)).obj Y' ≅
      MarkedSSetOver.mk (MarkedSSet.natural pY' hpY') pY' :=
    Over.isoMk (pbY.isoPullback.symm) (by
      change pbY.isoPullback.inv ≫ MarkedSSet.naturalHom pY' hpY' =
        pullback.snd Y'.hom (MarkedSSet.sharp.map s)
      exact pbY.isoPullback_inv_snd)
  let g : MarkedSSetOver.mk (MarkedSSet.natural pX' hpX') pX' ⟶
      MarkedSSetOver.mk (MarkedSSet.natural pY' hpY') pY' :=
    isoX.inv ≫ (Over.pullback (MarkedSSet.sharp.map s)).map f' ≫ isoY.hom
  have hg_hom : g.left.hom =
      baseChangeMap (r := f'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w f')) s := by
    apply pullback.hom_ext
    · have hm : g.left ≫ MarkedSSet.naturalBaseChangeMap (IsPullback.of_hasPullback Y.hom.hom s) hq =
          MarkedSSet.naturalBaseChangeMap (IsPullback.of_hasPullback X.hom.hom s) hp ≫ f'.left := by
        change (pbX.isoPullback.hom ≫ ((Over.pullback (MarkedSSet.sharp.map s)).map f').left ≫
            pbY.isoPullback.inv) ≫ MarkedSSet.naturalBaseChangeMap _ hq = _
        rw [Category.assoc, Category.assoc, pbY.isoPullback_inv_fst, ← Category.assoc]
        have h3 : ((Over.pullback (MarkedSSet.sharp.map s)).map f').left ≫
            pullback.fst (MarkedSSet.naturalHom Y.hom.hom hq) (MarkedSSet.sharp.map s) =
            pullback.fst (MarkedSSet.naturalHom X.hom.hom hp) (MarkedSSet.sharp.map s) ≫ f'.left :=
          pullback.lift_fst _ _ _
        rw [Category.assoc, h3, ← Category.assoc, pbX.isoPullback_hom_fst]
      exact (congrArg MarkedSSet.Hom.hom hm).trans (baseChangeMap_fst _ _).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hg_cart : MarkedSSet.IsCartesianEquivalence g := by
    apply ((MarkedSSet.cartesianEquivalence_tfae hpX' hpY' g).out 3 1).1
    intro t
    have ht : t = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    subst ht
    let pb₁ := IsPullback.of_hasPullback pX' (𝟙 (Δ[0] : SSet.{u}))
    let pb₂ := IsPullback.of_hasPullback pY' (𝟙 (Δ[0] : SSet.{u}))
    have heq : baseChangeMap (r := g.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w g)) (𝟙 _) ≫
        pullback.fst pY' (𝟙 _) = pullback.fst pX' (𝟙 _) ≫ g.left.hom :=
      baseChangeMap_fst _ _
    have : IsIso (pullback.fst pX' (𝟙 _)) := ⟨⟨pullback.lift (𝟙 _) pX' (by simp),
      by
        apply pullback.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
      by simp⟩⟩
    have : IsIso (pullback.fst pY' (𝟙 _)) := ⟨⟨pullback.lift (𝟙 _) pY' (by simp),
      by
        apply pullback.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _,
      by simp⟩⟩
    rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hfib ⊢
    have hcomp : SSet.categoricalEquivalences (pullback.fst pX' (𝟙 _) ≫ g.left.hom) :=
      SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
        (hg_hom.symm ▸ hfib)
    rw [← heq] at hcomp
    exact SSet.categoricalEquivalences.of_postcomp _ _ (SSet.categoricalEquivalences.of_isIso _) hcomp
  -- Transfer back along the isomorphisms `isoX`, `isoY`, `eX`, `eY`.
  have hf'_pb : MarkedSSet.IsCartesianEquivalence ((Over.pullback (MarkedSSet.sharp.map s)).map f') := by
    have heq : (Over.pullback (MarkedSSet.sharp.map s)).map f' = isoX.hom ≫ g ≫ isoY.inv := by
      simp [g]
    rw [heq]
    exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso isoX.hom)
      ((MarkedSSet.cartesianEquivalences _).comp_mem _ _ hg_cart
        (MarkedSSet.isCartesianEquivalence_of_isIso isoY.inv))
  have hf_pb : MarkedSSet.IsCartesianEquivalence ((Over.pullback (MarkedSSet.sharp.map s)).map f) := by
    have heq : (Over.pullback (MarkedSSet.sharp.map s)).map f =
        (Over.pullback (MarkedSSet.sharp.map s)).map eX.hom ≫
          (Over.pullback (MarkedSSet.sharp.map s)).map f' ≫
          (Over.pullback (MarkedSSet.sharp.map s)).map eY.inv := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      simp [f']
    rw [heq]
    exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso _)
      ((MarkedSSet.cartesianEquivalences _).comp_mem _ _ hf'_pb
        (MarkedSSet.isCartesianEquivalence_of_isIso _))
  -- Compare `overPointFunctor.map ((markedVertexFiber s).map f)` with `(Over.pullback (sharp.map s)).map f`.
  let eObj (Z : MarkedSSetOver S) :
      MarkedSSet.overPointFunctor.obj ((markedVertexFiber s).obj Z) ≅
        (Over.pullback (MarkedSSet.sharp.map s)).obj Z :=
    Over.isoMk (Iso.refl _) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  have hfac : MarkedSSet.overPointFunctor.map ((markedVertexFiber s).map f) =
      (eObj X).hom ≫ (Over.pullback (MarkedSSet.sharp.map s)).map f ≫ (eObj Y).inv := by
    apply Over.OverMorphism.ext
    change ((markedVertexFiber s).map f) = 𝟙 _ ≫ ((markedVertexFiber s).map f) ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
  change MarkedSSet.IsCartesianEquivalence (MarkedSSet.overPointFunctor.map ((markedVertexFiber s).map f))
  rw [hfac]
  exact (MarkedSSet.cartesianEquivalences _).comp_mem _ _
    (MarkedSSet.isCartesianEquivalence_of_isIso (eObj X).hom)
    ((MarkedSSet.cartesianEquivalences _).comp_mem _ _ hf_pb
      (MarkedSSet.isCartesianEquivalence_of_isIso (eObj Y).inv))

/-- `markedPointUnstraighteningFunctor` reflects weak equivalences between fibrant objects
in the absolute Cartesian model category (a consequence of HTT Lemma 3.2.3.1). -/
theorem markedPointUnstraightening_reflects_weakEquivalences
    {X Y : MarkedSSet.{u}}
    (hX : (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
      (MarkedSSet.isTerminalSharpPoint.from X))
    (hY : (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
      (MarkedSSet.isTerminalSharpPoint.from Y))
    (f : X ⟶ Y)
    (hf : MarkedSSet.absoluteCartesianEquivalences (markedPointUnstraighteningFunctor.map f)) :
    MarkedSSet.absoluteCartesianEquivalences f := by
  obtain ⟨M, hc, hw, hfM, hQ, hEquiv⟩ := exists_quillenEquivalence_markedPointStraightening.{u}
  let := M
  have hIsFibrant (Z : MarkedSSet.{u})
      (hZ : (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp
        (MarkedSSet.isTerminalSharpPoint.from Z)) : IsFibrant Z := by
    rw [isFibrant_iff, fibration_iff, hfM]
    have hcomm : (MarkedSSet.cofibrations ⊓ MarkedSSet.absoluteCartesianEquivalences) =
        (MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations) := inf_comm _ _
    rw [hcomm]
    let e : Arrow.mk (terminal.from Z) ≅ Arrow.mk (MarkedSSet.isTerminalSharpPoint.from Z) :=
      Arrow.isoMk (Iso.refl Z) (terminalIsTerminal.uniqueUpToIso MarkedSSet.isTerminalSharpPoint)
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    exact ((MarkedSSet.absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp.arrow_mk_iso_iff e).2 hZ
  have : IsFibrant X := hIsFibrant X hX
  have : IsFibrant Y := hIsFibrant Y hY
  have : hQ.rightDerived.IsEquivalence := (hQ.left_isEquivalence_iff_right).1 hEquiv
  let Q := (weakEquivalences MarkedSSet.{u}).Q
  have hnat := hQ.rightComparison.naturality f
  change Q.map (markedPointUnstraighteningFunctor.map f) ≫ hQ.rightComparison.app Y =
    hQ.rightComparison.app X ≫ hQ.rightDerived.map (Q.map f) at hnat
  have : IsIso (Q.map (markedPointUnstraighteningFunctor.map f)) :=
    Localization.inverts Q (weakEquivalences MarkedSSet.{u}) _ (hw.symm ▸ hf)
  have hIsoRD : IsIso (hQ.rightDerived.map (Q.map f)) :=
    (isIso_comp_left_iff (hQ.rightComparison.app X) _).1 (by rw [← hnat]; infer_instance)
  have hIsoQ : IsIso (Q.map f) := isIso_of_reflects_iso (Q.map f) hQ.rightDerived
  rw [← hw, ← weakEquivalence_iff]
  exact (weakEquivalence_iff_localization_isIso f).2 hIsoQ

/-- HTT Lemma 3.2.3.2. Let `φ : ℭ[S] ⟶ B` be an essentially surjective simplicial functor,
and let `p : F ⟶ G` be a morphism between projectively fibrant marked simplicial presheaf
diagrams on `B`. If `Un⁺_φ(p)` is a Cartesian equivalence over `S`, then `p` is an
objectwise Cartesian equivalence. -/
theorem isObjectwiseCartesianEquivalence_of_unstraightening
    (φ : coherentRealization.obj S ⟶ B)
    (hφ : SimplicialFunctor.IsEssentiallySurjective φ)
    {F G : MarkedSimplicialPresheafDiagram B}
    (hF : F.IsProjectivelyFibrant) (hG : G.IsProjectivelyFibrant)
    (p : F ⟶ G)
    (hp : MarkedSSet.IsCartesianEquivalence ((coherentMarkedUnstraighteningFunctor φ).map p)) :
    ∀ b : B, MarkedSSet.absoluteCartesianEquivalences
      (MarkedSimplicialPresheafDiagram.component p b) := by
  apply isObjectwiseCartesianEquivalence_of_essSurj φ hφ p
  intro c
  let s₀ : S _⦋0⦌ := (coherentRealizationObjectsIso.app S).hom c
  let s : (Δ[0] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm s₀
  have hc : vertexLabel φ s = φ.obj c := by
    rw [vertexLabel_eq, Equiv.apply_symm_apply]
    exact congrArg φ.obj (ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app S) c)
  rw [← hc]
  have hUF : MarkedSSet.markedAnodyne.rlp ((coherentMarkedUnstraighteningFunctor φ).obj F).hom :=
    rlp_markedAnodyne_coherentMarkedUnstraightening φ hF
  have hUG : MarkedSSet.markedAnodyne.rlp ((coherentMarkedUnstraighteningFunctor φ).obj G).hom :=
    rlp_markedAnodyne_coherentMarkedUnstraightening φ hG
  have hfib : MarkedSSet.absoluteCartesianEquivalences
      ((markedVertexFiber s).map ((coherentMarkedUnstraighteningFunctor φ).map p)) :=
    absoluteCartesianEquivalences_vertexFiber_of_cartesianEquivalence hUF hUG _ hp s
  let iso := coherentMarkedUnstraighteningFiberIso φ s
  have hU : MarkedSSet.absoluteCartesianEquivalences
      (markedPointUnstraighteningFunctor.map
        (MarkedSimplicialPresheafDiagram.component p (vertexLabel φ s))) := by
    obtain ⟨M, _, hW, _, _, _⟩ := MarkedSSet.exists_absoluteMarkedModelCategory.{u}
    let := M
    rw [← hW] at hfib ⊢
    exact ((weakEquivalences MarkedSSet.{u}).arrow_mk_iso_iff
      (Arrow.isoMk (iso.app F) (iso.app G) (iso.hom.naturality p).symm)).1 hfib
  exact markedPointUnstraightening_reflects_weakEquivalences
    (hF (vertexLabel φ s)) (hG (vertexLabel φ s)) _ hU

end Lemma3232

end

end HigherToposTheory
