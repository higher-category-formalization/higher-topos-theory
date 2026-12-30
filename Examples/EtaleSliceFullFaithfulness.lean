module

import all Examples.AlgebraicGeometricMorphisms
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter6.EtaleComposites
import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness
import HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposFibrations
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Examples and Negative Controls for HTT Remark 6.3.5.10 (`EtaleSliceFullFaithfulness`)

Discriminating witnesses for
[HTT Remark 6.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 619, PDF p. 637) at symbolic universe `u`,
using narrow module imports only (never `import HigherToposTheory`).

All positive and negative witnesses on `spaces.{u}` are instantiated unconditionally on library
objects using `HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceFunctor` and
its downstream Remark 6.3.5.10 consequences:

1. **Positive moving witnesses on `spaces.{u}` (`twoPointsSpace` and `Bool.not` involution)**:
   - Unconditionally constructs `sliceBaseOpEdge` in `(sliceBase spaces.{u}).op` and proves that
     the `Bool.not` involution `twoPointsSwapEdge` induces a non-identity order-2 automorphism of
     `twoPointsSpace.{u}` in `h((sliceBase spaces.{u}).op)`, and that the two point inclusions
     `twoPointsFalseEdge.{u}` and `twoPointsTrueEdge.{u}` are distinct and swapped by it.
   - Applying `EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceFunctor`, confirms unconditionally
     that `etaleSliceFunctor` preserves distinctness of the `Bool.not` involution and the two
     point pullbacks inside `(LTop^ét)_{spaces/}`, induces simplicial homotopy equivalences on
     whole left mapping spaces over the base `spaces.{u}`, is a categorical equivalence
     `(sliceBase spaces.{u}).op ≃ (lTopEt)_{spaces/}`, and embeds fully faithfully into
     `LTop_{spaces/}`.
2. **Regression contrast (`twoPointsFiberSwap_regression`: bare `LTop` vs lifted `(LTop^ét)_{X/}`)**:
   instantiates `twoPointsFiberSwap_regression` on `spaces.{u}` with an actual slice geometric
   morphism `π_U` and actual pullback functors `a₀_pull`, `a₁_pull`, exhibiting a fiber-level
   self-equivalence `w_U` over `twoPointsSpace.{u}` that preserves `π_U.inverseImage` up to
   homotopy (`AreHomotopic (π_U.inverseImage ≫ w_U) π_U.inverseImage`) yet swaps `a₀_pull` to
   `a₁_pull` with `¬ AreHomotopic (w_U ≫ a₀_pull) a₀_pull`. Contrasts this directly with the
   lifted undercategory `(LTop^ét)_{spaces/}` where `etaleSliceFunctor` keeps `Bool.not` distinct
   from the identity and preserves exact mapping spaces.
3. **Negative non-étale geometric morphism contrast in `LTop_{spaces/}`**:
   transports the non-algebraic geometric morphism `Diagrams.{u} 1 ⟶ Diagrams.{u} 0` from
   `Examples.AlgebraicGeometricMorphisms` along `Diagrams.{u} 0 ≅ spaces.{u}` to obtain a concrete
   non-étale geometric morphism `π : GeometricMorphism.{u, u + 1} (Diagrams.{u} 1) spaces.{u}` and
   an actual vertex `v` of `LTop_{spaces/}`. Proves unconditionally that `IsEtaleUnderVertex` is
   replete in `h(LTop_{X/})`, that `v` fails `IsEtaleUnderVertex isInfinityTopos_spaces.{u}`, and
   that `v` lies strictly outside the essential image of the embedding
   `(sliceBase spaces.{u}).op ↪ LTop_{spaces/}`.
4. **Mounted `LTop^ét` compatibility & universal base-twist transfer**:
   checks strict agreement `EtaleSliceFunctor.lTopEt.{u} = HigherToposTheory.lTopEt.{u}` and
   verifies that `SimplicialMap.IsFullyFaithful (etaleSliceFunctor hX)` transfers via
   `exists_baseTwist_areHomotopic_of_sliceLift` to full faithfulness and categorical equivalence of
   any competing slice lift `χ'` classifying `targetEval X` with an equivalence at a final object.

## Attribution

- The 2-point fiber-swap regression contrast (`twoPointsFiberSwap_regression`) and base-twist
  uniqueness transfer (`exists_baseTwist_areHomotopic_of_sliceLift`) exercise theorems from
  `HigherToposTheory.Chapter6.EtaleSliceFunctor` following the blueprint posted by **Yonoha** on
  Hub `#3891`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3891#issuecomment-8026229724.
- The non-algebraic (hence non-étale) geometric morphism `Diagrams.{u} 1 ⟶ Diagrams.{u} 0`
  is imported from `Examples.AlgebraicGeometricMorphisms` (`exists_not_isAlgebraic`).
- The strict subcomplex identification `EtaleSliceFunctor.lTopEt = HigherToposTheory.lTopEt`
  follows the coordination note by **ochachacha** on Hub `#4794`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4794#issuecomment-8126204088.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.Examples.AlgebraicGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.EtaleSliceFullFaithfulness

universe u

noncomputable section

private theorem delta_yonedaEquiv_local {S : SSet.{v}} {n : ℕ} (i : Fin (n + 2))
    (f : (Δ[n + 1] : SSet.{v}) ⟶ S) :
    S.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  change S.map (SimplexCategory.δ i).op (SSet.yonedaEquiv f) = _
  rw [SSet.yonedaEquiv_naturality]
  rfl

/-! ### Helper lemmas for moving edges in `(sliceBase X).op` -/

/-- The `Bool.not` involution on `twoPointsSpace.{u}` as an edge in `spaces.{u}`. -/
def twoPointsSwapEdge : Edge twoPointsSpace.{u} twoPointsSpace.{u} :=
  spacesEdgeOfHom twoPointsSwapIso.{u}.hom

/-- Lift an edge `x ⟶ y` of `X` to the opposite edge `y ⟶ x` in `(sliceBase X).op`. -/
def sliceBaseOpEdge {X : SSet.{u + 1}} {x y : X _⦋0⦌} (e : Edge x y) :
    Edge (sliceBaseOpVertex y) (sliceBaseOpVertex x) := by
  let e' : (sliceBase X) _⦋1⦌ := ULift.up e.edge
  refine Edge.mk ((opObjEquiv (X := sliceBase X)).symm e') ?_ ?_
  · rw [SSet.op_δ, Equiv.apply_symm_apply]
    exact congrArg (opObjEquiv (X := sliceBase X)).symm (congrArg ULift.up e.tgt_eq)
  · rw [SSet.op_δ, Equiv.apply_symm_apply]
    exact congrArg (opObjEquiv (X := sliceBase X)).symm (congrArg ULift.up e.src_eq)

private theorem sliceBaseOpEdge_id {X : SSet.{u + 1}} (x : X _⦋0⦌) :
    sliceBaseOpEdge (Edge.id x) = Edge.id (sliceBaseOpVertex x) := by
  apply Edge.ext
  let x' : (sliceBase X) _⦋0⦌ := ULift.up x
  change (opObjEquiv (X := sliceBase X)).symm ((sliceBase X).σ 0 x') =
    ((sliceBase X).op).σ 0 ((opObjEquiv (X := sliceBase X)).symm x')
  rw [SSet.op_σ, Equiv.apply_symm_apply]
  rfl

private def sliceBaseOpEdge_compStruct {X : SSet.{u + 1}} {x y z : X _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (t : Edge.CompStruct f g h) :
    Edge.CompStruct (sliceBaseOpEdge g) (sliceBaseOpEdge f) (sliceBaseOpEdge h) := by
  let s : (sliceBase X) _⦋2⦌ := ULift.up t.simplex
  refine ⟨(opObjEquiv (X := sliceBase X)).symm s, ?_, ?_, ?_⟩
  · change ((sliceBase X).op).δ (2 : Fin 3) ((opObjEquiv (X := sliceBase X)).symm s) = _
    rw [SSet.op_δ, Equiv.apply_symm_apply]
    exact congrArg (opObjEquiv (X := sliceBase X)).symm (congrArg ULift.up t.d₀)
  · change ((sliceBase X).op).δ (0 : Fin 3) ((opObjEquiv (X := sliceBase X)).symm s) = _
    rw [SSet.op_δ, Equiv.apply_symm_apply]
    exact congrArg (opObjEquiv (X := sliceBase X)).symm (congrArg ULift.up t.d₂)
  · change ((sliceBase X).op).δ (1 : Fin 3) ((opObjEquiv (X := sliceBase X)).symm s) = _
    rw [SSet.op_δ, Equiv.apply_symm_apply]
    exact congrArg (opObjEquiv (X := sliceBase X)).symm (congrArg ULift.up t.d₁)

private def spaces_compStruct_of_hom {A B C : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom (f ≫ g)) := by
  let τ : spaces.{u} _⦋2⦌ :=
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)
  refine ⟨τ, ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 2 _).symm.trans
      (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f g))
  · exact (SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 0 _).symm.trans
      (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f g))
  · exact (SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 1 _).symm.trans
      (congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq f g))

/-- Unwrap an equality of homotopy classes in `((sliceBase X).op).HomotopyCategory` back to `X`. -/
private theorem homMk_eq_of_homMk_sliceBaseOpEdge_eq {X : SSet.{u + 1}} [X.Quasicategory]
    {x y : X _⦋0⦌} {e₁ e₂ : Edge x y}
    (h : homMk (sliceBaseOpEdge e₁) = homMk (sliceBaseOpEdge e₂)) :
    homMk e₁ = homMk e₂ := by
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  have hCompOp : homMk (Edge.id (sliceBaseOpVertex y)) ≫ homMk (sliceBaseOpEdge e₁) =
      homMk (sliceBaseOpEdge e₂) := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, h]
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hCompOp
  let σ : X _⦋2⦌ := ((opObjEquiv (X := sliceBase X)) t.simplex).down
  have ht : Edge.CompStruct e₁ (Edge.id y) e₂ := by
    refine ⟨σ, ?_, ?_, ?_⟩
    · have h0 : ((sliceBase X).op).δ (0 : Fin 3) t.simplex = (sliceBaseOpEdge e₁).edge := t.d₀
      have h0' := congrArg (opObjEquiv (X := sliceBase X)) h0
      rw [SSet.op_δ, Equiv.apply_symm_apply] at h0'
      have h0'' : (sliceBase X).δ (2 : Fin 3) (opObjEquiv (X := sliceBase X) t.simplex) =
          (ULift.up e₁.edge : (sliceBase X) _⦋1⦌) :=
        h0'.trans (Equiv.apply_symm_apply (opObjEquiv (X := sliceBase X)) _)
      exact congrArg ULift.down h0''
    · have h2 : ((sliceBase X).op).δ (2 : Fin 3) t.simplex = (sliceBaseOpEdge (Edge.id y)).edge :=
        t.d₂.trans (congrArg Edge.edge (sliceBaseOpEdge_id y).symm)
      have h2' := congrArg (opObjEquiv (X := sliceBase X)) h2
      rw [SSet.op_δ, Equiv.apply_symm_apply] at h2'
      have h2'' : (sliceBase X).δ (0 : Fin 3) (opObjEquiv (X := sliceBase X) t.simplex) =
          (ULift.up (Edge.id y).edge : (sliceBase X) _⦋1⦌) :=
        h2'.trans (Equiv.apply_symm_apply (opObjEquiv (X := sliceBase X)) _)
      exact congrArg ULift.down h2''
    · have h1 : ((sliceBase X).op).δ (1 : Fin 3) t.simplex = (sliceBaseOpEdge e₂).edge := t.d₁
      have h1' := congrArg (opObjEquiv (X := sliceBase X)) h1
      rw [SSet.op_δ, Equiv.apply_symm_apply] at h1'
      have h1'' : (sliceBase X).δ (1 : Fin 3) (opObjEquiv (X := sliceBase X) t.simplex) =
          (ULift.up e₂.edge : (sliceBase X) _⦋1⦌) :=
        h1'.trans (Equiv.apply_symm_apply (opObjEquiv (X := sliceBase X)) _)
      exact congrArg ULift.down h1''
  have hEq := HomotopyCategory.homMk_comp_homMk ht
  rwa [HomotopyCategory.homMk_id, Category.comp_id] at hEq

private theorem spacesπ₀_eval_twoPoints (b : Bool) :
    π₀DiscreteKanEquiv (ULift.{u} Bool)
      (spacesπ₀.map (homMk twoPointsSwapEdge.{u})
        ((π₀DiscreteKanEquiv (ULift.{u} Bool)).symm ⟨b⟩)) = ⟨!b⟩ := by
  have h1 := spacesπ₀_map_homMk twoPointsSwapEdge.{u}
    ((π₀DiscreteKanEquiv (ULift.{u} Bool)).symm ⟨b⟩)
  rw [h1]
  have h2 := congrArg (fun f : twoPointsKan.{u} ⟶ twoPointsKan.{u} ↦
      π₀DiscreteKanEquiv (ULift.{u} Bool)
        (mapπ₀ f.hom ((π₀DiscreteKanEquiv (ULift.{u} Bool)).symm ⟨b⟩)))
    (spacesHom_spacesEdgeOfHom twoPointsSwapIso.{u}.hom)
  refine h2.trans ?_
  change π₀DiscreteKanEquiv (ULift.{u} Bool)
    (mapπ₀ ((SimplicialObject.const (Type u)).map (↾fun x : ULift.{u} Bool ↦ ULift.up (!x.down)))
      (π₀.mk (X := twoPointsKan.{u}.obj) ⟨b⟩)) = ⟨!b⟩
  rw [mapπ₀_mk]
  rfl

/-! ### 1. Positive moving witnesses on `spaces.{u}` (`twoPointsSpace` and `Bool.not` involution) -/

/-- In `h((sliceBase spaces.{u}).op)`, the `Bool.not` involution on `twoPointsSpace.{u}` is a
nontrivial order-2 automorphism (distinct from `𝟙`). -/
theorem homMk_sliceBaseOpEdge_twoPointsSwap_ne_id :
    homMk (sliceBaseOpEdge twoPointsSwapEdge.{u}) ≠
      𝟙 (HomotopyCategory.mk (sliceBaseOpVertex twoPointsSpace.{u})) ∧
    homMk (sliceBaseOpEdge twoPointsSwapEdge.{u}) ≫
      homMk (sliceBaseOpEdge twoPointsSwapEdge.{u}) =
      𝟙 (HomotopyCategory.mk (sliceBaseOpVertex twoPointsSpace.{u})) := by
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory_ambient
  constructor
  · intro hEq
    rw [← HomotopyCategory.homMk_id, ← sliceBaseOpEdge_id] at hEq
    have hSp : homMk twoPointsSwapEdge.{u} = homMk (Edge.id twoPointsSpace.{u}) :=
      homMk_eq_of_homMk_sliceBaseOpEdge_eq hEq
    rw [HomotopyCategory.homMk_id] at hSp
    let c₀ : spacesπ₀.obj (HomotopyCategory.mk twoPointsSpace.{u}) :=
      (π₀DiscreteKanEquiv (ULift.{u} Bool)).symm ⟨false⟩
    have hEval := congrArg (fun f : HomotopyCategory.mk twoPointsSpace.{u} ⟶
        HomotopyCategory.mk twoPointsSpace.{u} ↦
        π₀DiscreteKanEquiv (ULift.{u} Bool) (spacesπ₀.map f c₀)) hSp
    have hL : π₀DiscreteKanEquiv (ULift.{u} Bool)
        (spacesπ₀.map (homMk twoPointsSwapEdge.{u}) c₀) = ⟨true⟩ :=
      spacesπ₀_eval_twoPoints false
    have hR : π₀DiscreteKanEquiv (ULift.{u} Bool)
        (spacesπ₀.map (𝟙 (HomotopyCategory.mk twoPointsSpace.{u})) c₀) = ⟨false⟩ := by
      rw [CategoryTheory.Functor.map_id]
      exact Equiv.apply_symm_apply _ _
    rw [hL, hR] at hEval
    exact Bool.noConfusion (congrArg ULift.down hEval)
  · have hId : spacesEdgeOfHom (𝟙 twoPointsKan.{u}) = Edge.id twoPointsSpace.{u} := by
      have h := spacesEdgeOfHom_spacesHom (Edge.id twoPointsSpace.{u})
      have h0 : spacesHom (Edge.id twoPointsSpace.{u}) = 𝟙 twoPointsKan.{u} :=
        spacesHom_id twoPointsSpace.{u}
      exact (congrArg spacesEdgeOfHom h0.symm).trans h
    have hComp := spaces_compStruct_of_hom twoPointsSwapIso.{u}.hom twoPointsSwapIso.{u}.hom
    have hInv : twoPointsSwapIso.{u}.hom ≫ twoPointsSwapIso.{u}.hom = 𝟙 twoPointsKan.{u} :=
      twoPointsSwapIso.{u}.hom_inv_id
    rw [hInv, hId] at hComp
    have hOp : Edge.CompStruct (sliceBaseOpEdge twoPointsSwapEdge.{u})
        (sliceBaseOpEdge twoPointsSwapEdge.{u}) (sliceBaseOpEdge (Edge.id twoPointsSpace.{u})) :=
      sliceBaseOpEdge_compStruct hComp
    rw [HomotopyCategory.homMk_comp_homMk hOp, sliceBaseOpEdge_id, HomotopyCategory.homMk_id]

/-- In `h((sliceBase spaces.{u}).op)`, the two point inclusions `false, true : * ⟶ {false, true}`
are distinct morphisms `2 ⟶ *`, and the `Bool.not` involution swaps `false` to `true`. -/
theorem homMk_sliceBaseOpEdge_twoPointsFalse_ne_true :
    homMk (sliceBaseOpEdge twoPointsFalseEdge.{u}) ≠
      homMk (sliceBaseOpEdge twoPointsTrueEdge.{u}) ∧
    homMk (sliceBaseOpEdge twoPointsSwapEdge.{u}) ≫
      homMk (sliceBaseOpEdge twoPointsFalseEdge.{u}) =
      homMk (sliceBaseOpEdge twoPointsTrueEdge.{u}) := by
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory_ambient
  constructor
  · intro hEq
    have hSp : homMk twoPointsFalseEdge.{u} = homMk twoPointsTrueEdge.{u} :=
      homMk_eq_of_homMk_sliceBaseOpEdge_eq hEq
    let cPt : spacesπ₀.obj (HomotopyCategory.mk onePointSpacesVertex.{u}) :=
      π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit
    have hPt : ∀ b : Bool,
        π₀DiscreteKanEquiv (ULift.{u} Bool)
          (spacesπ₀.map (homMk (spacesEdgeOfHom
            (ObjectProperty.homMk (discreteKanPoint (ULift.up b)) :
              onePointSpace.{u} ⟶ twoPointsKan.{u}) :
              Edge onePointSpacesVertex.{u} twoPointsSpace.{u})) cPt) = ⟨b⟩ := by
      intro b
      have h1 := spacesπ₀_map_homMk (spacesEdgeOfHom
        (ObjectProperty.homMk (discreteKanPoint (ULift.up b)) :
          onePointSpace.{u} ⟶ twoPointsKan.{u}) :
          Edge onePointSpacesVertex.{u} twoPointsSpace.{u}) cPt
      rw [h1]
      have h2 := congrArg (fun f : onePointSpace.{u} ⟶ twoPointsKan.{u} ↦
          π₀DiscreteKanEquiv (ULift.{u} Bool)
            (mapπ₀ f.hom (π₀.mk (X := onePointSpace.{u}.obj) PUnit.unit)))
        (spacesHom_spacesEdgeOfHom (ObjectProperty.homMk (discreteKanPoint (ULift.up b))))
      refine h2.trans ?_
      rw [mapπ₀_mk]
      rfl
    have hEval := congrArg (fun f : HomotopyCategory.mk onePointSpacesVertex.{u} ⟶
        HomotopyCategory.mk twoPointsSpace.{u} ↦
        π₀DiscreteKanEquiv (ULift.{u} Bool) (spacesπ₀.map f cPt)) hSp
    have hL : π₀DiscreteKanEquiv (ULift.{u} Bool)
        (spacesπ₀.map (homMk twoPointsFalseEdge.{u}) cPt) = ⟨false⟩ := hPt false
    have hR : π₀DiscreteKanEquiv (ULift.{u} Bool)
        (spacesπ₀.map (homMk twoPointsTrueEdge.{u}) cPt) = ⟨true⟩ := hPt true
    rw [hL, hR] at hEval
    exact Bool.noConfusion (congrArg ULift.down hEval)
  · have hSwap : (ObjectProperty.homMk (discreteKanPoint (ULift.up false)) :
        onePointSpace.{u} ⟶ twoPointsKan.{u}) ≫ twoPointsSwapIso.{u}.hom =
        ObjectProperty.homMk (discreteKanPoint (ULift.up true)) :=
      InducedCategory.hom_ext (by ext d _; rfl)
    have hComp := spaces_compStruct_of_hom
      (ObjectProperty.homMk (discreteKanPoint (ULift.up false)) :
        onePointSpace.{u} ⟶ twoPointsKan.{u}) twoPointsSwapIso.{u}.hom
    rw [hSwap] at hComp
    exact HomotopyCategory.homMk_comp_homMk (sliceBaseOpEdge_compStruct hComp)

/-- **Positive moving witness for HTT Remark 6.3.5.10 on `spaces.{u}`.**
Unconditionally applying `EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceFunctor`:
- `etaleSliceFunctor isInfinityTopos_spaces.{u}` sends the `Bool.not` involution to a **nontrivial**
  order-2 automorphism in `h((LTop^ét)_{spaces/})`;
- it sends the two point inclusions `false, true : * ⟶ 2` to **distinct** morphisms in
  `h((LTop^ét)_{spaces/})` exchanged by the `Bool.not` automorphism;
- it induces simplicial homotopy equivalences on the whole left mapping spaces over `spaces.{u}` at
  both `(2, 2)` and `(2, *)`;
- combined with `isEssentiallySurjective_etaleSliceFunctor`, it is a categorical equivalence
  `(sliceBase spaces.{u}).op ≃ (lTopEt)_{spaces/}`; and
- composing with `etaleUndercategoryInclusion` yields a fully faithful embedding
  `(sliceBase spaces.{u}).op ↪ LTop_{spaces/}`. -/
theorem witness_etaleSliceFunctor_preserves_moving_distinctness :
    let χ := etaleSliceFunctor isInfinityTopos_spaces.{u}
    let hχ := mapHomotopyCategory χ
    (hχ.map (homMk (sliceBaseOpEdge twoPointsSwapEdge.{u})) ≠
        𝟙 (hχ.obj (HomotopyCategory.mk (sliceBaseOpVertex twoPointsSpace.{u}))) ∧
      hχ.map (homMk (sliceBaseOpEdge twoPointsSwapEdge.{u})) ≫
        hχ.map (homMk (sliceBaseOpEdge twoPointsSwapEdge.{u})) =
        𝟙 (hχ.obj (HomotopyCategory.mk (sliceBaseOpVertex twoPointsSpace.{u})))) ∧
    (hχ.map (homMk (sliceBaseOpEdge twoPointsFalseEdge.{u})) ≠
        hχ.map (homMk (sliceBaseOpEdge twoPointsTrueEdge.{u})) ∧
      hχ.map (homMk (sliceBaseOpEdge twoPointsSwapEdge.{u})) ≫
        hχ.map (homMk (sliceBaseOpEdge twoPointsFalseEdge.{u})) =
        hχ.map (homMk (sliceBaseOpEdge twoPointsTrueEdge.{u}))) ∧
    HasSimplicialHomotopyInverse (leftMappingSpacePostcomp χ
      (sliceBaseOpVertex twoPointsSpace.{u}) (sliceBaseOpVertex twoPointsSpace.{u})) ∧
    HasSimplicialHomotopyInverse (leftMappingSpacePostcomp χ
      (sliceBaseOpVertex twoPointsSpace.{u}) (sliceBaseOpVertex onePointSpacesVertex.{u})) ∧
    categoricalEquivalences χ ∧
    SimplicialMap.IsFullyFaithful (χ ≫ etaleUndercategoryInclusion isInfinityTopos_spaces.{u}) := by
  have : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory_ambient
  have : (sliceBase spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have : (sliceBase spaces.{u}).op.Quasicategory := quasicategory_op
  have : (simplicialUndercategory (SSet.const (etaleVertex isInfinityTopos_spaces.{u}) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of isInfinityTopos_spaces.{u})) :
      (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hff := HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceFunctor isInfinityTopos_spaces.{u}
  obtain ⟨hOrd⟩ := hff.ordinary
  have hSwap := homMk_sliceBaseOpEdge_twoPointsSwap_ne_id.{u}
  have hPts := homMk_sliceBaseOpEdge_twoPointsFalse_ne_true.{u}
  have hLeft :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
      (etaleSliceFunctor isInfinityTopos_spaces.{u})).1 hff
  have hES : SimplicialMap.IsEssentiallySurjective (etaleSliceFunctor isInfinityTopos_spaces.{u}) :=
    ⟨fun y ↦ by
      obtain ⟨U, ⟨e⟩⟩ := isEssentiallySurjective_etaleSliceFunctor isInfinityTopos_spaces.{u} y
      exact ⟨HomotopyCategory.mk (sliceBaseOpVertex U), ⟨e⟩⟩⟩
  have hCatEq : SimplicialMap.IsCategoricalEquivalence
      (etaleSliceFunctor isInfinityTopos_spaces.{u}) :=
    (SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hff, hES⟩
  have hCat : categoricalEquivalences (etaleSliceFunctor isInfinityTopos_spaces.{u}) :=
    hCatEq.categoricalEquivalences
  have hEmb : SimplicialMap.IsFullyFaithful
      (etaleSliceFunctor isInfinityTopos_spaces.{u} ≫
        etaleUndercategoryInclusion isInfinityTopos_spaces.{u}) := by
    rw [← etaleUndercategoryIsoFullSub_hom_ι isInfinityTopos_spaces.{u}, ← Category.assoc]
    have hIsoFF : SimplicialMap.IsFullyFaithful
        (etaleUndercategoryIsoFullSub isInfinityTopos_spaces.{u}).hom :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences.of_isIso _))).1
    exact (hff.comp hIsoFF).comp (isFullyFaithful_fullSubcategory_ι _)
  refine ⟨⟨fun hEq ↦ hSwap.1 (hOrd.map_injective
      (hEq.trans (CategoryTheory.Functor.map_id _ _).symm)), ?_⟩,
    ⟨fun hEq ↦ hPts.1 (hOrd.map_injective hEq), ?_⟩,
    hLeft _ _, hLeft _ _, hCat, hEmb⟩
  · rw [← CategoryTheory.Functor.map_comp, hSwap.2, CategoryTheory.Functor.map_id]
  · rw [← CategoryTheory.Functor.map_comp, hPts.2]

/-! ### 2. Regression contrast: `twoPointsFiberSwap_regression` vs lifted `(LTop^ét)_{spaces/}` -/

/-- **Regression contrast (`twoPointsFiberSwap_regression` vs lifted `(LTop^ét)_{spaces/}`).**
On `spaces.{u}`, `twoPointsFiberSwap_regression` exhibits an actual fiber-swap autoequivalence
`w_U : 𝒮_{/2} ⟶ 𝒮_{/2}` that preserves the bare inverse image `π_U.inverseImage` up to homotopy
(`AreHomotopic (π_U.inverseImage ≫ w_U) π_U.inverseImage`), yet conjugates the pullback along
`false : * ⟶ 2` to the pullback along `true : * ⟶ 2` (`AreHomotopic (w_U ≫ a₀_pull) a₁_pull`,
`¬ AreHomotopic (w_U ≫ a₀_pull) a₀_pull`).

Thus pointwise endpoint identifications in bare `LTop` cannot pin down mapping spaces without
coherent transport of the undercategory triangles over the base `X`. By contrast, inside the
lifted undercategory `(LTop^ét)_{spaces/}`, `etaleSliceFunctor` unconditionally sends `Bool.not`
to a **non-identity** automorphism and keeps `false^*` and `true^*` distinct. -/
theorem witness_twoPointsFiberSwap_regression_contrast :
    (∃ (π_U : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) spaces.{u})
      (a₀_pull a₁_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
        simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (w_U : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
        simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})),
      categoricalEquivalences w_U ∧
      AreHomotopic (π_U.inverseImage ≫ w_U) π_U.inverseImage ∧
      AreHomotopic (w_U ≫ a₀_pull) a₁_pull ∧
      ¬ AreHomotopic (w_U ≫ a₀_pull) a₀_pull) ∧
    (mapHomotopyCategory (etaleSliceFunctor isInfinityTopos_spaces.{u})).map
        (homMk (sliceBaseOpEdge twoPointsSwapEdge.{u})) ≠
      𝟙 ((mapHomotopyCategory (etaleSliceFunctor isInfinityTopos_spaces.{u})).obj
        (HomotopyCategory.mk (sliceBaseOpVertex twoPointsSpace.{u}))) ∧
    (mapHomotopyCategory (etaleSliceFunctor isInfinityTopos_spaces.{u})).map
        (homMk (sliceBaseOpEdge twoPointsFalseEdge.{u})) ≠
      (mapHomotopyCategory (etaleSliceFunctor isInfinityTopos_spaces.{u})).map
        (homMk (sliceBaseOpEdge twoPointsTrueEdge.{u})) := by
  have hS : IsInfinityTopos.{u, u + 1} spaces.{u} := isInfinityTopos_spaces.{u}
  have : spaces.{u}.Quasicategory := hS.quasicategory_ambient
  obtain ⟨π_U, hπ_U, -⟩ := hS.exists_geometricMorphism_slice twoPointsSpace.{u}
  obtain ⟨φ₀, hφ₀, -⟩ := exists_etaleLeftGeometricMorphism_slicePullback hS
    (SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge)
  obtain ⟨φ₁, hφ₁, -⟩ := exists_etaleLeftGeometricMorphism_slicePullback hS
    (SSet.yonedaEquiv.symm twoPointsTrueEdge.{u}.edge)
  let a₀_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
      simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
    eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u})).symm ≫
      φ₀.inverseImage ≫
      eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}))
  let a₁_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
      simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
    eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u})).symm ≫
      φ₁.inverseImage ≫
      eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}))
  have ha₀ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge)).IsAssociatedRight
      (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u})) ≫ a₀_pull ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}).symm)) := by
    simpa only [a₀_pull, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp] using hφ₀
  have ha₁ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm twoPointsTrueEdge.{u}.edge)).IsAssociatedRight
      (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u})) ≫ a₁_pull ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}).symm)) := by
    simpa only [a₁_pull, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp] using hφ₁
  obtain ⟨w_U, hw_cat, hw_π, hw_a1, hw_ne⟩ := twoPointsFiberSwap_regression π_U hπ_U ha₀ ha₁
  have hPos := witness_etaleSliceFunctor_preserves_moving_distinctness.{u}
  exact ⟨⟨π_U, a₀_pull, a₁_pull, w_U, hw_cat, hw_π, hw_a1, hw_ne⟩, hPos.1.1, hPos.2.1.1⟩

/-! ### 3. Negative contrast: non-étale geometric morphism in `LTop_{spaces/}` outside essential image -/

/-- Canonical isomorphism `Diagrams.{u} 0 ≅ spaces.{u}` (`Fun(Δ⁰, 𝒮) ≅ 𝒮`). -/
private def diagramsZeroIsoSpaces : Diagrams.{u} 0 ≅ spaces.{u} :=
  let eChain : chain.{u} 0 ≅ 𝟙_ SSet.{u + 1} :=
    (stdSimplex.isoNerve.{u + 1} 0).symm ≪≫
      stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  (internalHom.mapIso eChain.symm.op).app spaces.{u} ≪≫ (MonoidalClosed.unitNatIso.app spaces.{u}).symm

/-- Concrete non-étale geometric morphism `Diagrams.{u} 1 ⟶ spaces.{u}` obtained by composing the
non-algebraic morphism `Diagrams.{u} 1 ⟶ Diagrams.{u} 0` (`Examples.AlgebraicGeometricMorphisms`)
with the canonical equivalence `Diagrams.{u} 0 ≅ spaces.{u}`. -/
theorem exists_nonEtale_spaces_geometricMorphism :
    ∃ π : GeometricMorphism.{u, u + 1} (Diagrams.{u} 1) spaces.{u},
      ¬ π.IsEtale := by
  obtain ⟨π₀, -, hNotAlg⟩ := exists_not_isAlgebraic.{u}
  let gIso : GeometricMorphism.{u, u + 1} (Diagrams.{u} 0) spaces.{u} :=
    GeometricMorphism.ofIso isInfinityTopos_spaces.{u} diagramsZeroIsoSpaces.{u}
  have hgEt : gIso.IsEtale :=
    GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward gIso
      (by rw [GeometricMorphism.ofIso_pushforward]; exact categoricalEquivalences.of_isIso _)
  refine ⟨π₀.comp gIso, fun hEt ↦ hNotAlg ?_⟩
  exact ((π₀.isEtale_comp_iff hgEt).1 hEt).isAlgebraic

/-- `IsEtaleUnderVertex hX` is closed under isomorphism in `h(LTop_{X/})`. -/
theorem isEtaleUnderVertex_of_iso {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {y₁ y₂ : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).HomotopyCategory}
    (i : y₁ ≅ y₂) (hy₁ : IsEtaleUnderVertex hX y₁) :
    IsEtaleUnderVertex hX y₂ := by
  let vX := lTopVertex (LTopStrict.of hX)
  let pL : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := SSet.const vX
  have : (simplicialUndercategory pL).Quasicategory := quasicategory_simplicialUndercategory _
  induction y₁ using HomotopyCategory.rec with | mk a₁ =>
  induction y₂ using HomotopyCategory.rec with | mk a₂ =>
  have hiIso : IsIso i.hom := i.isIso_hom
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have : IsIso (homMk e) := he.symm ▸ hiIso
  -- Lift `e : Δ[1] ⟶ LTop_{X/}` to its underlying 2-simplex `σ : Δ[2] ⟶ LTop`.
  let em : (Δ[1] : SSet.{u + 2}) ⟶ simplicialUndercategory pL := SSet.yonedaEquiv.symm e.edge
  let σm : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
    (simplicialJoinStdIso.{u + 2} 0 1).inv ≫ (simplicialUndercategoryHomEquiv pL Δ[1] em).val
  let σ : (LTop.{u} : SSet.{u + 2}) _⦋2⦌ := SSet.yonedaEquiv σm
  have hFace (k : Fin 2) :
      stdSimplex.δ (if k = 0 then (1 : Fin 3) else 2) ≫ σm =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv pL
            (if k = 0 then a₂ else a₁)).val := by
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (𝟙 ⦋0⦌) (SimplexCategory.δ k)
    have hId : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) :=
      stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId] at hNat
    have hδ : stdSimplex.δ (if k = 0 then (1 : Fin 3) else 2) =
        stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ k)) := by
      fin_cases k <;> exact congrArg stdSimplex.map (by decide)
    rw [hδ]
    dsimp only [σm]
    rw [← Category.assoc]
    have hStep : stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ k)) ≫
        (simplicialJoinStdIso.{u + 2} 0 1).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ k) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso.{u + 2} 0 0)).2 hNat.symm
    rw [hStep, Category.assoc, ← simplicialUndercategoryHomEquiv_naturality,
      simplicialUndercategoryVertexEquiv_apply_val]
    congr 3
    apply SSet.yonedaEquiv.injective
    have hD : SSet.yonedaEquiv (stdSimplex.δ k ≫ em) =
        (simplicialUndercategory pL).δ k e.edge := by
      rw [← delta_yonedaEquiv_local]; exact congrArg _ (Equiv.apply_symm_apply _ _)
    rw [hD, Equiv.apply_symm_apply]
    fin_cases k
    · exact e.tgt_eq
    · exact e.src_eq
  have hδ2 : (LTop.{u} : SSet.{u + 2}).δ (2 : Fin 3) σ = underVertexEdge hX a₁ := by
    rw [delta_yonedaEquiv_local]
    simpa [underVertexEdge] using congrArg SSet.yonedaEquiv (hFace 1)
  have hδ1 : (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 3) σ = underVertexEdge hX a₂ := by
    rw [delta_yonedaEquiv_local]
    simpa [underVertexEdge] using congrArg SSet.yonedaEquiv (hFace 0)
  have hδ0 : (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 3) σ =
      (e.map (simplicialUndercategoryProjection pL)).edge := by
    rw [delta_yonedaEquiv_local]
    have hInr : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 0 1).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[1] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [σm]
    rw [← Category.assoc, hInr, ← simplicialUndercategoryProjection_homEquiv]
    have hY := SSet.yonedaEquiv_comp em (simplicialUndercategoryProjection pL)
    rw [Equiv.apply_symm_apply] at hY
    exact hY
  let e₂ : Edge vX ((simplicialUndercategoryProjection pL).app (op ⦋0⦌) a₁) :=
    Edge.mk (underVertexEdge hX a₁)
      (by
        have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
        rw [underVertexEdge, delta_yonedaEquiv_local, ← Category.assoc, h0,
          (simplicialUndercategoryVertexEquiv pL a₁).property, SSet.yonedaEquiv_const])
      (by
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
        rw [underVertexEdge, delta_yonedaEquiv_local, ← Category.assoc, h0,
          simplicialUndercategoryVertexEquiv_apply_val,
          ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  let e₁ : Edge vX ((simplicialUndercategoryProjection pL).app (op ⦋0⦌) a₂) :=
    Edge.mk (underVertexEdge hX a₂)
      (by
        have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
        rw [underVertexEdge, delta_yonedaEquiv_local, ← Category.assoc, h0,
          (simplicialUndercategoryVertexEquiv pL a₂).property, SSet.yonedaEquiv_const])
      (by
        have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
        rw [underVertexEdge, delta_yonedaEquiv_local, ← Category.assoc, h0,
          simplicialUndercategoryVertexEquiv_apply_val,
          ← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  let e₀ := e.map (simplicialUndercategoryProjection pL)
  have hIso₀ : IsIso (homMk e₀) :=
    inferInstanceAs (IsIso ((mapHomotopyCategory (simplicialUndercategoryProjection pL)).map (homMk e)))
  have hComp : Edge.CompStruct e₂ e₀ e₁ := ⟨σ, hδ2, hδ0, hδ1⟩
  have hy₁' : e₂.edge ∈ EtaleSliceFunctor.lTopEt.{u}.obj (op ⦋1⦌) := hy₁
  exact EtaleSliceFunctor.edge_mem_lTopEt_of_compStruct hComp hy₁'
    (EtaleSliceFunctor.edge_mem_lTopEt_of_isIso e₀)

/-- **Negative non-étale geometric morphism contrast in `LTop_{spaces/}` (unconditional).**
Exhibits a concrete vertex `v` of `LTop_{spaces/}` arising from the non-étale geometric morphism
`Diagrams.{u} 1 ⟶ spaces.{u}` such that:
1. `v` does **not** satisfy `IsEtaleUnderVertex isInfinityTopos_spaces.{u}` (its underlying
   `LTop`-edge lies outside both `EtaleSliceFunctor.lTopEt.{u}` and the mounted
   `HigherToposTheory.lTopEt.{u}`); and
2. `v` lies strictly outside the essential image of the embedding
   `etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ etaleUndercategoryInclusion isInfinityTopos_spaces.{u} :
   (sliceBase spaces.{u}).op ⟶ LTop_{spaces/}` (no `U : spaces.{u} _⦋0⦌` maps to an object
   isomorphic to `v` in `h(LTop_{spaces/})`). -/
theorem witness_nonEtale_outside_essentialImage_lTopUnder :
    let hS := isInfinityTopos_spaces.{u}
    ∃ v : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hS)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))) _⦋0⦌,
      ¬ IsEtaleUnderVertex hS (HomotopyCategory.mk v) ∧
      underVertexEdge hS v ∉ HigherToposTheory.lTopEt.{u}.obj (op ⦋1⦌) ∧
      ∀ U : spaces.{u} _⦋0⦌,
        IsEmpty ((mapHomotopyCategory (etaleSliceFunctor hS ≫ etaleUndercategoryInclusion hS)).obj
          (HomotopyCategory.mk (sliceBaseOpVertex U)) ≅ HomotopyCategory.mk v) := by
  let hS := isInfinityTopos_spaces.{u}
  obtain ⟨π, hNotEt⟩ := exists_nonEtale_spaces_geometricMorphism.{u}
  have hSrc : stdSimplex.δ (1 : Fin 2) ≫ π.lTopEdge =
      SSet.const (lTopVertex (LTopStrict.of hS)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply Subtype.ext
    apply catInfinity.vertexEquiv.injective
    have h1 : (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ π.lTopEdge)).1 =
        SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ π.lTopEdge ≫ LTop.{u}.ι) := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]; rfl
    rw [h1, π.lTopEdge_comp_ι]
    have hP : catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
        catInfinityEdgeOf (C := ⟨spaces.{u}, π.targetTopos.quasicategory⟩)
          (D := ⟨Diagrams.{u} 1, π.sourceTopos.quasicategory⟩) π.inverseImage)) =
        ⟨spaces.{u}, π.targetTopos.quasicategory⟩ :=
      ((catInfinity.edgeEquiv ⟨spaces.{u}, π.targetTopos.quasicategory⟩
        ⟨Diagrams.{u} 1, π.sourceTopos.quasicategory⟩).symm π.inverseImage).property.1
    exact hP.trans (vertexEquiv_lTopVertex (LTopStrict.of hS)).symm
  let pL : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
    SSet.const (lTopVertex (LTopStrict.of hS))
  let v : (simplicialUndercategory pL) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv pL).symm
      ⟨(simplicialJoinStdIso.{u + 2} 0 0).hom ≫ π.lTopEdge, by
        rw [← Category.assoc, simplicialJoinStdIso_inl]
        have hδ1 : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) =
            stdSimplex.δ (1 : Fin 2) := congrArg stdSimplex.map (by decide)
        rw [hδ1, hSrc]⟩
  have hEdgeEq : underVertexEdge hS v = SSet.yonedaEquiv π.lTopEdge := by
    dsimp only [underVertexEdge, v]
    rw [Equiv.apply_symm_apply, Iso.inv_hom_id_assoc]
  have hNotMemMounted : underVertexEdge hS v ∉ HigherToposTheory.lTopEt.{u}.obj (op ⦋1⦌) := by
    rw [hEdgeEq]
    exact fun hMem ↦ hNotEt (π.lTopEdge_mem_lTopEt_iff.1 hMem)
  have hNotMemLocal : ¬ IsEtaleUnderVertex hS (HomotopyCategory.mk v) := by
    intro hMem
    have hM : underVertexEdge hS v ∈ HigherToposTheory.lTopEt.{u}.obj (op ⦋1⦌) :=
      (HigherToposTheory.mem_lTopEt_iff (underVertexEdge hS v)).2
        ((EtaleSliceFunctor.mem_lTopEt_iff (underVertexEdge hS v)).1 hMem)
    exact hNotMemMounted hM
  refine ⟨v, hNotMemLocal, hNotMemMounted, fun U ↦ ⟨fun iso ↦ ?_⟩⟩
  have hImgEt : IsEtaleUnderVertex hS
      ((mapHomotopyCategory (etaleSliceFunctor hS ≫ etaleUndercategoryInclusion hS)).obj
        (HomotopyCategory.mk (sliceBaseOpVertex U))) := by
    let u := (etaleSliceFunctor hS).app (op ⦋0⦌) (sliceBaseOpVertex U)
    have hMemRange : (etaleUndercategoryInclusion hS).app (op ⦋0⦌) u ∈
        (Subcomplex.range (etaleUndercategoryInclusion hS)).obj (op ⦋0⦌) :=
      ⟨u, rfl⟩
    rw [range_etaleUndercategoryInclusion hS] at hMemRange
    have hV := hMemRange (𝟙 ⦋0⦌)
    simpa [IsEtaleUnderVertex, u] using hV
  exact hNotMemLocal (isEtaleUnderVertex_of_iso hS iso hImgEt)

/-! ### 4. Mounted `LTop^ét` compatibility & universal base-twist transfer -/

/-- Strict subcomplex agreement `EtaleSliceFunctor.lTopEt.{u} = HigherToposTheory.lTopEt.{u}`
verified via their public simplex membership characterizations. -/
theorem witness_mounted_lTopEt_agreement :
    EtaleSliceFunctor.lTopEt.{u} = HigherToposTheory.lTopEt.{u} :=
  HigherToposTheory.EtaleSliceFullFaithfulness.etaleSliceFunctor_lTopEt_eq.{u}

/-- **Universal transfer to any competing slice lift** (mirroring `isFullyFaithful_of_sliceLift`
and `categoricalEquivalences_of_sliceLift`): for any ∞-topos `X` and any competing lift
`χ' : (sliceBase X).op ⟶ (lTopEt)_{X/}` classifying `targetEval X` with an equivalence at a
final object `t`, full faithfulness of `etaleSliceFunctor hX` transfers via
`exists_baseTwist_areHomotopic_of_sliceLift` to full faithfulness and categorical equivalence of
`χ'`. -/
theorem witness_sliceLift_transfer {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {χ' : (sliceBase X).op ⟶ simplicialUndercategory (SSet.const (etaleVertex hX) :
      (Δ[0] : SSet.{u + 2}) ⟶ (EtaleSliceFunctor.lTopEt.{u} : SSet.{u + 2}))}
    (hClass : ClassifiesCartesianFibration (targetEval X)
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫
        EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    {t : X _⦋0⦌} (ht : IsFinal X t)
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (etaleVertex hX)
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex t))))) :
    SimplicialMap.IsFullyFaithful χ' ∧ categoricalEquivalences χ' := by
  exact ⟨HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_of_sliceLift hX hClass ht hFinalIso,
    HigherToposTheory.EtaleSliceFullFaithfulness.categoricalEquivalences_of_sliceLift hX hClass ht hFinalIso⟩

end

end HigherToposTheory.Examples.EtaleSliceFullFaithfulness
