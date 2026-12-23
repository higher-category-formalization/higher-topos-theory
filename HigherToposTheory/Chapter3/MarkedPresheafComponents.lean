module

public import HigherToposTheory.Chapter3.SharpGeometricEquivalences
public import HigherToposTheory.Chapter3.MarkedPresheafProjectiveTargetChange
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
import all HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory
  MorphismProperty Opposite SSet
open scoped Simplicial MonoidalCategory
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u v w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

private def markedConst {M N : MarkedSSet.{u}} (p : N.obj _⦋0⦌) : M ⟶ N :=
  ⟨SSet.const p, fun _ ↦ N.const_mem _⟩

/-- The actual action of a vertex of a simplicial Hom on marked values. -/
def vertexAction {x y : B} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) : F.value y ⟶ F.value x :=
  lift (markedConst a) (𝟙 _) ≫ F.action x y

private theorem vertexAction_id (x : B) :
    vertexAction F ((eId SSet.{u} x).app _ PUnit.unit) = 𝟙 (F.value x) := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  let m : Opposite.op ⦋0⦌ ⟶ d := (d.unop.const ⦋0⦌ 0).op
  have h := (eId SSet.{u} x).naturality_apply m PUnit.unit
  change (F.diagram.presheaf.action x x).app d
      ⟨(x ⟶[SSet.{u}] x).map m ((eId SSet.{u} x).app _ PUnit.unit), a⟩ = a
  rw [← h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.diagram.presheaf.action_id x) d) a

private theorem vertexAction_comp {x y z : B} (a : (x ⟶[SSet.{u}] y) _⦋0⦌)
    (b : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    vertexAction F ((eComp SSet.{u} x y z).app _ (a, b)) = vertexAction F b ≫ vertexAction F a := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro t
  let m : Opposite.op ⦋0⦌ ⟶ d := (d.unop.const ⦋0⦌ 0).op
  change (F.diagram.presheaf.action x z).app d
      ⟨(x ⟶[SSet.{u}] z).map m ((eComp SSet.{u} x y z).app _ (a, b)), t⟩ =
    (F.diagram.presheaf.action x y).app d ⟨(x ⟶[SSet.{u}] y).map m a,
      (F.diagram.presheaf.action y z).app d ⟨(y ⟶[SSet.{u}] z).map m b, t⟩⟩
  have h := SimplicialPresheafDiagram.comp_map (C := B) (x := x) (y := y) (z := z) m a b
  rw [h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.diagram.presheaf.action_comp x y z) d)
    ⟨(x ⟶[SSet.{u}] y).map m a, (y ⟶[SSet.{u}] z).map m b, t⟩

private theorem vertexAction_natural {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    {x y : B} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    vertexAction F a ≫ component f x = component f y ≫ vertexAction G a := by
  unfold vertexAction
  rw [Category.assoc, marked_component_action, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem absoluteCartesianEquivalences_snd_sharpInterval (M : MarkedSSet.{u}) :
    absoluteCartesianEquivalences (snd (sharp.obj (Δ[1] : SSet.{u})) M) := by
  let A := sharp.obj (Δ[0] : SSet.{u})
  let v := sharp.map (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
  have h : absoluteCartesianEquivalences v :=
    absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences_stdSimplex _)
  let e : A ⊗ M ≅ M := {
    hom := snd _ _
    inv := lift (isTerminalSharpPoint.from M) (𝟙 _)
    hom_inv_id := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.id_comp]
        exact isTerminalSharpPoint.hom_ext _ _
      · simp only [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
    inv_hom_id := lift_snd _ _ }
  let : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  have hd : v ▷ M ≫ e.hom = snd (sharp.obj (Δ[1] : SSet.{u})) M := whiskerRight_snd v M
  exact hd ▸ absoluteCartesianEquivalences.comp_mem _ _
    (absolute_whiskerRight_parameter v h M) (absolute_mem_of_iso e.hom)

private def sharpIntervalSection (M : MarkedSSet.{u}) (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    M ⟶ sharp.obj (Δ[1] : SSet.{u}) ⊗ M :=
  lift (markedConst v) (𝟙 _)

private theorem sharpIntervalSection_edge {x y : B} {a b : (x ⟶[SSet.{u}] y) _⦋0⦌}
    (e : Edge a b) :
    let M := F.value y
    let h := sharp.map (yonedaEquiv.symm e.edge) ▷ M ≫ F.action x y
    sharpIntervalSection M (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) ≫ h =
      vertexAction F a ∧
    sharpIntervalSection M (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))) ≫ h =
      vertexAction F b := by
  dsimp only
  constructor
  · have hv : (yonedaEquiv.symm e.edge).app _
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) = a := by
      exact (congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) e.δ_one_yonedaEquiv_symm).trans (Equiv.apply_symm_apply _ _)
    rw [← Category.assoc, sharpIntervalSection, vertexAction, lift_whiskerRight]
    congr 2
    apply MarkedSSet.hom_ext
    change SSet.const _ ≫ yonedaEquiv.symm e.edge = SSet.const a
    rw [const_comp, hv]
  · have hv : (yonedaEquiv.symm e.edge).app _
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))) = b := by
      exact (congrArg (SSet.yonedaEquiv (n := ⦋0⦌)) e.δ_zero_yonedaEquiv_symm).trans (Equiv.apply_symm_apply _ _)
    rw [← Category.assoc, sharpIntervalSection, vertexAction, lift_whiskerRight]
    congr 2
    apply MarkedSSet.hom_ext
    change SSet.const _ ≫ yonedaEquiv.symm e.edge = SSet.const b
    rw [const_comp, hv]


variable {E : Type v} [Category.{w} E] (L : MarkedSSet.{u} ⥤ E)
  (hL : absoluteCartesianEquivalences.IsInvertedBy L)

include hL in
private theorem vertexAction_map_eq_of_edge {x y : B} {a b : (x ⟶[SSet.{u}] y) _⦋0⦌}
    (e : Edge a b) : L.map (vertexAction F a) = L.map (vertexAction F b) := by
  let M := F.value y
  let k := snd (sharp.obj (Δ[1] : SSet.{u})) M
  let : IsIso (L.map k) := hL k (absoluteCartesianEquivalences_snd_sharpInterval M)
  let s := sharpIntervalSection M (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)))
  let t := sharpIntervalSection M (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)))
  let h := sharp.map (SSet.yonedaEquiv.symm e.edge) ▷ M ≫ F.action x y
  have h₁ : s ≫ h = vertexAction F a := (sharpIntervalSection_edge F e).1
  have h₂ : t ≫ h = vertexAction F b := (sharpIntervalSection_edge F e).2
  have hs : L.map s = L.map t := by
    apply (cancel_mono (L.map k)).1
    rw [← L.map_comp, ← L.map_comp]
    have s₁ : s ≫ k = 𝟙 M := lift_snd _ _
    have t₁ : t ≫ k = 𝟙 M := lift_snd _ _
    rw [s₁, t₁]
  calc
    L.map (vertexAction F a) = L.map (s ≫ h) := congrArg L.map h₁.symm
    _ = L.map s ≫ L.map h := L.map_comp s h
    _ = L.map t ≫ L.map h := congrArg (· ≫ L.map h) hs
    _ = L.map (t ≫ h) := (L.map_comp t h).symm
    _ = L.map (vertexAction F b) := congrArg L.map h₂

private def componentValueMap (x y : B) :
    (of.{u} x ⟶ of.{u} y) → (L.obj (F.value y) ⟶ L.obj (F.value x)) :=
  fun f ↦ π₀.lift (fun a ↦ L.map (vertexAction F a)) (fun _ _ e ↦ vertexAction_map_eq_of_edge F L hL e)
    (homEquiv x y f)

private theorem componentValueMap_homMk {x y : B} (a : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    componentValueMap F L hL x y (homMk a) = L.map (vertexAction F a) := rfl

/-- A marked enriched diagram becomes a contravariant functor on components
as soon as absolute Cartesian equivalences are inverted in its values. -/
def componentValueFunctor : ComponentCategory.{u} B ⥤ Eᵒᵖ where
  obj x := op (L.obj (F.value x))
  map {x y} f := (componentValueMap F L hL x y f).op
  map_id x := by
    apply Quiver.Hom.unop_inj
    change componentValueMap F L hL x x (𝟙 (of.{u} (C := B) x)) = 𝟙 (L.obj (F.value x))
    rw [← homMk_id (C := B) x, componentValueMap_homMk, vertexAction_id, L.map_id]
  map_comp {x y z} f g := by
    obtain ⟨a, rfl⟩ := homMk_surjective (C := B) x y f
    obtain ⟨b, rfl⟩ := homMk_surjective (C := B) y z g
    apply Quiver.Hom.unop_inj
    change componentValueMap F L hL x z (homMk a ≫ homMk b) =
      componentValueMap F L hL y z (homMk b) ≫ componentValueMap F L hL x y (homMk a)
    rw [homMk_comp, componentValueMap_homMk, componentValueMap_homMk, componentValueMap_homMk,
      vertexAction_comp, L.map_comp]

/-- A marked enriched map induces the corresponding natural transformation
on the component diagrams. -/
def componentValueNatTrans {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) :
    componentValueFunctor G L hL ⟶ componentValueFunctor F L hL where
  app x := (L.map (component f x)).op
  naturality {x y} a := by
    obtain ⟨v, rfl⟩ := homMk_surjective (C := B) x y a
    apply Quiver.Hom.unop_inj
    change L.map (component f y) ≫ componentValueMap G L hL x y (homMk v) =
      componentValueMap F L hL x y (homMk v) ≫ L.map (component f x)
    rw [componentValueMap_homMk, componentValueMap_homMk, ← L.map_comp, ← L.map_comp, vertexAction_natural]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
