module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.CoherentCollageCylinder
public import HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import HigherToposTheory.Chapter1.NerveEdgeLocalization
import HigherToposTheory.Chapter5.PrintedYonedaNaturality

/-!
# Simplicially enriched transformations and equivalences of functors

Two simplicial functors `F` and `G` that are related by a simplicially enriched transformation
induce homotopic maps on coherent nerves if every component of the transformation is invertible up
to homotopy (`areHomotopic_nerve_of_enrichedTransformation`). Here a vertex of a simplicial Hom is
invertible up to homotopy (`IsHomotopyInvertible`) if it has an inverse up to edges in the
simplicial Homs. The corresponding edge of the coherent nerve is then an equivalence
(`isIso_homMk_of_isHomotopyInvertible`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section Edges

variable {D : SmallSimplicialCategory.{u}}

/-- A vertex `f` of a simplicial Hom is invertible up to homotopy if there is a vertex `g` in the
other direction such that both composites are joined to the identities by an edge. -/
@[expose] def IsHomotopyInvertible {x y : D} (f : (x ⟶[SSet.{u}] y) _⦋0⦌) : Prop :=
  ∃ g : (y ⟶[SSet.{u}] x) _⦋0⦌,
    Nonempty (Edge ((eComp SSet.{u} x y x).app (op ⦋0⦌) (f, g))
      ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit)) ∧
    Nonempty (Edge ((eComp SSet.{u} y x y).app (op ⦋0⦌) (g, f))
      ((eId SSet.{u} y).app (op ⦋0⦌) PUnit.unit))

private abbrev Und (D : SmallSimplicialCategory.{u}) := ForgetEnrichment SSet.{u} D

set_option backward.isDefEq.respectTransparency false in
private theorem coherentNerveEdgeEquiv_ordinary {x y : Und D} (f : x ⟶ y)
    (e : CoherentNerveEdge (C := D) x y)
    (he : SSet.yonedaEquiv e.val = (nerveEdgeOfHom f).edge) :
    coherentNerveEdgeEquiv (C := D) x y e = simplicialHomVertex f := by
  rw [coherentNerveEdgeEquiv_apply]
  apply congrArg (SSet.unitHomEquiv _)
  have key : ∀ (s : (simplicialNerveFunctor.obj D) _⦋1⦌) (hs : s = (nerveEdgeOfHom f).edge)
      (h₀ : s.obj coherentIntervalSource = x) (h₁ : s.obj coherentIntervalTarget = y),
      coherentIntervalPathIso.hom ≫ RightMappingComparison.homMap s h₀ h₁ =
        eHomEquiv SSet.{u} f := by
    rintro s rfl h₀ h₁
    change coherentIntervalPathIso.hom ≫ (ordinaryChainSimplex (C := Und D)
      (ComposableArrows.mk₁ f)).map coherentIntervalSource coherentIntervalTarget ≫ 𝟙 _ = _
    rw [Category.comp_id, ordinaryChainSimplex_map _ _ _ (by decide), ← Category.assoc]
    have hUnit : coherentIntervalPathIso.hom ≫ CartesianMonoidalCategory.toUnit _ = 𝟙 _ :=
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    rw [hUnit, Category.id_comp]
    rfl
  exact key _ he _ _

set_option backward.isDefEq.respectTransparency false in
/-- An edge of the coherent nerve is an equivalence if the corresponding vertex of the simplicial
Hom is invertible up to homotopy. -/
theorem isIso_homMk_of_isHomotopyInvertible {x y : D} (e : CoherentNerveEdge x y)
    (h : IsHomotopyInvertible (coherentNerveEdgeEquiv x y e)) :
    IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e.val))) := by
  let x' : Und D := x
  let y' : Und D := y
  obtain ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩ := h
  obtain ⟨f, hf⟩ := (simplicialHomVertex_bijective x' y').2 (coherentNerveEdgeEquiv x y e)
  obtain ⟨g, rfl⟩ := (simplicialHomVertex_bijective y' x').2 g
  let e' : CoherentNerveEdge x y := ⟨SSet.yonedaEquiv.symm (nerveEdgeOfHom f).edge, by
    rw [coherentNerveEdge_source, coherentNerveEdge_target, Equiv.apply_symm_apply]
    exact ⟨rfl, rfl⟩⟩
  have he' : coherentNerveEdgeEquiv x y e' = simplicialHomVertex f :=
    coherentNerveEdgeEquiv_ordinary f e' (Equiv.apply_symm_apply _ _)
  obtain rfl : e' = e := (coherentNerveEdgeEquiv x y).injective (he'.trans hf)
  rw [← hf] at h₁ h₂
  let T := toSimplicialNerveHomotopyCategory (Und D)
  have c₁ : T.map f ≫ T.map g = 𝟙 _ := by
    rw [← T.map_comp, ← T.map_id]
    exact homMk_nerveEdgeOfHom_eq h₁
  have c₂ : T.map g ≫ T.map f = 𝟙 _ := by
    rw [← T.map_comp, ← T.map_id]
    exact homMk_nerveEdgeOfHom_eq h₂
  have hT : IsIso (T.map f) := ⟨T.map g, c₁, c₂⟩
  have hedge : (nerveEdgeOfHom f).edge = SSet.yonedaEquiv e'.val :=
    (Equiv.apply_symm_apply _ _).symm
  have gen : ∀ {a b a' b' : (simplicialNerveFunctor.obj D) _⦋0⦌} (p : Edge a b) (q : Edge a' b'),
      p.edge = q.edge → IsIso (SSet.HomotopyCategory.homMk p) →
        IsIso (SSet.HomotopyCategory.homMk q) := by
    intro a b a' b' p q hpq hp
    obtain rfl : a = a' := p.src_eq.symm.trans ((congrArg _ hpq).trans q.src_eq)
    obtain rfl : b = b' := p.tgt_eq.symm.trans ((congrArg _ hpq).trans q.tgt_eq)
    obtain rfl : p = q := Edge.ext hpq
    exact hp
  exact gen _ _ hedge hT

end Edges

section Transformations

variable {B D : SmallSimplicialCategory.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A simplicially enriched transformation whose components are invertible up to homotopy gives an
equivalence between the induced functors on coherent nerves. -/
theorem areHomotopic_nerve_of_enrichedTransformation
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) (F G : B ⟶ D)
    (α : GradedNatTrans (𝟙_ (Center SSet.{u})) F ((show B ⟶ B from 𝟙 B).comp SSet.{u} G))
    (hα : ∀ b : B, IsHomotopyInvertible (x := F.obj b) (y := G.obj b)
      ((α.app b).app (op ⦋0⦌) PUnit.unit)) :
    AreHomotopic (simplicialNerveFunctor.map F) (simplicialNerveFunctor.map G) := by
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} D) _ _ hD
  let I := 𝟙 B
  let desc : simplicialCollage I ⟶ D := SimplicialEnrichedCollage.desc I F G α
  refine areHomotopic_of_pointwise_isIso
    (coherentCollageCylinder I ≫ simplicialNerveFunctor.map desc) ?_ ?_ ?_
  · change coherentCylinderEndpoint _ 0 ≫ _ = _
    rw [← Category.assoc, coherentCollageCylinder_source, ← Functor.map_comp]
    exact congrArg simplicialNerveFunctor.map
      (SimplicialEnrichedCollage.sourceInclusion_comp_desc I F G α)
  · change coherentCylinderEndpoint _ 1 ≫ _ = _
    rw [← Category.assoc, coherentCollageCylinder_target, simplicialNerveFunctor.map_id,
      Category.id_comp,
      ← Functor.map_comp]
    exact congrArg simplicialNerveFunctor.map
      (SimplicialEnrichedCollage.targetInclusion_comp_desc I F G α)
  · intro v
    obtain ⟨b, rfl⟩ := (coherentNerveVertexEquiv B).symm.surjective v
    rw [← Category.assoc, coherentCollageCylinder_vertical]
    refine isIso_homMk_of_isHomotopyInvertible ((coherentCollageBridge I b).map desc) ?_
    rw [coherentNerveEdgeEquiv_naturality, coherentNerveEdgeEquiv_coherentCollageBridge]
    have h : (desc.map (SimplicialEnrichedCollage.source I b) (SimplicialEnrichedCollage.target I
        (I.obj b))).app (op ⦋0⦌) (SSet.unitHomEquiv _ (SimplicialEnrichedCollage.mixedEdge I b)) =
        (α.app b).app (op ⦋0⦌) PUnit.unit := by
      rw [← SimplicialEnrichedCollage.mixedEdge_desc I F G α b]
      rfl
    rw [h]
    exact hα b

end Transformations

end

end HigherToposTheory
