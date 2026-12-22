module

public import HigherToposTheory.Chapter5.CompactDiagramShapes
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.Necklaces

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem diagramRestriction_eval {A B C : SSet.{u}} (i : A ⟶ B) (x : A _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex x C = evalAtVertex (i.app _ x) C := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp]
  rfl

/-- For a single indexing shape, colimits of its diagrams in the target suffice
to show that restriction preserves the supplied cone. -/
theorem isColimitDiagram_diagramRestriction {I A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) (c : simplicialRightCone I ⟶ (ihom B).obj C)
    (hc : IsColimitDiagram c) (hC : ∀ f : I ⟶ C,
      ∃ d : simplicialRightCone I ⟶ C, simplicialRightConeDiagram.app I ≫ d = f ∧
        IsColimitDiagram d) :
    IsColimitDiagram (c ≫ (pre i).app C) := by
  apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ (pre i).app C) (fun x ↦ hC _)).2
  intro x
  let a : (ihom B).obj C ⟶ (ihom A).obj C := (pre i).app C
  let b : (ihom A).obj C ⟶ C := evalAtVertex x C
  let d : (ihom B).obj C ⟶ C := evalAtVertex (i.app _ x) C
  have h : (c ≫ a) ≫ b = c ≫ d :=
    (Category.assoc c a b).trans (congrArg (c ≫ ·) (diagramRestriction_eval i x))
  exact (congrArg (IsColimitDiagram (K := I)) h).mpr
    ((isColimitDiagram_functorSimplicialSet_iff c (fun x ↦ hC _)).1 hc (i.app _ x))

/-- A shape property holding for the point and the arrow holds for every simplex
if it is stable under monomorphic pushouts and categorical equivalences of shapes. -/
theorem diagramShape_induction_of_spine (P : SSet.{u} → Prop)
    (hEquiv : ∀ {A B : SSet.{u}} {i : A ⟶ B}, categoricalEquivalences i → P A → P B)
    (hPushout : ∀ {A B E X : SSet.{u}} {f : A ⟶ B} {g : A ⟶ E} {i : B ⟶ X} {j : E ⟶ X},
      IsPushout f g i j → Mono g → P A → P B → P E → P X)
    (hPoint : P (Δ[0] : SSet.{u})) (hArrow : P (Δ[1] : SSet.{u})) (n : ℕ) :
    P (Δ[n] : SSet.{u}) := by
  induction n with
  | zero => exact hPoint
  | succ n ih =>
    let e : (necklaceSubcomplex.{u} [1] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) :=
      Subcomplex.eqToIso (necklaceSubcomplex_singleton 1) ≪≫ Subcomplex.topIso Δ[1]
    have hEdge := hEquiv (categoricalEquivalences.of_isIso e.inv) hArrow
    have hm : Mono (SSet.const (necklaceSubcomplexSrc [1]) : (Δ[0] : SSet.{u}) ⟶ _) :=
      ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact hEquiv (innerAnodyneExtensions_necklaceSubcomplex_ι (n :: [1])).categoricalEquivalence
      (hPushout (isPushout_necklaceSubcomplex_cons n [1]) hm hPoint ih hEdge)

end
end HigherToposTheory
