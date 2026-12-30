module

public import HigherToposTheory.Chapter4.OriginalOrdinaryStrictification
public import Mathlib.CategoryTheory.PathCategory.MorphismProperty

/-!
# Strict bifibrant factorizations over a free ordinary index

A component factorization extends along every path by lifting on generating
edges. Naturality on paths follows from the two sides of each chosen lift.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.OriginalOrdinaryStrictModelComparison HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories

namespace HigherToposTheory

universe u u' v w

set_option backward.isDefEq.respectTransparency false in
/-- In a path category, an objectwise weak comparison to a fibrant diagram
factors by a strict objectwise trivial cofibration and a strict objectwise
trivial fibration. Its middle is bifibrant when the original values are
cofibrant. -/
theorem exists_bifibrantFactorization_paths {V : Type u} [Quiver.{u'} V]
    {A : Type v} [Category.{w} A] [ModelCategory A] {X Y : Paths V ⥤ A}
    (η : X ⟶ Y) (hX : ∀ j, IsCofibrant (X.obj j)) (hY : ∀ j, IsFibrant (Y.obj j))
    (hη : ∀ j, WeakEquivalence (η.app j)) :
    ∃ (Q : Paths V ⥤ A) (i : X ⟶ Q) (p : Q ⟶ Y),
      i ≫ p = η ∧ ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧
        trivialCofibrations A (i.app j) ∧ trivialFibrations A (p.app j) := by
  let d (j : Paths V) := factorizationData (trivialCofibrations A) (fibrations A) (η.app j)
  let sq {j k : V} (e : j ⟶ k) :
      CommSq (X.map e.toPath ≫ (d k).i) (d j).i (d k).p ((d j).p ≫ Y.map e.toPath) :=
    ⟨by rw [Category.assoc, (d k).fac, η.naturality e.toPath, ← Category.assoc, (d j).fac]⟩
  let hLift (j k : V) : HasLiftingProperty (d j).i (d k).p :=
    hasLiftingProperty_of_wfs _ _ (d j).hi (d k).hp
  let φ : V ⥤q A :=
    { obj := fun j ↦ (d j).Z
      map := fun {j k} e ↦ by
        let := hLift j k
        exact (sq e).lift }
  let Q := Paths.lift φ
  let i : X ⟶ Q := Paths.liftNatTrans (fun j ↦ (d j).i) (fun {j k} e ↦ by
    dsimp only [Q]
    rw [Paths.lift_toPath]
    let := hLift j k
    exact (sq e).fac_left.symm)
  let p : Q ⟶ Y := Paths.liftNatTrans (fun j ↦ (d j).p) (fun {j k} e ↦ by
    dsimp only [Q]
    rw [Paths.lift_toPath]
    let := hLift j k
    exact (sq e).fac_right)
  refine ⟨Q, i, p, ?_, fun j ↦ ?_⟩
  · ext j
    exact (d j).fac
  · change IsCofibrant (d j).Z ∧ IsFibrant (d j).Z ∧
      trivialCofibrations A (d j).i ∧ trivialFibrations A (d j).p
    let := hX j
    let := hY j
    let := hη j
    let : Cofibration (d j).i := ((mem_trivialCofibrations_iff _).1 (d j).hi).1
    let : WeakEquivalence (d j).i := ((mem_trivialCofibrations_iff _).1 (d j).hi).2
    let : Fibration (d j).p := (fibration_iff _).2 (d j).hp
    exact ⟨isCofibrant_of_cofibration (d j).i, isFibrant_of_fibration (d j).p, (d j).hi,
      (d j).hp, (weakEquivalence_iff _).1 (weakEquivalence_of_precomp_of_fac (d j).fac)⟩

namespace OriginalOrdinaryStrictification

/-- Every diagram indexed by the nerve of a free ordinary category has a
strict representative in the same bifibrant nerve under the printed axioms. -/
theorem exists_strict_of_paths {V : Type u} [Quiver.{u} V]
    {A : Type v} [Category.{w} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A]
    (hA : IsSimplicialModelCategory.{u} A)
    (f : (SSet.uliftFunctor.{v,u}).obj (nerve (Paths V)) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (Q : Paths V ⥤ A) (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j)),
      AreHomotopic f (bifibrantDiagramNerve (pointwiseBifibrantDiagram Q hQ)) := by
  let g := cofibrantStrictification hA f
  let r := weakFibrantDiagramReplacement hA g.strict
  obtain ⟨Q, i, p, fac, h⟩ :=
    exists_bifibrantFactorization_paths r.η g.cofibrant r.fibrant r.weakEquivalence
  exact exists_strict_of_compatibleReplacement hA f ⟨Q, i, fun j ↦ (h j).2.1, fun j ↦ (h j).2.2.1⟩

end OriginalOrdinaryStrictification

end HigherToposTheory
