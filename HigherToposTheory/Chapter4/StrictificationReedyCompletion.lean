module

public import HigherToposTheory.Chapter4.OrdinaryReedyFibrantReplacement
public import HigherToposTheory.Chapter4.OriginalOrdinaryStrictification
public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Strictification by a fully faithful embedding into a Reedy category

Pointwise left Kan extension extends the actual strict comparison along a
fully faithful embedding. The Reedy factorization restricts to a strict
factorization in the original index and target. The canonical Karoubi
inclusion specializes this to splitting indexing idempotents.
-/

public section

open CategoryTheory CategoryTheory.Idempotents Limits HomotopicalAlgebra MorphismProperty SSet
open HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.OriginalOrdinaryStrictModelComparison HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories

namespace HigherToposTheory

universe u v w

namespace ReedyCategory

/-- Pointwise left Kan extension along a fully faithful functor preserves the
original diagrams upon restriction. Factoring the extended comparison on a
Reedy index therefore supplies a factorization on the original index. -/
theorem exists_pointwiseFactorization_of_fully_faithful {I J : Type u} [SmallCategory I]
    [SmallCategory J] (L : I ⥤ J) [L.Full] [L.Faithful]
    {A : Type v} [Category.{w} A] [ModelCategory A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    {R : ReedyCategory J} (hR : R.HasTrivialEndomorphisms)
    {X Y : I ⥤ A} (f : X ⟶ Y) :
    ∃ (Q : I ⥤ A) (i : X ⟶ Q) (p : Q ⟶ Y),
      i ≫ p = f ∧ ∀ j, trivialCofibrations A (i.app j) ∧ Fibration (p.app j) := by
  let extend : (I ⥤ A) ⥤ (J ⥤ A) := L.lan
  let restrict := (Functor.whiskeringLeft I J A).obj L
  let unit : 𝟭 (I ⥤ A) ⟶ extend ⋙ restrict := L.lanUnit
  have unitIso (F : I ⥤ A) : IsIso (unit.app F) := by
    change IsIso ((L.lanUnit (H := A)).app F)
    infer_instance
  obtain ⟨Q, a, b, fac, h⟩ := exists_pointwiseFactorization hR (extend.map f)
  let i := unit.app X ≫ restrict.map a
  let p := restrict.map b ≫ inv (unit.app Y)
  refine ⟨restrict.obj Q, i, p, ?_, fun j ↦ ?_⟩
  · calc
      i ≫ p = unit.app X ≫ restrict.map (a ≫ b) ≫ inv (unit.app Y) := by
        simp [i, p, Category.assoc]
      _ = f := by
        have hn := unit.naturality f
        change f ≫ unit.app Y = unit.app X ≫ restrict.map (extend.map f) at hn
        rw [fac, ← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · have hj := h (L.obj j)
    change trivialCofibrations A ((unit.app X).app j ≫ a.app (L.obj j)) ∧
      Fibration (b.app (L.obj j) ≫ (inv (unit.app Y)).app j)
    exact ⟨(trivialCofibrations A).comp_mem _ _ ((trivialCofibrations A).of_isIso _) hj.1,
      (fibration_iff _).2 ((fibrations A).comp_mem _ _ ((fibration_iff _).1 hj.2)
        ((fibrations A).of_isIso _))⟩

/-- A Reedy structure on the Karoubi envelope yields strict componentwise
trivial-cofibration and fibration factorizations on the original index. -/
theorem exists_pointwiseFactorization_of_karoubi {I : Type u} [SmallCategory I]
    {A : Type v} [Category.{w} A] [ModelCategory A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    {R : ReedyCategory (Karoubi I)} (hR : R.HasTrivialEndomorphisms)
    {X Y : I ⥤ A} (f : X ⟶ Y) :
    ∃ (Q : I ⥤ A) (i : X ⟶ Q) (p : Q ⟶ Y),
      i ≫ p = f ∧ ∀ j, trivialCofibrations A (i.app j) ∧ Fibration (p.app j) :=
  exists_pointwiseFactorization_of_fully_faithful (toKaroubi I) hR f

end ReedyCategory

namespace OriginalOrdinaryStrictification

/-- An ordinary index that embeds fully faithfully into a Reedy index with
trivial distinguished endomorphisms admits strictification in the original
bifibrant nerve. -/
theorem exists_strict_of_fully_faithful_reedy {I J : Type u} [SmallCategory I]
    [SmallCategory J] (L : I ⥤ J) [L.Full] [L.Faithful]
    {A : Type v} [Category.{w} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    {R : ReedyCategory J} (hR : R.HasTrivialEndomorphisms)
    (hA : IsSimplicialModelCategory.{u} A)
    (f : (SSet.uliftFunctor.{v,u}).obj (nerve I) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (Q : I ⥤ A) (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j)),
      AreHomotopic f (bifibrantDiagramNerve (pointwiseBifibrantDiagram Q hQ)) := by
  let g := cofibrantStrictification hA f
  let r := weakFibrantDiagramReplacement hA g.strict
  obtain ⟨Q, i, p, _, h⟩ := ReedyCategory.exists_pointwiseFactorization_of_fully_faithful L hR r.η
  have hFib (j : I) : IsFibrant (Q.obj j) := by
    let := r.fibrant j
    let := (h j).2
    exact isFibrant_of_fibration (p.app j)
  exact exists_strict_of_compatibleReplacement hA f ⟨Q, i, hFib, fun j ↦ (h j).1⟩

/-- For an ordinary index with a Reedy Karoubi envelope, factor the actual
weighted comparison to its chosen weak fibrant replacement and strictify
in the original bifibrant nerve. -/
theorem exists_strict_of_karoubi_reedy {I : Type u} [SmallCategory I]
    {A : Type v} [Category.{w} A] [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    [HasLimitsOfSize.{u,u} A] [HasColimitsOfSize.{u,u} A]
    {R : ReedyCategory (Karoubi I)} (hR : R.HasTrivialEndomorphisms)
    (hA : IsSimplicialModelCategory.{u} A)
    (f : (SSet.uliftFunctor.{v,u}).obj (nerve I) ⟶ modelBifibrantNerve.{u,v,w} A) :
    ∃ (Q : I ⥤ A) (hQ : ∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j)),
      AreHomotopic f (bifibrantDiagramNerve (pointwiseBifibrantDiagram Q hQ)) :=
  exists_strict_of_fully_faithful_reedy (toKaroubi I) hR hA f

end OriginalOrdinaryStrictification

end HigherToposTheory
