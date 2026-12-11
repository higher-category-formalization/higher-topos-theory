module

public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase

import HigherToposTheory.Chapter1.KanComplexes
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Strict vertex fibers of undercategories

The strict fibers in HTT Lemma 2.4.5.1 (April 9, 2017, printed pp. 134–135,
PDF pp. 152–153) are pullbacks of the actual undercategory projections.
They are Kan complexes. In a fixed ambient quasicategory, restriction
along a monomorphic diagram map induces a Kan fibration, and restriction
from a standard simplex to its final vertex induces a trivial Kan
fibration. Diagram and ambient change preserve the two prescribed
pullback legs.

The endpoint proof uses Keima Akasaka's pinned
[right-anodyne pointed contraction theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/FinalVertexRightAnodyne.lean).
The homotopy-equivalence conclusion for fully faithful maps is a
separate stage.
-/

public section

open CategoryTheory Limits SSet HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The strict fiber of the undercategory projection over a fixed vertex. -/
abbrev simplicialUndercategoryFiber {K C : SSet.{u}} (p : K ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) : SSet.{u} :=
  pullback (simplicialUndercategoryProjection p) x

/-- Diagram and ambient change induce a map of actual strict fibers over the prescribed image vertex. -/
def simplicialUndercategoryFiberChange {A K C D : SSet.{u}} (p : K ⟶ C) {r : A ⟶ D}
    (k : A ⟶ K) (q : C ⟶ D) (h : k ≫ p ≫ q = r)
    (x : Δ[0] ⟶ C) {y : Δ[0] ⟶ D} (hy : x ≫ q = y) :
    simplicialUndercategoryFiber p x ⟶ simplicialUndercategoryFiber r y :=
  pullback.lift
    (pullback.fst (simplicialUndercategoryProjection p) x ≫ simplicialUndercategoryChange p k q h)
    (pullback.snd (simplicialUndercategoryProjection p) x)
    (by rw [Category.assoc, simplicialUndercategoryChange_projection, ← Category.assoc,
      pullback.condition, Category.assoc, hy])

/-- On the slice leg, strict-fiber change is the actual undercategory change. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryFiberChange_fst {A K C D : SSet.{u}}
    (p : K ⟶ C) {r : A ⟶ D} (k : A ⟶ K) (q : C ⟶ D) (h : k ≫ p ≫ q = r)
    (x : Δ[0] ⟶ C) {y : Δ[0] ⟶ D} (hy : x ≫ q = y) :
    simplicialUndercategoryFiberChange p k q h x hy ≫ pullback.fst (simplicialUndercategoryProjection r) y =
      pullback.fst (simplicialUndercategoryProjection p) x ≫ simplicialUndercategoryChange p k q h :=
  pullback.lift_fst _ _ _

/-- Strict-fiber change fixes the parameter point. -/
@[reassoc (attr := simp)]
theorem simplicialUndercategoryFiberChange_snd {A K C D : SSet.{u}}
    (p : K ⟶ C) {r : A ⟶ D} (k : A ⟶ K) (q : C ⟶ D) (h : k ≫ p ≫ q = r)
    (x : Δ[0] ⟶ C) {y : Δ[0] ⟶ D} (hy : x ≫ q = y) :
    simplicialUndercategoryFiberChange p k q h x hy ≫ pullback.snd (simplicialUndercategoryProjection r) y =
      pullback.snd (simplicialUndercategoryProjection p) x :=
  pullback.lift_snd _ _ _

/-- Every strict vertex fiber of an undercategory in a quasicategory is Kan. -/
theorem kanComplex_simplicialUndercategoryFiber {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) : (simplicialUndercategoryFiber p x).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex :=
    (kanComplex_iff_hornFilling _).2
      (fun _ _ f => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  let π := simplicialUndercategoryProjection p
  have hp : IsLeftFibration (pullback.snd π x) := by
    intro n i hi
    let j := (horn (n + 1) i).ι
    let : HasLiftingProperty j π := isLeftFibration_simplicialUndercategoryProjection p n i hi
    exact (IsPullback.of_hasPullback π x).hasLiftingProperty j
  let : Fibration (pullback.snd π x) := fibration_of_isLeftFibration_of_kanComplex _ hp
  exact isFibrant_of_fibration (pullback.snd π x)

/-- Restriction of strict fibers with fixed ambient simplicial set and fixed vertex. -/
abbrev simplicialUndercategoryFiberRestrict {A K C : SSet.{u}} (p : K ⟶ C)
    (k : A ⟶ K) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialUndercategoryFiber p x ⟶ simplicialUndercategoryFiber (k ≫ p) x :=
  simplicialUndercategoryFiberChange p k (𝟙 C) (by simp) x (Category.comp_id x)

/-- The same-ambient restriction of strict fibers is a base change of the
actual undercategory restriction. -/
theorem isPullback_simplicialUndercategoryFiberRestrict
    {A K C : SSet.{u}} (p : K ⟶ C) (k : A ⟶ K) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    IsPullback (simplicialUndercategoryFiberRestrict p k x)
      (pullback.fst (simplicialUndercategoryProjection p) x)
      (pullback.fst (simplicialUndercategoryProjection (k ≫ p)) x)
      (simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp)) := by
  let res := simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp)
  have outer : IsPullback
      (simplicialUndercategoryFiberRestrict p k x ≫ pullback.snd (simplicialUndercategoryProjection (k ≫ p)) x)
      (pullback.fst (simplicialUndercategoryProjection p) x)
      x (res ≫ simplicialUndercategoryProjection (k ≫ p)) := by
    change IsPullback
      (simplicialUndercategoryFiberChange p k (𝟙 C) (by simp) x (Category.comp_id x) ≫
        pullback.snd (simplicialUndercategoryProjection (k ≫ p)) x)
      _ _ (simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp) ≫
        simplicialUndercategoryProjection (k ≫ p))
    rw [simplicialUndercategoryFiberChange_snd, simplicialUndercategoryChange_projection]
    simpa only [Category.comp_id] using (IsPullback.of_hasPullback (simplicialUndercategoryProjection p) x).flip
  have hfst := simplicialUndercategoryFiberChange_fst p (r := k ≫ p) k (𝟙 C) (by simp) x (Category.comp_id x)
  exact outer.of_right hfst (IsPullback.of_hasPullback (simplicialUndercategoryProjection (k ≫ p)) x).flip

/-- Restriction of the strict vertex fibers along a monomorphic diagram map
in one quasicategory is a Kan fibration. -/
theorem fibration_simplicialUndercategoryFiberRestrict
    {A K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (k : A ⟶ K) [Mono k]
    (x : (Δ[0] : SSet.{u}) ⟶ C) : Fibration (simplicialUndercategoryFiberRestrict p k x) := by
  let : (simplicialUndercategoryFiber (k ≫ p) x).KanComplex :=
    kanComplex_simplicialUndercategoryFiber (k ≫ p) x
  apply fibration_of_isLeftFibration_of_kanComplex
  intro n i hi
  let j := (horn (n + 1) i).ι
  let : HasLiftingProperty j (simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp)) :=
    isLeftFibration_simplicialUndercategoryRestrict k p n i hi
  exact (isPullback_simplicialUndercategoryFiberRestrict p k x).flip.hasLiftingProperty j

/-- A right-anodyne restriction of diagram shapes induces a trivial Kan
fibration on the strict fibers in the same quasicategory. -/
theorem trivialKanFibrations_simplicialUndercategoryFiberRestrict
    {A K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) (k : A ⟶ K) (hk : IsRightAnodyne k)
    (x : (Δ[0] : SSet.{u}) ⟶ C) : trivialKanFibrations (simplicialUndercategoryFiberRestrict p k x) := by
  let res := simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp)
  apply (trivialKanFibrations_iff _).2
  intro n
  let j := (boundary n).ι
  let : HasLiftingProperty j res :=
    (trivialKanFibrations_iff _).1 (trivialKanFibrations_simplicialUndercategoryRestrict k hk p) n
  exact (isPullback_simplicialUndercategoryFiberRestrict p k x).flip.hasLiftingProperty j

private def collapseToFinalOrdinal (n : ℕ) : Fin (n + 1) × Fin 2 →o Fin (n + 1) where
  toFun x := if x.2 = 1 then Fin.last n else x.1
  monotone' a b hab := by
    by_cases hb : b.2 = 1
    · simp only [ite_eq_left hb]
      exact Fin.le_last _
    · have ha : a.2 ≠ 1 := by
        intro ha
        have he : a.2 = b.2 := le_antisymm hab.2 (ha ▸ Fin.le_last _)
        exact hb (he.symm.trans ha)
      simpa only [ite_eq_right ha, ite_eq_right hb] using hab.1

private def collapseToFinalVertex (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app d := ↾fun x =>
    stdSimplex.objMk ((collapseToFinalOrdinal n).comp (prodStdSimplex.objEquiv (n := d.unop.len) x))
  naturality := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    ext x j
    rfl

/-- The actual final vertex inclusion into every standard simplex is right anodyne. -/
theorem isRightAnodyne_const_stdSimplex_last (n : ℕ) :
    IsRightAnodyne (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) := by
  apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
  apply LeanFormalizations.Quasicategories.rightAnodyneExtensions_of_pointedContraction
  refine ⟨collapseToFinalVertex n, ?_, ?_, ?_⟩
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    change (if (0 : Fin 2) = 1 then Fin.last n else z i) = z i
    simp
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    change (if (1 : Fin 2) = 1 then Fin.last n else z i) = Fin.last n
    simp
  · let v := stdSimplex.obj₀Equiv.{u}.symm (Fin.last n)
    let A := SSet.Subcomplex.ofSimplex v
    let w : (A : SSet.{u}) _⦋0⦌ := ⟨v, SSet.Subcomplex.mem_ofSimplex_obj v⟩
    change (A.ι ▷ (Δ[1] : SSet.{u})) ≫ collapseToFinalVertex n =
      fst (A : SSet.{u}) Δ[1] ≫ SSet.const w ≫ A.ι
    rw [← Category.assoc, SSet.comp_const, SSet.const_comp]
    change (A.ι ▷ (Δ[1] : SSet.{u})) ≫ collapseToFinalVertex n = SSet.const v
    apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    have hz : z.1.val i = Fin.last n := by
      obtain ⟨b, hb⟩ := (stdSimplex.mem_ofSimplex_obj_iff v z.1.val).1 z.1.property
      rw [SSet.yonedaEquiv_symm_zero] at hb
      exact congrArg (fun c : (Δ[n] : SSet.{u}) _⦋m⦌ => c i) hb
    change (if z.2 i = 1 then Fin.last n else z.1.val i) = Fin.last n
    simp [hz]

/-- Restriction from a standard simplex to its final vertex gives a trivial
Kan fibration of strict undercategory fibers, as used in HTT Lemma 2.4.5.1. -/
theorem trivialKanFibrations_simplicialUndercategoryFiberRestrict_finalVertex
    {C : SSet.{u}} [C.Quasicategory] {n : ℕ} (p : (Δ[n] : SSet.{u}) ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryFiberRestrict p
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) x) :=
  trivialKanFibrations_simplicialUndercategoryFiberRestrict p _
    (isRightAnodyne_const_stdSimplex_last n) x

end

end HigherToposTheory
