module

public import HigherToposTheory.Chapter2.Bifibrations
public import HigherToposTheory.Chapter2.LocallyCartesianConsequences

/-!
# Strict fibers over a product

The comparison of the iterated and simultaneous fibers in the proof of
[HTT Proposition 2.4.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=159),
April 2017, printed pp. 140–141.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "toPoint" => stdSimplex.isTerminalObj₀.from

private theorem isPullback_insertSecondVertex (S : SSet.{u}) {T : SSet.{u}} (t : T _⦋0⦌) :
    IsPullback (lift (𝟙 S) (SSet.const t)) (toPoint S) (snd S T)
      (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T) := by
  have hProd := IsPullback.of_is_product'
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct S T) stdSimplex.isTerminalObj₀
  refine IsPullback.of_right (h₁₂ := fst S T) (h₂₂ := toPoint T) ?_ ?_ hProd
  · rw [CartesianMonoidalCategory.lift_fst,
      stdSimplex.isTerminalObj₀.hom_ext (SSet.const t ≫ toPoint T) (𝟙 _)]
    exact IsPullback.id_horiz (toPoint S)
  · rw [CartesianMonoidalCategory.lift_snd, SSet.comp_const]

/-- The second vertex fiber of a map to a product is the base change along the insertion
of that vertex, with its projection to the first factor. -/
theorem isPullback_bifibrationFiberProj {X S T : SSet.{u}} (p : X ⟶ S ⊗ T) (t : T _⦋0⦌) :
    IsPullback (pullback.fst (p ≫ snd S T) (SSet.const t)) (bifibrationFiberProj p t)
      p (lift (𝟙 S) (SSet.const t)) := by
  have h := IsPullback.of_hasPullback (p ≫ snd S T) (SSet.const t : (Δ[0] : SSet.{u}) ⟶ T)
  have hPoint : bifibrationFiberProj p t ≫ toPoint S =
      pullback.snd (p ≫ snd S T) (SSet.const t) := stdSimplex.isTerminalObj₀.hom_ext _ _
  apply IsPullback.of_bot (by rw [hPoint]; exact h) _ (isPullback_insertSecondVertex S t)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd, h.w, SSet.comp_const,
      SSet.comp_const]

/-- Taking the strict fiber over `t` and then over `s` gives the simultaneous strict fiber
over `(s,t)`, with the original projection into `X`. -/
theorem isPullback_bifibrationIteratedFiber {X S T : SSet.{u}}
    (p : X ⟶ S ⊗ T) (s : S _⦋0⦌) (t : T _⦋0⦌) :
    IsPullback
      (pullback.fst (bifibrationFiberProj p t) (SSet.const s) ≫ pullback.fst (p ≫ snd S T) (SSet.const t))
      (pullback.snd (bifibrationFiberProj p t) (SSet.const s)) p
      (lift (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) (SSet.const t)) := by
  have h := (IsPullback.of_hasPullback (bifibrationFiberProj p t) (SSet.const s :
    (Δ[0] : SSet.{u}) ⟶ S)).paste_horiz (isPullback_bifibrationFiberProj p t)
  have hVertex : (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S) ≫ lift (𝟙 S) (SSet.const t) =
      lift (SSet.const s) (SSet.const t) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  rwa [hVertex] at h

/-- The actual map between second vertex fibers induced by a map over `S ⊗ T`. -/
noncomputable abbrev bifibrationFiberMap {X Y S T : SSet.{u}} (r : X ⟶ Y) (q : Y ⟶ S ⊗ T)
    (t : T _⦋0⦌) : bifibrationFiber (r ≫ q) t ⟶ bifibrationFiber q t :=
  baseChangeMap (Category.assoc r q (snd S T)).symm (SSet.const t)

@[reassoc]
theorem bifibrationFiberMap_proj {X Y S T : SSet.{u}} (r : X ⟶ Y) (q : Y ⟶ S ⊗ T)
    (t : T _⦋0⦌) : bifibrationFiberMap r q t ≫ bifibrationFiberProj q t =
      bifibrationFiberProj (r ≫ q) t := by
  change bifibrationFiberMap r q t ≫ pullback.fst _ _ ≫ q ≫ fst _ _ = _
  rw [baseChangeMap_fst_assoc]
  simp only [bifibrationFiberProj, Category.assoc]

/-- The comparison between iterated and simultaneous strict fibers commutes with
the literal maps on fibers induced by a map over the product. -/
theorem bifibrationIteratedFiberIso_naturality {X Y S T : SSet.{u}}
    (r : X ⟶ Y) (q : Y ⟶ S ⊗ T) (s : S _⦋0⦌) (t : T _⦋0⦌) :
    baseChangeMap (bifibrationFiberMap_proj r q t) (SSet.const s) ≫
        (isPullback_bifibrationIteratedFiber q s t).isoPullback.hom =
      (isPullback_bifibrationIteratedFiber (r ≫ q) s t).isoPullback.hom ≫
        baseChangeMap (r := r) (q := q) (p := r ≫ q) rfl (lift (SSet.const s) (SSet.const t)) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, IsPullback.isoPullback_hom_fst, baseChangeMap_fst,
      baseChangeMap_fst_assoc, IsPullback.isoPullback_hom_fst_assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end HigherToposTheory
