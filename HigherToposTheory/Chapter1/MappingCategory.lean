module

public import HigherToposTheory.Chapter1.HomotopyClassUnits
public import Mathlib.CategoryTheory.Category.Basic

/-!
# The mapping category of topological spaces

HTT Example 1.1.1.2 takes continuous maps as objects and endpoint-relative
homotopy classes of homotopies as morphisms. The two iterated concatenations of
three homotopies agree after moving their breakpoints by a continuous time change.
-/

@[expose] public section

open CategoryTheory ContinuousMap
open scoped unitInterval

universe u v

namespace HigherToposTheory

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g h k : C(X, Y)}

local notation "clamp" => Set.projIcc (0 : ℝ) 1 zero_le_one

-- The breakpoints 1/2 and 3/4 for right association move to 1/4 and 1/2.
private noncomputable def assocTime : C(I, I) :=
  ⟨fun t ↦ clamp (max ((t : ℝ) / 2) (max (t - 1 / 4) (2 * t - 1))),
    (show Continuous clamp from continuous_projIcc).comp (by fun_prop)⟩

private theorem assocTime_start (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    (assocTime t : ℝ) = (t : ℝ) / 2 := by
  change (clamp _ : ℝ) = _
  have hm : max ((t : ℝ) - 1 / 4) (2 * t - 1) ≤ (t : ℝ) / 2 :=
    max_le (by linarith) (by linarith)
  rw [max_eq_left hm, Set.projIcc_of_mem zero_le_one
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]

private theorem assocTime_middle (t : I) (ht : 1 / 2 < (t : ℝ)) (ht' : (t : ℝ) ≤ 3 / 4) :
    (assocTime t : ℝ) = (t : ℝ) - 1 / 4 := by
  change (clamp _ : ℝ) = _
  rw [max_eq_left (show 2 * (t : ℝ) - 1 ≤ t - 1 / 4 by linarith),
    max_eq_right (show (t : ℝ) / 2 ≤ t - 1 / 4 by linarith),
    Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

private theorem assocTime_end (t : I) (ht : 3 / 4 < (t : ℝ)) :
    (assocTime t : ℝ) = 2 * (t : ℝ) - 1 := by
  change (clamp _ : ℝ) = _
  rw [max_eq_right (show (t : ℝ) - 1 / 4 ≤ 2 * t - 1 by linarith),
    max_eq_right (show (t : ℝ) / 2 ≤ 2 * t - 1 by linarith),
    Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith [t.2.2]⟩]

private def firstHalf (t : I) (ht : (t : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩

private def secondHalf (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩

private theorem trans_assoc_reparam (F : Homotopy f g) (G : Homotopy g h)
    (H : Homotopy h k) (t : I) (x : X) :
    (F.trans (G.trans H)) (t, x) = ((F.trans G).trans H) (assocTime t, x) := by
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hr := assocTime_start t ht
    have hR : (assocTime t : ℝ) ≤ 1 / 2 := by rw [hr]; linarith
    rw [Homotopy.trans_apply F (G.trans H), dite_eq_left ht,
      Homotopy.trans_apply (F.trans G) H, dite_eq_left hR]
    change F (firstHalf t ht, x) = (F.trans G) (firstHalf (assocTime t) hR, x)
    have htime : firstHalf (assocTime t) hR = t := by
      apply Subtype.ext
      change 2 * (assocTime t : ℝ) = t
      rw [hr]
      ring
    rw [htime, Homotopy.trans_apply F G, dite_eq_left ht]
    rfl
  · have ht' := not_le.1 ht
    by_cases hu : (t : ℝ) ≤ 3 / 4
    · have hr := assocTime_middle t ht' hu
      have hR : (assocTime t : ℝ) ≤ 1 / 2 := by rw [hr]; linarith
      let s := firstHalf (assocTime t) hR
      let r := secondHalf t ht
      have hs : ¬ (s : ℝ) ≤ 1 / 2 := by
        change ¬ 2 * (assocTime t : ℝ) ≤ 1 / 2
        rw [hr]
        linarith
      have hrv : (r : ℝ) ≤ 1 / 2 := by
        change 2 * (t : ℝ) - 1 ≤ 1 / 2
        linarith
      rw [Homotopy.trans_apply F (G.trans H), dite_eq_right ht,
        Homotopy.trans_apply (F.trans G) H, dite_eq_left hR]
      change (G.trans H) (r, x) = (F.trans G) (s, x)
      rw [Homotopy.trans_apply G H, dite_eq_left hrv,
        Homotopy.trans_apply F G, dite_eq_right hs]
      change G (firstHalf r hrv, x) = G (secondHalf s hs, x)
      apply congrArg (fun v : I ↦ G (v, x))
      apply Subtype.ext
      change 2 * (2 * (t : ℝ) - 1) = 2 * (2 * (assocTime t : ℝ)) - 1
      rw [hr]
      ring
    · have hu' := not_le.1 hu
      have hr := assocTime_end t hu'
      have hR : ¬ (assocTime t : ℝ) ≤ 1 / 2 := by rw [hr]; linarith
      let r := secondHalf t ht
      have hrv : ¬ (r : ℝ) ≤ 1 / 2 := by
        change ¬ 2 * (t : ℝ) - 1 ≤ 1 / 2
        linarith
      rw [Homotopy.trans_apply F (G.trans H), dite_eq_right ht,
        Homotopy.trans_apply (F.trans G) H, dite_eq_right hR]
      change (G.trans H) (r, x) = H (secondHalf (assocTime t) hR, x)
      rw [Homotopy.trans_apply G H, dite_eq_right hrv]
      change H (secondHalf r hrv, x) = H (secondHalf (assocTime t) hR, x)
      apply congrArg (fun v : I ↦ H (v, x))
      apply Subtype.ext
      change 2 * (2 * (t : ℝ) - 1) - 1 = 2 * (assocTime t : ℝ) - 1
      rw [hr]

/-- Concatenation of endpoint-relative homotopy classes is associative. -/
theorem HomotopyClass.concat_assoc (q : HomotopyClass f g) (r : HomotopyClass g h)
    (s : HomotopyClass h k) : (q.concat r).concat s = q.concat (r.concat s) := by
  refine Quotient.inductionOn₃ q r s ?_
  intro F G H
  have hr : EndpointHomotopic (F.trans (G.trans H)) ((F.trans G).trans H) := by
    refine EndpointHomotopic.of_reparam ((F.trans G).trans H).toContinuousMap
      assocTime (ContinuousMap.id I) ?_ ?_ (trans_assoc_reparam F G H) (fun _ _ ↦ rfl)
    · apply Subtype.ext
      simpa using assocTime_start 0 (by norm_num)
    · apply Subtype.ext
      change (assocTime 1 : ℝ) = 1
      rw [assocTime_end 1 (by norm_num)]
      norm_num
  exact (Quotient.sound hr).symm

/-- The category in HTT Example 1.1.1.2 has the continuous maps from `X` to `Y`
as objects. -/
def MappingCategory (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :=
  C(X, Y)

noncomputable instance instCategoryMappingCategory : Category (MappingCategory X Y) where
  Hom f g := HomotopyClass f g
  id f := HomotopyClass.refl f
  comp F G := F.concat G
  id_comp := HomotopyClass.refl_concat
  comp_id := HomotopyClass.concat_refl
  assoc := HomotopyClass.concat_assoc

/-- Objects of the mapping category are precisely the continuous maps. -/
def mappingCategoryObjEquiv : C(X, Y) ≃ MappingCategory X Y :=
  Equiv.refl _

/-- Morphisms in the mapping category are precisely the fixed-endpoint homotopy classes. -/
def mappingCategoryHomEquiv (f g : C(X, Y)) :
    (mappingCategoryObjEquiv f ⟶ mappingCategoryObjEquiv g) ≃ HomotopyClass f g :=
  Equiv.refl _

private def zeroMap : C(PUnit, ℝ) := ContinuousMap.const _ 0
private def oneMap : C(PUnit, ℝ) := ContinuousMap.const _ 1

example : zeroMap ≠ oneMap ∧
    Nonempty (mappingCategoryObjEquiv zeroMap ⟶ mappingCategoryObjEquiv oneMap) := by
  refine ⟨?_, ⟨(mappingCategoryHomEquiv _ _).symm (Quotient.mk _ ?_)⟩⟩
  · intro h
    have he := ContinuousMap.congr_fun h PUnit.unit
    norm_num [zeroMap, oneMap] at he
  · exact { toFun := fun p ↦ p.1, map_zero_left := fun _ ↦ rfl, map_one_left := fun _ ↦ rfl }

end HigherToposTheory
