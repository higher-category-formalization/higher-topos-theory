module

public import HigherToposTheory.Chapter1.HomotopyClassUnits
public import Mathlib.CategoryTheory.Category.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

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

-- Use the continuous time change of the pinned Mathlib path associativity proof
-- (Shing Tak Lam, Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic).
-- Point evaluation is used only for equality of the two cylinder maps.
-- The continuous two-parameter homotopy is still constructed globally.
private noncomputable def assocTime : C(I, I) :=
  ⟨fun t ↦ ⟨Path.Homotopy.transAssocReparamAux t,
      Path.Homotopy.transAssocReparamAux_mem_I t⟩,
    Path.Homotopy.continuous_transAssocReparamAux.subtype_mk _⟩

private theorem evalAt_trans (F : Homotopy f g) (G : Homotopy g h) (x : X) :
    (F.trans G).evalAt x = (F.evalAt x).trans (G.evalAt x) := by
  ext t
  simp only [Homotopy.evalAt_apply, Homotopy.trans_apply, Path.trans_apply]

private theorem trans_assoc_reparam (F : Homotopy f g) (G : Homotopy g h)
    (H : Homotopy h k) (t : I) (x : X) :
    ((F.trans G).trans H) (t, x) = (F.trans (G.trans H)) (assocTime t, x) := by
  have e := congrArg (fun p : Path (f x) (k x) ↦ p t)
    (Path.Homotopy.trans_assoc_reparam (F.evalAt x) (G.evalAt x) (H.evalAt x))
  change (((F.evalAt x).trans (G.evalAt x)).trans (H.evalAt x)) t =
    ((F.evalAt x).trans ((G.evalAt x).trans (H.evalAt x))) (assocTime t) at e
  simpa only [← evalAt_trans, Homotopy.evalAt_apply] using e

/-- Concatenation of endpoint-relative homotopy classes is associative. -/
theorem HomotopyClass.concat_assoc (q : HomotopyClass f g) (r : HomotopyClass g h)
    (s : HomotopyClass h k) : (q.concat r).concat s = q.concat (r.concat s) := by
  refine Quotient.inductionOn₃ q r s ?_
  intro F G H
  have hr : EndpointHomotopic ((F.trans G).trans H) (F.trans (G.trans H)) := by
    refine EndpointHomotopic.of_reparam (F.trans (G.trans H)).toContinuousMap
      assocTime (ContinuousMap.id I) ?_ ?_ (trans_assoc_reparam F G H) (fun _ _ ↦ rfl)
    · exact Subtype.ext Path.Homotopy.transAssocReparamAux_zero
    · exact Subtype.ext Path.Homotopy.transAssocReparamAux_one
  exact Quotient.sound hr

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
