module

public import HigherToposTheory.Chapter4.SimplicialAbelianComponents
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.MooreComplex

/-!
# The boundary subgroup in the original normalized Moore complex

The degree-one differential of Mathlib's normalized Moore complex gives
exactly the boundary subgroup used by the component comparison for simplicial
abelian groups. We use the canonical degree-zero subobject arrow to identify
its image in the original group of vertices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

namespace HigherToposTheory.SimplicialAbelianComponents

universe u

variable (A : SimplicialObject AddCommGrpCat.{u})

private lemma mooreOne :
    NormalizedMooreComplex.objX A 1 = kernelSubobject (A.δ (1 : Fin 2)) := by
  have hu : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    simp [Subsingleton.elim i (0 : Fin 1)]
  rw [NormalizedMooreComplex.objX_add_one, hu, Finset.inf_singleton]
  rfl

private lemma kernelSubobject_range {G H : AddCommGrpCat.{u}} (f : G ⟶ H) :
    (kernelSubobject f).arrow.hom.range = f.hom.ker := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (kernelSubobject_arrow_comp f) x
  · intro hz
    let iso := kernelSubobjectIso f ≪≫ AddCommGrpCat.kernelIsoKer f
    let x := iso.inv (⟨z, hz⟩ : f.hom.ker)
    refine ⟨x, ?_⟩
    have h : iso.inv ≫ (kernelSubobject f).arrow = AddCommGrpCat.ofHom f.hom.ker.subtype := by
      simp [iso]
    exact ConcreteCategory.congr_hom h (⟨z, hz⟩ : f.hom.ker)

private lemma mooreOne_range :
    (NormalizedMooreComplex.objX A 1).arrow.hom.range = (face A 1).ker := by
  rw [mooreOne, kernelSubobject_range]

/-- The range of the original normalized Moore differential into degree zero,
under the canonical degree-zero subobject arrow, is the subgroup of boundaries
in the original vertex group. -/
theorem mooreBoundary_range_eq_boundarySubgroup :
    (((normalizedMooreComplex AddCommGrpCat).obj A).d 1 0 ≫
      (NormalizedMooreComplex.objX A 0).arrow).hom.range = boundarySubgroup A := by
  have eq : NormalizedMooreComplex.objD A 0 ≫ (NormalizedMooreComplex.objX A 0).arrow =
      (NormalizedMooreComplex.objX A 1).arrow ≫ A.δ (0 : Fin 2) := by
    simp [NormalizedMooreComplex.objD]
  have heq : ((normalizedMooreComplex AddCommGrpCat).obj A).d 1 0 ≫
      (NormalizedMooreComplex.objX A 0).arrow =
      (NormalizedMooreComplex.objX A 1).arrow ≫ A.δ (0 : Fin 2) := by
    exact congrArg (fun f : ((normalizedMooreComplex AddCommGrpCat).obj A).X 1 ⟶
        ((normalizedMooreComplex AddCommGrpCat).obj A).X 0 =>
      f ≫ (NormalizedMooreComplex.objX A 0).arrow) (normalizedMooreComplex_objD A 0) |>.trans eq
  calc
    _ = ((NormalizedMooreComplex.objX A 1).arrow ≫ A.δ (0 : Fin 2)).hom.range :=
      congrArg (fun f => f.hom.range) heq
    _ = _ := by
      rw [AddCommGrpCat.hom_comp, AddMonoidHom.range_comp, mooreOne_range]
      rfl

/-- The component criterion expressed directly in terms of the original
normalized Moore differential. -/
theorem components_iff_mooreBoundary (x y : vertexGroup A) :
    SSet.π₀.mk (X := underlyingSSet A) x = SSet.π₀.mk y ↔
      y - x ∈ (((normalizedMooreComplex AddCommGrpCat).obj A).d 1 0 ≫
        (NormalizedMooreComplex.objX A 0).arrow).hom.range := by
  rw [mooreBoundary_range_eq_boundarySubgroup, components_iff]

end HigherToposTheory.SimplicialAbelianComponents
