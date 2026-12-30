module

public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# `Pr^L` and `Pr^R` with the literal definitions of accessibility

The objects of `Pr^L` and `Pr^R` are the presentable ∞-categories, the morphisms of `Pr^L` are the
functors that preserve small colimits, and the morphisms of `Pr^R` are the accessible functors that
preserve small limits: [HTT Definition
5.5.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484) (April 9, 2017, printed p. 466).

The subcomplexes `prL` and `prR` of `Chapter5/PresentableSubcategories` use
`IsPresentableQuasicategory`, where accessibility has the form of HTT Proposition 5.4.2.2 (3), and
`IsAccessibleFunctor`, which says that the functor is `κ`-continuous for some small regular cardinal
`κ` and does not mention that its source is accessible. Here the simplices of `prL` and `prR` are
described with the printed definitions:

* An ∞-category is accessible if it is equivalent to `Ind_κ(C₀)` for a small ∞-category `C₀` and a
  small regular cardinal `κ` (`IsIndAccessible`, [HTT Definition
  5.4.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441)).
* It is presentable if it is accessible and admits small colimits ([HTT Definition
  5.5.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=474)).
* A functor is accessible if its source is accessible and it is `κ`-continuous for some small
  regular cardinal `κ` (`AccessibleFunctorsDefinition.IsAccessibleFunctor`, [HTT Definition
  5.4.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=443)).

## Main statements

* `mem_prL_obj_zero_iff_isIndAccessible`, `mem_prR_obj_zero_iff_isIndAccessible`: the objects.
* `mem_prL_edgeEquiv_symm_iff_isIndAccessible`, `mem_prR_edgeEquiv_symm_iff_isIndAccessible`: the
  functors `C ⟶ D` that are morphisms of `Pr^L` and `Pr^R`.
* `mem_prL_obj_one_iff_isIndAccessible`, `mem_prR_obj_one_iff_isIndAccessible`: the same for the
  functor of an arbitrary edge of `largeCatInfinity`.
* `mem_prL_obj_iff_isIndAccessible`, `mem_prR_obj_iff_isIndAccessible`: a simplex of any dimension
  is in `Pr^L` or `Pr^R` if and only if all its vertices and edges are.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- **HTT Definition 5.4.2.5.** A functor is accessible if and only if its source is accessible in
the sense of HTT Definition 5.4.2.1 and it is `κ`-continuous for some small regular cardinal `κ`,
which is the condition `IsAccessibleFunctor` of `Chapter5/PresentableSubcategories`. -/
theorem AccessibleFunctorsDefinition.isAccessibleFunctor_iff_isIndAccessible
    {C D : SSet.{u + 1}} [C.Quasicategory] (F : C ⟶ D) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ↔
      IsIndAccessible.{u} C ∧ HigherToposTheory.IsAccessibleFunctor.{u, u + 1} F :=
  and_congr_left' AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible

/-- For a functor with presentable source, the literal HTT Definition 5.4.2.5 agrees with
`IsAccessibleFunctor`. -/
theorem IsPresentableQuasicategory.isAccessibleFunctor_iff_literal
    {C D : SSet.{u + 1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (F : C ⟶ D) :
    IsAccessibleFunctor.{u, u + 1} F ↔
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F :=
  ((AccessibleFunctorsDefinition.isAccessibleFunctor_iff_isIndAccessible F).trans
    (and_iff_right (isPresentableQuasicategory_iff_isIndAccessible.1 hC).1)).symm

/-- The printed definition of presentability for an object of `largeCatInfinity`. -/
private theorem isPresentable_iff (C : SmallQuasicategory.{u + 1}) :
    IsPresentableQuasicategory.{u, u + 1} C.1 ↔
      IsIndAccessible.{u} C.1 ∧ AdmitsSmallColimits.{u, u + 1} C.1 :=
  let := C.2
  isPresentableQuasicategory_iff_isIndAccessible

private theorem isAccessibleFunctor_iff {C D : SmallQuasicategory.{u + 1}} (G : C.1 ⟶ D.1)
    (hC : IsPresentableQuasicategory.{u, u + 1} C.1) :
    IsAccessibleFunctor.{u, u + 1} G ↔
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} G :=
  let := C.2
  hC.isAccessibleFunctor_iff_literal G

/-! ### Objects -/

/-- **HTT Definition 5.5.3.1 (1) for `Pr^L`.** The objects of `Pr^L` are the ∞-categories that are
accessible in the sense of HTT Definition 5.4.2.1 and admit small colimits. -/
theorem mem_prL_obj_zero_iff_isIndAccessible (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ prL.{u}.obj (op ⦋0⦌) ↔
      IsIndAccessible.{u} (catInfinity.vertexEquiv x).1 ∧
        AdmitsSmallColimits.{u, u + 1} (catInfinity.vertexEquiv x).1 :=
  (mem_prL_obj_zero_iff x).trans (isPresentable_iff _)

/-- **HTT Definition 5.5.3.1 (1) for `Pr^R`.** The objects of `Pr^R` are the ∞-categories that are
accessible in the sense of HTT Definition 5.4.2.1 and admit small colimits. -/
theorem mem_prR_obj_zero_iff_isIndAccessible (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ prR.{u}.obj (op ⦋0⦌) ↔
      IsIndAccessible.{u} (catInfinity.vertexEquiv x).1 ∧
        AdmitsSmallColimits.{u, u + 1} (catInfinity.vertexEquiv x).1 :=
  (mem_prR_obj_zero_iff x).trans (isPresentable_iff _)

/-! ### Morphisms -/

/-- **HTT Definition 5.5.3.1 (2).** A functor `F : C ⟶ D` is a morphism of `Pr^L` if and only if `C`
and `D` are presentable, that is, accessible in the sense of HTT Definition 5.4.2.1 with small
colimits, and `F` preserves small colimits. -/
theorem mem_prL_edgeEquiv_symm_iff_isIndAccessible {C D : SmallQuasicategory.{u + 1}}
    (F : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈ prL.{u}.obj (op ⦋1⦌) ↔
      (IsIndAccessible.{u} C.1 ∧ AdmitsSmallColimits.{u, u + 1} C.1) ∧
      (IsIndAccessible.{u} D.1 ∧ AdmitsSmallColimits.{u, u + 1} D.1) ∧
      PreservesSmallColimits.{u, u + 1} F := by
  rw [mem_prL_edgeEquiv_symm_iff, isPresentable_iff, isPresentable_iff]

/-- **HTT Definition 5.5.3.1 (3).** A functor `G : C ⟶ D` is a morphism of `Pr^R` if and only if `C`
and `D` are presentable, that is, accessible in the sense of HTT Definition 5.4.2.1 with small
colimits, and `G` is accessible in the sense of HTT Definition 5.4.2.5 and preserves small
limits. -/
theorem mem_prR_edgeEquiv_symm_iff_isIndAccessible {C D : SmallQuasicategory.{u + 1}}
    (G : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm G).val ∈ prR.{u}.obj (op ⦋1⦌) ↔
      (IsIndAccessible.{u} C.1 ∧ AdmitsSmallColimits.{u, u + 1} C.1) ∧
      (IsIndAccessible.{u} D.1 ∧ AdmitsSmallColimits.{u, u + 1} D.1) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} G ∧
      PreservesSmallLimits.{u, u + 1} G := by
  rw [mem_prR_edgeEquiv_symm_iff, ← isPresentable_iff, ← isPresentable_iff]
  exact and_congr_right fun hC ↦ and_congr_right fun _ ↦
    and_congr_left' (isAccessibleFunctor_iff G hC)

/-- **HTT Definition 5.5.3.1 (2) for an arbitrary edge.** An edge of `largeCatInfinity` is in `Pr^L`
if and only if its endpoints are presentable in the printed sense and its functor preserves small
colimits. -/
theorem mem_prL_obj_one_iff_isIndAccessible (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    SSet.yonedaEquiv e ∈ prL.{u}.obj (op ⦋1⦌) ↔
      (IsIndAccessible.{u} (catInfinityEdgeSource e).1 ∧
        AdmitsSmallColimits.{u, u + 1} (catInfinityEdgeSource e).1) ∧
      (IsIndAccessible.{u} (catInfinityEdgeTarget e).1 ∧
        AdmitsSmallColimits.{u, u + 1} (catInfinityEdgeTarget e).1) ∧
      PreservesSmallColimits.{u, u + 1} (catInfinityEdgeFunctor e) := by
  rw [mem_prL_obj_one_iff, isPresentable_iff, isPresentable_iff]

/-- **HTT Definition 5.5.3.1 (3) for an arbitrary edge.** An edge of `largeCatInfinity` is in `Pr^R`
if and only if its endpoints are presentable in the printed sense and its functor is accessible in
the sense of HTT Definition 5.4.2.5 and preserves small limits. -/
theorem mem_prR_obj_one_iff_isIndAccessible (e : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}) :
    SSet.yonedaEquiv e ∈ prR.{u}.obj (op ⦋1⦌) ↔
      (IsIndAccessible.{u} (catInfinityEdgeSource e).1 ∧
        AdmitsSmallColimits.{u, u + 1} (catInfinityEdgeSource e).1) ∧
      (IsIndAccessible.{u} (catInfinityEdgeTarget e).1 ∧
        AdmitsSmallColimits.{u, u + 1} (catInfinityEdgeTarget e).1) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (catInfinityEdgeFunctor e) ∧
      PreservesSmallLimits.{u, u + 1} (catInfinityEdgeFunctor e) := by
  rw [mem_prR_obj_one_iff, ← isPresentable_iff, ← isPresentable_iff]
  exact and_congr_right fun hC ↦ and_congr_right fun _ ↦
    and_congr_left' (isAccessibleFunctor_iff _ hC)

/-! ### Simplices of any dimension -/

/-- A simplex of `largeCatInfinity` is in `Pr^L` if and only if its vertices are presentable in the
printed sense and the functors of its edges preserve small colimits. -/
theorem mem_prL_obj_iff_isIndAccessible {n : SimplexCategoryᵒᵖ} (σ : largeCatInfinity.{u}.obj n) :
    σ ∈ prL.{u}.obj n ↔
      (∀ i : ⦋0⦌ ⟶ n.unop,
        IsIndAccessible.{u}
            (catInfinityVertex (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)).1 ∧
          AdmitsSmallColimits.{u, u + 1}
            (catInfinityVertex (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)).1) ∧
      ∀ θ : ⦋1⦌ ⟶ n.unop, PreservesSmallColimits.{u, u + 1}
        (catInfinityEdgeFunctor (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)) :=
  and_congr_left' (forall_congr' fun _ ↦ isPresentable_iff _)

/-- A simplex of `largeCatInfinity` is in `Pr^R` if and only if its vertices are presentable in the
printed sense and the functors of its edges are accessible in the sense of HTT Definition 5.4.2.5
and preserve small limits. -/
theorem mem_prR_obj_iff_isIndAccessible {n : SimplexCategoryᵒᵖ} (σ : largeCatInfinity.{u}.obj n) :
    σ ∈ prR.{u}.obj n ↔
      (∀ i : ⦋0⦌ ⟶ n.unop,
        IsIndAccessible.{u}
            (catInfinityVertex (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)).1 ∧
          AdmitsSmallColimits.{u, u + 1}
            (catInfinityVertex (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)).1) ∧
      ∀ θ : ⦋1⦌ ⟶ n.unop,
        AccessibleFunctorsDefinition.IsAccessibleFunctor.{u}
            (catInfinityEdgeFunctor (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)) ∧
          PreservesSmallLimits.{u, u + 1}
            (catInfinityEdgeFunctor (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ)) := by
  refine Iff.trans (and_congr_right fun h ↦ forall_congr' fun θ ↦ and_congr_left' ?_)
    (and_congr_left' (forall_congr' fun _ ↦ isPresentable_iff _))
  refine isAccessibleFunctor_iff _ ?_
  have h₀ := h (SimplexCategory.δ 1 ≫ θ)
  rw [stdSimplex.map_comp, Category.assoc] at h₀
  rw [catInfinityEdgeSource, edgeEndpointPoint_zero]
  exact h₀

end HigherToposTheory
