module

public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
public import HigherToposTheory.Chapter6.PullbackObjects
public import HigherToposTheory.Chapter7.FunctorFilteredColimits

import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafRecognition
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# Finite limits of colimit cones

Let `J` be a simplicial set such that the ∞-category `C` has colimits of shape `J` and the functor
`colim : Fun(J, C) ⟶ C` is left exact ([HTT Definition
7.3.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=787)).

* `FunctorFilteredColimits.LeftExactColimit.isStableUnderFiniteLimits_colimitConeObjects`: the
  colimit cones are stable under finite limits in the ∞-category `Fun(J▹, C)` of all cones.

So a pointwise pullback of `J`-shaped colimit cones is a colimit cone.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open MonoidalClosed (pre curry uncurry)
open HigherToposTheory.SliceClassification (swapFamily swapFamily_swapFamily
  swapFamily_evaluation comp_swapFamily
  swapFamily_app pre_evaluation areHomotopic_swapFamily)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

namespace FunctorFilteredColimits

/-- The colimit cones, as objects of the ∞-category of all cones of shape `J`. -/
@[expose] def colimitConeObjects (J C : SSet.{u}) :
    ObjectProperty ((ihom (simplicialRightCone J)).obj C).HomotopyCategory :=
  fun x ↦ IsColimitDiagram ((functionSpaceVertexEquiv _ C).symm (HomotopyCategory.objEquiv x))

variable {J C : SSet.{u}}

/-- An equivalence of functors gives homotopic maps. -/
private theorem areHomotopic_of_vertex_iso {A : SSet.{u}} {x y : ((ihom A).obj C) _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    AreHomotopic ((functionSpaceVertexEquiv A C).symm x)
      ((functionSpaceVertexEquiv A C).symm y) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact ⟨e⟩

private theorem LeftExactColimit.exists_colimitDiagram (L : LeftExactColimit J C) (d : J ⟶ C) :
    ∃ c : simplicialRightCone J ⟶ C, simplicialRightConeDiagram.app J ≫ c = d ∧
      IsColimitDiagram c := by
  let x := L.chooseCone.app (op ⦋0⦌) ((functorSimplicialSetVertexEquiv J C).symm d)
  refine ⟨functorSimplicialSetVertexEquiv _ C x.val, ?_, (mem_colimitDiagrams_vertex _).1 x.2⟩
  refine (colimitDiagramRestriction_vertex x).symm.trans ?_
  have h := ConcreteCategory.congr_hom (congr_app L.restrict_chooseCone (op ⦋0⦌))
    ((functorSimplicialSetVertexEquiv J C).symm d)
  exact (congrArg _ h).trans (Equiv.apply_symm_apply _ _)

private theorem comp_pre_evaluation {T S K : SSet.{u}} (r : T ⟶ (ihom S).obj C) (k : K ⟶ S)
    (x : K _⦋0⦌) : (r ≫ (pre k).app C) ≫ evalAtVertex x C =
      r ≫ evalAtVertex (k.app (op ⦋0⦌) x) C := by
  rw [Category.assoc, pre_evaluation]

private theorem comp_pre_congr {I T S K : SSet.{u}} {i : I ⟶ T} {r r' : T ⟶ (ihom S).obj C}
    (h : i ≫ r = i ≫ r') (k : K ⟶ S) :
    i ≫ r ≫ (pre k).app C = i ≫ r' ≫ (pre k).app C := by
  rw [← Category.assoc, h, Category.assoc]

private theorem exists_finiteLimitDiagram' {K : SSet.{u}} [K.Finite]
    (hC : AdmitsFiniteColimits C.op) (d : K ⟶ C) :
    ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K d
  exact ⟨(simplicialOvercategoryVertexEquiv d c).val,
    (simplicialOvercategoryVertexEquiv d c).property,
    (isInfinityLimit_iff_isLimitDiagram d c).1 hc⟩

variable [C.Quasicategory]

/-- **Finite limits of colimit cones.** If the colimits of shape `J` in `C` are left exact, then
the colimit cones are stable under finite limits in the ∞-category `Fun(J▹, C)` of all cones. -/
theorem LeftExactColimit.isStableUnderFiniteLimits_colimitConeObjects
    (hC : AdmitsFiniteColimits C.op) (L : LeftExactColimit J C) :
    IsStableUnderFiniteLimits (colimitConeObjects J C) := by
  intro K _ q hq hb
  let T := simplicialRightCone J
  let S := simplicialLeftCone K
  have := functorSimplicialSet_quasicategory T C
  have := functorSimplicialSet_quasicategory K C
  have := functorSimplicialSet_quasicategory S C
  have hqt := (isLimitDiagram_functor_iff q fun t ↦ exists_finiteLimitDiagram' hC _).1 hq
  -- The family of finite limit cones, and its pointwise colimit.
  let r : T ⟶ (ihom S).obj C := swapFamily q
  obtain ⟨r', hr', hcol⟩ := exists_colimitDiagram_functorSimplicialSet
    (simplicialRightConeDiagram.app J ≫ r) fun z ↦ L.exists_colimitDiagram _
  have hcolz := (isColimitDiagram_functorSimplicialSet_iff r'
    fun z ↦ L.exists_colimitDiagram _).1 hcol
  let q' : S ⟶ (ihom T).obj C := swapFamily r'
  have hbase (j : J _⦋0⦌) : IsLimitDiagram ((functionSpaceVertexEquiv S C).symm
      ((simplicialRightConeDiagram.app J ≫ r').app (op ⦋0⦌) j)) := by
    have h : IsLimitDiagram ((functionSpaceVertexEquiv S C).symm
        (r.app (op ⦋0⦌) ((simplicialRightConeDiagram.app J).app (op ⦋0⦌) j))) := by
      rw [← swapFamily_evaluation, swapFamily_swapFamily]
      exact hqt _
    exact (congrArg (fun p : J ⟶ (ihom S).obj C ↦ IsLimitDiagram
      ((functionSpaceVertexEquiv S C).symm (p.app (op ⦋0⦌) j))) hr').mpr h
  have hq' : IsLimitDiagram q' := by
    refine isLimitDiagram_functor_of_pointwise _ fun t ↦ ?_
    refine (congrArg IsLimitDiagram (swapFamily_evaluation r' t)).mpr ?_
    rcases simplicialJoin_vertex_mem_range J Δ[0] t with ⟨j, rfl⟩ | ⟨y, rfl⟩
    · exact hbase j
    · have h := L.isLimitDiagram_comp_of_pointwise_colimitDiagram (𝟙 S) r' (fun z ↦ hcolz _)
        (fun j ↦ (congrArg IsLimitDiagram (Category.id_comp _)).mpr (hbase j))
      replace h := (congrArg IsLimitDiagram (Category.id_comp _)).mp h
      obtain rfl : y = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      exact (congrArg (fun v ↦ IsLimitDiagram ((functionSpaceVertexEquiv S C).symm v))
        (colimitConeApex_eq_app_coneApex r')).mp h
  have hbases : AreHomotopic (simplicialLeftConeDiagram.app K ≫ q)
      (simplicialLeftConeDiagram.app K ≫ q') := by
    have hz (k : K _⦋0⦌) : IsColimitDiagram ((r ≫ (pre (simplicialLeftConeDiagram.app K)).app C) ≫
        evalAtVertex k C) := by
      refine (congrArg IsColimitDiagram ((comp_pre_evaluation r _ k).trans
        (swapFamily_evaluation q _))).mpr ?_
      exact hb k
    have hz' (k : K _⦋0⦌) : IsColimitDiagram
        ((r' ≫ (pre (simplicialLeftConeDiagram.app K)).app C) ≫ evalAtVertex k C) := by
      exact (congrArg IsColimitDiagram (comp_pre_evaluation r' _ k)).mpr (hcolz _)
    have h := areHomotopic_of_isColimitDiagram_same_base
      (colimitDiagram_of_pointwise hz) (colimitDiagram_of_pointwise hz')
      (comp_pre_congr hr'.symm _)
    have h' := areHomotopic_swapFamily h
    have h₁ : simplicialLeftConeDiagram.app K ≫ q =
        swapFamily (r ≫ (pre (simplicialLeftConeDiagram.app K)).app C) := by
      refine Eq.trans ?_ (comp_swapFamily (simplicialLeftConeDiagram.app K) r)
      rw [swapFamily_swapFamily]
    rw [h₁]
    exact (congrArg (AreHomotopic _) (comp_swapFamily (simplicialLeftConeDiagram.app K) r')).mpr h'
  obtain ⟨i⟩ := (areHomotopic_of_isLimitDiagram_of_areHomotopic_base hq hq' hbases).nonempty_iso_app
    (simplicialLeftConeVertex K)
  refine (isColimitDiagram_iff_of_areHomotopic (areHomotopic_of_vertex_iso i)).2 ?_
  exact (congrArg IsColimitDiagram ((Equiv.symm_apply_eq _).2 (swapFamily_app r' _))).mpr (hcolz _)

end FunctorFilteredColimits

end

end HigherToposTheory
