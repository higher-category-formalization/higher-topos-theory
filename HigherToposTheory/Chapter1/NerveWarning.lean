module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.NerveHornFillers
public import HigherToposTheory.Chapter1.TopologicalNerve
public import Mathlib.AlgebraicTopology.SimplicialNerve
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The simplicial nerve is not the ordinary nerve

[HTT Warning 1.1.5.7, printed p. 22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=40)
(April 9, 2017). Forgetting the positive-dimensional simplices of its hom objects makes a
simplicial category an ordinary category. The simplicial nerve of the simplicial category
differs in general from the nerve of that ordinary category.

The witness is the thickened 2-simplex C[Δ²]. Its identity simplicial functor and the
simplicial functor that sends every path to the full interval are two 2-simplices of the
simplicial nerve. They agree on the edges from 0 to 1 and from 1 to 2, which have only one
path, so they fill the same inner horn. They differ on the vertex `{0, 2}` of the hom from 0
to 2. Inner horns in nerves of categories have unique fillers, so the simplicial nerve of
C[Δ²] is not isomorphic to the nerve of any category, in particular not to the nerve of its
underlying category.
-/

public section

open CategoryTheory EnrichedCategory SimplicialThickening Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The ordinal with three elements, as the objects of C[Δ²]. -/
private abbrev Three := ULift.{u} (Fin 3)

/-- Send each relation of the ordinal to the path through every element in between. -/
private def fullIntervals : Three.{u} ⥤ SimplicialThickening Three.{u} where
  obj i := ⟨i⟩
  map h := SimplicialThickening.Path.Icc (leOfHom h)
  map_id i := by
    apply SimplicialThickening.Path.ext
    rw [SimplicialThickening.Path.Icc_I, SimplicialThickening.id_I]
    exact Set.Icc_self i
  map_comp f g := by
    apply SimplicialThickening.Path.ext
    rw [SimplicialThickening.comp_I, SimplicialThickening.Path.Icc_I,
      SimplicialThickening.Path.Icc_I, SimplicialThickening.Path.Icc_I]
    exact (Set.Icc_union_Icc_eq_Icc (leOfHom f) (leOfHom g)).symm

/-- The identity of C[Δ²], as a 2-simplex of its simplicial nerve. -/
private abbrev identitySimplex : (SimplicialNerve (SimplicialThickening Three.{u})) _⦋2⦌ :=
  EnrichedFunctor.id SSet.{u} (SimplicialThickening Three.{u})

/-- The full-interval simplicial functor, as a 2-simplex of the simplicial nerve. -/
private abbrev intervalSimplex : (SimplicialNerve (SimplicialThickening Three.{u})) _⦋2⦌ :=
  ofFunctor fullIntervals.{u}

private theorem path_subsingleton (a b : Fin 3) (h : ¬ (a = 0 ∧ b = 2)) :
    Subsingleton (SimplicialThickening.Path (ULift.up a : Three.{u}) (ULift.up b)) :=
  SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨k⟩ h₁ h₂ ↦ by
    change a < k at h₁
    change k < b at h₂
    have key : ∀ a b k : Fin 3, ¬ (a = 0 ∧ b = 2) → a < k → ¬ k < b := by decide
    exact key a b k h h₁ h₂

/-- The two 2-simplices have the same `j`-th face whenever `j ≠ 1`. -/
private theorem face_eq (j : Fin 3) (hj : j ≠ 1) :
    (SimplicialNerve (SimplicialThickening Three.{u})).δ j identitySimplex =
      (SimplicialNerve (SimplicialThickening Three.{u})).δ j intervalSimplex := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ↦ ?_
  have key : ∀ j : Fin 3, j ≠ 1 → ∀ x y : Fin 2, ¬ (j.succAbove x = 0 ∧ j.succAbove y = 2) := by
    decide
  have := path_subsingleton.{u} _ _ (key j hj x y)
  exact hom_ext_of_subsingleton (i := (⟨⟨j.succAbove x⟩⟩ : SimplicialThickening Three.{u}))
    (j := (⟨⟨j.succAbove y⟩⟩ : SimplicialThickening Three.{u})) _ _

/-- The two 2-simplices differ on the vertex `{0, 2}` of the hom from 0 to 2. -/
private theorem identitySimplex_ne : identitySimplex.{u} ≠ intervalSimplex.{u} := by
  intro h
  let a : SimplicialThickening Three.{u} := ⟨⟨0⟩⟩
  let b : SimplicialThickening Three.{u} := ⟨⟨2⟩⟩
  let p : SimplicialThickening.Path a.as b.as :=
    { I := {a.as, b.as}
      left_le k hk := by
        rcases hk with rfl | rfl
        · exact le_rfl
        · exact (show (0 : Fin 3) ≤ 2 by decide)
      le_right k hk := by
        rcases hk with rfl | rfl
        · exact (show (0 : Fin 3) ≤ 2 by decide)
        · exact le_rfl }
  let I (g : EnrichedFunctor SSet.{u} (SimplicialThickening Three.{u})
      (SimplicialThickening Three.{u})) : Set Three.{u} :=
    (show SimplicialThickening.Path (g.obj a).as (g.obj b).as from
      ((g.map a b).app (op ⦋0⦌) (ComposableArrows.mk₀ p)).obj 0).I
  have e := congrArg I h
  have h₁ : (⟨1⟩ : Three.{u}) ∉ I identitySimplex := by
    change (⟨1⟩ : Three.{u}) ∉ ({⟨0⟩, ⟨2⟩} : Set Three.{u})
    rintro (h | h) <;> exact absurd (congrArg ULift.down h) (by decide)
  have h₂ : (⟨1⟩ : Three.{u}) ∈ I intervalSimplex := by
    have h02 : (⟨0⟩ : Three.{u}) ≤ ⟨2⟩ := (show (0 : Fin 3) ≤ 2 by decide)
    change (⟨1⟩ : Three.{u}) ∈ (fullIntervals.{u}.map (homOfLE h02)).I
    rw [show (fullIntervals.{u}.map (homOfLE h02)).I = Set.Icc ⟨0⟩ ⟨2⟩ from
      SimplicialThickening.Path.Icc_I _]
    exact ⟨(by decide : (0 : Fin 3) ≤ 1), (by decide : (1 : Fin 3) ≤ 2)⟩
  exact h₁ (by rw [e]; exact h₂)

/-- The two 2-simplices restrict to the same map on the inner horn. -/
private theorem horn_restrict_eq :
    Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm intervalSimplex.{u} =
      Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm identitySimplex.{u} := by
  refine SSet.horn.hom_ext' fun j hj ↦ ?_
  rw [SSet.horn.ι_ι_assoc, SSet.horn.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, face_eq j hj]

/-- The simplicial nerve of C[Δ²] has an inner horn with two distinct fillers. -/
theorem exists_innerHorn_two_fillers_simplicialThickening :
    ∃ (f : (Λ[2, 1] : SSet.{u}) ⟶ SimplicialNerve (SimplicialThickening (ULift.{u} (Fin 3))))
      (g₁ g₂ : Δ[2] ⟶ SimplicialNerve (SimplicialThickening (ULift.{u} (Fin 3)))),
      Λ[2, 1].ι ≫ g₁ = f ∧ Λ[2, 1].ι ≫ g₂ = f ∧ g₁ ≠ g₂ := by
  refine ⟨Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm identitySimplex,
    SSet.yonedaEquiv.symm identitySimplex, SSet.yonedaEquiv.symm intervalSimplex, rfl,
    horn_restrict_eq, fun h ↦ identitySimplex_ne (SSet.yonedaEquiv.symm.injective h)⟩

/-- **HTT Warning 1.1.5.7**, simplicial case: the simplicial nerve of C[Δ²] is not isomorphic
to the nerve of any category. -/
theorem simplicialNerve_simplicialThickening_not_iso_nerve (E : Type u) [Category.{u} E] :
    IsEmpty (SimplicialNerve (SimplicialThickening (ULift.{u} (Fin 3))) ≅ nerve E) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨f, g₁, g₂, h₁, h₂, hne⟩ := exists_innerHorn_two_fillers_simplicialThickening.{u}
  obtain ⟨g, -, hg⟩ := existsUnique_innerHornFiller_of_iso_nerve e
    (n := 2) (i := 1) (by decide) (by decide) f
  exact hne ((hg g₁ h₁).trans (hg g₂ h₂).symm)

/-- **HTT Warning 1.1.5.7**, simplicial case: C[Δ²] is a simplicial category whose simplicial
nerve is not isomorphic to the nerve of its underlying ordinary category. -/
theorem simplicialNerve_simplicialThickening_not_iso_ordinaryNerve :
    IsEmpty (SimplicialNerve (SimplicialThickening (ULift.{u} (Fin 3))) ≅
      nerve (SimplicialThickening (ULift.{u} (Fin 3)))) :=
  simplicialNerve_simplicialThickening_not_iso_nerve _

/-! ### The topological nerve -/

/-- Record whether a path from 0 to 2 passes through 1. -/
private def middleIndicator :
    SimplicialThickening.Path (⟨0⟩ : Three.{u}) ⟨2⟩ ⥤ ULift.{u} (Fin 2) where
  obj p := by
    classical
    exact if (⟨1⟩ : Three.{u}) ∈ p.I then ⟨1⟩ else ⟨0⟩
  map {p q} f := homOfLE (by
    classical
    have h : p.I ⊆ q.I := f.hom.le
    split_ifs with hp hq hq
    · exact le_rfl
    · exact absurd (h hp) hq
    · exact (show (0 : Fin 2) ≤ 1 by decide)
    · exact le_rfl)

private theorem middleIndicator_of_mem {p : SimplicialThickening.Path (⟨0⟩ : Three.{u}) ⟨2⟩}
    (h : (⟨1⟩ : Three.{u}) ∈ p.I) : middleIndicator.obj p = ⟨1⟩ := by
  simp [middleIndicator, h]

private theorem middleIndicator_of_not_mem {p : SimplicialThickening.Path (⟨0⟩ : Three.{u}) ⟨2⟩}
    (h : (⟨1⟩ : Three.{u}) ∉ p.I) : middleIndicator.obj p = ⟨0⟩ := by
  simp [middleIndicator, h]

/-- A map to the singular complex of the interval that sends the vertex `{0, 2}` to `0` and
every vertex through `1` to `1`. -/
private def separateMiddle :
    nerve (SimplicialThickening.Path (⟨0⟩ : Three.{u}) ⟨2⟩) ⟶ TopCat.toSSet.obj TopCat.I.{u} :=
  nerveMap middleIndicator ≫ (SSet.stdSimplex.isoNerve.{u} 1).inv ≫
    SSet.stdSimplex.toSSetObjI

private theorem isoNerve_inv_vertex (k : Fin 2) :
    (SSet.stdSimplex.isoNerve.{u} 1).inv.app (op ⦋0⦌)
        (ComposableArrows.mk₀ (⟨k⟩ : ULift.{u} (Fin 2))) =
      SSet.stdSimplex.const 1 k (op ⦋0⦌) :=
  DFunLike.ext _ _ fun i ↦ by fin_cases i; rfl

private theorem separateMiddle_vertex {p : SimplicialThickening.Path (⟨0⟩ : Three.{u}) ⟨2⟩}
    {k : Fin 2} (hk : middleIndicator.obj p = ⟨k⟩) :
    separateMiddle.app (op ⦋0⦌) (ComposableArrows.mk₀ p) =
      SSet.stdSimplex.toSSetObjI.app (op ⦋0⦌) (SSet.stdSimplex.const 1 k (op ⦋0⦌)) := by
  change SSet.stdSimplex.toSSetObjI.app (op ⦋0⦌) ((SSet.stdSimplex.isoNerve.{u} 1).inv.app
    (op ⦋0⦌) (ComposableArrows.mk₀ (middleIndicator.obj p))) = _
  rw [hk, isoNerve_inv_vertex]

/-- The realization unit separates two vertices that some map into the singular complex of a
space separates. -/
private theorem unit_ne_of_separated {X : SSet.{u}} {Z : TopCat.{u}}
    (F : X ⟶ TopCat.toSSet.obj Z) {a b : X _⦋0⦌} (h : F.app _ a ≠ F.app _ b) :
    (cgGeometricRealizationAdjunction.unit.app X).app _ a ≠
      (cgGeometricRealizationAdjunction.unit.app X).app _ b := by
  intro e
  have k (x : X _⦋0⦌) : (sSetTopAdj.unit.app X).app _ x =
      (cgSingularIso.hom.app (cgGeometricRealization.obj X)).app _
        ((cgGeometricRealizationAdjunction.unit.app X).app _ x) := by
    rw [← cgGeometricRealization_unit_toSSet]
    rfl
  apply h
  rw [← (sSetTopAdj.homEquiv X Z).apply_symm_apply F, Adjunction.homEquiv_unit]
  change (TopCat.toSSet.map _).app _ ((sSetTopAdj.unit.app X).app _ a) =
    (TopCat.toSSet.map _).app _ ((sSetTopAdj.unit.app X).app _ b)
  rw [k a, k b, e]

/-- Equal enriched functors have equal values on each hom simplex. -/
private theorem map_app_heq {A B : Type*} [EnrichedCategory SSet.{u} A]
    [EnrichedCategory SSet.{u} B] {g₁ g₂ : EnrichedFunctor SSet.{u} A B} (h : g₁ = g₂) (a b : A)
    (d : SimplexCategoryᵒᵖ) (v : (a ⟶[SSet.{u}] b).obj d) :
    HEq ((g₁.map a b).app d v) ((g₂.map a b).app d v) := by
  subst h
  rfl

/-- The realization of C[Δ²] as a topological category. -/
private abbrev realizedThickening : TopologicalCategory.{u, u} :=
  cgRealizationEnrichment (SimplicialThickening Three.{u})

/-- Postcomposing with the realization unit maps the simplicial nerve of C[Δ²] to the
topological nerve of its realization. -/
private abbrev unitNerveMap :
    SimplicialNerve (SimplicialThickening Three.{u}) ⟶ topologicalNerve realizedThickening.{u} :=
  SimplicialNerve.map (C := SimplicialThickening Three.{u})
    (D := ForgetEnrichment SSet.{u} (singularEnrichment realizedThickening.{u}))
    (cgEnrichmentUnit (SimplicialThickening Three.{u}))

private theorem unitNerveMap_ne :
    unitNerveMap.{u}.app _ identitySimplex.{u} ≠ unitNerveMap.{u}.app _ intervalSimplex.{u} := by
  intro h
  let a : SimplicialThickening Three.{u} := ⟨⟨0⟩⟩
  let b : SimplicialThickening Three.{u} := ⟨⟨2⟩⟩
  let p : SimplicialThickening.Path a.as b.as :=
    { I := {a.as, b.as}
      left_le k hk := by
        rcases hk with rfl | rfl
        · exact le_rfl
        · exact (show (0 : Fin 3) ≤ 2 by decide)
      le_right k hk := by
        rcases hk with rfl | rfl
        · exact (show (0 : Fin 3) ≤ 2 by decide)
        · exact le_rfl }
  have h02 : (⟨0⟩ : Three.{u}) ≤ ⟨2⟩ := (show (0 : Fin 3) ≤ 2 by decide)
  let q : SimplicialThickening.Path a.as b.as := SimplicialThickening.Path.Icc h02
  let X := (a ⟶[SSet.{u}] b)
  have e : (cgGeometricRealizationAdjunction.unit.app X).app (op ⦋0⦌) (ComposableArrows.mk₀ p) =
      (cgGeometricRealizationAdjunction.unit.app X).app (op ⦋0⦌) (ComposableArrows.mk₀ q) :=
    eq_of_heq (map_app_heq h a b (op ⦋0⦌) (ComposableArrows.mk₀ p))
  refine unit_ne_of_separated separateMiddle.{u} ?_ e
  have hp : middleIndicator.obj p = ⟨0⟩ := middleIndicator_of_not_mem (by
    rintro (h | h) <;> exact absurd (congrArg ULift.down h) (by decide))
  have hq : middleIndicator.obj q = ⟨1⟩ := middleIndicator_of_mem (by
    change (⟨1⟩ : Three.{u}) ∈ q.I
    rw [SimplicialThickening.Path.Icc_I]
    exact ⟨(by decide : (0 : Fin 3) ≤ 1), (by decide : (1 : Fin 3) ≤ 2)⟩)
  change separateMiddle.app (op ⦋0⦌) (ComposableArrows.mk₀ p) ≠
    separateMiddle.app (op ⦋0⦌) (ComposableArrows.mk₀ q)
  rw [separateMiddle_vertex hp, separateMiddle_vertex hq, SSet.stdSimplex.toSSetObj_app_const_zero,
    SSet.stdSimplex.toSSetObj_app_const_one]
  intro h'
  have := congrArg (fun x : TopCat.I.{u} ↦ (x.down : ℝ)) (TopCat.toSSetObj₀Equiv.symm.injective h')
  change ((0 : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) at this
  norm_num at this

/-- The topological nerve of the realization of C[Δ²] has an inner horn with two distinct
fillers. -/
theorem exists_innerHorn_two_fillers_realizedThickening :
    ∃ (f : (Λ[2, 1] : SSet.{u}) ⟶
        topologicalNerve (cgRealizationEnrichment (SimplicialThickening (ULift.{u} (Fin 3)))))
      (g₁ g₂ : Δ[2] ⟶
        topologicalNerve (cgRealizationEnrichment (SimplicialThickening (ULift.{u} (Fin 3))))),
      Λ[2, 1].ι ≫ g₁ = f ∧ Λ[2, 1].ι ≫ g₂ = f ∧ g₁ ≠ g₂ := by
  refine ⟨Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm identitySimplex ≫ unitNerveMap,
    SSet.yonedaEquiv.symm identitySimplex ≫ unitNerveMap,
    SSet.yonedaEquiv.symm intervalSimplex ≫ unitNerveMap, rfl, ?_, fun h ↦ unitNerveMap_ne.{u} ?_⟩
  · rw [← Category.assoc, horn_restrict_eq, Category.assoc]
  · have := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at this

/-- **HTT Warning 1.1.5.7**, topological case: the topological nerve of the realization of
C[Δ²] is not isomorphic to the nerve of any category. -/
theorem topologicalNerve_realizedThickening_not_iso_nerve (E : Type u) [Category.{u} E] :
    IsEmpty (topologicalNerve (cgRealizationEnrichment (SimplicialThickening (ULift.{u} (Fin 3))))
      ≅ nerve E) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨f, g₁, g₂, h₁, h₂, hne⟩ := exists_innerHorn_two_fillers_realizedThickening.{u}
  obtain ⟨g, -, hg⟩ := existsUnique_innerHornFiller_of_iso_nerve e
    (n := 2) (i := 1) (by decide) (by decide) f
  exact hne ((hg g₁ h₁).trans (hg g₂ h₂).symm)

/-- **HTT Warning 1.1.5.7**, topological case: the realization of C[Δ²] is a topological
category whose topological nerve is not isomorphic to the nerve of its underlying ordinary
category. -/
theorem topologicalNerve_realizedThickening_not_iso_ordinaryNerve :
    IsEmpty (topologicalNerve (cgRealizationEnrichment (SimplicialThickening (ULift.{u} (Fin 3))))
      ≅ nerve (ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u}
        (cgRealizationEnrichment (SimplicialThickening (ULift.{u} (Fin 3)))))) :=
  topologicalNerve_realizedThickening_not_iso_nerve _

end

end HigherToposTheory
