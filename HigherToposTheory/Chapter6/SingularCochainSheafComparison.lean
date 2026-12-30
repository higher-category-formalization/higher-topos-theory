module

public import HigherToposTheory.Chapter6.SingularCochainSheafFlasque
public import Mathlib.Algebra.Homology.Functor

import all HigherToposTheory.Chapter6.SingularCochainSheafFlasque
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Raw singular cochains and sections of their sheafification

The natural comparison over each open is the degreewise sheafification unit.
Its kernel consists of the locally zero cochains, as in Section 0 of
[Yehonatan Sella, *Comparison of sheaf cohomology and singular cohomology*]
(https://arxiv.org/abs/1602.06674).
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.SingularCochainSheaf

/-- Sections of the sheafified cochain complex, with their actual restriction maps. -/
@[expose] def sectionComplex (X : TopCat.{u}) :
    (Opens X)ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  (((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (sheafComplex X)).asFunctor

/-- Apply the sheafification unit on singular cochains, naturally in the open. -/
@[expose] def sectionComparison (X : TopCat.{u}) :
    (Opens.toTopCat X).op ⋙ cochainFunctor ⟶ sectionComplex X where
  app U :=
    { f := fun n ↦ (sheafificationUnit X n).app U
      comm' i j _ := by
        exact congrArg (fun η ↦ η.app U)
          ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).unit.naturality
            ((presheafComplex X).d i j)).symm }
  naturality U V f := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (sheafificationUnit X n).naturality f

@[simp]
theorem sectionComparison_app_f (X : TopCat.{u}) (U : Opens X) (n : ℕ) :
    ((sectionComparison X).app (op U)).f n = (sheafificationUnit X n).app (op U) := rfl

/-- The comparison commutes with ordinary singular pullback along each open inclusion. -/
@[reassoc]
theorem sectionComparison_restrict {X : TopCat.{u}} {U V : Opens X} (i : V ⟶ U) :
    cochainFunctor.map ((Opens.toTopCat X).map i).op ≫ (sectionComparison X).app (op V) =
      (sectionComparison X).app (op U) ≫ (sectionComplex X).map i.op :=
  (sectionComparison X).naturality i.op

theorem sectionComparison_surjective (X : TopCat.{u}) (U : Opens X)
    [RegularSpace U] [ParacompactSpace U] (n : ℕ) :
    Function.Surjective (((sectionComparison X).app (op U)).f n) :=
  sheafificationUnit_surjective X n U

instance (X : TopCat.{u}) (U : Opens X) [RegularSpace U] [ParacompactSpace U] (n : ℕ) :
    Epi (((sectionComparison X).app (op U)).f n) :=
  (AddCommGrpCat.epi_iff_surjective _).mpr (sectionComparison_surjective X U n)

/-- A raw cochain maps to zero precisely when it restricts to zero near every point. -/
theorem sectionComparison_eq_zero_iff {X : TopCat.{u}} {U : Opens X} {n : ℕ}
    (c : ((presheafComplex X).X n).obj (op U)) :
    ((sectionComparison X).app (op U)).f n c = 0 ↔
      ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (i : V ⟶ U),
        (cochainFunctor.map ((Opens.toTopCat X).map i).op).f n c = 0 := by
  let P := (presheafComplex X).X n
  let Q : X.Sheaf AddCommGrpCat.{u} := (sheafComplex X).X n
  let η : P ⟶ Q.obj := sheafificationUnit X n
  change η.app (op U) c = 0 ↔ ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (i : V ⟶ U),
    P.map i.op c = 0
  constructor
  · intro h x hx
    let F := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have : IsIso (F.map η) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u} P
    have hg : P.germ U x hx c = P.germ U x hx 0 := by
      apply (ConcreteCategory.bijective_of_isIso (F.map η)).injective
      change (TopCat.Presheaf.stalkFunctor _ x).map η _ =
        (TopCat.Presheaf.stalkFunctor _ x).map η _
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply]
      change TopCat.Presheaf.germ Q.obj U x hx (η.app (op U) c) = TopCat.Presheaf.germ Q.obj U x hx (η.app (op U) 0)
      rw [h, (η.app (op U)).hom.map_zero]
    obtain ⟨V, hxV, i, j, hV⟩ := P.germ_eq x hx hx c 0 hg
    exact ⟨V, hxV, i, hV.trans ((P.map j.op).hom.map_zero)⟩
  · intro h
    apply TopCat.Presheaf.section_ext Q U
    intro x hx
    obtain ⟨V, hxV, i, hV⟩ := h x hx
    have hres : (Q.obj.map i.op).hom ((η.app (op U)).hom c) = 0 := by
      have e := congrArg (fun f : P.obj (op U) ⟶ Q.obj.obj (op V) ↦ f.hom c)
        (η.naturality i.op)
      change (η.app (op V)).hom ((P.map i.op).hom c) = _ at e
      rw [hV, (η.app (op V)).hom.map_zero] at e
      exact e.symm
    calc
      TopCat.Presheaf.germ Q.obj U x hx (η.app (op U) c) =
          TopCat.Presheaf.germ Q.obj V x hxV (Q.obj.map i.op (η.app (op U) c)) :=
        (TopCat.Presheaf.germ_res_apply Q.obj i x hxV _).symm
      _ = TopCat.Presheaf.germ Q.obj V x hxV (Q.obj.map i.op 0) := by
        rw [hres, (Q.obj.map i.op).hom.map_zero]
      _ = TopCat.Presheaf.germ Q.obj U x hx 0 :=
        TopCat.Presheaf.germ_res_apply Q.obj i x hxV _

@[simp]
theorem simplexValue_zero {X : TopCat.{u}} {n : ℕ} (a : (TopCat.toSSet.obj X) _⦋n⦌) :
    simplexValue 0 a = 0 := by
  let i : integers.{u} ⟶ ((TopCat.toSSet.obj X).chainComplex integers.{u}).X n :=
    (TopCat.toSSet.obj X).ιChainComplex a
  change (i ≫ (0 : _ ⟶ integers.{u})).hom (ULift.up 1) = 0
  rw [comp_zero]
  rfl

/-- A simplex is small for a family when it factors through one member. -/
def IsSmallSimplex {X : TopCat.{u}} {U : Opens X} {n : ℕ} {ι : Type*}
    (V : ι → Opens X) (i : ∀ k, V k ⟶ U)
    (a : (TopCat.toSSet.obj ((Opens.toTopCat X).obj U)) _⦋n⦌) : Prop :=
  ∃ k, a ∈ Set.range ((TopCat.toSSet.map ((Opens.toTopCat X).map (i k))).app (op ⦋n⦌))

/-- The comparison kills exactly the cochains that vanish on the small simplices of
some open cover. The cover can be indexed by the points of the open. -/
theorem sectionComparison_eq_zero_iff_small {X : TopCat.{u}} {U : Opens X} {n : ℕ}
    (c : (cochainFunctor.obj (op ((Opens.toTopCat X).obj U))).X n) :
    ((sectionComparison X).app (op U)).f n c = 0 ↔
      ∃ (V : U → Opens X) (i : ∀ x, V x ⟶ U), (∀ x : U, x.val ∈ V x) ∧
        ∀ a, IsSmallSimplex V i a → simplexValue c a = 0 := by
  constructor
  · intro h
    choose V hV i hi using fun x : U ↦ (sectionComparison_eq_zero_iff c).mp h x.val x.property
    refine ⟨V, i, hV, ?_⟩
    rintro _ ⟨x, a, rfl⟩
    rw [← simplexValue_pullback, hi x]
    simp
  · rintro ⟨V, i, hV, hi⟩
    apply (sectionComparison_eq_zero_iff c).mpr
    intro x hx
    let k : U := ⟨x, hx⟩
    refine ⟨V k, hV k, i k, ?_⟩
    apply cochain_ext
    intro a
    rw [simplexValue_pullback, hi _ ⟨k, a, rfl⟩]
    simp

end HigherToposTheory.SingularCochainSheaf
