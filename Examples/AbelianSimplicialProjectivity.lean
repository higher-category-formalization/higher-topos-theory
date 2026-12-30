module

import HigherToposTheory.Chapter5.AbelianSimplicialProjectivity
import HigherToposTheory.Chapter5.ReflexiveCoequalizers
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.ZMod.Basic

/-!
# Witnesses and counterexamples for classical projectivity via simplicial realizations

Concrete checks and sharpness witnesses for
`HigherToposTheory.Chapter5.AbelianSimplicialProjectivity`
([HTT Example 5.5.8.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530), April 9, 2017,
printed p. 512, first assertion):

1. **Free rank-one modules over an arbitrary ring `R`**: `ModuleCat.of R R` is projective in the
   abelian category `ModuleCat.{u} R` (without assuming commutativity of `R`), so its
   `Type u`-valued corepresented functor preserves simplicial colimits and its additive Hom
   functor preserves homology.
2. **Opposite abelian category `AddCommGrpCat.{u}ᵒᵖ`** (a non-Grothendieck abelian category not
   equivalent to a module category): for any characteristic-zero division ring `𝕜`, `op ↧𝕜` is a
   nonzero projective object whose corepresented functor preserves simplicial colimits, whereas
   `op ↧ℤ` is not projective in `AddCommGrpCat.{0}ᵒᵖ` and fails simplicial colimit preservation.
3. **Moving positive witness on the Čech nerve of `ℤ ↠ ℤ/2`**: `ℤ` is projective in
   `AddCommGrpCat.{0}`, preserves the colimit of the Čech nerve of `ℤ ↠ ℤ/2`, and lifts the
   distinct degree-zero morphisms corresponding to `1 ↦ 3` and `1 ↦ 1` simultaneously to a single
   degree-one Čech edge.
4. **Connection with `Ab`**: `AddCommGrpCat.coyonedaObjIsoForget` identifies the corepresented
   functor of `ULift.{u} ℤ` with `forget AddCommGrpCat.{u}` and specializes the general equivalence
   to `AddCommGrpCat.{u}`.
5. **Sharpness counterexample (`ℤ/2` on the Čech nerve of `ℤ ↠ ℤ/2`)**: every morphism from `ℤ/2`
   into any degree of the Čech nerve of `ℤ ↠ ℤ/2` maps to zero in `ℤ/2`, so `𝟙 (ℤ/2)` lies outside
   the joint image of the mapped Čech cocone legs; `coyoneda.obj (op ↧(ZMod 2))` fails to preserve
   this specific simplicial colimit, and `ℤ/2` is not projective.
6. **Sharpness of reflexivity**: a pair of group homomorphisms `ℤ × ℤ ⇉ ℤ × ℤ` without a common
   section whose difference has exact surjective cokernel `fst : ℤ × ℤ →+ ℤ`, yet whose underlying
   `Type 0` cofork is not colimiting.
7. **Non-abelian Čech witness**: a non-injective split epimorphism `Bool × Bool ⟶ Bool` in `Type 0`
   whose Čech augmentation cocone is colimiting.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open HigherToposTheory.AbelianSimplicialProjectivity

universe u

namespace HigherToposTheory.Examples.AbelianSimplicialProjectivity

section ModuleCategory

/-- For every ring `R` (not necessarily commutative), the free rank-one left `R`-module
`ModuleCat.of R R` is projective in `ModuleCat.{u} R`. -/
theorem projective_self_moduleCat (R : Type u) [Ring R] :
    Projective (ModuleCat.of R R) where
  factors {M N} f e _ := by
    obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective e).1 inferInstance (f (1 : R))
    let g : R →ₗ[R] M :=
      { toFun := fun r => r • m
        map_add' := fun r s => add_smul r s m
        map_smul' := fun r s => mul_smul r s m }
    refine ⟨ModuleCat.ofHom g, ?_⟩
    apply ConcreteCategory.hom_ext
    intro (r : R)
    change e (r • m) = f r
    calc
      e (r • m) = r • e m := e.hom.map_smul r m
      _ = r • f (1 : R) := by rw [hm]
      _ = f (r • (1 : R)) := (f.hom.map_smul r 1).symm
      _ = f r := by rw [smul_eq_mul, mul_one]

/-- Positive witness in `ModuleCat.{u} R` for an arbitrary ring `R`: the corepresented functor out
of `ModuleCat.of R R` preserves all `SimplexCategoryᵒᵖ`-indexed colimits, and its additive Hom
functor preserves homology. -/
theorem preservesSimplicialColimits_self_moduleCat (R : Type u) [Ring R] :
    PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op (ModuleCat.of R R))) ∧
      (preadditiveCoyoneda.obj (op (ModuleCat.of R R))).PreservesHomology := by
  have hP : Projective (ModuleCat.of R R) := projective_self_moduleCat R
  have hcolim := (projective_iff_preservesSimplicialColimits (ModuleCat.of R R)).1 hP
  exact ⟨hcolim,
    (preservesHomology_preadditiveCoyoneda_iff_preservesSimplicialColimits
      (ModuleCat.of R R)).2 hcolim⟩

end ModuleCategory

section OppositeAbelianCategory

/-- In the opposite abelian category `AddCommGrpCat.{u}ᵒᵖ` (which is neither a module category nor
Grothendieck), every characteristic-zero division ring `𝕜` defines a projective object `op ↧𝕜`
whose `Type u`-valued corepresented functor preserves simplicial colimits. -/
theorem preservesSimplicialColimits_op_divisionRing (𝕜 : Type u) [DivisionRing 𝕜] [CharZero 𝕜] :
    Projective (op (AddCommGrpCat.of 𝕜)) ∧
      PreservesColimitsOfShape SimplexCategoryᵒᵖ
        (coyoneda.obj (op (op (AddCommGrpCat.of 𝕜)))) := by
  have hinj : Injective (AddCommGrpCat.of 𝕜) := inferInstance
  have hproj : Projective (op (AddCommGrpCat.of 𝕜)) :=
    (Injective.injective_iff_projective_op (J := AddCommGrpCat.of 𝕜)).1 hinj
  exact ⟨hproj, (projective_iff_preservesSimplicialColimits _).1 hproj⟩

/-- Concrete specialization at `ℚ` in `AddCommGrpCat.{0}ᵒᵖ`. -/
theorem preservesSimplicialColimits_op_rat :
    PreservesColimitsOfShape SimplexCategoryᵒᵖ
      (coyoneda.obj (op (op (AddCommGrpCat.of ℚ)))) :=
  (preservesSimplicialColimits_op_divisionRing ℚ).2

/-- Multiplication by `2` on `ℤ` as a morphism in `AddCommGrpCat.{0}`. -/
abbrev doubleInt : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom
    { toFun := fun n => 2 * n
      map_zero' := by omega
      map_add' := fun a b => by omega }

theorem mono_doubleInt : Mono doubleInt := by
  rw [AddCommGrpCat.mono_iff_injective]
  intro a b h
  have h' : (2 : ℤ) * (a : ℤ) = (2 : ℤ) * (b : ℤ) := h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h'

/-- Whereas `ℤ` is projective in `AddCommGrpCat.{0}`, its opposite `op ↧ℤ` is not projective in the
opposite abelian category `AddCommGrpCat.{0}ᵒᵖ`, and therefore its corepresented functor on
`AddCommGrpCat.{0}ᵒᵖ` does not preserve simplicial colimits. -/
theorem not_preservesSimplicialColimits_op_int :
    ¬ Projective (op (AddCommGrpCat.of ℤ)) ∧
      ¬ PreservesColimitsOfShape SimplexCategoryᵒᵖ
        (coyoneda.obj (op (op (AddCommGrpCat.of ℤ)))) := by
  have hnotProj : ¬ Projective (op (AddCommGrpCat.of ℤ)) := by
    intro hP
    let _ : Mono doubleInt := mono_doubleInt
    let _ : Epi doubleInt.op := inferInstance
    obtain ⟨g, hg⟩ :=
      @Projective.factors _ _ (op (AddCommGrpCat.of ℤ)) hP _ _ (𝟙 _) doubleInt.op inferInstance
    have hg' : doubleInt ≫ g.unop = 𝟙 (AddCommGrpCat.of ℤ) :=
      Quiver.Hom.op_inj (by simpa using hg)
    have h1 := congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => φ (1 : ℤ)) hg'
    let k : ℤ := g.unop (1 : ℤ)
    have hadd : g.unop ((1 : ℤ) + 1) = k + k := g.unop.hom.map_add 1 1
    have h1' : g.unop ((1 : ℤ) + 1) = (1 : ℤ) := h1
    have hk : k + k = 1 := hadd.symm.trans h1'
    omega
  exact ⟨hnotProj, fun h => hnotProj ((projective_iff_preservesSimplicialColimits _).2 h)⟩

end OppositeAbelianCategory

section CechModTwoWitnesses

/-- Quotient homomorphism `ℤ ↠ ZMod 2` in `AddCommGrpCat.{0}`. -/
abbrev reduction : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of (ZMod 2) :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))

theorem epi_reduction : Epi reduction :=
  (AddCommGrpCat.epi_iff_surjective _).2 (ZMod.intCast_surjective (n := 2))

theorem effectiveEpi_reduction : EffectiveEpi (Arrow.mk reduction).hom := by
  let _ : Epi (Arrow.mk reduction).hom := epi_reduction
  exact (regularEpiOfEpi (Arrow.mk reduction).hom).effectiveEpi

/-- `AddCommGrpCat.of ℤ` is projective in `AddCommGrpCat.{0}`. -/
theorem projective_int : Projective (AddCommGrpCat.of ℤ) where
  factors {E X} f e _ := by
    obtain ⟨b, hb⟩ := (AddCommGrpCat.epi_iff_surjective e).1 inferInstance (f (1 : ℤ))
    let g : ℤ →+ E := AddMonoidHom.mk' (fun n => n • b) (fun a c => add_zsmul b a c)
    refine ⟨ConcreteCategory.ofHom (C := AddCommGrpCat) g, ?_⟩
    apply ConcreteCategory.hom_ext
    intro (n : ℤ)
    change e (n • b) = f n
    calc
      e (n • b) = n • e b := map_zsmul e.hom n b
      _ = n • f (1 : ℤ) := by rw [hb]
      _ = f (n • (1 : ℤ)) := (map_zsmul f.hom n 1).symm
      _ = f n := by simp

/-- Integer multiples `n ↦ n * k` as endomorphisms of `AddCommGrpCat.of ℤ`. -/
def mulIntHom (k : ℤ) : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ :=
  AddCommGrpCat.ofHom
    { toFun := fun n => n * k
      map_zero' := by simp
      map_add' := fun a b => add_mul a b k }

/-- Morphism from `ℤ` into degree zero of the Čech nerve of `ℤ ↠ ZMod 2` sending `1 ↦ k`. -/
noncomputable def cechVertexInt (k : ℤ) :
    AddCommGrpCat.of ℤ ⟶ (Arrow.mk reduction).cechNerve.obj (op ⦋0⦌) :=
  mulIntHom k ≫ WidePullback.lift (arrows := fun _ : Fin 1 => (Arrow.mk reduction).hom)
    reduction (fun _ => 𝟙 _) (by simp)

/-- Moving positive check on the non-degenerate Čech nerve of `ℤ ↠ ZMod 2`: the degree-zero
morphisms `cechVertexInt 3` and `cechVertexInt 1` are distinct yet lie in the same non-zero fiber
over `ZMod 2`, `Hom(ℤ, -)` preserves the Čech colimit cocone, and
`exists_reflexivePair_lift_of_projective` produces a single degree-one Čech morphism realizing both
distinct faces simultaneously. -/
theorem moving_lift_on_cechNerve_reduction :
    cechVertexInt 3 ≠ cechVertexInt 1 ∧
      cechVertexInt 3 ≫ (HigherToposTheory.faceCofork (cechCocone (Arrow.mk reduction))).π =
        cechVertexInt 1 ≫ (HigherToposTheory.faceCofork (cechCocone (Arrow.mk reduction))).π ∧
      Nonempty (IsColimit ((coyoneda.obj (op (AddCommGrpCat.of ℤ))).mapCocone
        (cechCocone (Arrow.mk reduction)))) ∧
      ∃ h : AddCommGrpCat.of ℤ ⟶ (Arrow.mk reduction).cechNerve.obj (op ⦋1⦌),
        h ≫ (Arrow.mk reduction).cechNerve.δ (n := 0) 1 = cechVertexInt 3 ∧
          h ≫ (Arrow.mk reduction).cechNerve.δ (n := 0) 0 = cechVertexInt 1 := by
  have hne : cechVertexInt 3 ≠ cechVertexInt 1 := by
    intro h
    have hπ := congrArg (fun φ => φ ≫ WidePullback.π (fun _ : Fin 1 => (Arrow.mk reduction).hom) 0) h
    simp only [cechVertexInt, Category.assoc, WidePullback.lift_π, Category.comp_id] at hπ
    have h1 := congrArg (fun φ : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => φ (1 : ℤ)) hπ
    change (3 : ℤ) = 1 at h1
    omega
  have hfib :
      cechVertexInt 3 ≫ (HigherToposTheory.faceCofork (cechCocone (Arrow.mk reduction))).π =
        cechVertexInt 1 ≫ (HigherToposTheory.faceCofork (cechCocone (Arrow.mk reduction))).π := by
    change (mulIntHom 3 ≫ WidePullback.lift _ _ _) ≫
        WidePullback.base (fun _ : Fin 1 => (Arrow.mk reduction).hom) =
      (mulIntHom 1 ≫ WidePullback.lift _ _ _) ≫
        WidePullback.base (fun _ : Fin 1 => (Arrow.mk reduction).hom)
    rw [Category.assoc, Category.assoc, WidePullback.lift_base]
    apply ConcreteCategory.hom_ext
    intro (n : ℤ)
    change ((n * 3 : ℤ) : ZMod 2) = ((n * 1 : ℤ) : ZMod 2)
    have hsub : ((n * 3 : ℤ) : ZMod 2) - ((n * 1 : ℤ) : ZMod 2) = 0 := by
      rw [← Int.cast_sub, show n * 3 - n * 1 = (2 : ℤ) * n by omega, Int.cast_mul,
        show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul]
    exact sub_eq_zero.1 hsub
  let _ : EffectiveEpi (Arrow.mk reduction).hom := effectiveEpi_reduction
  let _ : Projective (AddCommGrpCat.of ℤ) := projective_int
  let _ := preservesSimplicialColimits_of_projective (AddCommGrpCat.of ℤ)
  let hc : IsColimit (cechCocone (Arrow.mk reduction)) :=
    isColimitCechCocone (Arrow.mk reduction)
  have hmap : Nonempty (IsColimit ((coyoneda.obj (op (AddCommGrpCat.of ℤ))).mapCocone
      (cechCocone (Arrow.mk reduction)))) :=
    ⟨isColimitOfPreserves (coyoneda.obj (op (AddCommGrpCat.of ℤ))) hc⟩
  obtain ⟨hcFace⟩ :=
    (HigherToposTheory.nonempty_isColimit_iff_faceCofork (cechCocone (Arrow.mk reduction))).1 ⟨hc⟩
  let _ := HigherToposTheory.isReflexivePair_faces (Arrow.mk reduction).cechNerve
  exact ⟨hne, hfib, hmap, exists_reflexivePair_lift_of_projective hcFace hfib⟩

/-- Every homomorphism `ZMod 2 ⟶ ℤ` in `AddCommGrpCat.{0}` is zero. -/
theorem hom_zmod_two_int_eq_zero (g : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of ℤ) :
    g = 0 := by
  apply ConcreteCategory.hom_ext
  intro (x : ZMod 2)
  have h : (2 : ℤ) • (g x : ℤ) = 0 := by
    rw [← map_zsmul g.hom, show (2 : ℤ) • x = 0 from by
      rw [zsmul_eq_mul]
      exact (show ((2 : ℤ) : ZMod 2) = 0 from rfl) ▸ zero_mul x, map_zero]
  exact smul_eq_zero.1 h |>.resolve_left (by decide : (2 : ℤ) ≠ 0)

/-- Every morphism from `ZMod 2` into any degree of the Čech nerve of `ℤ ↠ ZMod 2` vanishes upon
postcomposition with the Čech augmentation leg. -/
theorem cechCocone_leg_comp_zmod_two_eq_zero (j : SimplexCategoryᵒᵖ)
    (g : AddCommGrpCat.of (ZMod 2) ⟶ (Arrow.mk reduction).cechNerve.obj j) :
    g ≫ (cechCocone (Arrow.mk reduction)).ι.app j = 0 := by
  change g ≫ WidePullback.base (fun _ : Fin (j.unop.len + 1) => (Arrow.mk reduction).hom) = 0
  rw [← WidePullback.π_arrow (fun _ : Fin (j.unop.len + 1) => (Arrow.mk reduction).hom) 0,
    ← Category.assoc, hom_zmod_two_int_eq_zero (g ≫ WidePullback.π _ 0), zero_comp]

/-- Explicit failure of colimit preservation for `P = ZMod 2` on the Čech nerve of `ℤ ↠ ZMod 2`:
`𝟙 (ZMod 2)` is outside the joint image of the mapped Čech cocone legs. -/
theorem not_isColimit_mapCocone_zmod_two :
    ¬ Nonempty (IsColimit ((coyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))).mapCocone
        (cechCocone (Arrow.mk reduction)))) := by
  rintro ⟨hc⟩
  obtain ⟨j, g, hg⟩ :=
    Types.jointly_surjective_of_isColimit hc (𝟙 (AddCommGrpCat.of (ZMod 2)))
  change g ≫ (cechCocone (Arrow.mk reduction)).ι.app j = 𝟙 (AddCommGrpCat.of (ZMod 2)) at hg
  rw [cechCocone_leg_comp_zmod_two_eq_zero j g] at hg
  have h1 := congrArg (fun φ : AddCommGrpCat.of (ZMod 2) ⟶ AddCommGrpCat.of (ZMod 2) => φ 1) hg
  change (0 : ZMod 2) = 1 at h1
  exact absurd h1 (by decide)

/-- `coyoneda.obj (op ↧(ZMod 2))` fails to preserve the colimit of `(Arrow.mk reduction).cechNerve`,
hence fails `PreservesColimitsOfShape SimplexCategoryᵒᵖ`, `Projective`, and `PreservesHomology`. -/
theorem zmod_two_counterexample :
    ¬ PreservesColimit (Arrow.mk reduction).cechNerve
        (coyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))) ∧
      ¬ PreservesColimitsOfShape SimplexCategoryᵒᵖ
        (coyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))) ∧
      ¬ Projective (AddCommGrpCat.of (ZMod 2)) ∧
      ¬ (preadditiveCoyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))).PreservesHomology := by
  let _ : EffectiveEpi (Arrow.mk reduction).hom := effectiveEpi_reduction
  have hnotCech : ¬ PreservesColimit (Arrow.mk reduction).cechNerve
      (coyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))) := by
    intro hpres
    exact not_isColimit_mapCocone_zmod_two
      ⟨isColimitOfPreserves (coyoneda.obj (op (AddCommGrpCat.of (ZMod 2))))
        (isColimitCechCocone (Arrow.mk reduction))⟩
  have hnotShape : ¬ PreservesColimitsOfShape SimplexCategoryᵒᵖ
      (coyoneda.obj (op (AddCommGrpCat.of (ZMod 2)))) := fun _ => hnotCech inferInstance
  exact ⟨hnotCech, hnotShape,
    fun hP => hnotShape ((projective_iff_preservesSimplicialColimits _).1 hP),
    fun hH => hnotShape
      ((preservesHomology_preadditiveCoyoneda_iff_preservesSimplicialColimits _).1 hH)⟩

end CechModTwoWitnesses

section AbComparison

/-- Connection with `AddCommGrpCat`: `projective_iff_preservesSimplicialColimits` specializes directly
to `AddCommGrpCat.{u}`, and `AddCommGrpCat.coyonedaObjIsoForget` transports preservation from
`ULift.{u} ℤ` to `forget AddCommGrpCat.{u}` at every universe `u`. -/
theorem addCommGrpCat_specialization_and_forget (P : AddCommGrpCat.{u}) :
    (Projective P ↔ PreservesColimitsOfShape SimplexCategoryᵒᵖ (coyoneda.obj (op P))) ∧
      PreservesColimitsOfShape SimplexCategoryᵒᵖ
        (coyoneda.obj (op (AddCommGrpCat.of (ULift.{u} ℤ)))) ∧
      PreservesColimitsOfShape SimplexCategoryᵒᵖ (forget AddCommGrpCat.{u}) := by
  let _ : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) := projective_addCommGrpCat_ulift_int.{u}
  exact ⟨projective_iff_preservesSimplicialColimits P,
    preservesSimplicialColimits_of_projective (AddCommGrpCat.of (ULift.{u} ℤ)),
    preservesSimplicialColimits_forget_addCommGrpCat.{u}⟩

end AbComparison

section NonReflexiveSharpness

/-- First non-reflexive map `(x, y) ↦ (x, 2 * y)` on `ℤ × ℤ`. -/
def nonReflD₀ : ℤ × ℤ →+ ℤ × ℤ where
  toFun b := (b.1, 2 * b.2)
  map_zero' := rfl
  map_add' a b := by
    apply Prod.ext
    · rfl
    · change 2 * (a.2 + b.2) = 2 * a.2 + 2 * b.2
      omega

/-- Second non-reflexive map `(x, y) ↦ (x, 3 * y)` on `ℤ × ℤ`. -/
def nonReflD₁ : ℤ × ℤ →+ ℤ × ℤ where
  toFun b := (b.1, 3 * b.2)
  map_zero' := rfl
  map_add' a b := by
    apply Prod.ext
    · rfl
    · change 3 * (a.2 + b.2) = 3 * a.2 + 3 * b.2
      omega

/-- First projection `ℤ × ℤ →+ ℤ`, which is surjective and exact on `nonReflD₀ - nonReflD₁`. -/
abbrev fstProjHom : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ

theorem nonRefl_difference_exact_and_surjective :
    Function.Surjective fstProjHom ∧
      (∀ b : ℤ × ℤ, fstProjHom b = 0 ↔ ∃ a : ℤ × ℤ, (nonReflD₀ - nonReflD₁) a = b) ∧
      ¬ ∃ s : ℤ × ℤ → ℤ × ℤ, ∀ b, nonReflD₀ (s b) = b := by
  refine ⟨fun z => ⟨(z, 0), rfl⟩, fun b => ⟨fun h => ⟨(0, -b.2), ?_⟩, ?_⟩, ?_⟩
  · apply Prod.ext
    · change (0 : ℤ) - 0 = b.1
      change b.1 = 0 at h
      omega
    · change 2 * (-b.2) - 3 * (-b.2) = b.2
      omega
  · rintro ⟨a, ha⟩
    have hh := congrArg Prod.fst ha
    change a.1 - a.1 = b.1 at hh
    change b.1 = 0
    omega
  · rintro ⟨s, hs⟩
    have hh := congrArg Prod.snd (hs (0, 1))
    change 2 * (s (0, 1)).2 = 1 at hh
    omega

/-- Underlying `Type 0` cofork of `(nonReflD₀, nonReflD₁)` with leg `fstProjHom`. -/
def nonReflUnderlyingCofork :
    Cofork (↾(nonReflD₀ : ℤ × ℤ → ℤ × ℤ)) (↾(nonReflD₁ : ℤ × ℤ → ℤ × ℤ)) :=
  Cofork.ofπ (↾(fstProjHom : ℤ × ℤ → ℤ)) (ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- Without reflexivity, even difference-exactness and surjectivity of the additive cokernel map
do not make the underlying `Type 0` cofork colimiting. -/
theorem not_isColimit_nonReflUnderlyingCofork :
    ¬ Nonempty (IsColimit nonReflUnderlyingCofork) := by
  rintro ⟨hc⟩
  let obs : ℤ × ℤ → Bool := fun b => decide (b.2 = 1)
  have hobs : ∀ a : ℤ × ℤ, obs (nonReflD₀ a) = obs (nonReflD₁ a) := by
    intro a
    have h₀ : 2 * a.2 ≠ 1 := by omega
    have h₁ : 3 * a.2 ≠ 1 := by omega
    change decide (2 * a.2 = 1) = decide (3 * a.2 = 1)
    simp [h₀, h₁]
  let obsCofork : Cofork (↾(nonReflD₀ : ℤ × ℤ → ℤ × ℤ)) (↾(nonReflD₁ : ℤ × ℤ → ℤ × ℤ)) :=
    Cofork.ofπ (↾obs) (ConcreteCategory.hom_ext _ _ hobs)
  have fac := Cofork.IsColimit.π_desc (t := obsCofork) hc
  have h1 := ConcreteCategory.congr_hom fac ((0, 1) : ℤ × ℤ)
  have h0 := ConcreteCategory.congr_hom fac ((0, 0) : ℤ × ℤ)
  change hc.desc obsCofork (fstProjHom (0, 1)) = obs (0, 1) at h1
  change hc.desc obsCofork (fstProjHom (0, 0)) = obs (0, 0) at h0
  have hsame : fstProjHom (0, 1) = fstProjHom (0, 0) := rfl
  rw [hsame] at h1
  have heq : obs (0, 1) = obs (0, 0) := h1.symm.trans h0
  exact absurd heq (by decide)

end NonReflexiveSharpness

section NonAbelianSplitEpi

/-- Non-injective split epimorphism `Bool × Bool ⟶ Bool` in `Type 0`, exercising `isColimitCechCocone`
outside abelian categories on fibers with more than one point. -/
abbrev boolFst : (Bool × Bool) ⟶ Bool := TypeCat.ofHom Prod.fst

theorem isColimitCechCocone_boolFst_and_not_injective :
    Nonempty (IsColimit (cechCocone (Arrow.mk boolFst))) ∧
      ¬ Function.Injective (fun t : Bool × Bool => boolFst t) := by
  refine ⟨?_, ?_⟩
  · have hsplit : IsSplitEpi boolFst := ⟨⟨TypeCat.ofHom (fun b => (b, false)), rfl⟩⟩
    let _ : EffectiveEpi (Arrow.mk boolFst).hom :=
      show EffectiveEpi boolFst from inferInstance
    exact ⟨isColimitCechCocone (Arrow.mk boolFst)⟩
  · intro hinj
    have heq := @hinj (false, false) (false, true) rfl
    cases heq

end NonAbelianSplitEpi

end HigherToposTheory.Examples.AbelianSimplicialProjectivity
