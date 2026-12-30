module

public import HigherToposTheory.Chapter7.BoundedMultiplicativeSeminorms
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.GroupTheory.MonoidLocalization.MonoidWithZero

/-!
# The completed residue field of a bounded multiplicative seminorm

For a bounded multiplicative nonarchimedean seminorm on a commutative ring, we form the
quotient by its prime support, extend the descended faithful norm to the field of fractions,
and complete that normed field. The actual evaluation into this complete normed field
recovers the given seminorm, including its zero locus. The completed norm is nonarchimedean.
This provides the residue-field input to the reverse rational-chart comparison in the
analytic prerequisite to HTT 7.3.6.10 ([Hub #3788](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3788)).
-/

public section

open scoped NNReal nonZeroDivisors

universe u v

namespace HigherToposTheory.BoundedSpectrum

variable {K : Type u} {A : Type v} [Ring K] [CommRing A]
  {ι : K →+* A} {vK : K → ℝ} {N : Control A} (p : Points ι vK N)

/-- The quotient of the original commutative ring by the support of the seminorm. -/
abbrev ResidueRing := A ⧸ ResidueSupport.supportIdeal p.property.1

local instance : (ResidueSupport.supportIdeal p.property.1).IsPrime :=
  ResidueSupport.supportIdeal_isPrime p.property.1

private abbrev residueQuotient : A →+* ResidueRing p := Ideal.Quotient.mk _

private theorem residueDescent :
    ∃! d : ResidueRing p → ℝ, Laws ((residueQuotient p).comp ι) vK d ∧
      (∀ b, d b = 0 ↔ b = 0) ∧ ∀ a, d ((residueQuotient p) a) = p.val a :=
  ResidueSupport.existsUnique_faithful_descent p.property.1 (residueQuotient p)
    Ideal.Quotient.mk_surjective rfl (fun _ => Ideal.Quotient.eq_zero_iff_mem)

private noncomputable def residueValue : ResidueRing p → ℝ :=
  (residueDescent p).exists.choose

private theorem residueLaws : Laws ((residueQuotient p).comp ι) vK (residueValue p) :=
  (residueDescent p).exists.choose_spec.1

private theorem residueValue_zero_iff (x : ResidueRing p) : residueValue p x = 0 ↔ x = 0 :=
  (residueDescent p).exists.choose_spec.2.1 x

private theorem residueValue_quotient (a : A) : residueValue p (residueQuotient p a) = p.val a :=
  (residueDescent p).exists.choose_spec.2.2 a

private noncomputable def residueNNHom : ResidueRing p →*₀ ℝ≥0 := nnHom (residueLaws p)

private theorem residueNNHom_zero_iff (x : ResidueRing p) : residueNNHom p x = 0 ↔ x = 0 := by
  rw [← residueValue_zero_iff p x]
  change residueNNHom p x = 0 ↔ (residueNNHom p x : ℝ) = 0
  exact NNReal.coe_eq_zero.symm

private theorem residueNNHom_den_unit (y : nonZeroDivisors (ResidueRing p)) :
    IsUnit (residueNNHom p y) :=
  isUnit_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp y.property)
    ((residueNNHom_zero_iff p y).mp h))

/-- The actual field of fractions of the residue ring. Its norm is constructed from the
chosen seminorm below, so it has its own type to keep the resulting norm instance unambiguous. -/
@[expose] def ResidueFractionField := FractionRing (ResidueRing p)

private noncomputable def fractionNNHom : FractionRing (ResidueRing p) →*₀ ℝ≥0 :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors (ResidueRing p))
    (FractionRing (ResidueRing p))).lift₀ (residueNNHom p) (residueNNHom_den_unit p)

private theorem fractionNNHom_algebraMap (a : ResidueRing p) :
    fractionNNHom p (algebraMap (ResidueRing p) (FractionRing (ResidueRing p)) a) =
      residueNNHom p a :=
  (IsLocalization.toLocalizationMap (nonZeroDivisors (ResidueRing p))
    (FractionRing (ResidueRing p))).lift_eq (residueNNHom_den_unit p) a

private theorem fractionNNHom_den_pos (y : nonZeroDivisors (ResidueRing p)) :
    0 < fractionNNHom p (algebraMap (ResidueRing p) (FractionRing (ResidueRing p)) y) := by
  rw [fractionNNHom_algebraMap]
  exact pos_of_ne_zero (isUnit_iff_ne_zero.mp (residueNNHom_den_unit p y))

private theorem fractionNNHom_zero_iff (x : FractionRing (ResidueRing p)) :
    fractionNNHom p x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨⟨a, y⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (ResidueRing p)) x
    have hval := congrArg (fractionNNHom p) h
    rw [map_mul, hx, zero_mul, fractionNNHom_algebraMap] at hval
    have hzero := (residueNNHom_zero_iff p a).mp hval.symm
    rw [hzero, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (IsLocalization.map_units (FractionRing (ResidueRing p)) y).ne_zero
  · rintro rfl
    exact map_zero _

private theorem fractionNNHom_ultra (x y : FractionRing (ResidueRing p)) :
    fractionNNHom p (x + y) ≤ max (fractionNNHom p x) (fractionNNHom p y) := by
  obtain ⟨a,b,d,ha,hb⟩ := IsLocalization.surj₂ (nonZeroDivisors (ResidueRing p)) (FractionRing (ResidueRing p)) x y
  let D := algebraMap (ResidueRing p) (FractionRing (ResidueRing p)) d
  have hsum : (x+y)*D = algebraMap (ResidueRing p) (FractionRing (ResidueRing p)) (a+b) := by
    rw [add_mul, ha, hb, map_add]
  have ha' := congrArg (fractionNNHom p) ha
  have hb' := congrArg (fractionNNHom p) hb
  simp only [map_mul, fractionNNHom_algebraMap] at ha' hb'
  apply le_of_mul_le_mul_right _ (fractionNNHom_den_pos p d)
  rw [← map_mul, hsum, fractionNNHom_algebraMap, max_mul_of_nonneg _ _ zero_le]
  simp only [fractionNNHom_algebraMap, ha', hb']
  exact nn_ultra (residueLaws p) a b

private theorem fractionNNHom_neg (x : FractionRing (ResidueRing p)) :
    fractionNNHom p (-x) = fractionNNHom p x := by
  have h : fractionNNHom p (-1) = 1 := by
    have hmap : algebraMap (ResidueRing p) (FractionRing (ResidueRing p)) (-1) = -1 := by simp
    rw [← hmap]
    rw [fractionNNHom_algebraMap]
    apply NNReal.coe_injective
    change residueValue p (-1) = 1
    rw [(residueLaws p).neg, (residueLaws p).one]
  rw [← neg_one_mul, map_mul, h, one_mul]

/-- The ring norm on the actual field of fractions, obtained from the faithful norm on
its residue ring by multiplicative localization. -/
noncomputable def residueFractionRingNorm : RingNorm (FractionRing (ResidueRing p)) where
  toFun x := fractionNNHom p x
  map_zero' := by simp
  add_le' x y := (NNReal.coe_le_coe.2 (fractionNNHom_ultra p x y)).trans
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  neg' x := congrArg NNReal.toReal (fractionNNHom_neg p x)
  mul_le' x y := le_of_eq (by rw [map_mul, NNReal.coe_mul])
  eq_zero_of_map_eq_zero' x hx := (fractionNNHom_zero_iff p x).mp (NNReal.coe_eq_zero.mp hx)

/-- The field of fractions with the norm extending the given point. -/
@[instance_reducible] noncomputable def residueFractionNormedField : NormedField (FractionRing (ResidueRing p)) where
  toField := inferInstance
  toMetricSpace := (residueFractionRingNorm p).toNormedRing.toMetricSpace
  toNorm := (residueFractionRingNorm p).toNormedRing.toNorm
  dist_eq x y := @NormedRing.dist_eq _ (residueFractionRingNorm p).toNormedRing x y
  norm_mul x y := by
    change (fractionNNHom p (x * y) : ℝ) = _
    rw [map_mul, NNReal.coe_mul]
    rfl

noncomputable instance : NormedField (ResidueFractionField p) := residueFractionNormedField p

private theorem fractionNorm_eq (x : ResidueFractionField p) :
    ‖x‖ = (fractionNNHom p x : ℝ) := rfl

private theorem fractionNorm_ultra (x y : ResidueFractionField p) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  change (fractionNNHom p (x + y) : ℝ) ≤ max (fractionNNHom p x : ℝ) (fractionNNHom p y : ℝ)
  exact NNReal.coe_le_coe.mpr (fractionNNHom_ultra p x y)

/-- The completed residue field of the point, with the norm just constructed on its
actual field of fractions. -/
abbrev CompletedResidueField := UniformSpace.Completion (ResidueFractionField p)

/-- Evaluation into the actual completed residue field. -/
noncomputable def residueEvaluation : A →+* CompletedResidueField p :=
  UniformSpace.Completion.coeRingHom.comp
    (show A →+* ResidueFractionField p from
      (algebraMap (ResidueRing p) (FractionRing (ResidueRing p))).comp (residueQuotient p))

/-- The evaluation into the normed completed residue field recovers the input point. -/
@[simp]
theorem norm_residueEvaluation (a : A) : ‖residueEvaluation p a‖ = p.val a := by
  let x : ResidueFractionField p :=
    algebraMap (ResidueRing p) (FractionRing (ResidueRing p)) (residueQuotient p a)
  change ‖(x : CompletedResidueField p)‖ = _
  rw [UniformSpace.Completion.norm_coe, fractionNorm_eq]
  dsimp only [x]
  rw [fractionNNHom_algebraMap]
  exact residueValue_quotient p a

/-- The completed-field evaluation has exactly the zero locus of the original point. -/
@[simp]
theorem residueEvaluation_eq_zero_iff (a : A) : residueEvaluation p a = 0 ↔ p.val a = 0 := by
  rw [← norm_eq_zero, norm_residueEvaluation]

/-- The completion retains the ultrametric inequality of the residue fraction field. -/
theorem completedResidueField_ultra : IsNonarchimedean (norm : CompletedResidueField p → ℝ) := by
  intro x y
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => apply isClosed_le <;> fun_prop
  | ih x y =>
    simpa only [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe] using
      fractionNorm_ultra p x y

end HigherToposTheory.BoundedSpectrum
