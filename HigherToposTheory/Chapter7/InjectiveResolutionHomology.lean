module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Ext via the Hom complex of an injective resolution

The complex obtained by applying the additive covariant representable
functor to the original natural-number-indexed injective resolution
computes `Ext`. The comparison sends an actual cocycle to Mathlib's
`InjectiveResolution.extMk` class.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite CochainComplex CochainComplex.HomComplex

namespace HigherToposTheory.ResolutionGlobalSections

universe u v w

/-- The original Hom complex in nonnegative degrees of a chosen injective resolution. -/
abbrev homResolution {C : Type u} [Category.{v} C] [Abelian C]
    (A : C) {Y : C} (I : InjectiveResolution Y) : CochainComplex AddCommGrpCat.{v} ℕ :=
  ((preadditiveCoyoneda.obj (op A)).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- The homology class of a literal kernel element of the outgoing differential. -/
@[expose] def cycleClass (K : CochainComplex AddCommGrpCat.{v} ℕ) (n : ℕ)
    (z : ((K.sc n).g.hom).ker) : K.homology n :=
  (K.sc n).abHomologyIso.inv (QuotientAddGroup.mk z)

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable (A : C) {Y : C} (I : InjectiveResolution Y)

/-- The degree-zero Ext constructor vanishes exactly when the original cocycle
is zero: there are no degree-minus-one coboundaries in the extended resolution. -/
theorem extMk_zero_degree_eq_zero_iff (f : A ⟶ I.cocomplex.X 0)
    (hf : f ≫ I.cocomplex.d 0 1 = 0) : I.extMk f 1 rfl hf = 0 ↔ f = 0 := by
  constructor
  · intro h
    have he := congrArg (I.extEquivCohomologyClass (X := A) (n := 0)) h
    rw [I.extEquivCohomologyClass_extMk, I.extEquivCohomologyClass_zero,
      CohomologyClass.mk_eq_zero_iff,
      Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (-1) (by decide)] at he
    obtain ⟨g, hg⟩ := he
    have gz : g = 0 := (I.cochainComplex.isZero_of_isStrictlyGE 0 (-1)).eq_of_tgt _ _
    rw [gz, zero_comp] at hg
    have heq : f ≫ (I.cochainComplexXIso (0 : ℤ) 0 rfl).inv = 0 := hg.symm
    rw [← cancel_mono (I.cochainComplexXIso (0 : ℤ) 0 rfl).inv, zero_comp]
    exact heq
  · rintro rfl
    exact I.extMk_zero 1 rfl

omit [HasExt C] in
/-- A kernel element of the actual Hom complex is a morphism killed by the
original differential to the next degree. -/
theorem homResolution_cycle_closed (n : ℕ) (z : (((homResolution A I).sc n).g.hom).ker) :
    (z.1 : A ⟶ I.cocomplex.X n) ≫ I.cocomplex.d n (n + 1) = 0 := by
  have hz := z.2
  change (z.1 : A ⟶ I.cocomplex.X n) ≫ I.cocomplex.d n ((ComplexShape.up ℕ).next n) = 0 at hz
  rw [CochainComplex.next] at hz
  exact hz

private def cycleExt (n : ℕ) : (((homResolution A I).sc n).g.hom).ker →+ Ext.{w} A Y n where
  toFun z := I.extMk (z.1 : A ⟶ I.cocomplex.X n) (n + 1) rfl (homResolution_cycle_closed A I n z)
  map_zero' := I.extMk_zero (n + 1) rfl
  map_add' z z' := (I.add_extMk z.1 z'.1 (n + 1) rfl (homResolution_cycle_closed A I n z)
    (homResolution_cycle_closed A I n z')).symm

private theorem cycleExt_surjective (n : ℕ) : Function.Surjective (cycleExt A I n) := by
  intro α
  obtain ⟨f, hf, he⟩ := I.extMk_surjective α (n + 1) rfl
  refine ⟨⟨f, ?_⟩, he⟩
  change f ≫ I.cocomplex.d n ((ComplexShape.up ℕ).next n) = 0
  rw [CochainComplex.next]
  exact hf

private theorem cycleExt_ker (n : ℕ) :
    ((homResolution A I).sc n).abToCycles.range = (cycleExt A I n).ker := by
  ext z
  change (∃ g, ((homResolution A I).sc n).abToCycles g = z) ↔ cycleExt A I n z = 0
  simp only [Subtype.ext_iff, ShortComplex.abToCycles_apply_coe]
  change (∃ g : A ⟶ I.cocomplex.X ((ComplexShape.up ℕ).prev n),
      g ≫ I.cocomplex.d ((ComplexShape.up ℕ).prev n) n = (z.1 : A ⟶ I.cocomplex.X n)) ↔
    I.extMk (z.1 : A ⟶ I.cocomplex.X n) (n + 1) rfl (homResolution_cycle_closed A I n z) = 0
  cases n with
  | zero =>
    rw [CochainComplex.prev_nat_zero]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      apply (extMk_zero_degree_eq_zero_iff A I z.1 _).2
      exact hg.symm.trans (by simp)
    · intro h
      have hz := (extMk_zero_degree_eq_zero_iff A I z.1 _).1 h
      refine ⟨0, ?_⟩
      rw [zero_comp]
      exact hz.symm
  | succ n =>
    rw [CochainComplex.prev_nat_succ]
    exact (I.extMk_eq_zero_iff z.1 _ rfl _ n rfl).symm

/-- Homology of the original Hom complex computes the stock Ext group. -/
def homologyExtEquiv (n : ℕ) : (homResolution A I).homology n ≃+ Ext.{w} A Y n :=
  ((homResolution A I).sc n).abHomologyIso.addCommGroupIsoToAddEquiv.trans
    (QuotientAddGroup.liftEquiv _ (cycleExt_surjective A I n) (cycleExt_ker A I n))

/-- The comparison on the class of a literal cocycle is the original Ext constructor. -/
theorem homologyExtEquiv_cycleClass (n : ℕ) (z : (((homResolution A I).sc n).g.hom).ker) :
    homologyExtEquiv A I n (cycleClass (homResolution A I) n z) =
      I.extMk (z.1 : A ⟶ I.cocomplex.X n) (n + 1) rfl (homResolution_cycle_closed A I n z) := by
  unfold homologyExtEquiv cycleClass
  rw [AddEquiv.trans_apply]
  change QuotientAddGroup.liftEquiv _ _ _
    (((homResolution A I).sc n).abHomologyIso.hom (((homResolution A I).sc n).abHomologyIso.inv
      (QuotientAddGroup.mk z))) = _
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  rfl

end

end HigherToposTheory.ResolutionGlobalSections
