module

public import HigherToposTheory.Chapter7.InjectiveResolutionHomology

/-!
# Naturality of the Ext comparison for an injective resolution

The homology map of a cochain map preserves the actual quotient classes of
concrete cycles. For the Hom-complex associated to an injective resolution,
Mathlib's formula `InjectiveResolution.extMk_comp_mk₀` then identifies such
maps with the actual covariant map on Ext.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w
namespace HigherToposTheory.ResolutionGlobalSections

noncomputable section

/-- The actual component map of a cochain map restricted to the kernel of the differential. -/
def cycleRepMap {K L : CochainComplex AddCommGrpCat.{v} ℕ} (φ : K ⟶ L) (n : ℕ)
    (z : ((K.sc n).g.hom).ker) : ((L.sc n).g.hom).ker := by
  refine ⟨φ.f n z.val, ?_⟩
  rw [AddMonoidHom.mem_ker]
  change L.dFrom n (φ.f n z.val) = 0
  have h := ConcreteCategory.congr_hom (φ.comm_from n) z.val
  change L.dFrom n (φ.f n z.val) = φ.next n (K.dFrom n z.val) at h
  rw [h, show K.dFrom n z.val = 0 from z.property, map_zero]

@[simp] theorem cycleRepMap_val {K L : CochainComplex AddCommGrpCat.{v} ℕ}
    (φ : K ⟶ L) (n : ℕ) (z : ((K.sc n).g.hom).ker) :
    (cycleRepMap φ n z).val = φ.f n z.val := rfl

/-- The quotient class of a concrete cycle can also be computed using the stock homology projection. -/
lemma cycleClass_eq_π (K : CochainComplex AddCommGrpCat.{v} ℕ) (n : ℕ)
    (z : ((K.sc n).g.hom).ker) :
    cycleClass K n z = K.homologyπ n ((K.sc n).abCyclesIso.inv z) := by
  exact ConcreteCategory.congr_hom (K.sc n).abLeftHomologyData.π_comp_homologyIso_inv z

/-- The actual homology map sends the class of a concrete cycle to the class of its image. -/
theorem cycleClass_naturality {K L : CochainComplex AddCommGrpCat.{v} ℕ} (φ : K ⟶ L)
    (n : ℕ) (z : ((K.sc n).g.hom).ker) :
    HomologicalComplex.homologyMap φ n (cycleClass K n z) =
      cycleClass L n (cycleRepMap φ n z) := by
  rw [cycleClass_eq_π, cycleClass_eq_π, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply]
  congr 1
  apply (AddCommGrpCat.mono_iff_injective (L.iCycles n)).mp inferInstance
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply]
  change φ.f n ((K.sc n).iCycles ((K.sc n).abCyclesIso.inv z)) =
    (L.sc n).iCycles ((L.sc n).abCyclesIso.inv (cycleRepMap φ n z))
  rw [ShortComplex.abCyclesIso_inv_apply_iCycles, ShortComplex.abCyclesIso_inv_apply_iCycles]
  rfl

/-- Every homology class has a representative in the concrete kernel. -/
theorem cycleClass_surjective (K : CochainComplex AddCommGrpCat.{v} ℕ) (n : ℕ) :
    Function.Surjective (cycleClass K n) :=
  (ConcreteCategory.bijective_of_isIso (K.sc n).abHomologyIso.inv).2.comp
    (QuotientAddGroup.mk'_surjective _)


section ExtNaturality

open CategoryTheory.Abelian Opposite

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {Y Z : C}

/-- The comparison from actual Hom-complex homology to Ext is natural under
maps of injective resolutions extending a morphism of the resolved objects. -/
theorem homologyExtEquiv_naturality (A : C) {I : InjectiveResolution Y}
    {J : InjectiveResolution Z} {f : Y ⟶ Z} (φ : InjectiveResolution.Hom I J f)
    (n : ℕ) (x : (homResolution A I).homology n) :
    homologyExtEquiv A J n
        (HomologicalComplex.homologyMap
          (((preadditiveCoyoneda.obj (op A)).mapHomologicalComplex (ComplexShape.up ℕ)).map
            φ.hom) n x) =
      (homologyExtEquiv A I n x).comp (Ext.mk₀ f) (add_zero n) := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective (homResolution A I) n x
  rw [cycleClass_naturality, homologyExtEquiv_cycleClass, homologyExtEquiv_cycleClass]
  symm
  exact InjectiveResolution.extMk_comp_mk₀ _ _ _ _ φ

end ExtNaturality

end
end HigherToposTheory.ResolutionGlobalSections
