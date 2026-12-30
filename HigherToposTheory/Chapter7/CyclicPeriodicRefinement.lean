module

public import Mathlib.RepresentationTheory.Homological.FiniteCyclic
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.GroupTheory.Coset.Basic

/-!
# The periodic-resolution chain map of a finite cyclic quotient

For the finite cyclic inflation computation needed by HTT Warning 7.2.2.31
(April 2017, printed p. 736 / PDF p. 754), a surjective group homomorphism
sending the chosen generator to the smaller group's generator gives a chain
map between the actual Mathlib periodic projective resolution and the
restriction of the target group's resolution. The degree-`i` map is the
regular quotient map multiplied by `card(ker q)^(i/2)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory BigOperators Rep

universe u v

namespace HigherToposTheory.CyclicPeriodicRefinement

variable {G H : Type u} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]

/-- A sum along a surjective finite group homomorphism is the sum over the target
multiplied by the cardinality of its actual kernel. -/
theorem sum_along_surjective {M : Type v} [AddCommMonoid M]
    (q : G →* H) (hq : Function.Surjective q) (f : H → M) :
    (∑ g : G, f (q g)) = Nat.card q.ker • ∑ h : H, f h := by
  classical
  rw [← Fintype.sum_fiberwise q (fun g ↦ f (q g)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have hc : Fintype.card {g : G // q g = h} = Nat.card q.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hq h)
  calc
    _ = ∑ _ : {g : G // q g = h}, f h := by
      apply Finset.sum_congr rfl
      intro g _
      exact congrArg f g.property
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hc]

variable {R : Type u} [CommRing R]

/-- Restriction of a finite representation along a surjection multiplies the norm
by the kernel cardinality. -/
theorem norm_restrict_eq (q : G →* H) (hq : Function.Surjective q) (A : Rep R H) :
    (Rep.res q A).norm.asHom = Nat.card q.ker • (Rep.resFunctor q).map A.norm.asHom := by
  ext x
  simp only [Rep.nsmul_hom]
  change (Rep.res q A).ρ.norm x = Nat.card q.ker • A.ρ.norm x
  simp only [Representation.norm, LinearMap.sum_apply]
  exact sum_along_surjective q hq (fun h ↦ A.ρ h x)

/-- The genuine regular representation morphism sending a basis element indexed by
`g` to that indexed by `q g`. -/
def regularQuotient (q : G →* H) : leftRegular R G ⟶ Rep.res q (leftRegular R H) :=
  leftRegularHom _ (MonoidAlgebra.single 1 1)

omit [Fintype G] [Fintype H] in
@[simp]
theorem regularQuotient_single (q : G →* H) (g : G) (r : R) :
    (regularQuotient q).hom (MonoidAlgebra.single g r) = MonoidAlgebra.single (q g) r := by
  rw [regularQuotient, leftRegularHom_hom_single]
  simp [Rep.res, Rep.leftRegular]

/-- The norm square for the regular quotient has the kernel-cardinality factor. -/
theorem regularQuotient_norm (q : G →* H) (hq : Function.Surjective q) :
    (leftRegular R G).norm.asHom ≫ regularQuotient q =
      Nat.card q.ker • (regularQuotient q ≫ (Rep.resFunctor q).map (leftRegular R H).norm.asHom) := by
  rw [← Rep.norm_comm, norm_restrict_eq q hq, Preadditive.comp_nsmul]


omit [Fintype G] [Fintype H] in
/-- The generator-minus-identity square commutes with the actual regular quotient. -/
theorem regularQuotient_sub (q : G →* H) (g : G) :
    (applyAsHom (leftRegular R G) g - 𝟙 _) ≫ regularQuotient q =
      regularQuotient q ≫ (Rep.resFunctor q).map (applyAsHom (leftRegular R H) (q g) - 𝟙 _) := by
  rw [Preadditive.sub_comp, Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id, Rep.applyAsHom_comm]
  rfl

omit [Fintype G] [Fintype H] in
/-- The image of a generator under a surjective homomorphism is a generator. -/
theorem generator_image_of_surjective (q : G →* H) (hq : Function.Surjective q) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : ∀ y, y ∈ Subgroup.zpowers (q g) := by
  intro y
  obtain ⟨x, rfl⟩ := hq y
  obtain ⟨i, rfl⟩ := hg x
  exact ⟨i, (map_zpow q g i).symm⟩

/-- The actual periodic refinement chain map between the native cyclic resolutions.
Its degree `i` component is the actual regular quotient multiplied by the
`i/2`-th power of the kernel cardinality. -/
def periodicQuotientMap (q : G →* H) (hq : Function.Surjective q) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (Rep.FiniteCyclicGroup.resolution R g hg).complex ⟶
      ((Rep.resFunctor q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (Rep.FiniteCyclicGroup.resolution R (q g) (generator_image_of_surjective q hq g hg)).complex where
  f i := (Nat.card q.ker) ^ (i / 2) • regularQuotient q
  comm' := by
    rintro i j ⟨rfl⟩
    by_cases he : Even (j + 1)
    · have hz : (j + 1) / 2 = j / 2 + 1 := by
        obtain ⟨t, ht⟩ := he
        omega
      simp only [Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst, dite_eq_ite, ComplexShape.down_Rel, ite_true, he,
        Functor.mapHomologicalComplex_obj_d, hz, pow_succ, Preadditive.nsmul_comp,
        Preadditive.comp_nsmul, regularQuotient_norm q hq, smul_smul]
    · have hz : (j + 1) / 2 = j / 2 := by
        obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp he
        omega
      simp only [Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.chainComplexFunctor,
        HomologicalComplex.alternatingConst, dite_eq_ite, ComplexShape.down_Rel, ite_true, he, ite_false,
        Functor.mapHomologicalComplex_obj_d, hz, Preadditive.nsmul_comp,
        Preadditive.comp_nsmul, regularQuotient_sub q g]

/-- The degreewise component formula for the actual chain map. -/
@[simp]
theorem periodicQuotientMap_f (q : G →* H) (hq : Function.Surjective q) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (i : ℕ) :
    (periodicQuotientMap (R := R) q hq g hg).f i = (Nat.card q.ker) ^ (i / 2) • regularQuotient q := rfl

/-- The actual augmentation is preserved in degree zero. -/
theorem periodicQuotientMap_augmentation (q : G →* H) (hq : Function.Surjective q) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (periodicQuotientMap (R := R) q hq g hg).f 0 ≫
      (Rep.resFunctor q).map ((Rep.FiniteCyclicGroup.resolution R (q g)
        (generator_image_of_surjective q hq g hg)).π.f 0) =
      (Rep.FiniteCyclicGroup.resolution R g hg).π.f 0 := by
  simp only [periodicQuotientMap_f, Nat.zero_div, pow_zero, one_nsmul,
    Rep.FiniteCyclicGroup.resolution, Rep.FiniteCyclicGroup.resolution.π]
  apply (leftRegularHomEquiv _).injective
  change ((regularQuotient q ≫ (Rep.resFunctor q).map
    (leftRegularHom (Rep.trivial R H R) 1)).hom (MonoidAlgebra.single 1 1)) =
      (leftRegularHom (Rep.trivial R G R) 1).hom (MonoidAlgebra.single 1 1)
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  rw [regularQuotient_single, map_one, Rep.resMap_hom_apply, leftRegularHom_hom_single, leftRegularHom_hom_single]
  simp

end HigherToposTheory.CyclicPeriodicRefinement
