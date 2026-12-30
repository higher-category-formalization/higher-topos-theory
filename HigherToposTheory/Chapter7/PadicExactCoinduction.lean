module

public import HigherToposTheory.Chapter7.WielandExactPoint
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Exact coinduction of discrete p-adic coefficients

For the actual small discrete integral coefficient category of the p-adic
group, Mathlib's original coinduction preserves discreteness and continuous
orbit maps. Its invariant elements are the orbit functions of the original
coefficient group. It also preserves exactness on the underlying coefficient
groups. These facts prepare the comparison of actual continuous cohomology
with ordinary sheaf cohomology in HTT Warning 7.2.2.31 (April 2017, printed
p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite TopRep ContRepresentation

universe u v

namespace HigherToposTheory.WielandProfiniteSite

/-- For a compact domain and a discrete additive topological group as target,
the native compact-open space of continuous maps is discrete. -/
theorem discreteTopology_continuousMap_of_compact (X : Type u) (M : Type v)
    [TopologicalSpace X] [CompactSpace X] [AddGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [IsTopologicalAddGroup C(X, M)] [DiscreteTopology M] : DiscreteTopology C(X, M) := by
  apply discreteTopology_iff_isOpen_singleton_zero.2
  have he : {f : C(X, M) | Set.range f ⊆ ({0} : Set M)} = {0} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.range_subset_iff]
    constructor
    · intro hf
      exact ContinuousMap.ext fun x => hf x
    · rintro rfl x
      rfl
  rw [← he]
  exact ContinuousMap.isOpen_setOfPred_range_subset (isOpen_discrete _)

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]

/-- The native coinduced representation remains discrete with continuous
orbit maps. The joint action is continuous because the original coefficients
are discrete and each original orbit map is continuous. -/
theorem discreteIntegralCoind_property (A : DiscreteIntegralRep p) :
    discreteIntegralRepProperty p A.obj.coind₁ := by
  let : DiscreteTopology A.obj := A.property.1
  refine ⟨discreteTopology_continuousMap_of_compact (PG p) A.obj, ?_⟩
  intro f
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun q : ℤ_[p] × PG p =>
    A.obj.ρ (Multiplicative.ofAdd q.1) (f ((Multiplicative.ofAdd q.1)⁻¹ * q.2))
  have hAct : Continuous (fun q : ℤ_[p] × A.obj => A.obj.ρ (Multiplicative.ofAdd q.1) q.2) :=
    continuous_prod_of_discrete_right.mpr A.property.2
  have hAdd : Continuous (Multiplicative.ofAdd : ℤ_[p] → PG p) := continuous_id
  exact hAct.comp (continuous_fst.prodMk
    (f.continuous.comp (((hAdd.comp continuous_fst).inv).mul continuous_snd)))

/-- The actual coinduction functor restricted to the existing discrete
integral coefficient category. -/
abbrev discreteIntegralCoind₁ (p : ℕ) [Fact p.Prime] : DiscreteIntegralRep p ⥤ DiscreteIntegralRep p :=
  ObjectProperty.lift (discreteIntegralRepProperty p)
    ((discreteIntegralRepProperty p).ι ⋙ TopRep.coind₁Functor ℤ (PG p))
    discreteIntegralCoind_property

/-- The native coinduction map is pointwise the original coefficient map. -/
@[simp]
theorem discreteIntegralCoind₁_map_apply {A B : DiscreteIntegralRep p} (f : A ⟶ B)
    (σ : C(PG p, A.obj)) (g : PG p) :
    (show C(PG p, B.obj) from ((discreteIntegralCoind₁ p).map f).hom.hom σ) g =
      f.hom.hom (σ g) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The invariant group of the native coinduced coefficient is additively
isomorphic to the original coefficient, by evaluation at the identity. -/
def discreteIntegralCoindInvariantEvaluation (A : DiscreteIntegralRep p) :
    TopRep.invariants A.obj.coind₁ ≃+ A.obj where
  toFun f := f.val 1
  invFun x := ⟨⟨fun g : PG p => A.obj.ρ g x, A.property.2 x⟩, by
    intro g
    ext h
    change A.obj.ρ g (A.obj.ρ (g⁻¹ * h) x) = A.obj.ρ h x
    simp⟩
  left_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    have he := congrArg (fun f : C(PG p, A.obj) => f g) (f.property g)
    change A.obj.ρ g (f.val (g⁻¹ * g)) = f.val g at he
    rwa [inv_mul_cancel] at he
  right_inv x := by change A.obj.ρ 1 x = x; rw [map_one, one_apply_eq_self]
  map_add' _ _ := rfl

@[simp]
theorem discreteIntegralCoindInvariantEvaluation_apply (A : DiscreteIntegralRep p)
    (f : TopRep.invariants A.obj.coind₁) :
    discreteIntegralCoindInvariantEvaluation A f = f.val 1 := rfl

/-- Restriction of coinduction retains the native additivity of coinduced maps. -/
instance discreteIntegralCoind₁_additive (p : ℕ) [Fact p.Prime] :
    (discreteIntegralCoind₁ p).Additive where
  map_add {A B} f g := by
    apply ObjectProperty.hom_ext
    exact (TopRep.coind₁Functor ℤ (PG p)).map_add

/-- The underlying abelian coefficient functor is additive. -/
instance discreteIntegralUnderlyingAbelian_additive (p : ℕ) [Fact p.Prime] :
    (discreteIntegralUnderlyingAbelian p).Additive where
  map_add {A B} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of invariants of coinduction at the identity is natural in
the original discrete coefficient representation. -/
def discreteIntegralCoindInvariantIso (p : ℕ) [Fact p.Prime] :
    discreteIntegralCoind₁ p ⋙ (discreteIntegralRepProperty p).ι ⋙
      TopRep.invariantsFunctor ℤ (PG p) ⋙
      forget₂ (TopModuleCat.{0} ℤ) (ModuleCat.{0} ℤ) ⋙
      forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0} ≅ discreteIntegralUnderlyingAbelian p :=
  NatIso.ofComponents (fun A => (discreteIntegralCoindInvariantEvaluation A).toAddCommGrpIso)
    (by intro A B f; ext x; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Applying the native coinduction and forgetting the action preserves a
short exact sequence of the original underlying discrete coefficient groups.
Continuous lifts are obtained by choosing lifts on the discrete coefficient
group and composing with the given continuous function. -/
theorem discreteIntegralCoind₁_underlying_shortExact
    (S : ShortComplex (DiscreteIntegralRep p))
    (hS : (S.map (discreteIntegralUnderlyingAbelian p)).ShortExact) :
    (S.map (discreteIntegralCoind₁ p ⋙ discreteIntegralUnderlyingAbelian p)).ShortExact := by
  classical
  let U := discreteIntegralUnderlyingAbelian p
  let : DiscreteTopology S.X₂.obj := S.X₂.property.1
  let : DiscreteTopology S.X₃.obj := S.X₃.property.1
  have hex : ∀ y : S.X₂.obj, S.g.hom.hom y = 0 → ∃ x : S.X₁.obj, S.f.hom.hom x = y :=
    (ShortComplex.ab_exact_iff _).1 hS.exact
  have hinj : Function.Injective (S.f.hom.hom) :=
    (AddCommGrpCat.mono_iff_injective _).1 hS.mono_f
  have hsurj : Function.Surjective (S.g.hom.hom) :=
    (AddCommGrpCat.epi_iff_surjective _).1 hS.epi_g
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.ab_exact_iff _).2
    intro σ hσ
    change C(PG p, S.X₂.obj) at σ
    have hzero (g : PG p) : S.g.hom.hom (σ g) = 0 := by
      change (discreteIntegralCoind₁ p |>.map S.g).hom.hom σ = 0 at hσ
      have he := congrArg (fun t : C(PG p, S.X₃.obj) => t g) hσ
      exact he
    let lift (y : S.X₂.obj) : S.X₁.obj :=
      if hy : S.g.hom.hom y = 0 then Classical.choose (hex y hy) else 0
    let t : C(PG p, S.X₁.obj) := ⟨lift ∘ σ, continuous_of_discreteTopology.comp σ.continuous⟩
    refine ⟨t, ?_⟩
    change (show C(PG p, S.X₂.obj) from ((discreteIntegralCoind₁ p).map S.f).hom.hom t) = σ
    ext g
    change S.f.hom.hom (lift (σ g)) = σ g
    simp only [lift, hzero g, ↓reduceDIte]
    exact Classical.choose_spec (hex (σ g) (hzero g))
  · apply (AddCommGrpCat.mono_iff_injective _).2
    intro σ τ he
    change C(PG p, S.X₁.obj) at σ τ
    apply ContinuousMap.ext
    intro g
    apply hinj
    exact congrArg (fun t : C(PG p, S.X₂.obj) => t g) he
  · apply (AddCommGrpCat.epi_iff_surjective _).2
    intro σ
    change C(PG p, S.X₃.obj) at σ
    obtain ⟨r, hr⟩ := hsurj.hasRightInverse
    let t : C(PG p, S.X₂.obj) := ⟨r ∘ σ, continuous_of_discreteTopology.comp σ.continuous⟩
    refine ⟨t, ?_⟩
    change (show C(PG p, S.X₃.obj) from ((discreteIntegralCoind₁ p).map S.g).hom.hom t) = σ
    ext g
    exact hr (σ g)

set_option backward.isDefEq.respectTransparency false in
/-- The original fixed-point abelian sheaf functor is additive. -/
instance discreteIntegralToAbelianSheaf_additive (p : ℕ) [Fact p.Prime] :
    (discreteIntegralToAbelianSheaf p).Additive where
  map_add {A B} f g := by
    apply Sheaf.hom_ext
    ext n x
    apply Subtype.ext
    rfl

/-- The explicit inverse coefficient functor is additive by the existing
faithful additive fixed-point equivalence. -/
instance abelianSheafToDiscreteIntegralRep_additive (p : ℕ) [Fact p.Prime] :
    (abelianSheafToDiscreteIntegralRep p).Additive := by
  let : (abelianSheafToDiscreteIntegralRep p ⋙ discreteIntegralToAbelianSheaf p).Additive :=
    Functor.additive_of_iso (discreteIntegralRepEquivAbelianSheaf p).counitIso.symm
  exact Functor.additive_of_comp_faithful _ (discreteIntegralToAbelianSheaf p)

/-- The native coinduced stalk underlying groups of an original short exact
sequence of abelian sheaves again form a short exact sequence. -/
theorem abelianStalkCoindUnderlying_map_shortExact
    (S : ShortComplex (Sheaf (wielandTopology p) AddCommGrpCat.{0})) (hS : S.ShortExact) :
    (S.map (abelianSheafToDiscreteIntegralRep p ⋙ discreteIntegralCoind₁ p ⋙
      discreteIntegralUnderlyingAbelian p)).ShortExact := by
  exact discreteIntegralCoind₁_underlying_shortExact (S.map (abelianSheafToDiscreteIntegralRep p))
    (abelianStalkUnderlyingAbelian_map_shortExact S hS)

end HigherToposTheory.WielandProfiniteSite
