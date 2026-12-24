module

public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
public import HigherToposTheory.Chapter5.PresentableSubcategories
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Intersections of accessible subcategories

[HTT Proposition 5.4.7.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470)
(April 2017, printed p. 452). For a small family of accessible subcategories
`Dα` of an accessible ∞-category `C`, the intersection `⋂ Dα` is an accessible
subcategory of `C`.

The printed proof forms the square

```
⋂ Dα ──i₀──▶ C
  │          │ diagonal
  ▼          ▼
∏ Dα ──∏ i──▶ C^A
```

and applies Lemma 5.4.7.2 (products) and Proposition 5.4.6.6 (Joyal homotopy
pullbacks). Both are `planned` rows on the Book base. They enter here as the
explicit hypotheses `AccessibleProductsStatement` and
`AccessibleJoyalPullbackStatement`, which state the printed results in the
vocabulary of `IsAccessibleQuasicategory` and `IsSmallKappaContinuous`. The
second one records the target correction of source erratum Hub #3053.

The square is a strict pullback, and it is Joyal homotopy Cartesian when every
`Dα` is closed under equivalence in `C`: the inclusion of such a full
subcategory is then a categorical fibration, and so is the product of these
inclusions. That repleteness is an explicit hypothesis of the main theorem, and it is a
correction of the printed statement, not a convention of HTT. HTT defines subcategories
through subcategories of the homotopy category (§1.2.11), which need not be closed under
equivalence, and it says "stable under equivalence" explicitly where it needs this (for
example in the definition of strongly reflective subcategories, printed p. 483).
Without repleteness the printed statement fails. Take `C` the ∞-category of sets, and let
`D₁` and `D₂` omit two complementary nonempty classes of sets of cardinality
`ℵ₁`. Each of them meets every isomorphism class, so its inclusion is an
equivalence. Their intersection consists of the sets whose cardinality is not
`ℵ₁`, and it is not closed under `κ`-filtered colimits in `C` for any `κ`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-! ### Definitions 5.4.2.5 and 5.4.7.8 -/

/-- [HTT Definition 5.4.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=469).
The full subcategory of `C` on the objects satisfying `P` is an accessible
subcategory if it is accessible and its inclusion into `C` is accessible. -/
def IsAccessibleFullSubcategory (C : SSet.{v}) (P : ObjectProperty C.HomotopyCategory) :
    Prop :=
  IsAccessibleQuasicategory.{u, v} (fullSubcategory C P : SSet.{v}) ∧
    IsAccessibleFunctor.{u} (fullSubcategory C P).ι

/-! ### The planned inputs, stated as printed -/

/-- The printed statement of
[HTT Lemma 5.4.7.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467)
(printed p. 449). The product of a `u`-small family of accessible ∞-categories
is accessible. A functor from an accessible ∞-category into the product is
accessible if and only if each of its components is accessible. -/
def AccessibleProductsStatement [UnivLE.{u, v}] : Prop :=
  ∀ (A : Type u) (X : A → SSet.{v}), (∀ a, IsAccessibleQuasicategory.{u, v} (X a)) →
    IsAccessibleQuasicategory.{u, v} (∏ᶜ X) ∧
      ∀ (D : SSet.{v}), IsAccessibleQuasicategory.{u, v} D → ∀ F : D ⟶ ∏ᶜ X,
        (IsAccessibleFunctor.{u} F ↔ ∀ a, IsAccessibleFunctor.{u} (F ≫ Pi.π X a))

/-- The printed statement of
[HTT Proposition 5.4.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=465)
(printed p. 447), with the functor tested against the pullback as corrected in
source erratum Hub #3053. For a Joyal homotopy Cartesian square of ∞-categories
with `X`, `B`, `Y` accessible and `p`, `q` accessible, the corner `P` is
accessible. A functor from an accessible ∞-category into `P` is accessible
exactly when its composites with both projections are accessible. -/
def AccessibleJoyalPullbackStatement : Prop :=
  ∀ {P X B Y : SSet.{v}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory]
    [Y.Quasicategory] {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y},
    IsJoyalHomotopyCartesian a b p q →
    IsAccessibleQuasicategory.{u, v} X → IsAccessibleQuasicategory.{u, v} B →
    IsAccessibleQuasicategory.{u, v} Y → IsAccessibleFunctor.{u} p →
    IsAccessibleFunctor.{u} q →
    IsAccessibleQuasicategory.{u, v} P ∧
      ∀ (C : SSet.{v}), IsAccessibleQuasicategory.{u, v} C → ∀ f : C ⟶ P,
        (IsAccessibleFunctor.{u} f ↔
          IsAccessibleFunctor.{u} (f ≫ a) ∧ IsAccessibleFunctor.{u} (f ≫ b))

/-! ### Elementary closure of accessible functors -/

/-- The identity of an accessible ∞-category is accessible. -/
theorem IsAccessibleQuasicategory.isAccessibleFunctor_id {C : SSet.{v}}
    (hC : IsAccessibleQuasicategory.{u, v} C) : IsAccessibleFunctor.{u} (𝟙 C) := by
  obtain ⟨_, κ, hκ, -⟩ := hC
  exact ⟨κ, hκ, hκ.quasicategory, fun {K} _ _ c hc ↦
    (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩

/-! ### The intersection square -/

section Square

variable {C : SSet.{v}} {A : Type u} (P : A → ObjectProperty C.HomotopyCategory)

/-- The full subcategory spanned by the objects in every `Dα`. -/
abbrev intersectionSubcategory : C.Subcomplex :=
  fullSubcategory C (fun x ↦ ∀ a, P a x)

/-- The intersection lies in each `Dα`. -/
theorem intersectionSubcategory_le (a : A) :
    intersectionSubcategory P ≤ fullSubcategory C (P a) := by
  intro d x hx v
  exact hx v a

/-- The product `∏ Dα` of the full subcategories. -/
noncomputable abbrev intersectionFactorsProduct [UnivLE.{u, v}] : SSet.{v} :=
  ∏ᶜ fun a ↦ (fullSubcategory C (P a) : SSet.{v})

/-- The product of the inclusions `∏ Dα ⟶ C^A`. -/
noncomputable abbrev intersectionProductInclusion [UnivLE.{u, v}] : intersectionFactorsProduct P ⟶ ∏ᶜ fun _ : A ↦ C :=
  Limits.Pi.map fun a ↦ (fullSubcategory C (P a)).ι

/-- The diagonal `C ⟶ C^A`. -/
noncomputable abbrev intersectionDiagonal [UnivLE.{u, v}] : C ⟶ ∏ᶜ fun _ : A ↦ C :=
  Pi.lift fun _ ↦ 𝟙 C

/-- The map `⋂ Dα ⟶ ∏ Dα` with components the inclusions into each `Dα`. -/
noncomputable abbrev intersectionToProduct [UnivLE.{u, v}] :
    (intersectionSubcategory P : SSet.{v}) ⟶ intersectionFactorsProduct P :=
  Pi.lift fun a ↦ Subcomplex.homOfLE (intersectionSubcategory_le P a)

@[reassoc (attr := simp)]
theorem intersectionToProduct_π_ι [UnivLE.{u, v}] (a : A) :
    intersectionToProduct P ≫ Pi.π _ a ≫ (fullSubcategory C (P a)).ι =
      (intersectionSubcategory P).ι := by
  rw [Pi.lift_comp_π_assoc, Subcomplex.homOfLE_ι]

/-- The printed square is a strict pullback: a simplex of `C` whose image under
the diagonal lies in `∏ Dα` has every vertex in every `Dα`. -/
theorem isPullback_intersection [UnivLE.{u, v}] :
    IsPullback (intersectionToProduct P) (intersectionSubcategory P).ι
      (intersectionProductInclusion P) (intersectionDiagonal (A := A) (C := C)) := by
  have hw : intersectionToProduct P ≫ intersectionProductInclusion P =
      (intersectionSubcategory P).ι ≫ intersectionDiagonal := by
    apply Pi.hom_ext
    intro a
    simp [intersectionProductInclusion, intersectionDiagonal]
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ?lift) ?fst ?snd ?uniq⟩⟩
  case lift =>
    refine Subcomplex.lift s.snd ?_
    intro d x hx
    obtain ⟨y, rfl⟩ := hx
    intro v a
    have h := congrArg (fun f ↦ f ≫ Pi.π (fun _ : A ↦ C) a) s.condition
    simp only [intersectionProductInclusion, intersectionDiagonal, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π,
      Category.comp_id] at h
    rw [← h]
    exact (((Pi.π _ a : intersectionFactorsProduct P ⟶ _)).app d (s.fst.app d y)).property v
  case snd =>
    intro s
    exact Subcomplex.lift_ι _ _
  case fst =>
    intro s
    apply Pi.hom_ext
    intro a
    rw [← cancel_mono (fullSubcategory C (P a)).ι]
    simp only [Category.assoc, intersectionToProduct_π_ι]
    have h := congrArg (fun f ↦ f ≫ Pi.π (fun _ : A ↦ C) a) s.condition
    simp only [intersectionProductInclusion, intersectionDiagonal, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π,
      Category.comp_id] at h
    exact h.symm
  case uniq =>
    intro s m _ hm
    rw [← cancel_mono (intersectionSubcategory P).ι]
    exact hm.trans (Subcomplex.lift_ι _ _).symm

/-- When every `Dα` is closed under equivalence, the product of the inclusions is a
categorical fibration, so the printed square is Joyal homotopy Cartesian. -/
theorem isJoyalHomotopyCartesian_intersection [UnivLE.{u, v}] [C.Quasicategory]
    [∀ a, (P a).IsClosedUnderIsomorphisms] :
    IsJoyalHomotopyCartesian (intersectionToProduct P) (intersectionSubcategory P).ι
      (intersectionProductInclusion P) (intersectionDiagonal (A := A) (C := C)) := by
  apply IsJoyalHomotopyCartesian.of_isPullback (isPullback_intersection P)
  intro X Y i hi
  have := fun a ↦ categoricalFibrations_fullSubcategory (P a)
    (fun e h ↦ (P a).prop_of_iso e h) i hi
  infer_instance

end Square

/-! ### HTT Proposition 5.4.7.10 -/

/-- **HTT Proposition 5.4.7.10**, for subcategories closed under equivalence.
Let `C` be an accessible ∞-category and `{Dα}` a `u`-small family of accessible
subcategories of `C`, each closed under equivalence. Then `⋂ Dα` is an
accessible subcategory of `C`. The printed inputs Lemma 5.4.7.2 and
Proposition 5.4.6.6 are the hypotheses `hProd` and `hPull`. -/
theorem IsAccessibleFullSubcategory.iInter [UnivLE.{u, v}]
    (hProd : AccessibleProductsStatement.{u, v})
    (hPull : AccessibleJoyalPullbackStatement.{u, v})
    {C : SSet.{v}} [C.Quasicategory] (hC : IsAccessibleQuasicategory.{u, v} C)
    {A : Type u} (P : A → ObjectProperty C.HomotopyCategory)
    [∀ a, (P a).IsClosedUnderIsomorphisms]
    (hP : ∀ a, IsAccessibleFullSubcategory.{u} C (P a)) :
    IsAccessibleFullSubcategory.{u} C (fun x ↦ ∀ a, P a x) := by
  obtain ⟨hD, hDπ⟩ := hProd A (fun a ↦ (fullSubcategory C (P a) : SSet.{v})) (fun a ↦ (hP a).1)
  obtain ⟨hY, hYπ⟩ := hProd A (fun _ ↦ C) (fun _ ↦ hC)
  have hπ : ∀ a, IsAccessibleFunctor.{u}
      (Pi.π (fun a ↦ (fullSubcategory C (P a) : SSet.{v})) a) := by
    intro a
    have h := (hDπ _ hD (𝟙 _)).1 hD.isAccessibleFunctor_id a
    rwa [Category.id_comp] at h
  have hincl : IsAccessibleFunctor.{u} (intersectionProductInclusion P) := by
    refine (hYπ _ hD _).2 fun a ↦ ?_
    simp only [intersectionProductInclusion, Limits.Pi.map_π]
    exact (hπ a).comp (hP a).2
  have hdiag : IsAccessibleFunctor.{u} (intersectionDiagonal (A := A) (C := C)) := by
    refine (hYπ _ hC _).2 fun a ↦ ?_
    simp only [intersectionDiagonal, Pi.lift_comp_π]
    exact hC.isAccessibleFunctor_id
  have hDq : (intersectionFactorsProduct P).Quasicategory := hD.2.choose_spec.1.quasicategory
  have hYq : (∏ᶜ fun _ : A ↦ C).Quasicategory := hY.2.choose_spec.1.quasicategory
  obtain ⟨hI, hIf⟩ := hPull (isJoyalHomotopyCartesian_intersection P) hD hC hY hincl hdiag
  refine ⟨hI, ?_⟩
  have h := ((hIf _ hI (𝟙 _)).1 hI.isAccessibleFunctor_id).2
  rwa [Category.id_comp] at h

end HigherToposTheory
