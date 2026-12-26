module

public import HigherToposTheory.Chapter1.JoyalTerminology
public import HigherToposTheory.Chapter1.JoyalTerminologyComparison
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion

/-!
# Joyal's strong vs. weak categorical equivalences bridged to HTT Definition 1.1.5.14

[HTT Remark 1.1.5.15, printed p. 25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43)
(April 9, 2017) notes that in [44] (André Joyal, *The Theory of Quasi-Categories*,
[Definition 1.20 and Proposition 1.21](https://ncatlab.org/nlab/files/JoyalTheoryOfQuasiCategories.pdf#page=67)),
Joyal uses the term "weak categorical equivalence" (`SSet.categoricalEquivalences`) for what HTT
Definition 1.1.5.14 calls a "categorical equivalence" (`SimplicialMap.IsCategoricalEquivalence`),
and reserves the term "categorical equivalence" (`JoyalTerminology.strong`, invertibility modulo
isomorphism in the homotopy category of the internal hom) for a strictly stronger notion of
equivalence.

## Provenance and Attribution

* `HigherToposTheory/Chapter1/JoyalTerminology.lean` and
  `HigherToposTheory/Chapter1/JoyalTerminologyComparison.lean` (merged via
  [Book PR #1581](https://github.com/higher-category-formalization/higher-topos-theory/pull/1581),
  [Hub #3807](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3807),
  by `@Yonoha` / Keima Akasaka) define `JoyalTerminology.strong`, `SameClass`, and `restrict`,
  prove `strong_iff_all`, `horn_not_right_inverse`, `horn_not_strong`, `weak_of_strong`,
  `strong_iff_weak_on_quasicategories`, and `weak_not_strong_inner` against Shared
  `SSet.categoricalEquivalences`.
* `horn_not_left_inverse` and `not_surjective_restrict_horn` below adapt the opposite-side horn
  obstruction and horn-target non-surjectivity probe constructed by `@Yonoha` in the review on
  [Book PR #1581](https://github.com/higher-category-formalization/higher-topos-theory/pull/1581#pullrequestreview-6473258810)
  (mirrored on
  [Hub #3807](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3807#issuecomment-7979486924)).

## Contents

* Closure of `JoyalTerminology.strong` as a `MorphismProperty SSet.{u}` (`strongMorphismProperty`:
  identities, composition, two-out-of-three, and retracts).
* Direct comparison between `JoyalTerminology.strong`, HTT Definition 1.1.5.14
  (`SimplicialMap.IsCategoricalEquivalence`), Joyal's `τ₁`-equivalence formulation
  (`∀ Q [Q.Quasicategory], (hoFunctor.map ((MonoidalClosed.pre f).app Q)).IsEquivalence`), and
  weak equivalences in the Joyal model structure (`joyalModelCategory`), via HTT Proposition
  2.2.5.8 (`SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences`).
* Agreement of `JoyalTerminology.strong` and `SimplicialMap.IsCategoricalEquivalence` when both
  source and target are quasicategories (`strong_iff_isCategoricalEquivalence_of_quasicategories`).
* Strict separation on general simplicial sets in every inner dimension `n ≥ 2`, `0 < i < n`,
  showing `(horn.{u} n i).ι` is a `SimplicialMap.IsCategoricalEquivalence` yet fails
  `JoyalTerminology.strong` on both sides (`horn_not_right_inverse` and `horn_not_left_inverse`)
  and fails surjectivity of restriction into the horn itself (`not_surjective_restrict_horn`),
  together with `exists_strong_not_isIso` witnessing that `strong` is strictly weaker than
  simplicial isomorphism even between quasicategories (`coherentIso.sourceInclusion`).
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.JoyalTerminology

/-! ### Closure properties of Joyal's strong categorical equivalences -/

/-- Joyal's strong categorical equivalences packaged as a `MorphismProperty` on `SSet.{u}`. -/
@[expose]
def strongMorphismProperty : MorphismProperty SSet.{u} :=
  fun _ _ f ↦ strong f

private abbrev strongTestAt (Q : SSet.{u}) : MorphismProperty SSet.{u} :=
  ((isomorphisms (Type u)).inverseImage
    (MonoidalClosed.internalHom ⋙ (evaluation SSet SSet).obj Q ⋙
      hoFunctor ⋙ isomorphismClasses)).unop

private theorem strongTestAt_iff {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.{u}) :
    strongTestAt Q f ↔
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q)) :=
  CategoryTheory.isIso_iff_bijective _

private theorem strong_iff_forall_strongTestAt {A B : SSet.{u}} (f : A ⟶ B) :
    strong f ↔ ∀ Q : SSet.{u}, strongTestAt Q f := by
  rw [strong_iff_all]
  exact forall_congr' fun Q ↦ (strongTestAt_iff f Q).symm

instance : strongMorphismProperty.{u}.IsMultiplicative where
  id_mem A := (strong_iff_forall_strongTestAt (𝟙 A)).2 fun Q ↦ (strongTestAt Q).id_mem A
  comp_mem f g hf hg := (strong_iff_forall_strongTestAt (f ≫ g)).2 fun Q ↦
    (strongTestAt Q).comp_mem f g
      ((strong_iff_forall_strongTestAt f).1 hf Q)
      ((strong_iff_forall_strongTestAt g).1 hg Q)

instance : strongMorphismProperty.{u}.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg := (strong_iff_forall_strongTestAt f).2 fun Q ↦
    (strongTestAt Q).of_postcomp f g
      ((strong_iff_forall_strongTestAt g).1 hg Q)
      ((strong_iff_forall_strongTestAt (f ≫ g)).1 hfg Q)
  of_precomp f g hf hfg := (strong_iff_forall_strongTestAt g).2 fun Q ↦
    (strongTestAt Q).of_precomp f g
      ((strong_iff_forall_strongTestAt f).1 hf Q)
      ((strong_iff_forall_strongTestAt (f ≫ g)).1 hfg Q)

instance : strongMorphismProperty.{u}.IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} h hg := (strong_iff_forall_strongTestAt f).2 fun Q ↦
    (strongTestAt Q).of_retract h ((strong_iff_forall_strongTestAt g).1 hg Q)

/-- Every identity simplicial map is a strong categorical equivalence. -/
theorem strong_id (X : SSet.{u}) : strong (𝟙 X) :=
  strongMorphismProperty.id_mem X

/-- Strong categorical equivalences are closed under composition. -/
theorem strong_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : strong f) (hg : strong g) : strong (f ≫ g) :=
  strongMorphismProperty.comp_mem f g hf hg

/-- Two-out-of-three for strong categorical equivalences (postcomposition). -/
theorem strong_of_postcomp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hg : strong g) (hfg : strong (f ≫ g)) : strong f :=
  strongMorphismProperty.of_postcomp (W' := strongMorphismProperty) f g hg hfg

/-- Two-out-of-three for strong categorical equivalences (precomposition). -/
theorem strong_of_precomp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : strong f) (hfg : strong (f ≫ g)) : strong g :=
  strongMorphismProperty.of_precomp (W' := strongMorphismProperty) f g hf hfg

/-- Strong categorical equivalences are stable under retracts of arrows. -/
theorem strong_of_retract {A B C D : SSet.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (h : RetractArrow f g) (hg : strong g) : strong f :=
  strongMorphismProperty.of_retract h hg

/-! ### Bridge to HTT Definition 1.1.5.14 and the Joyal model structure -/

/-- HTT Definition 1.1.5.14 categorical equivalences coincide with Joyal's `τ₁`-equivalence test
into every quasicategory `Q` (via HTT Proposition 2.2.5.8 and
`SSet.categoricalEquivalences_iff_isEquivalence_hoFunctor_pre`). -/
theorem isCategoricalEquivalence_iff_isEquivalence_hoFunctor_pre {A B : SSet.{u}} (f : A ⟶ B) :
    SimplicialMap.IsCategoricalEquivalence f ↔
      ∀ (Q : SSet.{u}) [Q.Quasicategory],
        (hoFunctor.map ((MonoidalClosed.pre f).app Q)).toFunctor.IsEquivalence :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).trans
    (categoricalEquivalences_iff_isEquivalence_hoFunctor_pre f)

/-- Every Joyal strong categorical equivalence is a categorical equivalence in the sense of
HTT Definition 1.1.5.14 (`SimplicialMap.IsCategoricalEquivalence`). -/
theorem isCategoricalEquivalence_of_strong {A B : SSet.{u}} {f : A ⟶ B} (hf : strong f) :
    SimplicialMap.IsCategoricalEquivalence f :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 (weak_of_strong hf)

/-- Every Joyal strong categorical equivalence is a weak equivalence in the Joyal model structure
(`joyalModelCategory`). -/
theorem joyalWeakEquivalence_of_strong {A B : SSet.{u}} {f : A ⟶ B} (hf : strong f) :
    letI := joyalModelCategory.{u}
    HomotopicalAlgebra.weakEquivalences SSet.{u} f :=
  (joyalModelCategory_weakEquivalences_iff f).2 (isCategoricalEquivalence_of_strong hf)

/-- When both source and target are quasicategories (∞-categories), Joyal's strong categorical
equivalence coincides with HTT Definition 1.1.5.14 categorical equivalence. -/
theorem strong_iff_isCategoricalEquivalence_of_quasicategories {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    strong f ↔ SimplicialMap.IsCategoricalEquivalence f :=
  (strong_iff_weak_on_quasicategories f).trans
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).symm

/-- When both source and target are quasicategories, Joyal's strong categorical equivalence
coincides with weak equivalence in the Joyal model structure (`joyalModelCategory`). -/
theorem strong_iff_joyalWeakEquivalence_of_quasicategories {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    letI := joyalModelCategory.{u}
    strong f ↔ HomotopicalAlgebra.weakEquivalences SSet.{u} f :=
  (strong_iff_isCategoricalEquivalence_of_quasicategories f).trans
    (joyalModelCategory_weakEquivalences_iff f).symm

/-! ### Opposite-side horn obstruction and strict separation -/

/-- For every horn of dimension `n + 2 ≥ 2`, there is no left inverse up to isomorphism in the
homotopy category of the internal hom (`SameClass`). Adapted from `@Yonoha`'s review probe on
Book PR #1581 (`#pullrequestreview-6473258810`). -/
theorem horn_not_left_inverse (n : ℕ) (k : Fin (n + 3)) :
    ¬ ∃ r : (Δ[n + 2] : SSet.{u}) ⟶ (horn.{u} (n + 2) k : SSet.{u}),
      SameClass ((horn.{u} (n + 2) k).ι ≫ r) (𝟙 (horn.{u} (n + 2) k : SSet.{u})) := by
  rintro ⟨r, hr⟩
  let H := horn.{u} (n + 2) k
  let z : (Δ[n + 2] : SSet.{u}) _⦋n + 2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)
  let t := r.app _ z
  obtain ⟨j, _, hj⟩ := (mem_horn_iff_notMem_range t.val k).mp t.prop
  apply hj
  refine ⟨j, ?_⟩
  let a := (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ j).op
  let v := (Δ[n + 2] : SSet.{u}).map a z
  have hv : v ∈ H.obj (op ⦋0⦌) := by
    change v ∈ (horn.{u} (n + 2) k).obj (op (.mk 0))
    rw [horn_obj_zero]
    trivial
  have hrig : ((H.ι ≫ r) ≫ H.ι).app _ (⟨v, hv⟩ : (H : SSet.{u}) _⦋0⦌) =
      (𝟙 (H : SSet.{u}) ≫ H.ι).app _ (⟨v, hv⟩ : (H : SSet.{u}) _⦋0⦌) :=
    simplex_rigid (n := n + 2) ((H.ι ≫ r) ≫ H.ι) (𝟙 (H : SSet.{u}) ≫ H.ι)
      (same_post hr H.ι) ⟨v, hv⟩
  have h' : (r ≫ H.ι).app _ v = v := hrig
  have hnat := (r ≫ H.ι).naturality_apply a z
  exact congrArg (fun x : (Δ[n + 2] : SSet.{u}) _⦋0⦌ ↦ x 0) (hnat.symm.trans h')

/-- For every horn `Λ[n + 2, k]` of dimension `n + 2 ≥ 2`, restriction into the non-fibrant horn
itself fails to be surjective: the identity class of `Λ[n + 2, k]` has no preimage. Adapted from
`@Yonoha`'s review probe on Book PR #1581 (`#pullrequestreview-6473258810`). -/
theorem not_surjective_restrict_horn (n : ℕ) (k : Fin (n + 3)) :
    ¬ Function.Surjective (restrict (horn.{u} (n + 2) k).ι (horn.{u} (n + 2) k : SSet.{u})) := by
  intro hs
  obtain ⟨q, hq⟩ := hs (Quotient.mk _ (𝟙 (horn.{u} (n + 2) k : SSet.{u})))
  induction q using Quotient.inductionOn with | _ r =>
    exact horn_not_left_inverse n k ⟨r, Quotient.exact hq⟩

/-- Every inner horn inclusion `Λ[n, i] ↪ Δ[n]` (`0 < i < n`) is a categorical equivalence in the
sense of HTT Definition 1.1.5.14 (`SimplicialMap.IsCategoricalEquivalence`), yet is not a Joyal
strong categorical equivalence (`¬ strong`). -/
theorem isCategoricalEquivalence_and_not_strong_innerHorn {n : ℕ} (i : Fin (n + 1))
    (h₀ : 0 < i) (hₙ : i < Fin.last n) :
    SimplicialMap.IsCategoricalEquivalence (horn.{u} n i).ι ∧ ¬ strong (horn.{u} n i).ι :=
  ⟨SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions
      (innerAnodyneExtensions.horn_ι h₀ hₙ),
    horn_not_strong n i⟩

/-- In every dimension `n + 2 ≥ 2` and inner index `0 < i < n + 2`, the inner horn inclusion
`Λ[n + 2, i] ↪ Δ[n + 2]` is a categorical equivalence in the sense of HTT Definition 1.1.5.14,
fails to be a Joyal strong categorical equivalence, admits neither a right inverse nor a left
inverse up to `SameClass`, and fails surjectivity of restriction into the horn itself. -/
theorem isCategoricalEquivalence_and_bothSidesObstruction_innerHorn (n : ℕ) (i : Fin (n + 3))
    (h₀ : 0 < i) (hₙ : i < Fin.last (n + 2)) :
    SimplicialMap.IsCategoricalEquivalence (horn.{u} (n + 2) i).ι ∧
      ¬ strong (horn.{u} (n + 2) i).ι ∧
      (¬ ∃ r, SameClass (r ≫ (horn.{u} (n + 2) i).ι) (𝟙 (Δ[n + 2] : SSet.{u}))) ∧
      (¬ ∃ r, SameClass ((horn.{u} (n + 2) i).ι ≫ r) (𝟙 (horn.{u} (n + 2) i : SSet.{u}))) ∧
      ¬ Function.Surjective (restrict (horn.{u} (n + 2) i).ι (horn.{u} (n + 2) i : SSet.{u})) :=
  ⟨(isCategoricalEquivalence_and_not_strong_innerHorn i h₀ hₙ).1,
    horn_not_strong (n + 2) i,
    horn_not_right_inverse (n + 2) i,
    horn_not_left_inverse n i,
    not_surjective_restrict_horn n i⟩

/-- Strict separation of HTT Definition 1.1.5.14 categorical equivalence from Joyal's strong
categorical equivalence, witnessed by the inner triangle horn `Λ[2, 1] ↪ Δ[2]`. -/
theorem exists_isCategoricalEquivalence_not_strong :
    ∃ (A B : SSet.{u}) (f : A ⟶ B),
      SimplicialMap.IsCategoricalEquivalence f ∧ ¬ strong f :=
  ⟨(horn.{u} 2 1 : SSet.{u}), Δ[2], (horn.{u} 2 1).ι,
    isCategoricalEquivalence_and_not_strong_innerHorn (n := 2) (1 : Fin 3)
      (by decide) (by decide)⟩

/-- Joyal's strong categorical equivalence is strictly weaker than simplicial isomorphism even
between quasicategories: the source inclusion `Δ[0] ⟶ coherentIso` of the walking coherent
isomorphism is a strong categorical equivalence (between quasicategories) that is not an
isomorphism. -/
theorem exists_strong_not_isIso :
    ∃ (A B : SSet.{u}) (f : A ⟶ B),
      A.Quasicategory ∧ B.Quasicategory ∧ strong f ∧ ¬ IsIso f := by
  have : (Δ[0] : SSet.{u}).Quasicategory := by
    let e := stdSimplex.isoNerve.{u} 0
    constructor
    intro m i f hi hn
    obtain ⟨g, hg⟩ := Quasicategory.hornFilling hi hn (f ≫ e.hom)
    exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩
  refine ⟨Δ[0], coherentIso.{u}, coherentIso.sourceInclusion.{u},
    inferInstance, inferInstance,
    (strong_iff_weak_on_quasicategories coherentIso.sourceInclusion.{u}).2
      coherentIso.categoricalEquivalence_sourceInclusion, ?_⟩
  intro hIso
  have hBij : Function.Bijective (coherentIso.sourceInclusion.{u}.app (op ⦋0⦌)) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (coherentIso.sourceInclusion.{u}.app (op ⦋0⦌))))
  obtain ⟨x, hx⟩ := hBij.2 coherentIso.x₀
  obtain ⟨y, hy⟩ := hBij.2 coherentIso.x₁
  have hxy : x = y := by
    apply SSet.yonedaEquiv.symm.injective
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hxy] at hx
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (hx.symm.trans hy))

/-- **HTT Remark 1.1.5.15.** Joyal's weak categorical equivalences (`SSet.categoricalEquivalences`)
coincide with HTT Definition 1.1.5.14 categorical equivalences
(`SimplicialMap.IsCategoricalEquivalence`), while Joyal's strong categorical equivalences
(`JoyalTerminology.strong`, invertibility in `S_{τ₀}`) form a strictly stronger class on general
simplicial sets that agrees with categorical equivalence between quasicategories. -/
theorem joyal_strong_vs_categoricalEquivalence :
    (∀ ⦃A B : SSet.{u}⦄ (f : A ⟶ B),
      SimplicialMap.IsCategoricalEquivalence f ↔ SSet.categoricalEquivalences f) ∧
    (∀ ⦃A B : SSet.{u}⦄ (f : A ⟶ B),
      strong f → SimplicialMap.IsCategoricalEquivalence f) ∧
    (∀ ⦃A B : SSet.{u}⦄ [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B),
      strong f ↔ SimplicialMap.IsCategoricalEquivalence f) ∧
    (∃ (A B : SSet.{u}) (f : A ⟶ B),
      SimplicialMap.IsCategoricalEquivalence f ∧ ¬ strong f) :=
  ⟨fun _ _ f ↦ SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f,
    fun _ _ _ hf ↦ isCategoricalEquivalence_of_strong hf,
    fun _ _ _ _ f ↦ strong_iff_isCategoricalEquivalence_of_quasicategories f,
    exists_isCategoricalEquivalence_not_strong⟩

end HigherToposTheory.JoyalTerminology
