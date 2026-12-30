module

public import HigherToposTheory.Chapter6.NToposCechInduction
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.ProductDiagramLegs
import HigherToposTheory.Chapter7.SieveSubobjects
import HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies

/-!
# Covering truncated sheaves by values of `G` (HTT Proposition 6.4.3.6)

[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) (April 9, 2017,
printed pp. 646–648). In the induction of the printed proof, "since `X₀` contains the essential
image of the Yoneda embedding and is stable under coproducts, there exists an effective epimorphism
`p : U → X` where `U ∈ X₀`" (printed p. 648). Here `X₀` is the essential image of the fully faithful
right adjoint `G : X → P(C)`. This file derives that step, the hypothesis `hcover` of
`SiteSheaves.essentialImageProperty_of_isTruncatedMorphism`, from the two facts the sentence quotes,
following the covering construction in the first handoff of Hub #3949 (by Yonoha): index a family by
all objects `d` of `C` and all components `s ∈ π₀ A(d)`, take the coproduct `U` in `X` of objects
`x_d` with `G(x_d) ≃ j(d)`, and glue the sections `s` to a map `G(U) → A`.

## Main results

* `SiteSheaves.exists_isEffectiveEpimorphism_of_coproduct`: let `P` be a property of presheaves.
  Suppose that every representable `j(d)` lies in the essential image of `G`, that `X` has small
  colimits, and that for every small coproduct diagram `q` of `X` and every `A` with `P A`, a family
  of maps `G(q_i) → A` extends along the legs `G(q_i) → G(U)` (up to homotopy). Then every `A` with
  `P A` receives an effective epimorphism of presheaves `G(U) → A`. The map is surjective on
  `π₀ A(d)` for every `d`, because every component of `A(d)` is hit by the summand indexed by it
  (`SieveSubobjects.isEffectiveEpimorphism_of_yoneda_lift`).
* `SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_coproduct`: the conclusion of the
  induction, every `(n - 1)`-truncated canonical sheaf lies in the essential image of `G`, with
  `hcover` replaced by the two inputs above, `P` being "`(n - 1)`-truncated canonical sheaf".

## The form of the cover

The printed cover `p` is an effective epimorphism in `Shv≤n−1(C)`. The hypothesis `hcover` asks for
an effective epimorphism in `P(C)`, which is stronger. The construction above produces the stronger
form anyway: the family is indexed by every component of every `A(d)`, so `p` is surjective on
`π₀` objectwise. So the stronger `hcover` costs nothing beyond the printed inputs.

## Boundary

The two inputs are hypotheses here, and both are claims proved in the printed text:

* `hrep`: `j(d) ≃ G(x)` for some `x`. Printed: `F ∘ j` is the inclusion `C ⊆ X` and `G` is the
  restricted Yoneda functor, so `G(f(d)) ≃ j(d)`. In the present abstract setting (`f = F ∘ j`
  fully faithful, `F ⊣ G`) this says the unit `j(d) → G(F(j(d)))` is an equivalence. That is
  proved in `HigherToposTheory.Chapter6.NToposEssentialImage`
  (`SiteSheaves.nonempty_iso_rightAdjoint_printedYonedaVertex`), which also assembles the
  induction with `hrep` discharged.
* `hGcoprod`: `G` carries coproducts of `X` to coproducts in `Shv≤n−1(C)`, in the weak sense that
  maps out of the summands extend (existence only, no uniqueness). Printed p. 647: "`X₀` is stable
  under small coproducts in `Shv≤n−1(C)`", proved from disjoint coproducts (Lemma 6.1.5.1),
  universality of colimits, `G(∅)` initial and HTT Lemma 6.2.4.4. It is proved, for disjoint
  coproducts in `X` (hypothesis (iii) of the printed proposition), in
  `HigherToposTheory.Chapter6.NToposCoproductStability`
  (`SiteSheaves.exists_comp_eq_of_isCoproductDiagram`).

The existence of the small coproduct in `X` is not assumed: it comes from `hColim`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
  {G : X ⟶ presheaves C}

omit [X.Quasicategory] in
/-- **The cover of HTT Proposition 6.4.3.6.** Let `G : X → P(C)` be a functor such that every
representable presheaf `j(d)` is equivalent to a value of `G` (`hrep`) and `X` has small colimits.
Let `P` be a property of presheaves such that, for every small coproduct diagram `q` of `X` with
apex `U` and every `A` with `P A`, every family of maps `G(q_i) → A` extends along the images
`G(q_i) → G(U)` of the legs (`hGcoprod`). Then every `A` with `P A` admits an effective
epimorphism of presheaves `G(U) → A`.

The family is indexed by the pairs `(d, s)` with `s ∈ π₀ A(d)`, and `U` is the coproduct of objects
`x_d` with `G(x_d) ≃ j(d)`. The glued map is surjective on `π₀ A(d)`. -/
theorem exists_isEffectiveEpimorphism_of_coproduct
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hrep : ∀ d : C _⦋0⦌, ∃ x : X _⦋0⦌, Nonempty (HomotopyCategory.mk (X := presheaves C)
      (printedYonedaVertex d) ≅ HomotopyCategory.mk (G.app (op ⦋0⦌) x)))
    (P : (presheaves C) _⦋0⦌ → Prop)
    (hGcoprod : ∀ {I : Type (u + 1)} [Small.{u} I]
      (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X), IsCoproductDiagram q →
      ∀ A : (presheaves C) _⦋0⦌, P A →
      ∀ φ : ∀ i : I, HomotopyCategory.mk (X := presheaves C)
          (G.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i))) ⟶
            HomotopyCategory.mk A,
      ∃ χ : HomotopyCategory.mk (X := presheaves C) (G.app (op ⦋0⦌) (colimitConeApex q)) ⟶
          HomotopyCategory.mk A,
        ∀ i, homMk ((colimitConeLeg q (discreteVertex i)).map G) ≫ χ = φ i)
    {A : (presheaves C) _⦋0⦌} (hA : P A) :
    ∃ (U : X _⦋0⦌) (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A), IsEffectiveEpimorphism p := by
  let P' := presheaves C
  let I₀ := Σ d : C _⦋0⦌, π₀ (presheaves.kanValue A d).obj
  let I := ULift.{u + 1} I₀
  have : Small.{u} I := inferInstance
  choose x e using hrep
  choose g hg using fun i : I₀ ↦ (presheaves.bijective_yonedaClass i.1 A).2 i.2
  let xs : I → X _⦋0⦌ := fun i ↦ x i.down.1
  have := small_nerve_discrete I
  obtain ⟨v, hv⟩ := hColim (nerve (Discrete I)) (discreteDiagram xs)
  have hqc : IsCoproductDiagram (simplicialUndercategoryVertexEquiv _ v).val :=
    (isInfinityColimit_iff_isColimitDiagram _ v).1 hv
  generalize simplicialUndercategoryVertexEquiv _ v = w at hqc
  obtain ⟨q, hq⟩ := w
  have hval (i : I) : (colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i) = xs i := by
    rw [colimitConeDiagram, hq]
    exact discreteDiagram_app_zero xs i
  obtain ⟨χ, hχ⟩ := hGcoprod q hqc A hA fun i ↦
    eqToHom (congrArg (fun y ↦ HomotopyCategory.mk (X := P') (G.app (op ⦋0⦌) y)) (hval i)) ≫
      (e i.down.1).some.inv ≫ g i.down
  obtain ⟨p, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  refine ⟨_, p, SieveSubobjects.isEffectiveEpimorphism_of_yoneda_lift p fun d γ ↦ ?_⟩
  let i : I := ⟨⟨d, presheaves.yonedaClass γ⟩⟩
  have hγ : g i.down = γ := (presheaves.bijective_yonedaClass d A).1 (hg i.down)
  refine ⟨(e d).some.hom ≫ eqToHom (congrArg (fun y ↦ HomotopyCategory.mk (X := P')
    (G.app (op ⦋0⦌) y)) (hval i).symm) ≫ homMk ((colimitConeLeg q (discreteVertex i)).map G), ?_⟩
  have h := hχ i
  simp only [Category.assoc]
  erw [h]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id_assoc]
  exact hγ

variable {F : presheaves C ⟶ X}

/-- **HTT Proposition 6.4.3.6: every truncated canonical sheaf lies in the essential image, with
the cover derived.** This is `essentialImageProperty_of_isTruncatedObject` with the hypothesis
`hcover` replaced by the two facts the printed proof derives it from:

* `hrep`: every representable `j(d)` is equivalent to a value of `G`;
* `hGcoprod`: for every small coproduct diagram `q` of `X`, maps from the `G(q_i)` to an
  `(n - 1)`-truncated canonical sheaf extend over `G` of the apex (existence part of "`G` preserves
  coproducts into `Shv≤n−1(C)`").

See `exists_isEffectiveEpimorphism_of_coproduct`. -/
theorem essentialImageProperty_of_isTruncatedObject_of_coproduct
    (adj : IsQuasicategoryLeftAdjoint F G)
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F))
    (hgen : MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F))
    (hGff : SimplicialMap.IsFullyFaithful G) (hX : AdmitsFiniteColimits X.op) {n : ℕ}
    (heff : ∀ Q : SimplicialObjectIn X, IsNEfficientGroupoid n Q → IsEffectiveGroupoid Q)
    (hGtrunc : ∀ x : X _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) (G.app (op ⦋0⦌) x))
    (hrep : ∀ d : C _⦋0⦌, ∃ x : X _⦋0⦌, Nonempty (HomotopyCategory.mk (X := presheaves C)
      (printedYonedaVertex d) ≅ HomotopyCategory.mk (G.app (op ⦋0⦌) x)))
    (hGcoprod : ∀ {I : Type (u + 1)} [Small.{u} I]
      (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X), IsCoproductDiagram q →
      ∀ A : (presheaves C) _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) A →
      A ∈ (sheavesOnSite
        (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌) →
      ∀ φ : ∀ i : I, HomotopyCategory.mk (X := presheaves C)
          (G.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i))) ⟶
            HomotopyCategory.mk A,
      ∃ χ : HomotopyCategory.mk (X := presheaves C) (G.app (op ⦋0⦌) (colimitConeApex q)) ⟶
          HomotopyCategory.mk A,
        ∀ i, homMk ((colimitConeLeg q (discreteVertex i)).map G) ≫ χ = φ i)
    (hker : ∀ {k : ℤ}, -1 ≤ k → ∀ {A : (presheaves C) _⦋0⦌} {Y U : X _⦋0⦌}
      (f : (presheaves C).Edge A (G.app (op ⦋0⦌) Y)), IsTruncatedMorphism k f →
      ∀ (p : (presheaves C).Edge (G.app (op ⦋0⦌) U) A)
        (V : AugmentedSimplicialObjectIn (presheaves C)), IsCechNerveOf V p →
        ∃ (Y' : X _⦋0⦌) (g : (presheaves C).Edge (SSet.yonedaEquiv (V.forget.degree 1))
          (G.app (op ⦋0⦌) Y')), IsTruncatedMorphism (k - 1) g)
    {A : (presheaves C) _⦋0⦌} (hA : IsTruncatedObject ((n : ℤ) - 1) A)
    (hAsh : A ∈ (sheavesOnSite
      (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌)) :
    essentialImageProperty G (HomotopyCategory.mk A) :=
  essentialImageProperty_of_isTruncatedObject adj hC hf hUniv hColim hff hgen hGff hX heff hGtrunc
    (fun _ hA' hAsh' ↦ exists_isEffectiveEpimorphism_of_coproduct hColim hrep
      (fun A ↦ IsTruncatedObject ((n : ℤ) - 1) A ∧ A ∈ (sheavesOnSite
        (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj (op ⦋0⦌))
      (fun q hq A h ↦ hGcoprod q hq A h.1 h.2) ⟨hA', hAsh'⟩) hker hA hAsh

end SiteSheaves

end

end HigherToposTheory
