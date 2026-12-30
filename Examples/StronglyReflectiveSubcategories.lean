module

import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.PresentableSectionLocalization

/-!
# Examples for HTT Lemmas 5.5.4.17–5.5.4.19

* Limit diagrams of every shape `Δ⁰ ⋆ Δ[n]` in the presentable quasicategory of spaces form a
  strongly reflective subcategory (HTT Lemma 5.5.4.19).
* HTT Lemma 5.5.4.19 for the inner horn `K = Λ[2, 1]`, which is not the nerve of a category, and
  for the boundaries `K = ∂Δ[n]`, in presheaves on any small simplicial set.
* A small family of single arrows in presheaves on any small simplicial set gives a strongly
  reflective intersection of local subcategories (HTT Lemma 5.5.4.18).
* HTT Lemma 5.5.4.17 along a reflector `L : C ⟶ C₀ = S⁻¹C`: the objects of `C₀` whose image in
  `C` is `T`-local form a strongly reflective subcategory of `C₀`. Here `f = L` and `f* = ι` are
  functors between different presentable quasicategories.
* The limit diagrams over `Δ[n]` in spaces are the local objects of a small set of arrows.
* HTT Lemmas 5.5.4.17 and 5.5.4.18 discharge the hypotheses `h17` and `hInter` of
  `PresentableSectionLocalization.isStronglyReflectiveSubcategory_cartesianSections_of_upstream`
  (HTT Proposition 5.5.3.17) at `v = u + 1`.
* Discriminating witness: in a simplicial set with a vertex the empty subcategory is not strongly
  reflective, because the inclusion of the empty subcategory has no left adjoint.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open scoped Simplicial

universe u

namespace HigherToposTheory.StronglyReflectiveSubcategoriesExamples

noncomputable section

/-- Limit diagrams `Δ⁰ ⋆ Δ[n] ⟶ spaces` form a strongly reflective subcategory, for every `n`. -/
example (n : ℕ) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (limitConeObjects (Δ[n] : SSet.{u + 1}) spaces.{u}) :=
  isStronglyReflectiveSubcategory_limitConeObjects_stdSimplex isPresentableQuasicategory_spaces n

/-- HTT Lemma 5.5.4.19 for the inner horn `Λ[2, 1]`, which is not a quasicategory: limit diagrams
`Δ⁰ ⋆ Λ[2, 1] ⟶ spaces` form a strongly reflective subcategory. -/
example :
    IsStronglyReflectiveSubcategory.{u, u + 1}
      (limitConeObjects (Λ[2, 1] : SSet.{u + 1}) spaces.{u}) :=
  let : FunctorToTypes.Small.{u} (Λ[2, 1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  isStronglyReflectiveSubcategory_limitConeObjects isPresentableQuasicategory_spaces

/-- HTT Lemma 5.5.4.19 for the boundary `∂Δ[n]` in presheaves on a small simplicial set `A`. -/
example (A : SSet.{u}) (n : ℕ) :
    IsStronglyReflectiveSubcategory.{u, u + 1}
      (limitConeObjects (∂Δ[n] : SSet.{u + 1}) (printedPresheaves A)) :=
  let : FunctorToTypes.Small.{u} (∂Δ[n] : SSet.{u + 1}) := fun _ ↦ inferInstance
  isStronglyReflectiveSubcategory_limitConeObjects (isPresentableQuasicategory_printedPresheaves A)

/-- HTT Lemma 5.5.4.18 for the family of single arrows `{f i}` of presheaves on `A`, indexed by a
small type. Each `{f i}`-local subcategory is strongly reflective by HTT Proposition 5.5.4.15,
and so is their intersection. -/
example (A : SSet.{u}) {I : Type u} (f : I → ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A)) :
    IsStronglyReflectiveSubcategory.{u, u + 1}
      (fun x ↦ ∀ i, localObjects ({f i} : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A)) x) :=
  PresentableSectionLocalization.IsStronglyReflectiveSubcategory.iInf
    (isPresentableQuasicategory_printedPresheaves A) _
    fun _ ↦ isStronglyReflectiveSubcategory_localObjects.{u, u}
      (isPresentableQuasicategory_printedPresheaves A) _

/-- The limit diagrams over `Δ[n]` in spaces are the `S`-local objects for a small set `S` of
arrows of `Fun(Δ⁰ ⋆ Δ[n], spaces)`. The set is obtained from strong reflectivity alone. -/
example (n : ℕ) :
    ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶
        (ihom (simplicialJoin (Δ[0] : SSet.{u + 1}) (Δ[n] : SSet.{u + 1}))).obj spaces.{u}),
      Small.{u} S ∧ limitConeObjects (Δ[n] : SSet.{u + 1}) spaces.{u} = localObjects S := by
  let := functorSimplicialSet_quasicategory
    (simplicialJoin (Δ[0] : SSet.{u + 1}) (Δ[n] : SSet.{u + 1})) spaces.{u}
  exact (isStronglyReflectiveSubcategory_limitConeObjects_stdSimplex
    isPresentableQuasicategory_spaces n).exists_small_isLocal
      (isPresentableQuasicategory_spaces.finitePosetDiagrams (ULift.{u} (Fin (n + 2)))
        (prefixPointJoinStdIso n ≪≫ stdSimplexIsoULiftNerve (n + 1)))

/-- HTT Lemma 5.5.4.17 along a reflector. Let `C` be presheaves on `A`, let `C₀` be the
subcategory of `S`-local objects with reflector `L ⊣ ι`, and let `T` be a small set of arrows of
`C`. The objects `d` of `C₀` with `ι d` local for `T` form a strongly reflective subcategory
of `C₀`. -/
example (A : SSet.{u}) (S T : Set ((Δ[1] : SSet.{u + 1}) ⟶ printedPresheaves A)) [Small.{u} S]
    [Small.{u} T] :
    ∃ L : printedPresheaves A ⟶ (localSubcategory S : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (localSubcategory S).ι ∧
      IsStronglyReflectiveSubcategory.{u, u + 1}
        ((localObjects T).inverseImage (mapHomotopyCategory (localSubcategory S).ι)) := by
  have hC := isPresentableQuasicategory_printedPresheaves A
  obtain ⟨-, hD, L, hL, -⟩ := exists_smallSetLocalization.{u, u} (S := S) hC
  exact ⟨L, hL, (isStronglyReflectiveSubcategory_localObjects.{u, u} hC T).inverseImage_rightAdjoint
    hC hD hL⟩

open PresentableSectionLocalization in
/-- HTT Proposition 5.5.3.17 (2) at `v = u + 1` modulo accessibility and edge left adjoints only:
Lemmas 5.5.4.17 and 5.5.4.18 discharge the hypotheses `h17` and `hInter`. -/
example {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, u + 1} p)
    [FunctorToTypes.Small.{u} S]
    (hAcc : ∃ κ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{u + 1, u, u} (sectionSpace p (𝟙 S)) κ)
    (hAccEdge : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S,
      ∃ κ : Cardinal.{u},
        IsKappaAccessibleQuasicategory.{u + 1, u, u} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) κ)
    (hLeft : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S,
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e)) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (cartesianSectionsProperty p) :=
  isStronglyReflectiveSubcategory_cartesianSections_of_upstream hp hAcc hAccEdge hLeft (fun hC hD hfg _ hP ↦ hP.inverseImage_rightAdjoint hC hD hfg)
    (fun P hC hP ↦ IsStronglyReflectiveSubcategory.iInf hC P hP)

/-- The empty subcategory of a simplicial set with a vertex `x` is not strongly reflective: a left
adjoint of its inclusion would send `x` to an object of the empty subcategory. -/
example {C : SSet.{u + 1}} (x : C _⦋0⦌) : ¬ IsStronglyReflectiveSubcategory.{u, u + 1}
    (fun _ ↦ False : ObjectProperty C.HomotopyCategory) := by
  rintro ⟨⟨L, -⟩, -⟩
  exact (mem_fullSubcategory_obj_zero _ _).1 (L.app (op ⦋0⦌) x).2

end

end HigherToposTheory.StronglyReflectiveSubcategoriesExamples
