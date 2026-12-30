module

public import HigherToposTheory.Chapter5.CombinatorialModelPresentability
public import HigherToposTheory.Chapter6.AccessibleBousfieldLocalizations
import HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete

/-!
# Unconditional HTT Proposition A.3.7.8

Advances [HTT Proposition A.3.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930),
April 9, 2017, printed p. 912 (PDF p. 930), from the conditional version
`exists_bousfieldLocalization_of_isAccessibleLocalization`
(`HigherToposTheory.Chapter6.AccessibleBousfieldLocalizations`, Hub #3976) to the full
unconditional printed statement.

## Attribution

- `HigherToposTheory.Chapter5.ReflectiveBousfieldLocalizations` and
  `HigherToposTheory.Chapter6.AccessibleBousfieldLocalizations` (Hub #3976) establish the
  Bousfield localization from an accessible localization of `N(A°)` assuming
  `IsIndAccessible.{u} (bifibrantNerve A)`.
- `HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete` (PR #1984) proves
  unconditional `(2) ⇒ (1)` of HTT Proposition A.3.7.6: for every combinatorial simplicial model
  category presented via `ForgetEnrichment SSet.{u} A`, the coherent nerve
  `SplitUniverseQuillen.ObjectPresentation.nerve (SplitUniverseQuillen.BifibrantCategory A)` is
  presentable.

## Main results

1. `bifibrantNerveIsoObjectPresentationNerve`: strict isomorphism of simplicial sets
   `bifibrantNerve A ≅ SplitUniverseQuillen.ObjectPresentation.nerve (SplitUniverseQuillen.BifibrantCategory A)`
   comparing the ordinary-category bifibrant nerve (`BifibrantObject A`) with the
   `ForgetEnrichment`-transported bifibrant nerve (`SplitUniverseQuillen.BifibrantCategory A`).
2. `isPresentableQuasicategory_bifibrantNerve`,
   `isIndAccessible_and_admitsSmallColimits_bifibrantNerve`, and `isIndAccessible_bifibrantNerve`:
   for every combinatorial simplicial model category `A : Type (u + 1)`, its underlying
   ∞-category `bifibrantNerve A` is presentable (in particular accessible in the sense of HTT
   Definition 5.4.2.1).
3. `exists_small_family_isLocal_iff_of_accessibleLocalization_bifibrantNerve`: every accessible
   localization of `bifibrantNerve A` is given by locality for a `u`-small family of edges.
4. `exists_bousfieldLocalization_of_accessibleLocalization`: **HTT Proposition A.3.7.8**,
   unconditionally, with no accessibility hypothesis on `N(A°)`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.BifibrantNerve
open HigherToposTheory.CombinatorialModelPresentability
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem isCofibrant_forgetEnrichment_iff
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (X : A) :
    letI : ModelCategory (ForgetEnrichment SSet.{u} A) :=
      transportModelToForgetEnrichment.{u, u + 1} A
    IsCofibrant (ForgetEnrichment.of SSet.{u} X) ↔ IsCofibrant X := by
  let : ModelCategory (ForgetEnrichment SSet.{u} A) :=
    transportModelToForgetEnrichment.{u, u + 1} A
  let e := forgetEnrichmentEquiv.{u, u + 1} A
  rw [HomotopicalAlgebra.isCofibrant_iff, HomotopicalAlgebra.isCofibrant_iff,
    cofibration_iff, cofibration_iff]
  let hInit : IsInitial (e.functor.obj (⊥_ (ForgetEnrichment SSet.{u} A))) :=
    initialIsInitial.isInitialObj e.functor
  have hEq : e.functor.map (initial.to (ForgetEnrichment.of SSet.{u} X)) =
      (hInit.uniqueUpToIso initialIsInitial).hom ≫ initial.to X :=
    hInit.hom_ext _ _
  change cofibrations A (e.functor.map (initial.to (ForgetEnrichment.of SSet.{u} X))) ↔ _
  rw [hEq]
  exact (cofibrations A).cancel_left_of_respectsIso _ _

private theorem isFibrant_forgetEnrichment_iff
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (X : A) :
    letI : ModelCategory (ForgetEnrichment SSet.{u} A) :=
      transportModelToForgetEnrichment.{u, u + 1} A
    IsFibrant (ForgetEnrichment.of SSet.{u} X) ↔ IsFibrant X := by
  let : ModelCategory (ForgetEnrichment SSet.{u} A) :=
    transportModelToForgetEnrichment.{u, u + 1} A
  let e := forgetEnrichmentEquiv.{u, u + 1} A
  rw [HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.isFibrant_iff,
    fibration_iff, fibration_iff]
  let hTerm : IsTerminal (e.functor.obj (⊤_ (ForgetEnrichment SSet.{u} A))) :=
    terminalIsTerminal.isTerminalObj e.functor
  have hEq : e.functor.map (terminal.from (ForgetEnrichment.of SSet.{u} X)) =
      terminal.from X ≫ (terminalIsTerminal.uniqueUpToIso hTerm).hom :=
    hTerm.hom_ext _ _
  change fibrations A (e.functor.map (terminal.from (ForgetEnrichment.of SSet.{u} X))) ↔ _
  rw [hEq]
  exact (fibrations A).cancel_right_of_respectsIso _ _

/-- Strict isomorphism of simplicial sets identifying `bifibrantNerve A` (built from
`BifibrantObject A`) with `SplitUniverseQuillen.ObjectPresentation.nerve (BifibrantCategory A)`
(built from the `ForgetEnrichment`-transported model structure on `A`). -/
def bifibrantNerveIsoObjectPresentationNerve
    (A : Type (u + 1)) [Category.{u} A] [SimplicialCategory A] [ModelCategory A] :
    letI : ModelCategory (ForgetEnrichment SSet.{u} A) :=
      transportModelToForgetEnrichment.{u, u + 1} A
    bifibrantNerve A ≅
      SplitUniverseQuillen.ObjectPresentation.nerve
        (SplitUniverseQuillen.BifibrantCategory A) := by
  let : ModelCategory (ForgetEnrichment SSet.{u} A) :=
    transportModelToForgetEnrichment.{u, u + 1} A
  let toCat : EnrichedFunctor SSet.{u} (BifibrantObject A)
      (ForgetEnrichment SSet.{u} (BifibrantCategory A)) :=
    { obj X := ForgetEnrichment.of SSet.{u}
        ⟨X.obj, (isCofibrant_forgetEnrichment_iff X.obj).2 X.property.1,
          (isFibrant_forgetEnrichment_iff X.obj).2 X.property.2⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by
        change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] }
  let ofCat : EnrichedFunctor SSet.{u}
      (ForgetEnrichment SSet.{u} (BifibrantCategory A)) (BifibrantObject A) :=
    { obj X :=
        ⟨(ForgetEnrichment.to SSet.{u} X).val,
          (isCofibrant_forgetEnrichment_iff _).1 (ForgetEnrichment.to SSet.{u} X).property.1,
          (isFibrant_forgetEnrichment_iff _).1 (ForgetEnrichment.to SSet.{u} X).property.2⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by
        change eComp SSet.{u} _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] }
  exact
    { hom :=
        { app _ := ↾fun s ↦ s.comp SSet.{u} toCat
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro s
            exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _ }
      inv :=
        { app _ := ↾fun s ↦ s.comp SSet.{u} ofCat
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro s
            exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _ }
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ by
          change ((s.map _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
          simp)
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun _ _ ↦ by
          change ((s.map _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
          simp) }

/-- **HTT Proposition A.3.7.6, `(2) ⇒ (1)` for `bifibrantNerve`.** For every combinatorial
simplicial model category `A : Type (u + 1)`, its underlying ∞-category `bifibrantNerve A`
(`N(A°)`) is presentable. -/
theorem isPresentableQuasicategory_bifibrantNerve
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (hcomb : IsCombinatorialModelCategory.{u} A)
    (hA : IsSimplicialModelCategory.{u} A) :
    IsPresentableQuasicategory.{u, u + 1} (bifibrantNerve A) := by
  let : ModelCategory (ForgetEnrichment SSet.{u} A) :=
    transportModelToForgetEnrichment.{u, u + 1} A
  have hCombU : IsCombinatorialModelCategory.{u} (ForgetEnrichment SSet.{u} A) :=
    isCombinatorialModelCategory_forgetEnrichment.{u, u + 1, u} A hcomb
  obtain ⟨T, hT⟩ := hA
  have hSimpU : IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} A) :=
    ⟨transportTensorCotensorToForgetEnrichment.{u, u + 1} A T,
     transportTensorCotensorToForgetEnrichment_isModelCompatible.{u, u + 1} A T hT⟩
  have hPresN : IsPresentableQuasicategory.{u, u + 1}
      (SplitUniverseQuillen.ObjectPresentation.nerve (BifibrantCategory A)) :=
    isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial A hCombU hSimpU
  let isoN := bifibrantNerveIsoObjectPresentationNerve A
  have : (bifibrantNerve A).Quasicategory := BifibrantNerve.quasicategory ⟨T, hT⟩
  have : (SplitUniverseQuillen.ObjectPresentation.nerve (BifibrantCategory A)).Quasicategory :=
    bifibrantNerve_quasicategory A hSimpU
  have : IsIso isoN.inv := isoN.isIso_inv
  exact hPresN.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso isoN.inv)

/-- Literal HTT Definition 5.4.2.1 / 5.5.0.1 presentability (`IsIndAccessible ∧ AdmitsSmallColimits`)
for the underlying ∞-category `bifibrantNerve A` of any combinatorial simplicial model category. -/
theorem isIndAccessible_and_admitsSmallColimits_bifibrantNerve
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (hcomb : IsCombinatorialModelCategory.{u} A)
    (hA : IsSimplicialModelCategory.{u} A) :
    IsIndAccessible.{u} (bifibrantNerve A) ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (bifibrantNerve A) := by
  have : (bifibrantNerve A).Quasicategory := BifibrantNerve.quasicategory hA
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    (isPresentableQuasicategory_bifibrantNerve hcomb hA)

/-- For every combinatorial simplicial model category `A : Type (u + 1)`, its underlying
∞-category `bifibrantNerve A` is accessible in the sense of HTT Definition 5.4.2.1. -/
theorem isIndAccessible_bifibrantNerve
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (hcomb : IsCombinatorialModelCategory.{u} A)
    (hA : IsSimplicialModelCategory.{u} A) :
    IsIndAccessible.{u} (bifibrantNerve A) :=
  (isIndAccessible_and_admitsSmallColimits_bifibrantNerve hcomb hA).1

/-- Every accessible localization of the underlying ∞-category `N(A°)` of a combinatorial simplicial
model category `A` is the full subcategory of `S`-local objects for a `u`-small family `S` of edges
inverted by the reflector (HTT Proposition 5.5.4.2 combined with Proposition A.3.7.6). -/
theorem exists_small_family_isLocal_iff_of_accessibleLocalization_bifibrantNerve
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (hcomb : IsCombinatorialModelCategory.{u} A)
    (hA : IsSimplicialModelCategory.{u} A)
    (P : ObjectProperty (bifibrantNerve A).HomotopyCategory) [P.IsClosedUnderIsomorphisms]
    {L : bifibrantNerve A ⟶ (fullSubcategory (bifibrantNerve A) P : SSet.{u + 1})}
    (hadj : IsQuasicategoryLeftAdjoint L (fullSubcategory (bifibrantNerve A) P).ι)
    (h : IsIndAccessible.{u} (fullSubcategory (bifibrantNerve A) P : SSet.{u + 1}) ∨
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u}
        (L ≫ (fullSubcategory (bifibrantNerve A) P).ι) κ) :
    ∃ (J : Type u) (S : J → ((Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve A)),
      (∀ j, S j ∈ invertedArrows L) ∧
        ∀ z, P (SSet.HomotopyCategory.mk z) ↔ LocalizationLeftAdjoints.IsLocal S z := by
  have : (bifibrantNerve A).Quasicategory := BifibrantNerve.quasicategory hA
  exact exists_small_family_isLocal_iff_of_isAccessibleLocalization
    (isIndAccessible_bifibrantNerve hcomb hA) P hadj h

/-- **HTT Proposition A.3.7.8.** Let `A` be a left proper combinatorial simplicial model category
and let `C = N(A°)` denote its underlying ∞-category (`bifibrantNerve A`). Suppose that
`C₀ ⊆ C` is an accessible localization of `C` (given by a replete full subcategory `P` whose
inclusion admits a left adjoint `L : C ⟶ C₀`, with either `C₀` accessible or `L` accessible as an
endofunctor of `C`, equivalent by HTT Proposition 5.5.1.2).

Then there exists a left Bousfield localization `A'` of `A` satisfying:
1. an object `X` of `A` is fibrant in `A'` if and only if it is fibrant in `A` and the associated
   object of the homotopy category `hA ≃ hC` belongs to `hC₀`;
2. a morphism `f : X ⟶ Y` in `A` is a weak equivalence in `A'` if and only if `L : hC ⥤ hC₀`
   carries `f` to an isomorphism in `hC₀`.

Moreover, `A'` is again a left proper combinatorial simplicial model category. -/
theorem exists_bousfieldLocalization_of_accessibleLocalization
    {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] [ModelCategory A]
    (hcomb : IsCombinatorialModelCategory.{u} A) (hleft : IsLeftProper A)
    (hA : IsSimplicialModelCategory.{u} A)
    (P : ObjectProperty (bifibrantNerve A).HomotopyCategory) [P.IsClosedUnderIsomorphisms]
    {L : bifibrantNerve A ⟶ (fullSubcategory (bifibrantNerve A) P : SSet.{u + 1})}
    (hadj : IsQuasicategoryLeftAdjoint L (fullSubcategory (bifibrantNerve A) P).ι)
    (h : IsIndAccessible.{u} (fullSubcategory (bifibrantNerve A) P : SSet.{u + 1}) ∨
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u}
        (L ≫ (fullSubcategory (bifibrantNerve A) P).ι) κ) :
    ∃ A' : LeftBousfieldLocalization A,
      (letI := A'.model; IsCombinatorialModelCategory.{u} A) ∧
      (letI := A'.model; IsSimplicialModelCategory.{u} A) ∧
      (letI := A'.model; IsLeftProper A) ∧
      (∀ X : A, modelIsFibrant A'.model X ↔
        IsFibrant X ∧ P ((toLocalization hA).inv.obj ((weakEquivalences A).Q.obj X))) ∧
      ∀ ⦃X Y : A⦄ (f : X ⟶ Y), modelWeakEquivalences A'.model f ↔
        IsIso ((mapHomotopyCategory L).map
          ((toLocalization hA).inv.map ((weakEquivalences A).Q.map f))) :=
  exists_bousfieldLocalization_of_isAccessibleLocalization hcomb hleft hA
    (isIndAccessible_bifibrantNerve hcomb hA) P hadj h

end

end HigherToposTheory
