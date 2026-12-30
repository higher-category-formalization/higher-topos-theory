module

public import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter7.RelativeSingularToposEquivalence
public import HigherToposTheory.Chapter7.SpacesPointClasses

import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter5.BifibrantCollageUniverse
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunction
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import all HigherToposTheory.Chapter5.DerivedQuillenReplacementUniverse
import all HigherToposTheory.Chapter5.DerivedQuillenSimplicialModels
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction
import all HigherToposTheory.Chapter5.FibrantSimplicialCorrespondence
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import all HigherToposTheory.Chapter7.RelativeSingularToposEquivalence
import all HigherToposTheory.Chapter7.SpacesOverBaseModel
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter7.SheafTopos
import HigherToposTheory.Chapter7.StrictSheavesOfSpace

/-!
# HTT Corollary 7.1.4.4: `N(Top^\circ_{/X}) ≃ Shv(X)` and the ∞-topos conclusion

Formalization of [HTT Corollary 7.1.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=721)
(April 9, 2017, printed p. 703): for a paracompact Hausdorff space `X` with open `Fσ` basis
`B = paracompactOpens X`, the relative singular functor `Sing_X` induces an equivalence of
`∞`-categories `singSheafFunctor X : N(Top^\circ_{/X}) ⟶ Shv(X)`, and in particular
`N(Top^\circ_{/X})` is an `∞`-topos.

## Structure and explicit upstream boundaries

Everything except two explicit hypotheses, which are not yet proved on Book `main`, is proved
unconditionally:

1. **Unconditional results**:
   - `relativeRealizationEnrichedFunctor`, `relativeRealizationEnrichedAdjunction`, and
     `relativeDerivedAdjunction`: the enriched simplicial Quillen adjunction `|-|_X ⊣ Sing_X|_B`
     and its derived `∞`-categorical adjunction on bifibrant nerves (via HTT Prop 5.2.4.6).
   - `spacesOverBaseBifibrantNerve_quasicategory` and
     `projectivePresheafBifibrantNerve_quasicategory`: both coherent nerves are quasicategories.
   - `collageBivariateData` and `areHomotopic_derivedRight_comp_strictPresheafNerveComparison`:
     the unconditional collage homotopy `R_X ≫ Ψ_B ≃ singPresheafFunctor X B`.
   - `essSurj_strictPresheafNerveComparison`: the rectification map
     `Ψ_P : N((Pᵒᵖ ⥤ SSet)^\circ_proj) ⟶ Fun(L(N(Pᵒᵖ)), spaces)` is essentially surjective.
   - `strictBasisSheavesComparison`: restriction of `Ψ_B` to strict simplicial sheaves on `B`.
   - `HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerLeft` and
     `HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerRight`: Ken Brown's lemma for enriched
     hom simplicial sets.

2. **Explicit hypotheses** (not yet proved on `main`):
   - `RelativeSheafUnitWeakEquivalence X` (HTT Lemma `7.1.4.2`): for every bifibrant strict
     simplicial sheaf `F` on `paracompactOpens X`, the unit `F ⟶ Sing_X |F|_X` is a pointwise
     weak equivalence. From this alone we deduce the counit weak equivalence of HTT Theorem
     `7.1.4.3` (`relativeRealization_counit_weakEquivalence`) and the categorical equivalence
     `N(Top^\circ_{/X}) ≃ strictBasisSheavesNerve X`
     (`exists_derivedRightToStrictBasisSheaves`).
   - `SimplicialMap.IsFullyFaithful (strictPresheafNerveComparison (paracompactOpens X))`: full
     faithfulness of `Ψ_B`. This is the case of the whole ambient category of simplicial sets
     (`SSet`-valued diagrams on `Bᵒᵖ`) in HTT Proposition `4.2.4.4`. The Book ledger marks
     `4.2.4.4` as `refuted` because of the counterexample in Hub #3400, but that counterexample
     needs a proper chunk of the ambient category and does not affect this whole-ambient case.
     Nothing here assumes the refuted chunk form. Combined with
     `RelativeSheafUnitWeakEquivalence X`, this yields `isCategoricalEquivalence_singBasisFunctor`
     and `isCategoricalEquivalence_singSheafFunctor` (first sentence of HTT Corollary `7.1.4.4`).

3. **Second sentence.** `IsInfinityTopos (Shv(X))` is proved on `main` by
   `isInfinityTopos_sheavesOfSpace` (the space case of HTT Proposition `6.2.2.7`). Combined with the
   above, this yields `isInfinityTopos_spacesOverBaseBifibrantNerve` with no further hypothesis.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet TopologicalSpace
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Enriched left adjoint `|-|_X` and derived Quillen adjunction -/

section EnrichedAdjunction

variable (X : TopCat.{u}) (B : Set (Opens X))

private theorem eHomWhiskerRight_after_eComp {E : Type (u + 1)} [Category.{u} E]
    [EnrichedOrdinaryCategory SSet.{u} E] {w x y z : E} (f : w ⟶ x) :
    eComp SSet.{u} x y z ≫ eHomWhiskerRight SSet.{u} f z =
      (eHomWhiskerRight SSet.{u} f y ▷ (y ⟶[SSet.{u}] z)) ≫ eComp SSet.{u} w y z := by
  unfold eHomWhiskerRight
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  have h1 : (λ_ ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z))).inv ≫
      (𝟙_ SSet.{u} ◁ eComp SSet.{u} x y z) =
      eComp SSet.{u} x y z ≫ (λ_ (x ⟶[SSet.{u}] z)).inv :=
    leftUnitor_inv_naturality (eComp SSet.{u} x y z)
  have h2 : (λ_ ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z))).inv =
      ((λ_ (x ⟶[SSet.{u}] y)).inv ▷ (y ⟶[SSet.{u}] z)) ≫
        (α_ (𝟙_ SSet.{u}) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
  rw [← Category.assoc (eComp SSet.{u} x y z), ← h1, h2]
  simp only [Category.assoc]
  congr 1
  have hassoc : (eComp SSet.{u} w x y ▷ (y ⟶[SSet.{u}] z)) ≫ eComp SSet.{u} w y z =
      (α_ (w ⟶[SSet.{u}] x) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom ≫
        ((w ⟶[SSet.{u}] x) ◁ eComp SSet.{u} x y z) ≫ eComp SSet.{u} w x z := by
    rw [← Iso.inv_comp_eq]
    exact e_assoc SSet.{u} w x y z
  rw [hassoc, MonoidalCategory.whisker_exchange_assoc (eHomEquiv SSet.{u} f) (eComp SSet.{u} x y z),
    ← associator_naturality_left_assoc (eHomEquiv SSet.{u} f) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)]

private theorem eHomWhiskerLeft_eComp_eq_right_general {E : Type (u + 1)} [Category.{u} E]
    [EnrichedOrdinaryCategory SSet.{u} E] {w x y z : E} (f : x ⟶ y) :
    (eHomWhiskerLeft SSet.{u} w f ▷ (y ⟶[SSet.{u}] z)) ≫ eComp SSet.{u} w y z =
      ((w ⟶[SSet.{u}] x) ◁ eHomWhiskerRight SSet.{u} f z) ≫ eComp SSet.{u} w x z := by
  unfold eHomWhiskerLeft eHomWhiskerRight
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have htri : ((ρ_ (w ⟶[SSet.{u}] x)).inv ▷ (y ⟶[SSet.{u}] z)) ≫
      (α_ (w ⟶[SSet.{u}] x) (𝟙_ SSet.{u}) (y ⟶[SSet.{u}] z)).hom =
      (w ⟶[SSet.{u}] x) ◁ (λ_ (y ⟶[SSet.{u}] z)).inv := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
  have hnat : (((w ⟶[SSet.{u}] x) ◁ eHomEquiv SSet.{u} f) ▷ (y ⟶[SSet.{u}] z)) ≫
      (α_ (w ⟶[SSet.{u}] x) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom =
      (α_ (w ⟶[SSet.{u}] x) (𝟙_ SSet.{u}) (y ⟶[SSet.{u}] z)).hom ≫
        ((w ⟶[SSet.{u}] x) ◁ (eHomEquiv SSet.{u} f ▷ (y ⟶[SSet.{u}] z))) :=
    associator_naturality_middle (w ⟶[SSet.{u}] x) (eHomEquiv SSet.{u} f) (y ⟶[SSet.{u}] z)
  have hassoc : (eComp SSet.{u} w x y ▷ (y ⟶[SSet.{u}] z)) ≫ eComp SSet.{u} w y z =
      (α_ (w ⟶[SSet.{u}] x) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom ≫
        ((w ⟶[SSet.{u}] x) ◁ eComp SSet.{u} x y z) ≫ eComp SSet.{u} w x z := by
    rw [← Iso.inv_comp_eq]
    exact e_assoc SSet.{u} w x y z
  rw [hassoc, ← Category.assoc _ ((α_ _ _ _).hom), hnat, Category.assoc, ← Category.assoc, htri]

private theorem eHomWhiskerLeft_after_eComp_general {E : Type (u + 1)} [Category.{u} E]
    [EnrichedOrdinaryCategory SSet.{u} E] {w x y z : E} (f : y ⟶ z) :
    eComp SSet.{u} w x y ≫ eHomWhiskerLeft SSet.{u} w f =
      ((w ⟶[SSet.{u}] x) ◁ eHomWhiskerLeft SSet.{u} x f) ≫ eComp SSet.{u} w x z := by
  unfold eHomWhiskerLeft
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, ← e_assoc SSet.{u} w x y z]
  have h1 : eComp SSet.{u} w x y ≫ (ρ_ (w ⟶[SSet.{u}] y)).inv =
      (ρ_ ((w ⟶[SSet.{u}] x) ⊗ (x ⟶[SSet.{u}] y))).inv ≫ (eComp SSet.{u} w x y ▷ 𝟙_ SSet.{u}) :=
    (rightUnitor_inv_naturality (eComp SSet.{u} w x y)).symm
  have h2 : (ρ_ ((w ⟶[SSet.{u}] x) ⊗ (x ⟶[SSet.{u}] y))).inv =
      ((w ⟶[SSet.{u}] x) ◁ (ρ_ (x ⟶[SSet.{u}] y)).inv) ≫ (α_ _ _ _).inv := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
  rw [← Category.assoc (eComp SSet.{u} w x y), h1, h2]
  simp only [Category.assoc]
  congr 1

private theorem eId_comp_eHomWhiskerLeft_general {E : Type (u + 1)} [Category.{u} E]
    [EnrichedOrdinaryCategory SSet.{u} E] {x y : E} (f : x ⟶ y) :
    eId SSet.{u} x ≫ eHomWhiskerLeft SSet.{u} x f = eHomEquiv SSet.{u} f := by
  unfold eHomWhiskerLeft
  have h1 : eId SSet.{u} x ≫ (ρ_ (x ⟶[SSet.{u}] x)).inv =
      (ρ_ (𝟙_ SSet.{u})).inv ≫ (eId SSet.{u} x ▷ 𝟙_ SSet.{u}) :=
    (rightUnitor_inv_naturality (eId SSet.{u} x)).symm
  have h2 : (ρ_ (𝟙_ SSet.{u})).inv ≫ (𝟙_ SSet.{u} ◁ eHomEquiv SSet.{u} f) =
      eHomEquiv SSet.{u} f ≫ (λ_ (x ⟶[SSet.{u}] y)).inv := by
    have hunit : (ρ_ (𝟙_ SSet.{u})).inv = (λ_ (𝟙_ SSet.{u})).inv := by
      apply CartesianMonoidalCategory.hom_ext <;> (ext n ⟨⟩; rfl)
    rw [hunit, leftUnitor_inv_naturality]
  rw [← Category.assoc, h1, Category.assoc,
    ← MonoidalCategory.whisker_exchange_assoc, ← Category.assoc, h2, Category.assoc, e_id_comp,
    Category.comp_id]

private theorem eId_comp_eHomWhiskerRight_general {E : Type (u + 1)} [Category.{u} E]
    [EnrichedOrdinaryCategory SSet.{u} E] {x y : E} (f : x ⟶ y) :
    eId SSet.{u} y ≫ eHomWhiskerRight SSet.{u} f y = eHomEquiv SSet.{u} f := by
  unfold eHomWhiskerRight
  have h1 : eId SSet.{u} y ≫ (λ_ (y ⟶[SSet.{u}] y)).inv =
      (λ_ (𝟙_ SSet.{u})).inv ≫ (𝟙_ SSet.{u} ◁ eId SSet.{u} y) :=
    (leftUnitor_inv_naturality (eId SSet.{u} y)).symm
  have h2 : (λ_ (𝟙_ SSet.{u})).inv ≫ (eHomEquiv SSet.{u} f ▷ 𝟙_ SSet.{u}) =
      eHomEquiv SSet.{u} f ≫ (ρ_ (x ⟶[SSet.{u}] y)).inv := by
    have hunit : (λ_ (𝟙_ SSet.{u})).inv = (ρ_ (𝟙_ SSet.{u})).inv := by
      apply CartesianMonoidalCategory.hom_ext <;> (ext n ⟨⟩; rfl)
    rw [hunit, rightUnitor_inv_naturality]
  rw [← Category.assoc, h1, Category.assoc,
    MonoidalCategory.whisker_exchange_assoc, ← Category.assoc, h2, Category.assoc, e_comp_id,
    Category.comp_id]

/-- The enriched left adjoint `|-|_X : (Bᵒᵖ ⥤ SSet.{u}) ⥤ Over X`, lifted from the simplicial
adjunction isomorphism `RelativeRealization.mappingSpaceIso` (HTT Prop 7.1.2.3). -/
@[expose]
def relativeRealizationEnrichedFunctor :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    EnrichedFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u}) (Over X) :=
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  let G := relativeSingularOnBasisEnrichedFunctor X B
  let adj := relativeRealizationAdjunction X B
  let H (F : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
      (F ⟶[SSet.{u}] G.obj p) ≅ ((relativeRealizationFunctor X B).obj F ⟶[SSet.{u}] p) :=
    (RelativeRealization.mappingSpaceIso p F).symm
  have hHinv (F : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
      (H F p).inv = G.map ((relativeRealizationFunctor X B).obj F) p ≫
        eHomWhiskerRight SSet.{u} (adj.unit.app F) (G.obj p) :=
    (relativeRealization_enrichedAdjunctionHom_eq X B F p).symm
  { obj := fun F ↦ (relativeRealizationFunctor X B).obj F
    map := fun F₁ F₂ ↦
      eHomWhiskerLeft SSet.{u} F₁ (adj.unit.app F₂) ≫
        (H F₁ ((relativeRealizationFunctor X B).obj F₂)).hom
    map_id := fun F ↦ by
      apply (cancel_mono (H F ((relativeRealizationFunctor X B).obj F)).inv).1
      rw [Category.assoc, Category.assoc (eHomWhiskerLeft _ _ _), Iso.hom_inv_id, Category.comp_id,
        hHinv, ← Category.assoc, G.map_id, eId_comp_eHomWhiskerLeft_general,
        eId_comp_eHomWhiskerRight_general]
      rfl
    map_comp := fun F₁ F₂ F₃ ↦ by
      apply (cancel_mono (H F₁ ((relativeRealizationFunctor X B).obj F₃)).inv).1
      rw [Category.assoc, Category.assoc (eHomWhiskerLeft _ _ _), Iso.hom_inv_id, Category.comp_id,
        eHomWhiskerLeft_after_eComp_general, Category.assoc, hHinv,
        ← Category.assoc (eComp SSet.{u} _ _ _), G.map_comp,
        Category.assoc, eHomWhiskerRight_after_eComp]
      have hL1 : ((eHomWhiskerLeft SSet.{u} F₁ (adj.unit.app F₂) ≫
            (H F₁ ((relativeRealizationFunctor X B).obj F₂)).hom) ≫
            G.map _ _) ≫ eHomWhiskerRight SSet.{u} (adj.unit.app F₁) _ =
          eHomWhiskerLeft SSet.{u} F₁ (adj.unit.app F₂) := by
        rw [Category.assoc, Category.assoc, ← hHinv, Iso.hom_inv_id, Category.comp_id]
      have hL : (((eHomWhiskerLeft SSet.{u} F₁ (adj.unit.app F₂) ≫
            (H F₁ ((relativeRealizationFunctor X B).obj F₂)).hom) ⊗ₘ
          (eHomWhiskerLeft SSet.{u} F₂ (adj.unit.app F₃) ≫
            (H F₂ ((relativeRealizationFunctor X B).obj F₃)).hom)) ≫
          (G.map _ _ ⊗ₘ G.map _ _)) ≫
          (eHomWhiskerRight SSet.{u} (adj.unit.app F₁) _ ▷ _) =
        (eHomWhiskerLeft SSet.{u} F₁ (adj.unit.app F₂) ⊗ₘ
          ((eHomWhiskerLeft SSet.{u} F₂ (adj.unit.app F₃) ≫
            (H F₂ ((relativeRealizationFunctor X B).obj F₃)).hom) ≫ G.map _ _)) := by
        rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hL1]
      rw [← Category.assoc _ (G.map _ _ ⊗ₘ G.map _ _),
        ← Category.assoc _ (eHomWhiskerRight _ _ _ ▷ _), hL]
      rw [MonoidalCategory.tensorHom_def' (eHomWhiskerLeft SSet.{u} F₁ (adj.unit.app F₂)),
        Category.assoc]
      dsimp only [Functor.id_obj, Functor.comp_obj]
      rw [eHomWhiskerLeft_eComp_eq_right_general, ← MonoidalCategory.whiskerLeft_comp_assoc]
      congr 2
      rw [Category.assoc, ← hHinv, Category.assoc, Iso.hom_inv_id, Category.comp_id] }

private theorem relativeRealization_naturalSource (a b : Bᵒᵖ ⥤ SSet.{u}) (d : Over X) :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    let F := relativeRealizationEnrichedFunctor X B
    let G := relativeSingularOnBasisEnrichedFunctor X B
    let H (c : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
        (c ⟶[SSet.{u}] G.obj p) ≅ (F.obj c ⟶[SSet.{u}] p) :=
      (RelativeRealization.mappingSpaceIso p c).symm
    (F.map a b ⊗ₘ (H b d).hom) ≫ eComp SSet.{u} (F.obj a) (F.obj b) d =
      eComp SSet.{u} a b (G.obj d) ≫ (H a d).hom := by
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let F := relativeRealizationEnrichedFunctor X B
  let G := relativeSingularOnBasisEnrichedFunctor X B
  let adj := relativeRealizationAdjunction X B
  let H (c : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
      (c ⟶[SSet.{u}] G.obj p) ≅ (F.obj c ⟶[SSet.{u}] p) :=
    (RelativeRealization.mappingSpaceIso p c).symm
  have hHinv (c : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
      (H c p).inv = G.map (F.obj c) p ≫ eHomWhiskerRight SSet.{u} (adj.unit.app c) (G.obj p) :=
    (relativeRealization_enrichedAdjunctionHom_eq X B c p).symm
  apply (cancel_mono (H a d).inv).1
  change ((F.map a b ⊗ₘ (H b d).hom) ≫ eComp SSet.{u} (F.obj a) (F.obj b) d) ≫ (H a d).inv =
    (eComp SSet.{u} a b (G.obj d) ≫ (H a d).hom) ≫ (H a d).inv
  rw [Category.assoc, Category.assoc (eComp SSet.{u} _ _ _), Iso.hom_inv_id, Category.comp_id,
    hHinv, ← Category.assoc (eComp SSet.{u} _ _ _), G.map_comp, Category.assoc,
    eHomWhiskerRight_after_eComp]
  have hL1 : (F.map a b ≫ G.map (F.obj a) (F.obj b)) ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app a) (G.obj (F.obj b)) =
      eHomWhiskerLeft SSet.{u} a (adj.unit.app b) := by
    change ((eHomWhiskerLeft SSet.{u} a (adj.unit.app b) ≫ (H a (F.obj b)).hom) ≫
        G.map (F.obj a) (F.obj b)) ≫ eHomWhiskerRight SSet.{u} (adj.unit.app a) (G.obj (F.obj b)) = _
    rw [Category.assoc, Category.assoc, ← hHinv, Iso.hom_inv_id, Category.comp_id]
  have hL : (((F.map a b ⊗ₘ (H b d).hom) ≫ (G.map (F.obj a) (F.obj b) ⊗ₘ G.map (F.obj b) d)) ≫
      (eHomWhiskerRight SSet.{u} (adj.unit.app a) (G.obj (F.obj b)) ▷
        (G.obj (F.obj b) ⟶[SSet.{u}] G.obj d))) =
      (eHomWhiskerLeft SSet.{u} a (adj.unit.app b) ⊗ₘ ((H b d).hom ≫ G.map (F.obj b) d)) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, hL1]
  rw [← Category.assoc _ (G.map _ _ ⊗ₘ G.map _ _),
    ← Category.assoc _ (eHomWhiskerRight _ _ _ ▷ _), hL]
  rw [MonoidalCategory.tensorHom_def' (eHomWhiskerLeft SSet.{u} a (adj.unit.app b)),
    Category.assoc]
  dsimp only [Functor.id_obj, Functor.comp_obj, F, G, relativeRealizationEnrichedFunctor]
  rw [eHomWhiskerLeft_eComp_eq_right_general, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hR : ((H b d).hom ≫ (relativeSingularOnBasisEnrichedFunctor X B).map
        ((relativeRealizationFunctor X B).obj b) d) ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app b)
        ((relativeSingularOnBasisEnrichedFunctor X B).obj d) = 𝟙 _ := by
    change ((H b d).hom ≫ G.map (F.obj b) d) ≫
      eHomWhiskerRight SSet.{u} (adj.unit.app b) (G.obj d) = 𝟙 _
    rw [Category.assoc, ← hHinv, Iso.hom_inv_id]
  rw [hR, MonoidalCategory.whiskerLeft_id, Category.id_comp]

private theorem relativeRealization_naturalTarget (c : Bᵒᵖ ⥤ SSet.{u}) (a b : Over X) :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    let F := relativeRealizationEnrichedFunctor X B
    let G := relativeSingularOnBasisEnrichedFunctor X B
    let H (P : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
        (P ⟶[SSet.{u}] G.obj p) ≅ (F.obj P ⟶[SSet.{u}] p) :=
      (RelativeRealization.mappingSpaceIso p P).symm
    ((H c a).hom ▷ (a ⟶[SSet.{u}] b)) ≫ eComp SSet.{u} (F.obj c) a b =
      ((c ⟶[SSet.{u}] G.obj a) ◁ G.map a b) ≫ eComp SSet.{u} c (G.obj a) (G.obj b) ≫ (H c b).hom := by
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let F := relativeRealizationEnrichedFunctor X B
  let G := relativeSingularOnBasisEnrichedFunctor X B
  let adj := relativeRealizationAdjunction X B
  let H (P : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
      (P ⟶[SSet.{u}] G.obj p) ≅ (F.obj P ⟶[SSet.{u}] p) :=
    (RelativeRealization.mappingSpaceIso p P).symm
  have hHinv (P : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
      (H P p).inv = G.map (F.obj P) p ≫ eHomWhiskerRight SSet.{u} (adj.unit.app P) (G.obj p) :=
    (relativeRealization_enrichedAdjunctionHom_eq X B P p).symm
  apply (cancel_mono (H c b).inv).1
  rw [Category.assoc, Category.assoc, Category.assoc (eComp SSet.{u} c _ _), Iso.hom_inv_id,
    Category.comp_id, hHinv, ← Category.assoc (eComp SSet.{u} (F.obj c) a b), G.map_comp,
    Category.assoc, eHomWhiskerRight_after_eComp]
  have h1 : (((H c a).hom ▷ (a ⟶[SSet.{u}] b)) ≫ (G.map (F.obj c) a ⊗ₘ G.map a b)) ≫
      (eHomWhiskerRight SSet.{u} (adj.unit.app c) (G.obj a) ▷ (G.obj a ⟶[SSet.{u}] G.obj b)) =
      (c ⟶[SSet.{u}] G.obj a) ◁ G.map a b := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id, Category.assoc, ← hHinv, Iso.hom_inv_id,
      MonoidalCategory.id_tensorHom]
  rw [← Category.assoc _ (G.map _ _ ⊗ₘ G.map _ _),
    ← Category.assoc _ (eHomWhiskerRight _ _ _ ▷ _), h1]
  rfl

/-- The enriched adjunction `relativeRealizationEnrichedFunctor ⊣ relativeSingularOnBasisEnrichedFunctor`
in `SplitUniverseQuillen.EnrichedAdjunction` format. -/
def relativeRealizationEnrichedAdjunction :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    SplitUniverseQuillen.EnrichedAdjunction
      (relativeRealizationEnrichedFunctor X B)
      (relativeSingularOnBasisEnrichedFunctor X B) :=
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  SplitUniverseQuillen.EnrichedAdjunction.ofHomIso
    (fun c d ↦ (RelativeRealization.mappingSpaceIso d c).symm)
    (fun a b d ↦ relativeRealization_naturalSource X B a b d)
    (fun c a b ↦ relativeRealization_naturalTarget X B c a b)

private theorem counitMate_relativeRealizationEnrichedAdjunction
    (c : Bᵒᵖ ⥤ SSet.{u}) (d : Over X) :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    counitMate (relativeRealizationEnrichedFunctor X B) (relativeSingularOnBasisEnrichedFunctor X B)
      c d ((relativeRealizationEnrichedAdjunction X B).counit.app d) =
      (RelativeRealization.mappingSpaceIso d c).inv := by
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let F := relativeRealizationEnrichedFunctor X B
  let G := relativeSingularOnBasisEnrichedFunctor X B
  let H (P : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
      (P ⟶[SSet.{u}] G.obj p) ≅ (F.obj P ⟶[SSet.{u}] p) :=
    (RelativeRealization.mappingSpaceIso p P).symm
  unfold counitMate eHomWhiskerLeft
  change F.map c (G.obj d) ≫ (ρ_ _).inv ≫ _ ◁ (eId SSet.{u} (G.obj d) ≫ (H (G.obj d) d).hom) ≫
    eComp SSet.{u} (F.obj c) (F.obj (G.obj d)) d = (H c d).hom
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro f
  have h := congrArg (fun k : ((c ⟶[SSet.{u}] G.obj d) ⊗ (G.obj d ⟶[SSet.{u}] G.obj d)) ⟶
    (F.obj c ⟶[SSet.{u}] d) ↦ k.app n (f, (eId SSet.{u} (G.obj d)).app n PUnit.unit))
    (relativeRealization_naturalSource X B c (G.obj d) d)
  have hId := congrArg (fun k : (c ⟶[SSet.{u}] G.obj d) ⟶ _ ↦ k.app n f)
    (e_comp_id SSet.{u} c (G.obj d))
  change (eComp SSet.{u} c (G.obj d) (G.obj d)).app n
    (f, (eId SSet.{u} (G.obj d)).app n PUnit.unit) = f at hId
  change _ = (H c d).hom.app n ((eComp SSet.{u} c (G.obj d) (G.obj d)).app n
    (f, (eId SSet.{u} (G.obj d)).app n PUnit.unit)) at h
  rw [hId] at h
  exact h

/-- The ordinary adjunction on `ForgetEnrichment` associated to `relativeRealizationEnrichedFunctor`
and `relativeSingularOnBasisEnrichedFunctor`. -/
def relativeRealizationForgetAdjunction :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    (relativeRealizationEnrichedFunctor X B).forget ⊣
      (relativeSingularOnBasisEnrichedFunctor X B).forget := by
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  let F := relativeRealizationEnrichedFunctor X B
  let G := relativeSingularOnBasisEnrichedFunctor X B
  let H (c : Bᵒᵖ ⥤ SSet.{u}) (d : Over X) :
      (c ⟶[SSet.{u}] G.obj d) ≅ (F.obj c ⟶[SSet.{u}] d) :=
    (RelativeRealization.mappingSpaceIso d c).symm
  have homTo_inj : ∀ {E : Type (u + 1)} [EnrichedCategory SSet.{u} E]
      {x y : ForgetEnrichment SSet.{u} E} {a b : x ⟶ y},
      ForgetEnrichment.homTo SSet.{u} a = ForgetEnrichment.homTo SSet.{u} b → a = b := by
    intro E _ x y a b h
    rw [← ForgetEnrichment.homOf_homTo SSet.{u} a, ← ForgetEnrichment.homOf_homTo SSet.{u} b, h]
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun c d ↦
        { toFun := fun f ↦
            ForgetEnrichment.homOf SSet.{u}
              (ForgetEnrichment.homTo SSet.{u} f ≫
                (H (ForgetEnrichment.to SSet.{u} c) (ForgetEnrichment.to SSet.{u} d)).inv)
          invFun := fun g ↦
            ForgetEnrichment.homOf SSet.{u}
              (ForgetEnrichment.homTo SSet.{u} g ≫
                (H (ForgetEnrichment.to SSet.{u} c) (ForgetEnrichment.to SSet.{u} d)).hom)
          left_inv := fun f ↦ homTo_inj (by
            simp only [ForgetEnrichment.homTo_homOf, Category.assoc, Iso.inv_hom_id,
              Category.comp_id])
          right_inv := fun g ↦ homTo_inj (by
            simp only [ForgetEnrichment.homTo_homOf, Category.assoc, Iso.hom_inv_id,
              Category.comp_id]) }
      homEquiv_naturality_left_symm := fun {c₁ c₂ d} f g ↦ homTo_inj (by
        simp only [ForgetEnrichment.homTo_comp]
        change ((λ_ (𝟙_ SSet.{u})).inv ≫
            (ForgetEnrichment.homTo SSet.{u} f ⊗ₘ ForgetEnrichment.homTo SSet.{u} g) ≫
            eComp SSet.{u} _ _ _) ≫ (H _ _).hom =
          (λ_ (𝟙_ SSet.{u})).inv ≫
            ((ForgetEnrichment.homTo SSet.{u} f ≫ F.map _ _) ⊗ₘ
              (ForgetEnrichment.homTo SSet.{u} g ≫ (H _ _).hom)) ≫
            eComp SSet.{u} _ _ _
        rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc,
          relativeRealization_naturalSource X B]
        rfl)
      homEquiv_naturality_right := fun {c d₁ d₂} f g ↦ homTo_inj (by
        simp only [ForgetEnrichment.homTo_comp]
        change ((λ_ (𝟙_ SSet.{u})).inv ≫
            (ForgetEnrichment.homTo SSet.{u} f ⊗ₘ ForgetEnrichment.homTo SSet.{u} g) ≫
            eComp SSet.{u} _ _ _) ≫ (H _ _).inv =
          (λ_ (𝟙_ SSet.{u})).inv ≫
            ((ForgetEnrichment.homTo SSet.{u} f ≫ (H _ _).inv) ⊗ₘ
              (ForgetEnrichment.homTo SSet.{u} g ≫ G.map _ _)) ≫ eComp SSet.{u} _ _ _
        rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc]
        congr 2) }

private theorem relativeRealizationForget_map_eq :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    ∀ {c₁ c₂ : ForgetEnrichment SSet.{u} (Bᵒᵖ ⥤ SSet.{u})} (f : c₁ ⟶ c₂),
      (ForgetEnrichment.equiv SSet.{u} (D := Over X)).functor.map
        ((relativeRealizationEnrichedFunctor X B).forget.map f) =
      (relativeRealizationFunctor X B).map
        ((ForgetEnrichment.equiv SSet.{u} (D := Bᵒᵖ ⥤ SSet.{u})).functor.map f) := by
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := spacesOverBaseEnrichedOrdinaryCategory X
  intro c₁ c₂ f
  let adj := relativeRealizationAdjunction X B
  let u : ForgetEnrichment.to SSet.{u} c₁ ⟶ ForgetEnrichment.to SSet.{u} c₂ :=
    (ForgetEnrichment.equiv SSet.{u} (D := Bᵒᵖ ⥤ SSet.{u})).functor.map f
  let v : (relativeRealizationFunctor X B).obj (ForgetEnrichment.to SSet.{u} c₁) ⟶
      (relativeRealizationFunctor X B).obj (ForgetEnrichment.to SSet.{u} c₂) :=
    (ForgetEnrichment.equiv SSet.{u} (D := Over X)).functor.map
      ((relativeRealizationEnrichedFunctor X B).forget.map f)
  change v = (relativeRealizationFunctor X B).map u
  apply (adj.homEquiv (ForgetEnrichment.to SSet.{u} c₁)
    ((relativeRealizationFunctor X B).obj (ForgetEnrichment.to SSet.{u} c₂))).injective
  apply (eHomEquiv SSet.{u}).injective
  have h1 : eHomEquiv SSet.{u} (adj.homEquiv _ _ v) =
      eHomEquiv SSet.{u} v ≫ enrichedAdjunctionHom adj _ _ := by
    rw [adj.homEquiv_unit, enrichedAdjunctionHom, ← Category.assoc]
    have hG : eHomEquiv SSet.{u} v ≫ (relativeSingularOnBasisEnrichedFunctor X B).map _ _ =
        eHomEquiv SSet.{u} ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map v) :=
      rfl
    rw [hG]
    unfold eHomWhiskerRight
    rw [eHomEquiv_comp]
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl
  rw [h1, relativeRealization_enrichedAdjunctionHom_eq]
  have he1 : eHomEquiv SSet.{u} v =
      ForgetEnrichment.homTo SSet.{u} f ≫
        (relativeRealizationEnrichedFunctor X B).map
          (ForgetEnrichment.to SSet.{u} c₁) (ForgetEnrichment.to SSet.{u} c₂) :=
    (eHomEquiv SSet.{u}).apply_symm_apply _
  rw [he1, Category.assoc]
  change ForgetEnrichment.homTo SSet.{u} f ≫
      (eHomWhiskerLeft SSet.{u} _ (adj.unit.app _) ≫
        (RelativeRealization.mappingSpaceIso _ _).inv) ≫
      (RelativeRealization.mappingSpaceIso _ _).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h2 : adj.homEquiv _ _ ((relativeRealizationFunctor X B).map u) =
      u ≫ adj.unit.app (ForgetEnrichment.to SSet.{u} c₂) := by
    rw [adj.homEquiv_unit]
    exact (adj.unit.naturality u).symm
  rw [h2]
  have he2 : eHomEquiv SSet.{u} u = ForgetEnrichment.homTo SSet.{u} f :=
    (eHomEquiv SSet.{u}).apply_symm_apply _
  rw [← he2]
  unfold eHomWhiskerLeft
  rw [eHomEquiv_comp]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl

/-- `relativeRealizationForgetAdjunction X B` is a Quillen adjunction on `ForgetEnrichment`. -/
theorem relativeRealizationForget_isQuillenAdjunction :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    letI := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
    letI := forgetEnrichmentModelCategory (Over X)
    IsQuillenAdjunction (relativeRealizationForgetAdjunction X B) := by
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  let := forgetEnrichmentModelCategory (Over X)
  have hq := relativeRealization_isQuillenAdjunction X B
  refine ⟨fun {c₁ c₂} i hi ↦ ?_, fun {c₁ c₂} i hi ↦ ?_⟩
  · change cofibrations (Over X)
      ((ForgetEnrichment.equiv SSet.{u} (D := Over X)).functor.map
        ((relativeRealizationEnrichedFunctor X B).forget.map i))
    rw [relativeRealizationForget_map_eq X B i]
    exact hq.map_cofibration _ hi
  · change trivialCofibrations (Over X)
      ((ForgetEnrichment.equiv SSet.{u} (D := Over X)).functor.map
        ((relativeRealizationEnrichedFunctor X B).forget.map i))
    rw [relativeRealizationForget_map_eq X B i]
    exact hq.map_trivialCofibration _ hi

/-- **Derived Quillen adjunction (HTT Proposition 5.2.4.6 applied to Proposition 7.1.2.3)**:
the adjunction `|-|_X ⊣ Sing_X|_B` induces a `QuasicategoryAdjunction` between
`N((Bᵒᵖ ⥤ SSet)^\circ_proj)` and `N(Top^\circ_{/X})`. -/
def relativeDerivedAdjunction :
    QuasicategoryAdjunction
      (projectivePresheafBifibrantNerve B)
      (spacesOverBaseBifibrantNerve X B) :=
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := projectiveKanQuillenModelCategory Bᵒᵖ
  letI := spacesOverBaseModelCategory X B
  letI := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  letI := forgetEnrichmentModelCategory (Over X)
  SplitUniverseQuillen.originalAdjunction
    (relativeRealizationForget_isQuillenAdjunction X B)
    (forgetEnrichmentHomAxioms (Bᵒᵖ ⥤ SSet.{u}) (projectiveKanQuillen_isSimplicialModelCategory B))
    (forgetEnrichmentHomAxioms (Over X) (spacesOverBase_isSimplicialModelCategory X B))
    (relativeRealizationEnrichedAdjunction X B)

/-- `N(Top^\circ_{/X})` is a quasicategory. -/
instance spacesOverBaseBifibrantNerve_quasicategory :
    (spacesOverBaseBifibrantNerve X B).Quasicategory :=
  (relativeDerivedAdjunction X B).targetQuasicategory

/-- `N((Pᵒᵖ ⥤ SSet)^\circ_proj)` is a quasicategory for any preorder `P` (here shown for any
family of opens `B`, and in general via `projectiveKanQuillen_isSimplicialModelCategory`). -/
instance projectivePresheafBifibrantNerve_quasicategory (P : Type u) [Preorder P] :
    (projectivePresheafBifibrantNerve P).Quasicategory := by
  let := simplicialPresheafEnrichedOrdinaryCategory P
  let := projectiveKanQuillenModelCategory Pᵒᵖ
  let := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
  let hA := forgetEnrichmentHomAxioms (Pᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory P)
  refine @CategoryTheory.SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{u} (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u}))) _ _ ?_
  intro x y
  let a : ForgetEnrichment SSet.{u} (Pᵒᵖ ⥤ SSet.{u}) :=
    ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} x).val
  let b : ForgetEnrichment SSet.{u} (Pᵒᵖ ⥤ SSet.{u}) :=
    ForgetEnrichment.of SSet.{u} (ForgetEnrichment.to SSet.{u} y).val
  have : IsCofibrant a := (ForgetEnrichment.to SSet.{u} x).property.1
  have : IsFibrant b := (ForgetEnrichment.to SSet.{u} y).property.2
  have hfib : Fibration (eHomWhiskerLeft SSet.{u} a (terminal.from b)) := by
    let i := initial.to a
    have : IsIso (eHomWhiskerLeft SSet.{u} (⊥_ (ForgetEnrichment SSet.{u} (Pᵒᵖ ⥤ SSet.{u})))
        (terminal.from b)) :=
      isIso_of_isTerminal (hA.initialHom b) (hA.initialHom _) _
    let π := pullback.snd (eHomWhiskerLeft SSet.{u} (⊥_ _) (terminal.from b))
      (eHomWhiskerRight SSet.{u} i (⊤_ _))
    have : IsIso π := inferInstanceAs (IsIso (pullback.snd _ _))
    have he : homGap.{u, u + 1} (Pᵒᵖ ⥤ SSet.{u}) i (terminal.from b) ≫ π =
        eHomWhiskerLeft SSet.{u} a (terminal.from b) := pullback.lift_snd _ _ _
    rw [← he]
    have := (hA.gap i (terminal.from b)).1
    infer_instance
  exact (isFibrant_iff_of_isTerminal _ (hA.homTerminal a)).2 hfib

end EnrichedAdjunction

/-! ### Section 2: Collage evaluation, homotopy `R_X ≫ Ψ_B ≃ singPresheafFunctor`, and essential surjectivity -/

section CollageComparison

variable (X : TopCat.{u}) (B : Set (Opens X))

/-- A cylinder `H : A ⊗ Δ[1] ⟶ C` into a quasicategory `C` whose vertex edges are all
equivalences exhibits `ι₀ ≫ H` and `ι₁ ≫ H` as homotopic (`AreHomotopic`). -/
theorem areHomotopic_of_pointwise_isEquivalenceEdge {A C : SSet.{u + 1}} [C.Quasicategory]
    (H : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C)
    (hH : ∀ a : A _⦋0⦌, IsEquivalenceEdge (CartesianMonoidalCategory.lift (SSet.const a)
      (𝟙 (Δ[1] : SSet.{u + 1})) ≫ H)) :
    AreHomotopic (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) := by
  let a : (Δ[1] : SSet.{u + 1}) ⟶ (ihom A).obj C := MonoidalClosed.curry H
  have ha : IsEquivalenceEdge a := (isEquivalenceEdge_iff_pointwise a).2 fun v ↦ by
    rw [MonoidalClosed.uncurry_curry]
    exact hH v
  let : ((ihom A).obj C).Quasicategory := functorSimplicialSet_quasicategory A C
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv a)).InvStruct :=
    (isIso_homMk_iff_nonempty_invStruct _).1 ha
  obtain ⟨e⟩ := edgeIso_of_invStruct a hInv
  have hsrc : edgeSource a = functionSpaceVertexEquiv A C (SSet.ι₀ ≫ H) := by
    apply (functionSpaceVertexEquiv A C).symm.injective
    rw [Equiv.symm_apply_apply]
    change (functionSpaceVertexEquiv A C).symm
      ((MonoidalClosed.curry H).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = SSet.ι₀ ≫ H
    rw [curry_vertex H (stdSimplex.obj₀Equiv.symm 0)]
    rfl
  have htgt : edgeTarget a = functionSpaceVertexEquiv A C (SSet.ι₁ ≫ H) := by
    apply (functionSpaceVertexEquiv A C).symm.injective
    rw [Equiv.symm_apply_apply]
    change (functionSpaceVertexEquiv A C).symm
      ((MonoidalClosed.curry H).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = SSet.ι₁ ≫ H
    rw [curry_vertex H (stdSimplex.obj₀Equiv.symm 1)]
    rfl
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (Quotient.sound ⟨eqToIso (congrArg HomotopyCategory.mk hsrc.symm) ≪≫ e ≪≫
      eqToIso (congrArg HomotopyCategory.mk htgt)⟩)

private theorem yonedaEquiv_δ {X : SSet.{u + 1}} (e : (Δ[1] : SSet.{u + 1}) ⟶ X) (i : Fin 2) :
    X.δ i (SSet.yonedaEquiv e) = SSet.yonedaEquiv (stdSimplex.δ i ≫ e) :=
  (e.naturality_apply (SimplexCategory.δ i).op (SSet.yonedaEquiv (𝟙 _))).symm

private theorem bivariate_edge_of_simplex {A : Type (u + 1)} [EnrichedCategory SSet.{u} A]
    {C : Type u} [SmallCategory C] (D : BivariateKanData A C)
    (ep : (Δ[1] : SSet.{u + 1}) ⟶ originalNerve.{u, u + 1} A) (c : C)
    (a b : A) (hA0 : (SSet.yonedaEquiv ep).obj ⟨⟨0⟩⟩ = a)
    (hA1 : (SSet.yonedaEquiv ep).obj ⟨⟨1⟩⟩ = b)
    (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b))
    (h01 : ∀ (d : SimplexCategoryᵒᵖ) (q : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨1⟩⟩).obj d),
      ((SSet.yonedaEquiv ep).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d q =
        (hA0.symm ▸ hA1.symm ▸ p : 𝟙_ SSet.{u} ⟶ ((SSet.yonedaEquiv ep).obj ⟨⟨0⟩⟩ ⟶[SSet.{u}]
          (SSet.yonedaEquiv ep).obj ⟨⟨1⟩⟩)).app d PUnit.unit) :
    SSet.yonedaEquiv (CartesianMonoidalCategory.lift
        (SSet.const (ULift.up.{u + 1} (nerveEquiv.symm c))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ◁ ep) ≫ D.toSpacesUncurry) =
    (spacesEdgeOfHom ((eHomEquiv SSet.{u}).symm (p ≫ D.mapA c))).edge := by
  subst hA0; subst hA1
  let eA : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (ForgetEnrichment SSet.{u} A) := SSet.yonedaEquiv ep
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) fun i j ↦ ?_
  · rcases i with ⟨⟨i⟩⟩; fin_cases i <;> rfl
  · ext d : 2; ext q
    let q : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len := q
    have hij : i.as.down ≤ j.as.down := pathDownLE (i := i) (j := j) (q.obj 0)
    rcases i with ⟨⟨i⟩⟩; rcases j with ⟨⟨j⟩⟩
    fin_cases i <;> fin_cases j
    · change ((eA.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩ ≫ D.mapA c ≫
          eHomWhiskerLeft SSet.{u} (D.obj (eA.obj ⟨⟨0⟩⟩) c) (D.mapC (eA.obj ⟨⟨0⟩⟩) (𝟙 c))).app d q) = _
      rw [D.mapC_id, eHomWhiskerLeft_id_kan, Category.comp_id]
      have h00 : (eA.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app d q = (eId SSet.{u} (eA.obj ⟨⟨0⟩⟩)).app d PUnit.unit := by
        have hsub : Subsingleton (SimplicialThickening.Path (ULift.up.{u} (0 : Fin 2))
            (ULift.up.{u} (0 : Fin 2))) :=
          SimplicialThickening.Path.subsingleton_of_forall_not_lt (fun ⟨k⟩ h1 h2 ↦ lt_asymm h1 h2)
        let q₀ : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨0⟩⟩) _⦋0⦌ :=
          nerveEquiv.symm (SimplicialThickening.Path.Icc (le_refl (ULift.up.{u} (0 : Fin 2))))
        have hq : q = ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨0⟩⟩).map
            (SimplexCategory.const d.unop ⦋0⦌ 0).op q₀ := by
          apply ComposableArrows.ext (fun _ ↦ hsub.elim _ _)
          intro k₁ k₂; apply Subsingleton.elim
        rw [hq, (eA.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).naturality_apply]
        have h0 : (eA.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app (op ⦋0⦌) q₀ =
            (eId SSet.{u} (eA.obj ⟨⟨0⟩⟩)).app (op ⦋0⦌) PUnit.unit := by
          have hq₀ : (eId SSet.{u} (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))).app
              (op ⦋0⦌) PUnit.unit = q₀ := by
            apply ComposableArrows.ext (fun _ ↦ hsub.elim _ _); intro _ _; apply Subsingleton.elim
          rw [← hq₀]
          exact congrFun (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ (φ.app (op ⦋0⦌) : _ → _))
            (eA.map_id ⟨⟨0⟩⟩)) PUnit.unit
        rw [h0]
        exact ((eId SSet.{u} (eA.obj ⟨⟨0⟩⟩)).naturality_apply
          (SimplexCategory.const d.unop ⦋0⦌ 0).op PUnit.unit).symm
      change (D.mapA c).app d ((eA.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app d q) =
        (eId SSet.{u} (D.obj (eA.obj ⟨⟨0⟩⟩) c)).app d PUnit.unit
      rw [h00]
      exact congrFun (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ (φ.app d : _ → _))
        (D.mapA_id (eA.obj ⟨⟨0⟩⟩) c)) PUnit.unit
    · change ((eA.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ D.mapA c ≫
          eHomWhiskerLeft SSet.{u} (D.obj (eA.obj ⟨⟨0⟩⟩) c) (D.mapC (eA.obj ⟨⟨1⟩⟩) (𝟙 c))).app d q) = _
      rw [D.mapC_id, eHomWhiskerLeft_id_kan, Category.comp_id]
      change (D.mapA c).app d ((eA.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d q) =
        (eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm (p ≫ D.mapA c))).app d PUnit.unit
      rw [h01 d q, Equiv.apply_symm_apply]
      rfl
    · exact absurd hij (by decide)
    · change ((eA.map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩ ≫ D.mapA c ≫
          eHomWhiskerLeft SSet.{u} (D.obj (eA.obj ⟨⟨1⟩⟩) c) (D.mapC (eA.obj ⟨⟨1⟩⟩) (𝟙 c))).app d q) = _
      rw [D.mapC_id, eHomWhiskerLeft_id_kan, Category.comp_id]
      have h11 : (eA.map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩).app d q = (eId SSet.{u} (eA.obj ⟨⟨1⟩⟩)).app d PUnit.unit := by
        have hsub : Subsingleton (SimplicialThickening.Path (ULift.up.{u} (1 : Fin 2))
            (ULift.up.{u} (1 : Fin 2))) :=
          SimplicialThickening.Path.subsingleton_of_forall_not_lt (fun ⟨k⟩ h1 h2 ↦ lt_asymm h1 h2)
        let q₁ : ((⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨1⟩⟩) _⦋0⦌ :=
          nerveEquiv.symm (SimplicialThickening.Path.Icc (le_refl (ULift.up.{u} (1 : Fin 2))))
        have hq : q = ((⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨1⟩⟩).map
            (SimplexCategory.const d.unop ⦋0⦌ 0).op q₁ := by
          apply ComposableArrows.ext (fun _ ↦ hsub.elim _ _)
          intro k₁ k₂; apply Subsingleton.elim
        rw [hq, (eA.map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩).naturality_apply]
        have h0 : (eA.map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) q₁ =
            (eId SSet.{u} (eA.obj ⟨⟨1⟩⟩)).app (op ⦋0⦌) PUnit.unit := by
          have hq₁ : (eId SSet.{u} (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))).app
              (op ⦋0⦌) PUnit.unit = q₁ := by
            apply ComposableArrows.ext (fun _ ↦ hsub.elim _ _); intro _ _; apply Subsingleton.elim
          rw [← hq₁]
          exact congrFun (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ (φ.app (op ⦋0⦌) : _ → _))
            (eA.map_id ⟨⟨1⟩⟩)) PUnit.unit
        rw [h0]
        exact ((eId SSet.{u} (eA.obj ⟨⟨1⟩⟩)).naturality_apply
          (SimplexCategory.const d.unop ⦋0⦌ 0).op PUnit.unit).symm
      change (D.mapA c).app d ((eA.map ⟨⟨1⟩⟩ ⟨⟨1⟩⟩).app d q) =
        (eId SSet.{u} (D.obj (eA.obj ⟨⟨1⟩⟩) c)).app d PUnit.unit
      rw [h11]
      exact congrFun (congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ (φ.app d : _ → _))
        (D.mapA_id (eA.obj ⟨⟨1⟩⟩) c)) PUnit.unit

private theorem originalNerveEdgeOfPoint_map_apply {A : Type (u + 1)} [EnrichedCategory SSet.{u} A]
    {a b : A} (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b))
    (eA : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (ForgetEnrichment SSet.{u} A))
    (heA : eA = SSet.yonedaEquiv (originalNerveEdgeOfPoint.{u, u + 1} p))
    (hA0 : eA.obj ⟨⟨0⟩⟩ = a) (hA1 : eA.obj ⟨⟨1⟩⟩ = b)
    (q₀₁ : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨1⟩⟩) _⦋0⦌) :
    (eA.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) q₀₁ =
      (hA0.symm ▸ hA1.symm ▸ p : 𝟙_ SSet.{u} ⟶
        (eA.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] eA.obj ⟨⟨1⟩⟩)).app (op ⦋0⦌) PUnit.unit := by
  let := (lifted.{u, u + 1} A).str
  let aL : lifted.{u, u + 1} A := a
  let bL : lifted.{u, u + 1} A := b
  let pL : 𝟙_ SSet.{u + 1} ⟶ (aL ⟶[SSet.{u + 1}] bL) :=
    Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫ (SSet.uliftFunctor.{u + 1, u}).map p
  let edgeL := coherentNerveEdgeOfPoint (C := lifted.{u, u + 1} A) (b := aL) (c := bL) pL
  have heA' : eA = nerveSimplexEquiv.{u, u + 1} (ForgetEnrichment SSet.{u} A) (op ⦋1⦌)
      (SSet.yonedaEquiv edgeL.val) := by
    rw [heA]; change SSet.yonedaEquiv (edgeL.val ≫ (nerveLiftIso.{u, u + 1} A).hom) = _
    rw [SSet.yonedaEquiv_comp]; rfl
  have htr := nerveSimplexEquiv_transport.{u, u + 1} (ForgetEnrichment SSet.{u} A) (op ⦋1⦌)
    (SSet.yonedaEquiv edgeL.val)
  rw [← heA'] at htr
  have hpt : coherentNerveEdgeEquiv aL bL edgeL = SSet.unitHomEquiv _ pL := by
    dsimp only [edgeL]; rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
  rw [coherentNerveEdgeEquiv_apply] at hpt
  have hqPath : ((uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
      (ULift.up q₀₁) = coherentIntervalPathIso.{u + 1}.hom.app (op ⦋0⦌) PUnit.unit := by
    change (_ : ComposableArrows (SimplicialThickening.Path coherentIntervalSource.{u + 1}.as
      coherentIntervalTarget.{u + 1}.as) 0) = _
    apply ComposableArrows.ext (fun _ ↦ intervalPathSubsingleton.{u + 1}.elim _ _)
    intro _ _; apply Subsingleton.elim
  have hstep : ∀ (G : EnrichedFunctor SSet.{u + 1} (cosimplicialThickening.{u + 1}.obj ⦋1⦌)
      (lifted.{u, u + 1} A))
      (h0 : G.obj coherentIntervalSource = aL) (h1 : G.obj coherentIntervalTarget = bL)
      (heq : enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) eA =
        (uliftOrdinalEnrichedFunctor.{u, u + 1} 1).comp _ G)
      (hv : SSet.unitHomEquiv _ (coherentIntervalPathIso.{u + 1}.hom ≫
        RightMappingComparison.homMap G h0 h1) = SSet.unitHomEquiv _ pL),
      (eA.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) q₀₁ =
        (hA0.symm ▸ hA1.symm ▸ p : 𝟙_ SSet.{u} ⟶
          (eA.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] eA.obj ⟨⟨1⟩⟩)).app (op ⦋0⦌) PUnit.unit := by
    intro G h0 h1 heq hv
    have hcomp : ∀ (F₁ F₂ : EnrichedFunctor SSet.{u + 1}
        (TransportEnrichment (SSet.uliftFunctor.{u + 1, u}) (SimplicialThickening (ULift.{u} (Fin 2))))
        (TransportEnrichment (SSet.uliftFunctor.{u + 1, u}) (ForgetEnrichment SSet.{u} A)))
        (hF : F₁ = F₂) (x0 : F₁.obj ⟨⟨0⟩⟩ = aL) (x1 : F₁.obj ⟨⟨1⟩⟩ = bL)
        (y0 : F₂.obj ⟨⟨0⟩⟩ = aL) (y1 : F₂.obj ⟨⟨1⟩⟩ = bL),
        (Eq.ndrec (motive := fun u ↦ (u ⟶[SSet.{u + 1}] bL) _⦋0⦌)
          (Eq.ndrec (motive := fun v ↦ (F₁.obj ⟨⟨0⟩⟩ ⟶[SSet.{u + 1}] v) _⦋0⦌)
            ((F₁.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (ULift.up q₀₁)) x1) x0) =
        (Eq.ndrec (motive := fun u ↦ (u ⟶[SSet.{u + 1}] bL) _⦋0⦌)
          (Eq.ndrec (motive := fun v ↦ (F₂.obj ⟨⟨0⟩⟩ ⟶[SSet.{u + 1}] v) _⦋0⦌)
            ((F₂.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (ULift.up q₀₁)) y1) y0) := by
      rintro F₁ _ rfl _ _ _ _; rfl
    have h1' := hcomp _ _ heq hA0 hA1 h0 h1
    have h2' : ∀ (a' b' : lifted.{u, u + 1} A) (h0' : G.obj coherentIntervalSource = a')
        (h1' : G.obj coherentIntervalTarget = b'),
        (Eq.ndrec (motive := fun u ↦ (u ⟶[SSet.{u + 1}] b') _⦋0⦌)
          (Eq.ndrec (motive := fun v ↦ (G.obj coherentIntervalSource ⟶[SSet.{u + 1}] v) _⦋0⦌)
            ((((uliftOrdinalEnrichedFunctor.{u, u + 1} 1).comp _ G).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app
              (op ⦋0⦌) (ULift.up q₀₁)) h1') h0') =
          (RightMappingComparison.homMap G h0' h1').app (op ⦋0⦌)
            (coherentIntervalPathIso.{u + 1}.hom.app (op ⦋0⦌) PUnit.unit) := by
      rintro _ _ rfl rfl
      rw [← hqPath]
      rfl
    have h2 : (Eq.ndrec (motive := fun u ↦ (u ⟶[SSet.{u + 1}] bL) _⦋0⦌)
        (Eq.ndrec (motive := fun v ↦ (G.obj coherentIntervalSource ⟶[SSet.{u + 1}] v) _⦋0⦌)
          ((((uliftOrdinalEnrichedFunctor.{u, u + 1} 1).comp _ G).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app
            (op ⦋0⦌) (ULift.up q₀₁)) h1) h0) = SSet.unitHomEquiv _ pL :=
      (h2' aL bL h0 h1).trans hv
    let toL : A → lifted.{u, u + 1} A := id
    have hL : ∀ (x y : A) (hx : x = a) (hy : y = b) (s : (x ⟶[SSet.{u}] y) _⦋0⦌),
        (Eq.ndrec (motive := fun u : A ↦ (toL u ⟶[SSet.{u + 1}] bL) _⦋0⦌)
          (Eq.ndrec (motive := fun v : A ↦ (toL x ⟶[SSet.{u + 1}] toL v) _⦋0⦌)
            (ULift.up s) hy) hx).down =
        Eq.ndrec (motive := fun u : A ↦ (u ⟶[SSet.{u}] b) _⦋0⦌)
          (Eq.ndrec (motive := fun v : A ↦ (x ⟶[SSet.{u}] v) _⦋0⦌) s hy) hx := by
      rintro _ _ rfl rfl _; rfl
    have hR : ((aL ⟶[SSet.{u + 1}] bL).unitHomEquiv pL).down = p.app (op ⦋0⦌) PUnit.unit := rfl
    have h12 : (Eq.ndrec (motive := fun u ↦ (u ⟶[SSet.{u}] b) _⦋0⦌)
        (Eq.ndrec (motive := fun v ↦ (eA.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] v) _⦋0⦌)
          ((eA.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) q₀₁) hA1) hA0) = p.app (op ⦋0⦌) PUnit.unit :=
      (hL _ _ hA0 hA1 _).symm.trans ((congrArg ULift.down (h1'.trans h2)).trans hR)
    clear heq hv h1' h2' h2 hL hR hcomp hpt htr heA' heA edgeL pL aL bL toL h0 h1 G hqPath
    cases hA0; cases hA1
    exact h12
  exact hstep (SSet.yonedaEquiv edgeL.val)
    ((coherentNerveEdge_source edgeL.val).symm.trans edgeL.property.1)
    ((coherentNerveEdge_target edgeL.val).symm.trans edgeL.property.2) htr hpt

/-- Evaluating `originalNerveEdgeOfPoint p ≫ D.toFunSpaces` at a vertex `c : C` gives
`spacesEdgeOfHom` of the morphism `eHomEquiv.symm (p ≫ D.mapA c)`. -/
theorem bivariate_toFunSpaces_edge_at_vertex {A : Type (u + 1)} [EnrichedCategory SSet.{u} A]
    {C : Type u} [SmallCategory C] (D : BivariateKanData A C) {a b : A}
    (p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)) (c : C) :
    CartesianMonoidalCategory.lift
        (SSet.const (ULift.up.{u + 1} (nerveEquiv.symm c))) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      MonoidalClosed.uncurry (originalNerveEdgeOfPoint.{u, u + 1} p ≫ D.toFunSpaces) =
    SSet.yonedaEquiv.symm
      (spacesEdgeOfHom ((eHomEquiv SSet.{u}).symm (p ≫ D.mapA c))).edge := by
  rw [MonoidalClosed.uncurry_natural_left, BivariateKanData.toFunSpaces,
    MonoidalClosed.uncurry_curry]
  let ep : (Δ[1] : SSet.{u + 1}) ⟶ originalNerve.{u, u + 1} A := originalNerveEdgeOfPoint.{u, u + 1} p
  let eA : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
      (ForgetEnrichment SSet.{u} A) := SSet.yonedaEquiv ep
  have hA0 : eA.obj ⟨⟨0⟩⟩ = a := by
    have h : (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} A))
        ((originalNerve.{u, u + 1} A).δ (1 : Fin 2) eA) = ForgetEnrichment.of SSet.{u} a := by
      rw [yonedaEquiv_δ ep 1]
      dsimp only [ep, originalNerveEdgeOfPoint]
      rw [← Category.assoc, SSet.yonedaEquiv_comp, nerveLiftIso_vertex.{u, u + 1} A]
      exact (coherentNerveEdgeOfPoint (C := lifted.{u, u + 1} A) (b := a) (c := b)
        (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
          (SSet.uliftFunctor.{u + 1, u}).map p)).property.1
    exact h
  have hA1 : eA.obj ⟨⟨1⟩⟩ = b := by
    have h : (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} A))
        ((originalNerve.{u, u + 1} A).δ (0 : Fin 2) eA) = ForgetEnrichment.of SSet.{u} b := by
      rw [yonedaEquiv_δ ep 0]
      dsimp only [ep, originalNerveEdgeOfPoint]
      rw [← Category.assoc, SSet.yonedaEquiv_comp, nerveLiftIso_vertex.{u, u + 1} A]
      exact (coherentNerveEdgeOfPoint (C := lifted.{u, u + 1} A) (b := a) (c := b)
        (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
          (SSet.uliftFunctor.{u + 1, u}).map p)).property.2
    exact h
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine bivariate_edge_of_simplex D ep c a b hA0 hA1 p (fun d q ↦ ?_)
  have hsub : Subsingleton (SimplicialThickening.Path (ULift.up.{u} (0 : Fin 2))
      (ULift.up.{u} (1 : Fin 2))) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt (fun ⟨k⟩ h1 h2 ↦ by
      fin_cases k
      · exact (lt_irrefl _ h1).elim
      · exact (lt_irrefl _ h2).elim)
  let q₀₁ : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨1⟩⟩) _⦋0⦌ :=
    nerveEquiv.symm thickenedIntervalPath
  have hq : q = ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet.{u}] ⟨⟨1⟩⟩).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op q₀₁ := by
    apply ComposableArrows.ext (fun _ ↦ hsub.elim _ _)
    intro k₁ k₂; apply Subsingleton.elim
  change (eA.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app d q = _
  rw [hq, (eA.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).naturality_apply]
  have h0 : (eA.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) q₀₁ =
      (hA0.symm ▸ hA1.symm ▸ p : 𝟙_ SSet.{u} ⟶ (eA.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] eA.obj ⟨⟨1⟩⟩)).app (op ⦋0⦌)
        PUnit.unit :=
    originalNerveEdgeOfPoint_map_apply p eA rfl hA0 hA1 q₀₁
  rw [h0]
  exact ((hA0.symm ▸ hA1.symm ▸ p : 𝟙_ SSet.{u} ⟶ (eA.obj ⟨⟨0⟩⟩ ⟶[SSet.{u}] eA.obj ⟨⟨1⟩⟩)).naturality_apply
    (SimplexCategory.const d.unop ⦋0⦌ 0).op PUnit.unit).symm

/-- Bivariate Kan-complex data on `OriginalCollage (relativeRealizationEnrichedFunctor X B)`,
restricting to `projectivePresheafBivariateData` on the source and `relativeSingularBivariateData`
on the target. -/
def collageBivariateData :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    letI := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
    letI := forgetEnrichmentModelCategory (Over X)
    BivariateKanData (OriginalCollage.{u, u + 1} (relativeRealizationEnrichedFunctor X B)) Bᵒᵖ := by
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := projectiveKanQuillenModelCategory Bᵒᵖ
  letI := spacesOverBaseModelCategory X B
  letI := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  letI := forgetEnrichmentModelCategory (Over X)
  let DP := projectivePresheafBivariateData B
  let DO := relativeSingularBivariateData X B
  let F := relativeRealizationEnrichedFunctor X B
  let G := relativeSingularOnBasisEnrichedFunctor X B
  let adj := relativeRealizationAdjunction X B
  let objC : OriginalCollage.{u, u + 1} F → Bᵒᵖ → KanCat.{u} := fun x V ↦
    match x with
    | ⟨Sum.inl P, hP⟩ => DP.obj ⟨P, hP⟩ V
    | ⟨Sum.inr p, hp⟩ => DO.obj ⟨p, hp⟩ V
  refine
    { obj := objC
      mapA := fun {a b} V ↦
        match a, b with
        | ⟨Sum.inl P, hP⟩, ⟨Sum.inl Q, hQ⟩ => DP.mapA (a := ⟨P, hP⟩) (b := ⟨Q, hQ⟩) V
        | ⟨Sum.inr p, hp⟩, ⟨Sum.inr q, hq⟩ => DO.mapA (a := ⟨p, hp⟩) (b := ⟨q, hq⟩) V
        | ⟨Sum.inl P, hP⟩, ⟨Sum.inr p, hp⟩ =>
            (RelativeRealization.mappingSpaceIso p P).hom ≫
              { app := fun n ↦ TypeCat.ofHom fun α ↦ ihomSimplex (α.app V)
                naturality := fun {m n} θ ↦ by
                  apply ConcreteCategory.hom_ext; intro α
                  exact (ihomSimplex_naturality θ (α.app V)).symm }
        | ⟨Sum.inr _, _⟩, ⟨Sum.inl _, _⟩ =>
            { app := fun _ ↦ TypeCat.ofHom fun x ↦ x.property.elim
              naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro x; exact x.property.elim }
      mapA_id := fun a V ↦ by
        rcases a with ⟨P | p, h⟩
        · exact DP.mapA_id ⟨P, h⟩ V
        · exact DO.mapA_id ⟨p, h⟩ V
      mapA_comp := fun a b c V ↦ by
        rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩ <;> rcases c with ⟨c | c, hc⟩
        · exact DP.mapA_comp ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ V
        · -- `inl a → inl b → inr c`: uses `relativeRealization_naturalSource`.
          apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
          apply (ihomSimplex_eq_iff _ _).2
          let H (P : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
              (P ⟶[SSet.{u}] G.obj p) ≅ (F.obj P ⟶[SSet.{u}] p) :=
            (RelativeRealization.mappingSpaceIso p P).symm
          have hsrc : (F.map a b ⊗ₘ (H b c).hom) ≫ eComp SSet.{u} (F.obj a) (F.obj b) c =
              eComp SSet.{u} a b (G.obj c) ≫ (H a c).hom :=
            relativeRealization_naturalSource X B a b c
          have hsrc' : (F.map a b ▷ (F.obj b ⟶[SSet.{u}] c)) ≫ eComp SSet.{u} (F.obj a) (F.obj b) c ≫
              (H a c).inv =
              ((a ⟶[SSet.{u}] b) ◁ (H b c).inv) ≫ eComp SSet.{u} a b (G.obj c) := by
            have := congrArg (fun φ ↦ ((a ⟶[SSet.{u}] b) ◁ (H b c).inv) ≫ φ ≫ (H a c).inv) hsrc
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
            rw [← this, ← MonoidalCategory.id_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom_assoc,
              Category.id_comp, Iso.inv_hom_id, MonoidalCategory.tensorHom_id]
          have happ := congrFun (congrArg (fun φ : ((a ⟶[SSet.{u}] b) ⊗ (F.obj b ⟶[SSet.{u}] c)) ⟶ _ ↦
            (φ.app n : _ → _)) hsrc') (α, β)
          change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
              (ihomSimplex ((((F.map a b ▷ (F.obj b ⟶[SSet.{u}] c)) ≫
                eComp SSet.{u} (F.obj a) (F.obj b) c ≫ (H a c).inv).app n (α, β)).app V))) =
            MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
              ((eComp SSet.{u} (DP.obj ⟨a, ha⟩ V) (DP.obj ⟨b, hb⟩ V) (DO.obj ⟨c, hc⟩ V)).app n
                (ihomSimplex (α.app V),
                 ihomSimplex (((H b c).inv.app n β).app V))))
          rw [happ, uncurry_yoneda_ihomSimplex, uncurry_yoneda_eComp_kan]
          rfl
        · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨_, y⟩
          exact y.property.elim
        · -- `inl a → inr b → inr c`: uses `relativeRealization_naturalTarget`.
          apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
          apply (ihomSimplex_eq_iff _ _).2
          let H (P : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
              (P ⟶[SSet.{u}] G.obj p) ≅ (F.obj P ⟶[SSet.{u}] p) :=
            (RelativeRealization.mappingSpaceIso p P).symm
          have htgt : eComp SSet.{u} (F.obj a) b c ≫ (H a c).inv =
              ((H a b).inv ⊗ₘ G.map b c) ≫ eComp SSet.{u} a (G.obj b) (G.obj c) := by
            have hnt : ((H a b).hom ▷ (b ⟶[SSet.{u}] c)) ≫ eComp SSet.{u} (F.obj a) b c =
                ((a ⟶[SSet.{u}] G.obj b) ◁ G.map b c) ≫ eComp SSet.{u} a (G.obj b) (G.obj c) ≫
                  (H a c).hom := relativeRealization_naturalTarget X B a b c
            have hnt' := congrArg (fun φ ↦ ((H a b).inv ▷ _) ≫ φ ≫ (H a c).inv) hnt
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hnt'
            rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
              MonoidalCategory.id_whiskerRight, Category.id_comp] at hnt'
            rw [MonoidalCategory.tensorHom_def, Category.assoc]
            exact hnt'
          have happ := congrFun (congrArg (fun φ : ((F.obj a ⟶[SSet.{u}] b) ⊗ (b ⟶[SSet.{u}] c)) ⟶ _ ↦
            (φ.app n : _ → _)) htgt) (α, β)
          change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
              (ihomSimplex (((eComp SSet.{u} (F.obj a) b c ≫
                (H a c).inv).app n (α, β)).app V))) =
            MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
              ((eComp SSet.{u} (DP.obj ⟨a, ha⟩ V) (DO.obj ⟨b, hb⟩ V) (DO.obj ⟨c, hc⟩ V)).app n
                (ihomSimplex (((H a b).inv.app n α).app V),
                 ihomSimplex (((relativeSingularEnrichedMap (B := B) b c).app n β).app V))))
          rw [happ, uncurry_yoneda_ihomSimplex, uncurry_yoneda_eComp_kan]
          rfl
        · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
          exact x.property.elim
        · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, _⟩
          exact x.property.elim
        · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨_, y⟩
          exact y.property.elim
        · exact DO.mapA_comp ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ V
      mapC := fun a {_ _} f ↦
        match a with
        | ⟨Sum.inl P, hP⟩ => DP.mapC ⟨P, hP⟩ f
        | ⟨Sum.inr p, hp⟩ => DO.mapC ⟨p, hp⟩ f
      mapC_id := fun a V ↦ by
        rcases a with ⟨P | p, h⟩
        · exact DP.mapC_id ⟨P, h⟩ V
        · exact DO.mapC_id ⟨p, h⟩ V
      mapC_comp := fun a {_ _ _} f g ↦ by
        rcases a with ⟨P | p, h⟩
        · exact DP.mapC_comp ⟨P, h⟩ f g
        · exact DO.mapC_comp ⟨p, h⟩ f g
      nat := fun {a b} {V W} f ↦ by
        rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩
        · exact DP.nat (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) f
        · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
          apply (ihomSimplex_eq_iff _ _).2
          let γ := (RelativeRealization.mappingSpaceIso b a).hom.app n α
          change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
              ((eHomWhiskerLeft SSet.{u} (DP.obj ⟨a, ha⟩ V) (DO.mapC ⟨b, hb⟩ f)).app n
                (ihomSimplex (γ.app V)))) =
            MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
              ((eHomWhiskerRight SSet.{u} (DP.mapC ⟨a, ha⟩ f) (DO.obj ⟨b, hb⟩ W)).app n
                (ihomSimplex (γ.app W))))
          rw [uncurry_yoneda_eHomWhiskerLeft_kan, uncurry_yoneda_eHomWhiskerRight_kan]
          exact (γ.naturality f).symm
        · apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
          exact x.property.elim
        · exact DO.nat (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) f }

private theorem collageBivariateData_mapA_mixed :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    letI := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
    letI := forgetEnrichmentModelCategory (Over X)
    ∀ (P : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u})) (p : BifibrantCategory (Over X)) (V : Bᵒᵖ),
      (collageBivariateData X B).mapA
        (a := (originalSourceInclusion.{u, u + 1} (relativeRealizationEnrichedFunctor X B)).obj P)
        (b := (originalTargetInclusion.{u, u + 1} (relativeRealizationEnrichedFunctor X B)).obj p) V =
      (RelativeRealization.mappingSpaceIso p.val P.val).hom ≫
        { app := fun n ↦ TypeCat.ofHom fun α ↦ ihomSimplex (α.app V)
          naturality := fun {m n} θ ↦ by
            apply ConcreteCategory.hom_ext; intro α
            exact (ihomSimplex_naturality θ (α.app V)).symm } :=
  fun _ _ _ ↦ rfl

private theorem forgetEnrichment_homTo_eq_eHomEquiv {C : Type (u + 1)} [Category.{u} C]
    [EnrichedOrdinaryCategory SSet.{u} C] {a b : ForgetEnrichment SSet.{u} C} (f : a ⟶ b) :
    ForgetEnrichment.homTo SSet.{u} f =
      eHomEquiv SSet.{u} ((ForgetEnrichment.equiv SSet.{u} (D := C)).functor.map f) :=
  ((eHomEquiv SSet.{u}).apply_symm_apply (ForgetEnrichment.homTo SSet.{u} f)).symm

private theorem collage_rightPoint_mapA_eq :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    letI := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
    letI := forgetEnrichmentModelCategory (Over X)
    ∀ (P : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u})) (y : BifibrantCategory (Over X))
      (rMap : ForgetEnrichment.of SSet.{u} P.val ⟶
        ForgetEnrichment.of SSet.{u} ((relativeSingularOnBasisEnrichedFunctor X B).obj y.val))
      (V : Bᵒᵖ),
      (eHomEquiv SSet.{u}).symm
        ((ForgetEnrichment.homTo SSet.{u} rMap ≫
          counitMate (relativeRealizationEnrichedFunctor X B)
            (relativeSingularOnBasisEnrichedFunctor X B) P.val y.val
            ((relativeRealizationEnrichedAdjunction X B).counit.app y.val)) ≫
          (collageBivariateData X B).mapA
            (a := (originalSourceInclusion.{u, u + 1} (relativeRealizationEnrichedFunctor X B)).obj P)
            (b := (originalTargetInclusion.{u, u + 1} (relativeRealizationEnrichedFunctor X B)).obj y)
            V) =
      ObjectProperty.homMk (((ForgetEnrichment.equiv SSet.{u} (D := Bᵒᵖ ⥤ SSet.{u})).functor.map rMap).app V) := by
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  let := forgetEnrichmentModelCategory (Over X)
  intro P y rMap V
  let F := relativeRealizationEnrichedFunctor X B
  let G := relativeSingularOnBasisEnrichedFunctor X B
  let A := relativeRealizationEnrichedAdjunction X B
  let rOrd := (ForgetEnrichment.equiv SSet.{u} (D := Bᵒᵖ ⥤ SSet.{u})).functor.map rMap
  let qpt : 𝟙_ SSet.{u} ⟶
      ((originalSourceInclusion.{u, u + 1} F).obj P ⟶[SSet.{u}]
        (originalTargetInclusion.{u, u + 1} F).obj y) :=
    ForgetEnrichment.homTo SSet.{u} rMap ≫ counitMate F G P.val y.val (A.counit.app y.val)
  apply InducedCategory.hom_ext
  apply (eHomEquiv SSet.{u} (C := SSet.{u})).injective
  have hmate : counitMate F G P.val y.val (A.counit.app y.val) =
      (RelativeRealization.mappingSpaceIso y.val P.val).inv :=
    counitMate_relativeRealizationEnrichedAdjunction X B P.val y.val
  have hcancel : qpt ≫ (RelativeRealization.mappingSpaceIso y.val P.val).hom =
      ForgetEnrichment.homTo SSet.{u} rMap := by
    dsimp only [qpt]
    rw [Category.assoc, hmate, Iso.inv_hom_id, Category.comp_id]
  have hrHom : ForgetEnrichment.homTo SSet.{u} rMap = eHomEquiv SSet.{u} rOrd :=
    forgetEnrichment_homTo_eq_eHomEquiv rMap
  have hDC_eq := collageBivariateData_mapA_mixed X B P y V
  have hcompV : qpt ≫ (collageBivariateData X B).mapA
      (a := (originalSourceInclusion.{u, u + 1} F).obj P)
      (b := (originalTargetInclusion.{u, u + 1} F).obj y) V =
      eHomEquiv SSet.{u} rOrd ≫
        { app := fun n ↦ TypeCat.ofHom fun α ↦ ihomSimplex (α.app V)
          naturality := fun {m n} θ ↦ by
            apply ConcreteCategory.hom_ext; intro α
            exact (ihomSimplex_naturality θ (α.app V)).symm } := by
    rw [hDC_eq, ← Category.assoc, hcancel, hrHom]; rfl
  change (eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm (qpt ≫ _))) = _
  rw [Equiv.apply_symm_apply, hcompV]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
  apply (ihomSimplex_eq_iff _ _).2
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (ihomSimplex (((eHomEquiv SSet.{u} rOrd).app n PUnit.unit).app V))) = _
  rw [uncurry_yoneda_ihomSimplex]
  ext k ⟨s, t⟩
  rfl

/-- **Unconditional collage homotopy**: for the derived right adjoint `R_X` and right cylinder `J`
of `relativeDerivedAdjunction X B`, we have `R_X ≫ Ψ_B ≃ singPresheafFunctor X B`. -/
theorem areHomotopic_derivedRight_comp_strictPresheafNerveComparison :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    letI := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
    letI := forgetEnrichmentModelCategory (Over X)
    ∀ {R : spacesOverBaseBifibrantNerve X B ⟶ projectivePresheafBifibrantNerve B},
      (relativeDerivedAdjunction X B).toIntervalCorrespondence.IsAssociatedRight R →
      AreHomotopic (R ≫ strictPresheafNerveComparison B) (singPresheafFunctor X B) := by
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  let := forgetEnrichmentModelCategory (Over X)
  let F := relativeRealizationEnrichedFunctor X B
  let G := relativeSingularOnBasisEnrichedFunctor X B
  let q := relativeRealizationForget_isQuillenAdjunction X B
  let hC := forgetEnrichmentHomAxioms (Bᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory B)
  let hD := forgetEnrichmentHomAxioms (Over X)
    (spacesOverBase_isSimplicialModelCategory X B)
  let A := relativeRealizationEnrichedAdjunction X B
  let M := originalCorrespondence.{u, u + 1} F
  obtain ⟨f₀, g₀, K₀, J₀, hK₀, hJ₀⟩ := SplitUniverseQuillen.exists_originalCylinders.{u, u + 1} q hC hD A
  have hg₀ : M.IsAssociatedRight g₀ := by
    refine ⟨J₀, fun y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (BifibrantCategory (Over X)))).symm.surjective y
    rw [hJ₀]
    exact originalRightEdge_isCartesianOnOriginalNerve.{u, u + 1} q hC hD A y
  -- First show `g₀ ≫ Ψ_B ≃ singPresheafFunctor X B` using `collageBivariateData`.
  let DC := collageBivariateData X B
  have hPreSrc : DC.precomp (originalSourceInclusion.{u, u + 1} F) =
      projectivePresheafBivariateData B := by
    congr 1
  have hPreTgt : DC.precomp (originalTargetInclusion.{u, u + 1} F) =
      relativeSingularBivariateData X B := by
    congr 1
  have hSrc : M.sourceInclusion ≫ DC.toFunSpaces = strictPresheafNerveComparison B := by
    rw [originalCorrespondence_sourceInclusion.{u, u + 1}]
    exact (DC.toFunSpaces_precomp (originalSourceInclusion.{u, u + 1} F)).trans
      (congrArg BivariateKanData.toFunSpaces hPreSrc)
  have hTgt : M.targetInclusion ≫ DC.toFunSpaces = singPresheafFunctor X B := by
    rw [originalCorrespondence_targetInclusion.{u, u + 1}]
    exact (DC.toFunSpaces_precomp (originalTargetInclusion.{u, u + 1} F)).trans
      (congrArg BivariateKanData.toFunSpaces hPreTgt)
  have hg₀_hom : AreHomotopic (g₀ ≫ strictPresheafNerveComparison B) (singPresheafFunctor X B) := by
    have h0 : SSet.ι₀ ≫ (J₀.hom ≫ DC.toFunSpaces) = g₀ ≫ strictPresheafNerveComparison B := by
      change (IntervalCorrespondence.intervalFace _ 0 ≫ J₀.hom) ≫ DC.toFunSpaces = _
      rw [J₀.atSource, Category.assoc]
      exact congrArg (g₀ ≫ ·) hSrc
    have h1 : SSet.ι₁ ≫ (J₀.hom ≫ DC.toFunSpaces) = singPresheafFunctor X B := by
      change (IntervalCorrespondence.intervalFace _ 1 ≫ J₀.hom) ≫ DC.toFunSpaces = _
      rw [J₀.atTarget]
      exact hTgt
    rw [← h0, ← h1]
    apply areHomotopic_of_pointwise_isEquivalenceEdge (J₀.hom ≫ DC.toFunSpaces)
    intro y
    obtain ⟨y, rfl⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (BifibrantCategory (Over X)))).symm.surjective y
    rw [← Category.assoc]
    change IsEquivalenceEdge ((IntervalCorrespondence.intervalEdge
      ((simplicialNerveVertexEquiv _).symm y) ≫ J₀.hom) ≫ DC.toFunSpaces)
    rw [hJ₀ y]
    rw [isEquivalenceEdge_iff_pointwise]
    intro v
    obtain ⟨V, rfl⟩ : ∃ V : Bᵒᵖ, ULift.up.{u + 1} (nerveEquiv.symm V) = v := by
      obtain ⟨v⟩ := v
      exact ⟨nerveEquiv v, by rw [Equiv.symm_apply_apply]⟩
    rw [bivariate_toFunSpaces_edge_at_vertex]
    -- The map at `V` is the component of `originalRightReplacement y` (a trivial fibration!).
    let rMap := originalRightReplacement.{u, u + 1} (G := G) (bifibrantEquiv.{u, u + 1} (Over X) y)
    have hrWeq : WeakEquivalence rMap := inferInstance
    let rOrd := (ForgetEnrichment.equiv SSet.{u} (D := Bᵒᵖ ⥤ SSet.{u})).functor.map rMap
    have hrOrdWeq : simplicialGeometricWeakEquivalences (rOrd.app V) := by
      have hw : weakEquivalences (Bᵒᵖ ⥤ SSet.{u}) rOrd := hrWeq.1
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
      exact hw V
    -- Show that the enriched point in `OriginalCollage` maps under `DC.mapA V` to `rOrd.app V`.
    let Qbi : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
      (bifibrantEquiv.{u, u + 1} (Bᵒᵖ ⥤ SSet.{u})).symm
        (originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y))
    let qSrc : OriginalCollage.{u, u + 1} F := (originalSourceInclusion.{u, u + 1} F).obj Qbi
    let qTgt : OriginalCollage.{u, u + 1} F := (originalTargetInclusion.{u, u + 1} F).obj y
    let qpt : 𝟙_ SSet.{u} ⟶ (qSrc ⟶[SSet.{u}] qTgt) :=
      ForgetEnrichment.homTo SSet.{u} rMap ≫ counitMate F G Qbi.val y.val (A.counit.app y.val)
    let rKan : DC.obj qSrc V ⟶ DC.obj qTgt V := ObjectProperty.homMk (rOrd.app V)
    have hptEq : (eHomEquiv SSet.{u}).symm (qpt ≫ DC.mapA (a := qSrc) (b := qTgt) V) = rKan :=
      collage_rightPoint_mapA_eq X B Qbi y rMap V
    change IsEquivalenceEdge (SSet.yonedaEquiv.symm
      (spacesEdgeOfHom ((eHomEquiv SSet.{u}).symm (qpt ≫ DC.mapA (a := qSrc) (b := qTgt) V))).edge)
    rw [hptEq]
    have hHE : HasSimplicialHomotopyInverse rKan.hom :=
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
        (isIso_toKanHomotopyCategory_map_iff_of_kan _)).1 hrOrdWeq
    have hIso : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom rKan)) :=
      isIso_homMk_spacesEdgeOfHom rKan hHE
    exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm hIso
  intro R hR
  let : (originalNerve.{u, u + 1} (BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}))).Quasicategory :=
    projectivePresheafBifibrantNerve_quasicategory B
  have hRg₀ : AreHomotopic R g₀ :=
    M.areHomotopic_of_isAssociatedRight (relativeDerivedAdjunction X B).cartesian hR hg₀
  exact (hRg₀.comp_right (strictPresheafNerveComparison B)).trans hg₀_hom

/-- A pointwise weak equivalence between pointwise Kan diagrams `Pᵒᵖ ⥤ SSet.{u}` induces
`AreHomotopic` diagrams in `Fun(L(N(Pᵒᵖ)), spaces.{u})`. -/
theorem areHomotopic_strictKanDiagramNerve_of_weakEquiv {P : Type u} [Preorder P]
    {F G : Pᵒᵖ ⥤ SSet.{u}} (hF : ∀ V, (F.obj V).KanComplex) (hG : ∀ V, (G.obj V).KanComplex)
    (w : F ⟶ G) (hw : ∀ V, simplicialGeometricWeakEquivalences (w.app V)) :
    AreHomotopic (strictKanDiagramNerve F hF) (strictKanDiagramNerve G hG) := by
  -- Build a strict functor `K : Pᵒᵖ × [1] ⥤ SSet.{u}` presenting `w`, and take its nerve.
  let K : Pᵒᵖ × ULift.{u} (Fin 2) ⥤ SSet.{u} :=
    { obj := fun p ↦ if p.2.down = 0 then F.obj p.1 else G.obj p.1
      map := fun {p q} f ↦
        match hp : p.2.down, hq : q.2.down with
        | 0, 0 => F.map f.1
        | 0, 1 => F.map f.1 ≫ w.app q.1
        | 1, 0 =>
            absurd (show (1 : Fin 2) ≤ 0 from by
              have hle : p.2 ≤ q.2 := leOfHom f.2
              change p.2.down ≤ q.2.down at hle
              rwa [hp, hq] at hle) (by decide)
        | 1, 1 => G.map f.1
      map_id := fun p ↦ by
        rcases p with ⟨V, ⟨i⟩⟩
        fin_cases i
        · exact F.map_id V
        · exact G.map_id V
      map_comp := fun {p q r} f g ↦ by
        rcases p with ⟨V, ⟨i⟩⟩; rcases q with ⟨W, ⟨j⟩⟩; rcases r with ⟨Z, ⟨k⟩⟩
        have hij : i ≤ j := by
          have h : (ULift.up.{u} i) ≤ (ULift.up.{u} j) := leOfHom f.2
          exact h
        have hjk : j ≤ k := by
          have h : (ULift.up.{u} j) ≤ (ULift.up.{u} k) := leOfHom g.2
          exact h
        fin_cases i <;> fin_cases j <;> fin_cases k
        · exact F.map_comp f.1 g.1
        · simp [F.map_comp]
        · exact absurd hjk (by decide)
        · simp [F.map_comp, w.naturality]
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hjk (by decide)
        · exact G.map_comp f.1 g.1 }
  have hK : ∀ p, (K.obj p).KanComplex := fun ⟨V, ⟨i⟩⟩ ↦ by
    fin_cases i
    · exact hF V
    · exact hG V
  let H : (SSet.uliftFunctor.{u + 1, u}).obj (nerve Pᵒᵖ) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    strictKanArrowDiagram K hK
  have h0 : SSet.ι₀ ≫ H = strictKanDiagramNerve F hF := by
    rw [ι₀_strictKanArrowDiagram]; rfl
  have h1 : SSet.ι₁ ≫ H = strictKanDiagramNerve G hG := by
    rw [ι₁_strictKanArrowDiagram]; rfl
  rw [← h0, ← h1]
  apply areHomotopic_of_pointwise_isEquivalenceEdge H
  intro v
  obtain ⟨V, rfl⟩ : ∃ V : Pᵒᵖ, liftedNerveVertex V = v := by
    obtain ⟨v⟩ := v
    exact ⟨nerveEquiv v, by dsimp [liftedNerveVertex]; rw [Equiv.symm_apply_apply]⟩
  rw [lift_vertex_strictKanArrowDiagram K hK V]
  let fw : (⟨F.obj V, hF V⟩ : KanCat.{u}) ⟶ ⟨G.obj V, hG V⟩ := ObjectProperty.homMk (w.app V)
  have hmapEq : (strictKanDiagram K hK).map (prodIntervalArrow V) = fw := by
    apply InducedCategory.hom_ext
    change F.map (𝟙 V) ≫ w.app V = w.app V
    rw [F.map_id, Category.id_comp]
  have hHE : HasSimplicialHomotopyInverse ((strictKanDiagram K hK).map (prodIntervalArrow V)).hom := by
    rw [hmapEq]
    have : (F.obj V).KanComplex := hF V
    have : (G.obj V).KanComplex := hG V
    exact ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
      (isIso_toKanHomotopyCategory_map_iff_of_kan _)).1 (hw V)
  have hIso := isIso_homMk_spacesEdgeOfHom ((strictKanDiagram K hK).map (prodIntervalArrow V)) hHE
  exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm hIso

/-- **Essential surjectivity of `strictPresheafNerveComparison`** (unconditional half of the
whole-ambient `SSet`-valued case of HTT Proposition 4.2.4.4 for diagrams on `Pᵒᵖ`; the Book marks
4.2.4.4 `refuted` by the counterexample of Hub #3400, which needs a proper chunk). -/
theorem essSurj_strictPresheafNerveComparison (P : Type u) [Preorder P] :
    (SSet.mapHomotopyCategory (strictPresheafNerveComparison P)).EssSurj := by
  let := simplicialPresheafEnrichedOrdinaryCategory P
  let := projectiveKanQuillenModelCategory Pᵒᵖ
  let := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
  let := kanQuillenModelCategory.{u}
  constructor
  intro y
  induction y using SSet.HomotopyCategory.rec with
  | mk y =>
    let D := (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Pᵒᵖ)) spaces.{u}).symm y
    obtain ⟨G, hG, hDG⟩ := exists_strictKanDiagramNerve_areHomotopic D
    -- `G` is projectively fibrant; take its projective cofibrant replacement `Q ⟶ G`.
    have hGfib : IsFibrant G := by
      rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
      intro V
      let e := (evaluation Pᵒᵖ SSet.{u}).obj V
      have ht := terminalIsTerminal.isTerminalObj e (⊤_ (Pᵒᵖ ⥤ SSet.{u}))
      exact (SSet.modelCategoryQuillen.fibration_iff _).1
        ((isFibrant_iff_of_isTerminal ((terminal.from G).app V) ht).1 (hG V))
    let Q := CofibrantObject.HoCat.resolutionObj G
    let q : Q ⟶ G := CofibrantObject.HoCat.pResolutionObj G
    have hQfib : IsFibrant Q := isFibrant_of_fibration q
    have hQbif : Bifibrant (Pᵒᵖ ⥤ SSet.{u}) Q :=
      ⟨(isCofibrant_forgetEnrichment_iff _ Q).2 inferInstance,
       (isFibrant_forgetEnrichment_iff _ Q).2 hQfib⟩
    let Qbi : BifibrantCategory (Pᵒᵖ ⥤ SSet.{u}) := ⟨Q, hQbif⟩
    have hQkan : ∀ V, (Q.obj V).KanComplex := (projectivePresheafBivariateData P).diagramAt_kan Qbi
    have hqw : ∀ V, simplicialGeometricWeakEquivalences (q.app V) := by
      have hw : weakEquivalences (Pᵒᵖ ⥤ SSet.{u}) q := (weakEquivalence_iff q).1 inferInstance
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
      exact hw
    have hQG : AreHomotopic (strictKanDiagramNerve Q hQkan) (strictKanDiagramNerve G hG) :=
      areHomotopic_strictKanDiagramNerve_of_weakEquiv hQkan hG q hqw
    have hQD : AreHomotopic (strictKanDiagramNerve Q hQkan) D := hQG.trans hDG.symm
    let vQ : (projectivePresheafBifibrantNerve P) _⦋0⦌ :=
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
        (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u})))).symm (ForgetEnrichment.of SSet.{u} Qbi)
    have hvQ : (strictPresheafNerveComparison P).app (op ⦋0⦌) vQ =
        functionSpaceVertexEquiv _ spaces.{u} (strictKanDiagramNerve Q hQkan) := by
      apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
      rw [Equiv.symm_apply_apply]
      exact (projectivePresheafBivariateData P).toFunSpaces_vertex Qbi
    have hIso : Nonempty (HomotopyCategory.mk ((strictPresheafNerveComparison P).app (op ⦋0⦌) vQ) ≅
        HomotopyCategory.mk y) := by
      rw [hvQ]
      have hy : y = functionSpaceVertexEquiv _ spaces.{u} D := (Equiv.apply_symm_apply _ _).symm
      rw [hy]
      exact Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hQD)
    exact ⟨HomotopyCategory.mk vQ, hIso⟩

end CollageComparison

/-! ### Section 3: Ken Brown's lemma, HTT Theorem 7.1.4.3 counit, and `N(Top^\circ_{/X}) ≃ strictBasisSheavesNerve X` -/

section Theorem7143AndCorollary7144

section KenBrown

variable {C : Type (u + 1)} [EnrichedCategory SSet.{u} C]
  [ModelCategory (ForgetEnrichment SSet.{u} C)]

private theorem homAxioms_postcompose_trivialFibration (hC : HomAxioms.{u, u + 1} C)
    (a : ForgetEnrichment SSet.{u} C) [IsCofibrant a] {x y : ForgetEnrichment SSet.{u} C}
    (p : x ⟶ y) [Fibration p] [WeakEquivalence p] :
    (monomorphisms SSet.{u}).rlp (eHomWhiskerLeft SSet.{u} a p) := by
  let i := initial.to a
  have : IsIso (eHomWhiskerLeft SSet.{u} (⊥_ (ForgetEnrichment SSet.{u} C)) p) :=
    isIso_of_isTerminal (hC.initialHom x) (hC.initialHom y) _
  let π := pullback.snd (eHomWhiskerLeft SSet.{u} (⊥_ (ForgetEnrichment SSet.{u} C)) p)
    (eHomWhiskerRight SSet.{u} i y)
  have : IsIso π := inferInstanceAs (IsIso (pullback.snd _ _))
  have he : homGap.{u, u + 1} C i p ≫ π = eHomWhiskerLeft SSet.{u} a p := pullback.lift_snd _ _ _
  rw [← he]
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _ ((hC.gap i p).2 (.inr inferInstance))
    (fun _ _ _ _ ↦ inferInstanceAs (HasLiftingProperty _ π))

private theorem homAxioms_precompose_trivialCofibration (hC : HomAxioms.{u, u + 1} C)
    {a b : ForgetEnrichment SSet.{u} C} (i : a ⟶ b) [Cofibration i] [WeakEquivalence i]
    (z : ForgetEnrichment SSet.{u} C) [IsFibrant z] :
    (monomorphisms SSet.{u}).rlp (eHomWhiskerRight SSet.{u} i z) := by
  let p := terminal.from z
  have : IsIso (eHomWhiskerRight SSet.{u} i (⊤_ (ForgetEnrichment SSet.{u} C))) :=
    isIso_of_isTerminal (hC.homTerminal b) (hC.homTerminal a) _
  let π := pullback.fst (eHomWhiskerLeft SSet.{u} a p)
    (eHomWhiskerRight SSet.{u} i (⊤_ (ForgetEnrichment SSet.{u} C)))
  have : IsIso π := inferInstanceAs (IsIso (pullback.fst _ _))
  have he : homGap.{u, u + 1} C i p ≫ π = eHomWhiskerRight SSet.{u} i z := pullback.lift_fst _ _ _
  rw [← he]
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _ ((hC.gap i p).2 (.inl inferInstance))
    (fun _ _ _ _ ↦ inferInstanceAs (HasLiftingProperty _ π))

/-- **Ken Brown's lemma for enriched postcomposition**: a weak equivalence between fibrant objects
induces a homotopy equivalence on enriched hom Kan complexes out of any cofibrant object. -/
theorem HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerLeft (hC : HomAxioms.{u, u + 1} C)
    (a : ForgetEnrichment SSet.{u} C) [IsCofibrant a]
    {x y : ForgetEnrichment SSet.{u} C} [IsFibrant x] [IsFibrant y]
    (g : x ⟶ y) [WeakEquivalence g] :
    HasSimplicialHomotopyInverse (eHomWhiskerLeft SSet.{u} a g) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  obtain ⟨h⟩ := (inferInstance : Nonempty (FibrantBrownFactorization g))
  have hw1 : W (eHomWhiskerLeft SSet.{u} a h.r) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (homAxioms_postcompose_trivialFibration hC a h.r))
  have hw2 : W (eHomWhiskerLeft SSet.{u} a h.p) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (homAxioms_postcompose_trivialFibration hC a h.p))
  have hcomp1 : eHomWhiskerLeft SSet.{u} a h.i ≫ eHomWhiskerLeft SSet.{u} a h.r = 𝟙 _ := by
    have := ((eHomFunctor SSet.{u} (ForgetEnrichment SSet.{u} C)).obj (op a)).map_comp h.i h.r
    rw [h.i_r, CategoryTheory.Functor.map_id] at this
    exact this.symm
  have hcomp2 : eHomWhiskerLeft SSet.{u} a h.i ≫ eHomWhiskerLeft SSet.{u} a h.p =
      eHomWhiskerLeft SSet.{u} a g := by
    have := ((eHomFunctor SSet.{u} (ForgetEnrichment SSet.{u} C)).obj (op a)).map_comp h.i h.p
    rw [h.fac] at this
    exact this.symm
  have hwj : W (eHomWhiskerLeft SSet.{u} a h.i) := by
    have : W.HasTwoOutOfThreeProperty := by
      change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    exact W.of_postcomp _ _ hw1 (hcomp1.symm ▸ W.id_mem _)
  have hwg : W (eHomWhiskerLeft SSet.{u} a g) := hcomp2 ▸ W.comp_mem _ _ hwj hw2
  have hKx : (a ⟶[SSet.{u}] x).KanComplex := by
    have hfib : Fibration (eHomWhiskerLeft SSet.{u} a (terminal.from x)) := by
      let i := initial.to a
      have : IsIso (eHomWhiskerLeft SSet.{u} (⊥_ (ForgetEnrichment SSet.{u} C)) (terminal.from x)) :=
        isIso_of_isTerminal (hC.initialHom x) (hC.initialHom _) _
      let π := pullback.snd (eHomWhiskerLeft SSet.{u} (⊥_ _) (terminal.from x))
        (eHomWhiskerRight SSet.{u} i (⊤_ _))
      have : IsIso π := inferInstanceAs (IsIso (pullback.snd _ _))
      have he : homGap.{u, u + 1} C i (terminal.from x) ≫ π =
          eHomWhiskerLeft SSet.{u} a (terminal.from x) :=
        pullback.lift_snd _ _ _
      rw [← he]
      have := (hC.gap i (terminal.from x)).1
      infer_instance
    exact (isFibrant_iff_of_isTerminal _ (hC.homTerminal a)).2 hfib
  have hKy : (a ⟶[SSet.{u}] y).KanComplex := by
    have hfib : Fibration (eHomWhiskerLeft SSet.{u} a (terminal.from y)) := by
      let i := initial.to a
      have : IsIso (eHomWhiskerLeft SSet.{u} (⊥_ (ForgetEnrichment SSet.{u} C)) (terminal.from y)) :=
        isIso_of_isTerminal (hC.initialHom y) (hC.initialHom _) _
      let π := pullback.snd (eHomWhiskerLeft SSet.{u} (⊥_ _) (terminal.from y))
        (eHomWhiskerRight SSet.{u} i (⊤_ _))
      have : IsIso π := inferInstanceAs (IsIso (pullback.snd _ _))
      have he : homGap.{u, u + 1} C i (terminal.from y) ≫ π =
          eHomWhiskerLeft SSet.{u} a (terminal.from y) :=
        pullback.lift_snd _ _ _
      rw [← he]
      have := (hC.gap i (terminal.from y)).1
      infer_instance
    exact (isFibrant_iff_of_isTerminal _ (hC.homTerminal a)).2 hfib
  exact ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _)).1 hwg

/-- **Ken Brown's lemma for enriched precomposition**: a weak equivalence between cofibrant objects
induces a homotopy equivalence on enriched hom Kan complexes into any fibrant object. -/
theorem HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerRight (hC : HomAxioms.{u, u + 1} C)
    {a b : ForgetEnrichment SSet.{u} C} [IsCofibrant a] [IsCofibrant b]
    (f : a ⟶ b) [WeakEquivalence f]
    (z : ForgetEnrichment SSet.{u} C) [IsFibrant z] :
    HasSimplicialHomotopyInverse (eHomWhiskerRight SSet.{u} f z) := by
  let W := simplicialGeometricWeakEquivalences.{u}
  obtain ⟨h⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have hw1 : W (eHomWhiskerRight SSet.{u} h.i z) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (homAxioms_precompose_trivialCofibration hC h.i z))
  have hw2 : W (eHomWhiskerRight SSet.{u} h.s z) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (homAxioms_precompose_trivialCofibration hC h.s z))
  have hcomp2 : eHomWhiskerRight SSet.{u} h.p z ≫ eHomWhiskerRight SSet.{u} h.s z = 𝟙 _ := by
    have := ((eHomFunctor SSet.{u} (ForgetEnrichment SSet.{u} C)).flip.obj z).map_comp h.p.op h.s.op
    rw [← op_comp, h.s_p, op_id, CategoryTheory.Functor.map_id] at this
    exact this.symm
  have hcomp1 : eHomWhiskerRight SSet.{u} h.p z ≫ eHomWhiskerRight SSet.{u} h.i z =
      eHomWhiskerRight SSet.{u} f z := by
    have := ((eHomFunctor SSet.{u} (ForgetEnrichment SSet.{u} C)).flip.obj z).map_comp h.p.op h.i.op
    rw [← op_comp, h.fac] at this
    exact this.symm
  have hwq : W (eHomWhiskerRight SSet.{u} h.p z) := by
    have : W.HasTwoOutOfThreeProperty := by
      change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    exact W.of_postcomp _ _ hw2 (hcomp2.symm ▸ W.id_mem _)
  have hwf : W (eHomWhiskerRight SSet.{u} f z) := hcomp1 ▸ W.comp_mem _ _ hwq hw1
  have hKa : (a ⟶[SSet.{u}] z).KanComplex := by
    have hfib : Fibration (eHomWhiskerRight SSet.{u} (initial.to a) z) := by
      let p := terminal.from z
      have : IsIso (eHomWhiskerRight SSet.{u} (initial.to a) (⊤_ _)) :=
        isIso_of_isTerminal (hC.homTerminal a) (hC.homTerminal _) _
      let π := pullback.fst (eHomWhiskerLeft SSet.{u} (⊥_ _) p)
        (eHomWhiskerRight SSet.{u} (initial.to a) (⊤_ _))
      have : IsIso π := inferInstanceAs (IsIso (pullback.fst _ _))
      have he : homGap.{u, u + 1} C (initial.to a) p ≫ π =
          eHomWhiskerRight SSet.{u} (initial.to a) z :=
        pullback.lift_fst _ _ _
      rw [← he]
      have := (hC.gap (initial.to a) p).1
      infer_instance
    exact (isFibrant_iff_of_isTerminal _ (hC.initialHom z)).2 hfib
  have hKb : (b ⟶[SSet.{u}] z).KanComplex := by
    have hfib : Fibration (eHomWhiskerRight SSet.{u} (initial.to b) z) := by
      let p := terminal.from z
      have : IsIso (eHomWhiskerRight SSet.{u} (initial.to b) (⊤_ _)) :=
        isIso_of_isTerminal (hC.homTerminal b) (hC.homTerminal _) _
      let π := pullback.fst (eHomWhiskerLeft SSet.{u} (⊥_ _) p)
        (eHomWhiskerRight SSet.{u} (initial.to b) (⊤_ _))
      have : IsIso π := inferInstanceAs (IsIso (pullback.fst _ _))
      have he : homGap.{u, u + 1} C (initial.to b) p ≫ π =
          eHomWhiskerRight SSet.{u} (initial.to b) z :=
        pullback.lift_fst _ _ _
      rw [← he]
      have := (hC.gap (initial.to b) p).1
      infer_instance
    exact (isFibrant_iff_of_isTerminal _ (hC.initialHom z)).2 hfib
  exact ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan _)).1 hwf

private theorem hasSimplicialHomotopyInverse_uliftFunctor_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse ((SSet.uliftFunctor.{u + 1, u}).map f) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  have mapHomotopy : ∀ {X Y : SSet.{u}} {p q : X ⟶ Y}, SSet.Homotopy p q →
      SSet.Homotopy (L.map p) (L.map q) := fun {X Y p q} H ↦
    let hH : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y := H.h
    { h := { app := fun n ↦ TypeCat.ofHom fun ⟨⟨x⟩, t⟩ ↦
                ULift.up (hH.app n (x, stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv.{u + 1} t)))
             naturality := fun {m n} θ ↦ by
               apply ConcreteCategory.hom_ext; rintro ⟨⟨x⟩, t⟩
               have hnat := congrFun (congrArg (fun φ : (X ⊗ (Δ[1] : SSet.{u})).obj m ⟶ Y.obj n ↦
                 (φ : _ → _)) (hH.naturality θ))
                 (x, stdSimplex.objEquiv.{u}.symm (stdSimplex.objEquiv.{u + 1} t))
               exact congrArg ULift.up hnat }
      h₀ := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x⟩
        exact congrArg ULift.up (congrFun (congrArg (fun φ : X ⟶ Y ↦ (φ.app n : _ → _)) H.h₀) x)
      h₁ := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x⟩
        exact congrArg ULift.up (congrFun (congrArg (fun φ : X ⟶ Y ↦ (φ.app n : _ → _)) H.h₁) x)
      rel := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, hx⟩, _⟩
        exact False.elim hx }
  refine ⟨L.map g, ⟨?_⟩, ⟨?_⟩⟩
  · have h := mapHomotopy H₁
    rw [L.map_comp, L.map_id] at h
    exact h
  · have h := mapHomotopy H₂
    rw [L.map_comp, L.map_id] at h
    exact h

private theorem hasSimplicialHomotopyInverse_of_postcomp_isIso {A B C : SSet.{u + 1}}
    (f : A ⟶ B) (e : B ⟶ C) [IsIso e] (h : HasSimplicialHomotopyInverse (f ≫ e)) :
    HasSimplicialHomotopyInverse f := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h
  have hH₂₀ : SSet.ι₀ ≫ H₂.h = g ≫ f ≫ e := H₂.h₀
  have hH₂₁ : SSet.ι₁ ≫ H₂.h = 𝟙 C := H₂.h₁
  refine ⟨e ≫ g, ⟨?_⟩, ⟨?_⟩⟩
  · simpa only [Category.assoc] using H₁
  · refine
      { h := (e ▷ Δ[1]) ≫ H₂.h ≫ inv e
        h₀ := by
          have hi₀ : SSet.ι₀ ≫ (e ▷ (Δ[1] : SSet.{u + 1})) = e ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
          change (SSet.ι₀ ≫ (e ▷ Δ[1])) ≫ H₂.h ≫ inv e = (e ≫ g) ≫ f
          rw [hi₀, Category.assoc, ← Category.assoc SSet.ι₀, hH₂₀,
            Category.assoc, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        h₁ := by
          have hi₁ : SSet.ι₁ ≫ (e ▷ (Δ[1] : SSet.{u + 1})) = e ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
          change (SSet.ι₁ ≫ (e ▷ Δ[1])) ≫ H₂.h ≫ inv e = 𝟙 B
          rw [hi₁, Category.assoc, ← Category.assoc SSet.ι₁, hH₂₁, Category.id_comp,
            IsIso.hom_inv_id]
        rel := by
          apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, hx⟩, _⟩
          exact False.elim hx }

private theorem simplexHom_to_zero_eq (f g : ⦋1⦌ ⟶ ⦋0⦌) : f = g := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  apply Fin.ext
  have h1 := (f.toOrderHom i).isLt
  have h2 := (g.toOrderHom i).isLt
  dsimp [SimplexCategory.len] at h1 h2
  omega

private theorem areHomotopic_of_op {A B : SSet.{u + 1}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g)) :
    AreHomotopic f g := by
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨η, hη⟩ := h.exists_homotopy
  let hηh : A.op ⊗ (Δ[1] : SSet.{u + 1}) ⟶ B.op := η.h
  have hη₀ : SSet.ι₀ ≫ hηh = SSet.opFunctor.map f := η.h₀
  have hη₁ : SSet.ι₁ ≫ hηh = SSet.opFunctor.map g := η.h₁
  let ff : SSet.opFunctor.{u + 1}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let H : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ B :=
    ff.preimage ((IntervalCorrespondence.oppositePrismIso A).inv ≫ hηh)
  have hH : SSet.opFunctor.map H = (IntervalCorrespondence.oppositePrismIso A).inv ≫ hηh :=
    ff.map_preimage _
  have h0 : SSet.ι₀ ≫ H = g := by
    apply ff.map_injective
    rw [Functor.map_comp, hH, ← Category.assoc]
    have hf : IntervalCorrespondence.intervalFace A.op 1 ≫
        (IntervalCorrespondence.oppositePrismIso A).hom =
        SSet.opFunctor.map (IntervalCorrespondence.intervalFace A 0) :=
      IntervalCorrespondence.oppositePrismIso_face A 1
    have hf' : SSet.opFunctor.map SSet.ι₀ ≫ (IntervalCorrespondence.oppositePrismIso A).inv =
        SSet.ι₁ := by
      apply (cancel_mono (IntervalCorrespondence.oppositePrismIso A).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hf.symm
    rw [hf', hη₁]
  have h1 : SSet.ι₁ ≫ H = f := by
    apply ff.map_injective
    rw [Functor.map_comp, hH, ← Category.assoc]
    have hf : IntervalCorrespondence.intervalFace A.op 0 ≫
        (IntervalCorrespondence.oppositePrismIso A).hom =
        SSet.opFunctor.map (IntervalCorrespondence.intervalFace A 1) :=
      IntervalCorrespondence.oppositePrismIso_face A 0
    have hf' : SSet.opFunctor.map SSet.ι₁ ≫ (IntervalCorrespondence.oppositePrismIso A).inv =
        SSet.ι₀ := by
      apply (cancel_mono (IntervalCorrespondence.oppositePrismIso A).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hf.symm
    rw [hf', hη₀]
  have hgf : AreHomotopic g f := by
    rw [← h0, ← h1]
    apply areHomotopic_of_pointwise_isEquivalenceEdge H
    intro a
    let aop : A.op _⦋0⦌ := SSet.opObjEquiv.symm a
    have hEdge : opEdgeMap (IntervalCorrespondence.intervalEdge a ≫ H) =
        IntervalCorrespondence.intervalEdge aop ≫ hηh := by
      rw [opEdgeMap_comp, hH, ← Category.assoc]
      have he := IntervalCorrespondence.oppositePrismIso_edge (K := A) aop
      rw [Equiv.apply_symm_apply] at he
      rw [← he, Category.assoc]
      exact congrArg (IntervalCorrespondence.intervalEdge aop ≫ ·)
        ((IntervalCorrespondence.oppositePrismIso A).hom_inv_id_assoc hηh)
    have hOpIso : IsEquivalenceEdge (IntervalCorrespondence.intervalEdge aop ≫ hηh) := by
      have hz := hη aop
      have heq : SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge aop ≫ hηh) =
          (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy aop).edge := by
        rw [SSet.yonedaEquiv_comp, Edge.ofSimplicialObjectHomotopy_edge]
        change hηh.app (op ⦋1⦌) _ = hηh.app (op ⦋1⦌) _
        congr 1
        apply Prod.ext
        · exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ A.op.map θ.op aop) (simplexHom_to_zero_eq _ _)
        · apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
      exact isIso_homMk_of_edge_eq _ _ heq.symm hz
    rw [← hEdge] at hOpIso
    let x := B.δ 1 (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge a ≫ H))
    let y := B.δ 0 (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge a ≫ H))
    let e : B.Edge x y := Edge.mk' (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge a ≫ H))
    have heOp : (opEdge e).edge = SSet.yonedaEquiv (opEdgeMap (IntervalCorrespondence.intervalEdge a ≫ H)) := by
      rw [opEdge_edge, Edge.mk'_edge]
      dsimp only [opEdgeMap]
      rw [SSet.yonedaEquiv_comp]
      change SSet.opObjEquiv.symm ((IntervalCorrespondence.intervalEdge a ≫ H).app (op ⦋1⦌) _) =
        SSet.opObjEquiv.symm ((IntervalCorrespondence.intervalEdge a ≫ H).app (op ⦋1⦌) _)
      congr 2
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
    have hOpEdgeIso : IsIso (HomotopyCategory.homMk (opEdge e)) :=
      isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (opEdgeMap (IntervalCorrespondence.intervalEdge a ≫ H))))
        (opEdge e) heOp.symm hOpIso
    obtain ⟨invData⟩ := (isIso_homMk_iff_nonempty_invStruct (opEdge e)).1 hOpEdgeIso
    let inverse : B.Edge y x := Edge.mk (SSet.opObjEquiv invData.inv.edge)
      (by simp [SSet.δ_opObjEquiv, invData.inv.tgt_eq])
      (by simp [SSet.δ_opObjEquiv, invData.inv.src_eq])
    have hi : opEdge inverse = invData.inv := Edge.ext (Equiv.symm_apply_apply SSet.opObjEquiv _)
    exact (isIso_homMk_iff_nonempty_invStruct e).2
      ⟨⟨inverse, unopTriangle (by simpa only [hi, opEdge_id] using invData.invHomId),
        unopTriangle (by simpa only [hi, opEdge_id] using invData.homInvId)⟩⟩
  exact hgf.symm

end KenBrown

variable (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]

/-- The open-cover coverage on `paracompactOpens X`. -/
abbrev paracompactCovers (U : paracompactOpens X) (S : Set (paracompactOpens X)) : Prop :=
  ∀ x : U.1, ∃ V ∈ S, x.1 ∈ (V.1 : Set X)

/-- A strict simplicial presheaf on `paracompactOpens X` is a strict basis sheaf if it satisfies
`IsSimplicialPresheafSheaf` for the open covers of `paracompactOpens X`. -/
@[expose]
def IsStrictBasisSheaf (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) : Prop :=
  IsSimplicialPresheafSheaf (paracompactCovers X) F

/-- The object property on `N((Bᵒᵖ ⥤ SSet)^\circ_proj)` cutting out strict simplicial sheaves on
`B = paracompactOpens X`. -/
@[expose]
def strictBasisSheafObjects :
    ObjectProperty (projectivePresheafBifibrantNerve (paracompactOpens X)).HomotopyCategory :=
  letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  letI := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  fun x ↦ IsStrictBasisSheaf X
    (ForgetEnrichment.to SSet.{u}
      (simplicialNerveVertexEquiv _ (HomotopyCategory.objEquiv x))).val

/-- The full `∞`-subcategory of `N((Bᵒᵖ ⥤ SSet)^\circ_proj)` spanned by bifibrant strict
simplicial sheaves on `B = paracompactOpens X`. -/
@[expose]
def strictBasisSheavesNerve :
    (projectivePresheafBifibrantNerve (paracompactOpens X)).Subcomplex :=
  fullSubcategory (projectivePresheafBifibrantNerve (paracompactOpens X))
    (strictBasisSheafObjects X)

instance strictBasisSheavesNerve_quasicategory :
    (strictBasisSheavesNerve X : SSet.{u + 1}).Quasicategory :=
  fullSubcategory_quasicategory (strictBasisSheafObjects X)

omit [T2Space X] [ParacompactSpace X] in
/-- `IsStrictBasisSheaf X` agrees with `IsBasisSheaf (liftedParacompactOpens X)` on the
associated diagram in `spaces.{u}`. -/
theorem isStrictBasisSheaf_iff_isBasisSheaf (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) :
    IsStrictBasisSheaf X F ↔
      IsBasisSheaf (liftedParacompactOpens X)
        (strictPresheafDiagram (liftedParacompactOpensIso X) F hF) := by
  unfold IsStrictBasisSheaf IsBasisSheaf
  rw [isSimplicialPresheafSheaf_iff_isLimitDiagram_posetCone (liftedParacompactOpensIso X)
    (paracompactCovers X) F hF]
  refine forall₃_congr fun U S hS ↦ forall_congr' fun hU ↦ imp_congr ?_ Iff.rfl
  constructor
  · intro hcov x hx
    obtain ⟨V, hV, hxV⟩ := hcov ⟨x.down, hx⟩
    refine Set.mem_iUnion₂.2 ⟨(liftedParacompactOpensIso X).symm V, hV, hxV⟩
  · intro hcov ⟨x, hx⟩
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hcov (show ULift.up x ∈ U.1 from hx))
    exact ⟨liftedParacompactOpensIso X V,
      show (liftedParacompactOpensIso X).symm (liftedParacompactOpensIso X V) ∈ S from
        ((liftedParacompactOpensIso X).symm_apply_apply V).symm ▸ hV, hxV⟩

omit [T2Space X] [ParacompactSpace X] in
/-- `IsBasisSheaf` is invariant under `AreHomotopic`. -/
theorem isBasisSheaf_iff_of_areHomotopic {B : Set (Opens (ULift.{u + 1} X))}
    {F G : nerve Bᵒᵖ ⟶ spaces.{u}} (h : AreHomotopic F G) :
    IsBasisSheaf B F ↔ IsBasisSheaf B G :=
  forall₅_congr fun _ _ _ _ _ ↦ isLimitDiagram_iff_of_areHomotopic (h.comp_left _)

omit [T2Space X] [ParacompactSpace X] in
/-- `IsStrictBasisSheaf X` is invariant under pointwise weak equivalence between pointwise Kan
presheaves. -/
theorem isStrictBasisSheaf_iff_of_weakEquiv {F G : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ V, (F.obj V).KanComplex) (hG : ∀ V, (G.obj V).KanComplex)
    (w : F ⟶ G) (hw : ∀ V, simplicialGeometricWeakEquivalences (w.app V)) :
    IsStrictBasisSheaf X F ↔ IsStrictBasisSheaf X G := by
  rw [isStrictBasisSheaf_iff_isBasisSheaf X F hF, isStrictBasisSheaf_iff_isBasisSheaf X G hG]
  have h := (areHomotopic_strictKanDiagramNerve_of_weakEquiv hF hG w hw).comp_left
    (nerveOpLiftIso (liftedParacompactOpensIso X)).hom
  exact isBasisSheaf_iff_of_areHomotopic X h

/-- **Explicit upstream hypothesis (HTT Lemma 7.1.4.2)**: for every bifibrant strict simplicial
sheaf `F` on `paracompactOpens X`, the adjunction unit `F ⟶ Sing_X |F|_X` is a pointwise weak
equivalence. -/
@[expose]
def RelativeSheafUnitWeakEquivalence : Prop :=
  letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  ∀ (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}),
    IsCofibrant F → IsFibrant F → IsStrictBasisSheaf X F →
    ∀ V, simplicialGeometricWeakEquivalences
      (((relativeRealizationAdjunction X (paracompactOpens X)).unit.app F).app V)

/-- **HTT Theorem 7.1.4.3 (counit weak equivalence)** deduced from HTT Lemma 7.1.4.2 and
Proposition 7.1.3.14: for every `p : Over X` and every bifibrant `F` equipped with a pointwise
weak equivalence `w : F ⟶ Sing_X p`, the adjoint morphism `|F|_X ⟶ p` is a weak equivalence in
`spacesOverBaseModelCategory X (paracompactOpens X)`. -/
theorem relativeRealization_counit_weakEquivalence
    (h7142 : RelativeSheafUnitWeakEquivalence X)
    (p : Over X) (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant F]
    [letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsFibrant F]
    (w : F ⟶ relativeSingularBasisPresheaf (paracompactOpens X) p)
    (hw : ∀ V, simplicialGeometricWeakEquivalences (w.app V)) :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    WeakEquivalence
      (((relativeRealizationAdjunction X (paracompactOpens X)).homEquiv F p).symm w) := by
  let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let := spacesOverBaseModelCategory X (paracompactOpens X)
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let B := paracompactOpens X
  have hSingSheaf : IsStrictBasisSheaf X (relativeSingularBasisPresheaf B p) :=
    isSimplicialPresheafSheaf_relativeSingular (B := B)
      (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
      (fun V ↦ paracompactSpace_of_mem_paracompactOpenBasis V.2) p
  have hFkan : ∀ V, (F.obj V).KanComplex := fun V ↦ by
    let := kanQuillenModelCategory.{u}
    have h : projectiveFibrations Bᵒᵖ SSet.{u} (terminal.from F) :=
      (projectiveKanQuillenModelCategory_fibrations Bᵒᵖ) ▸
        (fibration_iff _).1 (inferInstance : Fibration (terminal.from F))
    let : Fibration ((terminal.from F).app V) := (projectiveFibrations_iff _).1 h V
    let e := (evaluation Bᵒᵖ SSet.{u}).obj V
    have ht := terminalIsTerminal.isTerminalObj e (⊤_ (Bᵒᵖ ⥤ SSet.{u}))
    exact (isFibrant_iff_of_isTerminal ((terminal.from F).app V) ht).2 inferInstance
  have hFsheaf : IsStrictBasisSheaf X F :=
    (isStrictBasisSheaf_iff_of_weakEquiv X hFkan (relativeSingularBasisPresheaf_kan p) w hw).2
      hSingSheaf
  have hUnit : ∀ V, simplicialGeometricWeakEquivalences
      (((relativeRealizationAdjunction X B).unit.app F).app V) :=
    h7142 F inferInstance inferInstance hFsheaf
  rw [weakEquivalence_iff, spacesOverBaseModelCategory_weakEquivalences]
  intro U
  let f := ((relativeRealizationAdjunction X B).homEquiv F p).symm w
  have htri : ((relativeRealizationAdjunction X B).unit.app F).app (op U) ≫
      relativeSingularPostcomp f U.1 = w.app (op U) := by
    have h1 := ((relativeRealizationAdjunction X B).homEquiv F p).apply_symm_apply w
    have h2 : (relativeRealizationAdjunction X B).homEquiv F p f =
        (relativeRealizationAdjunction X B).unit.app F ≫
          (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map f :=
      (relativeRealizationAdjunction X B).homEquiv_unit F p f
    have h3 := congrArg (fun φ : F ⟶ relativeSingularBasisPresheaf B p ↦ φ.app (op U))
      (h2.symm.trans h1)
    change (((relativeRealizationAdjunction X B).unit.app F).app (op U) ≫
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map f).app (op U)) =
      w.app (op U) at h3
    rw [enrichedUnderlying_relativeSingular_map_app X B f (op U)] at h3
    exact h3
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact simplicialGeometricWeakEquivalences.of_precomp _ _ (hUnit (op U))
    (htri.symm ▸ hw (op U))

/-- The strict comparison `strictBasisSheavesNerve X ⟶ paracompactBasisSheaves X`, obtained by
restricting `strictPresheafNerveComparison (paracompactOpens X) ≫ paracompactNerveReindex X` to
strict simplicial sheaves. -/
@[expose]
def strictBasisSheavesComparison :
    (strictBasisSheavesNerve X : SSet.{u + 1}) ⟶ (paracompactBasisSheaves X : SSet.{u + 1}) :=
  Subcomplex.lift
    ((strictBasisSheavesNerve X).ι ≫ strictPresheafNerveComparison (paracompactOpens X) ≫
      paracompactNerveReindex X) (by
    let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    let := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    rintro ⟨n⟩ _ ⟨x, rfl⟩
    rw [paracompactBasisSheaves, basisSheaves, mem_fullSubcategory_obj]
    intro v
    have hnat := ((strictBasisSheavesNerve X).ι ≫
      strictPresheafNerveComparison (paracompactOpens X) ≫
      paracompactNerveReindex X).naturality_apply v.op x
    let x0 := (strictBasisSheavesNerve X : SSet.{u + 1}).map v.op x
    have hx0 : IsStrictBasisSheaf X
        (ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _ x0.1)).val :=
      (mem_fullSubcategory_obj_zero (strictBasisSheafObjects X) x0.1).1 x0.2
    obtain ⟨F, hF⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm.surjective x0.1
    have hFsheaf : IsStrictBasisSheaf X (ForgetEnrichment.to SSet.{u} F).val := by
      rwa [← hF, Equiv.apply_symm_apply] at hx0
    change IsBasisSheaf (liftedParacompactOpens X)
      ((functionSpaceVertexEquiv (nerve (liftedParacompactOpens X)ᵒᵖ) spaces.{u}).symm
        (((ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u}).map v.op
          (((strictBasisSheavesNerve X).ι ≫ strictPresheafNerveComparison (paracompactOpens X) ≫
            paracompactNerveReindex X).app (op n) x)))
    rw [← hnat]
    change IsBasisSheaf (liftedParacompactOpens X)
      ((functionSpaceVertexEquiv (nerve (liftedParacompactOpens X)ᵒᵖ) spaces.{u}).symm
        ((paracompactNerveReindex X).app (op ⦋0⦌)
          ((strictPresheafNerveComparison (paracompactOpens X)).app (op ⦋0⦌) x0.1)))
    rw [← hF]
    have hv := (projectivePresheafBivariateData (paracompactOpens X)).toFunSpaces_vertex
      (ForgetEnrichment.to SSet.{u} F)
    have h1 : (strictPresheafNerveComparison (paracompactOpens X)).app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv _).symm F) =
        functionSpaceVertexEquiv _ spaces.{u}
          (strictKanDiagramNerve
            ((projectivePresheafBivariateData (paracompactOpens X)).diagramAt
              (ForgetEnrichment.to SSet.{u} F))
            ((projectivePresheafBivariateData (paracompactOpens X)).diagramAt_kan
              (ForgetEnrichment.to SSet.{u} F))) := by
      apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
      rw [Equiv.symm_apply_apply]
      exact hv
    rw [h1, paracompactNerveReindex, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    exact (isStrictBasisSheaf_iff_isBasisSheaf X _ _).1 hFsheaf)

omit [T2Space X] [ParacompactSpace X] in
@[reassoc]
theorem strictBasisSheavesComparison_ι :
    strictBasisSheavesComparison X ≫ (paracompactBasisSheaves X).ι =
      (strictBasisSheavesNerve X).ι ≫ strictPresheafNerveComparison (paracompactOpens X) ≫
        paracompactNerveReindex X :=
  rfl

private theorem intervalFace_map {X Y : SSet.{w}} (f : X ⟶ Y) (i : Fin 2) :
    IntervalCorrespondence.intervalFace X i ≫ (f ▷ (Δ[1] : SSet.{w})) =
      f ≫ IntervalCorrespondence.intervalFace Y i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private def liftHomotopyToFullSubcategory {A B : SSet.{u + 1}}
    (P : ObjectProperty B.HomotopyCategory)
    {f g : A ⟶ (fullSubcategory B P : SSet.{u + 1})}
    (η : SSet.Homotopy (f ≫ (fullSubcategory B P).ι) (g ≫ (fullSubcategory B P).ι)) :
    A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (fullSubcategory B P : SSet.{u + 1}) :=
  Subcomplex.lift η.h (by
    rintro d _ ⟨⟨z, t⟩, rfl⟩
    rw [mem_fullSubcategory_obj]
    intro v
    let z0 := A.map v.op z
    let t0 := (Δ[1] : SSet.{u + 1}).map v.op t
    have hnat : B.map v.op (η.h.app d (z, t)) = η.h.app (op ⦋0⦌) (z0, t0) :=
      congrFun (congrArg (fun φ : (A ⊗ (Δ[1] : SSet.{u + 1})).obj d ⟶ B _⦋0⦌ ↦ (φ : _ → _))
        (η.h.naturality v.op)).symm (z, t)
    change P (HomotopyCategory.mk (B.map v.op (η.h.app d (z, t))))
    rw [hnat]
    match hk : stdSimplex.obj₀Equiv t0 with
    | ⟨0, _⟩ =>
      have ht0 : t0 = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; exact hk
      have h0 : η.h.app (op ⦋0⦌) (z0, t0) =
          (f ≫ (fullSubcategory B P).ι).app (op ⦋0⦌) z0 := by
        rw [ht0]
        exact congrFun (congrArg (fun φ : A ⟶ B ↦ (φ.app (op ⦋0⦌) : _ → _)) η.h₀) z0
      rw [h0]
      exact (mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) z0).2
    | ⟨1, _⟩ =>
      have ht0 : t0 = stdSimplex.obj₀Equiv.symm 1 := by
        apply stdSimplex.obj₀Equiv.injective; rw [Equiv.apply_symm_apply]; exact hk
      have h1 : η.h.app (op ⦋0⦌) (z0, t0) =
          (g ≫ (fullSubcategory B P).ι).app (op ⦋0⦌) z0 := by
        rw [ht0]
        exact congrFun (congrArg (fun φ : A ⟶ B ↦ (φ.app (op ⦋0⦌) : _ → _)) η.h₁) z0
      rw [h1]
      exact (mem_fullSubcategory_obj_zero P _).1 (g.app (op ⦋0⦌) z0).2)

private theorem areHomotopic_of_fullSubcategory_ι {A B : SSet.{u + 1}} [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory)
    {f g : A ⟶ (fullSubcategory B P : SSet.{u + 1})}
    (h : AreHomotopic (f ≫ (fullSubcategory B P).ι) (g ≫ (fullSubcategory B P).ι)) :
    AreHomotopic f g := by
  obtain ⟨η, hη⟩ := h.exists_homotopy
  let Hsub := liftHomotopyToFullSubcategory P η
  have hHsub : Hsub ≫ (fullSubcategory B P).ι = η.h := Subcomplex.lift_ι _ _
  have h0 : SSet.ι₀ ≫ Hsub = f := by
    apply (cancel_mono (fullSubcategory B P).ι).1
    rw [Category.assoc, hHsub, η.h₀]
  have h1 : SSet.ι₁ ≫ Hsub = g := by
    apply (cancel_mono (fullSubcategory B P).ι).1
    rw [Category.assoc, hHsub, η.h₁]
  rw [← h0, ← h1]
  apply areHomotopic_of_pointwise_isEquivalenceEdge Hsub
  intro z
  have hEdge : (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Hsub) ≫
      (fullSubcategory B P).ι =
      CartesianMonoidalCategory.lift (SSet.const z) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ η.h := by
    rw [Category.assoc, hHsub]
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  have hmap : IsIso ((SSet.mapHomotopyCategory (fullSubcategory B P).ι).map
      (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 _) ≫ Hsub))))) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    have hz := hη z
    have heq : ((Edge.mk' (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 _) ≫
          Hsub))).map (fullSubcategory B P).ι).edge =
        (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy z).edge := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEdge, SSet.yonedaEquiv_comp,
        Edge.ofSimplicialObjectHomotopy_edge]
      change η.h.app (op ⦋1⦌) _ = η.h.app (op ⦋1⦌) _
      congr 1
      apply Prod.ext
      · exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ A.map θ.op z) (simplexHom_to_zero_eq _ _)
      · apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
    exact isIso_homMk_of_edge_eq _ _ heq.symm hz
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ ff _ _ _ hmap

private theorem originalRightEdge_isCocartesian_of_7142
    (h7142 : RelativeSheafUnitWeakEquivalence X) :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    letI := forgetEnrichmentModelCategory (Over X)
    ∀ y : BifibrantCategory (Over X),
      IsCocartesianEdge
        (originalProjection.{u, u + 1} (relativeRealizationEnrichedFunctor X (paracompactOpens X)))
        (originalRightEdge.{u, u + 1}
          (relativeRealizationForget_isQuillenAdjunction X (paracompactOpens X))
          (relativeRealizationEnrichedAdjunction X (paracompactOpens X)) y) := by
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let := spacesOverBaseModelCategory X (paracompactOpens X)
  let := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let := forgetEnrichmentModelCategory (Over X)
  let := (lifted.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).str
  let := (lifted.{u, u + 1} (Over X)).str
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} (Over X)
  let F := relativeRealizationEnrichedFunctor X (paracompactOpens X)
  let G := relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)
  let q := relativeRealizationForget_isQuillenAdjunction X (paracompactOpens X)
  let hC := forgetEnrichmentHomAxioms ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory (paracompactOpens X))
  let hD := forgetEnrichmentHomAxioms (Over X)
    (spacesOverBase_isSimplicialModelCategory X (paracompactOpens X))
  let A := relativeRealizationEnrichedAdjunction X (paracompactOpens X)
  intro y
  apply HigherToposTheory.isCocartesianEdge_of_isPullback
    (originalProjectionPullback.{u, u + 1} (F := F))
  rw [originalRightEdge_transport.{u, u + 1}]
  apply DerivedQuillenAdjunction.ReplacementMaps.cocartesian_of_opposite_point
    (F := liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F)
  apply (HigherToposTheory.nativeEdge_cartesian_iff
    (DerivedQuillenAdjunction.ReplacementMaps.oppositeEnrichedProjection
      (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F))
    (fun a b ↦ DerivedQuillenAdjunction.collageKan (liftQuillen.{u, u + 1} F G q)
      hC.lift hD.lift b.unop a.unop)
    rfl rfl _).2
  rintro ⟨⟨z | z, hz⟩⟩ h0
  · exact ((by decide : (1 : Fin 2) ≠ 0) h0).elim
  · let rMap := originalRightReplacement.{u, u + 1} (G := G) (bifibrantEquiv.{u, u + 1} (Over X) y)
    let rOrd := (ForgetEnrichment.equiv SSet.{u} (D := (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).functor.map rMap
    have hrWeq : WeakEquivalence rMap := inferInstance
    have hrOrdWeq : ∀ V, simplicialGeometricWeakEquivalences (rOrd.app V) := by
      have hw : weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) rOrd := hrWeq.1
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
      exact hw
    let Qobj := (bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).symm
      (originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y))
    have : IsCofibrant (ForgetEnrichment.of SSet.{u} Qobj.val) := Qobj.property.1
    have : IsCofibrant Qobj.val := (isCofibrant_forgetEnrichment_iff _ Qobj.val).1 Qobj.property.1
    have : IsFibrant Qobj.val := (isFibrant_forgetEnrichment_iff _ Qobj.val).1 Qobj.property.2
    have hcounitWeq : WeakEquivalence
        (((relativeRealizationAdjunction X (paracompactOpens X)).homEquiv Qobj.val y.val).symm rOrd) :=
      relativeRealization_counit_weakEquivalence X h7142 y.val Qobj.val rOrd hrOrdWeq
    let counitFE : ForgetEnrichment.of SSet.{u} (F.obj Qobj.val) ⟶
        ForgetEnrichment.of SSet.{u} y.val :=
      (ForgetEnrichment.equiv SSet.{u} (D := Over X)).inverse.map
        (((relativeRealizationAdjunction X (paracompactOpens X)).homEquiv Qobj.val y.val).symm rOrd)
    let z₀ : Over X := z
    have : WeakEquivalence counitFE := ⟨hcounitWeq.1⟩
    have : IsCofibrant (ForgetEnrichment.of SSet.{u} (F.obj Qobj.val)) :=
      DerivedQuillenAdjunction.quillenLeft_isCofibrant q (ForgetEnrichment.of SSet.{u} Qobj.val)
    have : IsCofibrant (ForgetEnrichment.of SSet.{u} y.val) := y.property.1
    have : IsFibrant (ForgetEnrichment.of SSet.{u} z₀) :=
      ((bifibrant_lift_iff.{u, u + 1} (T := Over X) z₀).1 hz).2
    have hHE : HasSimplicialHomotopyInverse
        (eHomWhiskerRight SSet.{u} counitFE (ForgetEnrichment.of SSet.{u} z₀)) :=
      HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerRight hD counitFE
        (ForgetEnrichment.of SSet.{u} z₀)
    have hMapEq : simplicialCorrespondencePostcompose
        (M := NativeCoherentOpposite.O (DerivedQuillenAdjunction.collage
          (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F)))
        (op (DerivedQuillenAdjunction.target
          (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F) ⟨z, hz⟩))
        (originalRightPointLifted.{u, u + 1} q A (bifibrantEquiv.{u, u + 1} (Over X) y)) =
        (SSet.uliftFunctor.{u + 1, u}).map
          (eHomWhiskerRight SSet.{u} counitFE (ForgetEnrichment.of SSet.{u} z₀)) := by
      have hpt : originalRightPointLifted.{u, u + 1} q A (bifibrantEquiv.{u, u + 1} (Over X) y) =
          Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
            (SSet.uliftFunctor.{u + 1, u}).map (ForgetEnrichment.homTo SSet.{u} counitFE) := by
        rw [originalRightPointLifted_eq.{u, u + 1}]
        congr 2
        apply (cancel_mono (RelativeRealization.mappingSpaceIso y.val Qobj.val).hom).1
        have h1 : ForgetEnrichment.homTo SSet.{u} counitFE ≫
            (RelativeRealization.mappingSpaceIso y.val Qobj.val).hom =
            ForgetEnrichment.homTo SSet.{u} rMap := by
          rw [← relativeRealization_enrichedAdjunctionHom_eq]
          let cOrd := ((relativeRealizationAdjunction X (paracompactOpens X)).homEquiv Qobj.val y.val).symm rOrd
          have h2 : (relativeRealizationAdjunction X (paracompactOpens X)).homEquiv Qobj.val y.val cOrd = rOrd :=
            ((relativeRealizationAdjunction X (paracompactOpens X)).homEquiv Qobj.val y.val).apply_symm_apply rOrd
          have h3 : eHomEquiv SSet.{u} cOrd = ForgetEnrichment.homTo SSet.{u} counitFE := rfl
          rw [← h3, enrichedAdjunctionHom, ← Category.assoc]
          have h4 : eHomEquiv SSet.{u} ((relativeRealizationAdjunction X (paracompactOpens X)).homEquiv Qobj.val y.val cOrd) =
              (eHomEquiv SSet.{u} cOrd ≫ G.map (F.obj Qobj.val) y.val) ≫
                eHomWhiskerRight SSet.{u}
                  ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app Qobj.val)
                  (G.obj y.val) := by
            rw [(relativeRealizationAdjunction X (paracompactOpens X)).homEquiv_unit]
            have hG : eHomEquiv SSet.{u} cOrd ≫ G.map (F.obj Qobj.val) y.val =
                eHomEquiv SSet.{u} ((enrichedUnderlying G).map cOrd) := rfl
            rw [hG]
            unfold eHomWhiskerRight
            rw [eHomEquiv_comp]
            apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl
          dsimp only [F, G, relativeRealizationEnrichedFunctor] at h4
          rw [← h4, h2]
          exact (forgetEnrichment_homTo_eq_eHomEquiv rMap).symm
        have h2 : (ForgetEnrichment.homTo SSet.{u} rMap ≫
            counitMate F G Qobj.val y.val (A.counit.app y.val)) ≫
            (RelativeRealization.mappingSpaceIso y.val Qobj.val).hom =
            ForgetEnrichment.homTo SSet.{u} rMap := by
          rw [Category.assoc]
          have hm : counitMate F G Qobj.val y.val (A.counit.app y.val) ≫
              (RelativeRealization.mappingSpaceIso y.val Qobj.val).hom = 𝟙 _ := by
            rw [counitMate_relativeRealizationEnrichedAdjunction X (paracompactOpens X) Qobj.val y.val,
              Iso.inv_hom_id]
          rw [hm]
          exact Category.comp_id _
        exact h2.trans h1.symm
      rw [hpt, simplicialCorrespondencePostcompose_formula]
      change (ρ_ ((SSet.uliftFunctor.{u + 1, u}).obj (y.val ⟶[SSet.{u}] z₀))).inv ≫
          ((SSet.uliftFunctor.{u + 1, u}).obj (y.val ⟶[SSet.{u}] z₀) ◁
            (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
              (SSet.uliftFunctor.{u + 1, u}).map (ForgetEnrichment.homTo SSet.{u} counitFE))) ≫
          (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) _ _ ≫
          (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} (F.obj Qobj.val) y.val z₀) = _
      rw [← Category.assoc _ (β_ _ _).hom, BraidedCategory.braiding_naturality_right, Category.assoc]
      have hρβ : (ρ_ ((SSet.uliftFunctor.{u + 1, u}).obj (y.val ⟶[SSet.{u}] z₀))).inv ≫
          (β_ ((SSet.uliftFunctor.{u + 1, u}).obj (y.val ⟶[SSet.{u}] z₀)) (𝟙_ SSet.{u + 1})).hom =
          (λ_ ((SSet.uliftFunctor.{u + 1, u}).obj (y.val ⟶[SSet.{u}] z₀))).inv := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [← Category.assoc (ρ_ _).inv, hρβ]
      simp only [comp_whiskerRight, Category.assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc,
        Functor.LaxMonoidal.left_unitality_inv_assoc, ← Functor.map_comp]
      rfl
    change HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose
        (M := NativeCoherentOpposite.O (DerivedQuillenAdjunction.collage
          (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F)))
        (op (DerivedQuillenAdjunction.target
          (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F) ⟨z, hz⟩))
        (originalRightPointLifted.{u, u + 1} q A (bifibrantEquiv.{u, u + 1} (Over X) y)))
    rw [hMapEq]
    exact hasSimplicialHomotopyInverse_uliftFunctor_map hHE

private theorem liftedCollage_postcompose_leftPoint_aux {C D : Type (u + 1)}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) (w₀ x₀ : C) (L₀ : D)
    (g : 𝟙_ SSet.{u} ⟶ (F.obj x₀ ⟶[SSet.{u}] L₀)) :
    (ρ_ ((SSet.uliftFunctor.{u + 1, u}).obj (w₀ ⟶[SSet.{u}] x₀))).inv ≫
      ((SSet.uliftFunctor.{u + 1, u}).obj (w₀ ⟶[SSet.{u}] x₀) ◁
        (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
          (SSet.uliftFunctor.{u + 1, u}).map g)) ≫
      (((SSet.uliftFunctor.{u + 1, u}).map (F.map w₀ x₀) ▷
        (SSet.uliftFunctor.{u + 1, u}).obj (F.obj x₀ ⟶[SSet.{u}] L₀)) ≫
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) _ _ ≫
        (SSet.uliftFunctor.{u + 1, u}).map (eComp SSet.{u} (F.obj w₀) (F.obj x₀) L₀)) =
    (SSet.uliftFunctor.{u + 1, u}).map
      (F.map w₀ x₀ ≫ (ρ_ (F.obj w₀ ⟶[SSet.{u}] F.obj x₀)).inv ≫
        ((F.obj w₀ ⟶[SSet.{u}] F.obj x₀) ◁ g) ≫ eComp SSet.{u} (F.obj w₀) (F.obj x₀) L₀) := by
  rw [← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).obj (w₀ ⟶[SSet.{u}] x₀) ◁ _),
    MonoidalCategory.whisker_exchange, Category.assoc, ← rightUnitor_inv_naturality_assoc]
  simp only [whiskerLeft_comp, Category.assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← Functor.map_comp]

private theorem liftedCollage_postcompose_leftPoint {C D : Type (u + 1)}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    [ModelCategory (ForgetEnrichment SSet.{u} C)] [ModelCategory (ForgetEnrichment SSet.{u} D)]
    (F : EnrichedFunctor SSet.{u} C D) :
    letI := (lifted.{u, u + 1} C).str
    letI := (lifted.{u, u + 1} D).str
    letI := SplitUniverseQuillen.liftedModel.{u, u + 1} C
    letI := SplitUniverseQuillen.liftedModel.{u, u + 1} D
    ∀ (w x : DerivedQuillenAdjunction.bifibrant (lifted.{u, u + 1} C))
      (L : DerivedQuillenAdjunction.bifibrant (lifted.{u, u + 1} D))
      (f : ForgetEnrichment.of SSet.{u} (F.obj (x.val : C)) ⟶
        ForgetEnrichment.of SSet.{u} (L.val : D)),
      simplicialCorrespondencePostcompose
        (M := DerivedQuillenAdjunction.collage (liftFunctor.{u, u + 1} C F))
        (DerivedQuillenAdjunction.source (liftFunctor.{u, u + 1} C F) w)
        (y := DerivedQuillenAdjunction.source (liftFunctor.{u, u + 1} C F) x)
        (z := DerivedQuillenAdjunction.target (liftFunctor.{u, u + 1} C F) L)
        (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
          (SSet.uliftFunctor.{u + 1, u}).map (ForgetEnrichment.homTo SSet.{u} f)) =
      (SSet.uliftFunctor.{u + 1, u}).map
        (F.map (w.val : C) (x.val : C) ≫
          eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj (w.val : C))) f) := by
  let := (lifted.{u, u + 1} C).str
  let := (lifted.{u, u + 1} D).str
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} C
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} D
  intro w x L f
  rw [simplicialCorrespondencePostcompose_formula]
  exact liftedCollage_postcompose_leftPoint_aux F w.val x.val L.val (ForgetEnrichment.homTo SSet.{u} f)

omit [T2Space X] [ParacompactSpace X] in
private theorem relativeRealization_left_postcomp_eq
    (w₀ x₀ : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (L₀ : Over X) :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    let F := relativeRealizationEnrichedFunctor X (paracompactOpens X)
    let G := relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)
    ∀ (lMap : ForgetEnrichment.of SSet.{u} (F.obj x₀) ⟶ ForgetEnrichment.of SSet.{u} L₀),
      let lOrd := (ForgetEnrichment.equiv SSet.{u} (D := Over X)).functor.map lMap
      let mateOrd : x₀ ⟶ (enrichedUnderlying G).obj L₀ :=
        (relativeRealizationAdjunction X (paracompactOpens X)).unit.app x₀ ≫
          (enrichedUnderlying G).map lOrd
      let mateFE : ForgetEnrichment.of SSet.{u} x₀ ⟶ ForgetEnrichment.of SSet.{u} (G.obj L₀) :=
        (ForgetEnrichment.equiv SSet.{u} (D := (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).inverse.map mateOrd
      (F.map w₀ x₀ ≫ eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj w₀)) lMap) ≫
        (RelativeRealization.mappingSpaceIso L₀ w₀).hom =
      eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} w₀) mateFE := by
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := spacesOverBaseEnrichedOrdinaryCategory X
  dsimp only
  intro lMap
  let F := relativeRealizationEnrichedFunctor X (paracompactOpens X)
  let G := relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)
  let lOrd : F.obj x₀ ⟶ L₀ := (ForgetEnrichment.equiv SSet.{u} (D := Over X)).functor.map lMap
  have hl : ForgetEnrichment.homTo SSet.{u} lMap = eHomEquiv SSet.{u} lOrd :=
    forgetEnrichment_homTo_eq_eHomEquiv lMap
  have hGwh : eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj w₀)) lMap ≫
      G.map (F.obj w₀) L₀ =
      G.map (F.obj w₀) (F.obj x₀) ≫
        eHomWhiskerLeft SSet.{u} (G.obj (F.obj w₀)) ((enrichedUnderlying G).map lOrd) := by
    change ((ρ_ (F.obj w₀ ⟶[SSet.{u}] F.obj x₀)).inv ≫
        ((F.obj w₀ ⟶[SSet.{u}] F.obj x₀) ◁ ForgetEnrichment.homTo SSet.{u} lMap) ≫
        eComp SSet.{u} (F.obj w₀) (F.obj x₀) L₀) ≫ G.map (F.obj w₀) L₀ = _
    rw [hl, Category.assoc, Category.assoc, G.map_comp,
      ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp, MonoidalCategory.tensorHom_def, Category.assoc,
      ← rightUnitor_inv_naturality_assoc]
    rfl
  rw [← relativeRealization_enrichedAdjunctionHom_eq, enrichedAdjunctionHom]
  change (F.map w₀ x₀ ≫ eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj w₀)) lMap) ≫
      G.map (F.obj w₀) L₀ ≫
      eHomWhiskerRight SSet.{u}
        ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app w₀) (G.obj L₀) = _
  rw [Category.assoc, ← Category.assoc (eHomWhiskerLeft _ _ lMap), hGwh, Category.assoc]
  have hEx : eHomWhiskerLeft SSet.{u} (G.obj (F.obj w₀)) ((enrichedUnderlying G).map lOrd) ≫
      eHomWhiskerRight SSet.{u}
        ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app w₀) (G.obj L₀) =
      eHomWhiskerRight SSet.{u}
        ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app w₀) (G.obj (F.obj x₀)) ≫
      eHomWhiskerLeft SSet.{u} w₀ ((enrichedUnderlying G).map lOrd) :=
    eHom_whisker_exchange (V := SSet.{u})
      ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app w₀)
      ((enrichedUnderlying G).map lOrd)
  rw [hEx, ← Category.assoc (G.map _ _), ← Category.assoc]
  have hL1 : (F.map w₀ x₀ ≫ G.map (F.obj w₀) (F.obj x₀)) ≫
      eHomWhiskerRight SSet.{u}
        ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app w₀) (G.obj (F.obj x₀)) =
      eHomWhiskerLeft SSet.{u} w₀
        ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app x₀) := by
    change ((eHomWhiskerLeft SSet.{u} w₀
        ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app x₀) ≫
        (RelativeRealization.mappingSpaceIso (F.obj x₀) w₀).inv) ≫
        G.map (F.obj w₀) (F.obj x₀)) ≫
      eHomWhiskerRight SSet.{u}
        ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app w₀) (G.obj (F.obj x₀)) = _
    rw [Category.assoc, Category.assoc]
    have hinv : G.map (F.obj w₀) (F.obj x₀) ≫
        eHomWhiskerRight SSet.{u}
          ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app w₀) (G.obj (F.obj x₀)) =
        (RelativeRealization.mappingSpaceIso (F.obj x₀) w₀).hom := by
      rw [← relativeRealization_enrichedAdjunctionHom_eq]; rfl
    rw [hinv, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (F.map w₀ x₀), hL1]
  have hcomp := ((eHomFunctor SSet.{u} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).obj (op w₀)).map_comp
    ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app x₀)
    ((enrichedUnderlying G).map lOrd)
  exact hcomp.symm

omit [T2Space X] [ParacompactSpace X] in
private theorem originalLeftEdge_isCartesian_of_7142
    (h7142 : RelativeSheafUnitWeakEquivalence X) :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    letI := forgetEnrichmentModelCategory (Over X)
    ∀ x : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}),
      IsStrictBasisSheaf X x.val →
      IsCartesianEdge
        (originalProjection.{u, u + 1} (relativeRealizationEnrichedFunctor X (paracompactOpens X)))
        (originalLeftEdge.{u, u + 1}
          (relativeRealizationForget_isQuillenAdjunction X (paracompactOpens X)) x) := by
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let := spacesOverBaseModelCategory X (paracompactOpens X)
  let := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let := forgetEnrichmentModelCategory (Over X)
  let := (lifted.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).str
  let := (lifted.{u, u + 1} (Over X)).str
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} (Over X)
  let F := relativeRealizationEnrichedFunctor X (paracompactOpens X)
  let G := relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)
  let q := relativeRealizationForget_isQuillenAdjunction X (paracompactOpens X)
  let hC := forgetEnrichmentHomAxioms ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory (paracompactOpens X))
  let hD := forgetEnrichmentHomAxioms (Over X)
    (spacesOverBase_isSimplicialModelCategory X (paracompactOpens X))
  intro x hxSheaf
  apply HigherToposTheory.isCartesianEdge_of_isPullback
    (originalProjectionPullback.{u, u + 1} (F := F))
  rw [originalLeftEdge_transport.{u, u + 1}]
  apply (HigherToposTheory.nativeEdge_cartesian_iff
    (DerivedQuillenAdjunction.projection
      (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F))
    (DerivedQuillenAdjunction.collageKan (liftQuillen.{u, u + 1} F G q) hC.lift hD.lift)
    rfl rfl _).2
  rintro ⟨w | w, hw⟩ h0
  · let lMap := originalLeftReplacement.{u, u + 1} (F := F)
      (bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) x)
    let lOrd := (ForgetEnrichment.equiv SSet.{u} (D := Over X)).functor.map lMap
    have hlWeq : WeakEquivalence lMap := inferInstance
    have hlOrdWeq : ∀ V, simplicialGeometricWeakEquivalences
        (((enrichedUnderlying G).map lOrd).app V) := by
      have hw' : weakEquivalences (Over X) lOrd := hlWeq.1
      rw [spacesOverBaseModelCategory_weakEquivalences] at hw'
      intro V
      rw [enrichedUnderlying_relativeSingular_map_app]
      exact hw' V.unop
    have : IsCofibrant x.val := (isCofibrant_forgetEnrichment_iff _ x.val).1 x.property.1
    have : IsFibrant x.val := (isFibrant_forgetEnrichment_iff _ x.val).1 x.property.2
    have hUnit : ∀ V, simplicialGeometricWeakEquivalences
        (((relativeRealizationAdjunction X (paracompactOpens X)).unit.app x.val).app V) :=
      h7142 x.val inferInstance inferInstance hxSheaf
    let Lobj := (bifibrantEquiv.{u, u + 1} (Over X)).symm
      (originalLeftObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) x))
    let mateOrd : x.val ⟶ (enrichedUnderlying G).obj Lobj.val :=
      (relativeRealizationAdjunction X (paracompactOpens X)).unit.app x.val ≫
        (enrichedUnderlying G).map lOrd
    have hmateWeq : ∀ V, simplicialGeometricWeakEquivalences (mateOrd.app V) := fun V ↦
      simplicialGeometricWeakEquivalences.comp_mem _ _ (hUnit V) (hlOrdWeq V)
    let mateFE : ForgetEnrichment.of SSet.{u} x.val ⟶
        ForgetEnrichment.of SSet.{u} (G.obj Lobj.val) :=
      (ForgetEnrichment.equiv SSet.{u} (D := (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).inverse.map mateOrd
    let w₀ : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u} := w
    have : WeakEquivalence mateFE := by
      refine ⟨?_⟩
      change weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) mateOrd
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
      exact hmateWeq
    have : IsCofibrant (ForgetEnrichment.of SSet.{u} w₀) :=
      ((bifibrant_lift_iff.{u, u + 1} (T := (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) w₀).1 hw).1
    have : IsFibrant (ForgetEnrichment.of SSet.{u} x.val) := x.property.2
    have : IsFibrant (ForgetEnrichment.of SSet.{u} Lobj.val) := Lobj.property.2
    have : IsFibrant (ForgetEnrichment.of SSet.{u} (G.obj Lobj.val)) :=
      DerivedQuillenAdjunction.quillenRight_isFibrant q (ForgetEnrichment.of SSet.{u} Lobj.val)
    have hHE : HasSimplicialHomotopyInverse
        (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} w₀) mateFE) :=
      HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerLeft hC
        (ForgetEnrichment.of SSet.{u} w₀) mateFE
    have hPostEq : simplicialCorrespondencePostcompose
        (DerivedQuillenAdjunction.source
          (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F) ⟨w, hw⟩)
        (originalLeftPointLifted.{u, u + 1} q
          (bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) x)) ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (RelativeRealization.mappingSpaceIso Lobj.val w₀).hom =
        (SSet.uliftFunctor.{u + 1, u}).map
          (eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} w₀) mateFE) := by
      have hPostLifted : simplicialCorrespondencePostcompose
          (DerivedQuillenAdjunction.source
            (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F) ⟨w, hw⟩)
          (originalLeftPointLifted.{u, u + 1} q
            (bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) x)) =
          (SSet.uliftFunctor.{u + 1, u}).map
            (F.map w₀ x.val ≫ eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj w₀)) lMap) := by
        rw [originalLeftPointLifted_eq.{u, u + 1}]
        exact liftedCollage_postcompose_leftPoint F ⟨w, hw⟩
          (bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) x)
          (originalLeftObject.{u, u + 1} q
            (bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) x)) lMap
      rw [hPostLifted, ← (SSet.uliftFunctor.{u + 1, u}).map_comp]
      congr 1
      exact relativeRealization_left_postcomp_eq X w₀ x.val Lobj.val lMap
    have : IsIso ((SSet.uliftFunctor.{u + 1, u}).map
        (RelativeRealization.mappingSpaceIso Lobj.val w₀).hom) :=
      inferInstance
    have hHE' := hasSimplicialHomotopyInverse_uliftFunctor_map hHE
    rw [← hPostEq] at hHE'
    exact hasSimplicialHomotopyInverse_of_postcomp_isIso _ _ hHE'
  · exact ((by decide : (1 : Fin 2) ≠ 0) h0).elim

/-- **HTT Theorem 7.1.4.3 / Corollary 7.1.4.4 (strict-sheaf nerve equivalence)**: under HTT
Lemma 7.1.4.2 (`RelativeSheafUnitWeakEquivalence X`), the derived right adjoint of `|-|_X ⊣ Sing_X`
factors through `strictBasisSheavesNerve X` as a categorical equivalence
`R_shv : N(Top^\circ_{/X}) ⟶ strictBasisSheavesNerve X` satisfying
`R_shv ≫ strictBasisSheavesComparison X ≃ singBasisFunctor X`. -/
theorem exists_derivedRightToStrictBasisSheaves
    (h7142 : RelativeSheafUnitWeakEquivalence X) :
    ∃ R_shv : spacesOverBaseBifibrantNerve X (paracompactOpens X) ⟶
        (strictBasisSheavesNerve X : SSet.{u + 1}),
      SimplicialMap.IsCategoricalEquivalence R_shv ∧
        AreHomotopic (R_shv ≫ strictBasisSheavesComparison X) (singBasisFunctor X) := by
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let := spacesOverBaseModelCategory X (paracompactOpens X)
  let := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let := forgetEnrichmentModelCategory (Over X)
  let := (lifted.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).str
  let := (lifted.{u, u + 1} (Over X)).str
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let := SplitUniverseQuillen.liftedModel.{u, u + 1} (Over X)
  let F := relativeRealizationEnrichedFunctor X (paracompactOpens X)
  let G := relativeSingularOnBasisEnrichedFunctor X (paracompactOpens X)
  let q := relativeRealizationForget_isQuillenAdjunction X (paracompactOpens X)
  let hC := forgetEnrichmentHomAxioms ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory (paracompactOpens X))
  let hD := forgetEnrichmentHomAxioms (Over X)
    (spacesOverBase_isSimplicialModelCategory X (paracompactOpens X))
  let A := relativeRealizationEnrichedAdjunction X (paracompactOpens X)
  let M := originalCorrespondence.{u, u + 1} F
  let H := relativeDerivedAdjunction X (paracompactOpens X)
  obtain ⟨f₀, g₀, K₀, J₀, hK₀, hJ₀⟩ := SplitUniverseQuillen.exists_originalCylinders.{u, u + 1} q hC hD A
  -- (1) Every `originalRightEdge y` is also coCartesian.
  have hJ_cocart := originalRightEdge_isCocartesian_of_7142 X h7142
  -- (2) `g₀` factors through `strictBasisSheavesNerve X`.
  have hg₀_mem : ∀ y : (spacesOverBaseBifibrantNerve X (paracompactOpens X)) _⦋0⦌,
      strictBasisSheafObjects X (HomotopyCategory.mk (g₀.app (op ⦋0⦌) y)) := by
    intro y
    obtain ⟨yFE, rfl⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (BifibrantCategory (Over X)))).symm.surjective y
    let y : BifibrantCategory (Over X) := ForgetEnrichment.to SSet.{u} yFE
    have hyFE : yFE = ForgetEnrichment.of SSet.{u} y := rfl
    rw [hyFE]
    have hv : g₀.app (op ⦋0⦌) ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
          (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} y)) =
        (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
          (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm
          (ForgetEnrichment.of SSet.{u}
            ((bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).symm
              (originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y)))) := by
      have hs := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) (hJ₀ y)
      change stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} y)) ≫ J₀.hom =
          stdSimplex.δ (1 : Fin 2) ≫ originalRightEdge.{u, u + 1} q A y at hs
      have h0 : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} y)) ≫ J₀.hom =
          SSet.const (g₀.app (op ⦋0⦌) ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} y))) ≫
            M.sourceInclusion := by
        have hedg : stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge
            ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
              (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} y)) =
            SSet.const ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
              (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} y)) ≫
              IntervalCorrespondence.intervalFace _ 0 := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace]
          · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
              stdSimplex.δ_one_eq_const]
        rw [← Category.assoc, hedg, Category.assoc, J₀.atSource, ← Category.assoc, SSet.const_comp]
      rw [h0] at hs
      let v1 := g₀.app (op ⦋0⦌) ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
          (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} y))
      let v2 := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
          (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm
        (ForgetEnrichment.of SSet.{u}
          ((bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).symm
            (originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y))))
      have htot : (SSet.const v1 ≫ M.sourceInclusion) ≫ (totalIso.{u, u + 1} F).hom =
          (stdSimplex.δ (1 : Fin 2) ≫ originalRightEdge.{u, u + 1} q A y) ≫
            (totalIso.{u, u + 1} F).hom := congrArg (· ≫ (totalIso.{u, u + 1} F).hom) hs
      rw [Category.assoc, originalCorrespondence_sourceInclusion.{u, u + 1},
        sourceComparison.{u, u + 1}, DerivedQuillenAdjunction.correspondence_sourceInclusion,
        Category.assoc, originalRightEdge_transport.{u, u + 1}] at htot
      have hvEq := congrArg (fun φ ↦ coherentNerveVertexEquiv _ (SSet.yonedaEquiv φ)) htot
      have hL : coherentNerveVertexEquiv _ (SSet.yonedaEquiv
          (SSet.const v1 ≫ (endpointIso.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom ≫
            (simplicialNerveFunctor.map (DerivedQuillenAdjunction.sourceInclusion
              (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F))))) =
          DerivedQuillenAdjunction.source
            (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F)
            (coherentNerveVertexEquiv _ ((endpointIso.{u, u + 1}
              ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom.app (op ⦋0⦌) v1)) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp, coherentNerveVertexEquiv_naturality,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        rfl
      have hR : coherentNerveVertexEquiv _ (SSet.yonedaEquiv
          (stdSimplex.δ (1 : Fin 2) ≫ (coherentNerveEdgeOfPoint
            (originalRightPointLifted.{u, u + 1} q A (bifibrantEquiv.{u, u + 1} (Over X) y))).val)) =
          DerivedQuillenAdjunction.source
            (liftFunctor.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) F)
            (originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y)) :=
        (coherentNerveEdgeOfPoint _).property.1
      rw [hL, hR] at hvEq
      have hobjEq : coherentNerveVertexEquiv _ ((endpointIso.{u, u + 1}
            ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom.app (op ⦋0⦌) v1) =
          originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y) := by
        apply Subtype.ext
        exact Sum.inl.inj (congrArg Subtype.val hvEq)
      have he2 := endpointIso_vertex.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
        ((bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).symm
          (originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y)))
      have he2' : coherentNerveVertexEquiv _ ((endpointIso.{u, u + 1}
            ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom.app (op ⦋0⦌) v2) =
          originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y) := by
        change coherentNerveVertexEquiv _ ((endpointIso.{u, u + 1}
            ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom.app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm
            ((bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).symm
              (originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y))))) = _
        rw [he2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hAppEq : (endpointIso.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom.app (op ⦋0⦌) v1 =
          (endpointIso.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom.app (op ⦋0⦌) v2 :=
        (coherentNerveVertexEquiv _).injective (hobjEq.trans he2'.symm)
      have hinv := congrArg (fun z ↦ (endpointIso.{u, u + 1}
          ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).inv.app (op ⦋0⦌) z) hAppEq
      have hl1 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
        ((endpointIso.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom_inv_id_app (op ⦋0⦌))) v1
      have hl2 := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
        ((endpointIso.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).hom_inv_id_app (op ⦋0⦌))) v2
      exact hl1.symm.trans (hinv.trans hl2)
    rw [hv]
    change IsStrictBasisSheaf X
      (ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
        (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))) ((simplicialNerveVertexEquiv _).symm _))).val
    rw [Equiv.apply_symm_apply]
    let rMap := originalRightReplacement.{u, u + 1} (G := G) (bifibrantEquiv.{u, u + 1} (Over X) y)
    let rOrd := (ForgetEnrichment.equiv SSet.{u} (D := (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).functor.map rMap
    have hrWeq : WeakEquivalence rMap := inferInstance
    have hrOrdWeq : ∀ V, simplicialGeometricWeakEquivalences (rOrd.app V) := by
      have hw : weakEquivalences ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) rOrd := hrWeq.1
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hw
      exact hw
    have hSingSheaf : IsStrictBasisSheaf X (relativeSingularBasisPresheaf (paracompactOpens X) y.val) :=
      isSimplicialPresheafSheaf_relativeSingular (B := paracompactOpens X)
        (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
        (fun V ↦ paracompactSpace_of_mem_paracompactOpenBasis V.2) y.val
    let Qbi : BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :=
      (bifibrantEquiv.{u, u + 1} ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})).symm
        (originalRightObject.{u, u + 1} q (bifibrantEquiv.{u, u + 1} (Over X) y))
    have hQkan : ∀ V, (Qbi.val.obj V).KanComplex :=
      (projectivePresheafBivariateData (paracompactOpens X)).diagramAt_kan Qbi
    exact (isStrictBasisSheaf_iff_of_weakEquiv X hQkan (relativeSingularBasisPresheaf_kan y.val)
      rOrd hrOrdWeq).2 hSingSheaf
  let R_shv : spacesOverBaseBifibrantNerve X (paracompactOpens X) ⟶
      (strictBasisSheavesNerve X : SSet.{u + 1}) :=
    Subcomplex.lift g₀ (range_le_fullSubcategory_of_vertices _ g₀ hg₀_mem)
  have hR_shv_ι : R_shv ≫ (strictBasisSheavesNerve X).ι = g₀ := Subcomplex.lift_ι _ _
  -- (3) For every `x ∈ strictBasisSheavesNerve X`, `originalLeftEdge x` is also Cartesian.
  have hK_cart := originalLeftEdge_isCartesian_of_7142 X h7142
  -- (4) Show `R_shv ≫ (ι ≫ f₀) ≃ 𝟙 _` and `(ι ≫ f₀) ≫ R_shv ≃ 𝟙 _`.
  let L_shv : (strictBasisSheavesNerve X : SSet.{u + 1}) ⟶
      spacesOverBaseBifibrantNerve X (paracompactOpens X) := (strictBasisSheavesNerve X).ι ≫ f₀
  let : (originalNerve.{u, u + 1} (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}))).Quasicategory :=
    projectivePresheafBifibrantNerve_quasicategory (paracompactOpens X)
  let : (originalNerve.{u, u + 1} (BifibrantCategory (Over X))).Quasicategory :=
    spacesOverBaseBifibrantNerve_quasicategory X (paracompactOpens X)
  -- (4a) `R_shv ≫ L_shv = g₀ ≫ f₀ ≃ 𝟙 _` via cocartesian cylinders `J₀` and `g₀^* K₀`.
  have hRL : AreHomotopic (R_shv ≫ L_shv) (𝟙 (spacesOverBaseBifibrantNerve X (paracompactOpens X))) := by
    have hcompEq : R_shv ≫ L_shv = g₀ ≫ f₀ := by
      dsimp only [L_shv]; rw [← Category.assoc, hR_shv_ι]
    rw [hcompEq]
    let : SSet.opFunctor.{u + 1}.IsEquivalence := SSet.opEquivalence.{u + 1}.isEquivalence_functor
    let : (originalNerve.{u, u + 1} (BifibrantCategory (Over X))).op.Quasicategory :=
      LeanFormalizations.Quasicategories.quasicategory_op
    have hpOp : IsCartesianFibration M.opposite.projection :=
      (M.isCartesianFibration_opposite_iff).2 H.cocartesian
    let K_g₀ : M.Cylinder (g₀ ≫ M.sourceInclusion) ((g₀ ≫ f₀) ≫ M.targetInclusion) :=
      ⟨(g₀ ▷ Δ[1]) ≫ K₀.hom,
       by rw [Category.assoc, K₀.over, CartesianMonoidalCategory.whiskerRight_snd],
       by rw [← Category.assoc, intervalFace_map, Category.assoc, K₀.atSource],
       by rw [← Category.assoc, intervalFace_map, Category.assoc, K₀.atTarget, Category.assoc]⟩
    have hJ₀_op : ∀ y, IsCartesianEdge M.opposite.projection
        (IntervalCorrespondence.intervalEdge y ≫ J₀.opposite.hom) := by
      intro y
      have he := J₀.opposite_edge y
      rw [he]
      obtain ⟨y', hy'⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
        (BifibrantCategory (Over X)))).symm.surjective (SSet.opObjEquiv y)
      have hJ' := hJ₀ (ForgetEnrichment.to SSet.{u} y')
      change IntervalCorrespondence.intervalEdge
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory (Over X)))).symm y') ≫ J₀.hom = _ at hJ'
      rw [← hy', hJ']
      exact (IntervalCorrespondence.isCartesianEdge_oppositeProjection_iff _ _).2
        (hJ_cocart (ForgetEnrichment.to SSet.{u} y'))
    have hKg₀_op : ∀ y, IsCartesianEdge M.opposite.projection
        (IntervalCorrespondence.intervalEdge y ≫ K_g₀.opposite.hom) := by
      intro y
      have he := K_g₀.opposite_edge y
      rw [he]
      have h1 : IntervalCorrespondence.intervalEdge (SSet.opObjEquiv y) ≫ K_g₀.hom =
          IntervalCorrespondence.intervalEdge (g₀.app (op ⦋0⦌) (SSet.opObjEquiv y)) ≫ K₀.hom := by
        dsimp only [K_g₀]
        rw [← Category.assoc]
        exact congrArg (· ≫ K₀.hom) (SplitUniverseQuillen.intervalEdge_map g₀ _)
      rw [h1]
      obtain ⟨x', hx'⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
        (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm.surjective
        (g₀.app (op ⦋0⦌) (SSet.opObjEquiv y))
      have hK' := hK₀ (ForgetEnrichment.to SSet.{u} x')
      change IntervalCorrespondence.intervalEdge
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm x') ≫ K₀.hom = _ at hK'
      rw [← hx', hK']
      exact (IntervalCorrespondence.isCartesianEdge_oppositeProjection_iff _ _).2
        (originalLeftEdge_isCocartesianOnOriginalNerve.{u, u + 1} q hC hD
          (ForgetEnrichment.to SSet.{u} x'))
    let F₁ := AssociatedRelativeOvercategory.sectionsOfFamily hpOp J₀.opposite.hom
      J₀.opposite.over hJ₀_op
    let F₂ := AssociatedRelativeOvercategory.sectionsOfFamily hpOp K_g₀.opposite.hom
      K_g₀.opposite.over hKg₀_op
    have hF12 : F₂ ≫ AssociatedRelativeOvercategory.sectionEvaluation hpOp 1 =
        F₁ ≫ AssociatedRelativeOvercategory.sectionEvaluation hpOp 1 := by
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [Category.assoc, Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
        AssociatedRelativeOvercategory.sectionEvaluation_fst,
        AssociatedRelativeOvercategory.family_sectionsOfFamily,
        AssociatedRelativeOvercategory.family_sectionsOfFamily,
        J₀.opposite.atTarget, K_g₀.opposite.atTarget]
    obtain ⟨Hsec, hH0, hH1, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
      (AssociatedRelativeOvercategory.sectionEvaluation_final_rlp hpOp) hF12 rfl
    let : (correspondenceFiber M.opposite.projection 0).Quasicategory :=
      M.opposite.quasicategory_fiber hpOp 0
    have h0_fib : AreHomotopic
        (SSet.opFunctor.map (g₀ ≫ f₀) ≫ M.opposite.source)
        (SSet.opFunctor.map (𝟙 _) ≫ M.opposite.source) := by
      have hA : F₂ ≫ AssociatedRelativeOvercategory.sectionEvaluation hpOp 0 =
          SSet.opFunctor.map (g₀ ≫ f₀) ≫ M.opposite.source := by
        apply AssociatedRelativeOvercategory.fiberHom_ext
        rw [Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
          AssociatedRelativeOvercategory.family_sectionsOfFamily, K_g₀.opposite.atSource]
        change SSet.opFunctor.map (g₀ ≫ f₀ ≫ M.targetInclusion) = _
        rw [← Category.assoc, Functor.map_comp, ← IntervalCorrespondence.opposite_sourceInclusion]
        rfl
      have hB : F₁ ≫ AssociatedRelativeOvercategory.sectionEvaluation hpOp 0 =
          SSet.opFunctor.map (𝟙 _) ≫ M.opposite.source := by
        apply AssociatedRelativeOvercategory.fiberHom_ext
        rw [Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
          AssociatedRelativeOvercategory.family_sectionsOfFamily, J₀.opposite.atSource,
          SSet.opFunctor.map_id, Category.id_comp, ← IntervalCorrespondence.opposite_sourceInclusion]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        (functionSpaceIsoClass_eq_of_coherentCylinder
          (Hsec ≫ AssociatedRelativeOvercategory.sectionEvaluation hpOp 0)
          (by rw [← Category.assoc, hH0, hA]) (by rw [← Category.assoc, hH1, hB]))
    obtain ⟨r, hr, _⟩ := (SSet.categoricalEquivalences_iff_exists_inverse M.opposite.source).1
      M.opposite.sourceEquivalence
    have retract (φ : (spacesOverBaseBifibrantNerve X (paracompactOpens X)).op ⟶
        (spacesOverBaseBifibrantNerve X (paracompactOpens X)).op) :
        AreHomotopic ((φ ≫ M.opposite.source) ≫ r) φ := by
      have e := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr).comp_left φ
      rw [Category.assoc]
      exact (Category.comp_id φ) ▸ e
    have hop : AreHomotopic (SSet.opFunctor.map (g₀ ≫ f₀)) (SSet.opFunctor.map (𝟙 _)) :=
      (retract _).symm.trans ((h0_fib.comp_right r).trans (retract _))
    exact areHomotopic_of_op hop
  -- (4b) `L_shv ≫ R_shv ≃ 𝟙 _` via cartesian cylinders `ι^* K₀` and `L_shv^* J₀`.
  have hLR_ι : AreHomotopic (L_shv ≫ g₀) (strictBasisSheavesNerve X).ι := by
    have hp : IsCartesianFibration M.projection := H.cartesian
    let ιShv : (strictBasisSheavesNerve X : SSet.{u + 1}) ⟶
        originalNerve.{u, u + 1} (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})) :=
      (strictBasisSheavesNerve X).ι
    let LShv : (strictBasisSheavesNerve X : SSet.{u + 1}) ⟶
        originalNerve.{u, u + 1} (BifibrantCategory (Over X)) := L_shv
    let K_shv : M.Cylinder (ιShv ≫ M.sourceInclusion) (LShv ≫ M.targetInclusion) :=
      ⟨(ιShv ▷ Δ[1]) ≫ K₀.hom,
       by rw [Category.assoc, K₀.over, CartesianMonoidalCategory.whiskerRight_snd],
       by rw [← Category.assoc, intervalFace_map, Category.assoc, K₀.atSource],
       by rw [← Category.assoc, intervalFace_map, Category.assoc, K₀.atTarget, Category.assoc]⟩
    let J_shv : M.Cylinder ((LShv ≫ g₀) ≫ M.sourceInclusion) (LShv ≫ M.targetInclusion) :=
      ⟨(LShv ▷ Δ[1]) ≫ J₀.hom,
       by rw [Category.assoc, J₀.over, CartesianMonoidalCategory.whiskerRight_snd],
       by rw [← Category.assoc, intervalFace_map, Category.assoc, J₀.atSource, Category.assoc]; rfl,
       by rw [← Category.assoc, intervalFace_map, Category.assoc, J₀.atTarget]⟩
    have hK_shv_cart : ∀ x, IsCartesianEdge M.projection
        (IntervalCorrespondence.intervalEdge x ≫ K_shv.hom) := by
      intro x
      have h1 : IntervalCorrespondence.intervalEdge x ≫ K_shv.hom =
          IntervalCorrespondence.intervalEdge x.1 ≫ K₀.hom := by
        dsimp only [K_shv]
        rw [← Category.assoc]
        exact congrArg (· ≫ K₀.hom) (SplitUniverseQuillen.intervalEdge_map ιShv x)
      rw [h1]
      obtain ⟨x', hx'⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
        (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm.surjective x.1
      have hxSheaf : IsStrictBasisSheaf X (ForgetEnrichment.to SSet.{u} x').val := by
        have hmem := (mem_fullSubcategory_obj_zero (strictBasisSheafObjects X) x.1).1 x.2
        rw [← hx'] at hmem
        dsimp only [strictBasisSheafObjects] at hmem
        rw [show HomotopyCategory.objEquiv (HomotopyCategory.mk _) = _ from Equiv.apply_symm_apply _ _] at hmem
        rwa [Equiv.apply_symm_apply] at hmem
      have hK' := hK₀ (ForgetEnrichment.to SSet.{u} x')
      change IntervalCorrespondence.intervalEdge
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm x') ≫ K₀.hom = _ at hK'
      rw [← hx', hK']
      exact hK_cart (ForgetEnrichment.to SSet.{u} x') hxSheaf
    have hJ_shv_cart : ∀ x, IsCartesianEdge M.projection
        (IntervalCorrespondence.intervalEdge x ≫ J_shv.hom) := by
      intro x
      have h1 : IntervalCorrespondence.intervalEdge x ≫ J_shv.hom =
          IntervalCorrespondence.intervalEdge (L_shv.app (op ⦋0⦌) x) ≫ J₀.hom := by
        dsimp only [J_shv]
        rw [← Category.assoc]
        exact congrArg (· ≫ J₀.hom) (SplitUniverseQuillen.intervalEdge_map L_shv x)
      rw [h1]
      obtain ⟨y', hy'⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
        (BifibrantCategory (Over X)))).symm.surjective (L_shv.app (op ⦋0⦌) x)
      have hJ' := hJ₀ (ForgetEnrichment.to SSet.{u} y')
      change IntervalCorrespondence.intervalEdge
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory (Over X)))).symm y') ≫ J₀.hom = _ at hJ'
      rw [← hy', hJ']
      exact originalRightEdge_isCartesianOnOriginalNerve.{u, u + 1} q hC hD A
        (ForgetEnrichment.to SSet.{u} y')
    let F₁ := AssociatedRelativeOvercategory.sectionsOfFamily hp J_shv.hom J_shv.over hJ_shv_cart
    let F₂ := AssociatedRelativeOvercategory.sectionsOfFamily hp K_shv.hom K_shv.over hK_shv_cart
    have hF12 : F₁ ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 1 =
        F₂ ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 1 := by
      apply AssociatedRelativeOvercategory.fiberHom_ext
      rw [Category.assoc, Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
        AssociatedRelativeOvercategory.sectionEvaluation_fst,
        AssociatedRelativeOvercategory.family_sectionsOfFamily,
        AssociatedRelativeOvercategory.family_sectionsOfFamily, J_shv.atTarget, K_shv.atTarget]
    obtain ⟨Hsec, hH0, hH1, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
      (AssociatedRelativeOvercategory.sectionEvaluation_final_rlp hp) hF12 rfl
    let : (correspondenceFiber M.projection 0).Quasicategory := M.quasicategory_fiber hp 0
    have h0_fib : AreHomotopic ((L_shv ≫ g₀) ≫ M.source)
        ((strictBasisSheavesNerve X).ι ≫ M.source) := by
      have hA : F₁ ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 0 =
          (L_shv ≫ g₀) ≫ M.source := by
        apply AssociatedRelativeOvercategory.fiberHom_ext
        rw [Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
          AssociatedRelativeOvercategory.family_sectionsOfFamily, J_shv.atSource, Category.assoc]
        rfl
      have hB : F₂ ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 0 =
          (strictBasisSheavesNerve X).ι ≫ M.source := by
        apply AssociatedRelativeOvercategory.fiberHom_ext
        rw [Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
          AssociatedRelativeOvercategory.family_sectionsOfFamily, K_shv.atSource, Category.assoc]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        (functionSpaceIsoClass_eq_of_coherentCylinder
          (Hsec ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 0)
          (by rw [← Category.assoc, hH0, hA]) (by rw [← Category.assoc, hH1, hB]))
    obtain ⟨r, hr, _⟩ := (SSet.categoricalEquivalences_iff_exists_inverse M.source).1
      M.sourceEquivalence
    have retract (φ : (strictBasisSheavesNerve X : SSet.{u + 1}) ⟶
        projectivePresheafBifibrantNerve (paracompactOpens X)) :
        AreHomotopic ((φ ≫ M.source) ≫ r) φ := by
      have e := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr).comp_left φ
      rw [Category.assoc]
      exact (Category.comp_id φ) ▸ e
    exact (retract _).symm.trans ((h0_fib.comp_right r).trans (retract _))
  -- Lift `AreHomotopic ((L_shv ≫ R_shv) ≫ ι) (𝟙 _ ≫ ι)` to `AreHomotopic (L_shv ≫ R_shv) (𝟙 _)`.
  have hLR : AreHomotopic (L_shv ≫ R_shv) (𝟙 (strictBasisSheavesNerve X : SSet.{u + 1})) := by
    apply areHomotopic_of_fullSubcategory_ι (strictBasisSheafObjects X)
    change AreHomotopic ((L_shv ≫ R_shv) ≫ (strictBasisSheavesNerve X).ι)
      (𝟙 (strictBasisSheavesNerve X : SSet.{u + 1}) ≫ (strictBasisSheavesNerve X).ι)
    rwa [Category.assoc, hR_shv_ι, Category.id_comp]
  -- (5) Conclude `IsCategoricalEquivalence R_shv` and the comparison homotopy!
  have hCE : SSet.categoricalEquivalences R_shv :=
    (SSet.categoricalEquivalences_iff_exists_inverse R_shv).2
      ⟨L_shv, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hRL,
       (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hLR⟩
  refine ⟨R_shv, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCE, ?_⟩
  have hg₀_assoc : M.IsAssociatedRight g₀ := by
    refine ⟨J₀, fun y ↦ ?_⟩
    obtain ⟨y, rfl⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (BifibrantCategory (Over X)))).symm.surjective y
    rw [hJ₀]
    exact originalRightEdge_isCartesianOnOriginalNerve.{u, u + 1} q hC hD A y
  have hHom := (areHomotopic_derivedRight_comp_strictPresheafNerveComparison X
    (paracompactOpens X) hg₀_assoc).comp_right (paracompactNerveReindex X)
  have hL : (R_shv ≫ strictBasisSheavesComparison X) ≫ (paracompactBasisSheaves X).ι =
      (g₀ ≫ strictPresheafNerveComparison (paracompactOpens X)) ≫ paracompactNerveReindex X := by
    rw [Category.assoc, strictBasisSheavesComparison_ι, ← Category.assoc, hR_shv_ι, Category.assoc]
  have hR : singBasisFunctor X ≫ (paracompactBasisSheaves X).ι =
      singPresheafFunctor X (paracompactOpens X) ≫ paracompactNerveReindex X := singBasisFunctor_ι X
  rw [← hL, ← hR] at hHom
  exact areHomotopic_of_fullSubcategory_ι
    (basisSheafObjects (liftedParacompactOpens X) spaces.{u}) hHom

omit [T2Space X] [ParacompactSpace X] in
/-- If `strictPresheafNerveComparison (paracompactOpens X)` is fully faithful (the whole-ambient
`SSet`-valued case of HTT Prop 4.2.4.4, which the proper-chunk counterexample of Hub #3400 does not
affect), then `strictBasisSheavesComparison X : strictBasisSheavesNerve X ⟶ paracompactBasisSheaves X`
is a categorical equivalence. -/
theorem isCategoricalEquivalence_strictBasisSheavesComparison
    (hRect : SimplicialMap.IsFullyFaithful (strictPresheafNerveComparison (paracompactOpens X))) :
    SimplicialMap.IsCategoricalEquivalence (strictBasisSheavesComparison X) := by
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let := forgetEnrichmentModelCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
  let Ψ := strictPresheafNerveComparison (paracompactOpens X) ≫ paracompactNerveReindex X
  have hIsoReindex : IsIso (paracompactNerveReindex X) := by
    let e := nerveOpLiftIso (liftedParacompactOpensIso X)
    refine ⟨⟨(pre e.inv).app spaces.{u}, ?_, ?_⟩⟩
    · change (pre e.hom).app spaces.{u} ≫ (pre e.inv).app spaces.{u} = 𝟙 _
      rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app]
    · change (pre e.inv).app spaces.{u} ≫ (pre e.hom).app spaces.{u} = 𝟙 _
      rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]
  have hΨ_ce : SimplicialMap.IsCategoricalEquivalence Ψ := by
    have h1 : SimplicialMap.IsCategoricalEquivalence
        (strictPresheafNerveComparison (paracompactOpens X)) :=
      (SimplicialMap.isGeometricEquivalence_iff _).2
        ⟨hRect, essSurj_strictPresheafNerveComparison (paracompactOpens X)⟩
    exact h1.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  have hΨ_ff : SimplicialMap.IsFullyFaithful Ψ :=
    ((SimplicialMap.isGeometricEquivalence_iff Ψ).1 hΨ_ce).1
  -- Full faithfulness of `strictBasisSheavesComparison X`:
  have hFF : SimplicialMap.IsFullyFaithful (strictBasisSheavesComparison X) := by
    have hCompFF : SimplicialMap.IsFullyFaithful
        (strictBasisSheavesComparison X ≫ (paracompactBasisSheaves X).ι) := by
      rw [strictBasisSheavesComparison_ι]
      exact (isFullyFaithful_fullSubcategory_ι (strictBasisSheafObjects X)).comp hΨ_ff
    rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hCompFF ⊢
    have hiFF := (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory _).1
      (isFullyFaithful_fullSubcategory_ι (basisSheafObjects (liftedParacompactOpens X) spaces.{u}))
    intro x y
    let R := coherentRealization
    let v := coherentRealizationObjectsIso
    let Q := toSimplicialGeometricHomotopyCategory
    let : IsIso (Q.map (RightMappingComparison.realizedHomMap R v
        (strictBasisSheavesComparison X ≫ (paracompactBasisSheaves X).ι)
        (x := x) (y := y) rfl rfl)) := hCompFF x y
    let : IsIso (Q.map (RightMappingComparison.realizedHomMap R v (paracompactBasisSheaves X).ι
        (x := (strictBasisSheavesComparison X).app (op ⦋0⦌) x)
        (y := (strictBasisSheavesComparison X).app (op ⦋0⦌) y) rfl rfl)) := hiFF _ _
    have hfac : Q.map (RightMappingComparison.realizedHomMap R v
          (strictBasisSheavesComparison X) (x := x) (y := y) rfl rfl) ≫
        Q.map (RightMappingComparison.realizedHomMap R v (paracompactBasisSheaves X).ι
          (x := (strictBasisSheavesComparison X).app (op ⦋0⦌) x)
          (y := (strictBasisSheavesComparison X).app (op ⦋0⦌) y) rfl rfl) =
        Q.map (RightMappingComparison.realizedHomMap R v
          (strictBasisSheavesComparison X ≫ (paracompactBasisSheaves X).ι)
          (x := x) (y := y) rfl rfl) := by
      rw [← Q.map_comp, RightMappingComparison.realizedHomMap_comp R v
        (f := strictBasisSheavesComparison X) (g := (paracompactBasisSheaves X).ι) rfl
        (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
    have : IsIso (Q.map (RightMappingComparison.realizedHomMap R v
          (strictBasisSheavesComparison X) (x := x) (y := y) rfl rfl) ≫
        Q.map (RightMappingComparison.realizedHomMap R v (paracompactBasisSheaves X).ι
          (x := (strictBasisSheavesComparison X).app (op ⦋0⦌) x)
          (y := (strictBasisSheavesComparison X).app (op ⦋0⦌) y) rfl rfl)) := by
      rw [hfac]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (Q.map (RightMappingComparison.realizedHomMap R v (paracompactBasisSheaves X).ι
        (x := (strictBasisSheavesComparison X).app (op ⦋0⦌) x)
        (y := (strictBasisSheavesComparison X).app (op ⦋0⦌) y) rfl rfl))
  -- Essential surjectivity of `strictBasisSheavesComparison X`:
  have hES : (SSet.mapHomotopyCategory (strictBasisSheavesComparison X)).EssSurj := by
    constructor
    intro y
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      have hΨ_es : (SSet.mapHomotopyCategory Ψ).EssSurj :=
        ((SimplicialMap.isGeometricEquivalence_iff Ψ).1 hΨ_ce).2
      obtain ⟨x, ⟨e⟩⟩ := hΨ_es.mem_essImage (HomotopyCategory.mk y.1)
      induction x using SSet.HomotopyCategory.rec with
      | mk x =>
        obtain ⟨F, hF⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
          (BifibrantCategory ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u})))).symm.surjective x
        have hxMem : x ∈ (strictBasisSheavesNerve X).obj (op ⦋0⦌) := by
          rw [strictBasisSheavesNerve, mem_fullSubcategory_obj_zero]
          have hHom : AreHomotopic
              ((functionSpaceVertexEquiv _ spaces.{u}).symm (Ψ.app (op ⦋0⦌) x))
              ((functionSpaceVertexEquiv _ spaces.{u}).symm y.1) := by
            apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
            change Quotient.mk _ (HomotopyCategory.mk
                (functionSpaceVertexEquiv _ spaces.{u}
                  ((functionSpaceVertexEquiv _ spaces.{u}).symm (Ψ.app (op ⦋0⦌) x)))) =
              Quotient.mk _ (HomotopyCategory.mk
                (functionSpaceVertexEquiv _ spaces.{u}
                  ((functionSpaceVertexEquiv _ spaces.{u}).symm y.1)))
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact Quotient.sound ⟨e⟩
          have hyB : IsBasisSheaf (liftedParacompactOpens X)
              ((functionSpaceVertexEquiv _ spaces.{u}).symm y.1) :=
            (mem_fullSubcategory_obj_zero (basisSheafObjects _ _) y.1).1 y.2
          have hxB := (isBasisSheaf_iff_of_areHomotopic X hHom).2 hyB
          rw [← hF] at hxB ⊢
          have hv := (projectivePresheafBivariateData (paracompactOpens X)).toFunSpaces_vertex
            (ForgetEnrichment.to SSet.{u} F)
          have h1 : (strictPresheafNerveComparison (paracompactOpens X)).app (op ⦋0⦌)
              ((simplicialNerveVertexEquiv _).symm F) =
              functionSpaceVertexEquiv _ spaces.{u}
                (strictKanDiagramNerve
                  ((projectivePresheafBivariateData (paracompactOpens X)).diagramAt
                    (ForgetEnrichment.to SSet.{u} F))
                  ((projectivePresheafBivariateData (paracompactOpens X)).diagramAt_kan
                    (ForgetEnrichment.to SSet.{u} F))) := by
            apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
            rw [Equiv.symm_apply_apply]
            exact hv
          change IsBasisSheaf (liftedParacompactOpens X)
            ((functionSpaceVertexEquiv _ spaces.{u}).symm
              ((paracompactNerveReindex X).app (op ⦋0⦌)
                ((strictPresheafNerveComparison (paracompactOpens X)).app (op ⦋0⦌)
                  ((simplicialNerveVertexEquiv _).symm F)))) at hxB
          rw [h1, paracompactNerveReindex, functionSpaceVertexEquiv_pre,
            Equiv.symm_apply_apply] at hxB
          change IsStrictBasisSheaf X
            (ForgetEnrichment.to SSet.{u} (simplicialNerveVertexEquiv _
              ((simplicialNerveVertexEquiv _).symm F))).val
          rw [Equiv.apply_symm_apply]
          exact (isStrictBasisSheaf_iff_isBasisSheaf X _ _).2 hxB
        obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
          (basisSheafObjects (liftedParacompactOpens X) spaces.{u})).ordinary
        exact ⟨HomotopyCategory.mk ⟨x, hxMem⟩, ⟨ff.preimageIso e⟩⟩
  exact (SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFF, hES⟩

/-- **HTT Corollary 7.1.4.4 (basis-sheaf equivalence)**: under HTT Lemma 7.1.4.2 and full
faithfulness of `strictPresheafNerveComparison` (the whole-ambient `SSet`-valued case of HTT
Proposition 4.2.4.4, unaffected by the proper-chunk counterexample of Hub #3400), the functor
`singBasisFunctor X : N(Top^\circ_{/X}) ⟶ Shv(B)` is an equivalence of `∞`-categories. -/
theorem isCategoricalEquivalence_singBasisFunctor
    (h7142 : RelativeSheafUnitWeakEquivalence X)
    (hRect : SimplicialMap.IsFullyFaithful (strictPresheafNerveComparison (paracompactOpens X))) :
    SimplicialMap.IsCategoricalEquivalence (singBasisFunctor X) := by
  obtain ⟨R_shv, hR_ce, hHom⟩ := exists_derivedRightToStrictBasisSheaves X h7142
  have hComp : SimplicialMap.IsCategoricalEquivalence (R_shv ≫ strictBasisSheavesComparison X) :=
    hR_ce.comp (isCategoricalEquivalence_strictBasisSheavesComparison X hRect)
  -- Categorical equivalences are invariant under `AreHomotopic`!
  obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse _).1
    hComp.categoricalEquivalences
  have h1 : AreHomotopic (singBasisFunctor X ≫ g) (𝟙 _) :=
    (hHom.symm.comp_right g).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg)
  have h2 : AreHomotopic (g ≫ singBasisFunctor X) (𝟙 _) :=
    (hHom.symm.comp_left g).trans ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf)
  exact SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    ((SSet.categoricalEquivalences_iff_exists_inverse _).2
      ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1,
       (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2⟩)

/-- **HTT Corollary 7.1.4.4 (equivalence of `∞`-categories `N(Top^\circ_{/X}) ⟶ Shv(X)`)**:
for a paracompact Hausdorff space `X`, under HTT Lemma 7.1.4.2 and the whole-ambient `SSet`-valued
case of HTT Proposition 4.2.4.4 (full faithfulness of `strictPresheafNerveComparison`, unaffected by
the proper-chunk counterexample of Hub #3400), `singSheafFunctor X : N(Top^\circ_{/X}) ⟶ Shv(ULift X; spaces)` is an equivalence of
`∞`-categories. -/
theorem isCategoricalEquivalence_singSheafFunctor
    (h7142 : RelativeSheafUnitWeakEquivalence X)
    (hRect : SimplicialMap.IsFullyFaithful (strictPresheafNerveComparison (paracompactOpens X))) :
    SimplicialMap.IsCategoricalEquivalence (singSheafFunctor X) :=
  (isCategoricalEquivalence_singBasisFunctor X h7142 hRect).comp
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_paracompactBasisSheafExtension X))

/-- **HTT Corollary 7.1.4.4 (`N(Top^\circ_{/X})` is an `∞`-topos)**:
for a paracompact Hausdorff space `X`, under HTT Lemma 7.1.4.2 and the whole-ambient `SSet`-valued
case of HTT Proposition 4.2.4.4 (as in `isCategoricalEquivalence_singSheafFunctor`), the
`∞`-category `N(Top^\circ_{/X})` is an `∞`-topos. The `∞`-topos `Shv(X)` is supplied by
`isInfinityTopos_sheavesOfSpace` (the space case of HTT Proposition 6.2.2.7). -/
theorem isInfinityTopos_spacesOverBaseBifibrantNerve
    (h7142 : RelativeSheafUnitWeakEquivalence X)
    (hRect : SimplicialMap.IsFullyFaithful (strictPresheafNerveComparison (paracompactOpens X))) :
    IsInfinityTopos.{u, u + 1} (spacesOverBaseBifibrantNerve X (paracompactOpens X)) :=
  (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} X)).of_categoricalEquivalence (isCategoricalEquivalence_singSheafFunctor X h7142 hRect)

end Theorem7143AndCorollary7144

end

end HigherToposTheory
