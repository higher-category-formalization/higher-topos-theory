module

public import HigherToposTheory.Chapter5.AccKappaSubcategory
public import HigherToposTheory.Chapter5.AccessibleLocalization
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
public import HigherToposTheory.Chapter5.IndCanonicalRepresentative
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal

import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter5.AccessibleLocalization
import all HigherToposTheory.Chapter5.PresentableSubcategories
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import HigherToposTheory.Chapter6.LiteralAccessibility
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The presheaf functor `S ↦ 𝒫(S)` as a left adjoint to `Pr^L ↪ \widehat{Cat}_∞`

Completes [HTT Remark 5.5.3.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=486)
(April 9, 2017, printed p. 468) at the full `∞`-categorical level, building on
`PresheafPresentabilityUniversal` (which proves presentability of `𝒫(S)` and the pointwise
equivalence `Fun^L(𝒫(S), D) ≃ Fun(S, D)` of HTT Theorem 5.1.5.6).

Because `𝒫(S)` is presentable for *small* `S ∈ Cat_∞` while presentable `∞`-categories are
*large* (`Pr^L ⊆ \widehat{Cat}_∞`), the inclusion `Pr^L ↪ \widehat{Cat}_∞` does not land in
`Cat_∞`. The precise `∞`-categorical adjunction is captured by the correspondence quasicategory
`presheafAdjunctionTotal.{u}` (`N(presheafAdjunctionSimplicial)`):

* Its objects are the disjoint union of essentially `u`-small `∞`-categories
  (`EssSmallCatObject.{u}`, embedding `essSmallCat.{u} ↪ presheafAdjunctionTotal.{u}`) and
  `u`-presentable `∞`-categories (`PrLObject.{u}`, forming the full subcategory `prLSub.{u}`).
* Morphisms between small `∞`-categories and from a small `∞`-category `C` to a presentable
  `∞`-category `D` are *all* functors in `\widehat{Cat}_∞`; morphisms between presentable
  `∞`-categories are small-colimit-preserving functors (`prLHom D E`); and there are no morphisms
  from `Pr^L` back to `Cat_∞`.

## Main results

* `isReflectiveSubcategory_prLObjProp`: `prLSub.{u}` is a reflective full subcategory of
  `presheafAdjunctionTotal.{u}` via HTT Theorem 5.1.5.6 (`categoricalEquivalences_printedYonedaRestriction_of_isPresentable`)
  and HTT Proposition 5.2.7.8 (`isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism`).
* `presheafReflector` and `isQuasicategoryLeftAdjoint_presheafReflector`: the actual
  `∞`-categorical left adjoint `presheafAdjunctionTotal.{u} ⟶ prLSub.{u}` to `prLSub.{u}.ι`,
  well-defined up to a contractible Kan complex of choices (`isWeaklyContractible_presheafReflectorChoiceSpace`),
  with a genuine adjunction unit `η.IsUnit` (`exists_unit_presheafReflector`).
* `presheafFunctor : ulift(catInfinity.{u}) ⟶ prLSub.{u}` and
  `presheafToPrL : ulift(catInfinity.{u}) ⟶ HigherToposTheory.prL.{u}` (plus the `essSmallCat.{u}`
  versions): the genuine `∞`-functor `S ↦ 𝒫(S)` into `Pr^L` of HTT Definition 5.5.3.1.
* `presheafFunctor_obj_iso_printedPresheaves`, `presheafToPrL_obj_iso_printedPresheaves`,
  `exists_categoricalEquivalence_presheafFunctor_obj_printedPresheaves`: on every small
  `∞`-category `C₀`, `presheafToPrL(C₀)` is equivalent in `Pr^L` (and categorically equivalent)
  to `printedPresheaves C₀.1`.
* `exists_natural_unit_to_largeCatInfinity`: natural unit transformation
  `ulift(catInfinity.{u}) ⊗ Δ[1] ⟶ largeCatInfinity.{u}` from the inclusion of small
  `∞`-categories to `presheafToPrL ≫ prL.ι`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.AccessibleLocalization
open HigherToposTheory.IndCanonicalRepresentative
open HigherToposTheory.PresheafPresentabilityUniversal
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.PresheafLeftAdjoint

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Presentable `∞`-categories and colimit-preserving Hom Kan complexes -/

/-- Objects of `Pr^L`: `u`-presentable quasicategories in `SSet.{u + 1}` (equivalent to
`IsIndAccessible ∧ AdmitsSmallColimits` by `isPresentableQuasicategory_iff_isIndAccessible`). -/
abbrev PrLObject : Type (u + 2) :=
  { D : SmallQuasicategory.{u + 1} // IsPresentableQuasicategory.{u, u + 1} D.1 }

/-- `printedPresheaves C₀` bundled as an object of `Pr^L` (HTT Remark 5.5.3.7, first part). -/
def printedPresheavesPrL (C₀ : SSet.{u}) : PrLObject.{u} :=
  ⟨⟨printedPresheaves C₀, inferInstance⟩, isPresentableQuasicategory_printedPresheaves C₀⟩

/-- Full subcategory of `Fun(D, E)` spanned by `u`-small-colimit-preserving functors. -/
abbrev colimitPreservingHomSubcomplex (D E : SSet.{u + 1}) :
    ((ihom D).obj E).Subcomplex :=
  fullSubcategory ((ihom D).obj E) fun v ↦
    PresheafAmbient.PreservesSmallColimits.{u, u + 1}
      ((functionSpaceVertexEquiv D E).symm (HomotopyCategory.objEquiv v))

private theorem colimitPreservingHomSubcomplex_eq_printed (C₀ : SSet.{u}) (E : SSet.{u + 1}) :
    colimitPreservingHomSubcomplex (printedPresheaves C₀) E =
      PresheafUniversalProperty.colimitPreservingFunctors C₀ E := by
  rfl

private theorem categoricalEquivalences_colimitPreservingHomSubcomplex_yoneda
    (C₀ : SSet.{u}) {E : SSet.{u + 1}} [E.Quasicategory]
    (hE : IsPresentableQuasicategory.{u, u + 1} E) :
    categoricalEquivalences
      ((colimitPreservingHomSubcomplex (printedPresheaves C₀) E).ι ≫
        (MonoidalClosed.pre (printedYonedaEmbedding C₀)).app E) := by
  have h := categoricalEquivalences_printedYonedaRestriction_of_isPresentable C₀ hE
  rw [PresheafUniversalProperty.yonedaRestriction_eq] at h
  exact h

/-- The Hom Kan complex of `Pr^L`: the full subcomplex of `(D.1 ⟶[SSet.{u + 2}] E.1)` whose
vertices are `u`-small-colimit-preserving functors. -/
@[expose]
def prLHom (D E : PrLObject.{u}) : (D.1 ⟶[SSet.{u + 2}] E.1).Subcomplex :=
  fullSubcategory (D.1 ⟶[SSet.{u + 2}] E.1) fun v ↦
    PresheafAmbient.PreservesSmallColimits.{u, u + 1}
      (catInfinity.homVertexEquiv D.1 E.1 (HomotopyCategory.objEquiv v))

@[simp]
theorem mem_prLHom_zero (D E : PrLObject.{u}) (v : (D.1 ⟶[SSet.{u + 2}] E.1) _⦋0⦌) :
    v ∈ (prLHom D E).obj (op ⦋0⦌) ↔
      PresheafAmbient.PreservesSmallColimits.{u, u + 1} (catInfinity.homVertexEquiv D.1 E.1 v) :=
  mem_fullSubcategory_obj_zero _ v

/-- Identification of `prLHom D E` with the lifted equivalence core of
`colimitPreservingHomSubcomplex D.1.1 E.1.1`. -/
def prLHomIso (D E : PrLObject.{u}) :
    (prLHom D E : SSet.{u + 2}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (colimitPreservingHomSubcomplex D.1.1 E.1.1 : SSet.{u + 1}) :
          SSet.{u + 1}) :=
  letI : D.1.1.Quasicategory := D.1.2
  letI : E.1.1.Quasicategory := E.1.2
  letI : ((ihom D.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory D.1.1 E.1.1
  fullSubcategoryCoreIsoOfAmbient
    (fun v ↦ PresheafAmbient.PreservesSmallColimits.{u, u + 1}
      (catInfinity.homVertexEquiv D.1 E.1 (HomotopyCategory.objEquiv v)))
    (fun v ↦ PresheafAmbient.PreservesSmallColimits.{u, u + 1}
      ((functionSpaceVertexEquiv D.1.1 E.1.1).symm (HomotopyCategory.objEquiv v)))
    (catInfinity.homIsoULiftEquivalenceCore D.1 E.1)
    (fun x ↦ by
      change PresheafAmbient.PreservesSmallColimits.{u, u + 1}
          (catInfinity.homVertexEquiv D.1 E.1 x) ↔
        PresheafAmbient.PreservesSmallColimits.{u, u + 1}
          ((functionSpaceVertexEquiv D.1.1 E.1.1).symm
            (((equivalenceCore ((ihom D.1.1).obj E.1.1)).ι.app (op ⦋0⦌)
              ((catInfinity.homIsoULiftEquivalenceCore D.1 E.1).hom.app (op ⦋0⦌) x).down)))
      rw [homIsoULiftEquivalenceCore_app_zero x, Equiv.symm_apply_apply])

@[reassoc]
theorem prLHomIso_hom_comp (D E : PrLObject.{u}) :
    (prLHomIso D E).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap (colimitPreservingHomSubcomplex D.1.1 E.1.1).ι) =
      (prLHom D E).ι ≫ (catInfinity.homIsoULiftEquivalenceCore D.1 E.1).hom := by
  ext d x
  rfl

theorem kanComplex_prLHom (D E : PrLObject.{u}) :
    (prLHom D E : SSet.{u + 2}).KanComplex := by
  let : D.1.1.Quasicategory := D.1.2
  let : E.1.1.Quasicategory := E.1.2
  let : ((ihom D.1.1).obj E.1.1).Quasicategory := functorSimplicialSet_quasicategory D.1.1 E.1.1
  let : (colimitPreservingHomSubcomplex D.1.1 E.1.1 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hKan :
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (colimitPreservingHomSubcomplex D.1.1 E.1.1 : SSet.{u + 1}) :
          SSet.{u + 1})).KanComplex :=
    (kanComplex_ulift_iff _).2 (kanComplex_equivalenceCore _)
  exact kanComplex_of_iso (prLHomIso D E)

private theorem range_eId_le_prLHom (D : PrLObject.{u}) :
    Subcomplex.range (eId SSet.{u + 2} D.1) ≤ prLHom D D := by
  apply range_le_fullSubcategory_of_vertices
  intro _
  have hId : (eId SSet.{u + 2} D.1).app (op ⦋0⦌) PUnit.unit =
      (catInfinity.homVertexEquiv D.1 D.1).symm (𝟙 D.1.1) := by
    rw [← catInfinity.homPointEquiv_id D.1]
    rfl
  change PresheafAmbient.PreservesSmallColimits.{u, u + 1}
    (catInfinity.homVertexEquiv D.1 D.1
      ((eId SSet.{u + 2} D.1).app (op ⦋0⦌) PUnit.unit))
  rw [hId, Equiv.apply_symm_apply]
  intro K _ q hq
  rwa [Category.comp_id]

private theorem range_eComp_le_prLHom (C D E : PrLObject.{u}) :
    Subcomplex.range (((prLHom C D).ι ⊗ₘ (prLHom D E).ι) ≫
      eComp SSet.{u + 2} C.1 D.1 E.1) ≤ prLHom C E := by
  apply range_le_fullSubcategory_of_vertices
  rintro ⟨v, w⟩
  have hvw : (eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val) =
      (catInfinity.homVertexEquiv C.1 E.1).symm
        (catInfinity.homVertexEquiv C.1 D.1 v.val ≫ catInfinity.homVertexEquiv D.1 E.1 w.val) := by
    conv_lhs =>
      rw [← Equiv.symm_apply_apply (catInfinity.homVertexEquiv C.1 D.1) v.val,
        ← Equiv.symm_apply_apply (catInfinity.homVertexEquiv D.1 E.1) w.val]
    exact catInfinity.homVertexEquiv_symm_comp _ _
  change PresheafAmbient.PreservesSmallColimits.{u, u + 1}
    (catInfinity.homVertexEquiv C.1 E.1
      ((eComp SSet.{u + 2} C.1 D.1 E.1).app (op ⦋0⦌) (v.val, w.val)))
  rw [hvw, Equiv.apply_symm_apply]
  exact preservesSmallColimits_comp ((mem_prLHom_zero C D v.val).1 v.property)
    ((mem_prLHom_zero D E w.val).1 w.property)

/-! ### Section 2: The presheaf adjunction correspondence `presheafAdjunctionTotal` -/

/-- Objects of the presheaf adjunction correspondence: essentially `u`-small `∞`-categories on
the left (`Sum.inl`) and `u`-presentable `∞`-categories on the right (`Sum.inr`). -/
abbrev PresheafAdjunctionObj : Type (u + 2) :=
  Sum EssSmallCatObject.{u} PrLObject.{u}

/-- Underlying large quasicategory of an object of `PresheafAdjunctionObj`. -/
@[expose]
def PresheafAdjunctionObj.cat (x : PresheafAdjunctionObj.{u}) : SmallQuasicategory.{u + 1} :=
  Sum.elim (fun C ↦ C.1) (fun D ↦ D.1) x

/-- Hom subcomplexes of `presheafAdjunctionSimplicial` inside `catInfinitySimplicial.{u + 1}`:
all functors `Cat_∞ ⟶ Cat_∞` and `Cat_∞ ⟶ Pr^L`, colimit-preserving functors `Pr^L ⟶ Pr^L`,
and empty homs `Pr^L ⟶ Cat_∞`. -/
@[expose]
def presheafAdjunctionHom (x y : PresheafAdjunctionObj.{u}) :
    (x.cat ⟶[SSet.{u + 2}] y.cat).Subcomplex :=
  match x, y with
  | Sum.inl _, Sum.inl _ => ⊤
  | Sum.inl _, Sum.inr _ => ⊤
  | Sum.inr D, Sum.inr E => prLHom D E
  | Sum.inr _, Sum.inl _ => ⊥

private theorem kanComplex_bot_subcomplex (X : SSet.{u + 2}) :
    ((⊥ : X.Subcomplex) : SSet.{u + 2}).KanComplex := by
  refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
  obtain ⟨k, hk⟩ := exists_ne i
  let v : (Δ[0] : SSet.{u + 2}) ⟶ (Λ[n + 1, i] : SSet.{u + 2}) :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ≫ SSet.horn.ι i k hk
  exact (SSet.yonedaEquiv (v ≫ f)).property.elim

private theorem kanComplex_top_subcomplex (X : SSet.{u + 2}) [X.KanComplex] :
    ((⊤ : X.Subcomplex) : SSet.{u + 2}).KanComplex :=
  kanComplex_of_iso (Subcomplex.topIso X)

theorem kanComplex_presheafAdjunctionHom (x y : PresheafAdjunctionObj.{u}) :
    (presheafAdjunctionHom x y : SSet.{u + 2}).KanComplex := by
  cases x with
  | inl C =>
    cases y with
    | inl C' =>
      let : (C.1 ⟶[SSet.{u + 2}] C'.1).KanComplex := catInfinity.kanComplex_hom C.1 C'.1
      exact kanComplex_top_subcomplex _
    | inr D =>
      let : (C.1 ⟶[SSet.{u + 2}] D.1).KanComplex := catInfinity.kanComplex_hom C.1 D.1
      exact kanComplex_top_subcomplex _
  | inr D =>
    cases y with
    | inl C => exact kanComplex_bot_subcomplex _
    | inr E => exact kanComplex_prLHom D E

private theorem range_eId_le_presheafAdjunctionHom (x : PresheafAdjunctionObj.{u}) :
    Subcomplex.range (eId SSet.{u + 2} x.cat) ≤ presheafAdjunctionHom x x := by
  cases x with
  | inl C => exact le_top
  | inr D => exact range_eId_le_prLHom D

private theorem range_eComp_le_presheafAdjunctionHom (x y z : PresheafAdjunctionObj.{u}) :
    Subcomplex.range (((presheafAdjunctionHom x y).ι ⊗ₘ (presheafAdjunctionHom y z).ι) ≫
      eComp SSet.{u + 2} x.cat y.cat z.cat) ≤ presheafAdjunctionHom x z := by
  cases x with
  | inl C =>
    cases z with
    | inl C' => exact le_top
    | inr D => exact le_top
  | inr D =>
    cases y with
    | inl C =>
      intro n s hs
      obtain ⟨⟨a, _⟩, _⟩ := hs
      exact False.elim a.property
    | inr E =>
      cases z with
      | inl C =>
        intro n s hs
        obtain ⟨⟨_, b⟩, _⟩ := hs
        exact False.elim b.property
      | inr F =>
        exact range_eComp_le_prLHom D E F

/-- `SSet.{u + 2}`-enrichment on `PresheafAdjunctionObj.{u}`. -/
@[instance_reducible]
def presheafAdjunctionEnrichedCategory :
    EnrichedCategory SSet.{u + 2} PresheafAdjunctionObj.{u} where
  Hom x y := (presheafAdjunctionHom x y : SSet.{u + 2})
  id x := Subcomplex.lift (eId SSet.{u + 2} x.cat) (range_eId_le_presheafAdjunctionHom x)
  comp x y z := Subcomplex.lift
    (((presheafAdjunctionHom x y).ι ⊗ₘ (presheafAdjunctionHom y z).ι) ≫
      eComp SSet.{u + 2} x.cat y.cat z.cat)
    (range_eComp_le_presheafAdjunctionHom x y z)
  id_comp x y := (cancel_mono (presheafAdjunctionHom x y).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : (Subcomplex.lift (eId SSet.{u + 2} x.cat) (range_eId_le_presheafAdjunctionHom x) ▷
          (presheafAdjunctionHom x y : SSet.{u + 2})) ≫
        ((presheafAdjunctionHom x x).ι ⊗ₘ (presheafAdjunctionHom x y).ι) =
        eId SSet.{u + 2} x.cat ⊗ₘ (presheafAdjunctionHom x y).ι := by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
        ← MonoidalCategory.comp_whiskerRight, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def]
    rw [← Category.assoc _ ((presheafAdjunctionHom x x).ι ⊗ₘ _), hW]
    have h1 := e_id_comp SSet.{u + 2} x.cat y.cat
    calc (λ_ (presheafAdjunctionHom x y : SSet.{u + 2})).inv ≫
          (eId SSet.{u + 2} x.cat ⊗ₘ (presheafAdjunctionHom x y).ι) ≫
          eComp SSet.{u + 2} x.cat x.cat y.cat
        = (presheafAdjunctionHom x y).ι ≫ (λ_ (x.cat ⟶[SSet.{u + 2}] y.cat)).inv ≫
            (eId SSet.{u + 2} x.cat ▷ (x.cat ⟶[SSet.{u + 2}] y.cat)) ≫
            eComp SSet.{u + 2} x.cat x.cat y.cat := by
          rw [MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (presheafAdjunctionHom x y).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (presheafAdjunctionHom x y).ι := (Category.id_comp _).symm)
  comp_id x y := (cancel_mono (presheafAdjunctionHom x y).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have hW : ((presheafAdjunctionHom x y : SSet.{u + 2}) ◁
          Subcomplex.lift (eId SSet.{u + 2} y.cat) (range_eId_le_presheafAdjunctionHom y)) ≫
        ((presheafAdjunctionHom x y).ι ⊗ₘ (presheafAdjunctionHom y y).ι) =
        (presheafAdjunctionHom x y).ι ⊗ₘ eId SSet.{u + 2} y.cat := by
      rw [MonoidalCategory.tensorHom_def', ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Subcomplex.lift_ι, MonoidalCategory.tensorHom_def']
    rw [← Category.assoc _ ((presheafAdjunctionHom x y).ι ⊗ₘ _), hW]
    have h1 := e_comp_id SSet.{u + 2} x.cat y.cat
    calc (ρ_ (presheafAdjunctionHom x y : SSet.{u + 2})).inv ≫
          ((presheafAdjunctionHom x y).ι ⊗ₘ eId SSet.{u + 2} y.cat) ≫
          eComp SSet.{u + 2} x.cat y.cat y.cat
        = (presheafAdjunctionHom x y).ι ≫ (ρ_ (x.cat ⟶[SSet.{u + 2}] y.cat)).inv ≫
            ((x.cat ⟶[SSet.{u + 2}] y.cat) ◁ eId SSet.{u + 2} y.cat) ≫
            eComp SSet.{u + 2} x.cat y.cat y.cat := by
          rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← Category.assoc,
            ← MonoidalCategory.rightUnitor_inv_naturality, Category.assoc, Category.assoc]
      _ = (presheafAdjunctionHom x y).ι := by rw [h1, Category.comp_id]
      _ = 𝟙 _ ≫ (presheafAdjunctionHom x y).ι := (Category.id_comp _).symm)
  assoc a b c d := (cancel_mono (presheafAdjunctionHom a d).ι).1 (by
    simp only [Category.assoc, Subcomplex.lift_ι]
    have h1 := e_assoc SSet.{u + 2} a.cat b.cat c.cat d.cat
    have hL : ((presheafAdjunctionHom a b).ι ⊗ₘ (presheafAdjunctionHom b c).ι ⊗ₘ
          (presheafAdjunctionHom c d).ι) ≫
        ((a.cat ⟶[SSet.{u + 2}] b.cat) ◁ eComp SSet.{u + 2} b.cat c.cat d.cat) =
        ((presheafAdjunctionHom a b).ι ⊗ₘ
          ((presheafAdjunctionHom b c).ι ⊗ₘ (presheafAdjunctionHom c d).ι) ≫
            eComp SSet.{u + 2} b.cat c.cat d.cat) := by
      rw [← Category.comp_id (presheafAdjunctionHom a b).ι,
        ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def]
    have hR : (((presheafAdjunctionHom a b).ι ⊗ₘ (presheafAdjunctionHom b c).ι) ⊗ₘ
          (presheafAdjunctionHom c d).ι) ≫
        (eComp SSet.{u + 2} a.cat b.cat c.cat ▷ (c.cat ⟶[SSet.{u + 2}] d.cat)) =
        ((((presheafAdjunctionHom a b).ι ⊗ₘ (presheafAdjunctionHom b c).ι) ≫
            eComp SSet.{u + 2} a.cat b.cat c.cat) ⊗ₘ
          (presheafAdjunctionHom c d).ι) := by
      rw [← Category.comp_id (presheafAdjunctionHom c d).ι,
        ← MonoidalCategory.tensorHom_comp_tensorHom]
      simp [MonoidalCategory.tensorHom_def']
    have hWL : ((presheafAdjunctionHom a b : SSet.{u + 2}) ◁
          Subcomplex.lift (((presheafAdjunctionHom b c).ι ⊗ₘ (presheafAdjunctionHom c d).ι) ≫
            eComp SSet.{u + 2} b.cat c.cat d.cat)
            (range_eComp_le_presheafAdjunctionHom b c d)) ≫
          ((presheafAdjunctionHom a b).ι ⊗ₘ (presheafAdjunctionHom b d).ι) =
        (presheafAdjunctionHom a b).ι ⊗ₘ
          (((presheafAdjunctionHom b c).ι ⊗ₘ (presheafAdjunctionHom c d).ι) ≫
            eComp SSet.{u + 2} b.cat c.cat d.cat) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    have hWR : (Subcomplex.lift (((presheafAdjunctionHom a b).ι ⊗ₘ
            (presheafAdjunctionHom b c).ι) ≫ eComp SSet.{u + 2} a.cat b.cat c.cat)
            (range_eComp_le_presheafAdjunctionHom a b c) ▷
          (presheafAdjunctionHom c d : SSet.{u + 2})) ≫
          ((presheafAdjunctionHom a c).ι ⊗ₘ (presheafAdjunctionHom c d).ι) =
        (((presheafAdjunctionHom a b).ι ⊗ₘ (presheafAdjunctionHom b c).ι) ≫
            eComp SSet.{u + 2} a.cat b.cat c.cat) ⊗ₘ
          (presheafAdjunctionHom c d).ι := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [Subcomplex.lift_ι]
    rw [← Category.assoc _ ((presheafAdjunctionHom a b).ι ⊗ₘ _), hWL, ← hL,
      ← Category.assoc _ ((presheafAdjunctionHom a c).ι ⊗ₘ _), hWR, ← hR,
      ← Category.assoc (α_ _ _ _).inv, ← Category.assoc (α_ _ _ _).inv,
      ← MonoidalCategory.associator_inv_naturality, Category.assoc, Category.assoc, h1,
      ← Category.assoc])

/-- Locally Kan simplicial category underlying the presheaf adjunction correspondence. -/
@[expose]
def presheafAdjunctionSimplicial : SmallSimplicialCategory.{u + 2} :=
  letI := presheafAdjunctionEnrichedCategory.{u}
  EnrichedCat.of SSet.{u + 2} PresheafAdjunctionObj.{u}

/-- Underlying ordinary category of `presheafAdjunctionSimplicial`. -/
abbrev PresheafAdjunctionCat : Type (u + 2) :=
  letI := presheafAdjunctionEnrichedCategory.{u}
  ForgetEnrichment SSet.{u + 2} PresheafAdjunctionObj.{u}

/-- The presheaf adjunction correspondence `∞`-category (coherent nerve of
`presheafAdjunctionSimplicial`). -/
abbrev presheafAdjunctionTotal : SSet.{u + 2} :=
  simplicialNerveFunctor.obj presheafAdjunctionSimplicial.{u}

theorem presheafAdjunctionTotal_quasicategory : presheafAdjunctionTotal.{u}.Quasicategory := by
  let := presheafAdjunctionEnrichedCategory.{u}
  exact @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 2} PresheafAdjunctionObj.{u})
    _ _ (fun x y ↦ kanComplex_presheafAdjunctionHom x y)

/-- Enriched inclusion of `essSmallCatSimplicial.{u}` into `presheafAdjunctionSimplicial.{u}`
on the `Sum.inl` summand. -/
def essSmallToAdjunctionSimplicial :
    essSmallCatSimplicial.{u} ⟶ presheafAdjunctionSimplicial.{u} :=
  letI := essSmallCatEnrichedCategory.{u}
  letI := presheafAdjunctionEnrichedCategory.{u}
  { obj := fun C ↦ Sum.inl C
    map := fun C C' ↦ (Subcomplex.topIso (C.1 ⟶[SSet.{u + 2}] C'.1)).inv
    map_id := fun C ↦ (cancel_mono (presheafAdjunctionHom (Sum.inl C) (Sum.inl C)).ι).1 (by
      simp only [Category.assoc]
      rfl)
    map_comp := fun C D E ↦ (cancel_mono (presheafAdjunctionHom (Sum.inl C) (Sum.inl E)).ι).1 (by
      simp only [Category.assoc]
      rfl) }

/-- Coherent nerve inclusion `essSmallCat.{u} ⟶ presheafAdjunctionTotal.{u}`. -/
def essSmallToAdjunction : essSmallCat.{u} ⟶ presheafAdjunctionTotal.{u} :=
  simplicialNerveFunctor.map essSmallToAdjunctionSimplicial.{u}

/-- Enriched forgetful functor `presheafAdjunctionSimplicial.{u} ⟶ catInfinitySimplicial.{u + 1}`. -/
def presheafAdjunctionToLargeCatSimplicial :
    presheafAdjunctionSimplicial.{u} ⟶ catInfinitySimplicial.{u + 1} :=
  letI := presheafAdjunctionEnrichedCategory.{u}
  { obj := PresheafAdjunctionObj.cat
    map := fun x y ↦ (presheafAdjunctionHom x y).ι
    map_id := fun _ ↦ rfl
    map_comp := fun _ _ _ ↦ rfl }

/-- Coherent nerve functor `presheafAdjunctionTotal.{u} ⟶ largeCatInfinity.{u}`. -/
def presheafAdjunctionToLargeCat :
    presheafAdjunctionTotal.{u} ⟶ largeCatInfinity.{u} :=
  simplicialNerveFunctor.map presheafAdjunctionToLargeCatSimplicial.{u}

@[simp]
theorem essSmallToAdjunction_vertex (C : EssSmallCatObject.{u}) :
    coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}
        (essSmallToAdjunction.{u}.app (op ⦋0⦌)
          ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C)) =
      Sum.inl C := by
  let := essSmallCatEnrichedCategory.{u}
  let := presheafAdjunctionEnrichedCategory.{u}
  exact (coherentNerveVertexEquiv_naturality essSmallToAdjunctionSimplicial.{u} _).trans
    (congrArg Sum.inl (Equiv.apply_symm_apply _ C))

@[simp]
theorem presheafAdjunctionToLargeCat_vertex (v : presheafAdjunctionTotal.{u} _⦋0⦌) :
    catInfinity.vertexEquiv (presheafAdjunctionToLargeCat.{u}.app (op ⦋0⦌) v) =
      (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} v).cat := by
  let := presheafAdjunctionEnrichedCategory.{u}
  exact coherentNerveVertexEquiv_naturality presheafAdjunctionToLargeCatSimplicial.{u} v

/-! ### Section 3: The full subcategory `prLSub ⊆ presheafAdjunctionTotal` and its map to `Pr^L` -/

private theorem coherentNerveVertexEquiv_presheafAdjunction_eq
    (x : presheafAdjunctionTotal.{u} _⦋0⦌) :
    letI := presheafAdjunctionEnrichedCategory.{u}
    coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} x =
      (simplicialNerveVertexEquiv PresheafAdjunctionCat.{u} x : PresheafAdjunctionObj.{u}) :=
  coherentNerveVertexEquiv_eval x

private theorem simplicialNerveVertexEquiv_symm_presheafAdjunction_eq
    (x : PresheafAdjunctionObj.{u}) :
    letI := presheafAdjunctionEnrichedCategory.{u}
    (simplicialNerveVertexEquiv PresheafAdjunctionCat.{u}).symm
        (ForgetEnrichment.of SSet.{u + 2} x) =
      (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm x := by
  let := presheafAdjunctionEnrichedCategory.{u}
  apply (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_presheafAdjunction_eq]
  exact Equiv.apply_symm_apply (simplicialNerveVertexEquiv PresheafAdjunctionCat.{u}) _

/-- Object property picking out the presentable (`Sum.inr`) vertices of
`presheafAdjunctionTotal.{u}`. -/
def prLObjProp : ObjectProperty presheafAdjunctionTotal.{u}.HomotopyCategory :=
  fun v ↦ (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}
    (HomotopyCategory.objEquiv v)).isRight

/-- The full subcategory of `presheafAdjunctionTotal.{u}` spanned by the presentable objects. -/
abbrev prLSub : presheafAdjunctionTotal.{u}.Subcomplex :=
  fullSubcategory presheafAdjunctionTotal.{u} prLObjProp.{u}

theorem prLSub_quasicategory : (prLSub.{u} : SSet.{u + 2}).Quasicategory := by
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  exact fullSubcategory_quasicategory _

/-- Vertex of `prLSub.{u}` corresponding to a presentable object `D : PrLObject.{u}`. -/
def prLSubVertex (D : PrLObject.{u}) : (prLSub.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨(coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm (Sum.inr D),
    (mem_fullSubcategory_obj_zero _ _).2 (by
      change (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}
        ((coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm (Sum.inr D))).isRight
      rw [Equiv.apply_symm_apply]
      rfl)⟩

private theorem range_prLSubToLargeCat_le_prL :
    Subcomplex.range (prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u}) ≤
      HigherToposTheory.prL.{u} := by
  let := presheafAdjunctionEnrichedCategory.{u}
  intro n σ hσ
  obtain ⟨τ, rfl⟩ := hσ
  refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · let v : (prLSub.{u} : SSet.{u + 2}) _⦋0⦌ := (prLSub.{u} : SSet.{u + 2}).map i.op τ
    have hvEq : stdSimplex.map i ≫
        SSet.yonedaEquiv.symm ((prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u}).app n τ) =
        SSet.yonedaEquiv.symm (presheafAdjunctionToLargeCat.{u}.app (op ⦋0⦌) v.val) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact (ConcreteCategory.congr_hom
        ((prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u}).naturality i.op) τ).symm
    change IsPresentableQuasicategory.{u, u + 1}
      (catInfinityVertex (stdSimplex.map i ≫
        SSet.yonedaEquiv.symm ((prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u}).app n τ))).1
    rw [hvEq]
    have hVtx : catInfinityVertex
        (SSet.yonedaEquiv.symm (presheafAdjunctionToLargeCat.{u}.app (op ⦋0⦌) v.val)) =
        (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} v.val).cat := by
      dsimp only [catInfinityVertex]
      rw [Equiv.apply_symm_apply]
      exact presheafAdjunctionToLargeCat_vertex v.val
    rw [hVtx]
    have hvR : (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} v.val).isRight :=
      (mem_fullSubcategory_obj_zero _ v.val).1 v.property
    cases hEq : coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} v.val with
    | inl C =>
      rw [hEq] at hvR
      cases hvR
    | inr D =>
      exact D.2
  · let eSub : (prLSub.{u} : SSet.{u + 2}) _⦋1⦌ := (prLSub.{u} : SSet.{u + 2}).map θ.op τ
    have heEq : stdSimplex.map θ ≫
        SSet.yonedaEquiv.symm ((prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u}).app n τ) =
        SSet.yonedaEquiv.symm (presheafAdjunctionToLargeCat.{u}.app (op ⦋1⦌) eSub.val) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact (ConcreteCategory.congr_hom
        ((prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u}).naturality θ.op) τ).symm
    change PresheafAmbient.PreservesSmallColimits.{u, u + 1}
      (catInfinityEdgeFunctor (stdSimplex.map θ ≫
        SSet.yonedaEquiv.symm ((prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u}).app n τ)))
    rw [heEq]
    let eSrc : presheafAdjunctionTotal.{u} _⦋0⦌ := presheafAdjunctionTotal.{u}.δ 1 eSub.val
    let eTgt : presheafAdjunctionTotal.{u} _⦋0⦌ := presheafAdjunctionTotal.{u}.δ 0 eSub.val
    let a : PresheafAdjunctionObj.{u} :=
      coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} eSrc
    let b : PresheafAdjunctionObj.{u} :=
      coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} eTgt
    have haR : a.isRight :=
      (mem_fullSubcategory_obj_zero _ eSrc).1
        ((prLSub.{u}).map (SimplexCategory.δ (1 : Fin 2)).op eSub.property)
    have hbR : b.isRight :=
      (mem_fullSubcategory_obj_zero _ eTgt).1
        ((prLSub.{u}).map (SimplexCategory.δ (0 : Fin 2)).op eSub.property)
    let eCoh : CoherentNerveEdge (C := presheafAdjunctionSimplicial.{u}) a b :=
      ⟨SSet.yonedaEquiv.symm eSub.val,
        by
          have h1 : stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
              SSet.yonedaEquiv.symm eSub.val = SSet.yonedaEquiv.symm eSrc := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
            rfl
          rw [h1, Equiv.apply_symm_apply],
        by
          have h0 : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
              SSet.yonedaEquiv.symm eSub.val = SSet.yonedaEquiv.symm eTgt := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
            rfl
          rw [h0, Equiv.apply_symm_apply]⟩
    let vAdj : (presheafAdjunctionHom a b : SSet.{u + 2}) _⦋0⦌ :=
      coherentNerveEdgeEquiv (C := presheafAdjunctionSimplicial.{u}) a b eCoh
    let eCohLarge : CoherentNerveEdge (C := catInfinitySimplicial.{u + 1}) a.cat b.cat :=
      eCoh.map presheafAdjunctionToLargeCatSimplicial.{u}
    have hNat : coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u + 1}) a.cat b.cat eCohLarge =
        (presheafAdjunctionToLargeCatSimplicial.{u}.map a b).app (op ⦋0⦌) vAdj :=
      coherentNerveEdgeEquiv_naturality presheafAdjunctionToLargeCatSimplicial.{u} eCoh
    have hMapApp : (presheafAdjunctionToLargeCatSimplicial.{u}.map a b).app (op ⦋0⦌) vAdj =
        vAdj.val := rfl
    have hEdgeEq : SSet.yonedaEquiv.symm (presheafAdjunctionToLargeCat.{u}.app (op ⦋1⦌) eSub.val) =
        ((catInfinity.edgeEquiv a.cat b.cat).symm
          (catInfinity.homVertexEquiv a.cat b.cat vAdj.val)).val := by
      have hL : SSet.yonedaEquiv.symm (presheafAdjunctionToLargeCat.{u}.app (op ⦋1⦌) eSub.val) =
          eCohLarge.val := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        change presheafAdjunctionToLargeCat.{u}.app (op ⦋1⦌) eSub.val =
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm eSub.val ≫ presheafAdjunctionToLargeCat.{u})
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hL]
      have hCohEq : eCohLarge =
          (catInfinity.edgeEquiv a.cat b.cat).symm
            (catInfinity.homVertexEquiv a.cat b.cat vAdj.val) := by
        apply (coherentNerveEdgeEquiv (C := catInfinitySimplicial.{u + 1}) a.cat b.cat).injective
        rw [hNat, hMapApp]
        dsimp only [catInfinity.edgeEquiv]
        simp only [Equiv.symm_trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      exact congrArg Subtype.val hCohEq
    rw [preservesSmallColimits_catInfinityEdgeFunctor_of_eq.{u, u + 1} hEdgeEq]
    obtain ⟨_, _, hF⟩ := catInfinityEdgeFunctor_eq_of_edgeEquiv
      (e := ((catInfinity.edgeEquiv a.cat b.cat).symm
        (catInfinity.homVertexEquiv a.cat b.cat vAdj.val)).val) rfl
    rw [hF, preservesSmallColimits_conj_eqToHom]
    have hPres : ∀ (x y : PresheafAdjunctionObj.{u}) (_ : x.isRight) (_ : y.isRight)
        (v : (presheafAdjunctionHom x y : SSet.{u + 2}) _⦋0⦌)
        {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ x.cat.1),
        IsColimitDiagram q →
          IsColimitDiagram (q ≫ catInfinity.homVertexEquiv x.cat y.cat v.val) := by
      rintro (_ | D) (_ | E) hx hy v K _ q hq
      · cases hx
      · cases hx
      · cases hy
      · exact (mem_prLHom_zero D E v.val).1 v.property q hq
    exact fun {K} _ q hq ↦ hPres a b haR hbR vAdj q hq

/-- Canonical inclusion of `prLSub.{u}` into the Book subcategory `HigherToposTheory.prL.{u}`
of HTT Definition 5.5.3.1. -/
def prLSubToPrL : (prLSub.{u} : SSet.{u + 2}) ⟶ (HigherToposTheory.prL.{u} : SSet.{u + 2}) :=
  Subcomplex.lift (prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u}) range_prLSubToLargeCat_le_prL.{u}

@[reassoc (attr := simp)]
theorem prLSubToPrL_ι :
    prLSubToPrL.{u} ≫ HigherToposTheory.prL.{u}.ι =
      prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u} :=
  Subcomplex.lift_ι _ _

/-! ### Section 4: Reflectivity of `prLSub ⊆ presheafAdjunctionTotal` via Theorem 5.1.5.6 -/

private theorem eHomWhiskerRight_presheafAdjunction_eq
    {C : EssSmallCatObject.{u}} {D : PrLObject.{u}} (f₀ : C.1.1 ⟶ D.1.1) (E : PrLObject.{u}) :
    letI := presheafAdjunctionEnrichedCategory.{u}
    letI : C.1.1.Quasicategory := C.1.2
    letI : D.1.1.Quasicategory := D.1.2
    letI : E.1.1.Quasicategory := E.1.2
    let fHom : (ForgetEnrichment.of SSet.{u + 2} (Sum.inl C) : PresheafAdjunctionCat.{u}) ⟶
        ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :=
      (eHomEquiv SSet.{u + 2}).symm
        (catInfinity.homPointEquiv C.1 D.1 f₀ ≫ (Subcomplex.topIso _).inv)
    eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) =
      (prLHomIso D E).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (equivalenceCoreMap ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
            (MonoidalClosed.pre f₀).app E.1.1)) ≫
        (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv ≫
        (Subcomplex.topIso (C.1 ⟶[SSet.{u + 2}] E.1)).inv := by
  let := presheafAdjunctionEnrichedCategory.{u}
  let : C.1.1.Quasicategory := C.1.2
  let : D.1.1.Quasicategory := D.1.2
  let : E.1.1.Quasicategory := E.1.2
  intro fHom
  apply (cancel_mono ((presheafAdjunctionHom (Sum.inl C) (Sum.inr E)).ι ≫
    catInfinity.homInclusion C.1 E.1)).1
  have hSubTop : (Subcomplex.topIso (C.1 ⟶[SSet.{u + 2}] E.1)).inv ≫
      (presheafAdjunctionHom (Sum.inl C) (Sum.inr E)).ι = 𝟙 _ :=
    (Subcomplex.topIso _).inv_hom_id
  have hLHS : eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) ≫
      (presheafAdjunctionHom (Sum.inl C) (Sum.inr E)).ι ≫ catInfinity.homInclusion C.1 E.1 =
      (prLHom D E).ι ≫ catInfinity.homInclusion D.1 E.1 ≫
        (MonoidalClosed.pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj E.1.1) := by
    have hCompLift : eComp SSet.{u + 2}
          (ForgetEnrichment.of SSet.{u + 2} (Sum.inl C) : PresheafAdjunctionCat.{u})
          (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D))
          (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) ≫
        (presheafAdjunctionHom (Sum.inl C) (Sum.inr E)).ι =
        ((presheafAdjunctionHom (Sum.inl C) (Sum.inr D)).ι ⊗ₘ (prLHom D E).ι) ≫
          eComp SSet.{u + 2} C.1 D.1 E.1 :=
      Subcomplex.lift_ι _ (range_eComp_le_presheafAdjunctionHom (Sum.inl C) (Sum.inr D) (Sum.inr E))
    dsimp only [eHomWhiskerRight]
    rw [Category.assoc, Category.assoc, ← Category.assoc (eComp _ _ _ _), hCompLift,
      Category.assoc, catInfinity.eComp_homInclusion]
    have hf : eHomEquiv SSet.{u + 2} fHom ≫
        (presheafAdjunctionHom (Sum.inl C) (Sum.inr D)).ι ≫
        catInfinity.homInclusion C.1 D.1 =
        curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀) := by
      have hTopD : (Subcomplex.topIso (C.1 ⟶[SSet.{u + 2}] D.1)).inv ≫
          (presheafAdjunctionHom (Sum.inl C) (Sum.inr D)).ι = 𝟙 _ :=
        (Subcomplex.topIso _).inv_hom_id
      dsimp only [fHom]
      rw [Equiv.apply_symm_apply, Category.assoc, ← Category.assoc (Subcomplex.topIso _).inv,
        hTopD, Category.id_comp]
      exact catInfinity.homPointEquiv_homInclusion f₀
    have hW : ((eHomEquiv SSet.{u + 2} fHom ▷ (prLHom D E : SSet.{u + 2})) ≫
        ((presheafAdjunctionHom (Sum.inl C) (Sum.inr D)).ι ⊗ₘ (prLHom D E).ι) ≫
        (catInfinity.homInclusion C.1 D.1 ⊗ₘ catInfinity.homInclusion D.1 E.1)) =
        curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀) ⊗ₘ
          ((prLHom D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨p, q⟩
      exact Prod.ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app hf d) p)
        rfl
    change (λ_ (prLHom D E : SSet.{u + 2})).inv ≫
        (eHomEquiv SSet.{u + 2} fHom ▷ (prLHom D E : SSet.{u + 2})) ≫
        ((presheafAdjunctionHom (Sum.inl C) (Sum.inr D)).ι ⊗ₘ (prLHom D E).ι) ≫
        (catInfinity.homInclusion C.1 D.1 ⊗ₘ catInfinity.homInclusion D.1 E.1) ≫
        MonoidalClosed.comp (catInfinity.lift C.1) (catInfinity.lift D.1) (catInfinity.lift E.1) = _
    rw [← Category.assoc ((presheafAdjunctionHom (Sum.inl C) (Sum.inr D)).ι ⊗ₘ _),
      ← Category.assoc (eHomEquiv SSet.{u + 2} fHom ▷ _), hW]
    apply MonoidalClosed.uncurry_injective
    rw [← Category.assoc (prLHom D E).ι,
      MonoidalClosed.uncurry_natural_left ((prLHom D E).ι ≫ catInfinity.homInclusion D.1 E.1),
      MonoidalClosed.uncurry_pre,
      MonoidalCategory.whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_natural_left, uncurry_tensorHom_comp]
    have hCur : uncurry (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)) =
        (ρ_ _).hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f₀ := by
      unfold curry'
      rw [MonoidalClosed.uncurry_curry]
    have hTri : (catInfinity.lift C.1 ◁ (λ_ (prLHom D E : SSet.{u + 2})).inv) ≫
        (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (prLHom D E : SSet.{u + 2})).inv ≫
        ((ρ_ (catInfinity.lift C.1)).hom ▷ (prLHom D E : SSet.{u + 2})) = 𝟙 _ := by
      have hTri' : (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (prLHom D E : SSet.{u + 2})).inv ≫
          ((ρ_ (catInfinity.lift C.1)).hom ▷ (prLHom D E : SSet.{u + 2})) =
          catInfinity.lift C.1 ◁ (λ_ (prLHom D E : SSet.{u + 2})).hom :=
        (Iso.inv_comp_eq _).2
          (MonoidalCategory.triangle (catInfinity.lift C.1) (prLHom D E : SSet.{u + 2})).symm
      rw [hTri', ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id]
    rw [hCur, MonoidalCategory.comp_whiskerRight_assoc]
    calc (catInfinity.lift C.1 ◁ (λ_ (prLHom D E : SSet.{u + 2})).inv) ≫
          (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (prLHom D E : SSet.{u + 2})).inv ≫
          ((ρ_ (catInfinity.lift C.1)).hom ▷ (prLHom D E : SSet.{u + 2})) ≫
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀ ▷ (prLHom D E : SSet.{u + 2})) ≫
          uncurry ((prLHom D E).ι ≫ catInfinity.homInclusion D.1 E.1)
        = ((catInfinity.lift C.1 ◁ (λ_ (prLHom D E : SSet.{u + 2})).inv) ≫
            (α_ (catInfinity.lift C.1) (𝟙_ SSet.{u + 2}) (prLHom D E : SSet.{u + 2})).inv ≫
            ((ρ_ (catInfinity.lift C.1)).hom ▷ (prLHom D E : SSet.{u + 2}))) ≫
          ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀ ▷ (prLHom D E : SSet.{u + 2})) ≫
          uncurry ((prLHom D E).ι ≫ catInfinity.homInclusion D.1 E.1) := by
            simp only [Category.assoc]
      _ = _ := by rw [hTri, Category.id_comp]
  have hRHS : ((prLHomIso D E).hom ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (equivalenceCoreMap ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
          (MonoidalClosed.pre f₀).app E.1.1)) ≫
      (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv ≫
      (Subcomplex.topIso (C.1 ⟶[SSet.{u + 2}] E.1)).inv) ≫
      (presheafAdjunctionHom (Sum.inl C) (Sum.inr E)).ι ≫ catInfinity.homInclusion C.1 E.1 =
      (prLHom D E).ι ≫ catInfinity.homInclusion D.1 E.1 ≫
        (MonoidalClosed.pre ((SSet.uliftFunctor.{u + 2, u + 1}).map f₀)).app
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj E.1.1) := by
    simp only [Category.assoc]
    rw [← Category.assoc (Subcomplex.topIso _).inv, hSubTop, Category.id_comp,
      ← catInfinity.homIsoULiftEquivalenceCore_hom_comp C.1 E.1,
      ← Category.assoc (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv,
      Iso.inv_hom_id, Category.id_comp, ← CategoryTheory.Functor.map_comp_assoc,
      equivalenceCoreMap_ι, CategoryTheory.Functor.map_comp_assoc,
      CategoryTheory.Functor.map_comp, Category.assoc,
      simplicialULiftExpComparison_pre, ← Category.assoc _ (simplicialULiftExpComparison _ _),
      Category.assoc (SSet.uliftFunctor.map _), ← CategoryTheory.Functor.map_comp_assoc,
      ← equivalenceCoreMap_ι (colimitPreservingHomSubcomplex D.1.1 E.1.1).ι,
      CategoryTheory.Functor.map_comp_assoc, ← Category.assoc (prLHomIso D E).hom,
      prLHomIso_hom_comp, Category.assoc, ← Category.assoc _ (simplicialULiftExpComparison D.1.1 E.1.1),
      ← Category.assoc (catInfinity.homIsoULiftEquivalenceCore D.1 E.1).hom,
      catInfinity.homIsoULiftEquivalenceCore_hom_comp D.1 E.1]
  exact hLHS.trans hRHS.symm

private theorem isLocalizationMorphism_prLObjProp_of_smallModel
    (C : EssSmallCatObject.{u}) {C₀ : SSet.{u}} [C₀.Quasicategory]
    (e : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ C.1.1) (he : categoricalEquivalences e) :
    ∃ eEdge : (Δ[1] : SSet.{u + 2}) ⟶ presheafAdjunctionTotal.{u},
      eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm (Sum.inl C) ∧
      eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm
          (Sum.inr (printedPresheavesPrL C₀)) ∧
      IsLocalizationMorphism prLObjProp.{u} eEdge := by
  let := presheafAdjunctionEnrichedCategory.{u}
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  let : C.1.1.Quasicategory := C.1.2
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C₀).Quasicategory :=
    (quasicategory_ulift_iff C₀).2 inferInstance
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
  let D : PrLObject.{u} := printedPresheavesPrL C₀
  let f₀ : C.1.1 ⟶ D.1.1 := eInv ≫ printedYonedaEmbedding C₀
  let fHom : (ForgetEnrichment.of SSet.{u + 2} (Sum.inl C) : PresheafAdjunctionCat.{u}) ⟶
      ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :=
    (eHomEquiv SSet.{u + 2}).symm
      (catInfinity.homPointEquiv C.1 D.1 f₀ ≫ (Subcomplex.topIso _).inv)
  let edge := nerveEdgeOfHom fHom
  let eEdge : (Δ[1] : SSet.{u + 2}) ⟶ presheafAdjunctionTotal.{u} :=
    SSet.yonedaEquiv.symm edge.edge
  have hVtx (x : PresheafAdjunctionObj.{u}) :
      (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} x : PresheafAdjunctionCat.{u}) :
        presheafAdjunctionTotal.{u} _⦋0⦌) =
      (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm x :=
    simplicialNerveVertexEquiv_symm_presheafAdjunction_eq x
  have hSrc : eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm (Sum.inl C) := by
    have h1 := congrArg SSet.yonedaEquiv edge.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h1
    exact h1.trans (hVtx (Sum.inl C))
  have hTgt : eEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm (Sum.inr D) := by
    have h1 := congrArg SSet.yonedaEquiv edge.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at h1
    exact h1.trans (hVtx (Sum.inr D))
  refine ⟨eEdge, hSrc, hTgt, ?_⟩
  rw [isLocalizationMorphism_iff_isIso_precompose_edge prLObjProp.{u} edge]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · change (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}
      (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :
        PresheafAdjunctionCat.{u}))).isRight
    rw [hVtx (Sum.inr D), Equiv.apply_symm_apply]
    rfl
  · let hKan : ∀ a b : PresheafAdjunctionCat.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
      fun a b ↦ kanComplex_presheafAdjunctionHom a b
    have hPre := isIso_homotopyHomPrecompose_iff_eHomWhiskerRight hKan (nerveEdgeOfHom fHom) z
    rw [homOfNerveEdge_nerveEdgeOfHom] at hPre
    refine hPre.2 ?_
    let objZ : PresheafAdjunctionObj.{u} :=
      simplicialNerveVertexEquiv PresheafAdjunctionCat.{u} z
    have hzR : objZ.isRight := by
      have h := hz
      unfold prLObjProp at h
      rwa [coherentNerveVertexEquiv_presheafAdjunction_eq] at h
    cases hObj : objZ with
    | inl _ =>
      rw [hObj] at hzR
      cases hzR
    | inr E =>
      let : E.1.1.Quasicategory := E.1.2
      have hCatYon : categoricalEquivalences
          ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
            (MonoidalClosed.pre (printedYonedaEmbedding C₀)).app E.1.1) :=
        categoricalEquivalences_colimitPreservingHomSubcomplex_yoneda C₀ E.2
      have hCatPre : categoricalEquivalences ((MonoidalClosed.pre eInv).app E.1.1) :=
        (categoricalEquivalences_iff_pre eInv).1 heInv E.1.1
      have hCatComp : categoricalEquivalences
          ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
            (MonoidalClosed.pre f₀).app E.1.1) := by
        have hEq : (colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
              (MonoidalClosed.pre f₀).app E.1.1 =
            ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
              (MonoidalClosed.pre (printedYonedaEmbedding C₀)).app E.1.1) ≫
              (MonoidalClosed.pre eInv).app E.1.1 := by
          dsimp only [f₀]
          rw [Category.assoc]
          congr 1
        rw [hEq]
        exact categoricalEquivalences.comp_mem _ _ hCatYon hCatPre
      let : (colimitPreservingHomSubcomplex D.1.1 E.1.1 : SSet.{u + 1}).Quasicategory :=
        fullSubcategory_quasicategory _
      let : ((ihom C.1.1).obj E.1.1).Quasicategory :=
        functorSimplicialSet_quasicategory C.1.1 E.1.1
      have hCorePre := hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        hCatComp
      have hULiftPre : simplicialGeometricWeakEquivalences
          ((SSet.uliftFunctor.{u + 2, u + 1}).map
            (equivalenceCoreMap ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
              (MonoidalClosed.pre f₀).app E.1.1))) :=
        (simplicialGeometricWeakEquivalences_ulift_iff _).2
          (simplicialGeometricWeakEquivalences_of_homotopyInverse hCorePre)
      change simplicialGeometricWeakEquivalences
        (eHomWhiskerRight SSet.{u + 2} fHom (ForgetEnrichment.of SSet.{u + 2} objZ))
      rw [hObj, eHomWhiskerRight_presheafAdjunction_eq f₀ E]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hULiftPre
          (simplicialGeometricWeakEquivalences.comp_mem _ _
            (simplicialGeometricWeakEquivalences.of_isIso _)
            (simplicialGeometricWeakEquivalences.of_isIso _)))

/-- **HTT Remark 5.5.3.7 (reflectivity of `Pr^L` inside `presheafAdjunctionTotal`)**:
the full subcategory `prLSub.{u}` of presentable `∞`-categories is reflective inside
`presheafAdjunctionTotal.{u}`. -/
theorem isReflectiveSubcategory_prLObjProp :
    IsReflectiveSubcategory prLObjProp.{u} := by
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  apply isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism
  intro x
  cases hx : coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} x with
  | inl C =>
    let : C.1.1.Quasicategory := C.1.2
    obtain ⟨C₀, _, e, he⟩ :=
      isEssentiallySmallQuasicategory_iff_exists_smallModel.{u, u + 1}.1 C.2
    obtain ⟨eEdge, hSrc, _, hLoc⟩ := isLocalizationMorphism_prLObjProp_of_smallModel C e he
    refine ⟨eEdge, hSrc.trans ?_, hLoc⟩
    rw [← hx, Equiv.symm_apply_apply]
  | inr D =>
    let := presheafAdjunctionEnrichedCategory.{u}
    let dObj : PresheafAdjunctionCat.{u} := ForgetEnrichment.of SSet.{u + 2} (Sum.inr D)
    have hx' : (simplicialNerveVertexEquiv PresheafAdjunctionCat.{u}).symm dObj = x := by
      rw [simplicialNerveVertexEquiv_symm_presheafAdjunction_eq, ← hx, Equiv.symm_apply_apply]
    let eId := nerveEdgeOfHom (𝟙 dObj)
    refine ⟨SSet.yonedaEquiv.symm eId.edge, ?_, ?_⟩
    · have h1 := congrArg SSet.yonedaEquiv eId.δ_one_yonedaEquiv_symm
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at h1
      exact h1.trans hx'
    · rw [isLocalizationMorphism_iff_isIso_precompose_edge prLObjProp.{u} eId]
      refine ⟨?_, fun z _ ↦ ?_⟩
      · change (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}
          ((simplicialNerveVertexEquiv PresheafAdjunctionCat.{u}).symm dObj)).isRight
        rw [hx', hx]
        rfl
      · let hKan : ∀ a b : PresheafAdjunctionCat.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
          fun a b ↦ kanComplex_presheafAdjunctionHom a b
        have hPre := isIso_homotopyHomPrecompose_iff_eHomWhiskerRight hKan eId z
        rw [homOfNerveEdge_nerveEdgeOfHom] at hPre
        refine hPre.2 ?_
        have hW : eHomWhiskerRight SSet.{u + 2} (𝟙 dObj)
            (simplicialNerveVertexEquiv PresheafAdjunctionCat.{u} z) = 𝟙 _ := by
          simp [eHomWhiskerRight]
        rw [hW]
        exact simplicialGeometricWeakEquivalences.id_mem _

/-- Chosen left adjoint `presheafAdjunctionTotal.{u} ⟶ prLSub.{u}` to `prLSub.{u}.ι`. -/
def presheafReflector : presheafAdjunctionTotal.{u} ⟶ (prLSub.{u} : SSet.{u + 2}) :=
  isReflectiveSubcategory_prLObjProp.{u}.choose

/-- **HTT Remark 5.5.3.7**: `presheafReflector` is left adjoint to the inclusion
`prLSub.{u}.ι : prLSub.{u} ⟶ presheafAdjunctionTotal.{u}`. -/
theorem isQuasicategoryLeftAdjoint_presheafReflector :
    IsQuasicategoryLeftAdjoint presheafReflector.{u} prLSub.{u}.ι :=
  isReflectiveSubcategory_prLObjProp.{u}.choose_spec

theorem isLocalizationFunctor_presheafReflector :
    IsLocalizationFunctor presheafReflector.{u} := by
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  exact ⟨prLSub.{u}.ι, isQuasicategoryLeftAdjoint_presheafReflector.{u},
    isFullyFaithful_fullSubcategory_ι _⟩

theorem exists_leftAdjoint_presheafReflector :
    ∃ f, IsQuasicategoryLeftAdjoint f prLSub.{u}.ι :=
  ⟨presheafReflector.{u}, isQuasicategoryLeftAdjoint_presheafReflector.{u}⟩

/-- The space of choices for the left adjoint `presheafReflector ⊣ prLSub.ι` is a contractible
Kan complex. -/
abbrev presheafReflectorChoiceSpace : SSet.{u + 2} :=
  letI : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  LeftAdjointSpace prLSub.{u}.ι exists_leftAdjoint_presheafReflector.{u}

theorem trivialKanFibrations_presheafReflectorChoiceSpace :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from presheafReflectorChoiceSpace.{u}) := by
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  let : (prLSub.{u} : SSet.{u + 2}).Quasicategory := prLSub_quasicategory.{u}
  exact trivialKanFibrations_leftAdjointSpace exists_leftAdjoint_presheafReflector.{u}

theorem kanComplex_presheafReflectorChoiceSpace :
    presheafReflectorChoiceSpace.{u}.KanComplex := by
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  let : (prLSub.{u} : SSet.{u + 2}).Quasicategory := prLSub_quasicategory.{u}
  exact kanComplex_leftAdjointSpace exists_leftAdjoint_presheafReflector.{u}

theorem isWeaklyContractible_presheafReflectorChoiceSpace :
    IsWeaklyContractible presheafReflectorChoiceSpace.{u} := by
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  let : (prLSub.{u} : SSet.{u + 2}).Quasicategory := prLSub_quasicategory.{u}
  exact isWeaklyContractible_leftAdjointSpace exists_leftAdjoint_presheafReflector.{u}

/-- The adjunction `presheafReflector ⊣ prLSub.ι` admits a genuine adjunction unit
transformation `η : 𝟙 ⟹ presheafReflector ≫ prLSub.ι` satisfying `η.IsUnit`
(HTT Proposition 5.2.2.8). -/
theorem exists_unit_presheafReflector :
    letI : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
    ∃ η : AdjunctionUnitTransformation presheafReflector.{u} prLSub.{u}.ι, η.IsUnit := by
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  let : (prLSub.{u} : SSet.{u + 2}).Quasicategory := prLSub_quasicategory.{u}
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    presheafReflector.{u} prLSub.{u}.ι).1 isQuasicategoryLeftAdjoint_presheafReflector.{u}

/-! ### Section 5: The `∞`-functor `S ↦ 𝒫(S)` into `Pr^L` and objectwise evaluation -/

/-- The presheaf functor `essSmallCat.{u} ⟶ prLSub.{u}` obtained by restricting
`presheafReflector` along `essSmallCat.{u} ↪ presheafAdjunctionTotal.{u}`. -/
def presheafEssSmallFunctor : essSmallCat.{u} ⟶ (prLSub.{u} : SSet.{u + 2}) :=
  essSmallToAdjunction.{u} ≫ presheafReflector.{u}

/-- **HTT Remark 5.5.3.7**: the presheaf functor `S ↦ 𝒫(S)` from `Cat_∞`
(`ulift(catInfinity.{u})`) to `prLSub.{u}`. -/
def presheafFunctor :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶ (prLSub.{u} : SSet.{u + 2}) :=
  uliftCatInfinityToEssSmall.{u} ≫ presheafEssSmallFunctor.{u}

/-- The presheaf functor `essSmallCat.{u} ⟶ HigherToposTheory.prL.{u}` landing in the Book
subcategory `Pr^L ⊆ \widehat{Cat}_∞` of HTT Definition 5.5.3.1. -/
def presheafEssSmallToPrL :
    essSmallCat.{u} ⟶ (HigherToposTheory.prL.{u} : SSet.{u + 2}) :=
  presheafEssSmallFunctor.{u} ≫ prLSubToPrL.{u}

/-- **HTT Remark 5.5.3.7**: the presheaf functor `S ↦ 𝒫(S)` from `Cat_∞`
(`ulift(catInfinity.{u})`) to `HigherToposTheory.prL.{u}` (HTT Definition 5.5.3.1). -/
def presheafToPrL :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶
      (HigherToposTheory.prL.{u} : SSet.{u + 2}) :=
  presheafFunctor.{u} ≫ prLSubToPrL.{u}

@[reassoc (attr := simp)]
theorem presheafToPrL_comp_ι :
    presheafToPrL.{u} ≫ HigherToposTheory.prL.{u}.ι =
      presheafFunctor.{u} ≫ prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u} := by
  dsimp only [presheafToPrL]
  rw [Category.assoc, prLSubToPrL_ι]

/-- Natural unit transformation `ulift(catInfinity.{u}) ⊗ Δ[1] ⟶ largeCatInfinity.{u}` from the
inclusion of small `∞`-categories into `\widehat{Cat}_∞` to `presheafToPrL ≫ prL.ι`. -/
theorem exists_natural_unit_to_largeCatInfinity :
    Nonempty (SSet.Homotopy
      (uliftCatInfinityToEssSmall.{u} ≫ essSmallToAdjunction.{u} ≫
        presheafAdjunctionToLargeCat.{u})
      (presheafToPrL.{u} ≫ HigherToposTheory.prL.{u}.ι)) := by
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  obtain ⟨η, _⟩ := exists_unit_presheafReflector.{u}
  let ιSmall := uliftCatInfinityToEssSmall.{u} ≫ essSmallToAdjunction.{u}
  refine ⟨{
    h := (ιSmall ▷ (Δ[1] : SSet.{u + 2})) ≫ η.h ≫ presheafAdjunctionToLargeCat.{u}
    h₀ := by
      have h0 : SSet.ι₀ ≫ (ιSmall ▷ Δ[1]) = ιSmall ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      change SSet.ι₀ ≫ (ιSmall ▷ Δ[1]) ≫ η.h ≫ presheafAdjunctionToLargeCat.{u} =
        uliftCatInfinityToEssSmall.{u} ≫ essSmallToAdjunction.{u} ≫
          presheafAdjunctionToLargeCat.{u}
      rw [← Category.assoc, h0, Category.assoc, ← Category.assoc SSet.ι₀, η.h₀, Category.id_comp]
      rfl
    h₁ := by
      have h1 : SSet.ι₁ ≫ (ιSmall ▷ Δ[1]) = ιSmall ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      change SSet.ι₁ ≫ (ιSmall ▷ Δ[1]) ≫ η.h ≫ presheafAdjunctionToLargeCat.{u} =
        presheafToPrL.{u} ≫ HigherToposTheory.prL.{u}.ι
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc SSet.ι₁, η.h₁]
      simp only [ιSmall, presheafToPrL, presheafFunctor, presheafEssSmallFunctor,
        Category.assoc, prLSubToPrL_ι]
    rel := by
      ext d ⟨⟨x, hx⟩, _⟩
      exact False.elim hx }⟩

/-- On every essentially `u`-small `∞`-category `C` with small model `e : ulift C₀ ⟶ C.1.1`,
`presheafEssSmallFunctor(C)` is isomorphic in `h(prLSub)` to `printedPresheaves C₀`. -/
theorem presheafEssSmallFunctor_obj_iso_printedPresheaves
    (C : EssSmallCatObject.{u}) {C₀ : SSet.{u}} [C₀.Quasicategory]
    (e : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ C.1.1) (he : categoricalEquivalences e) :
    Nonempty
      (HomotopyCategory.mk (presheafEssSmallFunctor.{u}.app (op ⦋0⦌)
          ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C)) ≅
        HomotopyCategory.mk (prLSubVertex (printedPresheavesPrL C₀))) := by
  let := presheafAdjunctionEnrichedCategory.{u}
  let : presheafAdjunctionTotal.{u}.Quasicategory := presheafAdjunctionTotal_quasicategory.{u}
  let : (prLSub.{u} : SSet.{u + 2}).Quasicategory := prLSub_quasicategory.{u}
  let : C.1.1.Quasicategory := C.1.2
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C₀).Quasicategory :=
    (quasicategory_ulift_iff C₀).2 inferInstance
  obtain ⟨eInv, he1, he2⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have heInv : categoricalEquivalences eInv :=
    (categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, he2, he1⟩
  let D : PrLObject.{u} := printedPresheavesPrL C₀
  let f₀ : C.1.1 ⟶ D.1.1 := eInv ≫ printedYonedaEmbedding C₀
  let fHom : (ForgetEnrichment.of SSet.{u + 2} (Sum.inl C) : PresheafAdjunctionCat.{u}) ⟶
      ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :=
    (eHomEquiv SSet.{u + 2}).symm
      (catInfinity.homPointEquiv C.1 D.1 f₀ ≫ (Subcomplex.topIso _).inv)
  let cV : presheafAdjunctionTotal.{u} _⦋0⦌ :=
    (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm (Sum.inl C)
  let pV : (prLSub.{u} : SSet.{u + 2}) _⦋0⦌ := prLSubVertex D
  have hEssVtx : essSmallToAdjunction.{u}.app (op ⦋0⦌)
      ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C) = cV := by
    apply (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).injective
    rw [essSmallToAdjunction_vertex, Equiv.apply_symm_apply]
  let F := SSet.mapHomotopyCategory presheafReflector.{u}
  let G := SSet.mapHomotopyCategory prLSub.{u}.ι
  have hVtx (x : PresheafAdjunctionObj.{u}) :
      (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} x : PresheafAdjunctionCat.{u}) :
        presheafAdjunctionTotal.{u} _⦋0⦌) =
      (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm x :=
    simplicialNerveVertexEquiv_symm_presheafAdjunction_eq x
  let fHo : HomotopyCategory.mk cV ⟶ G.obj (HomotopyCategory.mk pV) :=
    eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inl C)).symm) ≫
      HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫
      eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inr D)))
  have hPreBij : ∀ z : (prLSub.{u} : SSet.{u + 2}) _⦋0⦌,
      Function.Bijective fun g : G.obj (HomotopyCategory.mk pV) ⟶ G.obj (HomotopyCategory.mk z) ↦
        fHo ≫ g := by
    intro z
    let objZ : PresheafAdjunctionObj.{u} :=
      coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u} z.val
    have hzR : objZ.isRight := (mem_fullSubcategory_obj_zero _ z.val).1 z.property
    cases hObj : objZ with
    | inl _ =>
      rw [hObj] at hzR
      cases hzR
    | inr E =>
      let : E.1.1.Quasicategory := E.1.2
      have hCatYon : categoricalEquivalences
          ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
            (MonoidalClosed.pre (printedYonedaEmbedding C₀)).app E.1.1) :=
        categoricalEquivalences_colimitPreservingHomSubcomplex_yoneda C₀ E.2
      have hCatPre : categoricalEquivalences ((MonoidalClosed.pre eInv).app E.1.1) :=
        (categoricalEquivalences_iff_pre eInv).1 heInv E.1.1
      have hCatComp : categoricalEquivalences
          ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
            (MonoidalClosed.pre f₀).app E.1.1) := by
        have hEq : (colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
              (MonoidalClosed.pre f₀).app E.1.1 =
            ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
              (MonoidalClosed.pre (printedYonedaEmbedding C₀)).app E.1.1) ≫
              (MonoidalClosed.pre eInv).app E.1.1 := by
          dsimp only [f₀]
          rw [Category.assoc]
          congr 1
        rw [hEq]
        exact categoricalEquivalences.comp_mem _ _ hCatYon hCatPre
      let : (colimitPreservingHomSubcomplex D.1.1 E.1.1 : SSet.{u + 1}).Quasicategory :=
        fullSubcategory_quasicategory _
      let : ((ihom C.1.1).obj E.1.1).Quasicategory :=
        functorSimplicialSet_quasicategory C.1.1 E.1.1
      have hCore := hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        hCatComp
      have hBijπ₀ : Function.Bijective
          (mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E : PresheafAdjunctionObj.{u})))) := by
        rw [eHomWhiskerRight_presheafAdjunction_eq f₀ E]
        have hFun : mapπ₀ ((prLHomIso D E).hom ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map
              (equivalenceCoreMap ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
                (MonoidalClosed.pre f₀).app E.1.1)) ≫
            (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv ≫
            (Subcomplex.topIso (C.1 ⟶[SSet.{u + 2}] E.1)).inv) =
            mapπ₀ (Subcomplex.topIso (C.1 ⟶[SSet.{u + 2}] E.1)).inv ∘
              mapπ₀ (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).inv ∘
              mapπ₀ ((SSet.uliftFunctor.{u + 2, u + 1}).map
                (equivalenceCoreMap ((colimitPreservingHomSubcomplex D.1.1 E.1.1).ι ≫
                  (MonoidalClosed.pre f₀).app E.1.1))) ∘
              mapπ₀ (prLHomIso D E).hom := by
          funext x
          rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
            SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]
        rw [hFun]
        exact (bijective_mapπ₀_of_iso (Subcomplex.topIso _).symm).comp
          ((bijective_mapπ₀_of_iso (catInfinity.homIsoULiftEquivalenceCore C.1 E.1).symm).comp
            ((bijective_mapπ₀_ulift _ (bijective_mapπ₀_of_homotopyInverse hCore)).comp
              (bijective_mapπ₀_of_iso (prLHomIso D E))))
      let Φ := nerveHomotopyCategoryToComponents PresheafAdjunctionCat.{u}
      let hΦFF : Φ.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful Φ
      have hCompπ₀ (g : (SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :
          PresheafAdjunctionCat.{u}) :
          SimplicialComponents.ComponentCategory.{u + 2} PresheafAdjunctionCat.{u}) ⟶
          SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E))) :
          (simplicialHomClassFunctor PresheafAdjunctionCat.{u}).map fHom ≫ g =
            (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} (Sum.inl C) :
              PresheafAdjunctionCat.{u})
              (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)))
              (mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom
                (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)))
                ((SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :
                  PresheafAdjunctionCat.{u})
                  (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E))).symm g)) := by
        obtain ⟨v, rfl⟩ := SimplicialComponents.homMk_surjective _ _ g
        change SimplicialComponents.homMk _ ≫ SimplicialComponents.homMk v = _
        rw [SimplicialComponents.homMk_comp]
        rfl
      have hBijComp : Function.Bijective fun g :
          (SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :
            PresheafAdjunctionCat.{u}) :
            SimplicialComponents.ComponentCategory.{u + 2} PresheafAdjunctionCat.{u}) ⟶
            SimplicialComponents.of (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) ↦
          (simplicialHomClassFunctor PresheafAdjunctionCat.{u}).map fHom ≫ g := by
        have hEq : (fun g ↦ (simplicialHomClassFunctor PresheafAdjunctionCat.{u}).map fHom ≫ g) =
            (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} (Sum.inl C) :
              PresheafAdjunctionCat.{u})
              (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E))) ∘
              mapπ₀ (eHomWhiskerRight SSet.{u + 2} fHom
                (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E))) ∘
              (SimplicialComponents.homEquiv (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :
                PresheafAdjunctionCat.{u})
                (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E))).symm := funext hCompπ₀
        exact hEq.symm ▸ (SimplicialComponents.homEquiv _ _).bijective.comp
          (hBijπ₀.comp (SimplicialComponents.homEquiv _ _).symm.bijective)
      have hZeq : (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E) :
          PresheafAdjunctionCat.{u}) : presheafAdjunctionTotal.{u} _⦋0⦌) = z.val := by
        rw [hVtx (Sum.inr E), ← hObj, Equiv.symm_apply_apply]
      have hBijRaw : Function.Bijective fun g :
          HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :
            PresheafAdjunctionCat.{u})) ⟶
          HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E) :
            PresheafAdjunctionCat.{u})) ↦
          HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫ g := by
        have hEdgeComp (a : (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) :
            PresheafAdjunctionCat.{u}) ⟶
            ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) :
            HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫
              HomotopyCategory.homMk (simplicialNerveEdge a) =
            HomotopyCategory.homMk (simplicialNerveEdge (fHom ≫ a)) := by
          apply hΦFF.map_injective
          rw [Φ.map_comp, nerveHomotopyCategoryToComponents_map_edge,
            nerveHomotopyCategoryToComponents_map_edge, nerveHomotopyCategoryToComponents_map_edge,
            CategoryTheory.Functor.map_comp]
        constructor
        · intro g₁ g₂ hg
          obtain ⟨a₁, rfl⟩ := homMk_simplicialNerveEdge_surjective
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) : PresheafAdjunctionCat.{u})
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) g₁
          obtain ⟨a₂, rfl⟩ := homMk_simplicialNerveEdge_surjective
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) : PresheafAdjunctionCat.{u})
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) g₂
          dsimp only at hg
          rw [hEdgeComp a₁, hEdgeComp a₂, homMk_simplicialNerveEdge_eq_iff,
            CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hg
          exact (homMk_simplicialNerveEdge_eq_iff a₁ a₂).2 (hBijComp.1 hg)
        · intro χ
          obtain ⟨k, rfl⟩ := homMk_simplicialNerveEdge_surjective
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inl C) : PresheafAdjunctionCat.{u})
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) χ
          obtain ⟨u, hu⟩ := hBijComp.2
            ((simplicialHomClassFunctor PresheafAdjunctionCat.{u}).map k)
          obtain ⟨a, rfl⟩ := simplicialHomClassFunctor_map_surjective
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inr D) : PresheafAdjunctionCat.{u})
            (ForgetEnrichment.of SSet.{u + 2} (Sum.inr E)) u
          refine ⟨HomotopyCategory.homMk (simplicialNerveEdge a), ?_⟩
          dsimp only
          rw [hEdgeComp a, homMk_simplicialNerveEdge_eq_iff, CategoryTheory.Functor.map_comp]
          exact hu
      refine ⟨fun g₁ g₂ hg ↦ ?_, fun χ ↦ ?_⟩
      · dsimp only [fHo] at hg
        simp only [Category.assoc] at hg
        have hg1 := (cancel_epi (eqToHom (congrArg HomotopyCategory.mk
          (hVtx (Sum.inl C)).symm))).1 hg
        have hg2 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hZeq.symm)) hg1
        simp only [Category.assoc] at hg2
        have hg3 : eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inr D))) ≫
            g₁ ≫ eqToHom (congrArg HomotopyCategory.mk hZeq.symm) =
            eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inr D))) ≫
            g₂ ≫ eqToHom (congrArg HomotopyCategory.mk hZeq.symm) := hBijRaw.1 hg2
        have hg4 := (cancel_epi (eqToHom (congrArg HomotopyCategory.mk
          (hVtx (Sum.inr D))))).1 hg3
        exact (cancel_mono (eqToHom (congrArg HomotopyCategory.mk hZeq.symm))).1 hg4
      · obtain ⟨u, hu⟩ := hBijRaw.2
          (eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inl C))) ≫ χ ≫
            eqToHom (congrArg HomotopyCategory.mk hZeq.symm))
        refine ⟨eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inr D)).symm) ≫ u ≫
            eqToHom (congrArg HomotopyCategory.mk hZeq), ?_⟩
        dsimp only [fHo]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        calc eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inl C)).symm) ≫
              HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫
              u ≫ eqToHom (congrArg HomotopyCategory.mk hZeq)
            = eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inl C)).symm) ≫
              (HomotopyCategory.homMk (simplicialNerveEdge fHom) ≫ u) ≫
              eqToHom (congrArg HomotopyCategory.mk hZeq) := by simp only [Category.assoc]
          _ = eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inl C)).symm) ≫
              (eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inl C))) ≫ χ ≫
                eqToHom (congrArg HomotopyCategory.mk hZeq.symm)) ≫
              eqToHom (congrArg HomotopyCategory.mk hZeq) :=
              congrArg (fun m ↦ eqToHom (congrArg HomotopyCategory.mk (hVtx (Sum.inl C)).symm) ≫
                m ≫ eqToHom (congrArg HomotopyCategory.mk hZeq)) hu
          _ = χ := by
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
                Category.id_comp, Category.comp_id]
  obtain ⟨adj⟩ := isQuasicategoryLeftAdjoint_presheafReflector.{u}.nonempty_adjunction
  have hGFF := (isFullyFaithful_fullSubcategory_ι prLObjProp.{u}).ordinary.some
  let β : F.obj (HomotopyCategory.mk cV) ⟶ HomotopyCategory.mk pV :=
    (adj.homEquiv (HomotopyCategory.mk cV) (HomotopyCategory.mk pV)).symm fHo
  have hβ : adj.unit.app (HomotopyCategory.mk cV) ≫ G.map β = fHo :=
    (adj.homEquiv (HomotopyCategory.mk cV) (HomotopyCategory.mk pV)).apply_symm_apply fHo
  obtain ⟨gα, hgα⟩ := (hPreBij (presheafReflector.{u}.app (op ⦋0⦌) cV)).2
    (adj.unit.app (HomotopyCategory.mk cV))
  let α : HomotopyCategory.mk pV ⟶ F.obj (HomotopyCategory.mk cV) := hGFF.preimage gα
  have hα : fHo ≫ G.map α = adj.unit.app (HomotopyCategory.mk cV) := by
    rw [hGFF.map_preimage]; exact hgα
  have hApp : presheafEssSmallFunctor.{u}.app (op ⦋0⦌)
      ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C) =
      presheafReflector.{u}.app (op ⦋0⦌) cV := by
    change presheafReflector.{u}.app (op ⦋0⦌)
      (essSmallToAdjunction.{u}.app (op ⦋0⦌)
        ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C)) = _
    rw [hEssVtx]
  rw [hApp]
  refine ⟨{
    hom := β
    inv := α
    hom_inv_id :=
      (adj.homEquiv (HomotopyCategory.mk cV) (F.obj (HomotopyCategory.mk cV))).injective (by
        change adj.unit.app (HomotopyCategory.mk cV) ≫ G.map (β ≫ α) =
          adj.unit.app (HomotopyCategory.mk cV) ≫ G.map (𝟙 (F.obj (HomotopyCategory.mk cV)))
        rw [G.map_comp, ← Category.assoc, hβ, hα, G.map_id]
        exact (Category.comp_id _).symm)
    inv_hom_id := hGFF.map_injective ((hPreBij pV).1 (by
      change fHo ≫ G.map (α ≫ β) = fHo ≫ G.map (𝟙 (HomotopyCategory.mk pV))
      rw [G.map_comp, ← Category.assoc, hα, hβ, G.map_id]
      exact (Category.comp_id _).symm)) }⟩

/-- **HTT Remark 5.5.3.7 (objectwise identification on `Cat_∞`)**: for every `u`-small
quasicategory `C₀`, `presheafFunctor(C₀)` is isomorphic in `h(prLSub)` to
`printedPresheaves C₀.1`. -/
theorem presheafFunctor_obj_iso_printedPresheaves (C₀ : SmallQuasicategory.{u}) :
    letI : C₀.1.Quasicategory := C₀.2
    Nonempty
      (HomotopyCategory.mk (presheafFunctor.{u}.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀))) ≅
        HomotopyCategory.mk (prLSubVertex (printedPresheavesPrL C₀.1))) := by
  let : C₀.1.Quasicategory := C₀.2
  have hVtx : uliftCatInfinityToEssSmall.{u}.app (op ⦋0⦌)
      (ULift.up (catInfinity.vertexEquiv.symm C₀)) =
      (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm
        (uliftCatInfinityObject (coherentYonedaLiftObject C₀)) := by
    apply (coherentNerveVertexEquiv essSmallCatSimplicial.{u}).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [uliftCatInfinityToEssSmall]
    change coherentNerveVertexEquiv essSmallCatSimplicial.{u}
      ((simplicialNerveFunctor.map uliftCatInfinityToEssSmallSimplicial.{u}).app (op ⦋0⦌)
        ((coherentYonedaLiftNerveIso catInfinitySimplicial.{u}).hom.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀)))) = _
    rw [coherentNerveVertexEquiv_naturality]
    change uliftCatInfinityObject
      (coherentNerveVertexEquiv (coherentYonedaLift catInfinitySimplicial.{u})
        ((coherentYonedaLiftNerveIso catInfinitySimplicial.{u}).hom.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀)))) = _
    rw [coherentYonedaLiftNerveIso_vertex]
    change uliftCatInfinityObject (coherentYonedaLiftObject
      (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm C₀))) = _
    rw [Equiv.apply_symm_apply]
  have hApp : presheafFunctor.{u}.app (op ⦋0⦌)
      (ULift.up (catInfinity.vertexEquiv.symm C₀)) =
      presheafEssSmallFunctor.{u}.app (op ⦋0⦌)
        ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm
          (uliftCatInfinityObject (coherentYonedaLiftObject C₀))) := by
    change presheafEssSmallFunctor.{u}.app (op ⦋0⦌)
      (uliftCatInfinityToEssSmall.{u}.app (op ⦋0⦌)
        (ULift.up (catInfinity.vertexEquiv.symm C₀))) = _
    rw [hVtx]
  rw [hApp]
  exact presheafEssSmallFunctor_obj_iso_printedPresheaves
    (uliftCatInfinityObject (coherentYonedaLiftObject C₀)) (𝟙 _) (categoricalEquivalences.id_mem _)

/-- **HTT Remark 5.5.3.7 (objectwise identification in `HigherToposTheory.prL`)**:
for every `u`-small quasicategory `C₀`, `presheafToPrL(C₀)` is isomorphic in `h(Pr^L)` to
the vertex of `printedPresheaves C₀.1`. -/
theorem presheafToPrL_obj_iso_printedPresheaves (C₀ : SmallQuasicategory.{u}) :
    letI : C₀.1.Quasicategory := C₀.2
    Nonempty
      (HomotopyCategory.mk (presheafToPrL.{u}.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀))) ≅
        HomotopyCategory.mk (prLSubToPrL.{u}.app (op ⦋0⦌)
          (prLSubVertex (printedPresheavesPrL C₀.1)))) := by
  let : C₀.1.Quasicategory := C₀.2
  let : (prLSub.{u} : SSet.{u + 2}).Quasicategory := prLSub_quasicategory.{u}
  obtain ⟨iso⟩ := presheafFunctor_obj_iso_printedPresheaves C₀
  exact ⟨(SSet.mapHomotopyCategory prLSubToPrL.{u}).mapIso iso⟩

/-- Underlying categorical equivalence between `presheafFunctor(C₀)` and `printedPresheaves C₀.1`. -/
theorem exists_categoricalEquivalence_presheafFunctor_obj_printedPresheaves
    (C₀ : SmallQuasicategory.{u}) :
    letI : C₀.1.Quasicategory := C₀.2
    ∃ e : (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}
        ((presheafFunctor.{u}.app (op ⦋0⦌)
          (ULift.up (catInfinity.vertexEquiv.symm C₀))).val)).cat.1 ⟶
      printedPresheaves C₀.1,
      categoricalEquivalences e := by
  let : C₀.1.Quasicategory := C₀.2
  let : (prLSub.{u} : SSet.{u + 2}).Quasicategory := prLSub_quasicategory.{u}
  obtain ⟨iso⟩ := presheafFunctor_obj_iso_printedPresheaves C₀
  let isoLarge :=
    (SSet.mapHomotopyCategory (prLSub.{u}.ι ≫ presheafAdjunctionToLargeCat.{u})).mapIso iso
  obtain ⟨eEdge, heEdge⟩ := exists_edge_of_homotopyCategory_hom isoLarge.hom
  have hIso : IsIso (HomotopyCategory.homMk eEdge) := by
    rw [heEdge]
    exact isoLarge.isIso_hom
  have hCat := (catInfinity.isIso_homMk_iff_categoricalEquivalences eEdge).1 hIso
  have hx := presheafAdjunctionToLargeCat_vertex
    (presheafFunctor.{u}.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀))).val
  have hy : catInfinity.vertexEquiv
      (presheafAdjunctionToLargeCat.{u}.app (op ⦋0⦌)
        (prLSubVertex (printedPresheavesPrL C₀.1)).val) =
      (printedPresheavesPrL C₀.1).1 := by
    rw [presheafAdjunctionToLargeCat_vertex]
    change (coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}
      ((coherentNerveVertexEquiv presheafAdjunctionSimplicial.{u}).symm
        (Sum.inr (printedPresheavesPrL C₀.1)))).cat = _
    rw [Equiv.apply_symm_apply]
    rfl
  exact ⟨eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1) hx).symm ≫
      catInfinity.edgeFunctor eEdge ≫
      eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1) hy),
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hCat (categoricalEquivalences.of_isIso _))⟩

end

end HigherToposTheory.PresheafLeftAdjoint
