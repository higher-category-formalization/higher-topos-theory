module

public import HigherToposTheory.Chapter5.IndEquivalenceCriterion
public import HigherToposTheory.Chapter5.PresheafCompactObjects
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AccessibleCompactEmbedding
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter6.LiteralAccessibility
import all HigherToposTheory.Chapter5.KappaCompactLeftFibrations

/-!
# Presheaves as Ind-objects of their compact objects

Formalizes
[HTT Proposition 5.3.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=426)
(April 9, 2017, printed p. 408).

Let `C : SSet.{u}` be a small simplicial set and `κ : Cardinal.{u}` a regular cardinal. Write
`P(C) := printedPresheaves C` and `P_κ(C) := kappaCompactObjects P(C) κ` for the full subcategory
of `κ`-compact objects; it is the subcategory `presheafKappaCompactObjects C κ` of HTT
Proposition 5.3.4.17 (`kappaCompactObjects_printedPresheaves_eq`).

* `exists_small_categoricalEquivalence_kappaCompactObjects`: `P_κ(C)` is essentially small. There
  are a small quasicategory `D : SSet.{u}` and a categorical equivalence `i : D ⟶ P_κ(C)`.
* `categoricalEquivalences_of_areHomotopic`: let `D` and `i` be as above. A `κ`-continuous functor
  `F : Ind_κ(D) ⟶ P(C)` whose composite with the Yoneda embedding `D ⟶ Ind_κ(D)` is equivalent
  to `i` is a categorical equivalence.
* `presheaves_ind_compact`: both statements together, with the existence of `F`
  (HTT Proposition 5.3.5.10).

The proof follows the source. Essential smallness comes from the `κ`-accessibility of `P(C)`
(HTT Example 5.4.2.7, HTT Proposition 5.4.2.2) and the essential smallness of the compact objects
of a `κ`-accessible ∞-category. For the second statement we check conditions (i), (ii) and (iii)
of HTT Proposition 5.3.5.11 (`IndEquivalenceCriterion.categoricalEquivalences_iff_of_kappaContinuous`).
Conditions (i) and (ii) hold because `j ≫ F` is equivalent to the inclusion of `P_κ(C)` precomposed
with `i`. For (iii), every presheaf is a small `κ`-filtered colimit of `κ`-compact presheaves.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.IndCanonicalRepresentative
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresheavesIndCompact

noncomputable section

/-- The full subcategory `P_κ(C)` of HTT Proposition 5.3.4.17 is the Book's full subcategory
`kappaCompactObjects` of `κ`-compact presheaves. -/
theorem kappaCompactObjects_printedPresheaves_eq (C : SSet.{u}) (κ : Cardinal.{u}) :
    kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ = presheafKappaCompactObjects C κ :=
  rfl

private theorem isFullyFaithful_kappaCompactObjects_ι (C : SSet.{u}) (κ : Cardinal.{u}) :
    SimplicialMap.IsFullyFaithful (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ).ι :=
  isFullyFaithful_fullSubcategory_ι _

private theorem quasicategory_of_iso {X Y : SSet.{u + 1}} (e : X ≅ Y) [Y.Quasicategory] :
    X.Quasicategory := by
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  exact quasicategory_of_innerFibration e.hom

/-- Homotopic maps have equivalent values at every vertex. -/
theorem nonempty_iso_app_of_areHomotopic {K X : SSet.{u + 1}} {f g : K ⟶ X} (h : AreHomotopic f g)
    (k : K _⦋0⦌) : Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) k) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) k)) := by
  obtain ⟨e⟩ := h
  have hv (f : K ⟶ X) : (evalAtVertex k X).app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv K X).symm f) = f.app (op ⦋0⦌) k := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact evalAtVertex_app_functionSpaceVertexEquiv f k
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫
    (mapHomotopyCategory (evalAtVertex k X)).mapIso e ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

/-- **HTT Proposition 5.3.5.12, first assertion.** The ∞-category `P_κ(C)` of `κ`-compact
presheaves is essentially small: there are a small quasicategory `D` and a categorical
equivalence `i : D ⟶ P_κ(C)`. -/
theorem exists_small_categoricalEquivalence_kappaCompactObjects (C : SSet.{u})
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (i : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
        (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ : SSet.{u + 1})),
      categoricalEquivalences i := by
  obtain ⟨-, S, hS, e, he⟩ := isIndKappaAccessible_printedPresheaves C hκ
  have hAcc : AccessibleCompactEmbedding.IsIndKappaAccessible.{u, u} (printedPresheaves C) κ :=
    ⟨S, hS, e, he⟩
  obtain ⟨⟨B, hB, hBq, f, hf⟩, -⟩ :=
    AccessibleCompactEmbedding.isEssentiallySmallQuasicategory_kappaCompactObjects_of_isIndKappaAccessible
      hκ hAcc
  let : FunctorToTypes.Small.{u} B := hB
  let D : SSet.{u} := FunctorToTypes.shrink.{u} B
  let s : (SSet.uliftFunctor.{u + 1, u}).obj D ≅ B := IndAmbient.shrinkLiftIso.{u, u + 1} B
  let : B.Quasicategory := hBq
  have hDl : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory := quasicategory_of_iso s
  exact ⟨D, (quasicategory_ulift_iff D).1 hDl, s.hom ≫ f,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf⟩

/-- Every presheaf is a small `κ`-filtered colimit of `κ`-compact presheaves: a full subcategory
of `P(C)` which contains the `κ`-compact objects and is stable under small `κ`-filtered colimits
is all of `P(C)`. -/
theorem forall_of_isKappaCompactObject (C : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (T : ObjectProperty (printedPresheaves C).HomotopyCategory)
    (hT : ∀ y, IsKappaCompactObject.{u + 1, u, u} κ y → T (HomotopyCategory.mk y))
    (hcol : ∀ K, smallKappaFilteredShapes.{u, u, u + 1} κ K →
      ∀ q : simplicialRightCone K ⟶ printedPresheaves C, IsColimitDiagram q →
        (∀ k, T (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
          T (HomotopyCategory.mk (colimitConeApex q))) (x) : T x := by
  have hpt : smallKappaFilteredShapes.{u, u, u + 1} κ (Δ[0] : SSet.{u + 1}) :=
    ⟨fun _ ↦ inferInstance, isKappaFiltered_point hκ⟩
  obtain ⟨-, B, _, _, f, -, hfc, hgen⟩ := isKappaAccessibleQuasicategory_printedPresheaves C hκ
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨K, hK, hKf, d, q, hd, hq, ⟨e⟩⟩ := hgen x
  refine prop_of_iso_of_filtered (stableUnderColimitsOfShape_iff.2 (hcol _ hpt)) e ?_
  refine hcol K ⟨hK, hKf⟩ q hq fun k ↦ ?_
  rw [hd]
  exact hT _ (hfc _)

/-- **HTT Proposition 5.3.5.12, second assertion.** Let `i : D ⟶ P_κ(C)` be a categorical
equivalence from a small quasicategory, and let `F : Ind_κ(D) ⟶ P(C)` be a `κ`-continuous functor
whose composite with the Yoneda embedding `D ⟶ Ind_κ(D)` is equivalent to `i` followed by the
inclusion `P_κ(C) ⊆ P(C)`. Then `F` is a categorical equivalence. -/
theorem categoricalEquivalences_of_areHomotopic (C : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {D : SSet.{u}} [D.Quasicategory]
    {i : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
      (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ : SSet.{u + 1})}
    (hi : categoricalEquivalences i)
    {F : (indObjects D κ : SSet.{u + 1}) ⟶ printedPresheaves C}
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ)
    (hFi : AreHomotopic (printedIndYoneda D hκ ≫ F)
      (i ≫ (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ).ι)) :
    categoricalEquivalences F := by
  let Q := kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (quasicategory_ulift_iff D).2 inferInstance
  let : (Q : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hiff : SimplicialMap.IsFullyFaithful i :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hi)).1
  have hess : (mapHomotopyCategory i).EssSurj :=
    ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse i).1 hi).1
  -- The value of `j ≫ F` at `d` is equivalent to the `κ`-compact presheaf `i d`.
  have hval (d : ((SSet.uliftFunctor.{u + 1, u}).obj D) _⦋0⦌) :
      Nonempty (HomotopyCategory.mk ((printedIndYoneda D hκ ≫ F).app (op ⦋0⦌) d) ≅
        HomotopyCategory.mk ((i ≫ Q.ι).app (op ⦋0⦌) d)) :=
    nonempty_iso_app_of_areHomotopic hFi d
  refine (IndEquivalenceCriterion.categoricalEquivalences_iff_of_kappaContinuous D hκ
    (hasSmallKappaFilteredColimits_printedPresheaves_of_regular C hκ) hF).2 ⟨?_, ?_, ?_⟩
  · -- (i) `j ≫ F` is fully faithful.
    exact isFullyFaithful_of_areHomotopic hFi.symm
      (hiff.comp (isFullyFaithful_kappaCompactObjects_ι C κ))
  · -- (ii) `j ≫ F` takes values in `κ`-compact objects.
    intro c
    obtain ⟨e⟩ := hval (ULift.up c)
    exact .of_retract (Retract.ofIso e)
      ((mem_kappaCompactObjects_obj_zero _).1 (i.app (op ⦋0⦌) (ULift.up c)).property)
  · -- (iii) `j ≫ F` generates `P(C)` under small `κ`-filtered colimits.
    intro T hT hcol
    have hpt : smallKappaFilteredShapes.{u, u, u + 1} κ (Δ[0] : SSet.{u + 1}) :=
      ⟨fun _ ↦ inferInstance, isKappaFiltered_point hκ⟩
    have hrep {x y : (printedPresheaves C).HomotopyCategory} (e : x ≅ y) (hx : T x) : T y :=
      prop_of_iso_of_filtered (stableUnderColimitsOfShape_iff.2 (hcol _ hpt)) e hx
    refine forall_of_isKappaCompactObject C hκ T (fun y hy ↦ ?_) hcol
    let y' : (Q : SSet.{u + 1}) _⦋0⦌ := ⟨y, (mem_kappaCompactObjects_obj_zero y).2 hy⟩
    let d' := (mapHomotopyCategory i).objPreimage (HomotopyCategory.mk y')
    let d := HomotopyCategory.objEquiv d'
    have hd : HomotopyCategory.mk d = d' := HomotopyCategory.objEquiv.symm_apply_apply d'
    have e₁ : HomotopyCategory.mk ((i ≫ Q.ι).app (op ⦋0⦌) d) ≅ HomotopyCategory.mk y :=
      (mapHomotopyCategory Q.ι).mapIso (eqToIso (congrArg (mapHomotopyCategory i).obj hd) ≪≫
        (mapHomotopyCategory i).objObjPreimageIso (HomotopyCategory.mk y'))
    obtain ⟨e₀⟩ := hval d
    exact hrep (e₀ ≪≫ e₁) (hT d)

/-- **HTT Proposition 5.3.5.12.** Let `C` be a small simplicial set and `κ` a regular cardinal.
The full subcategory `P_κ(C)` of `κ`-compact presheaves admits a categorical equivalence
`i : D ⟶ P_κ(C)` from a small quasicategory `D`. There is a `κ`-continuous functor
`F : Ind_κ(D) ⟶ P(C)` whose composite with the Yoneda embedding is equivalent to `i`
(HTT Proposition 5.3.5.10), and every such `F` is a categorical equivalence. -/
theorem presheaves_ind_compact (C : SSet.{u}) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (i : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶
        (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ : SSet.{u + 1})),
      categoricalEquivalences i ∧
      (∃ F : (indObjects D κ : SSet.{u + 1}) ⟶ printedPresheaves C,
        IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
          AreHomotopic (printedIndYoneda D hκ ≫ F)
            (i ≫ (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ).ι)) ∧
      ∀ F : (indObjects D κ : SSet.{u + 1}) ⟶ printedPresheaves C,
        IsSmallKappaContinuous.{u + 1, u, u} F κ →
        AreHomotopic (printedIndYoneda D hκ ≫ F)
          (i ≫ (kappaCompactObjects.{u + 1, u, u} (printedPresheaves C) κ).ι) →
        categoricalEquivalences F := by
  obtain ⟨D, hD, i, hi⟩ := exists_small_categoricalEquivalence_kappaCompactObjects C hκ
  exact ⟨D, hD, i, hi,
    IndEquivalenceCriterion.exists_kappaContinuous_extension D hκ
      (hasSmallKappaFilteredColimits_printedPresheaves_of_regular C hκ) _,
    fun _ hF hFi ↦ categoricalEquivalences_of_areHomotopic C hκ hi hF hFi⟩

end

end HigherToposTheory.PresheavesIndCompact
