module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroFace
import HigherToposTheory.Chapter2.FibrationClasses
import all HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter3.FlatJoyalCartesianModel
import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence

/-!
HTT 6.3.5.13 (b″), pp. 625–626. Postcomposition on Cartesian sections
retains the map into the ambient functor category. The terminal shift
convention follows Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open MarkedSSet ShiftSlice

set_option backward.isDefEq.respectTransparency false

/-- Transport along an equivalence over the base, with strict evaluation. -/
private theorem sectionPostcomp {I E Z : SSet.{u}} {p : E ⟶ I} {q : Z ⟶ I}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : E ⟶ Z) (w : f ≫ q = p) (hf : categoricalEquivalences f) :
    ∃ F : (cartesianSections p : SSet.{u}) ⟶ (cartesianSections q : SSet.{u}),
      categoricalEquivalences F ∧
      F ≫ (cartesianSections q).ι ≫
          pullback.fst ((ihom I).map q) (functionSpaceDiagramPoint (𝟙 I)) =
        (cartesianSections p).ι ≫
          pullback.fst ((ihom I).map p) (functionSpaceDiagramPoint (𝟙 I)) ≫
          (ihom I).map f := by
  have he : ∀ e, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f) := by
    subst p
    exact fun e ↦ (CartesianIntervalCorrespondence.isCartesianEdge_iff_of_equivalence_over
      f q hq.categoricalFibrations_of_arbitrary_base
      hp.categoricalFibrations_of_arbitrary_base hf e).1
  let g := (naturalOverHomEquiv hp hq).symm ⟨Over.homMk f w, he⟩
  have hg : IsCartesianEquivalence g :=
    ((cartesianFibrationEquivalence_tfae hp hq f w he).out 1 3).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)
  let A := MarkedSSetOver.mk (sharp.obj I) (𝟙 I)
  let a := cartesianSectionsIsoFlatMapOver p hp
  let b := cartesianSectionsIsoFlatMapOver q hq
  let m := (markedMapOverPostcomp A g).hom
  let F := a.hom ≫ m ≫ b.inv
  have hm : categoricalEquivalences m := categoricalEquivalences_markedMapOverPostcomp A
    (rlp_markedAnodyne_naturalHom hp) (rlp_markedAnodyne_naturalHom hq) g hg
  refine ⟨F, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso a.hom)
    (categoricalEquivalences.comp_mem _ _ hm (categoricalEquivalences.of_isIso b.inv)), ?_⟩
  have hw : F ≫ b.hom = a.hom ≫ m := by simp [F]
  let C := (cartesianSections p : SSet.{u})
  let Y := MarkedSSetOver.mk (natural q hq) q
  have h := congrArg (fun k ↦ (flatMapOverEquiv C A Y k).1.hom) hw
  dsimp only [m, a, b, cartesianSectionsIsoFlatMapOver] at h
  rw [flatMapOverEquiv_comp_parameter_hom, flatMapOverEquiv_comp_postcomp,
    cartesianSectionsToFlatMapOver_spec, MarkedSSet.comp_hom,
    cartesianSectionsToFlatMapOver_spec, show F ▷ A.left.obj = F ▷ I from rfl,
    BraidedCategory.braiding_naturality_left_assoc,
    Category.assoc] at h
  apply uncurry_injective
  rw [uncurry_natural_left, ← Category.assoc (cartesianSections p).ι, uncurry_natural_right]
  exact (cancel_epi (β_ C I).hom).1 h

/-- The zero face of the lifted slice maps to the shifted fibration.
The second equation identifies the underlying family in Z after forgetting
the pullback coordinate, as in the zero endpoint of Cartesian restriction. -/
private theorem zeroFaceSectionMap {Z : SSet.{u}} (q : Z ⟶ Base)
    (hq : IsCartesianFibration q) (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (hs : IsCocartesianFibration (ShiftSlice.proj q baseCylinder (lifted q β h)))
    (hf : categoricalEquivalences (zeroForget q baseCylinder (lifted q β h) shift zeroBase)) :
    let s := lifted q β h
    let p := zeroProjection q baseCylinder s
    let r := pullback.snd q shift
    let f := zeroForget q baseCylinder s shift zeroBase
    let i := (cartesianSections p).ι ≫
      pullback.fst ((ihom Base).map p) (functionSpaceDiagramPoint (𝟙 Base))
    let j := (cartesianSections r).ι ≫
      pullback.fst ((ihom Base).map r) (functionSpaceDiagramPoint (𝟙 Base))
    IsCartesianFibration p ∧
    ∃ F : (cartesianSections p : SSet.{u}) ⟶ (cartesianSections r : SSet.{u}),
      categoricalEquivalences F ∧
      F ≫ j = i ≫ (ihom Base).map f ∧
      F ≫ j ≫ (ihom Base).map (pullback.fst q shift) =
        i ≫ (ihom Base).map (pullback.fst (ShiftSlice.proj q baseCylinder s) SSet.ι₀ ≫
          ShiftSlice.forget q baseCylinder s ≫ pullback.fst q baseCylinder) := by
  intro s p r f i j
  have hr : IsCartesianFibration r :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q shift) hq
  have hc : IsCocartesianFibration p :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ SSet.ι₀) hs
  have w : f ≫ r = p := zeroForget_over q baseCylinder s shift zeroBase
  have hp : IsCartesianFibration p := by
    rw [← w]
    exact (CartesianIntervalCorrespondence.isCartesianFibration_iff_of_equivalence_over
      f r hr.categoricalFibrations_of_arbitrary_base
      (by rw [w]; exact hc.categoricalFibrations_of_arbitrary_base) hf).2 hr
  obtain ⟨F, hF, he⟩ := sectionPostcomp hp hr f w hf
  change F ≫ j = i ≫ (ihom Base).map f at he
  refine ⟨hp, F, hF, he, ?_⟩
  rw [← Category.assoc, he, Category.assoc, ← Functor.map_comp,
    zeroForget_leg q baseCylinder s shift zeroBase]

end HigherToposTheory.ShiftSection
