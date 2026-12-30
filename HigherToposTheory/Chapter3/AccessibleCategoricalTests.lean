module

import all LeanFormalizations.Quasicategories.CategoricalBrownFactorization
import HigherToposTheory.Chapter1.PresentableArrowCategories
import HigherToposTheory.Chapter1.SmallObjectPreservation
import HigherToposTheory.Chapter3.CountableKanGenerators
import HigherToposTheory.Chapter5.FilteredColimitQuasicategoryReplacement
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Limits.Comma
import LeanFormalizations.Quasicategories.CoherentIntervalSimplices
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial Cardinal

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

attribute [local instance] Cardinal.fact_isRegular_aleph0

local instance : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

private theorem countable_coherentIso : Countable SSet.coherentIso.{u}.S :=
  (countable_S_iff _).2 fun n ↦ (SSet.coherentIso.simplexVerticesEquiv n).injective.countable

private theorem categoricalTestSourcePresentable (a : SSet.isofibrationTests.{u}.toSet) :
    IsCardinalPresentable a.val.left (Cardinal.aleph.{u} 1) := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.isofibrationTests f at hf
  rcases hf with hf | hf
  · simp only [innerHornInclusions_eq_iSup, iSup_iff] at hf
    obtain ⟨n, ⟨j⟩⟩ := hf
    change IsCardinalPresentable (Λ[n + 2, j.val] : SSet.{u}) (Cardinal.aleph.{u} 1)
    exact isCardinalPresentable_of_le (κ := Cardinal.aleph0.{u}) _ Cardinal.aleph0_lt_aleph_one.le
  · obtain ⟨⟨⟩⟩ := hf
    change IsCardinalPresentable (Δ[0] : SSet.{u}) (Cardinal.aleph.{u} 1)
    exact isCardinalPresentable_of_le (κ := Cardinal.aleph0.{u}) _ Cardinal.aleph0_lt_aleph_one.le

private theorem categoricalTestTargetPresentable (a : SSet.isofibrationTests.{u}.toSet) :
    IsCardinalPresentable a.val.right (Cardinal.aleph.{u} 1) := by
  obtain ⟨⟨A, B, f⟩, hf⟩ := a
  change SSet.isofibrationTests f at hf
  rcases hf with hf | hf
  · simp only [innerHornInclusions_eq_iSup, iSup_iff] at hf
    obtain ⟨n, ⟨j⟩⟩ := hf
    change IsCardinalPresentable (Δ[n + 2] : SSet.{u}) (Cardinal.aleph.{u} 1)
    exact isCardinalPresentable_of_le (κ := Cardinal.aleph0.{u}) _ Cardinal.aleph0_lt_aleph_one.le
  · obtain ⟨⟨⟩⟩ := hf
    let : Countable SSet.coherentIso.{u}.S := countable_coherentIso
    let : Countable SSet.coherentIso.{u}.N :=
      Function.Injective.countable (f := SSet.N.toS) fun _ _ h ↦ (SSet.N.ext_iff _ _).2 h
    exact (LeanFormalizations.Quasicategories.isCardinalPresentable_of_isKappaSmall
      (X := SSet.coherentIso) (κ := Cardinal.aleph.{u} 1))
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).2
        (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_aleph_one))

private instance : IsSmall.{u} SSet.isofibrationTests.{u} := SSet.small_isofibrationTests

private abbrev categoricalTestFactorization :=
  smallObjectFactorization SSet.isofibrationTests.{u} (Cardinal.aleph.{u} 1) categoricalTestSourcePresentable

private def categoricalTestRightFactor : Arrow SSet.{u} ⥤ Arrow SSet.{u} where
  obj f := Arrow.mk (categoricalTestFactorization.p.app f)
  map m := Arrow.homMk (categoricalTestFactorization.Z.map m) m.right
    (categoricalTestFactorization.p.naturality m)
  map_id f := Arrow.hom_ext _ _ (categoricalTestFactorization.Z.map_id f) rfl
  map_comp f g := Arrow.hom_ext _ _ (categoricalTestFactorization.Z.map_comp f g) rfl

private instance categoricalTestRightFactor_accessible :
    categoricalTestRightFactor.{u}.IsCardinalAccessible (Cardinal.aleph.{u} 1) where
  preservesColimitOfShape J _ _ := by
    let R := smallObjectFactorizationFunctor SSet.isofibrationTests.{u}
      (Cardinal.aleph.{u} 1) categoricalTestSourcePresentable
    let : R.IsCardinalAccessible (Cardinal.aleph.{u} 1) :=
      isCardinalAccessible_smallObjectFactorizationFunctor _ _ _ categoricalTestTargetPresentable
    let : PreservesColimitsOfShape J R :=
      Functor.preservesColimitsOfShape_of_isCardinalAccessible _ (Cardinal.aleph.{u} 1) J
    let : PreservesColimitsOfShape J categoricalTestFactorization.{u}.Z := by
      change PreservesColimitsOfShape J (R ⋙ (evaluation _ _).obj (1 : Fin 3))
      dsimp only [R]
      infer_instance
    refine ⟨fun {_} ↦ ⟨fun {c} h ↦ ⟨Comma.fstSndJointlyReflectColimit ?_ ?_⟩⟩⟩
    · exact isColimitOfPreserves categoricalTestFactorization.Z h
    · change IsColimit (Arrow.rightFunc.mapCocone c)
      exact isColimitOfPreserves (Arrow.rightFunc : Arrow SSet.{u} ⥤ SSet.{u}) h

private abbrev Q := filteredColimitQuasicategoryReplacement.{u}
private abbrev η := filteredColimitQuasicategoryReplacementUnit.{u}

private instance : Q.{u}.mapArrow.IsCardinalAccessible (Cardinal.aleph.{u} 1) where
  preservesColimitOfShape J _ _ := by
    let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J (Cardinal.aleph.{u} 1)
    let : PreservesColimitsOfShape J Q.{u} := preservesColimitsOfShape_filteredColimitQuasicategoryReplacement
    exact preservesColimitsOfShape_mapArrow _

/-- The right factor of the actual functorial isofibration factorization
after quasicategory replacement. -/
def categoricalTestFactor : Arrow SSet.{u} ⥤ Arrow SSet.{u} :=
  Q.mapArrow ⋙ categoricalTestRightFactor

instance : categoricalTestFactor.{u}.IsCardinalAccessible (Cardinal.aleph.{u} 1) := by
  unfold categoricalTestFactor
  infer_instance

/-- A simplicial map is a categorical equivalence precisely when its
isofibration test factor lifts against the simplicial monomorphisms. -/
theorem categoricalEquivalences_iff_categoricalTestFactor_rlp (f : Arrow SSet.{u}) :
    SSet.categoricalEquivalences f.hom ↔
      (monomorphisms SSet.{u}).rlp (categoricalTestFactor.obj f).hom := by
  let f' := Q.mapArrow.obj f
  let d := categoricalTestFactorization.factorizationData f'.hom
  let W := SSet.categoricalEquivalences
  let hX : W (η.app f.left) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      (isCategoricalEquivalence_filteredColimitQuasicategoryReplacementUnit _)
  let hY : W (η.app f.right) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      (isCategoricalEquivalence_filteredColimitQuasicategoryReplacementUnit _)
  have hw : f.hom ≫ η.app f.right = η.app f.left ≫ f'.hom := η.naturality f.hom
  have h₁ : W f.hom ↔ W f'.hom :=
    ⟨fun h ↦ W.of_precomp _ _ hX (hw ▸ W.comp_mem _ _ h hY),
      fun h ↦ W.of_postcomp _ _ hY (hw.symm ▸ W.comp_mem _ _ hX h)⟩
  have hi : W d.i := by
    have h := weakSaturation_le_llp_rlp SSet.isofibrationTests _ d.hi
    have h' : quasicategoryIsofibrations.llp d.i :=
      congrArg (fun P ↦ P.llp d.i) SSet.rlp_isofibrationTests ▸ h
    exact (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ h').2
  let : f'.right.Quasicategory := quasicategory_filteredColimitQuasicategoryReplacement f.right
  have hp : SSet.categoricalFibrations d.p :=
    categoricalFibrations_of_quasicategoryIsofibrations
      (congrArg (fun P ↦ P d.p) SSet.rlp_isofibrationTests ▸ d.hp)
  change W f.hom ↔ (monomorphisms SSet.{u}).rlp d.p
  rw [← categoricalFibrations_inf_categoricalEquivalences]
  exact h₁.trans
    ⟨fun h ↦ ⟨hp, W.of_precomp _ _ hi (d.fac.symm ▸ h)⟩,
      fun h ↦ d.fac ▸ W.comp_mem _ _ hi h.2⟩

end

end HigherToposTheory
