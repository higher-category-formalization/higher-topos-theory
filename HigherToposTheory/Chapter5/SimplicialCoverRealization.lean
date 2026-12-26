module

public import HigherToposTheory.Chapter5.SimplicialCoverRecognition
public import HigherToposTheory.Chapter5.StandardSimplicialCover
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic

import HigherToposTheory.Chapter1.FundamentalGroupoidComparison
import HigherToposTheory.Chapter1.FundamentalGroupoidTower
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-! # Simple connectivity of the realized simplicial cover -/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.simplicialCover

noncomputable section

variable {G : Type u} [Group G] {A : SSet.{u}}

@[instance_reducible] private def standardUniqueHom
    (x y : (simplicialCover (𝟙 (BG G))).HomotopyCategory) : Unique (x ⟶ y) := by
  let lift : nerve (Codiscrete G) ≅ SSet.uliftFunctor.{u, u}.obj (nerve (Codiscrete G)) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso Equiv.ulift.symm) (fun _ ↦ rfl)
  let n := standardIsoNerveCodiscrete G ≪≫ lift ≪≫ nerveAsSmallIso (Codiscrete G)
  let e : (simplicialCover (𝟙 (BG G))).HomotopyCategory ≌ Codiscrete G :=
    (Cat.equivOfIso (hoFunctor.mapIso n ≪≫
      nerveFunctorCompHoFunctorIso.app (Cat.of (AsSmall.{u} (Codiscrete G))))).trans
      (AsSmall.equiv (C := Codiscrete G)).symm
  let φ := e.fullyFaithfulFunctor.homEquiv (X := x) (Y := y)
  exact { default := φ.symm default, uniq := fun f ↦ φ.injective (Subsingleton.elim _ _) }

/-- If the classifying map of a connected Kan complex induces the based fundamental-group
isomorphism, the actual covering complex is Kan and has exactly one homotopy class of paths
between any two vertices. -/
theorem connectedThinHomotopyCategory_of_bijective_based_end (α : A ⟶ BG G)
    [A.KanComplex] [A.IsConnected] (b : A _⦋0⦌)
    (hπ₁ : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk b))) :
    (simplicialCover α).KanComplex ∧
      ∀ x y : (simplicialCover α).HomotopyCategory, Nonempty (Unique (x ⟶ y)) := by
  let : (simplicialCover α).Quasicategory := quasicategory_of_standard α
  let hα := fullyFaithful_classifying_of_bijective_based_end α b hπ₁
  let h (x y : (simplicialCover α).HomotopyCategory) :=
    uniqueHomotopyCategoryHom_of_fullyFaithful α standardUniqueHom hα x y
  have hgroupoid : IsGroupoid (simplicialCover α).HomotopyCategory := ⟨fun {x y} _ ↦
    ⟨⟨(h y x).default, ((h x x).uniq _).trans ((h x x).uniq _).symm,
      ((h y y).uniq _).trans ((h y y).uniq _).symm⟩⟩⟩
  exact ⟨(kanComplex_iff_quasicategory_and_homotopyGroupoid _).2 ⟨inferInstance, hgroupoid⟩,
    fun x y ↦ ⟨h x y⟩⟩

/-- The actual realized cover is simply connected under the based isomorphism. The unit
hypothesis is precisely the standard simplicial-to-singular fundamental-groupoid comparison. -/
theorem simplyConnectedSpace_toTop_of_bijective_based_end (α : A ⟶ BG G)
    [A.KanComplex] [A.IsConnected] (b : A _⦋0⦌)
    (hπ₁ : Function.Bijective ((mapHomotopyCategory α).map
      (X := HomotopyCategory.mk b) (Y := HomotopyCategory.mk b)))
    (hunit : (SSet.mapFundamentalGroupoid
      (sSetTopAdj.unit.app (simplicialCover α))).IsEquivalence) :
    SimplyConnectedSpace (SSet.toTop.obj (simplicialCover α)) := by
  let X := simplicialCover α
  let Y := SSet.toTop.obj X
  obtain ⟨hKan, hUnique⟩ := connectedThinHomotopyCategory_of_bijective_based_end α b hπ₁
  let : X.KanComplex := hKan
  let : (TopCat.toSSet.obj Y).KanComplex :=
    FundamentalGroupoidTower.singularInfinityGroupoid_kanComplex Y
  let : (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X)).IsEquivalence := hunit
  let e := (Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid X)).trans
    ((SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X)).asEquivalence.trans
    ((Cat.equivOfIso (homotopyCategoryIsoFundamentalGroupoid (TopCat.toSSet.obj Y))).symm.trans
    (Cat.equivOfIso (FundamentalGroupoidTower.singularHomotopyCategoryIsoFundamentalGroupoid Y))))
  rw [simply_connected_iff_unique_homotopic]
  refine ⟨⟨(e.functor.obj (HomotopyCategory.mk (X := X) (b, 1))).as⟩, fun x y ↦ ⟨?_⟩⟩
  let φ := e.symm.fullyFaithfulFunctor.homEquiv (X := ⟨x⟩) (Y := ⟨y⟩)
  let h := (hUnique (e.inverse.obj ⟨x⟩) (e.inverse.obj ⟨y⟩)).some
  refine { default := φ.symm h.default, uniq := fun t ↦ φ.injective ?_ }
  rw [Equiv.apply_symm_apply]
  exact h.uniq _

end
end HigherToposTheory.simplicialCover
