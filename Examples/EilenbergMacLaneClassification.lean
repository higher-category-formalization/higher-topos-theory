module

import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
import HigherToposTheory.Chapter7.InfinityToposPoints
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.GroupTheory.Perm.Fin
import all HigherToposTheory.Chapter6.DiscretePresheaves

/-!
# Eilenberg-MacLane spaces and groups

For the ∞-topos of spaces, HTT Proposition 7.2.2.12 in degree `1` gives `EM_1(𝒮) ≃ N(Grp)`, where
`Grp` is the category of groups. In particular there is an Eilenberg-MacLane space of degree `1` for
the symmetric group on three letters, and it is not the loop space of an Eilenberg-MacLane space of
degree `2`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial MonObj

universe u

namespace HigherToposTheory.Examples.EilenbergMacLaneClassification

noncomputable section

/-- The category of discrete spaces. -/
abbrev Disc : Type (u + 1) := discreteObjectsCategory spaces.{u}

theorem spacesAmbient : ConnectivityAmbient spaces.{u} := isInfinityTopos_spaces.connectivityAmbient

instance : HasFiniteProducts Disc.{u} := spacesAmbient.hasFiniteProducts_discreteObjectsCategory

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

/-- The equivalence of the category of discrete spaces with the category of sets. -/
def components : Disc.{u} ⥤ Type u := discreteSpacesπ₀

instance : components.{u}.IsEquivalence := inferInstanceAs discreteSpacesπ₀.{u}.IsEquivalence

instance : components.{u}.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _

instance : components.{u}.mapGrp.IsEquivalence where
  essSurj := ⟨fun G ↦ Functor.essImage_mapGrp.2 (Functor.EssSurj.mem_essImage (F := components) G.X)⟩

/-- Group objects of the category of discrete spaces are groups. -/
def groupOfDiscrete : Grp Disc.{u} ⥤ GrpCat.{u} :=
  components.mapGrp ⋙ GrpTypeEquivalenceGrp.functor

instance : groupOfDiscrete.{u}.IsEquivalence := by
  unfold groupOfDiscrete
  infer_instance

/-- The functor `Ω : EM_1(𝒮) ⟶ N(Grp)`. -/
def toGroups : (eilenbergMacLaneObjects spaces.{u} 1 : SSet.{u + 1}) ⟶
    nerve (AsSmall.{u + 1} GrpCat.{u}) :=
  eilenbergMacLaneOneToGrp spacesAmbient ≫ nerveMap (groupOfDiscrete ⋙ AsSmall.up)

/-- Eilenberg-MacLane spaces of degree `1` are the same as groups. -/
theorem isCategoricalEquivalence_toGroups :
    SimplicialMap.IsCategoricalEquivalence toGroups.{u} :=
  have : (AsSmall.up : GrpCat.{u} ⥤ AsSmall.{u + 1} GrpCat.{u}).IsEquivalence :=
    AsSmall.equiv.isEquivalence_functor
  (isInfinityTopos_spaces.isCategoricalEquivalence_eilenbergMacLaneOneToGrp).comp
    (isCategoricalEquivalence_nerveMap_of_isEquivalence _)

/-- The group of an Eilenberg-MacLane space of degree `1`. -/
def groupOf (p : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌) : GrpCat.{0} :=
  AsSmall.down.obj (nerveEquiv (toGroups.app (op ⦋0⦌) p))

/-- Isomorphic vertices of the homotopy category of a nerve are isomorphic objects. -/
theorem nonempty_iso_of_homotopyCategory {D : Type u} [SmallCategory D] {x y : (nerve D) _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    Nonempty (nerveEquiv x ≅ nerveEquiv y) := by
  obtain ⟨e⟩ := h
  exact ⟨(SSet.Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((SSet.truncation 2).obj (nerve D)))).mapIso e⟩

/-- Every group is the group of an Eilenberg-MacLane space of degree `1`. -/
theorem exists_groupOf_iso (G : GrpCat.{0}) : ∃ p, Nonempty (groupOf p ≅ G) := by
  sorry

/-- The group of the loop space of an Eilenberg-MacLane space of degree `2` is commutative. -/
theorem mul_comm_groupOf_loop (q : (eilenbergMacLaneObjects spaces.{0} 2 : SSet.{1}) _⦋0⦌)
    (a b : groupOf ((eilenbergMacLaneLoop spacesAmbient 1).app (op ⦋0⦌) q)) : a * b = b * a := by
  sorry

/-- There is an Eilenberg-MacLane space of degree `1` for the symmetric group on three letters, and
it is not equivalent to the loop space of an Eilenberg-MacLane space of degree `2`. -/
example : ∃ p : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}) _⦋0⦌,
    Nonempty (groupOf p ≃* Equiv.Perm (Fin 3)) ∧
      ∀ q : (eilenbergMacLaneObjects spaces.{0} 2 : SSet.{1}) _⦋0⦌, ¬ Nonempty
        (HomotopyCategory.mk p ≅
          HomotopyCategory.mk ((eilenbergMacLaneLoop spacesAmbient 1).app (op ⦋0⦌) q)) := by
  obtain ⟨p, ⟨e⟩⟩ := exists_groupOf_iso (GrpCat.of (Equiv.Perm (Fin 3)))
  refine ⟨p, ⟨e.groupIsoToMulEquiv⟩, fun q ⟨i⟩ ↦ ?_⟩
  obtain ⟨j⟩ := nonempty_iso_of_homotopyCategory ⟨(mapHomotopyCategory toGroups).mapIso i⟩
  let φ := (e.symm ≪≫ AsSmall.down.mapIso j).groupIsoToMulEquiv
  have h : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 :=
    φ.injective (by rw [map_mul, map_mul]; exact mul_comm_groupOf_loop q _ _)
  exact absurd h (by decide)

end

end HigherToposTheory.Examples.EilenbergMacLaneClassification
