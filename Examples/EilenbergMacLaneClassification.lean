module

import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter5.PresheafRecognition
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

instance : components.{u}.Braided := .ofChosenFiniteProducts _

instance : components.{u}.mapGrp.IsEquivalence where
  essSurj := ⟨fun G ↦ Functor.essImage_mapGrp.2
    (Functor.EssSurj.mem_essImage (F := components) G.X)⟩

/-- Group objects of the category of discrete spaces are groups. -/
def groupOfDiscrete : Grp Disc.{u} ⥤ GrpCat.{u} :=
  components.mapGrp ⋙ GrpTypeEquivalenceGrp.functor

instance : groupOfDiscrete.{u}.IsEquivalence := by
  have : GrpTypeEquivalenceGrp.functor.{u}.IsEquivalence :=
    grpTypeEquivalenceGrp.isEquivalence_functor
  exact Functor.isEquivalence_trans _ _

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
    (isCategoricalEquivalence_nerveMap_of_isEquivalence_of_category _)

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
  have := spacesAmbient.{0}.quasicategory
  have : (eilenbergMacLaneObjects spaces.{0} 1 : SSet.{1}).Quasicategory :=
    quasicategory_eilenbergMacLaneObjects _ _
  have := isCategoricalEquivalence_toGroups.isEquivalence_mapHomotopyCategory
  let y : (nerve (AsSmall.{1} GrpCat.{0})) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj G)
  obtain ⟨p, ⟨e⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := mapHomotopyCategory toGroups.{0}) (HomotopyCategory.mk y)
  obtain ⟨j⟩ := nonempty_iso_of_homotopyCategory (D := AsSmall.{1} GrpCat.{0})
    (x := toGroups.app (op ⦋0⦌) (HomotopyCategory.objEquiv p)) (y := y) ⟨e⟩
  exact ⟨HomotopyCategory.objEquiv p, ⟨AsSmall.down.mapIso j⟩⟩

/-- The group of a commutative group object of the category of discrete spaces is commutative. -/
theorem mul_comm_groupOfDiscrete (A : CommGrp Disc.{0}) (a b : groupOfDiscrete.obj A.toGrp) :
    a * b = b * a :=
  congr($(IsCommMonObj.mul_comm (components.mapCommGrp.obj A).X) (b, a))

/-- The group of the loop space of an Eilenberg-MacLane space of degree `2` is commutative. -/
theorem mul_comm_groupOf_loop (q : (eilenbergMacLaneObjects spaces.{0} 2 : SSet.{1}) _⦋0⦌)
    (a b : groupOf ((eilenbergMacLaneLoop spacesAmbient 1).app (op ⦋0⦌) q)) : a * b = b * a := by
  have h := areHomotopic_eilenbergMacLaneToCommGrp_zero_forget₂Grp spacesAmbient.{0}
    (SiteSheafUniversalProperty.giraud isInfinityTopos_spaces).2.2.2
  obtain ⟨i⟩ := nonempty_iso_of_homotopyCategory (h.nonempty_iso_app q)
  let A : CommGrp Disc.{0} := nerveEquiv ((eilenbergMacLaneToCommGrp spacesAmbient
    (SiteSheafUniversalProperty.giraud isInfinityTopos_spaces).2.2.2 0).app (op ⦋0⦌) q)
  let φ := (groupOfDiscrete.mapIso i).groupIsoToMulEquiv
  exact φ.symm.injective ((φ.symm.map_mul a b).trans
    ((mul_comm_groupOfDiscrete A _ _).trans (φ.symm.map_mul b a).symm))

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
