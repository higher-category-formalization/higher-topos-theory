module

public import HigherToposTheory.Chapter1.GeometricHomotopyPoints
public import HigherToposTheory.Chapter1.TopologicalHomotopyCategory
public import LeanFormalizations.Quasicategories.EnrichedEquivalence
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts

/-!
# The topological equivalence criterion

[HTT Definition 1.2.10.1 and the criterion following Remark 1.2.10.2,
p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61).
For a topological functor, full faithfulness tests each hom map in the
geometric localization H. Essential surjectivity tests the ordinary
functor on path components. To apply the shared enriched criterion, we
compare the latter test with the underlying functor of the H-enrichment.

The [Mathlib change-of-base equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L250-L318)
requires a bijection on points. Localization identifies the endpoints of
the interval, so we pass to path components first. The monoidal unit and
tensor comparison laws show that this identification respects composition.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory
open Functor.LaxMonoidal
open LeanFormalizations.Quasicategories

universe u v w

namespace HigherToposTheory.TopologicalCategory
noncomputable section

local notation "V" => CompactlyGeneratedWeakHausdorff
local notation "H" => GeometricHomotopyCategory
local notation "L" => toGeometricHomotopyCategory

variable {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
  (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} C D)

/-- The topological functor acting on the ordinary homotopy categories. -/
@[expose] def pathComponentFunctor : HomotopyCategory C ⥤ HomotopyCategory D where
  obj x := toHo (F.obj x)
  map {x y} := zerothHomotopyMap (cgContinuousMap (F.map x y))
  map_id x := by
    exact congrArg
      (fun k : cgPoint ⟶ (F.obj x ⟶[V] F.obj x) ↦ ZerothHomotopy.mk (cgContinuousMap k PUnit.unit))
      (F.map_id x)
  map_comp {x y z} f g := by
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective f
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective g
    exact congrArg
      (fun k : ((show C from x) ⟶[V] (show C from y)) ⊗
          ((show C from y) ⟶[V] (show C from z)) ⟶ (F.obj x ⟶[V] F.obj z) ↦
        ZerothHomotopy.mk (cgContinuousMap k (a, b))) (F.map_comp x y z)

/-- The action on a representative uses the given continuous hom map. -/
theorem pathComponentFunctor_map {x y : C} (f : homSpace x y) :
    (pathComponentFunctor F).map (classOf f) =
      classOf (C := D) (x := F.obj x) (y := F.obj y) (cgContinuousMap (F.map x y) f) := rfl

private theorem localized_comp {A B T : CompactlyGeneratedWeakHausdorff.{u}}
    (p : cgPoint ⟶ A) (q : cgPoint ⟶ B) (m : A ⊗ B ⟶ T) :
    ε L ≫ (L).map ((λ_ (𝟙_ V)).inv ≫ (p ⊗ₘ q) ≫ m) =
      (λ_ (𝟙_ H)).inv ≫ ((ε L ≫ (L).map p) ⊗ₘ (ε L ≫ (L).map q)) ≫
        μ L A B ≫ (L).map m := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ε_tensorHom_comp_μ_assoc,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Functor.map_comp]

/-- Compare the path-component category with the underlying category of the actual geometric
enrichment. It keeps the objects and sends a path component of a hom space to the corresponding
map from the unit of H. -/
@[expose] def compareComponents (C : TopologicalCategory.{u, v}) :
    HomotopyCategory C ⥤ ForgetEnrichment H (geometricHomotopyEnrichment C) where
  obj x := ForgetEnrichment.of H x
  map {x y} f := geometricUnitHomEquiv ((show C from x) ⟶[V] (show C from y)) f
  map_id x := by
    exact (geometricUnitHomEquiv_apply (eId V (show C from x))).trans
      (ForgetEnrichment.homOf_eId H (C := geometricHomotopyEnrichment C) x)
  map_comp {x y z} f g := by
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective f
    obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective g
    let p := cgPointMap (X := (show C from x) ⟶[V] (show C from y)) a
    let q := cgPointMap (X := (show C from y) ⟶[V] (show C from z)) b
    let m := eComp V (show C from x) (show C from y) (show C from z)
    exact (geometricUnitHomEquiv_apply ((λ_ (𝟙_ V)).inv ≫ (p ⊗ₘ q) ≫ m)).trans
      ((localized_comp p q m).trans (by
        rw [← geometricUnitHomEquiv_apply p, ← geometricUnitHomEquiv_apply q]
        exact ForgetEnrichment.homOf_comp H (C := geometricHomotopyEnrichment C)
          (X := x) (Y := y) (Z := z) _ _))

/-- The comparison is fully faithful: on each hom set it is the canonical bijection
between path components and maps out of the unit of H. -/
def compareComponentsFullyFaithful (C : TopologicalCategory.{u, v}) :
    (compareComponents C).FullyFaithful where
  preimage {x y} f := (geometricUnitHomEquiv ((show C from x) ⟶[V] (show C from y))).symm f
  map_preimage {x y} f :=
    (geometricUnitHomEquiv ((show C from x) ⟶[V] (show C from y))).apply_symm_apply f
  preimage_map {x y} f :=
    (geometricUnitHomEquiv ((show C from x) ⟶[V] (show C from y))).symm_apply_apply f

/-- The ordinary map of hF on an arbitrary component agrees with application
of F on the path-component category under the canonical unit comparison. -/
theorem pathComponentFunctor_geometric_map {x y : C} (f : toHo x ⟶ toHo y) :
    geometricUnitHomEquiv (F.obj x ⟶[V] F.obj y) ((pathComponentFunctor F).map f) =
      (geometricHomotopyFunctor F).forget.map
        (X := ForgetEnrichment.of H (C := geometricHomotopyEnrichment C) x)
        (Y := ForgetEnrichment.of H (C := geometricHomotopyEnrichment C) y)
        (geometricUnitHomEquiv (x ⟶[V] y) f) :=
  localizedPointEquiv_naturality L (F.map x y) f

/-- HTT Definition 1.2.10.1, full faithfulness of a topological functor. -/
@[expose] def IsFullyFaithful : Prop :=
  EnrichedEquivalence.FullyFaithful (geometricHomotopyFunctor F)

/-- Full faithfulness tests the images of the actual continuous hom maps in H. -/
theorem isFullyFaithful_iff :
    IsFullyFaithful F ↔ ∀ x y : C, IsIso ((L).map (F.map x y)) := Iff.rfl

/-- HTT Definition 1.2.10.1, essential surjectivity on ordinary homotopy categories. -/
@[expose] def IsEssentiallySurjective : Prop :=
  (pathComponentFunctor F).EssSurj

/-- The same condition on the underlying ordinary functor of the geometric hF. -/
theorem isEssentiallySurjective_iff :
    IsEssentiallySurjective F ↔ (geometricHomotopyFunctor F).forget.EssSurj := by
  constructor
  · intro h
    constructor
    intro y
    obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage (toHo (C := D) y)
    exact ⟨x, ⟨(compareComponents D).mapIso e⟩⟩
  · intro h
    constructor
    intro y
    obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage (ForgetEnrichment.of H (C := geometricHomotopyEnrichment D) y)
    exact ⟨x, ⟨(compareComponentsFullyFaithful D).preimageIso e⟩⟩

/-- The criterion following HTT Remark 1.2.10.2 for a topological functor.
The quasi-inverse and both naturality conditions live in the H-enrichment. -/
theorem isGeometricEquivalence_iff :
    EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) ↔
      IsFullyFaithful F ∧ IsEssentiallySurjective F :=
  (EnrichedEquivalence.isEquivalence_iff (geometricHomotopyFunctor F)).trans
    (and_congr_right fun _ ↦ (isEssentiallySurjective_iff F).symm)

end
end HigherToposTheory.TopologicalCategory
