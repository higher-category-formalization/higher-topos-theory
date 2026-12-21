module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.EquivalencePrismStages
import HigherToposTheory.Chapter2.OuterHornCategoricalEquivalence
import HigherToposTheory.Chapter2.PointEquivalenceCylinder
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.InitialPrismFiberLift

/-!
# Relative extension of equivalence cylinders

[HTT Lemma 2.4.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=154),
April 2017, pp. 136–137. The last prism attachment uses the equivalence over
the first boundary vertex and the prescribed top boundary. The two maps given
on the original subcomplex are recovered by equality.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open Opposite SSet SSet.HomotopyCategory
open LeanFormalizations.Quasicategories (boundaryFirstVertex
  existsUnique_standardCylinderInitialPrism_desc)
open LeanFormalizations.Quasicategories.PointwiseIsomorphisms
  (reflectsIsomorphisms_mapHomotopyCategory_boundary_pre)
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace EquivalenceCylinderBoundaryReduction

private theorem initialPrism_leftArm_bottom (m : ℕ) :
    ∃ s : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ (initialEndpoint : SSet.{u}),
      s ≫ Subcomplex.unionProd.ι₁ (boundary m) initialEndpoint ≫ (initialPrism m).ι = ι₀ ∧
      s ≫ fst _ _ = 𝟙 _ := by
  let z : (initialEndpoint : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm 0, by
      rw [initialEndpoint, stdSimplex.mem_face_iff]
      exact fun _ ↦ Finset.mem_singleton.2 rfl⟩
  let s : (Δ[m] : SSet.{u}) ⟶ Δ[m] ⊗ (initialEndpoint : SSet.{u}) :=
    lift (𝟙 _) (SSet.const z)
  refine ⟨s, ?_, lift_fst _ _⟩
  rw [show Subcomplex.unionProd.ι₁ (boundary m) initialEndpoint ≫ (initialPrism m).ι =
    (Δ[m] : SSet.{u}) ◁ initialEndpoint.ι from Subcomplex.unionProd.ι₁_ι _ _]
  rw [show s = lift (𝟙 _) (SSet.const z) from rfl, lift_whiskerLeft, SSet.const_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryBase_attachingMap (n : ℕ) :
    firstOuterHornBaseBoundary.{u} (n + 1) ≫ prismAttachingMap (0 : Fin (n + 2)) =
      ι₁ ≫ Subcomplex.unionProd.ι₂ (boundary (n + 1)) initialEndpoint ≫
        initialPrismToStageOne (n + 1) := by
  apply (cancel_mono (prismStage (n + 1) 1).ι).1
  let k : Fin (n + 2) := 0
  have hj : prismAttachingMap.{u} k ≫ (prismStage (n + 1) 1).ι =
      (horn (n + 2) 0).ι ≫ prismSimplex k := prismAttachingMap_comp_inclusion k
  have hr : Subcomplex.unionProd.ι₂ (boundary (n + 1)) initialEndpoint ≫
      (initialPrism (n + 1)).ι = (boundary (n + 1)).ι ▷ Δ[1] :=
    Subcomplex.unionProd.ι₂_ι _ _
  change (firstOuterHornBaseBoundary (n + 1) ≫ prismAttachingMap k) ≫
    (prismStage (n + 1) 1).ι = _
  simp only [Category.assoc]
  rw [hj, ← Category.assoc (firstOuterHornBaseBoundary _), firstOuterHornBaseBoundary_ι,
    Category.assoc, prismSimplex_zero_topFace, initialPrismToStageOne_ι, hr, ι₁_comp]


set_option backward.isDefEq.respectTransparency false in
private theorem initialPrismVerticalEdge_boundary (n : ℕ) :
    initialPrismVerticalEdge.{u} n =
      lift (SSet.const (boundaryFirstVertex n)) (𝟙 Δ[1]) ≫
        Subcomplex.unionProd.ι₂ (boundary (n + 1)) initialEndpoint := by
  apply (cancel_mono (initialPrism (n + 1)).ι).1
  rw [initialPrismVerticalEdge_ι, Category.assoc]
  rw [show Subcomplex.unionProd.ι₂ (boundary (n + 1)) initialEndpoint ≫
    (initialPrism (n + 1)).ι = (boundary (n + 1)).ι ▷ Δ[1] from
    Subcomplex.unionProd.ι₂_ι _ _, lift_whiskerRight, SSet.const_comp]
  rfl

private theorem isEquivalenceCylinder_of_boundary_restriction {D : SSet.{u}}
    [D.Quasicategory] (n : ℕ) (H : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ D)
    {H₀ : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ D}
    (h : ((boundary (n + 1)).ι ▷ Δ[1]) ≫ H = H₀) (hH₀ : IsEquivalenceCylinder H₀) :
    IsEquivalenceCylinder H := by
  let r := (pre (boundary (n + 1)).ι).app D
  let e := Edge.mk' (SSet.yonedaEquiv (curry H))
  let : (mapHomotopyCategory r).ReflectsIsomorphisms :=
    reflectsIsomorphisms_mapHomotopyCategory_boundary_pre n
  have hImage : IsIso ((mapHomotopyCategory r).map (homMk e)) := by
    rw [mapHomotopyCategory_map_homMk]
    obtain ⟨inverse⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hH₀
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    refine ⟨inverse.ofEq ?_⟩
    change SSet.yonedaEquiv (curry H₀) = r.app _ (SSet.yonedaEquiv (curry H))
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (curry H₀) =
      SSet.yonedaEquiv (curry H ≫ (pre (boundary (n + 1)).ι).app D)
    rw [curry_pre_app, h]
  exact isIso_of_reflects_iso (homMk e) (mapHomotopyCategory r)

private theorem hasEquivalenceCylinderExtension_succBoundary {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
    (hp : SimplicialMap.IsCategoricalEquivalence p) (n : ℕ) :
    HasEquivalenceCylinderExtension p (boundary (0 + n + 1)).ι := by
  intro f₀ g H₀ he₀ hs₀ ht₀
  obtain ⟨K, ⟨hLower, hSide⟩, _⟩ :=
    existsUnique_standardCylinderInitialPrism_desc (0 + n + 1) g H₀ hs₀
  change (initialPrism (0 + n + 1) : SSet.{u}) ⟶ D at K
  obtain ⟨a, ha⟩ := exists_extension_initialPrism_stageOne (0 + n + 1) K
  let left : (Δ[0 + n + 1] : SSet.{u}) ⊗ (initialEndpoint : SSet.{u}) ⟶
      initialPrism (0 + n + 1) := Subcomplex.unionProd.ι₁ _ _
  let right : (∂Δ[0 + n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ initialPrism (0 + n + 1) :=
    Subcomplex.unionProd.ι₂ _ _
  change left ≫ K = fst _ _ ≫ g at hLower
  change right ≫ K = H₀ at hSide
  let j : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ prismStage (0 + n + 1) 1 :=
    prismAttachingMap (0 : Fin (0 + n + 2))
  have hjBase : firstOuterHornBaseBoundary (0 + n + 1) ≫ j =
      ι₁ ≫ right ≫ initialPrismToStageOne (0 + n + 1) := boundaryBase_attachingMap (0 + n)
  have hBase : firstOuterHornBaseBoundary (0 + n + 1) ≫ (j ≫ a) = f₀ ≫ p := by
    rw [← Category.assoc, hjBase]
    simp only [Category.assoc, ha, hSide, ht₀]
  have hjEdge : firstOuterHornInitialEdge n ≫ j =
      initialPrismVerticalEdge (0 + n) ≫ initialPrismToStageOne (0 + n + 1) :=
    prismAttachingMap_zero_initialEdge n
  have hVertical : initialPrismVerticalEdge (0 + n) =
      lift (SSet.const (boundaryFirstVertex (0 + n))) (𝟙 Δ[1]) ≫ right :=
    initialPrismVerticalEdge_boundary (0 + n)
  have hEdge : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (firstOuterHornInitialEdge n ≫ (j ≫ a))))) := by
    rw [← Category.assoc, hjEdge, Category.assoc, ha, hVertical, Category.assoc, hSide]
    exact (isEquivalenceCylinder_iff H₀).1 he₀ (boundaryFirstVertex (0 + n))

  obtain ⟨f, b, hbTop, hf, hbHorn⟩ :=
    exists_firstOuterHornExtension_of_categoricalEquivalence n p hp f₀ (j ≫ a) hBase hEdge
  obtain ⟨H, hStage, _, hTop⟩ := exists_extension_prism_of_stageOne (0 + n + 1) a b hbHorn
  have hInitial : (initialPrism (0 + n + 1)).ι ≫ H = K := by
    rw [← initialPrismToStageOne_ι, Category.assoc, hStage, ha]
  have hRight : right ≫ (initialPrism (0 + n + 1)).ι =
      (boundary (0 + n + 1)).ι ▷ Δ[1] := Subcomplex.unionProd.ι₂_ι _ _
  have hBoundary : ((boundary (0 + n + 1)).ι ▷ Δ[1]) ≫ H = H₀ := by
    rw [← hRight, Category.assoc, hInitial, hSide]
  obtain ⟨s, hs, hfst⟩ := initialPrism_leftArm_bottom.{u} (0 + n + 1)
  change s ≫ left ≫ (initialPrism (0 + n + 1)).ι = ι₀ at hs
  have hBottom : ι₀ ≫ H = g := by
    rw [← hs, Category.assoc, Category.assoc, hInitial, hLower, ← Category.assoc, hfst,
      Category.id_comp]
  exact ⟨f, H, isEquivalenceCylinder_of_boundary_restriction (0 + n) H hBoundary he₀,
    hBottom, hTop.trans hbTop, hf, hBoundary⟩

/-- HTT Lemma 2.4.6.3. A categorical equivalence of quasicategories admits
relative extensions of diagrams together with their prescribed equivalence
cylinders along every simplicial monomorphism. -/
theorem hasEquivalenceCylinderExtension {A B C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (p : C ⟶ D)
    (hp : SimplicialMap.IsCategoricalEquivalence p) (i : A ⟶ B) [Mono i] :
    HasEquivalenceCylinderExtension p i := by
  apply hasEquivalenceCylinderExtension_of_boundaries p i
  intro n
  cases n with
  | zero =>
    intro f₀ g H₀ _ _ _
    exact exists_equivalenceCylinder_boundaryZero p hp f₀ g H₀
  | succ n =>
    have hm : 0 + n + 1 = n + 1 := by omega
    exact (congrArg (fun m ↦ HasEquivalenceCylinderExtension p (boundary m).ι) hm).mp
      (hasEquivalenceCylinderExtension_succBoundary p hp n)

end EquivalenceCylinderBoundaryReduction
end HigherToposTheory
