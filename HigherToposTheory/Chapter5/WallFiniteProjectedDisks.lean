module

public import HigherToposTheory.Chapter5.WallDiskClasses
public import HigherToposTheory.Chapter5.WallProjectedDisks

import all HigherToposTheory.Chapter5.RealizationHomology
import all HigherToposTheory.Chapter5.RealizedRelativeDisk
import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import all HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
import all HigherToposTheory.Chapter5.WallProjectedDisks
import HigherToposTheory.Chapter5.NormalizedSimplicialPairs
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Finite oriented disk choices in a covered mapping cylinder

The underlying integral homology of the normalized group-ring quotient is
identified with the homology of the realized lifted pair. The first-nonzero
relative Hurewicz result then gives a lifted disk for each prescribed class.
Their strict projections are disks over the original map.
-/

public section

open CategoryTheory Limits SSet
open HigherToposTheory.simplicialCover

universe u

namespace HigherToposTheory.WallBoundary

noncomputable section

variable {G : Type u} [Group G] {A X : SSet.{u}} (f : A ⟶ X) (α : X ⟶ BG G)

private theorem adjoint_comp_realizePairMap {P Q : SSetPair.{u}} {d : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow P) d) (g : P ⟶ Q) :
    RealizedRelativeDisk.adjoint (q ≫ realizePairMap g) = q.adjoint ≫ realizationSingularPair.map g := by
  apply MorphismProperty.Arrow.Hom.ext
  · simp only [RealizedRelativeDisk.adjoint_left]
    exact sSetTopAdj.homEquiv_naturality_right _ _
  · simp only [RealizedRelativeDisk.adjoint_right]
    exact sSetTopAdj.homEquiv_naturality_right _ _

private abbrev integralCoefficients : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)

/-- The integral characteristic class of the disk in the actual lifted pair, oriented
by the same simplex generator as the relative Hurewicz comparison. -/
def liftedDiskClass {d : ℕ}
    (q : RealizedRelativeDisk (realizedPairArrow (liftedMappingCylinderPair f α)) d) :
    (realizationSingularPair.obj (liftedMappingCylinderPair f α)).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) d :=
  SSetPair.homologyMap (C := AddCommGrpCat.{u}) q.adjoint integralCoefficients.{u} d
    ((RelativeDiskAttachment.diskTopHomologyIso d integralCoefficients.{u}).hom (ULift.up 1))

/-- First-nonzero relative Hurewicz gives disks in the actual lifted pair.
The pair isomorphism carries both the whole disk and its specified boundary. -/
theorem liftedDiskClass_surjective (m : ℕ) (hm : 0 < m)
    (hSource : SimplyConnectedSpace (RealizedMappingCylinder.sourceSubspace (map f α)))
    (hCylinder : PathConnectedSpace (toTop.obj (mappingCylinder (map f α))))
    (hLower : ∀ k < m, ∀ a : RealizedMappingCylinder.sourceSubspace (map f α),
      Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange (map f α) a))) :
    Function.Surjective (liftedDiskClass f α (d := m + 1)) := by
  intro y
  let e := mappingCylinderPairIso f α
  let H := SSetPair.homologyFunctor integralCoefficients.{u} (m + 1)
  let E := H.mapIso (realizationSingularPair.mapIso e)
  obtain ⟨q, hq⟩ := (firstNonzeroWallGeneration (map f α) hSource hCylinder m hm hLower).2 (E.hom y)
  refine ⟨q ≫ realizePairMap e.inv, ?_⟩
  unfold liftedDiskClass
  rw [adjoint_comp_realizePairMap, SSetPair.homologyMap_comp, CategoryTheory.comp_apply]
  change E.inv (SSetPair.homologyMap (C := AddCommGrpCat.{u})
    q.adjoint integralCoefficients.{u} (m + 1) _) = y
  exact (congrArg (fun x ↦ E.inv x) hq).trans (ConcreteCategory.congr_hom E.hom_inv_id y)

private abbrev forgetGroupRing (G : Type u) [Group G] :=
  forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}

/-- The normalized group-ring relative chains of the actual covered cylinder pair. -/
abbrev liftedCylinderRelativeChains :=
  cokernel (coverNormalizedChainComplexMap (cylLeft f) (cylProj f ≫ α))

private def forgetNormalizedCover {S : SSet.{u}} (β : S ⟶ BG G) :
    ((forgetGroupRing G).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (coverNormalizedChainComplex β) ≅
      (simplicialCover β).normalizedChainComplex integralCoefficients.{u} :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ by
    ext x
    rfl)

private theorem forgetNormalizedCover_naturality {S T : SSet.{u}} (g : S ⟶ T) (β : T ⟶ BG G) :
    ((forgetGroupRing G).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (coverNormalizedChainComplexMap g β) ≫ (forgetNormalizedCover β).hom =
      (forgetNormalizedCover (g ≫ β)).hom ≫
        SSet.normalizedChainComplexMap (map g β) integralCoefficients.{u} := by
  ext i x
  rfl

private def forgetRelativeCover {S T : SSet.{u}} (g : S ⟶ T) [Mono g]
    (β : T ⟶ BG G) {γ : S ⟶ BG G} (h : g ≫ β = γ) :
    ((forgetGroupRing G).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (cokernel (coverNormalizedChainComplexMap g β)) ≅
      (SSetPair.of (mapOver g h)).normalizedRelative integralCoefficients.{u} := by
  subst γ
  let R := integralCoefficients.{u}
  let F := (forgetGroupRing G).mapHomologicalComplex (ComplexShape.down ℕ)
  let i := coverNormalizedChainComplexMap g β
  have hi : map g β = mapOver g (rfl : g ≫ β = g ≫ β) := by
    ext n x
    rfl
  exact PreservesCokernel.iso F i ≪≫
    cokernel.mapIso _ _ (forgetNormalizedCover (g ≫ β)) (forgetNormalizedCover β)
      (forgetNormalizedCover_naturality g β) ≪≫
    eqToIso (congrArg (fun k ↦ cokernel (SSet.normalizedChainComplexMap k R)) hi)

/-- The underlying integral relative homology of the actual normalized group-ring
quotient is the integral homology of the realized singular pair of the lift.
The comparison uses the canonical cokernel, normalization, and realization maps. -/
def liftedCylinderRelativeHomologyIso (d : ℕ) :
    (forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}).obj
        ((liftedCylinderRelativeChains f α).homology d) ≅
      (realizationSingularPair.obj (liftedMappingCylinderPair f α)).homology
        (AddCommGrpCat.of (ULift.{u} ℤ)) d := by
  let U := forgetGroupRing G
  let F := U.mapHomologicalComplex (ComplexShape.down ℕ)
  let C := liftedCylinderRelativeChains f α
  let P := liftedMappingCylinderPair f α
  let R := integralCoefficients.{u}
  let e : F.obj C ≅ P.normalizedRelative R :=
    forgetRelativeCover (cylLeft f) (cylProj f ≫ α) (cylinderLeft_over f α)
  let h : U.obj (C.homology d) ≅ (F.obj C).homology d :=
    ((C.sc d).mapHomologyIso U).symm
  let hn := asIso (HomologicalComplex.homologyMap (P.toNormalizedRelative R) d)
  exact h ≪≫ (HomologicalComplex.homologyFunctor _ _ d).mapIso e ≪≫ hn.symm ≪≫
    (relativeSimplicialHomologyIsoSingularHomology R d).app P

/-- Choose actual lifted disks for a finite list of group-ring relative classes
and project them to the original map. In particular, if the list generates,
the lifted characteristic classes are the prescribed generators. -/
theorem exists_projectedWallDisks (m : ℕ) (hm : 0 < m)
    (hSource : SimplyConnectedSpace (RealizedMappingCylinder.sourceSubspace (map f α)))
    (hCylinder : PathConnectedSpace (toTop.obj (mappingCylinder (map f α))))
    (hLower : ∀ k < m, ∀ a : RealizedMappingCylinder.sourceSubspace (map f α),
      Subsingleton (RelHomotopySet (Fin k) (basedCylinderRange (map f α) a)))
    {r : ℕ} (classes : Fin r → (forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G))
      AddCommGrpCat.{u}).obj ((liftedCylinderRelativeChains f α).homology (m + 1))) :
    ∃ lift : Fin r → RealizedRelativeDisk (realizedPairArrow (liftedMappingCylinderPair f α))
        (m + 1),
      ∃ disks : Fin r → RealizedRelativeDisk (Arrow.mk (toTop.map f)) (m + 1),
        ∀ j, (liftedCylinderRelativeHomologyIso f α (m + 1)).inv (liftedDiskClass f α (lift j)) =
            classes j ∧
          disks j = projectLiftedDisk f α (lift j) := by
  let e := liftedCylinderRelativeHomologyIso f α (m + 1)
  have h (j : Fin r) :=
    liftedDiskClass_surjective f α m hm hSource hCylinder hLower (e.hom (classes j))
  let lift := fun j ↦ (h j).choose
  refine ⟨lift, fun j ↦ projectLiftedDisk f α (lift j), fun j ↦ ⟨?_, rfl⟩⟩
  exact (congrArg (fun x ↦ e.inv x) (h j).choose_spec).trans
    (ConcreteCategory.congr_hom e.hom_inv_id (classes j))

end

end HigherToposTheory.WallBoundary
