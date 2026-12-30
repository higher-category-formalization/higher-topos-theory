module
public import HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
public import HigherToposTheory.Chapter6.LTopRepresentableSheaves

import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import all HigherToposTheory.Chapter6.EtaleRepresentability.IdentityMark
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricAction
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChosenSection
import all HigherToposTheory.Chapter6.EtaleRepresentability.ComparisonArrow
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ChartPoints
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleRepresentability.NativeTarget
import all HigherToposTheory.Chapter5.AccKappaSubcategory
import all HigherToposTheory.Chapter6.EtaleRepresentability.JointChoice
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionSquareHelpers
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalSquare
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TautologicalRestriction
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Converse
import all HigherToposTheory.Chapter6.EtaleRepresentability.EvaluatedPoint

section
/-! HTT 6.3.5.25, pp. 630–631. Fix the section of the represented target
before forming its fiber. Keep the same geometric legs for all later tests. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleRepresentableUniversal
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk

/-- The comparison remaining after the choice of the represented fiber.
The section is the specified composite for the very same correction b
that occurs in the identity mark. -/
private def GenericGlobalContinuation25 : Prop :=
  ∀ {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})},
    IsUniversalLTopSheafMorphism α →
    ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
      (g₀ : Edge (rep hX) (edgeTgt α)) (hg₀ : IsIso (homMk g₀))
      (T : X _⦋0⦌) (ht : IsFinal X T)
      (i : mk₀ (lTopVertexOf hX) ≅ mk₀ (MarkDirect.slice hX T))
      (b : mk₀ (rep hX) ≅ mk₀ (rep hX)),
    JointCone.IdentityMark hX T ht i b →
    (∀ (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌), ∀ y,
      let point := fixedTargetPoint (α := α) hX T g₀ hg₀ v y
      let f := point.choose
      let e := point.choose_spec.choose
      ∃ iY : mk₀ (MarkDirect.slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅ mk₀ v,
        i.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e) →
    let : X.Quasicategory := hX.quasicategory
    let R := lTopSheafRestriction hX
    let htX := isFinal_smallToLargeSheavesObj hX ht
    let η := Edge.comp (correctedSection hX ht htX b) (g₀.map R)
    ∀ (d : EtaleFiberData α hX (smallToLargeSheavesObj X T) η) (f : X.Edge d.repObj T),
      homMk (correctedSection hX ht htX b) ≫ homMk (g₀.map R) = homMk η →
      IsRepresentableByEtaleMorphism (pasteRep25 hX f) →
      IsUniversalLTopSheafMorphism (pasteRep25 hX f) →
      IsRepresentableByEtaleMorphism α

end HigherToposTheory.EtaleGroupoidResolution

end

section
/-! HTT 6.3.5.25, pp. 630–631. Identify the terminal component of the
tautological chart over the chosen section and lift the fiber square.
The original marked point still determines the tests at every vertex. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk

/-- The remaining comparison uses the two Cartesian squares over the
same section. The legs and identity mark refer to the original g₀. -/
private def GenericEvaluatedComparison25 : Prop :=
  ∀ {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})},
    IsUniversalLTopSheafMorphism α →
    ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
      (g₀ : Edge (rep hX) (edgeTgt α)) (hg₀ : IsIso (homMk g₀))
      (T : X _⦋0⦌) (ht : IsFinal X T)
      (i : mk₀ (lTopVertexOf hX) ≅ mk₀ (MarkDirect.slice hX T))
      (b : mk₀ (rep hX) ≅ mk₀ (rep hX)),
    JointCone.IdentityMark hX T ht i b →
    (∀ (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌), ∀ y,
      let point := fixedTargetPoint (α := α) hX T g₀ hg₀ v y
      let f := point.choose
      let e := point.choose_spec.choose
      ∃ iY : mk₀ (MarkDirect.slice f.sourceTopos (f.inverseImage.app (op ⦋0⦌) T)) ≅ mk₀ v,
        i.hom ≫ homMk (MarkDirect.sliceEdge T f) ≫ iY.hom = homMk e) →
    let : X.Quasicategory := hX.quasicategory
    let R := lTopSheafRestriction hX
    let htX := isFinal_smallToLargeSheavesObj hX ht
    let η := Edge.comp (correctedSection hX ht htX b) (g₀.map R)
    ∀ (d : EtaleFiberData α hX (smallToLargeSheavesObj X T) η) (f : X.Edge d.repObj T),
      homMk (correctedSection hX ht htX b) ≫ homMk (g₀.map R) = homMk η →
      let ρ := pasteRep25 hX f
      IsRepresentableByEtaleMorphism ρ →
      IsUniversalLTopSheafMorphism ρ →
      let D := (largeSheaves.{u} X : SSet.{u + 2})
      ∀ (B : Edge (triangleVertex25 ρ) (triangleVertex25 α))
        (s' : functorHomotopyObj (pasteLeft25 f) ⟶ functorHomotopyObj (α ≫ R)),
        IsIso (homMk (B.map (arrowEndpoint _ 1))) →
        pasteChart25 hX f ≫ natTransWhiskerRight R rfl rfl (homMk B) = s' →
        IsCartesianHom (arrowEndpoint D 1) (pasteChart25 hX f) →
        IsCartesianHom (arrowEndpoint D 1) s' →
        eqToHom (congrArg HomotopyCategory.mk (triangleLeft25 f).symm) ≫
          evalNatTrans s' (stdSimplex.obj₀Equiv.symm 1) ≫
          eqToHom (congrArg (fun x ↦ HomotopyCategory.mk (R.app (op ⦋0⦌) x))
            (edge_δ_zero α).symm) = homMk η →
        IsRepresentableByEtaleMorphism α

/-- Only the lower edge used to lift the square changes coordinates.
Its composite with the terminal unit is the section already used for d. -/
private theorem genericContinuation25 (compare : GenericEvaluatedComparison25.{u}) :
    GenericGlobalContinuation25.{u} := by
  intro α hu X hX g₀ hg₀ T ht i b mark legs inst R htX η d f hη hr hρ
  obtain ⟨a, ha⟩ := SliceClassification.exists_homMk_eq (pasteUnit25 hX T)
  obtain ⟨_, g, _, _, hgi, hcomp, _⟩ := GenericPoint.atTaut hX ht b g₀ hg₀ a ha
  have hη' : homMk η = pasteUnit25 hX T ≫ (mapHomotopyCategory R).map (homMk g) := by
    rw [← ha, mapHomotopyCategory_map_homMk]
    exact (hcomp.trans hη).symm
  obtain ⟨B, s', h1, h, hc, hsCart, hs, _⟩ := genericJoin25 ht d f g hgi hη'
  exact compare (α := α) hu X hX g₀ hg₀ T ht i b mark legs d f hη hr hρ
    B s' h1 h hc hsCart hs

end HigherToposTheory.EtaleGroupoidResolution

end

section
open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.EtaleRepresentableUniversal
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly

/-- Keep the representing vertex and change only the embedding used to
present its sheaf. The comparison points from toSheaves to nativeEmbedding. -/
private theorem essImage_nativeEmbedding_of_representable
    (G : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌)
    (hG : IsRepresentableLTopSheaf ((functionSpaceVertexEquiv _ _).symm G.val)) :
    vertexImage25 nativeEmbedding (HomotopyCategory.mk G) := by
  obtain ⟨r, ⟨i⟩⟩ := essImage_toSheaves_of_representable G hG
  obtain ⟨j⟩ := nativeObjectIso r
  exact ⟨r, ⟨j.symm ≪≫ i⟩⟩

end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
/-! HTT 6.3.5.25, pp. 630–631. The global smallness hypothesis of .25
and the restriction hypothesis used in .15 each give the represented
fiber at the chosen section. From this point the comparison is common. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentableUniversal
open HigherToposTheory.EtaleGroupoidResolution
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly

set_option backward.isDefEq.respectTransparency false

variable {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}

/-- Fix the mark and the section before asking for a representing object.
Only the construction of the fiber data depends on the smallness input. -/
private theorem genericOfFiberProvider25 (finish : GenericGlobalContinuation25.{u})
    (hu : IsUniversalLTopSheafMorphism α)
    (target : vertexImage25 nativeEmbedding
      (HomotopyCategory.mk (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
    (provide : ∀ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
      {tX : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
      (_htX : IsFinal (largeSheaves.{u} X : SSet.{u + 2}) tX)
      (η : Edge tX ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))),
      Nonempty (EtaleFiberData α hX tX η)) :
    IsRepresentableByEtaleMorphism α := by
  obtain ⟨X, hX, g₀, hg₀⟩ := chooseNativeTarget (α := α) target
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨T, ht, _⟩ := finalTautTest26 hX
  obtain ⟨i, b, _, mark, legs⟩ := GeometricLeg.jointAtFixedPoint (α := α) hX T ht g₀ hg₀
  let R := lTopSheafRestriction hX
  let htX := isFinal_smallToLargeSheavesObj hX ht
  let η := Edge.comp (correctedSection hX ht htX b) (g₀.map R)
  have hη := HomotopyCategory.homMk_comp_homMk
    (Edge.compStruct (correctedSection hX ht htX b) (g₀.map R))
  obtain ⟨d⟩ := provide hX htX η
  obtain ⟨f⟩ := exists_edge_to_final ht d.repObj
  have hr := pasteRepresented25 hX f
  exact finish (α := α) hu X hX g₀ hg₀ T ht i b mark legs d f hη hr
    (universal_and_smallFibers_of_representableByEtaleMorphism hr).1

/-- HTT 6.3.5.25 with small homotopy fibers at every test topos. -/
private theorem genericOfGlobalFibers25 (finish : GenericGlobalContinuation25.{u})
    (hu : IsUniversalLTopSheafMorphism α)
    (small : HasEssentiallySmallFibersOnLTop.{u} α)
    (hG : IsRepresentableLTopSheaf ((functionSpaceVertexEquiv _ _).symm
      (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).val)) :
    IsRepresentableByEtaleMorphism α :=
  genericOfFiberProvider25 finish hu (essImage_nativeEmbedding_of_representable _ hG)
    (exists_etaleFiberData (α := α) small)

/-- The printed hypotheses of .25 with only the evaluated comparison left open. -/
private theorem printedOfEvaluatedComparison25 (compare : GenericEvaluatedComparison25.{u})
    (hu : IsUniversalLTopSheafMorphism α)
    (small : HasEssentiallySmallFibersOnLTop.{u} α)
    (hG : IsRepresentableLTopSheaf ((functionSpaceVertexEquiv _ _).symm
      (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).val)) :
    IsRepresentableByEtaleMorphism α :=
  genericOfGlobalFibers25 (genericContinuation25 compare) hu small hG

end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
/-! HTT 6.3.5.25, pp. 630–631. Test the lifted comparison at the
original marked points, with the same section that determined the fiber. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleRepresentableUniversal
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleGroupoidResolution

/-- The two Cartesian faces test the given comparison at each point of
the target, using the same section that determined the fiber. -/
private theorem genericEvaluatedComparison25 : GenericEvaluatedComparison25.{u} := by
  intro α hu X hX g₀ hg₀ T ht i b mark legs inst R htX η d f hη ρ hr hρ D B s' h1 h hc hsCart hs
  refine representedOfTerminalTests25 (ρ := ρ) (α := α) B hr h1 ?_
  exact genericPointTest25 (ρ := ρ) (α := α) (p := pasteLeft25 f)
    hX T ht g₀ hu hg₀ i b mark legs htX d hη B (pasteChart25 hX f) s' h hρ hc hsCart
    (triangleLeft25 f) hs

end HigherToposTheory.EtaleGroupoidResolution

namespace HigherToposTheory.EtaleRepresentabilityAssembly

open EtaleGroupoidResolution
open HigherToposTheory.EtaleRepresentabilityTransport

/-- HTT Lemma 6.3.5.25. A universal morphism of sheaves with representable
target and essentially small homotopy fibers at every test topos is represented
by an étale geometric morphism. -/
public theorem isRepresentableByEtaleMorphism_of_universal_smallFibers
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hu : IsUniversalLTopSheafMorphism α)
    (small : HasEssentiallySmallFibersOnLTop.{u} α)
    (hG : IsRepresentableLTopSheaf ((functionSpaceVertexEquiv _ _).symm
      (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).val)) :
    IsRepresentableByEtaleMorphism α :=
  printedOfEvaluatedComparison25 genericEvaluatedComparison25 hu small hG


end HigherToposTheory.EtaleRepresentabilityAssembly

end
