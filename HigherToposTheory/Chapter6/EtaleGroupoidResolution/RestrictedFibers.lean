module

import all HigherToposTheory.Chapter6.EtaleRepresentability.NativeTarget
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleRepresentability.Representability
import all HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves
import all HigherToposTheory.Chapter6.SmallSheavesOnTopos
import all HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import all HigherToposTheory.Chapter6.YonedaPointClasses
import HigherToposTheory.Chapter6.EtaleGroupoidResolution
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter6.LTopRTopDuality

/-! HTT 6.3.5.15, pp. 633–635. Apply the comparison of Lemma 6.3.5.25
with the small fibers of the restricted sheaf maps at the specified section. -/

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

open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.RepresentableToposSheaves

namespace HigherToposTheory.EtaleGroupoidResolution
open EtaleRepresentableUniversal

/-- The single arrow-level conclusion of HTT 6.3.5.25, with the target
represented up to equivalence through the embedding used in the resolution. -/
private def NativeEtaleRepresentability : Prop :=
  ∀ {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})},
    IsUniversalLTopSheafMorphism.{u} α →
    HasEssentiallySmallLTopSheafFibers.{u} α →
    essImageProperty nativeEmbedding
      (HomotopyCategory.mk (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) →
    IsRepresentableByEtaleMorphism α

end HigherToposTheory.EtaleGroupoidResolution

namespace HigherToposTheory.EtaleRepresentabilityAssembly

set_option backward.isDefEq.respectTransparency false
local notation "mk₀" => SSet.HomotopyCategory.mk

variable {X : SSet.{u+1}}
variable {α : (Δ[1] : SSet.{u+2}) ⟶ (lTopSheaves.{u} : SSet.{u+2})}

/-- The downstream resolution asks for small fibres on every slice restriction.
Use that hypothesis at the evaluating object itself. -/
private theorem restrictedFiberData
    (hSmall : HasEssentiallySmallLTopSheafFibers.{u} α)
    (hX : IsInfinityTopos.{u,u+1} X)
    {tX : (largeSheaves.{u} X : SSet.{u+2}) _⦋0⦌}
    (htX : IsFinal (largeSheaves.{u} X : SSet.{u+2}) tX)
    (η : Edge tX ((lTopSheafRestriction hX).app (op ⦋0⦌) (edgeTgt α))) :
    Nonempty (EtaleFiberData α hX tX η) := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨W, sq, p, v, hPb, hSides⟩ := exists_fiberPullbackSquare α hX η
  obtain ⟨U, ⟨eW⟩⟩ := exists_representingObject_of_essentiallySmall_largeSheaf hX W (by
    intro x
    let ev := evalLargeSheaf.{u} X x
    have hp := isPullbackSquare_comp_evalLargeSheaf X x hPb
    have hs := isSquareWithSides_postcomp ev hSides
    have hfin := isEssentiallySmallSpace_of_isFinal_spaces (isFinal_evalLargeSheaf X x htX)
    let e := (lTopEdgeRestricted α hX).map ev
    let f := presheaves.valueEdge ((Edge.mk' (SSet.yonedaEquiv α)).map
      (lTopSheafRestriction hX ≫ (largeSheaves.{u} X).ι)) x
    have transport : ∀ {a b a' b' : spaces.{u+1} _⦋0⦌} (g : Edge a b) (g' : Edge a' b'),
        g.edge = g'.edge →
        (∀ y, HasEssentiallySmallFiberAt.{u} (spacesHom g').hom y) →
        ∀ y, HasEssentiallySmallFiberAt.{u} (spacesHom g).hom y := by
      intro a b a' b' g g' he
      obtain rfl : a = a' := g.src_eq.symm.trans ((congrArg (spaces.δ 1) he).trans g'.src_eq)
      obtain rfl : b = b' := g.tgt_eq.symm.trans ((congrArg (spaces.δ 0) he).trans g'.tgt_eq)
      rw [Edge.ext he]
      exact id
    exact hp.isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt hs hfin
      (fun _ ↦ transport e f rfl (hSmall hX x) _))
  obtain ⟨δX, hδX⟩ := exists_edge_of_homotopyCategory_hom eW.inv
  obtain ⟨rep⟩ := nonempty_corepresentableBy_of_iso_smallToLargeSheaves.{u} eW
  refine ⟨⟨W, sq, p, v, hPb, hSides, U, δX, hδX.symm ▸ eW.isIso_inv,
    rep.homEquiv (𝟙 _), fun B ↦ ?_⟩⟩
  convert (rep.homEquiv (Y := mk₀ B)).bijective using 1
  funext k
  rw [← rep.homEquiv_comp, Category.id_comp]

/-- Apply the common construction to the restricted fibers supplied by .15. -/
private theorem genericOfRestrictedFibers25 (finish : GenericGlobalContinuation25.{u}) :
    NativeEtaleRepresentability.{u} := by
  intro α hu small target
  refine genericOfFiberProvider25 finish hu target ?_
  intro X hX tX htX η
  exact restrictedFiberData (α := α) small hX htX η

/-- The same comparison supplies the native criterion used twice in .15. -/
private theorem nativeViaFiberProvider25 (compare : GenericEvaluatedComparison25.{u}) :
    NativeEtaleRepresentability.{u} :=
  genericOfRestrictedFibers25 (genericContinuation25 compare)

private theorem forResolution : NativeEtaleRepresentability.{u} :=
  nativeViaFiberProvider25 genericEvaluatedComparison25

end HigherToposTheory.EtaleRepresentabilityAssembly
