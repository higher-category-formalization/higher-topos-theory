module

public import HigherToposTheory.Chapter7.DisjointEtaleComponentAugmentation
import HigherToposTheory.Chapter4.QuillenTheoremA
import all HigherToposTheory.Chapter7.HypercoverIndex
import all HigherToposTheory.Chapter7.VerdierMarkedIndex

/-! The actual augmentation identifies the untruncated classical diagram
with the constant discrete space on the original ordinary component index. -/

public noncomputable section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open HigherToposTheory.HypercoverIndex HigherToposTheory.VerdierClasses

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

set_option backward.isDefEq.respectTransparency false in
/-- The original component augmentation on the ordinary hypercover index.
Naturality uses representatives of the actual refinement classes. -/
@[expose] def classicalSchemeAugmentation :
    classicalSchemeComponentDiagram K ⟶
      (Functor.const _).obj (toKanHomotopyCategory.obj (discreteKan I).obj) where
  app a := toKanHomotopyCategory.map ((originalComponentAugmentation K).app (show OriginalHypercover K from a))
  naturality a b f := by
    let a' : OriginalHypercover K := a
    let b' : OriginalHypercover K := b
    obtain ⟨r, hr⟩ := componentMap_surjective a' b' f
    change componentMap r = f at hr
    rw [← hr, classicalSchemeComponentDiagram_refinement]
    change toKanHomotopyCategory.map ((originalSchemeComponents K).map r) ≫
      toKanHomotopyCategory.map ((originalComponentAugmentation K).app b') =
        toKanHomotopyCategory.map ((originalComponentAugmentation K).app a') ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp]
    exact congrArg (fun f ↦ toKanHomotopyCategory.map f)
      (((originalComponentAugmentation K).naturality r).trans (Category.comp_id _))

set_option backward.isDefEq.respectTransparency false in
theorem classicalSchemeAugmentation_isIso (a : ComponentCategory.{u} (OriginalHypercover K)) :
    IsIso ((classicalSchemeAugmentation K).app a) := by
  change IsIso (toKanHomotopyCategory.map
    ((originalComponentAugmentation K).app (show OriginalHypercover K from a)))
  rw [← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (originalComponentAugmentation_trivialKanFibration K (show OriginalHypercover K from a))

/-- The classical scheme-component diagram on the full original finite-disjoint
index is isomorphic to the constant finite discrete diagram. -/
@[expose] def classicalSchemeDiscreteIso :
    classicalSchemeComponentDiagram K ≅
      (Functor.const _).obj (toKanHomotopyCategory.obj (discreteKan I).obj) :=
  NatIso.ofComponents (fun a ↦
    letI := classicalSchemeAugmentation_isIso K a
    asIso ((classicalSchemeAugmentation K).app a))
    ((classicalSchemeAugmentation K).naturality ·)

theorem classicalSchemeDiscreteIso_hom_app (a : OriginalHypercover K) :
    (classicalSchemeDiscreteIso K).hom.app (of.{u} a) =
      toKanHomotopyCategory.map ((originalComponentAugmentation K).app a) :=
  rfl

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
