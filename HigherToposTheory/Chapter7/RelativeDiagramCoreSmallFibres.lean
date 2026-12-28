module

public import HigherToposTheory.Chapter7.CompactArrowCommaDegrees
public import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-! The actual relative-core fibres are essentially small when the original
Cartesian fibration has essentially small fibres. The same conclusion holds
for a right fibration of pointed values over the original index. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem small_standardSimplex (n : ℕ) :
    FunctorToTypes.Small.{u} (Δ[n] : SSet.{u + 1}) := by
  intro d
  let : Finite ((Δ[n] : SSet.{u + 1}).obj d) :=
    Finite.of_injective _ stdSimplex.objEquiv.injective
  infer_instance

/-- Smallness of the original strict fibre gives smallness of the strict
relative-core fibre in every small diagram shape. -/
theorem isEssentiallySmallSpace_relativeDiagramCoreFiber
    {E B K : SSet.{u + 1}} [B.Quasicategory] {q : E ⟶ B}
    (hq : IsCartesianFibration q) (hK : FunctorToTypes.Small.{u} K)
    (b : Δ[0] ⟶ B) (hb : IsEssentiallySmallQuasicategory.{u} (pullback q b)) :
    IsEssentiallySmallSpace.{u} (pullback (relativeDiagramCoreBase q K) b) := by
  let : InnerFibration q := hq.innerFibration
  let : (pullback q b).Quasicategory := quasicategory_of_innerFibration (pullback.snd q b)
  let : ((ihom K).obj (pullback q b)).Quasicategory := quasicategory_ihom _ _
  have h := essentiallySmall_ihom hK hb
  exact essentiallySmallSpace_iso (relativeDiagramCoreFiberIso hq K b).symm
    h.essentiallySmall_equivalenceCore

/-- For the actual classified Cartesian index, every standard simplex degree
has essentially small strict relative-core fibres in the original universe. -/
theorem isEssentiallySmallSpace_relativeDiagramCoreDegreeFiber_of_classified
    {E B : SSet.{u + 1}} [B.Quasicategory] {q : E ⟶ B}
    {χ : B ⟶ ambientOppositeCatInfinity.{u}} (hq : ClassifiesLargeCartesianFibration q χ)
    (n : ℕ) (b : Δ[0] ⟶ B) :
    IsEssentiallySmallSpace.{u} (pullback (relativeDiagramCoreBase q (Δ[n] : SSet.{u + 1})) b) := by
  exact isEssentiallySmallSpace_relativeDiagramCoreFiber hq.1 (small_standardSimplex n) b
    ((exists_classifiesLargeCartesianFibration_iff hq.1).1 ⟨χ, hq⟩ b)

set_option backward.isDefEq.respectTransparency false in
/-- An actual right fibration with small strict fibres over the indexed total returns
essentially small strict fibres of its composite over the base. -/
theorem isEssentiallySmallQuasicategory_comp_strictFiber_of_rightFibration
    {T E B : SSet.{u + 1}} [B.Quasicategory] {g : T ⟶ E} {q : E ⟶ B}
    (hg : IsRightFibration g) (hq : IsCartesianFibration q)
    (hSmall : ∀ x : E _⦋0⦌,
      IsEssentiallySmallSpace.{u} (pullback g (SSet.const x : Δ[0] ⟶ E)))
    (b : Δ[0] ⟶ B) (hb : IsEssentiallySmallQuasicategory.{u} (pullback q b)) :
    IsEssentiallySmallQuasicategory.{u} (pullback (g ≫ q) b) := by
  let : InnerFibration q := hq.innerFibration
  let : (pullback q b).Quasicategory := quasicategory_of_innerFibration (pullback.snd q b)
  let j := pullback.fst q b
  let a := pullback.snd g j
  have ha : IsRightFibration a := (isRightFibration_iff_rightFibrations _).2
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback g j)
      ((isRightFibration_iff_rightFibrations _).1 hg))
  have hPbSmall : IsEssentiallySmallQuasicategory.{u} (pullback g j) := by
    apply isEssentiallySmallQuasicategory_of_rightFibration ha hb
    intro z
    let v : Δ[0] ⟶ pullback q b := SSet.const z
    have hPb := ((IsPullback.of_hasPullback a v).flip.paste_vert
      (IsPullback.of_hasPullback g j).flip).flip
    rw [show v ≫ j = SSet.const (j.app (op ⦋0⦌) z) from SSet.const_comp z j] at hPb
    exact essentiallySmallSpace_iso hPb.isoPullback.symm (hSmall (j.app (op ⦋0⦌) z))
  let : InnerFibration a := ha.isCartesianFibration.innerFibration
  let : (pullback g j).Quasicategory := quasicategory_of_innerFibration a
  let : InnerFibration (g ≫ q) := (isCartesianFibration_comp hg.isCartesianFibration hq).innerFibration
  let : (pullback (g ≫ q) b).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (g ≫ q) b)
  have hPb := (IsPullback.of_hasPullback g j).paste_vert (IsPullback.of_hasPullback q b)
  exact essentiallySmall_of_categoricalEquivalence
    (categoricalEquivalences.of_isIso hPb.isoPullback.hom) hPbSmall

set_option backward.isDefEq.respectTransparency false in
/-- The actual right fibration obtained by reversing a pointed-spaces family
has essentially small strict fibres. -/
theorem isEssentiallySmallSpace_strictFiber_of_pointedClassifiedRightFibration
    {T E : SSet.{u + 1}} {g : T ⟶ E} (hg : IsRightFibration g)
    {a : T.op ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    {F : E.op ⟶ spaces.{u}}
    (hF : IsPullback a (opFunctor.map g) pointedSpacesProjection F) (x : E _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (pullback g (SSet.const x : Δ[0] ⟶ E)) := by
  let v : Δ[0] ⟶ E := SSet.const x
  let K := pullback g v
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  let b := opFunctor.map v ≫ F
  have hPb : IsPullback _ _ pointedSpacesProjection b :=
    ((IsPullback.of_hasPullback g v).map opFunctor).paste_horiz hF
  let e : K.op ≅ pullback b pointedSpacesProjection :=
    hPb.isoPullback ≪≫ pullbackSymmetry pointedSpacesProjection b
  have hK : FunctorToTypes.Small.{u} K := by
    intro d
    let : Small.{u} ((Δ[0] : SSet.{u + 1}).obj d) := small_standardSimplex 0 d
    let : Small.{u} ((Δ[0] : SSet.{u + 1}).op.obj d) :=
      small_of_injective SSet.opObjEquiv.injective
    let : Small.{u} ((pullback b pointedSpacesProjection).obj d) :=
      small_pointedSpacesPullback_degree b d
    exact small_of_injective (SSet.opObjEquiv.symm.trans (e.app d).toEquiv).injective
  let : (Δ[0] : SSet.{u + 1}).KanComplex := by
    apply (kanComplex_iff_hornFilling _).2
    intro n i a
    exact ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hKan : K.KanComplex :=
    kanComplex_pullback_of_rightFibrations g ((isRightFibration_iff_rightFibrations _).1 hg) v
  exact ⟨K, hK, hKan, 𝟙 _, simplicialGeometricWeakEquivalences.id_mem _⟩

/-- The strict degree-core fibres of the original pointed total are small at every
site vertex and standard simplex degree. -/
theorem isEssentiallySmallSpace_pointedRelativeDiagramCoreDegreeFiber
    {T E B : SSet.{u + 1}} [B.Quasicategory] {g : T ⟶ E} {q : E ⟶ B}
    {χ : B ⟶ ambientOppositeCatInfinity.{u}} (hq : ClassifiesLargeCartesianFibration q χ)
    (hg : IsRightFibration g)
    {a : T.op ⟶ simplicialUndercategory (onePointSpaceVertex.{u})}
    {F : E.op ⟶ spaces.{u}}
    (hF : IsPullback a (opFunctor.map g) pointedSpacesProjection F)
    (n : ℕ) (b : Δ[0] ⟶ B) :
    IsEssentiallySmallSpace.{u}
      (pullback (relativeDiagramCoreBase (g ≫ q) (Δ[n] : SSet.{u + 1})) b) := by
  refine isEssentiallySmallSpace_relativeDiagramCoreFiber
    (isCartesianFibration_comp hg.isCartesianFibration hq.1) (small_standardSimplex n) b ?_
  exact isEssentiallySmallQuasicategory_comp_strictFiber_of_rightFibration hg hq.1
    (isEssentiallySmallSpace_strictFiber_of_pointedClassifiedRightFibration hg hF) b
    ((exists_classifiesLargeCartesianFibration_iff hq.1).1 ⟨χ, hq⟩ b)

end
end HigherToposTheory
