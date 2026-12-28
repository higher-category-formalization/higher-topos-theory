module

public import HigherToposTheory.Chapter7.CompactOpenInverseImageUnit
public import HigherToposTheory.Chapter7.MonotoneCollageCollapseUnit
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion

/-!
# The prescribed presheaf inverse-image unit

The strict section on the target opens and the monotone collapse give the
unit of the presheaf inverse-image adjunction. Evaluated on an original
target open, this unit is the literal mixed restriction to its preimage.
-/

public section

open CategoryTheory Opposite MonoidalClosed SSet TopCat TopologicalSpace
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.SpectralQuotientSheafDescent

open MonotoneCollage

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem strictIdentityUnit_component_class {A B : SSet.{u}} {s : A ⟶ B} {r : B ⟶ A}
    (hs : s ≫ r = 𝟙 A) (x : A _⦋0⦌) :
    homMk ((IrreducibleSpaceShape.strictIdentityUnit hs).component x) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) x)).symm := by
  let hx : (s ≫ r).app (op ⦋0⦌) x = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs _) x
  have he : (IrreducibleSpaceShape.strictIdentityUnit hs).component x = (Edge.id x).ofEq rfl hx.symm := by
    apply Edge.ext
    apply yonedaEquiv.symm.injective
    rw [AdjunctionUnitTransformation.component_yoneda]
    have h := CartesianMonoidalCategory.lift_fst (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))
    change _ = yonedaEquiv.symm (Edge.id x).edge
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
    exact h
  rw [he]
  have hid {b : A _⦋0⦌} (h : x = b) :
      homMk ((Edge.id x).ofEq rfl h) = eqToHom (congrArg HomotopyCategory.mk h) := by
    subst b
    exact HomotopyCategory.homMk_id x
  exact hid hx.symm

set_option backward.isDefEq.respectTransparency false in
private theorem strictIdentityUnit_isUnit {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {s : A ⟶ B} {r : B ⟶ A} (hs : s ≫ r = 𝟙 A)
    (hadj : IsQuasicategoryLeftAdjoint s r) :
    (IrreducibleSpaceShape.strictIdentityUnit hs).IsUnit := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation s r).1 hadj
  apply hadj.isUnit_of_bijective_component_comp
  intro x y
  rw [strictIdentityUnit_component_class]
  have hfun : hoFunctor.map s ≫ hoFunctor.map r = 𝟙 (hoFunctor.obj A) := by
    rw [← hoFunctor.map_comp, hs, hoFunctor.map_id]
  have hcat : mapHomotopyCategory s ⋙ mapHomotopyCategory r = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor hfun
  refine CoveringSievePlus.strictSection_map_bijective _ _ hcat (CoveringSievePlus.hoUnit η)
    (HomotopyCategory.mk x) ?_ (HomotopyCategory.mk y)
  intro z
  obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  rw [CoveringSievePlus.hoUnit_app]
  exact η.bijective_component_comp hη x z

variable {X Y : TopCat.{u + 1}} [Small.{u} X] [Small.{u} Y] (p : X ⟶ Y)

private abbrev f := preimageOpens p.hom
private abbrev preSource := (MonoidalClosed.pre (nerveMap (sourceOrderHom (f p)).monotone.functor.op)).app spaces.{u}
private abbrev preCollapse := (MonoidalClosed.pre (collapseNerve (f p))).app spaces.{u}
abbrev prePreimage := (MonoidalClosed.pre (nerveMap (preimageOpens p.hom).monotone.functor.op)).app spaces.{u}

omit [Small.{u} X] [Small.{u} Y] in
private theorem preCollapse_comp_preSource : preCollapse p ≫ preSource p = prePreimage p := by
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  rfl

private def presheafCompositeUnit :
    AdjunctionUnitTransformation (presheafInverseImage p) (preCollapse p ≫ preSource p) := by
  let W := (collapsePrecompositionUnit (f p) spaces.{u}).whiskered
    (preimageCollageExtension p) (preSource p)
  exact simplicialHomotopyOfCylinder W.h (W.h₀.trans (preimageCollageExtension_comp_source p)) W.h₁

set_option backward.isDefEq.respectTransparency false in
private theorem presheafCompositeUnit_isUnit : (presheafCompositeUnit p).IsUnit := by
  let : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (MonotoneCollage (f p))ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let E := preimageCollageExtension p
  let η := collapsePrecompositionUnit (f p) spaces.{u}
  have h := strictIdentityUnit_isUnit
    (preimageCollageExtension_comp_source p) (preimageCollageExtension_isLeftAdjoint p)
  refine h.comp (collapsePrecompositionUnit_isUnit (f p) spaces.{u}) (presheafCompositeUnit p) fun x ↦ ?_
  rw [strictIdentityUnit_component_class]
  have he :
      ((η.component (E.app (op ⦋0⦌) x)).map (preSource p)).edge =
        ((presheafCompositeUnit p).component x).edge :=
    (η.whiskered_component E (preSource p) x).symm
  simpa only [eqToHom_refl, Category.comp_id] using
    eqToHom_homMk_eqToHom _ _ he _ rfl

/-- The unit obtained directly from the literal mixed restrictions. -/
def prescribedPresheafInverseImageUnit :
    AdjunctionUnitTransformation (presheafInverseImage p) (prePreimage p) :=
  (presheafCompositeUnit p).ofEqRight (preCollapse_comp_preSource p)

/-- The mixed restriction transformation is the unit for the presheaf
inverse image and precomposition with inverse images of opens. -/
theorem prescribedPresheafInverseImageUnit_isUnit :
    (prescribedPresheafInverseImageUnit p).IsUnit :=
  (presheafCompositeUnit_isUnit p).ofEqRight _

set_option backward.isDefEq.respectTransparency false in
/-- At an original target open, the unit is the mixed arrow of the preimage
collage evaluated by the pointwise left Kan extension. -/
theorem prescribedPresheafInverseImageUnit_eval
    (B : ((ihom (nerve (Opens Y)ᵒᵖ)).obj spaces.{u}) _⦋0⦌) (V : Opens Y) :
    (((prescribedPresheafInverseImageUnit p).component B).map
      (evalAtVertex (posetOpVertex V) spaces.{u})).edge =
      ((nerve.edgeMk ((homOfLE (target_le_source.2 (le_refl ((preimageOpens p.hom) V)))).op)).map
        ((functionSpaceVertexEquiv _ spaces.{u}).symm
          ((preimageCollageExtension p).app (op ⦋0⦌) B))).edge := by
  let E := preimageCollageExtension p
  let G := (functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) B)
  let η := collapsePrecompositionUnit (f p) spaces.{u}
  have he :
      ((prescribedPresheafInverseImageUnit p).component B).edge =
        ((η.component (E.app (op ⦋0⦌) B)).map (preSource p)).edge := by
    change (Edge.ofSimplicialObjectHomotopy
      (η.whiskered E (preSource p)).toSimplicialObjectHomotopy B).edge = _
    exact η.whiskered_component E (preSource p) B
  have hG : E.app (op ⦋0⦌) B = functionSpaceVertexEquiv _ spaces.{u} G :=
    (Equiv.apply_symm_apply _ _).symm
  rw [Edge.map_edge, he, hG, Edge.map_edge]
  have hv : preSource p ≫ evalAtVertex (posetOpVertex V) spaces.{u} =
      evalAtVertex (posetOpVertex (source (f := f p) V)) spaces.{u} := by
    unfold preSource
    rw [evalAtVertex_pre]
    congr 1
  change ((preSource p ≫ evalAtVertex (posetOpVertex V) spaces.{u}).app (op ⦋1⦌))
    (η.component (functionSpaceVertexEquiv _ spaces.{u} G)).edge = _
  rw [hv]
  exact collapsePrecompositionUnit_evalSource (f p) G V

end

end HigherToposTheory.SpectralQuotientSheafDescent
