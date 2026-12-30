module

public import HigherToposTheory.Chapter5.DiagramLinks
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
public import HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor
import HigherToposTheory.Chapter7.ToposShape.CoherentShapeComparison
public import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
public import HigherToposTheory.Chapter7.ToposShape.RepresentableSliceShape
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Shapes and universal arrows for a diagram of slices of spaces

At each space the shape of its slice topos is the canonical representable pro-space.
A family of final vertices in the right commas of the shape functor, projecting to
the actual slices, then gives universal arrows over an entire diagram of spaces.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The canonical representable embedding lifted to the universe of `coherentShapeFunctor`. -/
@[expose] def spacesToProSpacesLifted : spacesLifted.{u} ⟶ proSpacesLifted.{u} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map spacesToProSpaces.{u}

private abbrev corepresentableSpaceFun (K : spaces.{u} _⦋0⦌) : spaces.{u} ⟶ spaces.{u} :=
  (functionSpaceVertexEquiv _ _).symm
    (spacesCorepresentableFamily.{u}.app (op ⦋0⦌) (opObjEquiv.symm K))

private theorem areHomotopic_ulift_corepresentableSpaceFun_spacesValueUniverseLift
    (K : spaces.{u} _⦋0⦌) :
    AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map (corepresentableSpaceFun K) ≫
      spacesValueUniverseLift.{u}) (printedCovariantYonedaRestriction K) := by
  simpa only [IsCorepresentedInSmallSpaces, Equiv.apply_symm_apply] using
    spacesCorepresentableFamily_corepresented (opObjEquiv.symm K)

private theorem isProSpace_corepresentableSpaceFun (K : spaces.{u} _⦋0⦌) :
    IsProSpace (corepresentableSpaceFun K) :=
  isProSpace_of_corepresentedInSmallSpaces
    (areHomotopic_ulift_corepresentableSpaceFun_spacesValueUniverseLift K)

/-- The shape of the slice over a space agrees with its canonical representable pro-space. -/
theorem nonempty_toposShape_spaceSliceMorphism_iso (K : spaces.{u} _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (toposShape (spaceSliceMorphism K)) ≅
      HomotopyCategory.mk (spacesToProSpaces.{u}.app (op ⦋0⦌) K)) := by
  rw [spacesToProSpaces_vertex]
  refine (nonempty_proVertex_iso_iff (isProSpace_corepresentableSpaceFun K)
    (isProSpace_shapeFunctor (spaceSliceMorphism K))).2
    ((areHomotopic_iff_nonempty_iso _ _).1 ?_)
  exact areHomotopic_of_uliftFunctor_map
    (ColimitCompletion.areHomotopic_of_comp_isFullyFaithful spacesValueUniverseLift_isFullyFaithful
      ((areHomotopic_ulift_corepresentableSpaceFun_spacesValueUniverseLift K).trans
        (isCorepresentedInSmallSpaces_spaceSliceShape K).symm))

/-- `coherentShapeFunctor` sends `spaceSliceVertex K` to a pro-space equivalent to
`spacesToProSpacesLifted K`. -/
theorem nonempty_coherentShapeFunctor_spaceSliceVertex_iso (K : spaces.{u} _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (coherentShapeFunctor.{u}.app (op ⦋0⦌) (spaceSliceVertex K)) ≅
      HomotopyCategory.mk (spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K))) := by
  obtain ⟨e1⟩ := nonempty_coherentShapeFunctor_obj_iso (spaceSliceMorphism K)
  obtain ⟨e2⟩ := nonempty_toposShape_spaceSliceMorphism_iso K
  let uF := homotopyCategoryULiftUp.{u + 2} proSpaces.{u}
  exact ⟨((homotopyCategoryULiftEquivalence.{u + 2} proSpaces.{u}).unitIso.app
      (HomotopyCategory.mk (coherentShapeFunctor.{u}.app (op ⦋0⦌) (spaceSliceVertex K)))) ≪≫
    uF.mapIso (e1 ≪≫ e2)⟩

/-- Each fixed-space right comma has a final vertex projecting to the actual slice topos. -/
abbrev FixedSliceRepresentability : Prop :=
  ∀ K : spaces.{u} _⦋0⦌,
    let y := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
    let b : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u} := SSet.const y
    let p := simplicialOvercategoryProjection b
    ∃ z : (pullback p coherentShapeFunctor.{u}) _⦋0⦌,
      (pullback.snd p coherentShapeFunctor.{u}).app (op ⦋0⦌) z = spaceSliceVertex K ∧ IsFinal _ z

/-- A coherent family of universal arrows from the shapes of the slice topoi to the
representables of the given diagram of spaces. -/
structure RepresentableSliceArrowFamily {A : SSet.{u + 2}} (d : A ⟶ spacesLifted.{u}) where
  arrows : A ⟶ arrowsFrom coherentShapeFunctor.{u}
  target : arrows ≫ arrowsFromTarget coherentShapeFunctor.{u} = d ≫ spacesToProSpacesLifted.{u}
  universal (a : A _⦋0⦌) :
    IsFiberFinal (arrowsFromTarget coherentShapeFunctor.{u}) (arrows.app (op ⦋0⦌) a)

namespace RepresentableSliceArrowFamily

variable {A : SSet.{u + 2}} {d : A ⟶ spacesLifted.{u}}

/-- The source diagram of topoi of the universal arrows. -/
@[expose] def sliceDiagram (W : RepresentableSliceArrowFamily d) : A ⟶ (rTop.{u} : SSet.{u + 2}) :=
  W.arrows ≫ pullback.snd _ _

/-- The slice diagram is the source projection of the chosen universal arrows. -/
theorem sliceDiagram_eq (W : RepresentableSliceArrowFamily d) :
    W.sliceDiagram = W.arrows ≫ pullback.snd (arrowEndpoint proSpacesLifted.{u} 0) coherentShapeFunctor.{u} :=
  rfl

/-- Every stage of the source diagram is equivalent to the slice over the corresponding space. -/
theorem nonempty_stage_iso (hK : FixedSliceRepresentability.{u})
    (W : RepresentableSliceArrowFamily d) (a : A _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (W.sliceDiagram.app (op ⦋0⦌) a) ≅
      HomotopyCategory.mk (spaceSliceVertex (d.app (op ⦋0⦌) a).down)) := by
  let K := (d.app (op ⦋0⦌) a).down
  let y := spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (ULift.up K)
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have ht : (arrowsFromTarget coherentShapeFunctor.{u}).app (op ⦋0⦌)
      (W.arrows.app (op ⦋0⦌) a) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app W.target (op ⦋0⦌)) a
  obtain ⟨z, hz, hf⟩ := hK K
  obtain ⟨e⟩ := nonempty_iso_arrowSource_of_finalRelativeLink coherentShapeFunctor.{u}
    ht (W.universal a) (z := z) hf
  exact ⟨e ≪≫ eqToIso (congrArg HomotopyCategory.mk hz)⟩

/-- The family supplies a single cylinder from the shapes of the source diagram
to the canonical representable diagram. -/
def counit (W : RepresentableSliceArrowFamily d) :
    SSet.Homotopy (W.sliceDiagram ≫ coherentShapeFunctor.{u}) (d ≫ spacesToProSpacesLifted.{u}) := by
  let a := W.arrows ≫ pullback.fst (arrowEndpoint proSpacesLifted.{u} 0) coherentShapeFunctor.{u}
  refine simplicialHomotopyOfCylinder ((β_ A (Δ[1] : SSet.{u + 2})).hom ≫ uncurry a) ?_ ?_
  · rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    dsimp only [a, sliceDiagram]
    rw [Category.assoc, pullback.condition, Category.assoc]
  · rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    exact (Category.assoc _ _ _).trans W.target

end RepresentableSliceArrowFamily

/-- The fixed-space representability theorems give universal arrows coherently on a whole diagram. -/
theorem exists_representableSliceArrowFamily (h : FixedSliceRepresentability.{u})
    {A : SSet.{u + 2}} (d : A ⟶ spacesLifted.{u}) :
    Nonempty (RepresentableSliceArrowFamily d) := by
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨k, hk, hu⟩ := exists_arrowFamily_of_finalRelativeLinks
    coherentShapeFunctor.{u} (d ≫ spacesToProSpacesLifted.{u}) (fun a ↦ by
      let K := (d.app (op ⦋0⦌) a).down
      have hK : ULift.up K = d.app (op ⦋0⦌) a := rfl
      change ∃ z : (PointwiseKanExtension.relativeLink coherentShapeFunctor.{u}
        (SSet.const (spacesToProSpacesLifted.{u}.app (op ⦋0⦌) (d.app (op ⦋0⦌) a)))) _⦋0⦌,
        IsFinal _ z
      rw [← hK]
      obtain ⟨z, _, hz⟩ := h K
      exact ⟨z, hz⟩)
  exact ⟨⟨k, hk, hu⟩⟩

end

end HigherToposTheory.ToposShape
