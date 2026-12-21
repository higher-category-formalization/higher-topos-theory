module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter2.CoherentNerveRightMapping
public import LeanFormalizations.Quasicategories.FilteredUniverse
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport

/-!
# Right mapping spaces when the enrichment has a smaller universe

[HTT Proposition 2.2.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=96)
identifies the actual right mapping space with the Q-singular complex of
the enriched Hom. In the category of spaces, the enriched Homs live one
universe below the objects. Lifting the enrichment leaves the nerve
simplices unchanged up to the ordinal-thickening comparison, and the
common-universe mapping-space isomorphism then applies.
-/

public section

open CategoryTheory EnrichedCategory Opposite SimplicialThickening MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev liftSSet := SSet.uliftFunctor.{v, u}

/-- The simplicial category obtained by lifting the Hom objects, with the same objects. -/
abbrev simplicialEnrichmentULift (C : Type (max u v)) [EnrichedCategory SSet.{u} C] :
    SmallSimplicialCategory.{max u v} :=
  EnrichedCat.of SSet.{max u v} (TransportEnrichment (SSet.uliftFunctor.{v, u}) C)

variable (C : Type (max u v)) [Category.{u} C] [SimplicialCategory C]

private def ordinalObjectEquiv (n : ℕ) :
    TransportEnrichment (liftSSet.{u, v}) (SimplicialThickening (ULift.{u} (Fin (n + 1)))) ≃
      SimplicialThickening (ULift.{max u v} (Fin (n + 1))) where
  toFun x := ⟨⟨x.as.down⟩⟩
  invFun x := ⟨⟨x.as.down⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def nerveSimplexEquiv (d : SimplexCategoryᵒᵖ) :
    ((simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, v} C)).obj d) ≃ (SimplicialNerve C).obj d :=
  (EnrichedFunctor.precompEquiv (C := TransportEnrichment SSet.uliftFunctor.{v, u} C)
    (uliftOrdinalEnrichedFunctor.{u, v} d.unop.len)
    (ordinalObjectEquiv d.unop.len) (fun _ ↦ rfl)
    (fun x y ↦ by
      change IsIso (uliftOrdinalHomIso.{u, v} d.unop.len x.as.down y.as.down).hom
      infer_instance)).trans
    (enrichedFunctorTransportEquiv (liftSSet.{u, v}) fullyFaithfulSSetULift).symm

set_option backward.isDefEq.respectTransparency false in
private theorem nerveSimplexEquiv_transport (d : SimplexCategoryᵒᵖ)
    (a : (simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, v} C)).obj d) :
    enrichedFunctorTransport (liftSSet.{u, v}) (nerveSimplexEquiv C d a) =
      (uliftOrdinalEnrichedFunctor.{u, v} d.unop.len).comp _ a := by
  let E := enrichedFunctorTransportEquiv (liftSSet.{u, v}) fullyFaithfulSSetULift
    (C := SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (D := C)
  change E (E.symm _) = _
  rw [Equiv.apply_symm_apply, EnrichedFunctor.precompEquiv_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Lifting the enrichment of a simplicial category to its object universe
preserves the actual simplicial nerve. The forward map precomposes each
simplex with the lifted ordinal comparison and descends its Hom maps. -/
def simplicialNerveEnrichmentULiftIso :
    simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, v} C) ≅ SimplicialNerve C := by
  refine NatIso.ofComponents (fun d ↦ (nerveSimplexEquiv C d).toIso) ?_
  intro d e f
  apply ConcreteCategory.hom_ext
  intro G
  let E := enrichedFunctorTransportEquiv (liftSSet.{u, v}) fullyFaithfulSSetULift
    (C := SimplicialThickening (ULift.{u} (Fin (e.unop.len + 1)))) (D := C)
  apply E.injective
  change enrichedFunctorTransport (liftSSet.{u, v}) (nerveSimplexEquiv C e
      ((SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp _ G)) =
    enrichedFunctorTransport (liftSSet.{u, v})
      ((SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp _ (nerveSimplexEquiv C d G))
  rw [enrichedFunctorTransport_comp (liftSSet.{u, v})
    (SimplicialThickening.functor f.unop.toOrderHom.uliftMap) (nerveSimplexEquiv C d G)]
  rw [nerveSimplexEquiv_transport, nerveSimplexEquiv_transport,
    ← EnrichedFunctor.comp_assoc, ← EnrichedFunctor.comp_assoc,
    uliftOrdinalEnrichedFunctor_naturality]

/-- The nerve comparison preserves the object specified by a vertex. -/
theorem simplicialNerveEnrichmentULiftIso_vertex
    (x : (simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, v} C)) _⦋0⦌) :
    simplicialNerveVertexEquiv C ((simplicialNerveEnrichmentULiftIso.{u, v} C).hom.app (op ⦋0⦌) x) =
      coherentNerveVertexEquiv (simplicialEnrichmentULift.{u, v} C) x := by
  rw [coherentNerveVertexEquiv_eval]
  change (nerveSimplexEquiv C (op ⦋0⦌) x).obj ⟨⟨0⟩⟩ = x.obj ⟨⟨0⟩⟩
  exact congrArg (fun F ↦ F.obj ⟨⟨0⟩⟩) (nerveSimplexEquiv_transport C (op ⦋0⦌) x)

section EnrichedNaturality

variable (B : Type (max u v)) [EnrichedCategory SSet.{u} B]

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of simplices by the original enriched functor. -/
@[expose] def simplicialNerveMapOfEnrichedFunctor {D : Type (max u v)} [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} B D) : SimplicialNerve (ForgetEnrichment SSet.{u} B) ⟶
      SimplicialNerve (ForgetEnrichment SSet.{u} D) where
  app n := ↾fun s ↦ s.comp SSet.{u} F
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact EnrichedFunctor.comp_assoc _ _ _

/-- The functor induced by lifting the simplicial enrichment. -/
abbrev simplicialEnrichmentULiftMap {D : Type (max u v)} [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} B D) :
    simplicialEnrichmentULift.{u, v} B ⟶ simplicialEnrichmentULift.{u, v} D :=
  enrichedFunctorTransport (SSet.uliftFunctor.{v, u}) (C := B) (D := D) F

set_option backward.isDefEq.respectTransparency false in
/-- The ordinal-thickening comparison commutes with postcomposition. -/
theorem simplicialNerveEnrichmentULiftIso_naturality {D : Type (max u v)}
    [EnrichedCategory SSet.{u} D] (F : EnrichedFunctor SSet.{u} B D) :
    simplicialNerveFunctor.map (simplicialEnrichmentULiftMap B F) ≫
      (simplicialNerveEnrichmentULiftIso.{u, v} (ForgetEnrichment SSet.{u} D)).hom =
    (simplicialNerveEnrichmentULiftIso.{u, v} (ForgetEnrichment SSet.{u} B)).hom ≫
      simplicialNerveMapOfEnrichedFunctor B F := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply (enrichedFunctorTransportEquiv (liftSSet.{u, v}) fullyFaithfulSSetULift).injective
  change enrichedFunctorTransport (liftSSet.{u, v}) (nerveSimplexEquiv (ForgetEnrichment SSet.{u} D) n
      (s.comp SSet.{max u v} (simplicialEnrichmentULiftMap B F))) =
    enrichedFunctorTransport (liftSSet.{u, v}) ((nerveSimplexEquiv (ForgetEnrichment SSet.{u} B) n s).comp SSet.{u} F)
  rw [enrichedFunctorTransport_comp, nerveSimplexEquiv_transport, nerveSimplexEquiv_transport]
  exact EnrichedFunctor.comp_assoc _ _ _ |>.symm

end EnrichedNaturality

private theorem isIso_rightMappingSpaceMap_of_iso {S T : SSet.{u}} (e : S ≅ T)
    (x y : S _⦋0⦌) : IsIso (rightMappingSpaceMap e.hom x y) := by
  apply isIso_of_yoneda_map_bijective
  intro A
  let B := simplicialJoin A (Δ[0] : SSet.{u})
  let x' := e.hom.app (op ⦋0⦌) x
  let y' := e.hom.app (op ⦋0⦌) y
  let F := Iso.homCongr (Iso.refl B) e
  have h (g : B ⟶ S) :
      (simplicialJoinInl A Δ[0] ≫ g = SSet.const x ∧
        simplicialJoinInr A Δ[0] ≫ g = SSet.const y) ↔
        (simplicialJoinInl A Δ[0] ≫ F g = SSet.const x' ∧
          simplicialJoinInr A Δ[0] ≫ F g = SSet.const y') := by
    change _ ↔ (simplicialJoinInl A Δ[0] ≫ (g ≫ e.hom) = SSet.const x' ∧
      simplicialJoinInr A Δ[0] ≫ (g ≫ e.hom) = SSet.const y')
    simp only [x', y', ← SSet.const_comp, ← Category.assoc, cancel_mono]
  let E := (rightMappingSpaceHomEquiv A x y).trans
    ((F.subtypeEquiv h).trans (rightMappingSpaceHomEquiv A x' y').symm)
  have hE (g : A ⟶ rightMappingSpace x y) : E g = g ≫ rightMappingSpaceMap e.hom x y := by
    apply (rightMappingSpaceHomEquiv A x' y').injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv]
    dsimp only [E, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← funext hE]
  exact E.bijective

/-- The comparison of nerves takes the vertex of a lifted object to the
vertex of the original object. -/
theorem simplicialNerveEnrichmentULiftIso_ofObjects (X : C) :
    (simplicialNerveEnrichmentULiftIso.{u, v} C).hom.app (op ⦋0⦌)
        ((coherentNerveVertexEquiv (simplicialEnrichmentULift.{u, v} C)).symm X) =
      (simplicialNerveVertexEquiv C).symm X :=
  (simplicialNerveVertexEquiv C).eq_symm_apply.mpr
    ((simplicialNerveEnrichmentULiftIso_vertex C _).trans (Equiv.apply_symm_apply _ _))

/-- The actual right mapping space is the Q-singular complex of the lifted
enriched Hom, even when the object and Hom universes differ. -/
def simplicialNerveRightMappingULiftIso (X Y : C) :
    rightMappingSpace ((simplicialNerveVertexEquiv C).symm X)
      ((simplicialNerveVertexEquiv C).symm Y) ≅
    (rightMappingSingular coherentRealizationObjectsIso).obj
      ((SSet.uliftFunctor.{v, u}).obj (X ⟶[SSet.{u}] Y)) := by
  let D := simplicialEnrichmentULift.{u, v} C
  let x := (coherentNerveVertexEquiv D).symm X
  let y := (coherentNerveVertexEquiv D).symm Y
  let e := simplicialNerveEnrichmentULiftIso.{u, v} C
  have hx : e.hom.app (op ⦋0⦌) x = (simplicialNerveVertexEquiv C).symm X :=
    (simplicialNerveVertexEquiv C).eq_symm_apply.mpr
      ((simplicialNerveEnrichmentULiftIso_vertex C x).trans (Equiv.apply_symm_apply _ _))
  have hy : e.hom.app (op ⦋0⦌) y = (simplicialNerveVertexEquiv C).symm Y :=
    (simplicialNerveVertexEquiv C).eq_symm_apply.mpr
      ((simplicialNerveEnrichmentULiftIso_vertex C y).trans (Equiv.apply_symm_apply _ _))
  letI := isIso_rightMappingSpaceMap_of_iso e x y
  exact (eqToIso (by rw [hx, hy]) ≪≫ (asIso (rightMappingSpaceMap e.hom x y)).symm) ≪≫
    coherentNerveRightMappingIsoOfObjects (C := D) X Y

set_option backward.isDefEq.respectTransparency false in
/-- The mixed-universe comparison agrees with the common-universe
comparison after changing the ambient nerve and its two marked vertices. -/
theorem simplicialNerveRightMappingULiftIso_comp (X Y : C) :
    rightMappingSpaceMap (simplicialNerveEnrichmentULiftIso.{u, v} C).hom
        ((coherentNerveVertexEquiv (simplicialEnrichmentULift.{u, v} C)).symm X)
        ((coherentNerveVertexEquiv (simplicialEnrichmentULift.{u, v} C)).symm Y) ≫
      eqToHom (by rw [simplicialNerveEnrichmentULiftIso_ofObjects C X,
        simplicialNerveEnrichmentULiftIso_ofObjects C Y]) ≫
      (simplicialNerveRightMappingULiftIso.{u, v} C X Y).hom =
    (coherentNerveRightMappingIsoOfObjects (C := simplicialEnrichmentULift.{u, v} C) X Y).hom := by
  unfold simplicialNerveRightMappingULiftIso
  simp only [Iso.trans_hom, eqToIso.hom, Iso.symm_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  let D := simplicialEnrichmentULift.{u, v} C
  let e := simplicialNerveEnrichmentULiftIso.{u, v} C
  let x := (coherentNerveVertexEquiv D).symm X
  let y := (coherentNerveVertexEquiv D).symm Y
  let := isIso_rightMappingSpaceMap_of_iso e x y
  exact Iso.hom_inv_id_assoc (asIso (rightMappingSpaceMap e.hom x y)) _

/-- In the actual category of spaces the enriched Hom is the small Kan
internal hom. The lift places it in the universe of the nerve. -/
@[expose] def spacesRightMappingIso (X Y : KanCat.{u}) :
    rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y) ≅
      (rightMappingSingular coherentRealizationObjectsIso).obj
        ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj)) :=
  simplicialNerveRightMappingULiftIso.{u, u + 1} KanCat.{u} X Y

/-- The comparison from the lifted internal hom to the actual right mapping
space uses the mate of the Q-realization projection. -/
@[expose] def spacesInternalHomToRightMapping (X Y : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj) ⟶
      rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y) :=
  (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app _ ≫
    (spacesRightMappingIso X Y).inv

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map from the lifted internal hom has a simplicial homotopy
inverse for every pair of spaces. -/
theorem spacesInternalHomToRightMapping_homotopyInverse (X Y : KanCat.{u}) :
    HasSimplicialHomotopyInverse (spacesInternalHomToRightMapping X Y) := by
  let H := (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X.obj).obj Y.obj)
  let : ((ihom X.obj).obj Y.obj).KanComplex := KanCat.kanComplex_sHom X Y
  let : H.KanComplex := inferInstanceAs ((SSet.uliftFunctor.{u + 1, u}).obj _).KanComplex
  let : (rightMappingSpace (spaces.ofKan X) (spaces.ofKan Y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have := isIso_map_projectionMate coherentRightMappingAdjunction coherentRightMappingProjection
    isIso_map_coherentRightMappingProjection H
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp
  change IsIso (toKanHomotopyCategory.map
    ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app H ≫
      (spacesRightMappingIso X Y).inv))
  rw [Functor.map_comp]
  infer_instance

end

end HigherToposTheory
