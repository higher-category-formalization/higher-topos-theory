module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter5.AdjunctionComposition
public import HigherToposTheory.Chapter5.LocalizationColimits
public import HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.RightExact
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy
import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentEndpointProbe
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter3.CatInfinityTriangles
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.SmallLeftKanExtension
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import all HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PrintedYonedaChangeOfSite
public import HigherToposTheory.Chapter5.PrintedYonedaEvaluationHom
public import HigherToposTheory.Chapter5.AdjunctionCounitMates
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.TruncatedObjects

/-!
# Geometric pushforwards to presheaves

[HTT Lemma 6.3.4.5, printed p. 612](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=630).
The comparison of inverse images uses the universal property of the original
Yoneda map at the original smallness bound.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.GeometricPresheafFactorization

universe u v w

noncomputable section

open PresheafAmbient

/-- The site in the ambient universe of its original PresheafAmbient.presheaves. -/
abbrev ambientSite (C : SSet.{u}) :=
  ambientLift.{u,w}.obj ((SSet.uliftFunctor.{u+1,u}).obj C)

/-- A small site map regarded in the same ambient universe as its PresheafAmbient.presheaves. -/
abbrev ambientSiteMap {C D : SSet.{u}} (g : C ⟶ D) :
    ambientSite.{u,w} C ⟶ ambientSite.{u,w} D :=
  ambientLift.{u,w}.map ((SSet.uliftFunctor.{u+1,u}).map g)

/-- Restriction of the original space-valued presheaves is precomposition
by the actual opposite site map. -/
@[expose] def restrict {C D : SSet.{u}} (g : C ⟶ D) :
    PresheafAmbient.presheaves.{u,w} D ⟶ PresheafAmbient.presheaves.{u,w} C :=
  ambientLift.{u,w}.map
    ((pre ((SSet.uliftFunctor.{u+1,u}).map (SSet.opFunctor.map g))).app spaces.{u})

/-- Restriction is the universe lift of precomposition with the lifted opposite
site map on the original presheaf quasicategory `Fun((Dᵒᵖ)↑, 𝒮)`. -/
theorem restrict_eq_ambientLift_map_pre {C D : SSet.{u}} (g : C ⟶ D) :
    restrict.{u,w} g = ambientLift.{u,w}.map
      ((pre ((SSet.uliftFunctor.{u+1,u}).map (SSet.opFunctor.map g))).app spaces.{u}) :=
  rfl

@[simp]
theorem restrict_id (C : SSet.{u}) :
    restrict.{u,w} (𝟙 C) = 𝟙 (PresheafAmbient.presheaves.{u,w} C) := by
  unfold restrict
  rw [opFunctor.map_id, (SSet.uliftFunctor.{u+1,u}).map_id, pre_id, NatTrans.id_app,
    (ambientLift.{u,w}).map_id]

/-- Restriction reverses the order of composition of the actual site maps. -/
theorem restrict_comp {C D T : SSet.{u}} (g : C ⟶ D) (h : D ⟶ T) :
    restrict.{u,w} (g ≫ h) = restrict.{u,w} h ≫ restrict.{u,w} g := by
  simp only [restrict, Functor.map_comp, pre_map, NatTrans.comp_app]

instance {C D : SSet.{u}} (g : C ⟶ D) [IsIso g] : IsIso (restrict.{u,w} g) := by
  refine ⟨⟨restrict.{u,w} (inv g), ?_, ?_⟩⟩
  · rw [← restrict_comp, IsIso.inv_hom_id, restrict_id]
  · rw [← restrict_comp, IsIso.hom_inv_id, restrict_id]

/-- On a supplied presheaf, the actual vertex is its composite with the
opposite site map, in the same value universe. -/
theorem restrict_vertex {C D : SSet.{u}} (g : C ⟶ D)
    (p : (SSet.uliftFunctor.{u+1,u}).obj D.op ⟶ spaces.{u}) :
    (restrict.{u,w} g).app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv _ _ p)) =
      ULift.up (functionSpaceVertexEquiv _ _ (((SSet.uliftFunctor.{u+1,u}).map
        (SSet.opFunctor.map g)) ≫ p)) :=
  congrArg ULift.up (functionSpaceVertexEquiv_pre _ _)

private def colimitFunctorVertex (C : SSet.{u}) {Y : SSet.{max (u+1) w}}
    (L : PresheafAmbient.presheaves.{u,w} C ⟶ Y) (hL : PreservesSmallColimits.{u} L) :
    (colimitPreservingFunctors.{u,w} C Y : SSet) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ L, by
    unfold colimitPreservingFunctors
    rw [mem_fullSubcategory_obj_zero]
    change PreservesSmallColimits.{u} ((functionSpaceVertexEquiv _ _).symm
      (functionSpaceVertexEquiv _ _ L))
    rwa [Equiv.symm_apply_apply]⟩

private theorem yonedaRestriction_vertex (C : SSet.{u}) {Y : SSet.{max (u+1) w}}
    (L : PresheafAmbient.presheaves.{u,w} C ⟶ Y) (hL : PreservesSmallColimits.{u} L) :
    (yonedaRestriction C Y).app (op ⦋0⦌) (colimitFunctorVertex C L hL) =
      functionSpaceVertexEquiv _ _ (yoneda C ≫ L) :=
  by
    rw [yonedaRestriction_eq]
    exact functionSpaceVertexEquiv_pre (yoneda C) L

/-- Theorem 5.1.5.6 supplies a colimit-preserving extension of any diagram on
the actual Yoneda source. -/
theorem exists_yonedaExtension (C : SSet.{u}) {Y : SSet.{max (u+1) w}} [Y.Quasicategory]
    (hY : AdmitsSmallColimits.{u} Y) (F : ambientSite.{u,w} C ⟶ Y) :
    ∃ L : PresheafAmbient.presheaves.{u,w} C ⟶ Y,
      PreservesSmallColimits.{u} L ∧ AreHomotopic (yoneda C ≫ L) F := by
  let p := yonedaRestriction C Y
  let E := mapHomotopyCategory p
  let : E.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
      (categoricalEquivalences_yonedaRestriction C hY)).isEquivalence_mapHomotopyCategory
  let y := HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)
  let x := HomotopyCategory.objEquiv (E.objPreimage y)
  let L := (functionSpaceVertexEquiv _ _).symm x.val
  have hL : PreservesSmallColimits.{u} L := by
    have hx := x.property
    unfold colimitPreservingFunctors at hx
    rw [mem_fullSubcategory_obj_zero] at hx
    change PreservesSmallColimits.{u} L at hx
    exact fun {K} inst q hq ↦ @hx K inst q hq
  have hx : x = colimitFunctorVertex C L hL := by
    apply Subtype.ext
    exact (Equiv.apply_symm_apply _ _).symm
  refine ⟨L, hL, (areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩⟩
  have he : E.obj (E.objPreimage y) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (yoneda C ≫ L)) :=
    congrArg HomotopyCategory.mk ((congrArg (p.app (op ⦋0⦌)) hx).trans
      (yonedaRestriction_vertex C L hL))
  exact (eqToIso he).symm ≪≫ E.objObjPreimageIso y

/-- Full faithfulness in Theorem 5.1.5.6 compares two extensions via their
given Yoneda comparison. -/
theorem yonedaExtension_unique (C : SSet.{u}) {Y : SSet.{max (u+1) w}} [Y.Quasicategory]
    (hY : AdmitsSmallColimits.{u} Y) {L M : PresheafAmbient.presheaves.{u,w} C ⟶ Y}
    (hL : PreservesSmallColimits.{u} L) (hM : PreservesSmallColimits.{u} M)
    (h : AreHomotopic (yoneda C ≫ L) (yoneda C ≫ M)) : AreHomotopic L M := by
  let p := yonedaRestriction C Y
  let E := mapHomotopyCategory p
  let : E.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p
      (categoricalEquivalences_yonedaRestriction C hY)).isEquivalence_mapHomotopyCategory
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso _ _).1 h
  let a := HomotopyCategory.mk (colimitFunctorVertex C L hL)
  let b := HomotopyCategory.mk (colimitFunctorVertex C M hM)
  let eL := eqToIso (congrArg HomotopyCategory.mk (yonedaRestriction_vertex C L hL))
  let eM := eqToIso (congrArg HomotopyCategory.mk (yonedaRestriction_vertex C M hM))
  let i : a ≅ b := E.preimageIso (eL ≪≫ e ≪≫ eM.symm)
  apply (areHomotopic_iff_nonempty_iso _ _).2
  let I := mapHomotopyCategory (colimitPreservingFunctors C Y).ι
  have ha : I.obj a = HomotopyCategory.mk (functionSpaceVertexEquiv _ _ L) := rfl
  have hb : I.obj b = HomotopyCategory.mk (functionSpaceVertexEquiv _ _ M) := rfl
  exact ⟨(eqToIso ha).symm ≪≫ I.mapIso i ≪≫ eqToIso hb⟩

private theorem preservesSmallColimits_of_adjunction {X Y : SSet.{v}} {L : X ⟶ Y} {R : Y ⟶ X}
    (h : IsQuasicategoryLeftAdjoint L R) : PreservesSmallColimits.{u} L :=
  fun _ hc ↦ h.isColimitDiagram_comp _ hc

/-- Compare the specified inverse image to the composite through the
reflector by comparing their restrictions to the original Yoneda map. -/
theorem inverseImage_comparison {C D : SSet.{u}} {X : SSet.{max (u+1) w}} [X.Quasicategory]
    (hX : AdmitsSmallColimits.{u} X)
    {L : PresheafAmbient.presheaves.{u,w} C ⟶ X} {G : X ⟶ PresheafAmbient.presheaves.{u,w} C}
    (hL : IsQuasicategoryLeftAdjoint L G)
    {A : PresheafAmbient.presheaves.{u,w} D ⟶ X} {B : X ⟶ PresheafAmbient.presheaves.{u,w} D}
    (hA : IsQuasicategoryLeftAdjoint A B) {E : PresheafAmbient.presheaves.{u,w} C ⟶ PresheafAmbient.presheaves.{u,w} D}
    (hE : PreservesSmallColimits.{u} E) {g : ambientSite.{u,w} C ⟶ ambientSite.{u,w} D}
    (hg : AreHomotopic (g ≫ yoneda D) (yoneda C ≫ E))
    {i : ambientSite.{u,w} D ⟶ X} (hi : AreHomotopic (yoneda D ≫ A) i)
    (hgi : AreHomotopic (yoneda C ≫ L) (g ≫ i)) : AreHomotopic L (E ≫ A) := by
  apply yonedaExtension_unique C hX (preservesSmallColimits_of_adjunction hL)
    (fun {K} _ q hq ↦ by
      have h := hA.isColimitDiagram_comp (q ≫ E) (hE q hq)
      exact (congrArg (fun c : simplicialRightCone K ⟶ X ↦ IsColimitDiagram c)
        (Category.assoc q E A)).mp h)
  simpa only [Category.assoc] using
    hgi.trans ((hi.symm.comp_left g).trans (hg.comp_right A))

open AdjointFunctorCategories in
set_option backward.isDefEq.respectTransparency false in
/-- An equivalence of specified left adjoints induces the right mate
between the two specified right adjoints. Both paired vertices keep their
original functors, including when the inverse images agree. -/
theorem rightAdjoint_comparison {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {L M : X ⟶ Y} {R S : Y ⟶ X} (hL : IsQuasicategoryLeftAdjoint L R)
    (hM : IsQuasicategoryLeftAdjoint M S) (h : AreHomotopic L M) : AreHomotopic S R := by
  obtain ⟨p, hpL, hpR⟩ := lift_adjoint_pair hL
  obtain ⟨q, hqL, hqR⟩ := lift_adjoint_pair hM
  let P := leftEndpoint X Y
  let Q := rightEndpoint X Y
  let I := (FunLeft X Y).ι
  let : (functorSimplicialSet X Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let J := (FunRight Y X).ι
  let a := HomotopyCategory.mk p
  let b := HomotopyCategory.mk q
  have hP : categoricalEquivalences P :=
    categoricalEquivalence_of_rlp_monomorphisms TwistedAttachment.endpointFibrations.1
  let : (mapHomotopyCategory P).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences P hP).isEquivalence_mapHomotopyCategory
  let F := mapHomotopyCategory I
  obtain ⟨hI⟩ : Nonempty (mapHomotopyCategory I).FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι _).ordinary
  let : F.Full := hI.full
  let : F.Faithful := hI.faithful
  have hLeft {f : X ⟶ Y} (z : (Paired X Y) _⦋0⦌)
      (hz : z.val.left ≫ I = embed f) :
      F.obj ((mapHomotopyCategory P).obj (HomotopyCategory.mk z)) =
        HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X Y).symm f) := by
    apply congrArg HomotopyCategory.mk
    change I.app (op ⦋0⦌) (SSet.yonedaEquiv z.val.left) = _
    rw [← SSet.yonedaEquiv_comp, hz]
    exact (functorSimplicialSetVertexEquiv X Y).symm_apply_eq.2 (vert_embed f)
  obtain ⟨e⟩ := h
  let e' := F.preimageIso (eqToIso (hLeft p hpL) ≪≫ e ≪≫ (eqToIso (hLeft q hqL)).symm)
  let e'' : a ≅ b := (mapHomotopyCategory P).preimageIso e'
  let O := homotopyCategoryToOp ((FunRight Y X : SSet).op)
  let K := mapHomotopyCategory ((SSet.opFunctorCompOpFunctorIso.app
    (FunRight Y X : SSet)).hom ≫ J)
  have hRight {f : X ⟶ Y} {g : Y ⟶ X} (hfg : IsQuasicategoryLeftAdjoint f g)
      (z : (Paired X Y) _⦋0⦌) (hz : z.val.right = rightPoint hfg) :
      K.obj (unop (O.obj ((mapHomotopyCategory Q).obj (HomotopyCategory.mk z)))) =
        HomotopyCategory.mk ((functorSimplicialSetVertexEquiv Y X).symm g) := by
    change K.obj (unop (O.obj (HomotopyCategory.mk (SSet.yonedaEquiv z.val.right)))) = _
    rw [homotopyCategoryToOp_obj_mk, unop_op]
    apply congrArg HomotopyCategory.mk
    change J.app (op ⦋0⦌) (SSet.opObjEquiv (SSet.yonedaEquiv z.val.right)) = _
    rw [hz, rightPoint_vertex, ← SSet.yonedaEquiv_comp, rightPointUnop_inclusion]
    exact (functorSimplicialSetVertexEquiv Y X).symm_apply_eq.2 (vert_embed g)
  let eRight := K.mapIso (O.mapIso ((mapHomotopyCategory Q).mapIso e'')).unop
  exact ⟨(eqToIso (hRight hM q hqR)).symm ≪≫ eRight ≪≫ eqToIso (hRight hL p hpR)⟩

set_option backward.isDefEq.respectTransparency false in
private def catEdge {A B : SmallQuasicategory.{v}} (f : A.val ⟶ B.val) :
    Edge (catInfinity.vertexEquiv.symm A) (catInfinity.vertexEquiv.symm B) := by
  let e := (catInfinity.edgeEquiv A B).symm f
  refine ⟨SSet.yonedaEquiv e.val, ?_, ?_⟩
  · apply catInfinity.vertexEquiv.injective
    change catInfinity.vertexEquiv (catInfinity.δ 1 (SSet.yonedaEquiv e.val)) =
      catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm A)
    rw [Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]
    exact e.property.1
  · apply catInfinity.vertexEquiv.injective
    change catInfinity.vertexEquiv (catInfinity.δ 0 (SSet.yonedaEquiv e.val)) =
      catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm B)
    rw [Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]
    exact e.property.2

set_option backward.isDefEq.respectTransparency false in
/-- Realize the comparison as a triangle of the literal edges in the Book's
`Cat∞`. The long edge is the supplied functor. -/
theorem exists_catInfinity_comparisonTriangle {A B C : SmallQuasicategory.{v}}
    (f : A.val ⟶ B.val) (g : B.val ⟶ C.val) (h : A.val ⟶ C.val)
    (H : AreHomotopic (f ≫ g) h) :
    ∃ σ : (Δ[2] : SSet.{v+1}) ⟶ catInfinity.{v},
      stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A B).symm f).val ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv B C).symm g).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv A C).symm h).val := by
  obtain ⟨b⟩ := exists_prescribedTriangleBoundary (catEdge f) (catEdge g) (catEdge h)
  have hf : boundary.ι 2 ≫ b.map = ((catInfinity.edgeEquiv A B).symm f).val :=
    b.first.trans (Equiv.symm_apply_apply _ _)
  have hg : boundary.ι 0 ≫ b.map = ((catInfinity.edgeEquiv B C).symm g).val :=
    b.last.trans (Equiv.symm_apply_apply _ _)
  have hh : boundary.ι 1 ≫ b.map = ((catInfinity.edgeEquiv A C).symm h).val :=
    b.long.trans (Equiv.symm_apply_apply _ _)
  let U := SSet.uliftFunctor.{v+1,v}
  let : C.val.Quasicategory := C.property
  have H' : AreHomotopic (U.map h) (U.map (f ≫ g)) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_ulift_eq ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 H.symm))
  let : (functorSimplicialSet (U.obj A.val) (U.obj C.val)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have H'' := (areHomotopic_iff_exists_equivalenceEdge _ _).1 H'
  obtain ⟨s, hs, ht, hi⟩ := H''
  have hv (p : A.val ⟶ C.val) :
      (functorSimplicialSetVertexEquiv _ _).symm (U.map p) =
        SSet.unitHomEquiv (catInfinity.funSpace A C) (curry' (U.map p)) :=
    (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).trans rfl
  let e := (Edge.mk' s).ofEq (hs.trans (hv h)) (ht.trans (hv (f ≫ g)))
  have he : IsIso (HomotopyCategory.homMk e) :=
    (isIso_homMk_iff_nonempty_invStruct e).2
      ⟨((isIso_homMk_iff_nonempty_invStruct (Edge.mk' s)).1 hi).some.ofEq rfl⟩
  obtain ⟨σ, hσ⟩ := (catInfinity.exists_twoSimplex_iff b.map hf hg hh).2 ⟨e, he⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [← boundary.ι_ι, Category.assoc, hσ, hf]
  · rw [← boundary.ι_ι, Category.assoc, hσ, hg]
  · rw [← boundary.ι_ι, Category.assoc, hσ, hh]

/-- One bound covers the eventual compactness ranks of all the original
Yoneda vertices in the supplied inverse image. -/
theorem exists_uniformCompactnessBound {C : SSet.{u}} {X : SSet.{max (u+1) w}}
    (L : PresheafAmbient.presheaves.{u,w} C ⟶ X)
    (h : ∀ a : ambientSite.{u,w} C _⦋0⦌, ∃ μ : Cardinal.{u},
      ∀ τ : Cardinal.{u}, τ.IsRegular → μ < τ →
        IsKappaCompactObject.{max (u+1) w,u,u} τ
          ((yoneda C ≫ L).app (op ⦋0⦌) a)) :
    ∃ μ : Cardinal.{u}, ∀ τ : Cardinal.{u}, τ.IsRegular → μ < τ →
      ∀ a : ambientSite.{u,w} C _⦋0⦌,
        IsKappaCompactObject.{max (u+1) w,u,u} τ ((yoneda C ≫ L).app (op ⦋0⦌) a) := by
  choose μ hμ using fun a : C _⦋0⦌ ↦ h (ULift.up (ULift.up a))
  refine ⟨Cardinal.sum μ, fun τ hτ hlt a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  exact hμ a τ hτ ((Cardinal.le_sum μ a).trans_lt hlt)

open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the actual image of the Yoneda map to the compact full
subcategory, and transport it through a small model of that subcategory. -/
theorem exists_siteMap_of_compactImage {C D : SSet.{u}} [D.Quasicategory]
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (τ : Cardinal.{u})
    (L : PresheafAmbient.presheaves.{u,w} C ⟶ X)
    (h : ∀ a : ambientSite.{u,w} C _⦋0⦌,
      IsKappaCompactObject.{max (u+1) w,u,u} τ ((yoneda C ≫ L).app (op ⦋0⦌) a))
    (j : ambientSite.{u,w} D ⟶ (fullSubcategory X
      (fun x ↦ IsKappaCompactObject.{max (u+1) w,u,u} τ (HomotopyCategory.objEquiv x)) : SSet))
    (hj : categoricalEquivalences j) :
    ∃ g : C ⟶ D, AreHomotopic (yoneda C ≫ L)
      (ambientSiteMap.{u,w} g ≫ j ≫ (fullSubcategory X
        (fun x ↦ IsKappaCompactObject.{max (u+1) w,u,u} τ (HomotopyCategory.objEquiv x))).ι) := by
  let P : ObjectProperty X.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{max (u+1) w,u,u} τ (HomotopyCategory.objEquiv x)
  let Q := fullSubcategory X P
  let H := yoneda C ≫ L
  let H' := Subcomplex.lift H (range_le_fullSubcategory_of_vertices P H h)
  have hH : H' ≫ Q.ι = H := Subcomplex.lift_ι _ _
  let : (ambientSite.{u,w} D).Quasicategory := (quasicategory_ulift_iff _).2
    ((quasicategory_ulift_iff D).2 inferInstance)
  obtain ⟨k, _, hkj⟩ := (categoricalEquivalences_iff_exists_inverse j).1 hj
  let ff := (fullyFaithfulSSetULift.{u,u+1}).comp (fullyFaithfulSSetULift.{u+1,w})
  let g : C ⟶ D := ff.preimage (H' ≫ k)
  have hg : ambientSiteMap.{u,w} g = H' ≫ k := ff.map_preimage _
  refine ⟨g, ?_⟩
  have hh : AreHomotopic (k ≫ j) (𝟙 (Q : SSet)) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hkj
  change AreHomotopic H (ambientSiteMap.{u,w} g ≫ j ≫ Q.ι)
  rw [hg, ← hH]
  have hcomp := ((hh.comp_left H').comp_right Q.ι).symm
  rw [Category.comp_id, Category.assoc] at hcomp
  exact hcomp

section FiniteLimits

open IndAmbient
open LeanFormalizations.Quasicategories

private abbrev liftLeftCone {K B : SSet.{u}} (c : simplicialLeftCone K ⟶ B) :
    simplicialLeftCone ((lift.{u,v}).obj K) ⟶ (lift.{u,v}).obj B :=
  (uliftStdJoinIso.{u,v} ⦋0⦌ K).inv ≫ (lift.{u,v}).map c

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem isLimitDiagram_liftLeftCone_iff {K B : SSet.{u}} (q : simplicialLeftCone K ⟶ B) :
    IsLimitDiagram (liftLeftCone.{u,v} q) ↔ IsLimitDiagram q := by
  let U := lift.{u,v}
  let p := simplicialLeftConeDiagram.app K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let x := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  let q' := liftLeftCone.{u,v} q
  let i := uliftStdJoinIso.{u,v} ⦋0⦌ K
  have hj : U.map (simplicialLeftConeDiagram.app K) ≫ i.hom =
      simplicialLeftConeDiagram.app (U.obj K) := uliftStdJoinIso_inr ⦋0⦌ K
  have hq' : simplicialLeftConeDiagram.app (U.obj K) ≫ q' = U.map p := by
    change simplicialLeftConeDiagram.app (U.obj K) ≫ (i.inv ≫ U.map q) = U.map p
    rw [← hj, Category.assoc, Iso.hom_inv_id_assoc]
    exact (U.map_comp _ _).symm
  let e := uliftLeftJoinExtensionsIso.{u,v} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk q' hq' : (leftJoinExtensions (U.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    rw [show x = Under.homMk q rfl from sharedConeVertex _ _ _]
    simp only [e, uliftLeftJoinExtensionsIso, NatIso.ofComponents_hom_app]
    change q' ≫ 𝟙 _ = q'
    exact Category.comp_id _
  let c' := (simplicialOvercategoryVertexEquiv (U.map p)).symm ⟨q', hq'⟩
  have hv := sharedConeVertex (U.map p) q' hq'
  have h0 : IsLimitDiagram q ↔ IsFinal _ x :=
    ⟨fun h ↦ IsFinal.map_iso h (simplicialOvercategoryIsoShared p), fun h ↦ by
      have hh := IsFinal.map_iso h (simplicialOvercategoryIsoShared p).symm
      change IsFinal _ ((simplicialOvercategoryIsoShared p).inv.app _
        ((simplicialOvercategoryIsoShared p).hom.app _ c)) at hh
      rwa [Iso.hom_inv_id_app_apply] at hh⟩
  have h1 : IsLimitDiagram q' ↔ IsFinal _ (e.hom.app (op ⦋0⦌) (ULift.up x)) := by
    rw [he, ← hv]
    refine ⟨fun h ↦ IsFinal.map_iso (show IsFinal _ c' from ?_) (simplicialOvercategoryIsoShared _),
      fun h ↦ ?_⟩
    · apply (isInfinityLimit_iff_isLimitDiagram _ _).2
      simpa only [c', Equiv.apply_symm_apply] using h
    · have hh := IsFinal.map_iso h (simplicialOvercategoryIsoShared (U.map p)).symm
      change IsFinal _ ((simplicialOvercategoryIsoShared (U.map p)).inv.app _
        ((simplicialOvercategoryIsoShared (U.map p)).hom.app _ c')) at hh
      rw [Iso.hom_inv_id_app_apply] at hh
      have hc' := (isInfinityLimit_iff_isLimitDiagram _ _).1 hh
      simpa only [c', Equiv.apply_symm_apply] using hc'
  rw [h1, h0]
  have hLift : IsFinal (U.obj (leftJoinExtensions p)) (ULift.up x) ↔
      IsFinal (leftJoinExtensions p) x := by
    rw [isFinal_iff_isInitial_op (C := U.obj (leftJoinExtensions p)),
      isFinal_iff_isInitial_op (C := leftJoinExtensions p)]
    exact isInitial_lift_iff.{u,v} (X := (leftJoinExtensions p).op)
      (SSet.opObjEquiv.symm x)
  refine ⟨fun h ↦ hLift.1 ?_, fun h ↦ IsFinal.map_iso (hLift.2 h) e⟩
  have hh := IsFinal.map_iso h e.symm
  change IsFinal _ (e.inv.app _ (e.hom.app _ (ULift.up x))) at hh
  rwa [Iso.hom_inv_id_app_apply] at hh

private theorem liftLeftCone_comp {K B T : SSet.{u}} (q : simplicialLeftCone K ⟶ B) (f : B ⟶ T) :
    liftLeftCone.{u,v} (q ≫ f) = liftLeftCone.{u,v} q ≫ lift.{u,v}.map f := by
  let i := uliftStdJoinIso.{u,v} ⦋0⦌ K
  exact (congrArg (i.inv ≫ ·) ((lift.{u,v}).map_comp q f)).trans (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem finite_of_lift (K : SSet.{u}) [K.Finite] : (lift.{u,v}.obj K).Finite :=
  ⟨Finite.of_equiv K.N (uliftNonDegenerateEquiv.{u,v} K).symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesFiniteLimit_of_isLeftExact {K X Y : SSet.{u}} [K.Finite]
    {f : X ⟶ Y} (hf : HigherToposTheory.IsLeftExact f) {q : simplicialLeftCone K ⟶ X}
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ f) := by
  let : K.op.Finite := ⟨Finite.of_injective _ (SSet.N.opEquiv (X := K)).injective⟩
  apply (isLimitDiagram_iff_isColimitDiagram_opposite (q ≫ f)).2
  have he : oppositeLimitConeDiagram (q ≫ f) = oppositeLimitConeDiagram q ≫ opFunctor.map f := by
    unfold oppositeLimitConeDiagram
    exact (congrArg ((simplicialLeftConeOpIso K).inv ≫ ·) (opFunctor.map_comp q f)).trans
      (Category.assoc _ _ _).symm
  rw [he]
  exact ((isKappaLeftExact_iff_op _ _).1 hf).isColimitDiagram_postcomp
    (hasCardinalLT_of_finite K.op.N Cardinal.aleph0 le_rfl)
    ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The actual map of small sites preserves finite limiting cones.
Yoneda and the supplied inverse image preserve the lifted cone, and full
faithfulness of the compact-site inclusion reflects its universal property. -/
theorem siteMap_leftExact {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {X : SSet.{max (u+1) v}} [X.Quasicategory] {g : C ⟶ D}
    {i : ambientSite.{u,v} D ⟶ X} (hi : SimplicialMap.IsFullyFaithful i)
    (hC : AdmitsFiniteColimits C.op) {L : PresheafAmbient.presheaves.{u,v} C ⟶ X}
    (hL : HigherToposTheory.IsLeftExact L)
    (h : AreHomotopic (PresheafAmbient.yoneda.{u,v} C ≫ L) (ambientSiteMap.{u,v} g ≫ i)) :
    HigherToposTheory.IsLeftExact g := by
  let : (ambientSite.{u,v} D).Quasicategory := (quasicategory_ulift_iff _).2
    ((quasicategory_ulift_iff D).2 inferInstance)
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hC g).2
  intro K inst q hq
  let r := liftLeftCone.{u,u+1} q
  let t := liftLeftCone.{u+1,v} r
  let : ((lift.{u,u+1}).obj K).Finite := finite_of_lift K
  let : ((lift.{u+1,v}).obj ((lift.{u,u+1}).obj K)).Finite := finite_of_lift _
  have hq₁ := (isLimitDiagram_liftLeftCone_iff.{u,u+1} q).2 hq
  have hr : IsLimitDiagram (r ≫ printedYonedaEmbedding C) :=
    isLimitDiagram_printedYoneda_of_lifted (A := C) r hq₁
  have ht : IsLimitDiagram (t ≫ PresheafAmbient.yoneda.{u,v} C) := by
    have hh := (isLimitDiagram_liftLeftCone_iff.{u+1,v} (r ≫ printedYonedaEmbedding C)).2 hr
    rw [liftLeftCone_comp] at hh
    exact hh
  have hp := preservesFiniteLimit_of_isLeftExact hL ht
  have hp' : IsLimitDiagram (t ≫ (PresheafAmbient.yoneda.{u,v} C ≫ L)) :=
    (congrArg (fun z : simplicialLeftCone _ ⟶ X ↦ IsLimitDiagram z)
      (Category.assoc t (PresheafAmbient.yoneda.{u,v} C) L)).mp hp
  have hc := (isLimitDiagram_iff_of_areHomotopic (h.comp_left t)).1 hp'
  have hq' : IsLimitDiagram ((t ≫ ambientSiteMap.{u,v} g) ≫ i) :=
    (congrArg (fun z : simplicialLeftCone _ ⟶ X ↦ IsLimitDiagram z)
      (Category.assoc t (ambientSiteMap.{u,v} g) i)).mpr hc
  have hh := isLimitDiagram_of_fullyFaithful hi (t ≫ ambientSiteMap.{u,v} g) hq'
  apply (isLimitDiagram_liftLeftCone_iff.{u,u+1} (q ≫ g)).1
  apply (isLimitDiagram_liftLeftCone_iff.{u+1,v} (liftLeftCone.{u,u+1} (q ≫ g))).1
  have he : liftLeftCone.{u+1,v} (liftLeftCone.{u,u+1} (q ≫ g)) =
      t ≫ ambientSiteMap.{u,v} g :=
    (congrArg (liftLeftCone.{u+1,v}) (liftLeftCone_comp.{u,u+1} q g)).trans
      (liftLeftCone_comp.{u+1,v} r (lift.{u,u+1}.map g))
  exact (congrArg (fun c : simplicialLeftCone _ ⟶ ambientSite.{u,v} D ↦ IsLimitDiagram c) he).mpr hh

end FiniteLimits

open IndAmbient in
set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_nativeRestrict {C D : SSet.{u}} (g : C ⟶ D) :
    PreservesSmallColimits.{u} ((pre ((SSet.uliftFunctor.{u+1,u}).map (opFunctor.map g))).app spaces.{u}) := by
  intro K hK c hc
  apply (isColimitDiagram_functorSpaces_iff _).2
  intro s
  let k := (SSet.uliftFunctor.{u+1,u}).map (opFunctor.map g)
  have he : ((pre k).app spaces.{u}) ≫ evalAtVertex s spaces.{u} =
      evalAtVertex (k.app (op ⦋0⦌) s) spaces.{u} :=
    ParametrizedFatOvercategory.pre_eval k s
  apply (congrArg (fun q : simplicialRightCone K ⟶ spaces.{u} ↦ IsColimitDiagram q)
    ((Category.assoc c ((pre k).app spaces.{u}) _).trans (congrArg (c ≫ ·) he))).mpr
  exact (isColimitDiagram_functorSpaces_iff c).1 hc _

open IndAmbient in
set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction on small-space-valued presheaves preserves every
colimit of small shape. This is pointwise evaluation after the site map. -/
theorem preservesSmallColimits_restrict {C D : SSet.{u}} (g : C ⟶ D) :
    PreservesSmallColimits.{u} (restrict.{u,w} g) := by
  intro K hK c hc
  let : FunctorToTypes.Small.{u+1} K := fun n ↦ _root_.small_lift.{max (u+1) w,u+1,u} (K.obj n)
  let J := FunctorToTypes.shrink.{u+1} K
  let i := shrinkLiftIso.{u+1,w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective ((i.app n).toEquiv.injective.comp ULift.up_injective)
  let j := simplicialRightConeFunctor.map i.hom
  let q := descendCone.{u+1,w} (j ≫ c)
  have hLift : liftCone.{u+1,w} q = j ≫ c := liftCone_descendCone _
  have hq := (isColimitDiagram_liftCone_iff q).1 (hLift.symm ▸ (isColimitDiagram_iff_of_iso i c).1 hc)
  apply (isColimitDiagram_iff_of_iso i _).2
  let r := (pre ((SSet.uliftFunctor.{u+1,u}).map (opFunctor.map g))).app spaces.{u}
  have hr := (isColimitDiagram_liftCone_iff (q ≫ r)).2 (preservesSmallColimits_nativeRestrict g q hq)
  have he : liftCone.{u+1,w} (q ≫ r) = j ≫ (c ≫ restrict.{u,w} g) := by
    change _ = j ≫ (c ≫ ambientLift.{u,w}.map r)
    rw [← Category.assoc, ← hLift]
    unfold liftCone
    rw [Functor.map_comp, Category.assoc]
  exact he ▸ hr

section RestrictionKan

open IndAmbient LeanFormalizations.Quasicategories

private abbrev simpleLift := SSet.uliftFunctor.{max (u+1) w,u}

private def siteLift (A : SSet.{u}) : ambientSite.{u,w} A ≅ simpleLift.{u,w}.obj A :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up x.down.down
      invFun := fun x ↦ ULift.up (ULift.up x.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem siteLift_naturality {A B : SSet.{u}} (g : A ⟶ B) :
    ambientSiteMap.{u,w} g ≫ (siteLift B).hom = (siteLift A).hom ≫ simpleLift.{u,w}.map g := rfl

private def presheavesToSimple (A : SSet.{u}) :
    PresheafAmbient.presheaves.{u,w} A ≅ (ihom (simpleLift.{u,w}.obj A.op)).obj (ambientLift.{u,w}.obj spaces.{u}) :=
  presheavesIso A ≪≫
    { hom := (pre (siteLift A.op).inv).app _
      inv := (pre (siteLift A.op).hom).app _
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app] }

set_option backward.isDefEq.respectTransparency false in
private theorem presheavesToSimple_restrict {A B : SSet.{u}} (g : A ⟶ B) :
    restrict.{u,w} g ≫ (presheavesToSimple A).hom =
      (presheavesToSimple B).hom ≫
        (pre (simpleLift.{u,w}.map (opFunctor.map g))).app (ambientLift.{u,w}.obj spaces.{u}) := by
  simp only [presheavesToSimple, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc, restrict, show (presheavesIso A).hom =
    simplicialULiftExpComparison.{u+1,w} _ _ from rfl, simplicialULiftExpComparison_pre]
  simp only [Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem ambientSpaces_colimits (K : SSet.{max (u+1) w}) [FunctorToTypes.Small.{u} K]
    (d : K ⟶ ambientLift.{u,w}.obj spaces.{u}) :
    ∃ c : simplicialRightCone K ⟶ ambientLift.{u,w}.obj spaces.{u},
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := by
  let : FunctorToTypes.Small.{u+1} K := fun n ↦ _root_.small_lift.{max (u+1) w,u+1,u} (K.obj n)
  let J := FunctorToTypes.shrink.{u+1} K
  let i := shrinkLiftIso.{u+1,w} K
  let ff := fullyFaithfulSSetULift.{u+1,w}
  let d' : J ⟶ spaces.{u} := ff.preimage (i.hom ≫ d)
  have hd' : ambientLift.{u,w}.map d' = i.hom ≫ d := ff.map_preimage _
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective ((i.app n).toEquiv.injective.comp ULift.up_injective)
  obtain ⟨c, hBase, hc⟩ := exists_colimitDiagram_spaces d'
  let q := simplicialRightConeFunctor.map i.inv ≫ liftCone.{u+1,w} c
  refine ⟨q, ?_, (isColimitDiagram_iff_of_iso i.symm _).1
    ((isColimitDiagram_liftCone_iff c).2 hc)⟩
  change simplicialRightConeDiagram.app K ≫
    (simplicialRightConeFunctor.map i.inv ≫ liftCone.{u+1,w} c) = d
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality i.inv, Category.assoc,
    liftCone_diagram, hBase, hd']
  exact i.inv_hom_id_assoc d

/-- Literal restriction on the original presheaves has a left adjoint at the
same value and shape bounds. -/
theorem exists_leftAdjoint_restrict {A B : SSet.{u}} (g : A ⟶ B) :
    ∃ K : PresheafAmbient.presheaves.{u,w} A ⟶ PresheafAmbient.presheaves.{u,w} B,
      IsQuasicategoryLeftAdjoint K (restrict.{u,w} g) := by
  let : (ambientLift.{u,w}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨L, hL⟩ := LeftKanExtension.exists_leftAdjoint_pre_ulift.{u,max (u+1) w}
    (opFunctor.map g) (D := ambientLift.{u,w}.obj spaces.{u}) ambientSpaces_colimits
  let a := presheavesToSimple.{u,w} A
  let b := presheavesToSimple.{u,w} B
  refine ⟨a.hom ≫ L ≫ b.inv, hL.of_endpointIso a b ?_ (presheavesToSimple_restrict g).symm⟩
  simp


end RestrictionKan

section RestrictionAdjunctionTransport

open LeanFormalizations.Quasicategories

private theorem areHomotopic_op_map {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) : AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨I, H, h₀, h₁⟩ := (areHomotopic_iff_areLeftHomotopic _ _).1 h
  let : Mono (coprod.desc I.i₀ I.i₁) := I.mono_desc
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let c := coprodComparison opFunctor A A
  have hc : coprod.desc (opFunctor.map I.i₀) (opFunctor.map I.i₁) =
      c ≫ opFunctor.map (coprod.desc I.i₀ I.i₁) := by
    apply coprod.hom_ext <;> simp [c, ← Functor.map_comp]
  let J : MappingCylinder A.op :=
    { obj := I.obj.op
      i₀ := opFunctor.map I.i₀
      i₁ := opFunctor.map I.i₁
      r := opFunctor.map I.r
      i₀_comp_r := by rw [← Functor.map_comp, I.i₀_comp_r]; exact CategoryTheory.Functor.map_id opFunctor A
      i₁_comp_r := by rw [← Functor.map_comp, I.i₁_comp_r]; exact CategoryTheory.Functor.map_id opFunctor A
      mono_desc := hc.symm ▸ (inferInstance : Mono (c ≫ opFunctor.map (coprod.desc I.i₀ I.i₁)))
      isCategoricalEquivalence_r := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        ((categoricalEquivalences_op_iff I.r).2 I.isCategoricalEquivalence_r.categoricalEquivalences) }
  exact (areHomotopic_iff_areLeftHomotopic _ _).2 ⟨J, opFunctor.map H,
    (Functor.map_comp _ _ _).symm.trans (congrArg opFunctor.map h₀),
    (Functor.map_comp _ _ _).symm.trans (congrArg opFunctor.map h₁)⟩

/-- Transport the left adjunction along an equivalence of the left functors,
keeping the original right functor. -/
private theorem leftAdjoint_of_areHomotopic
    {A B : SSet.{u}} [B.Quasicategory] {f f' : A ⟶ B} {g : B ⟶ A}
    (h : IsQuasicategoryLeftAdjoint f g) (e : AreHomotopic f' f) :
    IsQuasicategoryLeftAdjoint f' g := by
  obtain ⟨M, hF, hG⟩ := h
  let N := M.toIntervalCorrespondence
  let : B.op.Quasicategory := quasicategory_op
  have hp := N.isCartesianFibration_opposite_iff.2 M.cocartesian
  have hF' := (N.isAssociatedRight_opposite_iff f).2 hF
  exact ⟨M, (N.isAssociatedRight_opposite_iff f').1
    ((N.opposite.isAssociatedRight_iff_areHomotopic hp hF').2 (areHomotopic_op_map e)), hG⟩

end RestrictionAdjunctionTransport

section CompactImage

open IndAmbient LeanFormalizations.Quasicategories

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem ambientRepresentable_completelyCompact (C : SSet.{u}) (a : C _⦋0⦌) :
    IsCompletelyCompact.{u,max (u+1) w} (C := PresheafAmbient.presheaves.{u,w} C)
      (ULift.up (printedYonedaVertex a) : (PresheafAmbient.presheaves.{u,w} C) _⦋0⦌) := by
  apply (isCompletelyCompact_iff_covariantYoneda _).2
  intro K hK c hc
  let : FunctorToTypes.Small.{u+1} K := fun n ↦ _root_.small_lift.{max (u+1) w,u+1,u} (K.obj n)
  let J := FunctorToTypes.shrink.{u+1} K
  let i := shrinkLiftIso.{u+1,w} K
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective ((i.app n).toEquiv.injective.comp ULift.up_injective)
  let j := simplicialRightConeFunctor.map i.hom
  let q := descendCone.{u+1,w} (j ≫ c)
  have hLift : liftCone.{u+1,w} q = j ≫ c := liftCone_descendCone _
  have hq := (isColimitDiagram_liftCone_iff q).1 (hLift.symm ▸ (isColimitDiagram_iff_of_iso i c).1 hc)
  let x : (PresheafAmbient.presheaves.{u,w} C) _⦋0⦌ := ULift.up (printedYonedaVertex a)
  have hGeom : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (fixedSourceArrowsTarget x) (liftCone.{u+1,w} q))
        (simplicialRightConeDiagram.app _)) :=
    geometric_pullback_liftCone (fixedSourceArrowsTarget (printedYonedaVertex a))
      q _ (liftFixedSourceIso.{u+1,w} (printedYonedaVertex a))
      (liftFixedSourceIso_target.{u+1,w} (printedYonedaVertex a))
      (isCompletelyCompact_printedYonedaVertex a q hq)
  have h : IsColimitDiagram (liftCone.{max (u+1) w,max (u+1) w+1} (liftCone.{u+1,w} q) ≫
      printedCovariantYonedaRestriction x) :=
    (fixedSource_colimit_lift_iff x (liftCone.{u+1,w} q)).2 hGeom
  let L := SSet.uliftFunctor.{max (u+1) w+1,max (u+1) w}
  let z := liftCone.{max (u+1) w,max (u+1) w+1} c ≫ printedCovariantYonedaRestriction x
  have he : liftCone.{max (u+1) w,max (u+1) w+1} (liftCone.{u+1,w} q) =
      simplicialRightConeFunctor.map (L.map i.hom) ≫ liftCone.{max (u+1) w,max (u+1) w+1} c :=
    (congrArg (liftCone.{max (u+1) w,max (u+1) w+1}) hLift).trans
      (liftCone_naturality.{max (u+1) w,max (u+1) w+1} i.hom c).symm
  have hh : IsColimitDiagram (simplicialRightConeFunctor.map (L.map i.hom) ≫ z) := by
    rwa [he, Category.assoc] at h
  exact (isColimitDiagram_iff_of_iso (L.mapIso i) z).2 hh

/-- The original Yoneda images are compact at every regular rank at which
the supplied pushforward preserves small filtered colimits. -/
theorem compactImage_of_continuousPushforward {C : SSet.{u}} {X : SSet.{max (u+1) w}} [X.Quasicategory]
    {L : PresheafAmbient.presheaves.{u,w} C ⟶ X} {G : X ⟶ PresheafAmbient.presheaves.{u,w} C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) {τ : Cardinal.{u}}
    (hG : IsSmallKappaContinuous.{max (u+1) w,u,u} G τ) :
    ∀ a : ambientSite.{u,w} C _⦋0⦌,
      IsKappaCompactObject.{max (u+1) w,u,u} τ ((yoneda C ≫ L).app (op ⦋0⦌) a) := by
  intro a
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  apply hAdj.isKappaCompactObject_image hG
  exact ⟨⟨inferInstance, hG.domain.isRegular, fun _ d ↦ admitsSmallColimits_presheaves C d⟩,
    fun _ c hc ↦ (isCompletelyCompact_iff_covariantYoneda _).1
      (ambientRepresentable_completelyCompact C a) c hc⟩


/-- A single continuity rank bounds all the presheaf representables after
the original inverse image. -/
theorem compactImages_above_continuityRank {C : SSet.{u}} {X : SSet.{max (u+1) w}} [X.Quasicategory]
    {L : PresheafAmbient.presheaves.{u,w} C ⟶ X} {G : X ⟶ PresheafAmbient.presheaves.{u,w} C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) {μ τ : Cardinal.{u}}
    (hG : IsSmallKappaContinuous.{max (u+1) w,u,u} G μ) (hτ : τ.IsRegular) (hμτ : μ ≤ τ) :
    ∀ a : ambientSite.{u,w} C _⦋0⦌,
      IsKappaCompactObject.{max (u+1) w,u,u} τ ((yoneda C ≫ L).app (op ⦋0⦌) a) := by
  apply compactImage_of_continuousPushforward hAdj
  refine ⟨⟨hG.domain.quasicategory, hτ, ?_⟩, hG.codomain, ?_⟩
  · intro K inst hK d
    exact hG.domain.exists_colimit (hK.of_le hG.domain.isRegular hμτ) d
  · intro K inst hK c hc
    exact hG.preserves_colimit (hK.of_le hG.domain.isRegular hμτ) c hc

end CompactImage

/-- The compact model and reflector at one rank. The finite-limit
inclusion is the composite through the actual compact full subcategory.
The existence of these data above an arbitrary bound is the compact-site
presentation input (Hub #3331 and #3342). -/
structure CompactSitePresentation (X : SSet.{max (u+1) w}) (τ : Cardinal.{u}) where
  site : SSet.{u}
  siteQuasicategory : site.Quasicategory
  siteLimits : AdmitsFiniteColimits site.op
  model : ambientSite.{u,w} site ⟶ (fullSubcategory X
    (fun x ↦ IsKappaCompactObject.{max (u+1) w,u,u} τ (HomotopyCategory.objEquiv x)) : SSet)
  modelEquivalence : categoricalEquivalences model
  inclusionFullyFaithful : SimplicialMap.IsFullyFaithful (model ≫ (fullSubcategory X
    (fun x ↦ IsKappaCompactObject.{max (u+1) w,u,u} τ (HomotopyCategory.objEquiv x))).ι)
  reflector : PresheafAmbient.presheaves.{u,w} site ⟶ X
  embedding : X ⟶ PresheafAmbient.presheaves.{u,w} site
  adjunction : IsQuasicategoryLeftAdjoint reflector embedding
  fullyFaithful : SimplicialMap.IsFullyFaithful embedding
  leftExact : IsLeftExact reflector
  yonedaComparison : AreHomotopic (yoneda site ≫ reflector) (model ≫ (fullSubcategory X
    (fun x ↦ IsKappaCompactObject.{max (u+1) w,u,u} τ (HomotopyCategory.objEquiv x))).ι)

/-- The left exactness extension input for Proposition 6.1.5.2 (Hub #3340)
is applied to the colimit-preserving extension selected by 5.1.5.6. -/
def PreservesLimitsOfYonedaExtension (C D : SSet.{u}) : Prop :=
  ∀ (g : C ⟶ D), IsLeftExact g →
    ∀ (E : PresheafAmbient.presheaves.{u,w} C ⟶ PresheafAmbient.presheaves.{u,w} D),
      PreservesSmallColimits.{u} E →
      AreHomotopic (ambientSiteMap.{u,w} g ≫ yoneda D) (yoneda C ≫ E) →
      IsLeftExact E

/-- The unit test for the original presheaf restriction. In this form the
comparison map is the mate map of the supplied unit, on the original
homotopy-enriched mapping objects. -/
def HasRestrictionUnit (C D : SSet.{u}) [Quasicategory (PresheafAmbient.presheaves.{u,w} C)] :
    Prop :=
  ∀ (g : C ⟶ D) (E : PresheafAmbient.presheaves.{u,w} C ⟶ PresheafAmbient.presheaves.{u,w} D),
    PreservesSmallColimits.{u} E →
    AreHomotopic (ambientSiteMap.{u,w} g ≫ yoneda D) (yoneda C ≫ E) →
    ∃ η : AdjunctionUnitTransformation E (restrict.{u,w} g), ∀ x y, IsIso (η.geometricHomMap x y)

/-- The particular pointwise left Kan extension used to compare with the
chosen Yoneda extension. -/
noncomputable def restrictionLeftKan {C D : SSet.{u}} (g : C ⟶ D) :
    PresheafAmbient.presheaves.{u,w} C ⟶ PresheafAmbient.presheaves.{u,w} D :=
  (exists_leftAdjoint_restrict.{u,w} g).choose

theorem restrictionLeftKan_isLeftAdjoint {C D : SSet.{u}} (g : C ⟶ D) :
    IsQuasicategoryLeftAdjoint (restrictionLeftKan.{u,w} g) (restrict.{u,w} g) :=
  (exists_leftAdjoint_restrict.{u,w} g).choose_spec

/-- A coherent comparison of the Kan extension on the original Yoneda
diagram suffices to transport the adjunction to the chosen colimit extension.
The right functor remains the literal restriction. -/
theorem yonedaExtension_isLeftAdjoint_restrict {C D : SSet.{u}} (g : C ⟶ D)
    (hKan : AreHomotopic (yoneda C ≫ restrictionLeftKan.{u,w} g)
      (ambientSiteMap.{u,w} g ≫ yoneda D))
    {E : PresheafAmbient.presheaves.{u,w} C ⟶ PresheafAmbient.presheaves.{u,w} D}
    (hE : PreservesSmallColimits.{u} E)
    (hEy : AreHomotopic (ambientSiteMap.{u,w} g ≫ yoneda D) (yoneda C ≫ E)) :
    IsQuasicategoryLeftAdjoint E (restrict.{u,w} g) := by
  have h := restrictionLeftKan_isLeftAdjoint.{u,w} g
  apply leftAdjoint_of_areHomotopic h
  exact yonedaExtension_unique C (admitsSmallColimits_presheaves D) hE
    (preservesSmallColimits_of_adjunction h) (hEy.symm.trans hKan.symm)

/-- The unit on the actual chosen extension follows from its comparison on
the original Yoneda diagram with the pointwise left Kan extension. -/
theorem hasRestrictionUnit_of_yonedaComparison (C D : SSet.{u})
    (hKan : ∀ g : C ⟶ D, AreHomotopic (yoneda C ≫ restrictionLeftKan.{u,w} g)
      (ambientSiteMap.{u,w} g ≫ yoneda D)) : HasRestrictionUnit.{u,w} C D := by
  intro g E hE hEy
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (yonedaExtension_isLeftAdjoint_restrict g (hKan g) hE hEy)
  exact ⟨η, η.isIso_geometricHomMap hη⟩

section RestrictionMate

open LeanFormalizations.Quasicategories MonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- The native Yoneda transformation in the common ambient universe. -/
def yonedaChangeOfSite {C D : SSet.{u}} (g : C ⟶ D) :
    SSet.Homotopy (yoneda.{u,w} C) (ambientSiteMap.{u,w} g ≫ yoneda D ≫ restrict g) where
  h := (liftCylinderIso.{u+1,w} _).inv ≫ ambientLift.{u,w}.map (printedYonedaChangeOfSite g).h
  h₀ := by
    change SSet.ι₀ ≫ (liftCylinderIso.{u+1,w} _).inv ≫ ambientLift.{u,w}.map _ = _
    rw [← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      (printedYonedaChangeOfSite g).h₀]
    rfl
  h₁ := by
    change SSet.ι₁ ≫ (liftCylinderIso.{u+1,w} _).inv ≫ ambientLift.{u,w}.map _ = _
    rw [← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      (printedYonedaChangeOfSite g).h₁]
    simp only [Functor.map_comp, restrict]
    rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := ambientSite.{u,w} C)).isInitialObj (tensorRight Δ[1])).hom_ext _ _

/-- The actual component of a homotopy on the indexing vertex. -/
abbrev homotopyComponent {A B : SSet.{v}} {f g : A ⟶ B} (h : SSet.Homotopy f g) (a : A _⦋0⦌) :=
  Edge.ofSimplicialObjectHomotopy h.toSimplicialObjectHomotopy a

/-- Apply the Kan extension to the original Yoneda comparison. -/
def whiskerChangeOfSite {C D : SSet.{u}} (g : C ⟶ D) :
    SSet.Homotopy (yoneda C ≫ restrictionLeftKan.{u,w} g)
      ((ambientSiteMap.{u,w} g ≫ yoneda D) ≫ (restrict g ≫ restrictionLeftKan.{u,w} g)) where
  h := (yonedaChangeOfSite.{u,w} g).h ≫ restrictionLeftKan.{u,w} g
  h₀ := by
    change SSet.ι₀ ≫ (yonedaChangeOfSite g).h ≫ _ = _
    rw [← Category.assoc, (yonedaChangeOfSite g).h₀]
    rfl
  h₁ := by
    change SSet.ι₁ ≫ (yonedaChangeOfSite g).h ≫ _ = _
    rw [← Category.assoc, (yonedaChangeOfSite g).h₁]
    simp only [Category.assoc]
    rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := ambientSite.{u,w} C)).isInitialObj (tensorRight Δ[1])).hom_ext _ _

/-- Evaluate the restriction counit on the target Yoneda diagram. -/
def whiskerRestrictionCounit {C D : SSet.{u}} (g : C ⟶ D)
    (ε : SSet.Homotopy (restrict.{u,w} g ≫ restrictionLeftKan g) (𝟙 _)) :
    SSet.Homotopy ((ambientSiteMap.{u,w} g ≫ yoneda D) ≫ (restrict g ≫ restrictionLeftKan g))
      (ambientSiteMap.{u,w} g ≫ yoneda D) where
  h := ((ambientSiteMap.{u,w} g ≫ yoneda D) ▷ Δ[1]) ≫ ε.h
  h₀ := by
    change SSet.ι₀ ≫ (_ ▷ Δ[1]) ≫ ε.h = _
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ε.h₀]
    rfl
  h₁ := by
    change SSet.ι₁ ≫ (_ ▷ Δ[1]) ≫ ε.h = _
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ε.h₁, Category.comp_id]
    rfl
  rel := ((SSet.Subcomplex.isInitialBot (X := ambientSite.{u,w} C)).isInitialObj (tensorRight Δ[1])).hom_ext _ _

/-- Compose the original Yoneda comparison with the exact counit of the
restriction adjunction. The resulting coherent mate has a composition
triangle at each vertex with the two specified short edges. -/
theorem exists_yonedaRestrictionMate {C D : SSet.{u}} (g : C ⟶ D) :
    letI : (PresheafAmbient.presheaves.{u,w} D).op.Quasicategory := quasicategory_op
    ∃ (ε : AdjunctionUnitTransformation (opFunctor.map (restrict.{u,w} g))
          (opFunctor.map (restrictionLeftKan.{u,w} g))), ε.IsUnit ∧
      ∃ m : SSet.Homotopy (yoneda C ≫ restrictionLeftKan.{u,w} g) (ambientSiteMap.{u,w} g ≫ yoneda D),
        ∀ a, Nonempty ((homotopyComponent (whiskerChangeOfSite.{u,w} g) a).CompStruct
          (homotopyComponent (whiskerRestrictionCounit g ε.opCounit) a) (homotopyComponent m a)) := by
  let : (PresheafAmbient.presheaves.{u,w} C).op.Quasicategory := quasicategory_op
  let : (PresheafAmbient.presheaves.{u,w} D).op.Quasicategory := quasicategory_op
  obtain ⟨ε, hε⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (restrictionLeftKan_isLeftAdjoint.{u,w} g).op
  obtain ⟨m, hm⟩ := exists_comp_homotopies (whiskerChangeOfSite.{u,w} g)
    (whiskerRestrictionCounit g ε.opCounit)
  exact ⟨ε, hε, m, hm⟩

private theorem areHomotopic_of_invertibleComponents {A B : SSet.{v}} [B.Quasicategory]
    {f k : A ⟶ B} (m : SSet.Homotopy f k)
    (h : ∀ x, IsIso (HomotopyCategory.homMk (homotopyComponent m x))) : AreHomotopic f k := by
  apply (areHomotopic_iff_exists_equivalenceEdge _ _).2
  let e := SSet.yonedaEquiv (MonoidalClosed.curry m.h)
  have he₀ : stdSimplex.δ (1 : Fin 2) ≫ MonoidalClosed.curry m.h = SSet.yonedaEquiv.symm
      (functionSpaceVertexEquiv A B f) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have ht : uncurry (functionSpaceDiagramPoint f) = CartesianMonoidalCategory.fst A Δ[0] ≫ f := by
      have ht := uncurry_functionSpaceDiagramPoint f Δ[0]
      rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at ht
      exact ht
    have h' : A ◁ stdSimplex.δ (1 : Fin 2) = CartesianMonoidalCategory.fst A Δ[0] ≫ SSet.ι₀ := by
      rw [whiskerLeft_initialEdge]
      rfl
    change _ = uncurry (functionSpaceDiagramPoint f)
    rw [h', Category.assoc, m.h₀, ht]
  have he₁ : stdSimplex.δ (0 : Fin 2) ≫ MonoidalClosed.curry m.h = SSet.yonedaEquiv.symm
      (functionSpaceVertexEquiv A B k) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have ht : uncurry (functionSpaceDiagramPoint k) = CartesianMonoidalCategory.fst A Δ[0] ≫ k := by
      have ht := uncurry_functionSpaceDiagramPoint k Δ[0]
      rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at ht
      exact ht
    have h' : A ◁ stdSimplex.δ (0 : Fin 2) = CartesianMonoidalCategory.fst A Δ[0] ≫ SSet.ι₁ := by
      rw [whiskerLeft_finalEdge]
      rfl
    change _ = uncurry (functionSpaceDiagramPoint k)
    rw [h', Category.assoc, m.h₁, ht]
  refine ⟨e, ?_, ?_, ?_⟩
  · change ((ihom A).obj B).δ 1 e = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, he₀, Equiv.apply_symm_apply]
    exact (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm
  · change ((ihom A).obj B).δ 0 e = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, he₁, Equiv.apply_symm_apply]
    exact (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ _).symm
  · apply (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff m.h).2
    intro x
    have hx := congrArg SSet.yonedaEquiv (simplicialHomotopy_component_yoneda m x)
    rw [Equiv.apply_symm_apply] at hx
    exact (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 (h x)).map fun z ↦ z.ofEq hx)

/-- The specific Yoneda mate formed using the universal counit is invertible.
The component triangles refer to the original change-of-site transformation. -/
def HasInvertibleYonedaRestrictionMate {C D : SSet.{u}} (g : C ⟶ D) : Prop :=
  letI : (PresheafAmbient.presheaves.{u,w} D).op.Quasicategory := quasicategory_op
  ∃ ε : AdjunctionUnitTransformation (opFunctor.map (restrict.{u,w} g))
      (opFunctor.map (restrictionLeftKan.{u,w} g)), ε.IsUnit ∧
    ∃ m : SSet.Homotopy (yoneda C ≫ restrictionLeftKan.{u,w} g)
      (ambientSiteMap.{u,w} g ≫ yoneda D),
      ∀ a, Nonempty ((homotopyComponent (whiskerChangeOfSite.{u,w} g) a).CompStruct
        (homotopyComponent (whiskerRestrictionCounit g ε.opCounit) a) (homotopyComponent m a)) ∧
        IsIso (HomotopyCategory.homMk (homotopyComponent m a))

section LiftHom

universe a b

private def upEdge {X : SSet.{a}} {x y : X _⦋0⦌} (e : Edge x y) :
    Edge (X := (SSet.uliftFunctor.{b,a}).obj X) (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up e.edge) (ULift.ext e.src_eq) (ULift.ext e.tgt_eq)

private def liftEdgeEquiv {X : SSet.{a}} (x y : X _⦋0⦌) :
    Edge x y ≃ Edge (X := (SSet.uliftFunctor.{b,a}).obj X) (ULift.up x) (ULift.up y) where
  toFun := upEdge
  invFun e := Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)
  left_inv _ := Edge.ext rfl
  right_inv _ := Edge.ext rfl

private def upCompStruct {X : SSet.{a}} {x y z : X _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : e.CompStruct f g) :
    (upEdge.{a,b} e).CompStruct (upEdge.{a,b} f) (upEdge.{a,b} g) :=
  ⟨ULift.up t.simplex, ULift.ext t.d₂, ULift.ext t.d₀, ULift.ext t.d₁⟩

private theorem targetHomotopic_upEdge_iff {X : SSet.{a}} {x y : X _⦋0⦌} (e f : Edge x y) :
    TargetHomotopic e f ↔ TargetHomotopic (upEdge.{a,b} e) (upEdge.{a,b} f) := by
  have hId : upEdge.{a,b} (Edge.id y) =
      Edge.id (X := (SSet.uliftFunctor.{b,a}).obj X) (ULift.up y) := by
    apply Edge.ext
    rfl
  constructor
  · rintro ⟨t⟩
    exact ⟨hId ▸ upCompStruct.{a,b} t⟩
  · rintro ⟨t⟩
    rw [← hId] at t
    exact ⟨⟨t.simplex.down, congrArg ULift.down t.d₂, congrArg ULift.down t.d₀,
      congrArg ULift.down t.d₁⟩⟩

private def ordinaryEdgeClasses {X : SSet.{a}} [X.Quasicategory] (x y : X _⦋0⦌) :
    (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃ TargetHomotopyClass x y :=
  let E := Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)
  let e : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃
      ((EdgeHomotopyCategory.vertexEquiv (X := X)).symm x ⟶
        (EdgeHomotopyCategory.vertexEquiv (X := X)).symm y) := E.fullyFaithfulFunctor.homEquiv
  e.trans (EdgeHomotopyCategory.homEquiv _ _)

private theorem ordinaryEdgeClasses_homMk {X : SSet.{a}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : Edge x y) :
    ordinaryEdgeClasses x y (HomotopyCategory.homMk e) = TargetHomotopyClass.ofEdge e :=
  homotopyCategoryIsoEdgeHomotopyCategory_hom_map e

private def liftHomEquiv {X : SSet.{a}} [X.Quasicategory]
    (x y : X _⦋0⦌) :
    (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃
      (HomotopyCategory.mk (X := (SSet.uliftFunctor.{b,a}).obj X) (ULift.up x) ⟶
        HomotopyCategory.mk (ULift.up y)) := by
  let : ((SSet.uliftFunctor.{b,a}).obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let e : TargetHomotopyClass x y ≃
      TargetHomotopyClass (X := (SSet.uliftFunctor.{b,a}).obj X) (ULift.up x) (ULift.up y) :=
    Quotient.congr (liftEdgeEquiv.{a,b} x y) (targetHomotopic_upEdge_iff.{a,b})
  exact (ordinaryEdgeClasses x y).trans (e.trans
    (ordinaryEdgeClasses (X := (SSet.uliftFunctor.{b,a}).obj X) (ULift.up x) (ULift.up y)).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem liftHomEquiv_homMk {X : SSet.{a}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : Edge x y) :
    liftHomEquiv.{a,b} x y (HomotopyCategory.homMk e) = HomotopyCategory.homMk (upEdge.{a,b} e) := by
  let : ((SSet.uliftFunctor.{b,a}).obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let c := ordinaryEdgeClasses (X := (SSet.uliftFunctor.{b,a}).obj X) (ULift.up x) (ULift.up y)
  apply c.injective
  change c (c.symm (Quotient.congr (liftEdgeEquiv.{a,b} x y) (targetHomotopic_upEdge_iff.{a,b})
    (ordinaryEdgeClasses x y (HomotopyCategory.homMk e)))) = _
  rw [Equiv.apply_symm_apply, ordinaryEdgeClasses_homMk, ordinaryEdgeClasses_homMk]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem liftHomEquiv_comp {X : SSet.{a}} [X.Quasicategory] {x y z : X _⦋0⦌}
    (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) :
    liftHomEquiv.{a,b} x z (f ≫ g) = liftHomEquiv.{a,b} x y f ≫ liftHomEquiv.{a,b} y z g := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨d, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  change Edge x y at e
  change Edge y z at d
  rw [HomotopyCategory.homMk_comp_homMk (e.compStruct d), liftHomEquiv_homMk,
    liftHomEquiv_homMk, liftHomEquiv_homMk, HomotopyCategory.homMk_comp_homMk (upCompStruct (e.compStruct d))]

set_option backward.isDefEq.respectTransparency false in
private theorem liftHomEquiv_map {X Y : SSet.{a}} [X.Quasicategory] [Y.Quasicategory]
    (g : X ⟶ Y) {x y : X _⦋0⦌} (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    liftHomEquiv.{a,b} _ _ ((mapHomotopyCategory g).map f) =
      (mapHomotopyCategory ((SSet.uliftFunctor.{b,a}).map g)).map (liftHomEquiv.{a,b} _ _ f) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  change Edge x y at e
  change liftHomEquiv.{a,b} (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)
    ((mapHomotopyCategory g).map (HomotopyCategory.homMk e)) = _
  rw [mapHomotopyCategory_map_homMk, liftHomEquiv_homMk, liftHomEquiv_homMk,
    mapHomotopyCategory_map_homMk]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem lift_bijective_hom {X Y : SSet.{a}} [X.Quasicategory] [Y.Quasicategory]
    (R : Y ⟶ X) {x : X _⦋0⦌} {y q : Y _⦋0⦌} (θ : Edge x (R.app (op ⦋0⦌) y))
    (h : Function.Bijective (fun f : HomotopyCategory.mk y ⟶ HomotopyCategory.mk q ↦
      HomotopyCategory.homMk θ ≫ (mapHomotopyCategory R).map f)) :
    Function.Bijective (fun f :
        HomotopyCategory.mk (X := (SSet.uliftFunctor.{b,a}).obj Y) (ULift.up y) ⟶
        HomotopyCategory.mk (ULift.up q) ↦ HomotopyCategory.homMk (upEdge.{a,b} θ) ≫
          (mapHomotopyCategory ((SSet.uliftFunctor.{b,a}).map R)).map f) := by
  let i := liftHomEquiv.{a,b} y q
  let j := liftHomEquiv.{a,b} x (R.app (op ⦋0⦌) q)
  have h' := j.bijective.comp (h.comp i.symm.bijective)
  have he : (fun f :
      HomotopyCategory.mk (X := (SSet.uliftFunctor.{b,a}).obj Y) (ULift.up y) ⟶
        HomotopyCategory.mk (ULift.up q) ↦ HomotopyCategory.homMk (upEdge.{a,b} θ) ≫
          (mapHomotopyCategory ((SSet.uliftFunctor.{b,a}).map R)).map f) =
      j ∘ (fun f : HomotopyCategory.mk y ⟶ HomotopyCategory.mk q ↦
        HomotopyCategory.homMk θ ≫ (mapHomotopyCategory R).map f) ∘ i.symm := by
    funext f
    change _ = liftHomEquiv.{a,b} _ _
      (HomotopyCategory.homMk θ ≫ (mapHomotopyCategory R).map (i.symm f))
    rw [liftHomEquiv_comp, liftHomEquiv_homMk]
    have hf := (congrArg (mapHomotopyCategory ((SSet.uliftFunctor.{b,a}).map R)).map
      (Equiv.apply_symm_apply i f)).symm
    exact congrArg (HomotopyCategory.homMk (upEdge θ) ≫ ·)
      (hf.trans (liftHomEquiv_map.{a,b} R (i.symm f)).symm)
  rw [he]
  exact h'

end LiftHom

private def ambientYonedaComparisonEdge {C D : SSet.{u}} (g : C ⟶ D)
    (a : ambientSite.{u,w} C _⦋0⦌) :
    Edge ((yoneda C).app (op ⦋0⦌) a)
      ((restrict.{u,w} g).app (op ⦋0⦌) ((ambientSiteMap.{u,w} g ≫ yoneda D).app (op ⦋0⦌) a)) :=
  homotopyComponent (yonedaChangeOfSite.{u,w} g) a

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem yonedaChangeOfSite_hom_bijective {C D : SSet.{u}} (g : C ⟶ D)
    (a : ambientSite.{u,w} C _⦋0⦌) (Q : PresheafAmbient.presheaves.{u,w} D _⦋0⦌) :
    let y := (ambientSiteMap.{u,w} g ≫ yoneda D).app (op ⦋0⦌) a
    Function.Bijective (fun f : HomotopyCategory.mk y ⟶ HomotopyCategory.mk Q ↦
      HomotopyCategory.homMk (ambientYonedaComparisonEdge g a) ≫ homotopyCategoryMapHom (restrict.{u,w} g) f) := by
  obtain ⟨⟨x⟩⟩ := a
  obtain ⟨q⟩ := Q
  let θ := printedYonedaChangeOfSiteEdge g x
  have hcomp :
      ambientYonedaComparisonEdge g (ULift.up (ULift.up x)) = upEdge.{u+1,w} θ := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy
      (yonedaChangeOfSite.{u,w} g).toSimplicialObjectHomotopy (ULift.up (ULift.up x))).edge =
      SSet.yonedaEquiv.symm (ULift.up θ.edge)
    have hθ : SSet.yonedaEquiv.symm θ.edge =
        IntervalCorrespondence.intervalEdge (ULift.up x) ≫ (printedYonedaChangeOfSite g).h :=
      simplicialHomotopy_component_yoneda (printedYonedaChangeOfSite g) (ULift.up x)
    have hLift : SSet.yonedaEquiv.symm (ULift.up θ.edge) =
        (stdSimplexULiftIso.{u+1,w}.app ⦋1⦌).inv ≫
          ambientLift.{u,w}.map (SSet.yonedaEquiv.symm θ.edge) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change ULift.up θ.edge = ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm θ.edge))
      rw [Equiv.apply_symm_apply]
    rw [simplicialHomotopy_component_yoneda, hLift, hθ]
    let L := ambientLift.{u,w}
    let A := (SSet.uliftFunctor.{u+1,u}).obj C
    let i := IntervalCorrespondence.intervalEdge (K := A) (ULift.up x)
    let j := IntervalCorrespondence.intervalEdge (K := L.obj A) (ULift.up (ULift.up x))
    let c := (liftCylinderIso.{u+1,w} A).inv
    let d := (stdSimplexULiftIso.{u+1,w}.app ⦋1⦌).inv
    let t := (printedYonedaChangeOfSite g).h
    have hi : j ≫ c = d ≫ L.map i := by
      ext n z
      rfl
    change j ≫ c ≫ L.map t = d ≫ L.map (i ≫ t)
    calc
      _ = (j ≫ c) ≫ L.map t := (Category.assoc _ _ _).symm
      _ = (d ≫ L.map i) ≫ L.map t := congrArg (· ≫ L.map t) hi
      _ = _ := (Category.assoc _ _ _).trans (congrArg (d ≫ ·) (L.map_comp i t).symm)
  dsimp only
  rw [hcomp]
  exact lift_bijective_hom.{u+1,w} (printedRestriction g) θ (printedYonedaChangeOfSite_hom_bijective g x q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The mate of the actual original Yoneda comparison is invertible. Its
composition triangle uses the counit selected by the opposite universal unit. -/
theorem hasInvertibleYonedaRestrictionMate {C D : SSet.{u}} (g : C ⟶ D) :
    HasInvertibleYonedaRestrictionMate.{u,w} g := by
  let : (PresheafAmbient.presheaves.{u,w} D).op.Quasicategory := quasicategory_op
  obtain ⟨ε, hε, m, hm⟩ := exists_yonedaRestrictionMate.{u,w} g
  refine ⟨ε, hε, m, fun a ↦ ⟨hm a, ?_⟩⟩
  let θ := ambientYonedaComparisonEdge g a
  let y := (ambientSiteMap.{u,w} g ≫ yoneda D).app (op ⦋0⦌) a
  have h₀ : homotopyComponent (whiskerChangeOfSite.{u,w} g) a =
      θ.map (restrictionLeftKan.{u,w} g) := Edge.ext rfl
  have h₁ : homotopyComponent (whiskerRestrictionCounit g ε.opCounit) a =
      HigherToposTheory.counitEdge ε y := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy
      (whiskerRestrictionCounit g ε.opCounit).toSimplicialObjectHomotopy a).edge =
      SSet.yonedaEquiv.symm (Edge.ofSimplicialObjectHomotopy ε.opCounit.toSimplicialObjectHomotopy y).edge
    rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
    change (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 Δ[1]) ≫
      ((ambientSiteMap.{u,w} g ≫ yoneda D) ▷ Δ[1])) ≫ ε.opCounit.h =
        CartesianMonoidalCategory.lift (SSet.const y) (𝟙 Δ[1]) ≫ ε.opCounit.h
    rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  obtain ⟨t⟩ := hm a
  rw [h₀, h₁] at t
  exact isIso_of_counit_mate ε hε θ (homotopyComponent m a) t
    (yonedaChangeOfSite_hom_bijective.{u,w} g a)

/-- Invertibility of the coherent mate gives a universal unit for the
specified colimit-preserving extension. -/
theorem hasRestrictionUnit_of_invertibleYonedaMate (C D : SSet.{u})
    (hMate : ∀ g : C ⟶ D, HasInvertibleYonedaRestrictionMate.{u,w} g) :
    HasRestrictionUnit.{u,w} C D := by
  apply hasRestrictionUnit_of_yonedaComparison
  intro g
  obtain ⟨_, _, m, hm⟩ := hMate g
  exact areHomotopic_of_invertibleComponents m (fun a ↦ (hm a).2)

/-- The colimit extension has the universal unit for literal restriction. -/
theorem hasRestrictionUnit (C D : SSet.{u}) : HasRestrictionUnit.{u,w} C D :=
  hasRestrictionUnit_of_invertibleYonedaMate C D (fun g ↦ hasInvertibleYonedaRestrictionMate g)

end RestrictionMate

open LeanFormalizations.Quasicategories in
set_option maxHeartbeats 800000 in
/-- Assembly for HTT Lemma 6.3.4.5 with the compact-site and left exactness
inputs displayed explicitly. The right comparison has the supplied
pushforward as its target, and the second pushforward is literal
precomposition on the original space-valued presheaves. -/
theorem exists_geometricPresheafFactorization
    {C : SSet.{u}} [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {X : SSet.{max (u+1) w}} [X.Quasicategory]
    {L : PresheafAmbient.presheaves.{u,w} C ⟶ X} {G : X ⟶ PresheafAmbient.presheaves.{u,w} C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hL : IsLeftExact L)
    (hCompact : ∀ a : ambientSite.{u,w} C _⦋0⦌, ∃ μ : Cardinal.{u},
      ∀ τ : Cardinal.{u}, τ.IsRegular → μ < τ →
        IsKappaCompactObject.{max (u+1) w,u,u} τ ((yoneda C ≫ L).app (op ⦋0⦌) a))
    (hSites : ∀ μ : Cardinal.{u}, ∃ τ : Cardinal.{u},
      τ.IsRegular ∧ μ < τ ∧ Nonempty (CompactSitePresentation.{u,w} X τ))
    (hExtension : ∀ D : SSet.{u}, PreservesLimitsOfYonedaExtension.{u,w} C D)
    (hRestriction : (letI := hL.1; ∀ D : SSet.{u}, HasRestrictionUnit.{u,w} C D) :=
      fun D ↦ hasRestrictionUnit C D) :
    ∃ (τ : Cardinal.{u}) (P : CompactSitePresentation.{u,w} X τ) (g : C ⟶ P.site)
      (E : PresheafAmbient.presheaves.{u,w} C ⟶ PresheafAmbient.presheaves.{u,w} P.site),
      τ.IsRegular ∧ IsLeftExact g ∧ IsLeftExact E ∧
      IsQuasicategoryLeftAdjoint E (restrict.{u,w} g) ∧
      AreHomotopic L (E ≫ P.reflector) ∧
      AreHomotopic (P.embedding ≫ restrict.{u,w} g) G := by
  let : (PresheafAmbient.presheaves.{u,w} C).Quasicategory := hL.1
  obtain ⟨μ, hμ⟩ := exists_uniformCompactnessBound L hCompact
  obtain ⟨τ, hτ, hμτ, ⟨P⟩⟩ := hSites μ
  let : P.site.Quasicategory := P.siteQuasicategory
  let : (ambientSite.{u,w} P.site).Quasicategory := (quasicategory_ulift_iff _).2
    ((quasicategory_ulift_iff P.site).2 inferInstance)
  let : (PresheafAmbient.presheaves.{u,w} P.site).Quasicategory := P.leftExact.1
  have hX : AdmitsSmallColimits.{u} X := by
    intro K inst d
    have hLoc : IsLocalizationFunctor P.reflector := ⟨P.embedding, P.adjunction, P.fullyFaithful⟩
    exact hLoc.hasColimitsOfShape (fun q ↦ admitsSmallColimits_presheaves P.site q) d
  obtain ⟨g, hg⟩ := exists_siteMap_of_compactImage τ L (hμ τ hτ hμτ) P.model P.modelEquivalence
  have hgLex := siteMap_leftExact P.inclusionFullyFaithful hC hL hg
  obtain ⟨E, hE, hEy⟩ := exists_yonedaExtension C (admitsSmallColimits_presheaves P.site)
    (ambientSiteMap.{u,w} g ≫ yoneda P.site)
  have hELex := hExtension P.site g hgLex E hE hEy.symm
  obtain ⟨η, hη⟩ := hRestriction P.site g E hE hEy.symm
  have hER : IsQuasicategoryLeftAdjoint E (restrict.{u,w} g) :=
    (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2
      ⟨η, (AdjunctionUnitTransformation.isUnit_iff_isIso_geometricHomMap η).2 hη⟩
  have hLeft := inverseImage_comparison hX hAdj P.adjunction hE hEy.symm P.yonedaComparison hg
  have hComposite := isQuasicategoryLeftAdjoint_comp _ _ _ _ hER P.adjunction
  have hRight := rightAdjoint_comparison hAdj hComposite hLeft
  exact ⟨τ, P, g, E, hτ, hgLex, hELex, hER, hLeft, hRight⟩

end

end HigherToposTheory.GeometricPresheafFactorization
