module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.CompletelyCompactSpaces
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresheafMappingContractibility
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter7.ClosedComplementSubtopos
import all HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Colimit-preserving functors out of spaces

Let `D` be an ∞-category with small colimits and let `F G : 𝒮 ⟶ D` be functors, where `F` preserves
small colimits and `G(pt)` is a final object of `D`. Then the space of natural transformations from
`F` to `G` is contractible (`isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits`). The
functor `G` need not preserve colimits.

For the proof, `F` is a left Kan extension of its restriction to the representable presheaves on a
point, by [HTT Theorem 5.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=345), so
transformations from `F` to `G` are transformations between the restrictions. The restriction of `G`
is a final object of the functor category.

There are two applications to the shape of an ∞-topos
([HTT, Section 7.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732)).

* For `D = 𝒮` and `F` the identity functor, the result says that the identity functor is a final
  pro-space.
* For an ∞-topos `D`, the result says that a left exact functor `𝒮 ⟶ D` which preserves small
  colimits is unique up to a unique homotopy class of equivalences.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal leftMappingSpace sectionSpace
  sectionSpaceRestriction)
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

open ClosedComplementLocality ClosedComplementSubtopos
open PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)

open PointwiseKanExtension FullInclusionKanExtension in
/-- Restriction to the representables has a left adjoint. -/
private theorem exists_leftKanAdjoint (A : SSet.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : AdmitsSmallColimits.{u} D) :
    ∃ s : (ihom (PresheafAmbient.representables.{u, u + 1} A : SSet.{u + 1})).obj D ⟶
        (ihom (PresheafAmbient.presheaves.{u, u + 1} A)).obj D,
      IsQuasicategoryLeftAdjoint s ((pre (PresheafAmbient.representables.{u, u + 1} A).ι).app D) ∧
      ∀ F : PresheafAmbient.presheaves.{u, u + 1} A ⟶ D, PreservesSmallColimits.{u} F →
        ∃ a, Nonempty (HomotopyCategory.mk (s.app (op ⦋0⦌) a) ≅
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) := by
  let P := PresheafAmbient.representativeVertices.{u, u + 1} A
  let G : PresheafAmbient.presheaves.{u, u + 1} A ⟶ ⊤_ SSet.{u + 1} := terminal.from _
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp : SSet.categoricalFibrations (terminal.from D) :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  obtain ⟨t, ht, -, himage⟩ := exists_pointwiseKanExtensionSection_leftAdjoint P (terminal.from D) G
    hp (PresheafAmbient.hasPointwiseExtensions_representables A hD)
  let e₀ := terminalSectionSpaceIso (D := D)
    ((PresheafAmbient.representables.{u, u + 1} A).ι ≫ G)
  let e := terminalSectionSpaceIso (D := D) G
  have hr : e.inv ≫ sectionSpaceRestriction (PresheafAmbient.representables.{u, u + 1} A).ι
      (terminal.from D) G ≫ e₀.hom = (pre (PresheafAmbient.representables.{u, u + 1} A).ι).app D :=
    (Iso.inv_comp_eq e).2 (terminalSectionSpaceIso_restriction _ G)
  let : (sectionSpace (terminal.from D)
      ((PresheafAmbient.representables.{u, u + 1} A).ι ≫ G)).Quasicategory := by
    obtain ⟨M, -, -⟩ := ht
    exact M.sourceQuasicategory
  let : (sectionSpace (terminal.from D) G).Quasicategory := by
    obtain ⟨M, -, -⟩ := ht
    exact M.targetQuasicategory
  refine ⟨e₀.inv ≫ t ≫ e.hom, ?_, fun F hF ↦ ?_⟩
  · have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ (isQuasicategoryLeftAdjoint_of_iso e₀.symm)
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ ht (isQuasicategoryLeftAdjoint_of_iso e))
    exact (congrArg (IsQuasicategoryLeftAdjoint _) ((Category.assoc _ _ _).trans hr)).mp h
  · let z : (sectionSpace (terminal.from D) G) _⦋0⦌ :=
      e.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F)
    have hez : e.hom.app (op ⦋0⦌) z = functionSpaceVertexEquiv _ _ F :=
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) _
    have hz : (strictSectionVertexEquiv (terminal.from D) G z).val = F := by
      apply (functionSpaceVertexEquiv _ _).injective
      rw [strictSectionVertex_projection]
      exact hez
    have hm : pointwiseExtensionObjects P (terminal.from D) G (HomotopyCategory.mk z) := by
      refine ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ ?_⟩
      rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_terminal_iff]
      have := PresheafAmbient.isPointwiseLeftKan_of_preservesSmallColimits A hF x
      rwa [← hz] at this
    rw [← himage] at hm
    obtain ⟨a, ⟨i⟩⟩ := hm
    induction a using HomotopyCategory.rec with | mk a => ?_
    refine ⟨e₀.hom.app (op ⦋0⦌) a, ⟨?_ ≪≫ (mapHomotopyCategory e.hom).mapIso i ≪≫ ?_⟩⟩
    · refine eqToIso (congrArg (fun v ↦ HomotopyCategory.mk (e.hom.app (op ⦋0⦌)
        (t.app (op ⦋0⦌) v))) ?_)
      exact ConcreteCategory.congr_hom (congr_app e₀.hom_inv_id (op ⦋0⦌)) a
    · exact eqToIso (congrArg HomotopyCategory.mk hez)

/-- Contractibility of mapping spaces is transported along an adjunction. -/
private theorem isWeaklyContractible_leftMappingSpace_of_adjunction {C D : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g) (x : C _⦋0⦌) (y : D _⦋0⦌)
    (hxy : IsWeaklyContractible (leftMappingSpace x (g.app (op ⦋0⦌) y))) :
    IsWeaklyContractible (leftMappingSpace (f.app (op ⦋0⦌) x) y) := by
  have hM := h
  obtain ⟨M, -, -⟩ := hM
  have : C.Quasicategory := M.sourceQuasicategory
  have : D.Quasicategory := M.targetQuasicategory
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  exact (isWeaklyContractible_leftMappingSpace_adjunction_iff η hη x y).1 hxy

/-- Every mapping space into a final object is contractible. -/
theorem isWeaklyContractible_leftMappingSpace_of_isFinal {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) {y : C _⦋0⦌} (hy : IsFinal C y) : IsWeaklyContractible (leftMappingSpace x y) :=
  (isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace x y).2
    ((isFinal_iff_forall_isWeaklyContractible_rightMappingSpace y).1 hy x)

/-- If the mapping space from `x` to `y` is contractible, then there is exactly one morphism from
`x` to `y` in the homotopy category. -/
theorem nonempty_unique_hom_of_isWeaklyContractible {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (h : IsWeaklyContractible (leftMappingSpace x y)) :
    Nonempty (Unique (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)) := by
  have h' := (isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace x y).1 h
  obtain ⟨v⟩ := h'.nonempty
  refine ⟨⟨⟨HomotopyCategory.homMk (edge_of_rightMappingSpace_vertex v)⟩, fun f ↦ ?_⟩⟩
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  exact homMk_eq_of_isWeaklyContractible_rightMappingSpace h' _ _

/-- Any two final objects are equivalent. -/
theorem nonempty_iso_of_isFinal {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  obtain ⟨hxy⟩ := nonempty_unique_hom_of_isWeaklyContractible
    (isWeaklyContractible_leftMappingSpace_of_isFinal x hy)
  obtain ⟨hyx⟩ := nonempty_unique_hom_of_isWeaklyContractible
    (isWeaklyContractible_leftMappingSpace_of_isFinal y hx)
  obtain ⟨hxx⟩ := nonempty_unique_hom_of_isWeaklyContractible
    (isWeaklyContractible_leftMappingSpace_of_isFinal x hx)
  obtain ⟨hyy⟩ := nonempty_unique_hom_of_isWeaklyContractible
    (isWeaklyContractible_leftMappingSpace_of_isFinal y hy)
  exact ⟨⟨hxy.default, hyx.default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Contractibility of a mapping space only depends on the source up to equivalence. -/
private theorem isWeaklyContractible_leftMappingSpace_of_iso_left {C : SSet.{u}} [C.Quasicategory]
    {x x' : C _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk x') (y : C _⦋0⦌)
    (h : IsWeaklyContractible (leftMappingSpace x y)) :
    IsWeaklyContractible (leftMappingSpace x' y) := by
  have : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨f, hf⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom e.inv
  have : IsIso (HomotopyCategory.homMk (opEdge f)) :=
    (isIso_homMk_opEdge_iff f).2 (hf ▸ Iso.isIso_inv e)
  rw [← isWeaklyContractible_rightMappingSpace_op_iff] at h ⊢
  exact (isWeaklyContractible_rightMappingSpace_iff_of_iso_right _
    (asIso (HomotopyCategory.homMk (opEdge f)))).1 h

/-- The object `pt` of the ∞-category of spaces. -/
abbrev point : spaces.{u} _⦋0⦌ := spaces.ofKan onePointSpace

/-- Spaces as presheaves on a point, in the universe used for the density cones. -/
private def pointPresheavesIso :
    PresheafAmbient.presheaves.{u, u + 1} (Δ[0] : SSet.{u}) ≅ spaces.{u} :=
  uliftFunctorSelfIso.{u + 1} _ ≪≫ presheaves.pointIso

private abbrev pointRepresentables :
    (PresheafAmbient.presheaves.{u, u + 1} (Δ[0] : SSet.{u})).Subcomplex :=
  PresheafAmbient.representables.{u, u + 1} (Δ[0] : SSet.{u})

/-- Every representable presheaf on a point corresponds to a contractible space. -/
private theorem nonempty_iso_point (x : (pointRepresentables.{u} : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (point.{u}) ≅
      HomotopyCategory.mk ((pointRepresentables.ι ≫ pointPresheavesIso.hom).app (op ⦋0⦌) x)) := by
  obtain ⟨a, ha⟩ := (mem_fullSubcategory_obj_zero _ _).1 x.property
  have ha' : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1) = a.down.down :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨printedPointYonedaIsoOnePoint.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk ?_)⟩
  rw [printedPointYonedaValue, ha']
  exact congrArg (pointPresheavesIso.{u}.hom.app (op ⦋0⦌)) ha

/-- Precomposition with an isomorphism is an isomorphism of functor categories. -/
private def preIso {A B : SSet.{u}} (e : A ≅ B) (D : SSet.{u}) :
    (ihom A).obj D ≅ (ihom B).obj D where
  hom := (pre e.inv).app D
  inv := (pre e.hom).app D
  hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id]; rfl
  inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id]; rfl

/-- The image of an equivalence of objects under a functor. -/
private def mapVertexIso {A B : SSet.{u}} (f : A ⟶ B) {x y : A _⦋0⦌}
    (j : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (f.app (op ⦋0⦌) y) :=
  (mapHomotopyCategory f).mapIso j

private theorem preIso_hom_vertex {A B D : SSet.{u}} (e : A ≅ B) (F : B ⟶ D) :
    (preIso e D).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (e.hom ≫ F)) =
      functionSpaceVertexEquiv _ _ F :=
  (functionSpaceVertexEquiv_pre e.inv (e.hom ≫ F)).trans (congrArg _ (e.inv_hom_id_assoc F))

private theorem preservesSmallColimits_iso_comp {A B D : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] (e : A ≅ B) {F : B ⟶ D} (hF : PreservesSmallColimits.{u} F) :
    PreservesSmallColimits.{u} (e.hom ≫ F) := by
  intro K _ q hq
  have h := IsQuasicategoryLeftAdjoint.isColimitDiagram_comp
    (isQuasicategoryLeftAdjoint_of_iso e) q hq
  exact (congrArg (IsColimitDiagram (K := K)) (Category.assoc q e.hom F)).mp (hF (q ≫ e.hom) h)

/-- Left adjoints of restrictions, transported along an isomorphism of sources. -/
private theorem exists_leftKanAdjoint_of_iso {R A B D : SSet.{u + 1}} [A.Quasicategory]
    [B.Quasicategory] [D.Quasicategory] (e : A ≅ B) (i : R ⟶ A)
    (h : ∃ s : (ihom R).obj D ⟶ (ihom A).obj D,
      IsQuasicategoryLeftAdjoint s ((pre i).app D) ∧
      ∀ F : A ⟶ D, PreservesSmallColimits.{u} F →
        ∃ a, Nonempty (HomotopyCategory.mk (s.app (op ⦋0⦌) a) ≅
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F))) :
    ∃ s : (ihom R).obj D ⟶ (ihom B).obj D,
      IsQuasicategoryLeftAdjoint s ((pre (i ≫ e.hom)).app D) ∧
      ∀ F : B ⟶ D, PreservesSmallColimits.{u} F →
        ∃ a, Nonempty (HomotopyCategory.mk (s.app (op ⦋0⦌) a) ≅
          HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F)) := by
  obtain ⟨s, hs, hs'⟩ := h
  have : ((ihom A).obj D).Quasicategory := quasicategory_ihom _ _
  have : ((ihom B).obj D).Quasicategory := quasicategory_ihom _ _
  refine ⟨s ≫ (preIso e D).hom, ?_, fun F hF ↦ ?_⟩
  · have h := isQuasicategoryLeftAdjoint_comp _ _ _ _ hs
      (isQuasicategoryLeftAdjoint_of_iso (preIso e D))
    refine (congrArg (IsQuasicategoryLeftAdjoint _) ?_).mp h
    rw [pre_map]
    rfl
  · obtain ⟨a, ⟨j⟩⟩ := hs' (e.hom ≫ F) (preservesSmallColimits_iso_comp e hF)
    have h : HomotopyCategory.mk ((s ≫ (preIso e D).hom).app (op ⦋0⦌) a) ≅
        HomotopyCategory.mk ((preIso e D).hom.app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ _ (e.hom ≫ F))) :=
      mapVertexIso (preIso e D).hom j
    rw [preIso_hom_vertex] at h
    exact ⟨a, ⟨h⟩⟩

/-- **Initiality of colimit-preserving functors out of spaces.** Let `D` have small colimits, let
`F : 𝒮 ⟶ D` preserve small colimits, and let `G : 𝒮 ⟶ D` be a functor whose value at the point is
a final object of `D`. Then the space of natural transformations from `F` to `G` is contractible. -/
theorem isWeaklyContractible_leftMappingSpace_of_preservesSmallColimits {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : AdmitsSmallColimits.{u} D) {F G : spaces.{u} ⟶ D}
    (hF : PreservesSmallColimits.{u} F) (hG : IsFinal D (G.app (op ⦋0⦌) point)) :
    IsWeaklyContractible (leftMappingSpace (functionSpaceVertexEquiv _ _ F)
      (functionSpaceVertexEquiv _ _ G)) := by
  have : ((ihom spaces.{u}).obj D).Quasicategory := quasicategory_ihom _ _
  have : ((ihom (pointRepresentables.{u} : SSet.{u + 1})).obj D).Quasicategory :=
    quasicategory_ihom _ _
  obtain ⟨s, hs, hs'⟩ := exists_leftKanAdjoint_of_iso pointPresheavesIso.{u}
    pointRepresentables.{u}.ι (exists_leftKanAdjoint (Δ[0] : SSet.{u}) hD)
  obtain ⟨a, ⟨j⟩⟩ := hs' F hF
  refine isWeaklyContractible_leftMappingSpace_of_iso_left j _
    (isWeaklyContractible_leftMappingSpace_of_adjunction hs a _
      (isWeaklyContractible_leftMappingSpace_of_isFinal a ?_))
  -- The restriction of `G` to the representables takes final values.
  rw [functionSpaceVertexEquiv_pre]
  refine SliceClassification.isFinal_functor_of_pointwise fun x ↦ ?_
  rw [evalAtVertex_app_functionSpaceVertexEquiv]
  obtain ⟨k⟩ := nonempty_iso_point x
  exact isFinal_of_nonempty_iso hG ⟨(mapHomotopyCategory G).mapIso k⟩

end

end HigherToposTheory.ToposShape
