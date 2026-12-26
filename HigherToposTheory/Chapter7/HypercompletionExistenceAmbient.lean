module

public import HigherToposTheory.Chapter7.HypercompletionExistence
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.AdjunctionUniverseLift
import HigherToposTheory.Chapter6.ConnectivityLocalization
import HigherToposTheory.Chapter6.ConnectivityUniverseLift
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LocalicPresheafCharacterization
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations

/-!
# Hypercompletion in any ambient universe

Transport the hypercompletion reflector from the smaller topos model.
Its right adjoint has essential image the original hypercomplete objects,
since the transported reflector inverts precisely the original
∞-connective edges.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

open LocalEquivalences AdjunctionUniverseLift LeftExactInfinityCategories

set_option backward.isDefEq.respectTransparency false in
/-- The actual inclusion of hypercomplete objects has a left adjoint which
inverts precisely the ∞-connective morphisms, in any ambient universe. -/
theorem IsInfinityTopos.exists_hypercompletion_reflector_anyUniverse
    {X : SSet.{max (u + 1) v}} (hX : IsInfinityTopos.{u, v} X) :
    ∃ L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{max (u + 1) v}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory X (hypercompleteObjects X)).ι ∧
      ∀ ⦃a b⦄ (s : Edge a b), IsIso (homMk (s.map L)) ↔ IsNConnective ⊤ s := by
  let := hX.quasicategory
  obtain ⟨X₀, hQ₀, hX₀, e, he⟩ := exists_ambientLift_isInfinityTopos hX
  let U := PresheafAmbient.ambientLift.{u, v}
  let H₀ : SSet.{u + 1} := fullSubcategory X₀ (hypercompleteObjects X₀)
  let : H₀.Quasicategory := fullSubcategory_quasicategory _
  let : (U.obj X₀).Quasicategory := (quasicategory_ulift_iff X₀).2 hQ₀
  let : (U.obj H₀).Quasicategory := (quasicategory_ulift_iff H₀).2 inferInstance
  obtain ⟨f, hf, hef, hfe⟩ := categoricalEquivalences.exists_inverse_adjunctions he
  obtain ⟨L₀, hL₀⟩ := hX₀.exists_accessibleLeftExactLocalization_hypercompletion
  have hLoc₀ : IsLocalizationFunctor L₀ :=
    ⟨_, hL₀.adjunction, isFullyFaithful_fullSubcategory_ι _⟩
  have hLocU : IsLocalizationFunctor (U.map L₀) := hLoc₀.ulift
  obtain ⟨R₀, hAdj₀, hR₀⟩ := hLocU
  let L := f ≫ U.map L₀
  let G := R₀ ≫ e
  have hAdj : IsQuasicategoryLeftAdjoint L G :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hfe hAdj₀
  have hG : SimplicialMap.IsFullyFaithful G := hR₀.comp_of_quasicategories (categoricalEquivalences.fullyFaithful he)
  have hX' := hX.of_categoricalEquivalences hf
  have hClass {a b : X _⦋0⦌} (s : Edge a b) :
      IsIso (homMk (s.map L)) ↔ IsNConnective ⊤ s := by
    let s₀ := edgeULiftDown.{v} (s.map f)
    have hs : IndAmbient.liftEdge.{u + 1, v} s₀ = s.map f := Edge.ext rfl
    have hsL : s.map L = IndAmbient.liftEdge.{u + 1, v} (s₀.map L₀) := Edge.ext rfl
    rw [hsL, ← isTruncatedMorphism_neg_two_iff_isIso,
      IndAmbient.isTruncatedMorphism_liftEdge_iff, isTruncatedMorphism_neg_two_iff_isIso,
      hL₀.isIso_homMk_map_iff_isNConnective_top hX₀,
      ← IndAmbient.isNConnective_liftEdge_iff.{u + 1, v} _ s₀, hs]
    have hmap : AreHomotopic (SSet.yonedaEquiv.symm ((s.map f).map e).edge)
        (SSet.yonedaEquiv.symm s.edge) := by
      simpa only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, Category.comp_id]
        using (hef.areHomotopic_counit (categoricalEquivalences.fullyFaithful hf)).comp_left
          (SSet.yonedaEquiv.symm s.edge)
    exact ⟨fun h ↦ (isNConnective_iff_of_areHomotopic hmap ⊤).1
      (h.map_of_leftExact_leftAdjoint (isLeftExact_of_categoricalEquivalences he) hef
        (fun K hK p ↦
          let := hK
          (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX'.admitsFiniteColimits_op) K p)),
      fun h ↦ h.map_of_leftExact_leftAdjoint (isLeftExact_of_categoricalEquivalences hf) hfe
        (fun K hK p ↦
          let := hK
          (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX.admitsFiniteColimits_op) K p)⟩
  have hInv : invertedArrows L = infinityConnectiveEdges X := by
    ext s
    let a := Edge.mk' (SSet.yonedaEquiv s)
    change Nonempty (Edge.mk' (SSet.yonedaEquiv (s ≫ L))).InvStruct ↔ IsNConnective ⊤ a
    rw [← hClass a, ← isIso_homMk_iff_nonempty_invStruct]
    have h : (Edge.mk' (SSet.yonedaEquiv (s ≫ L))).edge = (a.map L).edge := by
      rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, Edge.map_edge, Edge.mk'_edge]
    exact ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩
  let H := fullSubcategory X (hypercompleteObjects X)
  let : H.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hMem (x : X _⦋0⦌) : hypercompleteObjects X (HomotopyCategory.mk x) ↔
      ∃ y : (U.obj H₀) _⦋0⦌, Nonempty (HomotopyCategory.mk x ≅
        HomotopyCategory.mk (G.app (op ⦋0⦌) y)) := by
    change IsLocal (infinityConnectiveEdges X) x ↔ _
    rw [← hInv]
    exact isLocal_invertedArrows_iff_mem_essImage hAdj hG x
  let J := Subcomplex.lift G (range_le_fullSubcategory_of_vertices _ _ fun y ↦
    (hMem _).2 ⟨y, ⟨Iso.refl _⟩⟩)
  have hJι : J ≫ H.ι = G := Subcomplex.lift_ι _ _
  have hJff : SimplicialMap.IsFullyFaithful J :=
    AccessibleLocalization.isFullyFaithful_of_comp_right
      (isFullyFaithful_fullSubcategory_ι _) (hJι.symm ▸ hG)
  have hJ : categoricalEquivalences J := categoricalEquivalences_of_isFullyFaithful hJff
    ⟨fun z ↦ by
      induction z using HomotopyCategory.rec with
      | mk z =>
        obtain ⟨y, ⟨i⟩⟩ := (hMem z.val).1 ((mem_fullSubcategory_obj_zero _ _).1 z.property)
        have hJy : H.ι.app (op ⦋0⦌) (J.app (op ⦋0⦌) y) = G.app (op ⦋0⦌) y := rfl
        rw [← hJy] at i
        obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (hypercompleteObjects X)).ordinary
        exact ⟨HomotopyCategory.mk y, ⟨ff.preimageIso i.symm⟩⟩⟩
  obtain ⟨J', hJ', hAdjJ, -⟩ := categoricalEquivalences.exists_inverse_adjunctions hJ
  have hRight : AreHomotopic (J' ≫ G) H.ι := by
    rw [← hJι, ← Category.assoc]
    simpa only [Category.id_comp] using
      (hAdjJ.areHomotopic_counit (categoricalEquivalences.fullyFaithful hJ')).comp_right H.ι
  refine ⟨L ≫ J, (isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj hAdjJ).of_areHomotopic_right hRight, ?_⟩
  intro a b s
  obtain ⟨ff⟩ := hJff.ordinary
  let := ff.reflectsIsomorphisms
  change IsIso ((mapHomotopyCategory J).map (homMk (s.map L))) ↔ _
  exact ⟨fun _ ↦ (hClass s).1 (isIso_of_reflects_iso _ (mapHomotopyCategory J)),
    fun h ↦ let := (hClass s).2 h; inferInstance⟩

end HigherToposTheory
