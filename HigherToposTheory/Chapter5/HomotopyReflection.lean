module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.SiftedPresheafGeneration
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Functors which reflect homotopies

Homotopic maps are the isomorphic objects of a functor category. A fully faithful functor
reflects homotopies, and the universe lift of simplicial sets preserves and reflects them.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (exists_coherentCylinder_of_functionSpaceIsoClass_eq
  functionSpaceIsoClass_eq_of_coherentCylinder)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem coherentIso_vertex (x : (coherentIso.{v}) _⦋0⦌) :
    x = coherentIso.x₀ ∨ x = coherentIso.x₁ := by
  have h : ∀ w : WalkingIso.{v}, w = WalkingIso.zero ∨ w = WalkingIso.one := by
    rintro ⟨⟨b⟩⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact (h (nerveEquiv x)).imp (fun h ↦ nerveEquiv.injective h) (fun h ↦ nerveEquiv.injective h)

/-- A fully faithful functor reflects homotopies between maps. -/
theorem AreHomotopic.of_comp_isFullyFaithful {K X Y : SSet.{v}} [X.Quasicategory]
    [Y.Quasicategory] {e : X ⟶ Y} (he : SimplicialMap.IsFullyFaithful e) {f g : K ⟶ X}
    (h : AreHomotopic (f ≫ e) (g ≫ e)) : AreHomotopic f g := by
  let E := essentialImageSubcategory e
  let j := toEssentialImage e
  have hj := (toEssentialImage_isCategoricalEquivalence e he).categoricalEquivalences
  let : (E : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  refine ((categoricalEquivalences_iff_postcomposition j).1 hj K).injective ?_
  rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass]
  let H' : K ⊗ coherentIso.{v} ⟶ (E : SSet.{v}) := Subcomplex.lift H
    (range_le_fullSubcategory_of_vertices _ H fun ⟨k, t⟩ ↦ by
      have hkt (w : K ⟶ X) (t : (coherentIso.{v}) _⦋0⦌)
          (hw : lift (𝟙 K) (SSet.const t) ≫ H = w ≫ e) :
          H.app (op ⦋0⦌) (k, t) = e.app (op ⦋0⦌) (w.app (op ⦋0⦌) k) := by
        have := ConcreteCategory.congr_hom (congr_app hw (op ⦋0⦌)) k
        refine Eq.trans ?_ this
        change _ = H.app (op ⦋0⦌) (k, (coherentIso.{v}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t)
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
          SimplexCategory.isTerminalZero.hom_ext _ _, op_id, CategoryTheory.Functor.map_id]
        rfl
      rcases coherentIso_vertex t with rfl | rfl
      · rw [hkt f _ h₀]
        exact ⟨HomotopyCategory.mk (f.app (op ⦋0⦌) k), ⟨Iso.refl _⟩⟩
      · rw [hkt g _ h₁]
        exact ⟨HomotopyCategory.mk (g.app (op ⦋0⦌) k), ⟨Iso.refl _⟩⟩)
  refine functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_
  · apply (cancel_mono E.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, h₀, Category.assoc, toEssentialImage_ι]
  · apply (cancel_mono E.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, h₁, Category.assoc, toEssentialImage_ι]

private theorem nonempty_iso_of_ulift {Z : SSet.{u}} [Z.Quasicategory] {x y : Z _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk (show ((SSet.uliftFunctor.{u + 1, u}).obj Z) _⦋0⦌ from
      ULift.up x) ≅ HomotopyCategory.mk (ULift.up y))) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj Z).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff Z).2 inferInstance
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := exists_homMk_eq i.hom
  have : IsIso (HomotopyCategory.homMk e) := he ▸ inferInstance
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 this
  let e' : Edge x y := Edge.mk e.edge.down (congrArg ULift.down e.src_eq)
    (congrArg ULift.down e.tgt_eq)
  obtain ⟨I'⟩ := (invStruct_ulift_iff.{u, u + 1} (Z := Z) e'.edge).1 ⟨I.ofEq rfl⟩
  have : IsIso (HomotopyCategory.homMk e') :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨I'.ofEq rfl⟩
  exact ⟨asIso (HomotopyCategory.homMk e')⟩

/-- The universe lift of simplicial sets preserves homotopies between maps to a quasicategory. -/
theorem AreHomotopic.uliftFunctor_map {X Y : SSet.{u}} [Y.Quasicategory] {f g : X ⟶ Y}
    (h : AreHomotopic f g) : AreHomotopic ((SSet.uliftFunctor.{v, u}).map f)
      ((SSet.uliftFunctor.{v, u}).map g) := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  exact functionSpaceIsoClass_ulift_eq.{u, v} h

/-- The universe lift of simplicial sets reflects homotopies between maps to a quasicategory. -/
theorem AreHomotopic.of_uliftFunctor_map {X Y : SSet.{u}} [Y.Quasicategory] {f g : X ⟶ Y}
    (h : AreHomotopic ((SSet.uliftFunctor.{u + 1, u}).map f)
      ((SSet.uliftFunctor.{u + 1, u}).map g)) : AreHomotopic f g := by
  rw [areHomotopic_iff_nonempty_iso] at h ⊢
  apply nonempty_iso_of_ulift
  obtain ⟨i⟩ := h
  let e := simplicialULiftExpComparison.{u, u + 1} X Y
  let : IsIso e := isIso_simplicialULiftExpComparison _ _
  have hv (f : X ⟶ Y) : (inv e).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _
      ((SSet.uliftFunctor.{u + 1, u}).map f)) = ULift.up (functionSpaceVertexEquiv X Y f) := by
    rw [← simplicialULiftExpComparison_vertex f]
    exact ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id e) (op ⦋0⦌)) _
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫
    (mapHomotopyCategory (inv e)).mapIso i ≪≫ eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

end

end HigherToposTheory
