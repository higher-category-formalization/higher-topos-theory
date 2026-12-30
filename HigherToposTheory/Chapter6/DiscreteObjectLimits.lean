module

public import HigherToposTheory.Chapter5.TruncatedObjects
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Limits in the homotopy category of discrete objects

The ∞-category `τ≤0 C` of `0`-truncated objects of a quasicategory `C` is equivalent to the nerve of
its homotopy category, the ordinary category `h(τ≤0 C)`
([HTT Notation
5.5.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=511)). We deduce that limits of `C`
give ordinary limits of `h(τ≤0 C)`.

- `hasLimit_of_isLimitDiagram_nerve`: a functor `F : I ⥤ D` between small categories has a limit if
  the diagram `N(F)` has a limit in the ∞-category `N(D)`. This is the dual of the comparison
  `isColimitDiagram_nerveCoconeDiagram_iff` (HTT Remark 1.2.13.5), applied to `Fᵒᵖ`.
- `hasLimitsOfShape_homotopyCategory_truncatedObjects`: if `C` has limits of all diagrams of shape
  `N(I)`, then `h(τ≤0 C)` has limits of shape `I`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {I D : Type u} [SmallCategory I] [SmallCategory D]

/-- The inverse of `nerveOpIso` is natural. -/
private theorem map_nerveMap_comp_nerveOpIso_inv (F : I ⥤ D) :
    opFunctor.map (nerveMap F) ≫ (nerveOpIso D).inv = (nerveOpIso I).inv ≫ nerveMap F.op := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **Limits in the nerve of an ordinary category.** If the diagram `N(F)` has a limit in the
∞-category `N(D)`, then the functor `F : I ⥤ D` has a limit. -/
theorem hasLimit_of_isLimitDiagram_nerve {F : I ⥤ D}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve D}
    (hq : simplicialJoinInr Δ[0] (nerve I) ≫ q = nerveMap F) (h : IsLimitDiagram q) :
    HasLimit F := by
  let : (nerve D).op.Quasicategory := quasicategory_op
  let j := simplicialJoinBifunctor.map ((nerveOpIso I).hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  let q' : simplicialJoin (nerve Iᵒᵖ) (Δ[0] : SSet.{u}) ⟶ nerve Dᵒᵖ :=
    j ≫ oppositeLimitConeDiagram q ≫ (nerveOpIso D).inv
  have h' : IsColimitDiagram q' :=
    (isColimitDiagram_iff_of_iso (nerveOpIso I) _).1
      ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (nerveOpIso D).inv) _).2
          ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 h))
  have hinl : simplicialJoinInl _ _ ≫ q' = nerveMap F.op := by
    have hr := (simplicialLeftConeOpIso_inv_diagram_assoc (nerve I) (opFunctor.map q)).trans
      (opFunctor.map_comp _ _).symm
    calc
      _ = (simplicialJoinInl _ _ ≫ j) ≫ oppositeLimitConeDiagram q ≫ (nerveOpIso D).inv :=
        (Category.assoc _ _ _).symm
      _ = ((nerveOpIso I).hom ≫ simplicialJoinInl _ _) ≫ oppositeLimitConeDiagram q ≫
          (nerveOpIso D).inv := congrArg (· ≫ _) (simplicialJoinInl_naturality _ _)
      _ = (nerveOpIso I).hom ≫ (simplicialJoinInl _ _ ≫ oppositeLimitConeDiagram q) ≫
          (nerveOpIso D).inv :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
      _ = (nerveOpIso I).hom ≫ opFunctor.map (nerveMap F) ≫ (nerveOpIso D).inv := by
        rw [← hq]
        exact congrArg (fun g ↦ (nerveOpIso I).hom ≫ g ≫ (nerveOpIso D).inv) hr
      _ = nerveMap F.op := by
        rw [map_nerveMap_comp_nerveOpIso_inv, Iso.hom_inv_id_assoc]
  let v := (simplicialUndercategoryVertexEquiv (nerveMap F.op)).symm ⟨q', hinl⟩
  let c : Cocone F.op := nerveEquiv ((nerveCoconeIso F.op).inv.app (op ⦋0⦌) v)
  have hc : nerveCoconeDiagram c = q' := by
    have hv : (nerveCoconeIso F.op).hom.app (op ⦋0⦌) (nerveEquiv.symm c) = v :=
      (congrArg _ (nerveEquiv.symm_apply_apply _)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveCoconeIso F.op).inv_hom_id _) v)
    rw [nerveCoconeDiagram_eq_vertexEquiv]
    exact (congrArg (fun v ↦ (simplicialUndercategoryVertexEquiv (nerveMap F.op) v).val) hv).trans
      (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
  rw [← hc, isColimitDiagram_nerveCoconeDiagram_iff] at h'
  obtain ⟨h'⟩ := h'
  have : HasColimit F.op := ⟨⟨c, h'⟩⟩
  exact hasLimit_of_hasColimit_op F

/-- A functor whose nerve is a categorical equivalence is an equivalence of categories. -/
private theorem isEquivalence_of_isCategoricalEquivalence_nerveMap {D' : Type u} [SmallCategory D']
    {E : D ⥤ D'} (h : SimplicialMap.IsCategoricalEquivalence (nerveMap E)) : E.IsEquivalence := by
  have h₁ := h.isEquivalence_mapHomotopyCategory
  let e (D : Type u) [SmallCategory D] :=
    Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (Cat.of D))
  have h₂ : (e D).inverse ⋙ mapHomotopyCategory (nerveMap E) ⋙ (e D').functor = E := by
    have hn := nerveFunctorCompHoFunctorIso.hom.naturality E.toCatHom
    have hn' := (Iso.eq_inv_comp (nerveFunctorCompHoFunctorIso.app (Cat.of D))).2 hn.symm
    exact congrArg (·.toFunctor) hn'.symm
  have h₃ : (mapHomotopyCategory (nerveMap E) ⋙ (e D').functor).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ (e D').isEquivalence_functor
  exact h₂ ▸ @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (e D).isEquivalence_inverse h₃

/-- **Limits of discrete objects.** Let `C` be a quasicategory with limits of all diagrams of shape
`N(I)`. Then the homotopy category of its `0`-truncated objects has limits of shape `I`. -/
theorem hasLimitsOfShape_homotopyCategory_truncatedObjects {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ d : nerve I ⟶ C, ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ C,
      simplicialJoinInr Δ[0] (nerve I) ≫ q = d ∧ IsLimitDiagram q) :
    HasLimitsOfShape I (truncatedObjects 0 C : SSet.{u}).HomotopyCategory := by
  let T : SSet.{u} := truncatedObjects 0 C
  let η : T ⟶ nerve T.HomotopyCategory := nerveAdjunction.unit.app T
  have hη : SimplicialMap.IsCategoricalEquivalence η :=
    isCategoricalEquivalence_truncatedObjects_zero_nerveUnit C
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse η).1 hη.categoricalEquivalences
  have hs : SimplicialMap.IsCategoricalEquivalence s :=
    .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse s).2 ⟨η, h₂, h₁⟩)
  let E : T.HomotopyCategory ⥤ T.HomotopyCategory := (nerveFunctor.preimage
    (X := Cat.of T.HomotopyCategory) (Y := Cat.of T.HomotopyCategory) (s ≫ η)).toFunctor
  have hE : nerveMap E = s ≫ η := nerveFunctor.map_preimage
    (X := Cat.of T.HomotopyCategory) (Y := Cat.of T.HomotopyCategory) (s ≫ η)
  have : E.IsEquivalence :=
    isEquivalence_of_isCategoricalEquivalence_nerveMap (hE ▸ hs.comp hη)
  refine ⟨fun F ↦ ?_⟩
  -- The limit in `C` of a lift of the diagram consists of `0`-truncated objects.
  obtain ⟨q, hq, hl⟩ := hC (nerveMap F ≫ s ≫ (truncatedObjects 0 C).ι)
  have hr := hl.range_le_truncatedObjects (k := 0) fun v ↦ by
    rw [hq]
    exact (mem_fullSubcategory_obj_zero _ _).1
      (((nerveMap F ≫ s).app (op ⦋0⦌) v : (truncatedObjects 0 C).obj _)).2
  let q₀ : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ T := Subcomplex.lift q hr
  have hq₀ : q₀ ≫ (truncatedObjects 0 C).ι = q := Subcomplex.lift_ι _ _
  have hl₀ : IsLimitDiagram q₀ :=
    IsLimitDiagram.isLimitDiagram_truncatedObjects (by rwa [hq₀])
  have hl₁ := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hη q₀).2 hl₀
  have : HasLimit (F ⋙ E) := by
    refine hasLimit_of_isLimitDiagram_nerve ?_ hl₁
    have hi : simplicialJoinInr Δ[0] (nerve I) ≫ q₀ = nerveMap F ≫ s := by
      rw [← cancel_mono (truncatedObjects 0 C).ι, Category.assoc, hq₀, hq, Category.assoc]
    rw [← Category.assoc, hi, Category.assoc, ← hE]
    rfl
  exact Adjunction.hasLimit_of_comp_equivalence F E

end

end HigherToposTheory
