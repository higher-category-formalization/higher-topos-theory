module

public import HigherToposTheory.Chapter5.IndOrdinaryCategories
public import HigherToposTheory.Chapter5.IndSmallColimitCocompletion
public import Mathlib.CategoryTheory.FintypeCat
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.PresheafRecognition
import Mathlib.CategoryTheory.Limits.FintypeCat
import all HigherToposTheory.Chapter5.IndSmallColimitCocompletion

/-!
# Functors out of the ∞-category of Ind-objects of finite sets

We apply HTT Examples 5.3.6.7 and 5.3.6.8 for `κ = ω` to nerves of ordinary categories with finite
colimits, in particular to the category of finite sets.

* `exists_isFreeCocompletion_nerve_ind`: for a small category `I` with finite colimits, the nerve of
  the ordinary category `Ind I` is obtained from `N(I)` by freely adjoining small colimits relative
  to finite colimits. The universal property concerns functors to arbitrary ∞-categories with small
  colimits, not only to ordinary ones.
* `finiteSets_not_isFreeCocompletion_smallShapes_empty`: the relations cannot be dropped. The Yoneda
  embedding of finite sets into Ind-objects freely adjoins filtered colimits without relations, but
  it does not freely adjoin all small colimits without relations. If it did, every constant functor
  out of finite sets would preserve the initial object.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsKappaSmall exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace IndFreeCocompletionExamples

noncomputable section

/-! ### Nerves of ordinary categories with finite colimits -/

/-- The nerve of an ordinary category with finite colimits has finite colimits as an ∞-category. -/
theorem isKappaClosed_nerve_of_hasFiniteColimits (I : Type u) [SmallCategory I]
    [HasFiniteColimits I] : IsKappaClosed (nerve I) Cardinal.aleph0.{u} := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} hK p ↦ ?_⟩
  have : K.Finite := (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).1 hK
  obtain ⟨P, _, _, _, f, hf⟩ := exists_isCofinal_nerve_finite_poset K
  obtain ⟨F, hF⟩ : ∃ F : P ⥤ I, nerveMap F = f ≫ p := by
    obtain ⟨F, hF⟩ := (nerveFunctor.{u, u}).map_surjective (X := Cat.of P) (Y := Cat.of I) (f ≫ p)
    exact ⟨F.toFunctor, hF⟩
  have := Fintype.ofFinite P
  obtain ⟨c, hc, hcc⟩ := exists_colimit_of_isCofinal hf p ⟨nerveCoconeDiagram (colimit.cocone F),
    (nerveCoconeDiagram_inl _).trans hF,
    (isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨colimit.isColimit F⟩⟩
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

private theorem indObjects_aleph0_eq (C : SSet.{u}) :
    indObjects C Cardinal.aleph0.{u + 1} = indObjects C Cardinal.aleph0.{u} := by
  refine congrArg (fullSubcategory _) (funext fun F ↦ propext ?_)
  rw [← Cardinal.lift_aleph0.{u + 1, u}]
  exact isKappaFiltered_lift_iff _ _

/-- For a small category `I` with finite colimits, the nerve of `Ind I` is obtained from `N(I)` by
freely adjoining small colimits subject to the relation that finite colimits are kept. -/
theorem exists_isFreeCocompletion_nerve_ind (I : Type u) [SmallCategory I] [HasFiniteColimits I] :
    ∃ j : (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) ⟶ nerve (AsSmall.{u + 1} (Ind I)),
      IsFreeCocompletion smallShapes.{u, u + 1}
        {x | IsKappaSmall x.1 Cardinal.aleph0.{u} ∧ IsColimitDiagram x.2} j := by
  obtain ⟨e, he⟩ : ∃ e : (indObjects (nerve I) Cardinal.aleph0.{u} : SSet.{u + 1}) ⟶
      nerve (AsSmall.{u + 1} (Ind I)), categoricalEquivalences e := by
    rw [← indObjects_aleph0_eq]
    obtain ⟨e, he⟩ := exists_isCategoricalEquivalence_indObjects_nerve_ind I
    exact ⟨e, he.categoricalEquivalences⟩
  exact ⟨_, (isFreeCocompletion_indYonedaEmbedding_of_isKappaClosed
    (isKappaClosed_nerve_of_hasFiniteColimits I)).comp_categoricalEquivalences he⟩

private theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have h := congrArg SSet.yonedaEquiv ((SSet.const_comp (X := Δ[0]) x
    (SSet.const y : X ⟶ Y)).symm.trans (SSet.comp_const _ _))
  rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h

/-! ### The relations are needed -/

/-- Let `C` have `κ`-small colimits. If some objects `x` and `y` of `C` are not equivalent, then the
Yoneda embedding `C ⟶ Ind_κ(C)` does not freely adjoin small colimits without relations. -/
theorem not_isFreeCocompletion_smallShapes_empty {C : SSet.{u}} {κ : Cardinal.{u}}
    [C.Quasicategory] (hC : IsKappaClosed C κ) (x y : C _⦋0⦌)
    (hxy : IsEmpty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)) :
    ¬ IsFreeCocompletion smallShapes.{u, u + 1} ∅ (indYonedaEmbedding C κ hC.isRegular) := by
  intro h
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C
  let j := indYonedaEmbedding C κ hC.isRegular
  have hκ : IsKappaSmall (⊥_ SSet.{u + 1}) κ := by
    have : IsEmpty (⊥_ SSet.{u + 1}).N := ⟨fun x ↦ PEmpty.elim
      ((initial.to ((SimplicialObject.const (Type (u + 1))).obj PEmpty)).app _ x.simplex)⟩
    exact hasCardinalLT_of_finite _ κ hC.isRegular.aleph0_le
  obtain ⟨c, -, hc⟩ := exists_colimit_lift_of_isKappaClosed hC hκ (initial.to U)
  let v := simplicialRightConeVertex (⊥_ SSet.{u + 1})
  -- Every object of `C` is equivalent to the initial one.
  have key (z : C _⦋0⦌) : Nonempty (HomotopyCategory.mk (c.app (op ⦋0⦌) v) ≅
      HomotopyCategory.mk (X := U) (ULift.up z)) := by
    obtain ⟨f, hf, hfz⟩ := h.exists_extension h.admits
      (g := SSet.const (j.app (op ⦋0⦌) (ULift.up z))) fun _ _ h ↦ (Set.notMem_empty _ h).elim
    have hp := ((preservesColimitsIndexedBy_smallShapes_indObjects_iff hC f).1 hf).2 hκ c hc
    have hq : IsColimitDiagram (c ≫ SSet.const (j.app (op ⦋0⦌) (ULift.up z))) :=
      (isColimitDiagram_comp_iff_of_areHomotopic hfz c).1 hp
    have hq' := preservesColimitsIndexedBy_indYonedaEmbedding hC.isRegular hκ c hc
    obtain ⟨i⟩ := (areHomotopic_of_isColimitDiagram_same_base hq' hq
      (initial.hom_ext _ _)).nonempty_iso_app v
    obtain ⟨ff⟩ := (indYonedaEmbedding_isFullyFaithful C κ hC.isRegular).ordinary
    have hz : (c ≫ SSet.const (j.app (op ⦋0⦌) (ULift.up z))).app (op ⦋0⦌) v =
        j.app (op ⦋0⦌) (ULift.up z) := by
      rw [SSet.comp_const]
      exact const_app_zero _ _
    exact ⟨ff.preimageIso (i ≪≫ eqToIso (congrArg HomotopyCategory.mk hz))⟩
  obtain ⟨a⟩ := key x
  obtain ⟨b⟩ := key y
  exact hxy.false ((homotopyCategoryULiftEquivalence.{u + 1} C).functor.mapIso (a.symm ≪≫ b))

/-! ### Finite sets -/

private instance : HasFiniteColimits FintypeCat.Skeleton.{u} :=
  ⟨fun _ _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence FintypeCat.Skeleton.equivalence.functor⟩

/-- The Yoneda embedding of the category of finite sets freely adjoins small filtered colimits
without relations, and it freely adjoins small colimits relative to finite colimits. It does not
freely adjoin small colimits without relations. -/
theorem finiteSets_not_isFreeCocompletion_smallShapes_empty :
    IsFreeCocompletion (smallFilteredShapes.{u, u + 1, u} Cardinal.aleph0) ∅
        (indYonedaEmbedding (nerve FintypeCat.Skeleton.{u}) Cardinal.aleph0.{u}
          Cardinal.isRegular_aleph0) ∧
      IsFreeCocompletion smallShapes.{u, u + 1}
        {x | IsKappaSmall x.1 Cardinal.aleph0.{u} ∧ IsColimitDiagram x.2}
        (indYonedaEmbedding (nerve FintypeCat.Skeleton.{u}) Cardinal.aleph0.{u}
          Cardinal.isRegular_aleph0) ∧
      ¬ IsFreeCocompletion smallShapes.{u, u + 1} ∅
        (indYonedaEmbedding (nerve FintypeCat.Skeleton.{u}) Cardinal.aleph0.{u}
          Cardinal.isRegular_aleph0) := by
  have hC := isKappaClosed_nerve_of_hasFiniteColimits FintypeCat.Skeleton.{u}
  refine ⟨isFreeCocompletion_indYonedaEmbedding _ _,
    isFreeCocompletion_indYonedaEmbedding_of_isKappaClosed hC,
    not_isFreeCocompletion_smallShapes_empty hC (nerveEquiv.symm (FintypeCat.Skeleton.mk 0))
      (nerveEquiv.symm (FintypeCat.Skeleton.mk 1)) ⟨fun i ↦ ?_⟩⟩
  -- A map from the first object to the second one would be a map from a point to the empty set.
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom i.inv
  have g : FintypeCat.Skeleton.mk.{u} 1 ⟶ FintypeCat.Skeleton.mk 0 := nerve.homEquiv e
  exact (g (ULift.up (0 : Fin 1))).down.elim0

end

end IndFreeCocompletionExamples
