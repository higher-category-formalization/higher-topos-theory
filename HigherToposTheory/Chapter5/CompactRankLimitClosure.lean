module

public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
public import HigherToposTheory.Chapter5.CompactYonedaInInd

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.PrintedPresheafDensity
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.PointwiseKanExtensionExistence

/-!
# Compact objects of a larger rank and small limits

[HTT Lemma 5.4.7.5 and Proposition 5.4.7.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=468)
(April 9, 2017, printed pp. 450–451).

Both results are read off from the general mapping-space characterization of
`τ`-compact objects in a `κ`-accessible quasicategory with a `τ`-small
generator (`isKappaCompactObject_iff_essentiallyCardinalSmallSpace`) and its
limit-stability consequence (`IsKappaCompactObject.of_isLimitDiagram_kappaSmall`).

* For Lemma 5.4.7.5 the generator is the literal Yoneda factorization
  `j : C → Indκ(C)`. Every Ind-object is the apex of its own Yoneda density cone,
  whose index is `κ`-filtered.
* For Proposition 5.4.7.4 the generator is a `τ`-small model `M` of the full
  subcategory `Cκ` of `κ`-compact objects. Each density diagram of the given
  accessibility witness lands in `Cκ` and is moved to `M` along a homotopy
  inverse of the model equivalence. A homotopy of base diagrams does not change
  the colimit apex up to equivalence.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
  IsWeaklyContractible
open scoped Cardinal Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace CompactRankLimitClosure

open PointwiseKanExtension

private abbrev indProperty (C : SSet.{u}) (κ : Cardinal.{u}) :
    ObjectProperty (printedPresheaves C).HomotopyCategory :=
  fun F ↦ IsIndObject C κ (SSet.HomotopyCategory.objEquiv F)

set_option backward.isDefEq.respectTransparency false in
/-- The literal Yoneda density cone of an Ind-object, as a colimit cone in `Indκ(C)`
whose base is the Yoneda factorization of the slice projection. -/
private theorem exists_indDensityCone {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    ∃ c : simplicialRightCone (printedYonedaDensityIndex C D.val) ⟶
        (indObjects C κ : SSet.{u + 1}),
      simplicialRightConeDiagram.app (printedYonedaDensityIndex C D.val) ≫ c =
        linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) D.val) ≫
          printedIndYoneda C hκ ∧
      IsColimitDiagram c ∧ colimitConeApex c = D := by
  let K := printedYonedaDensityIndex C D.val
  let j := linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) D.val)
  let F := j ≫ printedIndYoneda C hκ
  let i := (indObjects C κ).ι
  let c := printedYonedaDensityCone C D.val
  have hBase : simplicialRightConeDiagram.app K ≫ c = F ≫ i := by
    rw [printedYonedaDensityCone_diagram, Category.assoc, printedIndYoneda_ι]
  let a := (simplicialUndercategoryVertexEquiv (F ≫ i)).symm ⟨c, hBase⟩
  have ha : (simplicialUndercategoryVertexEquiv (F ≫ i) a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hc : IsInfinityColimit (F ≫ i) a := (isInfinityColimit_iff_isColimitDiagram _ _).2
    (ha ▸ isColimitDiagram_printedYonedaDensityCone C D.val)
  have hx : (simplicialUndercategoryProjection (F ≫ i)).app (op ⦋0⦌) a = D.val := by
    have he : SSet.yonedaEquiv.symm a ≫ simplicialUndercategoryProjection (F ≫ i) =
        simplicialRightConePoint.app K ≫ c := by
      rw [simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg (simplicialRightConePoint.app K ≫ ·) ha
    calc
      _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫
          simplicialUndercategoryProjection (F ≫ i)) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      _ = D.val := by rw [he, printedYonedaDensityCone_apex, SSet.yonedaEquiv_const]
  have hm : indProperty C κ (SSet.HomotopyCategory.mk
      ((simplicialUndercategoryProjection (F ≫ i)).app (op ⦋0⦌) a)) := by
    change IsIndObject C κ _
    rw [hx]
    exact (mem_indObjects_obj_zero C κ _).1 D.property
  obtain ⟨b, hb, hCol⟩ := exists_isInfinityColimit_of_fullSubcategory (indProperty C κ) F a hc hm
  let r := simplicialUndercategoryVertexEquiv F b
  have hr : r.val ≫ i = c := by rw [← simplicialUndercategoryVertexEquiv_postcomp, hb, ha]
  have hD : colimitConeApex r.val = D := by
    apply Subtype.ext
    change i.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ r.val)) = D.val
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hr, printedYonedaDensityCone_apex,
      SSet.yonedaEquiv_const]
  exact ⟨r.val, r.property, (isInfinityColimit_iff_isColimitDiagram _ _).1 hCol, hD⟩

private theorem colimitConeApex_eq_vertex {K X : SSet.{u}} (c : simplicialRightCone K ⟶ X) :
    colimitConeApex c = c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = _
  rw [SSet.yonedaEquiv_comp]
  rfl

/-- `IsKappaSmall` is preserved by `SSet.uliftFunctor`. -/
private theorem isKappaSmall_ulift {X : SSet.{u}} {τ : Cardinal.{u}} (hX : IsKappaSmall X τ) :
    IsKappaSmall ((SSet.uliftFunctor.{u + 1, u}).obj X) τ := by
  have he : ((SSet.uliftFunctor.{u + 1, u}).obj X).N ≃ X.N :=
    { toFun := fun s ↦ SSet.N.mk s.simplex.down (by
        intro hdeg
        exact s.nonDegenerate (by
          rcases hdeg with ⟨m, α, hα, y, hy⟩
          exact ⟨m, α, hα, ULift.up y, congrArg ULift.up hy⟩))
      invFun := fun s ↦ SSet.N.mk (ULift.up s.simplex) (by
        intro hdeg
        exact s.nonDegenerate (by
          rcases hdeg with ⟨m, α, hα, y, hy⟩
          exact ⟨m, α, hα, y.down, congrArg ULift.down hy⟩))
      left_inv := fun s ↦ by
        obtain ⟨n, x, rfl⟩ := s.mk_surjective; rfl
      right_inv := fun s ↦ by
        obtain ⟨n, x, rfl⟩ := s.mk_surjective; rfl }
  exact hX.of_injective he he.injective

private theorem exists_homotopyInverse {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {e : A ⟶ B} (he : categoricalEquivalences e) :
    ∃ s : B ⟶ A, AreHomotopic (s ≫ e) (𝟙 B) := by
  obtain ⟨s, _, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem isFullyFaithful_of_categoricalEquivalences {A B : SSet.{u}} {e : A ⟶ B}
    (he : categoricalEquivalences e) : SimplicialMap.IsFullyFaithful e :=
  ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).1

end CompactRankLimitClosure

open CompactRankLimitClosure

/-- **HTT Lemma 5.4.7.5.** Let `κ ≪ τ` be regular cardinals with `τ` uncountable, let
`C` be a `τ`-small quasicategory and let `D` be an object of `Indκ(C)`. Then `D` is
`τ`-compact in `Indκ(C)` if and only if, for every vertex `x` of `C`, the right mapping
space `Map(j(x), D)` from the literal Yoneda vertex `j(x)` is essentially `τ`-small. -/
theorem isKappaCompactObject_indObjects_iff_rightMappingSpace
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hC : IsKappaSmall C τ) (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} τ D ↔
      ∀ x : C _⦋0⦌, IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
        (spaces.ofKan ⟨rightMappingSpace (printedIndYonedaVertex hκ x) D,
          rightMappingSpace_kanComplex _ _⟩) := by
  let B := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : B.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have hB : IsKappaSmall B τ := isKappaSmall_ulift hC
  let : FunctorToTypes.Small.{u} B := small_of_isKappaSmall hτ hB
  have hGen : ∀ X : (indObjects C κ : SSet.{u + 1}) _⦋0⦌, ∃ (K : SSet.{u + 1})
      (_ : FunctorToTypes.Small.{u} K) (_ : IsKappaFiltered K κ) (d : K ⟶ B)
      (c : simplicialRightCone K ⟶ (indObjects C κ : SSet.{u + 1})),
      simplicialRightConeDiagram.app K ≫ c = d ≫ printedIndYoneda C hκ ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk X) := by
    intro X
    obtain ⟨c, hBase, hCol, hApex⟩ := exists_indDensityCone hκ X
    refine ⟨_, printedYonedaDensityIndex_degreewiseSmall C X.val,
      (isKappaFiltered_printedYonedaDensityIndex_iff X.val).2
        ((mem_indObjects_obj_zero C κ X.val).1 X.property), _, c, hBase, hCol, ⟨eqToIso ?_⟩⟩
    rw [← colimitConeApex_eq_vertex, hApex]
  rw [isKappaCompactObject_iff_essentiallyCardinalSmallSpace
    (hasSmallKappaFilteredColimits_indObjects C hκ) hτ hτ₀ hκτ hB (printedIndYoneda C hκ)
    (printedIndYoneda_isFullyFaithful C hκ)
    (fun b ↦ isKappaCompactObject_printedIndYonedaVertex hκ b.down) hGen D]
  exact ⟨fun h x ↦ h (ULift.up x), fun h b ↦ h b.down⟩

/-- **HTT Proposition 5.4.7.4.** Let `X` be a `κ`-accessible quasicategory and let `τ ≫ κ`
be an uncountable regular cardinal such that the full subcategory `Xκ` of `κ`-compact
objects is essentially `τ`-small: some `τ`-small quasicategory `M` is categorically
equivalent to it. Then the full subcategory `Xτ` of `τ`-compact objects is stable under every
`κ`-small limit which exists in `X`: the apex of a limit cone over a `κ`-small simplicial
set whose base vertices are `τ`-compact is `τ`-compact. -/
theorem IsKappaCompactObject.of_isLimitDiagram_of_isKappaAccessibleQuasicategory
    {X K : SSet.{u + 1}} [X.Quasicategory] {κ τ : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hSmall : ∃ (M : SSet.{u + 1}) (_ : M.Quasicategory)
      (e : M ⟶ (fullSubcategory X (fun x ↦ IsKappaCompactObject.{u + 1, u, u} κ
        (SSet.HomotopyCategory.objEquiv x)) : SSet.{u + 1})),
      IsKappaSmall M τ ∧ categoricalEquivalences e)
    (hK : IsKappaSmall K κ) (c : simplicialLeftCone K ⟶ X) (hc : IsLimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  obtain ⟨M, hMq, e, hMτ, he⟩ := hSmall
  let : M.Quasicategory := hMq
  let P : ObjectProperty X.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{u + 1, u, u} κ (SSet.HomotopyCategory.objEquiv x)
  let S := fullSubcategory X P
  obtain ⟨hCol, B, hBq, hBs, f₀, -, hComp₀, hGen₀⟩ := hAcc
  let : FunctorToTypes.Small.{u} M := small_of_isKappaSmall hτ hMτ
  obtain ⟨s, hse⟩ := exists_homotopyInverse he
  have hComp (m : M _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ ((e ≫ S.ι).app (op ⦋0⦌) m) :=
    (mem_fullSubcategory_obj_zero P _).1 (e.app (op ⦋0⦌) m).property
  refine IsKappaCompactObject.of_isLimitDiagram_kappaSmall hCol hτ hτ₀ hκτ hMτ (e ≫ S.ι)
    ((isFullyFaithful_of_categoricalEquivalences he).comp
      (isFullyFaithful_fullSubcategory_ι P)) hComp ?_ hK c hc hBase
  intro x
  obtain ⟨J, hJs, hJ, d, c₀, hd, hc₀, ⟨i⟩⟩ := hGen₀ x
  let : FunctorToTypes.Small.{u} J := hJs
  let d₁ : J ⟶ S := Subcomplex.lift (d ≫ f₀)
    (range_le_fullSubcategory_of_vertices P _ fun j ↦ hComp₀ (d.app (op ⦋0⦌) j))
  obtain ⟨c₁, hc₁b, hc₁⟩ := hCol.exists_colimit hJ ((d₁ ≫ s) ≫ e ≫ S.ι)
  have hh : AreHomotopic (simplicialRightConeDiagram.app J ≫ c₁)
      (simplicialRightConeDiagram.app J ≫ c₀) := by
    have h := (hse.comp_left d₁).comp_right S.ι
    rw [hc₁b, hd]
    have h₁ : (d₁ ≫ s ≫ e) ≫ S.ι = (d₁ ≫ s) ≫ e ≫ S.ι := by simp only [Category.assoc]
    have h₂ : (d₁ ≫ 𝟙 _) ≫ S.ι = d ≫ f₀ := by
      rw [Category.comp_id]
      exact Subcomplex.lift_ι _ _
    rw [h₁, h₂] at h
    exact h
  obtain ⟨i'⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hc₁ hc₀ hh
  refine ⟨J, hJs, hJ, d₁ ≫ s, c₁, hc₁b, hc₁, ⟨?_⟩⟩
  rw [← colimitConeApex_eq_vertex] at i ⊢
  exact i' ≪≫ i

end

end HigherToposTheory
