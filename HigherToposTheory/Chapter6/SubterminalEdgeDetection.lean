module

public import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# Detecting maps to a subterminal object

For HTT 6.5.3.10 we will use this in a category of cones. Pull back the
subterminal object along the probe, then detect invertibility of the
projection as a limit of shape `Δ[0]`. No choice of compatible local
sections enters the construction.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp
  exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v
namespace HigherToposTheory
noncomputable section

variable {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
  {a b t : D _⦋0⦌} {f : Edge a t} {m : Edge b t}
  {A : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj D}

private theorem mapPullbackSquare (hA : IsMonoPullbackSquare A f m)
    {F : D ⟶ E} (hF : IsLeftExact F) :
    IsMonoPullbackSquare (A ≫ (ihom Δ[1]).map F) (f.map F) (m.map F) := by
  refine ⟨(isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 ?_, ?_, ?_⟩
  · have h := hF.isLimitDiagram_postcomp (K := (Λ[2, 2] : SSet.{u})) (by infer_instance)
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram A).1 hA.1)
    rw [show arrowCoherentSquare (A ≫ (ihom Δ[1]).map F) = arrowCoherentSquare A ≫ F by
      simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]]
    exact h
  · rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc, hA.2.1,
      SSet.yonedaEquiv_symm_comp]
    rfl
  · have h := hA.2.2
    rw [arrowVertexEquiv_δ_comp] at h ⊢
    rw [uncurry_natural_right, ← Category.assoc, h, SSet.yonedaEquiv_symm_comp]
    rfl

/-- Identify the actual evaluated projection; in particular it is not a
projection from an independently chosen target pullback. -/
private theorem pullbackEdge_map_edge (hA : IsMonoPullbackSquare A f m)
    {F : D ⟶ E} (hF : IsLeftExact F) :
    ((pullbackEdge hA).map F).edge = (pullbackEdge (mapPullbackSquare hA hF)).edge := by
  rw [Edge.map_edge, pullbackEdge_edge, pullbackEdge_edge, ← SSet.yonedaEquiv_comp,
    arrowVertexEquiv_δ_comp, arrowVertexEquiv_δ_comp, uncurry_natural_right, Category.assoc]

private theorem isIso_pullbackEdge_of_edge (hA : IsMonoPullbackSquare A f m)
    (ht : IsTruncatedObject (-2) t) (hb : IsTruncatedObject (-1) b) (e : Edge a b) :
    IsIso (homMk (pullbackEdge hA)) := by
  obtain ⟨T⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  obtain ⟨χ, hχ⟩ := exists_lift_of_isPullbackSquare hA (z := a) (𝟙 _) (homMk e) (T.hom_ext _ _)
  have hm : IsMonomorphism m :=
    (isTruncatedObject_source_iff_isTruncatedMorphism (ht.mono (by decide : (-2 : ℤ) ≤ -1)) m).1 hb
  have hp := (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) _).1
    (isMonomorphism_pullbackEdge hA hm)
  rw [← isTruncatedMorphism_neg_two_iff_isIso, isTruncatedMorphism_iff_isTruncatedObject_overcategory,
    isTruncatedObject_neg_two_iff_isFinal, isFinal_iff_nonempty_edge_overcategoryVertex_id hp]
  exact nonempty_edge_overcategoryVertex_of_comp_eq χ (by rw [hχ, HomotopyCategory.homMk_id])

private theorem isIso_iff_pointLimit (e : Edge a b) :
    IsIso (homMk e) ↔ IsLimitDiagram ((simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm e.edge) := by
  rw [← isTruncatedMorphism_neg_two_iff_isIso, isTruncatedMorphism_iff_isTruncatedObject_overcategory,
    isTruncatedObject_neg_two_iff_isFinal, ← simplicialOvercategoryVertexEquiv_overcategoryVertex]
  exact isInfinityLimit_iff_isLimitDiagram _ _

/-- A jointly limit-detecting family of left exact maps detects existence
of a morphism to any `(-1)`-truncated object. -/
theorem nonempty_edge_of_subterminal_of_limit_detection
    (hd : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ D, ∃ c, IsInfinityLimit p c)
    {I : Type v} {X : I → SSet.{u}} [∀ i, (X i).Quasicategory]
    (F : ∀ i, D ⟶ X i) (hF : ∀ i, IsLeftExact (F i))
    (hlim : ∀ q : simplicialJoin Δ[0] Δ[0] ⟶ D,
      (∀ i, IsLimitDiagram (q ≫ F i)) → IsLimitDiagram q)
    (hb : IsTruncatedObject (-1) b)
    (h : ∀ i, Nonempty (Edge ((F i).app (op ⦋0⦌) a) ((F i).app (op ⦋0⦌) b))) :
    Nonempty (Edge a b) := by
  let p := (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).to D
  obtain ⟨v, hv⟩ := hd (by infer_instance) p
  have := isIso_simplicialOvercategoryProjection_of_isInitial Subcomplex.isInitialBot p
  let t := (simplicialOvercategoryProjection p).app (op ⦋0⦌) v
  have ht : IsTruncatedObject (-2) t := (isTruncatedObject_neg_two_iff_isFinal _).2
    (hv.map_iso (asIso (simplicialOvercategoryProjection p)))
  obtain ⟨T⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  obtain ⟨f, -⟩ := exists_edge_of_homotopyCategory_hom (T.from (HomotopyCategory.mk a))
  obtain ⟨m, -⟩ := exists_edge_of_homotopyCategory_hom (T.from (HomotopyCategory.mk b))
  obtain ⟨A, hA⟩ := exists_isMonoPullbackSquare
    (isCartesianFibration_arrowTarget_iff_cospanLimits.2 (hd (by infer_instance))) f m
  have hi : IsIso (homMk (pullbackEdge hA)) := by
    apply (isIso_iff_pointLimit _).2
    apply hlim
    intro i
    obtain ⟨e⟩ := h i
    have hi := isIso_pullbackEdge_of_edge (mapPullbackSquare hA (hF i))
      ((hF i).isTruncatedObject_map hd _ ht) ((hF i).isTruncatedObject_map hd _ hb) e
    have he := pullbackEdge_map_edge hA (hF i)
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp, ← Edge.map_edge, he]
    exact (isIso_iff_pointLimit _).1 hi
  obtain ⟨k, -⟩ := exists_pullback_square hA
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk (pullbackEdge hA)) ≫ k)
  exact ⟨e⟩

end
end HigherToposTheory
