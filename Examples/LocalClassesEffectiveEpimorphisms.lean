module

import HigherToposTheory.Chapter6.LocalClassesEffectiveEpimorphisms
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all Examples.SmallColimitDescentCoproducts
import all Examples.SpacesEffectiveEpimorphisms

/-!
Two classes of morphisms for HTT Proposition 6.2.3.14.

The equivalences in an ∞-topos form a local class. So a morphism is an equivalence if its pullback
along an effective epimorphism is one.

The morphisms with a section are stable under pullbacks but do not form a local class in `spaces`.
The base point `pt ⟶ B(ℤ/2)` is an effective epimorphism, and its pullback along itself has a
section, the diagonal. But the base point has no section.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.LocalEquivalences
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms
open LeanFormalizations.Quasicategories (arrowEndpoint exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u v

noncomputable section

/-! ### Equivalences -/

section Equivalences

variable {X : SSet.{max (u + 1) v}}

private theorem isLocalMorphismClass_equivalences (hX : IsInfinityTopos.{u, v} X) :
    IsLocalMorphismClass.{max (u + 1) v, u}
      ({f | IsEquivalenceEdge f} : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ X)) := by
  let : X.Quasicategory := hX.quasicategory_ambient
  refine (hX.isLocalMorphismClass_iff_isCartesianColimitStable fun F hF h ↦
    isEquivalenceEdge_source_of_isCartesianEdge
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hF) h).2 ?_
  intro K hK α h₀ h₁ hα hS
  have hα' : IsColimitDiagram α :=
    (HigherToposTheory.SmallColimitDescent.isColimitDiagram_arrow_iff
      (fun d ↦ hX.admitsSmallColimits d) α).2 ⟨h₀, h₁⟩
  refine ⟨(hX.isColimitDiagram_iff_isCartesianTransformation h₁ hα).1 h₀, ?_⟩
  exact (isLeast_isStronglySaturated_equivalences hX.admitsSmallColimits).1.colimit hK hα' hS

/-- Equivalences in an ∞-topos descend along effective epimorphisms. -/
example (hX : IsInfinityTopos.{u, v} X) :
    DescendsAlongEffectiveEpimorphisms
      ({f | IsEquivalenceEdge f} : Set ((Δ[1] : SSet.{max (u + 1) v}) ⟶ X)) :=
  have h := isLocalMorphismClass_equivalences hX
  (hX.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms h.1 h.2.1).1 h

end Equivalences

/-! ### Morphisms with a section -/

/-- The morphisms with a section in the homotopy category. -/
private def Split (X : SSet.{u}) [X.Quasicategory] : Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  {f | IsSplitEpi (HomotopyCategory.homMk (arrowVertexEdge ((arrowVertexEquiv X).symm f)))}

private theorem mem_split_iff {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (e : X.Edge x y)
    (f : (Δ[1] : SSet.{u}) ⟶ X) (h : e.edge = SSet.yonedaEquiv f) :
    f ∈ Split X ↔ IsSplitEpi (HomotopyCategory.homMk e) := by
  have hf := arrowVertexEdge_edge_eq ((arrowVertexEquiv X).symm f)
  rw [Equiv.apply_symm_apply, ← h] at hf
  change IsSplitEpi (HomotopyCategory.homMk (arrowVertexEdge ((arrowVertexEquiv X).symm f))) ↔ _
  generalize arrowVertexEdge ((arrowVertexEquiv X).symm f) = e' at hf ⊢
  generalize (arrowEndpoint X 0).app (op ⦋0⦌) ((arrowVertexEquiv X).symm f) = x' at e' hf ⊢
  generalize (arrowEndpoint X 1).app (op ⦋0⦌) ((arrowVertexEquiv X).symm f) = y' at e' hf ⊢
  obtain rfl : x' = x := by rw [← e'.src_eq, ← e.src_eq, hf]
  obtain rfl : y' = y := by rw [← e'.tgt_eq, ← e.tgt_eq, hf]
  rw [Edge.ext hf]

section PullbackSquares

variable {X : SSet.{u}} [X.Quasicategory] {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X}

private theorem mem_split_vertex_iff (y : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    arrowVertexEquiv X (SSet.yonedaEquiv y) ∈ Split X ↔
      IsSplitEpi (HomotopyCategory.homMk (arrowVertexEdge (SSet.yonedaEquiv y))) :=
  mem_split_iff _ _ (arrowVertexEdge_edge_eq _)

private theorem isSplitEpi_source {s t : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (E : Edge s t)
    (hE : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm E.edge))
    (ψ : HomotopyCategory.mk ((arrowEndpoint X 1).app _ s) ⟶
      HomotopyCategory.mk ((arrowEndpoint X 0).app _ t))
    (h : ψ ≫ HomotopyCategory.homMk (arrowVertexEdge t) =
      HomotopyCategory.homMk (E.map (arrowEndpoint X 1))) :
    IsSplitEpi (HomotopyCategory.homMk (arrowVertexEdge s)) := by
  obtain ⟨χ, hχ⟩ := exists_lift_of_isCartesianEdge E hE (𝟙 _) ψ (h.trans (Category.id_comp _).symm)
  exact ⟨⟨χ, hχ⟩⟩

private def arrowEdge (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    Edge (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F))
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) :=
  Edge.mk (SSet.yonedaEquiv F) (stdSimplex.yonedaEquiv_δ_comp _ _).symm
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm

private theorem isPullbackStableArrowClass_split : IsPullbackStableArrowClass (Split X) := by
  intro F hF h
  rw [mem_split_vertex_iff] at h ⊢
  obtain ⟨⟨σ, hσ⟩⟩ := h
  refine isSplitEpi_source (arrowEdge F)
    ((Equiv.symm_apply_apply SSet.yonedaEquiv F).symm ▸
      (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hF)
    (HomotopyCategory.homMk ((arrowEdge F).map (arrowEndpoint X 1)) ≫ σ) ?_
  rw [Category.assoc, hσ, Category.comp_id]

omit [X.Quasicategory] in
private theorem eqToHom_comp_homMk {x x' z : X _⦋0⦌} (e : X.Edge x z) (e' : X.Edge x' z)
    (h : e.edge = e'.edge) (hx : x = x') :
    eqToHom (congrArg HomotopyCategory.mk hx) ≫ HomotopyCategory.homMk e' =
      HomotopyCategory.homMk e := by
  subst hx
  rw [Edge.ext h, eqToHom_refl, Category.id_comp]

/-- If the morphisms with a section descend along `f`, then `f` has a section, since the pullback of
`f` along itself has one. -/
private theorem mem_split_of_descends (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hS : DescendsAlongEffectiveEpimorphisms (Split X)) {x y : X _⦋0⦌} (e : X.Edge x y)
    (he : IsEffectiveEpimorphism e) : IsSplitEpi (HomotopyCategory.homMk e) := by
  let f := SSet.yonedaEquiv.symm e.edge
  let v := (arrowVertexEquiv X).symm f
  obtain ⟨F, hF₀, hF₁, hF⟩ := hp.2 f (SSet.yonedaEquiv.symm v) (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, ← (arrowVertexEdge v).tgt_eq, arrowVertexEdge_edge_eq,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hv : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = f := by
    rw [hF₀, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hfe : e.edge = SSet.yonedaEquiv f := (Equiv.apply_symm_apply _ _).symm
  have h := hS F ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hF) ?_ ?_
  · rw [hv] at h
    exact (mem_split_iff e f hfe).1 h
  · rw [hF₁, ← hfe]
    obtain ⟨g, rfl, rfl⟩ := e
    exact he
  · rw [mem_split_vertex_iff]
    have hE : ((arrowEdge F).map (arrowEndpoint X 1)).edge =
        (arrowVertexEdge (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F))).edge := by
      rw [arrowVertexEdge_edge_eq, hv, ← hF₁]
      exact (SSet.yonedaEquiv_comp F (arrowEndpoint X 1)).symm
    have hs := ((arrowEdge F).map (arrowEndpoint X 1)).src_eq.symm.trans
      ((congrArg (X.δ 1) hE).trans (arrowVertexEdge _).src_eq)
    exact isSplitEpi_source (arrowEdge F) ((Equiv.symm_apply_apply SSet.yonedaEquiv F).symm ▸ hF)
      (eqToHom (congrArg HomotopyCategory.mk hs)) (eqToHom_comp_homMk _ _ hE hs)

end PullbackSquares

private theorem hom_pt_subsingleton (f g : HomotopyCategory.mk (spaces.ofKan (KanCat.of pt)) ⟶
    HomotopyCategory.mk (spaces.ofKan (KanCat.of pt))) : f = g := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  rw [← spacesEdgeOfHom_spacesHom e, ← spacesEdgeOfHom_spacesHom e']
  congr 2

private theorem not_isSplitEpi_basepoint :
    ¬ IsSplitEpi (HomotopyCategory.homMk (spacesEdge basepoint)) := by
  rintro ⟨⟨σ, hσ⟩⟩
  exact not_isIso_basepoint ⟨σ, hom_pt_subsingleton _ _, hσ⟩

private theorem not_descends_split :
    ¬ DescendsAlongEffectiveEpimorphisms (Split spaces.{0}) := fun h ↦
  not_isSplitEpi_basepoint (mem_split_of_descends
    (IsInfinityTopos.hasSmallUniversalColimits_anyUniverse spacesTopos Δ[0]).1 h _
    isEffectiveEpimorphism_basepoint)

/-- The morphisms of spaces with a section are stable under pullbacks but are not a local class. -/
example : IsPullbackStableArrowClass (Split spaces.{0}) ∧
    ¬ IsLocalMorphismClass.{1, 0} (Split spaces.{0}) :=
  ⟨isPullbackStableArrowClass_split, fun h ↦ not_descends_split
    ((spacesTopos.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms h.1 h.2.1).1 h)⟩

end
