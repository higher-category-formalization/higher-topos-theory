module

public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies
public import HigherToposTheory.Chapter7.ToposShape.ProSpaces
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.ContinuousFunctorLimits
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.ExponentialAdjunctions
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies

/-!
# Morphisms of pro-spaces

In the homotopy category of `Pro(𝒮)`, the morphisms from the pro-space `G` to the pro-space `F` are
the morphisms from `F` to `G` in the homotopy category of `Fun(𝒮, 𝒮)`. The direction changes because
`Pro(𝒮)` is defined as an opposite.

* `opHomEquiv`: morphisms in the homotopy category of the opposite of an ∞-category.
* `proHomEquiv`: the description of the morphisms of pro-spaces, with `proHomEquiv_id` and
  `proHomEquiv_comp`. By `proHomEquiv_homMk`, the class of a natural transformation `e` goes to the
  class of `e`, seen as an edge of `Pro(𝒮)` in the opposite direction.
* `nonempty_proVertex_iso_iff`: two pro-spaces are equivalent if and only if they are equivalent as
  functors.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

section Opposite

variable {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}

private theorem exists_edge_eq (α : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : Edge x y, homMk e = α :=
  LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom α

/-- Morphisms in the homotopy category of `Xᵒᵖ` are the reversed morphisms in the homotopy
category of `X`. -/
def opHomEquiv (x y : X _⦋0⦌) : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃
    (HomotopyCategory.mk (X := X.op) (opObjEquiv.symm y) ⟶
      HomotopyCategory.mk (X := X.op) (opObjEquiv.symm x)) :=
  .ofBijective (fun α ↦ homMk (opEdge (exists_edge_eq α).choose)) (by
    constructor
    · intro α β h
      rw [← (exists_edge_eq α).choose_spec,
        ← (exists_edge_eq β).choose_spec]
      exact homMk_eq_iff_op.2 h
    · intro β
      have : X.op.Quasicategory := quasicategory_op
      obtain ⟨e, rfl⟩ := exists_edge_eq β
      obtain ⟨e', rfl⟩ := exists_opEdge_eq e
      exact ⟨homMk e', homMk_eq_iff_op.1 (exists_edge_eq _).choose_spec⟩)

/-- The value of `opHomEquiv` at the class of an edge is the class of the reversed edge. -/
theorem opHomEquiv_homMk (e : Edge x y) : opHomEquiv x y (homMk e) = homMk (opEdge e) :=
  homMk_eq_iff_op.1 (exists_edge_eq (homMk e)).choose_spec

/-- `opHomEquiv` preserves identities. -/
theorem opHomEquiv_id (x : X _⦋0⦌) : opHomEquiv x x (𝟙 _) = 𝟙 _ := by
  rw [← HomotopyCategory.homMk_id, opHomEquiv_homMk, opEdge_id, HomotopyCategory.homMk_id]

/-- `opHomEquiv` reverses composition. -/
theorem opHomEquiv_comp (α : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (β : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) :
    opHomEquiv x z (α ≫ β) = opHomEquiv y z β ≫ opHomEquiv x y α := by
  obtain ⟨a, rfl⟩ := exists_edge_eq α
  obtain ⟨b, rfl⟩ := exists_edge_eq β
  obtain ⟨c, hc⟩ := exists_edge_eq (homMk a ≫ homMk b)
  rw [← hc]
  simp only [opHomEquiv_homMk]
  exact (homMk_comp_eq_iff_op.1 hc.symm).symm

end Opposite

private def fullyFaithful_ι : (mapHomotopyCategory proSpaceFunctors.{u}.ι).FullyFaithful :=
  (isFullyFaithful_fullSubcategory_ι proSpaceObjects.{u}).ordinary.some

private theorem map_ι_obj (F : spaces.{u} ⟶ spaces.{u}) (hF : IsProSpace F) :
    (mapHomotopyCategory proSpaceFunctors.{u}.ι).obj (.mk (proSpaceFunctorVertex F hF)) =
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F) := rfl

variable {F G H : spaces.{u} ⟶ spaces.{u}}

/-- Morphisms of pro-spaces `G ⟶ F` in the homotopy category of `Pro(𝒮)` are the homotopy classes
of natural transformations `F ⟶ G`. -/
def proHomEquiv (hF : IsProSpace F) (hG : IsProSpace G) :
    (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F) ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G)) ≃
    (HomotopyCategory.mk (proVertex G hG) ⟶ HomotopyCategory.mk (proVertex F hF)) :=
  (fullyFaithful_ι.homEquiv (X := .mk (proSpaceFunctorVertex F hF))
    (Y := .mk (proSpaceFunctorVertex G hG))).symm.trans (opHomEquiv _ _)

/-- A natural transformation between functors which represent pro-spaces, as an edge of the full
subcategory of `Fun(𝒮, 𝒮)` on these functors. -/
@[expose] def proSpaceEdge (hF : IsProSpace F) (hG : IsProSpace G)
    (e : Edge (functionSpaceVertexEquiv _ _ F) (functionSpaceVertexEquiv _ _ G)) :
    Edge (proSpaceFunctorVertex F hF) (proSpaceFunctorVertex G hG) where
  edge := ⟨e.edge, by
    intro v
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.δ i := by
      refine ⟨(v.toOrderHom 0).rev, SimplexCategory.Hom.ext_zero_left _ _ ?_⟩
      generalize v.toOrderHom 0 = j
      fin_cases j <;> rfl
    fin_cases i
    · exact (congrArg (fun x ↦ proSpaceObjects (HomotopyCategory.mk x)) e.tgt_eq).mpr
        ((mem_fullSubcategory_obj_zero _ _).1 (proSpaceFunctorVertex G hG).2)
    · exact (congrArg (fun x ↦ proSpaceObjects (HomotopyCategory.mk x)) e.src_eq).mpr
        ((mem_fullSubcategory_obj_zero _ _).1 (proSpaceFunctorVertex F hF).2)⟩
  src_eq := Subtype.ext e.src_eq
  tgt_eq := Subtype.ext e.tgt_eq

/-- The inclusion of the full subcategory maps `proSpaceEdge hF hG e` to `e`. -/
theorem proSpaceEdge_map_ι (hF : IsProSpace F) (hG : IsProSpace G)
    (e : Edge (functionSpaceVertexEquiv _ _ F) (functionSpaceVertexEquiv _ _ G)) :
    (proSpaceEdge hF hG e).map proSpaceFunctors.{u}.ι = e := rfl

/-- **The value of `proHomEquiv` at a natural transformation.** The morphism of pro-spaces given by
the class of a natural transformation `e` from `F` to `G` is the class of `e`, seen as an edge from
`G` to `F` in the opposite `Pro(𝒮)`. -/
theorem proHomEquiv_homMk (hF : IsProSpace F) (hG : IsProSpace G)
    (e : Edge (functionSpaceVertexEquiv _ _ F) (functionSpaceVertexEquiv _ _ G)) :
    proHomEquiv hF hG (homMk e) = homMk (opEdge (proSpaceEdge hF hG e)) := by
  refine (congrArg (opHomEquiv _ _) ?_).trans (opHomEquiv_homMk _)
  exact fullyFaithful_ι.preimage_map (homMk (proSpaceEdge hF hG e))

/-- `proHomEquiv` preserves identities. -/
theorem proHomEquiv_id (hF : IsProSpace F) : proHomEquiv hF hF (𝟙 _) = 𝟙 _ := by
  refine (congrArg (opHomEquiv _ _) ?_).trans (opHomEquiv_id _)
  exact fullyFaithful_ι.preimage_id

/-- `proHomEquiv` reverses composition. -/
theorem proHomEquiv_comp (hF : IsProSpace F) (hG : IsProSpace G) (hH : IsProSpace H)
    (α : HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F) ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G))
    (β : HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G) ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ H)) :
    proHomEquiv hF hH (α ≫ β) = proHomEquiv hG hH β ≫ proHomEquiv hF hG α := by
  refine (congrArg (opHomEquiv _ _) ?_).trans (opHomEquiv_comp _ _)
  exact fullyFaithful_ι.preimage_comp (X := .mk (proSpaceFunctorVertex F hF))
    (Y := .mk (proSpaceFunctorVertex G hG)) (Z := .mk (proSpaceFunctorVertex H hH)) α β

/-- A morphism of pro-spaces is invertible if and only if the corresponding natural transformation
is. -/
theorem isIso_proHomEquiv_iff (hF : IsProSpace F) (hG : IsProSpace G)
    (α : HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F) ⟶
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G)) :
    IsIso (proHomEquiv hF hG α) ↔ IsIso α := by
  constructor
  · rintro ⟨β, h₁, h₂⟩
    obtain ⟨β, rfl⟩ := (proHomEquiv hG hF).surjective β
    refine ⟨β, (proHomEquiv hF hF).injective ?_, (proHomEquiv hG hG).injective ?_⟩
    · rw [proHomEquiv_comp hF hG hF, h₂, proHomEquiv_id]
    · rw [proHomEquiv_comp hG hF hG, h₁, proHomEquiv_id]
  · rintro ⟨β, h₁, h₂⟩
    refine ⟨proHomEquiv hG hF β, ?_, ?_⟩
    · rw [← proHomEquiv_comp hG hF hG, h₂, proHomEquiv_id]
    · rw [← proHomEquiv_comp hF hG hF, h₁, proHomEquiv_id]

/-- Two pro-spaces are equivalent if and only if the underlying functors are homotopic. -/
theorem nonempty_proVertex_iso_iff (hF : IsProSpace F) (hG : IsProSpace G) :
    Nonempty (HomotopyCategory.mk (proVertex G hG) ≅ HomotopyCategory.mk (proVertex F hF)) ↔
      Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ F) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv _ _ G)) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨α, hα⟩ := (proHomEquiv hF hG).surjective e.hom
    have : IsIso α := (isIso_proHomEquiv_iff hF hG α).1 (hα ▸ inferInstance)
    exact ⟨asIso α⟩
  · rintro ⟨e⟩
    have := (isIso_proHomEquiv_iff hF hG e.hom).2 inferInstance
    exact ⟨asIso (proHomEquiv hF hG e.hom)⟩

end

end HigherToposTheory.ToposShape
