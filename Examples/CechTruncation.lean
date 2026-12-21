module

import HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import all HigherToposTheory.Chapter5.FactorizationSystems

/-! The hypotheses of the universal property in HTT Proposition 6.2.3.4 are met in any
quasicategory. The constant simplicial object at `x` is an effective groupoid
(`isEffectiveGroupoid_const`); its realization and the constant cone at `x` give the induced
diagram by `CechTruncation.exists_of_isColimitDiagram`. The theorem then applies with the identity
of `x`, and in the walking isomorphism also with the non-identity equivalence `x₀ → x₁`. -/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

universe u

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory]

/-- The induced diagram of the constant simplicial object at `x`: its inner cone is a colimit cone
and its outer cone point is `x`. -/
private theorem exists_constCechDiagram (x : C _⦋0⦌) :
    ∃ Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
        (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ) ∧
        CechTruncation.target Φ = x := by
  obtain ⟨V, ⟨hV, hcol⟩, -⟩ := isEffectiveGroupoid_const x
  obtain ⟨Φ, h₁, h₂⟩ := CechTruncation.exists_of_isColimitDiagram hcol (SSet.const x) (by
    rw [augmentedSimplicialObjectConeEquiv_inl, hV, SSet.comp_const])
  refine ⟨Φ, h₁ ▸ hcol, ?_⟩
  have h : simplicialJoinInr (simplicialJoin (simplexCategoryNerve.{u}).op Δ[0]) Δ[0] ≫ Φ =
      SSet.const x := by
    have hn := simplicialJoinInr_naturality (simplicialJoinInl (simplexCategoryNerve.{u}).op
      (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, h₂, SSet.comp_const]
  rw [CechTruncation.target, h, SSet.yonedaEquiv_const]

/-- An equivalence is a monomorphism: it is `(-2)`-truncated. -/
private theorem isMonomorphism_of_isIso {a b : C _⦋0⦌} (f : SSet.Edge a b)
    (hf : IsIso (SSet.HomotopyCategory.homMk f)) : IsMonomorphism f :=
  ((isTruncatedMorphism_neg_two_iff_isIso f).2 hf).mono (by omega)

/-- In any quasicategory the universal property applies to the identity of `x`. -/
example (x : C _⦋0⦌) :
    ∃ Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
        (Δ[0] : SSet.{u}) ⟶ C, ∃ q : SSet.Edge x (CechTruncation.target Φ),
      IsMonomorphism q ∧
        (Nonempty (SSet.Edge (CechTruncation.apex Φ) (overcategoryVertex q)) ↔
          Nonempty (SSet.Edge (CechTruncation.base Φ (CechTruncation.degreeVertex 0))
            (overcategoryVertex q))) := by
  obtain ⟨Φ, hΦ, hX⟩ := exists_constCechDiagram x
  let q : SSet.Edge x (CechTruncation.target Φ) :=
    SSet.Edge.mk (SSet.Edge.id x).edge (SSet.Edge.id x).src_eq
      ((SSet.Edge.id x).tgt_eq.trans hX.symm)
  have hq : IsMonomorphism q := by
    apply isMonomorphism_of_isIso
    refine isIso_homMk_of_edge_eq (SSet.Edge.id x) q rfl ?_
    rw [SSet.HomotopyCategory.homMk_id]
    infer_instance
  exact ⟨Φ, q, hq, CechTruncation.nonempty_edge_apex_overcategoryVertex_iff hΦ hq⟩

/-! ### A non-identity equivalence -/

/-- The walking isomorphism `x₀ ≅ x₁`. -/
private abbrev walk := SSet.coherentIso.{u}

private instance : walk.{u}.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

/-- In the walking isomorphism the universal property applies to the non-identity equivalence
`x₀ → x₁`, which is a monomorphism. -/
example :
    ∃ Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
        (Δ[0] : SSet.{u}) ⟶ walk.{u}, ∃ q : SSet.Edge coherentIso.x₀ (CechTruncation.target Φ),
      q.edge = coherentIso.hom.edge ∧ IsMonomorphism q ∧
        (Nonempty (SSet.Edge (CechTruncation.apex Φ) (overcategoryVertex q)) ↔
          Nonempty (SSet.Edge (CechTruncation.base Φ (CechTruncation.degreeVertex 0))
            (overcategoryVertex q))) := by
  obtain ⟨Φ, hΦ, hX⟩ := exists_constCechDiagram (C := walk.{u}) coherentIso.x₁
  let q : SSet.Edge coherentIso.x₀ (CechTruncation.target Φ) :=
    SSet.Edge.mk coherentIso.hom.edge coherentIso.hom.src_eq
      (coherentIso.hom.tgt_eq.trans hX.symm)
  have hq : IsMonomorphism q := by
    apply isMonomorphism_of_isIso
    refine isIso_homMk_of_edge_eq coherentIso.hom q rfl ?_
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
  exact ⟨Φ, q, rfl, hq, CechTruncation.nonempty_edge_apex_overcategoryVertex_iff hΦ hq⟩

/-! ### The edges of the induced diagram

Outside `CechTruncation`, `apex` and `base` are read off `Φ` through
`simplicialOvercategoryHomEquiv_overDiagram` and `simplicialOvercategoryHomEquiv_base`. -/

/-- The cone point of the diagram over `X` is the edge `V → X` of `Φ` on the two cone points. -/
example {K : SSet.{u}}
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm (CechTruncation.apex Φ))).val =
      simplicialJoinBifunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u}) ×ₘ
        𝟙 (Δ[0] : SSet.{u})) ≫ Φ := by
  rw [CechTruncation.apex, Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality,
    CechTruncation.simplicialOvercategoryHomEquiv_overDiagram]

/-- The object `base Φ k` is the edge of the outer cone of `Φ` at `k`. -/
example {K : SSet.{u}}
    (Φ : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u})) (Δ[0] : SSet.{u}) ⟶ C)
    (k : K _⦋0⦌) :
    (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm (CechTruncation.base Φ k))).val =
      simplicialJoinBifunctor.map ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ×ₘ
        𝟙 (Δ[0] : SSet.{u})) ≫
        simplicialJoinBifunctor.map (simplicialJoinInl K (Δ[0] : SSet.{u}) ×ₘ
          𝟙 (Δ[0] : SSet.{u})) ≫ Φ :=
  CechTruncation.simplicialOvercategoryHomEquiv_base Φ rfl k

end

end HigherToposTheory
