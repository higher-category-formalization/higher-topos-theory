module

public import HigherToposTheory.Chapter7.ProductBoundaryRestriction
public import HigherToposTheory.Chapter5.SiftedColimitProducts
public import HigherToposTheory.Chapter6.FunctorFamilies

import all HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.GeometricMorphismComposition

/-!
# Families of binary product cones

Tools for the inverse of the comparison functor in the proof of
[HTT Lemma 7.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=783).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Two families of limit cones with the same family of bases have homotopic families of
apices. -/
theorem areHomotopic_apex_of_limitConeFamilies {J V X : SSet.{u}} [X.Quasicategory]
    {a a' : V ⟶ (ihom (simplicialLeftCone J)).obj X}
    (hbase : a ≫ (pre (simplicialLeftConeDiagram.app J)).app X =
      a' ≫ (pre (simplicialLeftConeDiagram.app J)).app X)
    (ha : ∀ v : V _⦋0⦌,
      IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (a.app (op ⦋0⦌) v)))
    (ha' : ∀ v : V _⦋0⦌,
      IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (a'.app (op ⦋0⦌) v))) :
    AreHomotopic (a ≫ evalAtVertex (simplicialLeftConeVertex J) X)
      (a' ≫ evalAtVertex (simplicialLeftConeVertex J) X) := by
  let L := simplicialLeftCone J
  let v₀ := simplicialLeftConeVertex J
  let : ((ihom V).obj X).Quasicategory := functorSimplicialSet_quasicategory V X
  have hlim (f : V ⟶ (ihom L).obj X)
      (hf : ∀ v : V _⦋0⦌,
        IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (f.app (op ⦋0⦌) v))) :
      IsLimitDiagram (swapDiagrams f) := by
    apply isLimitDiagram_functor_of_pointwise
    intro z
    rw (config := {transparency := .default}) [swapDiagrams_evaluation]
    exact hf z
  have hb : simplicialLeftConeDiagram.app _ ≫ swapDiagrams a =
      simplicialLeftConeDiagram.app _ ≫ swapDiagrams a' := by
    rw [precomp_swapDiagrams, precomp_swapDiagrams, hbase]
  obtain ⟨h⟩ := limit_cones_areHomotopic hb (hlim a ha) (hlim a' ha')
  let F := SSet.mapHomotopyCategory (evalAtVertex v₀ ((ihom V).obj X))
  have hev (f : V ⟶ (ihom L).obj X) :
      F.obj (diagramHomotopyObject (swapDiagrams f)) =
        diagramHomotopyObject (f ≫ evalAtVertex v₀ X) := by
    change SSet.HomotopyCategory.mk ((evalAtVertex v₀ ((ihom V).obj X)).app (op ⦋0⦌)
      (functionSpaceVertexEquiv L ((ihom V).obj X) (swapDiagrams f))) = _
    congr 1
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv
      (functionSpaceVertexEquiv L ((ihom V).obj X) (swapDiagrams f)), ← SSet.yonedaEquiv_comp,
      comp_evalAtVertex, uncurry_vertex, lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const]
    rw (config := {transparency := .default})
      [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, ← swapDiagrams_point,
        Equiv.symm_apply_apply]
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨eqToIso (hev a).symm ≪≫ F.mapIso h ≪≫ eqToIso (hev a')⟩


/-- Evaluating a vertex of `Fun(K, X)` at `k` is evaluating the corresponding functor at `k`. -/
theorem evalAtVertex_app_eq {K X : SSet.{u}} (k : K _⦋0⦌) (x : ((ihom K).obj X) _⦋0⦌) :
    (evalAtVertex k X).app (op ⦋0⦌) x =
      (functorSimplicialSetVertexEquiv K X x).app (op ⦋0⦌) k := by
  conv_lhs => rw [← (functorSimplicialSetVertexEquiv K X).symm_apply_apply x,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact evalAtVertex_app_functionSpaceVertexEquiv _ k

/-! ### Product spans of squares whose last corner is final -/

/-- If `w(1)` is final, the spans extracted from the degenerate squares `w ∘ pr₁` and
`w ∘ pr₂` are binary product diagrams. -/
theorem isLimitDiagram_productSpanOfSquare_fst_snd {X : SSet.{u}} [X.Quasicategory]
    (w : (Δ[1] : SSet.{u}) ⟶ X)
    (hw : IsFinal X (w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsLimitDiagram (productSpanOfSquare (fst (Δ[1] : SSet.{u}) Δ[1] ≫ w)) ∧
      IsLimitDiagram (productSpanOfSquare (snd (Δ[1] : SSet.{u}) Δ[1] ≫ w)) := by
  have h := isPullbackSquare_tensorHom_of_isFinal w w hw hw
  change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ (w ⊗ₘ w)) at h
  rw [isLimitDiagram_prod_iff, Category.assoc, Category.assoc, tensorHom_fst,
    tensorHom_snd] at h
  have hFin1 : IsFinal X
      ((fst (Δ[1] : SSet.{u}) Δ[1] ≫ w).app (op ⦋0⦌) (squareShapeVertex 1 1)) := hw
  have hFin2 : IsFinal X
      ((snd (Δ[1] : SSet.{u}) Δ[1] ≫ w).app (op ⦋0⦌) (squareShapeVertex 1 1)) := hw
  exact ⟨(isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ hFin1).1 h.1,
    (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ hFin2).1 h.2⟩

/-- The span shape `Δ⁰ ⋆ (Δ⁰ ⨿ Δ⁰) ⟶ Δ¹ × Δ¹`, with cone point `(0, 0)` and feet `(1, 0)` and
`(0, 1)`. -/
abbrev productSpanShape : simplicialLeftCone (binaryProductShape.{u}) ⟶
    (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  productSpanOfSquare (𝟙 _)

theorem productSpanShape_comp {E : SSet.{u}} (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E) :
    productSpanShape ≫ σ = productSpanOfSquare σ :=
  (productSpanOfSquare_comp _ σ).symm.trans (congrArg productSpanOfSquare (Category.id_comp σ))

theorem productSpanShape_point :
    simplicialLeftConePoint.app _ ≫ productSpanShape.{u} =
      SSet.const (squareShapeVertex 0 0) := by
  change simplicialJoinInl (Δ[0] : SSet.{u}) twoDiscrete ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ twoDiscreteToHorn22) ≫
      horn22LeftConeIsoSquare.hom ≫ 𝟙 _ = _
  rw [Category.comp_id, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact horn22LeftConeIsoSquare_inl

theorem productSpanShape_inl :
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ binaryProductShape) ≫
        simplicialLeftConeDiagram.app _ ≫ productSpanShape.{u} =
      SSet.const (squareShapeVertex 1 0) := by
  change (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫
    simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ twoDiscreteToHorn22) ≫
        horn22LeftConeIsoSquare.hom ≫ 𝟙 _ = _
  rw [Category.comp_id, ← Category.assoc (simplicialJoinInr Δ[0] _),
    simplicialJoinInr_naturality,
    ← Category.assoc (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}),
    ← Category.assoc (coprod.inl : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}),
    twoDiscreteToHorn22, coprod.inl_desc,
    Category.assoc (stdSimplex.δ (1 : Fin 2)), Category.assoc,
    horn22LeftConeIsoSquare_hom_eq]
  change (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₀₂) ≫
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
      cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = _
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
    cospanConeProductIso.hom, productSquareCospan_eq,
    Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₀₂,
    productSquareCospan_first]
  apply CartesianMonoidalCategory.hom_ext <;>
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl

theorem productSpanShape_inr :
    (coprod.inr : (Δ[0] : SSet.{u}) ⟶ binaryProductShape) ≫
        simplicialLeftConeDiagram.app _ ≫ productSpanShape.{u} =
      SSet.const (squareShapeVertex 0 1) := by
  change (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}) ≫
    simplicialJoinInr (Δ[0] : SSet.{u}) twoDiscrete ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ twoDiscreteToHorn22) ≫
        horn22LeftConeIsoSquare.hom ≫ 𝟙 _ = _
  rw [Category.comp_id, ← Category.assoc (simplicialJoinInr Δ[0] _),
    simplicialJoinInr_naturality,
    ← Category.assoc (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}),
    ← Category.assoc (coprod.inr : (Δ[0] : SSet.{u}) ⟶ twoDiscrete.{u}),
    twoDiscreteToHorn22, coprod.inr_desc,
    Category.assoc (stdSimplex.δ (1 : Fin 2)), Category.assoc,
    horn22LeftConeIsoSquare_hom_eq]
  change (stdSimplex.δ (1 : Fin 2) ≫ SSet.horn₂₂.ι₁₂) ≫
    LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
      cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = _
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _)
    cospanConeProductIso.hom, productSquareCospan_eq,
    Category.assoc (stdSimplex.δ (1 : Fin 2)), ← Category.assoc SSet.horn₂₂.ι₁₂,
    productSquareCospan_second]
  apply CartesianMonoidalCategory.hom_ext <;>
  · apply SSet.yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rfl

theorem productSpanShape_app_vertex :
    productSpanShape.{u}.app (op ⦋0⦌) (simplicialLeftConeVertex _) = squareShapeVertex 0 0 := by
  rw [simplicialLeftConeVertex, ← SSet.yonedaEquiv_comp, productSpanShape_point,
    SSet.yonedaEquiv_const]

theorem productSpanShape_app_foot (i : Bool) :
    productSpanShape.{u}.app (op ⦋0⦌) (binaryProductFoot i) =
      if i then squareShapeVertex 0 1 else squareShapeVertex 1 0 := by
  cases i
  · simp only [binaryProductFoot, Bool.false_eq_true, ↓reduceIte]
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
    exact (congrArg SSet.yonedaEquiv productSpanShape_inl).trans (SSet.yonedaEquiv_const _)
  · simp only [binaryProductFoot, ↓reduceIte]
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
    exact (congrArg SSet.yonedaEquiv productSpanShape_inr).trans (SSet.yonedaEquiv_const _)

/-! ### Families of edges into final objects -/

theorem stdSimplex_δ_one_comp_joinStdIso_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  have hEq : stdSimplex.δ (1 : Fin 2) =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  rw [hEq]
  exact (simplicialJoinStdIso_inl 0 0).symm

theorem stdSimplex_δ_zero_comp_joinStdIso_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  rw [Iso.comp_inv_eq]
  have hEq : stdSimplex.δ (0 : Fin 2) =
      stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
    apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  rw [hEq]
  exact (simplicialJoinStdIso_inr 0 0).symm

/-- If every value of `T` is final, there is a natural transformation `F ⟶ T`, given as a family
of edges. -/
theorem exists_edgeFamily_of_isFinal {V X : SSet.{u}} [X.Quasicategory] (F T : V ⟶ X)
    (hT : ∀ v : V _⦋0⦌, IsFinal X (T.app (op ⦋0⦌) v)) :
    ∃ e : V ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) X = F ∧
      e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) X = T := by
  let Q := (ihom V).obj X
  let : Q.Quasicategory := functorSimplicialSet_quasicategory V X
  have hfin : IsFinal Q (functionSpaceVertexEquiv V X T) :=
    isFinal_functor_of_pointwise fun v ↦ by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact hT v
  obtain ⟨q, hq₀, hq₁⟩ := exists_rightCone_of_isFinal
    (SSet.const (functionSpaceVertexEquiv V X F) : (Δ[0] : SSet.{u}) ⟶ Q) hfin
  let k : (Δ[1] : SSet.{u}) ⟶ Q := (simplicialJoinStdIso 0 0).inv ≫ q
  have hv (i : Fin 2) (δ : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (hδ : SSet.yonedaEquiv δ =
      stdSimplex.obj₀Equiv.symm i) (G : V ⟶ X) (hG : δ ≫ k = SSet.const
        (functionSpaceVertexEquiv V X G)) :
      swapFamily k ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) X = G := by
    rw [swapFamily_evaluation, ← hδ, ← SSet.yonedaEquiv_comp, hG, SSet.yonedaEquiv_const,
      Equiv.symm_apply_apply]
  refine ⟨swapFamily k, hv 0 (stdSimplex.δ 1) ?_ F ?_, hv 1 (stdSimplex.δ 0) ?_ T ?_⟩
  · apply stdSimplex.obj₀Equiv.injective; rfl
  · rw [← Category.assoc, stdSimplex_δ_one_comp_joinStdIso_inv, hq₀]
  · apply stdSimplex.obj₀Equiv.injective; rfl
  · rw [← Category.assoc, stdSimplex_δ_zero_comp_joinStdIso_inv, hq₁]

/-! ### The product functor of a family of binary product cones -/

section ProductApex

variable {X : SSet.{u}} [X.Quasicategory]

/-- The binary product functor `X × X ⟶ X` given by a family of binary product cones. -/
abbrev productApex (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X) :
    X ⊗ X ⟶ X :=
  b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X

omit [X.Quasicategory] in
/-- Two families of binary cones have the same bases if they have the same feet. -/
theorem binaryConeFamily_base_eq {V : SSet.{u}}
    {a a' : V ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}
    (h : ∀ i : Bool, a ≫ evalAtVertex (binaryProductFoot i) X =
      a' ≫ evalAtVertex (binaryProductFoot i) X) :
    a ≫ (pre (simplicialLeftConeDiagram.app binaryProductShape)).app X =
      a' ≫ (pre (simplicialLeftConeDiagram.app binaryProductShape)).app X := by
  have h' := binaryCone_base_eq (p := swapDiagrams a) (q := swapDiagrams a') (fun i ↦ by
    rw [swapDiagrams_swapDiagrams, swapDiagrams_swapDiagrams]
    exact h i)
  rw [precomp_swapDiagrams, precomp_swapDiagrams] at h'
  rw [← swapDiagrams_swapDiagrams (a ≫ _), h', swapDiagrams_swapDiagrams]

/-- The cone family on a family of edges, through the span of a degenerate square. -/
theorem isLimitDiagram_edgeConeFamily {V : SSet.{u}} (e : V ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hT : ∀ v : V _⦋0⦌, IsFinal X
      ((e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) X).app (op ⦋0⦌) v))
    (v : V _⦋0⦌) :
    IsLimitDiagram (functorSimplicialSetVertexEquiv _ X
        ((e ≫ (pre (productSpanShape ≫ fst (Δ[1] : SSet.{u}) Δ[1])).app X).app (op ⦋0⦌) v)) ∧
      IsLimitDiagram (functorSimplicialSetVertexEquiv _ X
        ((e ≫ (pre (productSpanShape ≫ snd (Δ[1] : SSet.{u}) Δ[1])).app X).app (op ⦋0⦌) v)) := by
  let w := functorSimplicialSetVertexEquiv _ X (e.app (op ⦋0⦌) v)
  have hw : IsFinal X (w.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    have := hT v
    rwa [NatTrans.comp_app, types_comp_apply, evalAtVertex_app_eq] at this
  have h := isLimitDiagram_productSpanOfSquare_fst_snd w hw
  refine ⟨?_, ?_⟩
  · have hp := functorSimplicialSetVertexEquiv_preF (X := X)
      (productSpanShape ≫ fst (Δ[1] : SSet.{u}) Δ[1]) (e.app (op ⦋0⦌) v)
    rw [Category.assoc, productSpanShape_comp] at hp
    exact (congrArg IsLimitDiagram hp).mpr h.1
  · have hp := functorSimplicialSetVertexEquiv_preF (X := X)
      (productSpanShape ≫ snd (Δ[1] : SSet.{u}) Δ[1]) (e.app (op ⦋0⦌) v)
    rw [Category.assoc, productSpanShape_comp] at hp
    exact (congrArg IsLimitDiagram hp).mpr h.2

omit [X.Quasicategory] in
theorem edgeConeFamily_evaluation {V : SSet.{u}} (e : V ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (k : simplicialLeftCone binaryProductShape ⟶ Δ[1]) (x) :
    (e ≫ (pre k).app X) ≫ evalAtVertex x X = e ≫ evalAtVertex (k.app (op ⦋0⦌) x) X := by
  rw [Category.assoc, pre_evaluation]

variable {b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}

/-- **Product with a final object.** If every value of `T` is final, then `F × T ≃ F`. -/
theorem areHomotopic_productApex_lift_final_right (hb : IsBinaryProductFamily b) {V : SSet.{u}}
    (F T : V ⟶ X) (hT : ∀ v : V _⦋0⦌, IsFinal X (T.app (op ⦋0⦌) v)) :
    AreHomotopic (lift F T ≫ productApex b) F := by
  obtain ⟨e, he₀, he₁⟩ := exists_edgeFamily_of_isFinal F T hT
  let k := productSpanShape.{u} ≫ snd (Δ[1] : SSet.{u}) Δ[1]
  have hk (x) : k.app (op ⦋0⦌) x = (productSpanShape.{u}.app (op ⦋0⦌) x).2 := rfl
  have key := areHomotopic_apex_of_limitConeFamilies (a := lift F T ≫ b)
    (a' := e ≫ (pre k).app X) (binaryConeFamily_base_eq fun i ↦ ?_)
    (fun v ↦ hb.isLimit _) (fun v ↦ (isLimitDiagram_edgeConeFamily e (by rwa [he₁]) v).2)
  · rw [edgeConeFamily_evaluation, hk, productSpanShape_app_vertex] at key
    exact key.trans (by rw [show (squareShapeVertex 0 0 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌).2 =
      stdSimplex.obj₀Equiv.symm 0 from rfl, he₀]; exact AreHomotopic.refl _)
  · rw [edgeConeFamily_evaluation, hk, productSpanShape_app_foot]
    cases i
    · rw [Category.assoc, hb.fst_eq, lift_fst]
      exact he₀.symm
    · rw [Category.assoc, hb.snd_eq, lift_snd]
      exact he₁.symm

/-- **Product with a final object.** If every value of `T` is final, then `T × F ≃ F`. -/
theorem areHomotopic_productApex_lift_final_left (hb : IsBinaryProductFamily b) {V : SSet.{u}}
    (F T : V ⟶ X) (hT : ∀ v : V _⦋0⦌, IsFinal X (T.app (op ⦋0⦌) v)) :
    AreHomotopic (lift T F ≫ productApex b) F := by
  obtain ⟨e, he₀, he₁⟩ := exists_edgeFamily_of_isFinal F T hT
  let k := productSpanShape.{u} ≫ fst (Δ[1] : SSet.{u}) Δ[1]
  have hk (x) : k.app (op ⦋0⦌) x = (productSpanShape.{u}.app (op ⦋0⦌) x).1 := rfl
  have key := areHomotopic_apex_of_limitConeFamilies (a := lift T F ≫ b)
    (a' := e ≫ (pre k).app X) (binaryConeFamily_base_eq fun i ↦ ?_)
    (fun v ↦ hb.isLimit _) (fun v ↦ (isLimitDiagram_edgeConeFamily e (by rwa [he₁]) v).1)
  · rw [edgeConeFamily_evaluation, hk, productSpanShape_app_vertex] at key
    exact key.trans (by rw [show (squareShapeVertex 0 0 : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌).1 =
      stdSimplex.obj₀Equiv.symm 0 from rfl, he₀]; exact AreHomotopic.refl _)
  · rw [edgeConeFamily_evaluation, hk, productSpanShape_app_foot]
    cases i
    · rw [Category.assoc, hb.fst_eq, lift_fst]
      exact he₁.symm
    · rw [Category.assoc, hb.snd_eq, lift_snd]
      exact he₀.symm

/-- **A product decomposition from a family of product squares.** If every square of a family `S`
is a limit span on its corner `(0, 0)`, then that corner is the product of the corners `(1, 0)`
and `(0, 1)`. -/
theorem areHomotopic_productApex_of_squareFamily (hb : IsBinaryProductFamily b) {V : SSet.{u}}
    (S : V ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj X)
    (hS : ∀ v : V _⦋0⦌, IsLimitDiagram
      (productSpanOfSquare (functorSimplicialSetVertexEquiv _ X (S.app (op ⦋0⦌) v)))) :
    AreHomotopic (lift (S ≫ evalAtVertex (squareShapeVertex 1 0) X)
        (S ≫ evalAtVertex (squareShapeVertex 0 1) X) ≫ productApex b)
      (S ≫ evalAtVertex (squareShapeVertex 0 0) X) := by
  have key := areHomotopic_apex_of_limitConeFamilies
    (a := lift (S ≫ evalAtVertex (squareShapeVertex 1 0) X)
      (S ≫ evalAtVertex (squareShapeVertex 0 1) X) ≫ b)
    (a' := S ≫ (pre productSpanShape).app X) (binaryConeFamily_base_eq fun i ↦ ?_)
    (fun v ↦ hb.isLimit _) (fun v ↦ ?_)
  · rw [Category.assoc S, pre_evaluation, productSpanShape_app_vertex] at key
    exact key
  · rw [Category.assoc S, pre_evaluation, productSpanShape_app_foot]
    cases i
    · rw [Category.assoc, hb.fst_eq, lift_fst]
      rfl
    · rw [Category.assoc, hb.snd_eq, lift_snd]
      rfl
  · have hp := functorSimplicialSetVertexEquiv_preF (X := X) productSpanShape (S.app (op ⦋0⦌) v)
    rw [productSpanShape_comp] at hp
    exact (congrArg IsLimitDiagram hp).mpr (hS v)

omit [X.Quasicategory] in
/-- Every base vertex of the binary product cone shape is one of the two feet. -/
theorem exists_leftConeBaseVertex_eq_binaryProductFoot
    (k : (binaryProductShape.{u}) _⦋0⦌) : ∃ i : Bool,
      (simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape).app (op ⦋0⦌) k =
        binaryProductFoot i := by
  let : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) :=
    ⟨fun x y ↦ SSet.yonedaEquiv.symm.injective
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let A : SSet.{u} := Δ[0]
  let d := op ⦋0⦌
  let F := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  let e : (A ⨿ A).obj d ≅ (A.obj d ⊕ A.obj d) :=
    (PreservesColimitPair.iso F A A).symm ≪≫ Types.binaryCoproductIso (A.obj d) (A.obj d)
  have h₀ : (↾Sum.inl : A.obj d ⟶ (A.obj d ⊕ A.obj d)) ≫ e.inv =
      (coprod.inl : A ⟶ A ⨿ A).app d := by
    change ↾Sum.inl ≫ (Types.binaryCoproductIso (A.obj d) (A.obj d)).inv ≫
      coprodComparison F A A = _
    rw [← Category.assoc, Types.binaryCoproductIso_inl_comp_inv]
    exact inl_coprodComparison F A A
  have h₁ : (↾Sum.inr : A.obj d ⟶ (A.obj d ⊕ A.obj d)) ≫ e.inv =
      (coprod.inr : A ⟶ A ⨿ A).app d := by
    change ↾Sum.inr ≫ (Types.binaryCoproductIso (A.obj d) (A.obj d)).inv ≫
      coprodComparison F A A = _
    rw [← Category.assoc, Types.binaryCoproductIso_inr_comp_inv]
    exact inr_coprodComparison F A A
  have hk : k = e.inv (e.hom k) := by
    simpa only [types_comp_apply, types_id_apply] using
      (ConcreteCategory.congr_hom e.hom_inv_id k).symm
  cases hcase : e.hom k with
  | inl y =>
    refine ⟨false, ?_⟩
    have ha : k = (coprod.inl : A ⟶ A ⨿ A).app d zeroVertex := by
      rw [hcase, Subsingleton.elim y zeroVertex] at hk
      exact hk.trans (ConcreteCategory.congr_hom h₀ zeroVertex)
    rw [ha]
    exact congrArg ((simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape).app d)
      ((SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (coprod.inl : A ⟶ A ⨿ A)).symm.trans
        (by rw [Category.id_comp])) |>.trans
        (SSet.yonedaEquiv_comp (coprod.inl : A ⟶ A ⨿ A)
          (simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape)).symm
  | inr y =>
    refine ⟨true, ?_⟩
    have ha : k = (coprod.inr : A ⟶ A ⨿ A).app d zeroVertex := by
      rw [hcase, Subsingleton.elim y zeroVertex] at hk
      exact hk.trans (ConcreteCategory.congr_hom h₁ zeroVertex)
    rw [ha]
    exact congrArg ((simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape).app d)
      ((SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (coprod.inr : A ⟶ A ⨿ A)).symm.trans
        (by rw [Category.id_comp])) |>.trans
        (SSet.yonedaEquiv_comp (coprod.inr : A ⟶ A ⨿ A)
          (simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape)).symm

/-- **Binary products commute with finite limits.** If `X` admits finite limits, the product
functor `X × X ⟶ X` of a family of binary product cones is left exact. This is HTT Lemma 5.5.2.3
(limits commute with limits, `isLimitDiagram_comp_of_pointwise`) applied to the transposed family
of product cones. -/
theorem isLeftExact_productApex (hX : AdmitsFiniteColimits X.op) (hb : IsBinaryProductFamily b) :
    IsLeftExact (productApex b) := by
  let : (X ⊗ X).Quasicategory := quasicategory_of_innerFibration (snd X X)
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_op_prod hX hX)]
  intro K _ p hp
  rw [isLimitDiagram_prod_iff] at hp
  have hvert (t : (simplicialLeftCone binaryProductShape) _⦋0⦌) :
      (SSet.functionSpaceVertexEquiv (X ⊗ X) X).symm ((swapDiagrams b).app (op ⦋0⦌) t) =
        b ≫ evalAtVertex t X := by
    apply (SSet.functionSpaceVertexEquiv (X ⊗ X) X).injective
    rw [Equiv.apply_symm_apply, ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      ← swapDiagrams_point b t]
    exact ((functorSimplicialSetVertexEquiv (X ⊗ X) X).symm_apply_apply _).symm
  have h := isLimitDiagram_comp_of_pointwise p (swapDiagrams b)
    (fun x ↦ by
      rw (config := {transparency := .default}) [swapDiagrams_evaluation]
      exact hb.isLimit _) (fun k ↦ by
      obtain ⟨i, hi⟩ := exists_leftConeBaseVertex_eq_binaryProductFoot k
      change IsLimitDiagram (p ≫ (SSet.functionSpaceVertexEquiv (X ⊗ X) X).symm
        ((swapDiagrams b).app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape).app (op ⦋0⦌) k)))
      rw [hi, hvert]
      cases i
      · rw [hb.fst_eq]; exact hp.1
      · rw [hb.snd_eq]; exact hp.2)
  rwa [hvert] at h

end ProductApex

/-! ### Homotopies of transposed families -/

/-- The vertex of `Fun(K, X)` named by a family `curry H` at `y` is `H(-, y)`. -/
theorem functorSimplicialSetVertexEquiv_curry_app {K Y X : SSet.{u}} (H : K ⊗ Y ⟶ X)
    (y : Y _⦋0⦌) :
    functorSimplicialSetVertexEquiv K X ((curry H).app (op ⦋0⦌) y) =
      lift (𝟙 K) (SSet.const y) ≫ H := by
  have h1 : functorSimplicialSetVertexEquiv K X ((curry H).app (op ⦋0⦌) y) =
      (functionSpaceVertexEquiv K X).symm ((curry H).app (op ⦋0⦌) y) := by
    rw [Equiv.eq_symm_apply, ← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact Equiv.symm_apply_apply _ _
  rw [h1, ← swapFamily_evaluation, swapFamily, comp_evalAtVertex, uncurry_curry, uncurry_curry,
    ← Category.assoc]
  congr 1

/-- Restriction of the evaluation to a vertex of the function complex. -/
theorem lift_const_comp_ihom_ev {K X : SSet.{u}} (x : ((ihom K).obj X) _⦋0⦌) :
    lift (𝟙 K) (SSet.const x) ≫ (ihom.ev K).app X = functorSimplicialSetVertexEquiv K X x := by
  rw [← uncurry_id_eq_ev, ← functorSimplicialSetVertexEquiv_curry_app, curry_uncurry]
  rfl

theorem uncurry_eq_lift_ev' {K W X : SSet.{u}} (f : W ⟶ (ihom K).obj X) :
    uncurry f = lift (fst K W) (snd K W ≫ f) ≫ (ihom.ev K).app X := by
  have h := uncurry_natural_left (A := K) f (𝟙 _)
  rw [Category.comp_id, uncurry_id_eq_ev] at h
  rw [h]
  congr 1

/-- Families of functors are equivalent if their transposes are. -/
theorem areHomotopic_of_areHomotopic_uncurry {A W X : SSet.{u}} [X.Quasicategory]
    {f g : W ⟶ (ihom A).obj X} (h : AreHomotopic (uncurry f) (uncurry g)) :
    AreHomotopic f g := by
  have := coherentIso_kanComplex.{u}
  let : ((ihom A).obj X).Quasicategory := functorSimplicialSet_quasicategory A X
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  have hl (x : SSet.coherentIso.{u} _⦋0⦌) :
      (A ◁ lift (𝟙 W) (SSet.const x)) ≫ (α_ A W _).inv = lift (𝟙 (A ⊗ W)) (SSet.const x) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp
  refine (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
      ⟨curry ((α_ A W _).inv ≫ H), ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, hl, h₀]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, hl, h₁]

/-- Homotopies into a product are pairs of homotopies. -/
theorem AreHomotopic.lift {K A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f₁ g₁ : K ⟶ A} {f₂ g₂ : K ⟶ B} (h₁ : AreHomotopic f₁ g₁) (h₂ : AreHomotopic f₂ g₂) :
    AreHomotopic (lift f₁ f₂) (lift g₁ g₂) := by
  have := coherentIso_kanComplex.{u}
  let : (A ⊗ B).Quasicategory := quasicategory_of_innerFibration (snd A B)
  obtain ⟨H₁, h₁₀, h₁₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h₁
  obtain ⟨H₂, h₂₀, h₂₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h₂
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
      ⟨CartesianMonoidalCategory.lift H₁ H₂, by rw [comp_lift, h₁₀, h₂₀],
        by rw [comp_lift, h₁₁, h₂₁]⟩

/-- Evaluating a transposed family at a constant vertex of the source. -/
theorem lift_const_comp_uncurry {K Y Z X : SSet.{u}} (k : K _⦋0⦌) (g : Y ⟶ Z)
    (e : Z ⟶ (ihom K).obj X) :
    lift (SSet.const k) g ≫ uncurry e = g ≫ e ≫ evalAtVertex k X := by
  rw [comp_evalAtVertex, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]

/-- Evaluating a transposed family at a constant family of functors. -/
theorem lift_comp_const_uncurry {K Y Z X : SSet.{u}} (f : Y ⟶ K) (z : Z _⦋0⦌)
    (e : Z ⟶ (ihom K).obj X) :
    lift f (SSet.const z) ≫ uncurry e = f ≫ functorSimplicialSetVertexEquiv K X (e.app _ z) := by
  rw [uncurry_eq_lift_ev', ← lift_const_comp_ihom_ev, ← Category.assoc, ← Category.assoc,
    comp_lift, comp_lift]
  congr 1
  simp

/-- Evaluation after restriction. -/
theorem lift_comp_pre_ev {A B Y Z X : SSet.{u}} (a : Y ⟶ A) (k : Y ⟶ Z)
    (g : Z ⟶ (ihom B).obj X) (f : A ⟶ B) :
    lift a (k ≫ g ≫ (pre f).app X) ≫ (ihom.ev A).app X =
      lift (a ≫ f) (k ≫ g) ≫ (ihom.ev B).app X := by
  have h := MonoidalClosed.uncurry_pre_app (f := g) (g := f)
  rw [uncurry_eq_lift_ev', uncurry_eq_lift_ev'] at h
  have h' := lift a k ≫= h
  simp only [← Category.assoc, comp_lift, lift_fst, lift_snd] at h'
  simp only [Category.assoc] at h' ⊢
  rw [h']
  congr 1

/-- A constant map takes the value `y` at every vertex. -/
theorem const_app_zero_vertex {A Y : SSet.{u}} (y : Y _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const y : A ⟶ Y).app (op ⦋0⦌) a = y :=
  (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ ↦ Y.map f.op y) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
    (by rw [op_id, Y.map_id]; rfl)

/-- The family of squares `((s, t), (c, d), y) ↦ E(η_C(s, c), η_D(t, d), y)` built from families
of edges `η_C` in `C` and `η_D` in `D`. -/
def squareFamily {C D Y X : SSet.{u}} (eC : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (eD : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D) (E : (C ⊗ D) ⊗ Y ⟶ X) :
    (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ ((C ⊗ D) ⊗ Y)) ⟶ X :=
  lift (lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _ ≫ fst _ _) ≫ uncurry eC)
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _) ≫ uncurry eD)) (snd _ _ ≫ snd _ _) ≫ E

theorem squareFamily_evaluation {C D Y X : SSet.{u}} (eC : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (eD : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D) (E : (C ⊗ D) ⊗ Y ⟶ X) (i j : Fin 2) :
    curry (squareFamily eC eD E) ≫ evalAtVertex (squareShapeVertex i j) X =
      lift (lift (fst _ _ ≫ fst _ _ ≫ eC ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) C)
        (fst _ _ ≫ snd _ _ ≫ eD ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm j) D)) (snd _ _) ≫ E := by
  rw [comp_evalAtVertex, uncurry_curry, squareFamily, ← Category.assoc]
  congr 1

theorem squareFamily_vertex {C D Y X : SSet.{u}} (eC : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (eD : D ⟶ (ihom (Δ[1] : SSet.{u})).obj D) (ι : Y ⟶ (ihom (C ⊗ D)).obj X)
    (v : ((C ⊗ D) ⊗ Y) _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ X ((curry (squareFamily eC eD (uncurry ι))).app (op ⦋0⦌) v) =
      (functorSimplicialSetVertexEquiv _ C (eC.app (op ⦋0⦌) ((fst (C ⊗ D) Y ≫ fst C D).app (op ⦋0⦌) v)) ⊗ₘ
        functorSimplicialSetVertexEquiv _ D
          (eD.app (op ⦋0⦌) ((fst (C ⊗ D) Y ≫ snd C D).app (op ⦋0⦌) v))) ≫
        functorSimplicialSetVertexEquiv _ X (ι.app (op ⦋0⦌) ((snd (C ⊗ D) Y).app (op ⦋0⦌) v)) := by
  rw [functorSimplicialSetVertexEquiv_curry_app, squareFamily, ← Category.assoc]
  simp only [comp_lift, ← Category.assoc, lift_fst, lift_snd, SSet.const_comp]
  rw [lift_comp_const_uncurry, lift_comp_const_uncurry, lift_comp_const_uncurry,
    Category.id_comp, Category.id_comp, lift_fst_comp_snd_comp]
  rfl

/-! ### The inverse functor -/

/-- An ∞-category with finite limits has binary products. -/
theorem exists_binaryProduct_of_admitsFiniteColimits_op {X : SSet.{u}}
    (hX : AdmitsFiniteColimits X.op) (d : binaryProductShape ⟶ X) :
    ∃ c : simplicialLeftCone binaryProductShape ⟶ X,
      simplicialLeftConeDiagram.app binaryProductShape ≫ c = d ∧ IsLimitDiagram c := by
  obtain ⟨x, hx⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX) twoDiscrete d
  exact ⟨(simplicialOvercategoryVertexEquiv d x).val,
    (simplicialOvercategoryVertexEquiv d x).property,
    (isInfinityLimit_iff_isLimitDiagram _ _).1 hx⟩

section Inverse

variable {C D X : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [X.Quasicategory]

/-- The transpose of `productFunctorFamily`: `((c, d), (f, g)) ↦ g(d) × f(c)`. -/
def productFunctorFamilyUncurried
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X) :
    (C ⊗ D) ⊗ ((ihom C).obj X ⊗ (ihom D).obj X) ⟶ X :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ snd C D) (snd _ _ ≫ snd _ _) ≫
      (ihom.ev D).app X)
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst C D) (snd _ _ ≫ fst _ _) ≫
      (ihom.ev C).app X) ≫ productApex b

/-- The inverse of the comparison functor of HTT Lemma 7.3.3.5 on all functors: a pair `(f, g)`
goes to `(c, d) ↦ g(d) × f(c)`. -/
def productFunctorFamily (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X) :
    (ihom C).obj X ⊗ (ihom D).obj X ⟶ (ihom (C ⊗ D)).obj X :=
  curry (productFunctorFamilyUncurried b)

omit [C.Quasicategory] [D.Quasicategory] [X.Quasicategory] in
theorem productFunctorFamily_vertex
    (b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X)
    (z : ((ihom C).obj X ⊗ (ihom D).obj X) _⦋0⦌) :
    functorSimplicialSetVertexEquiv (C ⊗ D) X ((productFunctorFamily b).app (op ⦋0⦌) z) =
      CartesianMonoidalCategory.lift (snd C D ≫ functorSimplicialSetVertexEquiv D X z.2)
        (fst C D ≫ functorSimplicialSetVertexEquiv C X z.1) ≫ productApex b := by
  rw [productFunctorFamily, functorSimplicialSetVertexEquiv_curry_app,
    productFunctorFamilyUncurried, ← lift_const_comp_ihom_ev, ← lift_const_comp_ihom_ev,
    ← Category.assoc]
  congr 1

variable (hC : AdmitsFiniteColimits C.op) (hD : AdmitsFiniteColimits D.op)

include hC hD in
/-- `(c, d) ↦ (g(d), f(c))` is left exact if `f` and `g` are. -/
theorem isLeftExact_lift_snd_fst {f : C ⟶ X} {g : D ⟶ X} (hf : IsLeftExact f)
    (hg : IsLeftExact g) :
    IsLeftExact (CartesianMonoidalCategory.lift (snd C D ≫ g) (fst C D ≫ f)) := by
  let := quasicategory_tensor C D
  let : (X ⊗ X).Quasicategory := quasicategory_of_innerFibration (snd X X)
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (admitsFiniteColimits_op_prod hC hD)]
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hC] at hf
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hD] at hg
  intro K _ q hq
  have h := (isLimitDiagram_prod_iff q).1 hq
  rw [isLimitDiagram_prod_iff]
  simp only [Category.assoc, lift_fst, lift_snd]
  exact ⟨by rw [← Category.assoc]; exact hg K _ h.2, by rw [← Category.assoc]; exact hf K _ h.1⟩

variable {b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}

/-- **The inverse of the comparison functor of HTT Lemma 7.3.3.5**, assuming that the binary
product functor `X × X ⟶ X` is left exact: `[C, X] × [D, X] ⟶ [C × D, X]`,
`(f, g) ↦ ((c, d) ↦ g(d) × f(c))`. -/
def productLeftExactInverse (hπ : IsLeftExact (productApex b)) :
    (leftExactFunctors C X : SSet.{u}) ⊗ (leftExactFunctors D X : SSet.{u}) ⟶
      (leftExactFunctors (C ⊗ D) X : SSet.{u}) :=
  Subcomplex.lift (((leftExactFunctors C X).ι ⊗ₘ (leftExactFunctors D X).ι) ≫
      productFunctorFamily b)
    (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
      change IsLeftExact (functorSimplicialSetVertexEquiv (C ⊗ D) X
        ((productFunctorFamily b).app (op ⦋0⦌) (z.1.val, z.2.val)))
      refine (congrArg IsLeftExact (productFunctorFamily_vertex b
        ((z.1.val, z.2.val) : ((ihom C).obj X ⊗ (ihom D).obj X) _⦋0⦌))).mpr ?_
      exact HigherToposTheory.IsKappaLeftExact.comp (isLeftExact_lift_snd_fst hC hD
        ((mem_leftExactFunctors_iff _).1 z.1.property)
        ((mem_leftExactFunctors_iff _).1 z.2.property)) hπ)

theorem productLeftExactInverse_ι (hπ : IsLeftExact (productApex b)) :
    productLeftExactInverse hC hD hπ ≫ (leftExactFunctors (C ⊗ D) X).ι =
      ((leftExactFunctors C X).ι ⊗ₘ (leftExactFunctors D X).ι) ≫ productFunctorFamily b :=
  Subcomplex.lift_ι _ _

omit [X.Quasicategory] in
theorem evalAtVertex_eq_lift_const_comp_ev {K : SSet.{u}} (k : K _⦋0⦌) :
    evalAtVertex k X = CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫ (ihom.ev K).app X := by
  have h := comp_evalAtVertex k (𝟙 ((ihom K).obj X))
  rwa [Category.id_comp, uncurry_id_eq_ev] at h

omit [X.Quasicategory] in
theorem comp_evalAtVertex_eq_lift {K W : SSet.{u}} (k : K _⦋0⦌) (f : W ⟶ (ihom K).obj X) :
    f ≫ evalAtVertex k X = CartesianMonoidalCategory.lift (SSet.const k) f ≫ (ihom.ev K).app X := by
  rw [evalAtVertex_eq_lift_const_comp_ev, ← Category.assoc, comp_lift, Category.comp_id,
    SSet.comp_const]

omit [X.Quasicategory] in
theorem uncurry_eq_lift_ev {K W : SSet.{u}} (f : W ⟶ (ihom K).obj X) :
    uncurry f = CartesianMonoidalCategory.lift (fst K W) (snd K W ≫ f) ≫ (ihom.ev K).app X := by
  have h := uncurry_natural_left (A := K) f (𝟙 _)
  rw [Category.comp_id, uncurry_id_eq_ev] at h
  rw [h]
  congr 1

omit [C.Quasicategory] [D.Quasicategory] [X.Quasicategory] in
theorem uncurry_productFunctorFamily_pre_left {A B : SSet.{u}} (i : A ⟶ (ihom C).obj X)
    (j : B ⟶ (ihom D).obj X) (d : D _⦋0⦌) :
    uncurry (((i ⊗ₘ j) ≫ productFunctorFamily b) ≫ (pre (productSliceLeft C d)).app X) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (SSet.const d) (snd C (A ⊗ B) ≫ snd _ _ ≫ j) ≫
          (ihom.ev D).app X)
        (CartesianMonoidalCategory.lift (fst C (A ⊗ B)) (snd C (A ⊗ B) ≫ fst _ _ ≫ i) ≫
          (ihom.ev C).app X) ≫ productApex b := by
  rw [uncurry_pre_app, uncurry_natural_left, productFunctorFamily, uncurry_curry,
    productFunctorFamilyUncurried]
  simp only [productApex, ← Category.assoc]
  congr 2

omit [C.Quasicategory] [D.Quasicategory] [X.Quasicategory] in
theorem uncurry_productFunctorFamily_pre_right {A B : SSet.{u}} (i : A ⟶ (ihom C).obj X)
    (j : B ⟶ (ihom D).obj X) (c : C _⦋0⦌) :
    uncurry (((i ⊗ₘ j) ≫ productFunctorFamily b) ≫ (pre (productSliceRight c D)).app X) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (fst D (A ⊗ B)) (snd D (A ⊗ B) ≫ snd _ _ ≫ j) ≫
          (ihom.ev D).app X)
        (CartesianMonoidalCategory.lift (SSet.const c) (snd D (A ⊗ B) ≫ fst _ _ ≫ i) ≫
          (ihom.ev C).app X) ≫ productApex b := by
  rw [uncurry_pre_app, uncurry_natural_left, productFunctorFamily, uncurry_curry,
    productFunctorFamilyUncurried]
  simp only [productApex, ← Category.assoc]
  congr 2

variable {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)

/-- The comparison functor after its inverse is equivalent to the identity. -/
theorem areHomotopic_productLeftExactInverse_comp (hb : IsBinaryProductFamily b)
    (hπ : IsLeftExact (productApex b)) :
    AreHomotopic (productLeftExactInverse hC hD hπ ≫ productLeftExactRestriction hC hD hc₀ hd₀ X)
      (𝟙 _) := by
  let P := (leftExactFunctors C X : SSet.{u}) ⊗ (leftExactFunctors D X : SSet.{u})
  let := quasicategory_leftExactFunctors C X
  let := quasicategory_leftExactFunctors D X
  let := functorSimplicialSet_quasicategory C X
  let := functorSimplicialSet_quasicategory D X
  rw [← lift_fst_snd, productLeftExactRestriction, comp_lift]
  refine AreHomotopic.lift ?_ ?_
  · apply areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
    rw [Category.assoc, leftExactFunctorsPrecomp_ι]
    change AreHomotopic ((productLeftExactInverse hC hD hπ ≫ (leftExactFunctors (C ⊗ D) X).ι) ≫
      (pre (productSliceLeft C d₀)).app X) (fst _ _ ≫ (leftExactFunctors C X).ι)
    rw [productLeftExactInverse_ι]
    apply areHomotopic_of_areHomotopic_uncurry
    have hT : ∀ z : (C ⊗ P) _⦋0⦌, IsFinal X ((CartesianMonoidalCategory.lift (SSet.const d₀)
        (snd C P ≫ snd _ _ ≫ (leftExactFunctors D X).ι) ≫
        (ihom.ev D).app X).app (op ⦋0⦌) z) := fun z ↦ by
      let w : (leftExactFunctors D X : SSet.{u}) _⦋0⦌ := (snd C P ≫ snd _ _).app (op ⦋0⦌) z
      refine (congrArg (fun g ↦ IsFinal X (g.app (op ⦋0⦌) z)) (comp_evalAtVertex_eq_lift d₀
        (snd C P ≫ snd _ _ ≫ (leftExactFunctors D X).ι))).mp ?_
      exact (congrArg (IsFinal X) (evalAtVertex_app_eq d₀ w.val)).mpr
        (isFinal_app_of_isLeftExact ((mem_leftExactFunctors_iff _).1 w.property) hd₀)
    have h := areHomotopic_productApex_lift_final_left hb (CartesianMonoidalCategory.lift
      (fst C P) (snd C P ≫ fst _ _ ≫ (leftExactFunctors C X).ι) ≫ (ihom.ev C).app X) _ hT
    exact (congrArg₂ (fun f g ↦ AreHomotopic f g)
      (uncurry_productFunctorFamily_pre_left (b := b) (leftExactFunctors C X).ι
        (leftExactFunctors D X).ι d₀)
      (uncurry_eq_lift_ev (fst _ _ ≫ (leftExactFunctors C X).ι))).mpr h
  · apply areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
    rw [Category.assoc, leftExactFunctorsPrecomp_ι]
    change AreHomotopic ((productLeftExactInverse hC hD hπ ≫ (leftExactFunctors (C ⊗ D) X).ι) ≫
      (pre (productSliceRight c₀ D)).app X) (snd _ _ ≫ (leftExactFunctors D X).ι)
    rw [productLeftExactInverse_ι]
    apply areHomotopic_of_areHomotopic_uncurry
    have hT : ∀ z : (D ⊗ P) _⦋0⦌, IsFinal X ((CartesianMonoidalCategory.lift (SSet.const c₀)
        (snd D P ≫ fst _ _ ≫ (leftExactFunctors C X).ι) ≫
        (ihom.ev C).app X).app (op ⦋0⦌) z) := fun z ↦ by
      let w : (leftExactFunctors C X : SSet.{u}) _⦋0⦌ := (snd D P ≫ fst _ _).app (op ⦋0⦌) z
      refine (congrArg (fun g ↦ IsFinal X (g.app (op ⦋0⦌) z)) (comp_evalAtVertex_eq_lift c₀
        (snd D P ≫ fst _ _ ≫ (leftExactFunctors C X).ι))).mp ?_
      exact (congrArg (IsFinal X) (evalAtVertex_app_eq c₀ w.val)).mpr
        (isFinal_app_of_isLeftExact ((mem_leftExactFunctors_iff _).1 w.property) hc₀)
    have h := areHomotopic_productApex_lift_final_right hb (CartesianMonoidalCategory.lift
      (fst D P) (snd D P ≫ snd _ _ ≫ (leftExactFunctors D X).ι) ≫ (ihom.ev D).app X) _ hT
    exact (congrArg₂ (fun f g ↦ AreHomotopic f g)
      (uncurry_productFunctorFamily_pre_right (b := b) (leftExactFunctors C X).ι
        (leftExactFunctors D X).ι c₀)
      (uncurry_eq_lift_ev (snd _ _ ≫ (leftExactFunctors D X).ι))).mpr h

omit [C.Quasicategory] [D.Quasicategory] [X.Quasicategory] in
/-- The inverse after the comparison functor, transposed: `((c, d), H) ↦ H(c₀, d) × H(c, d₀)`. -/
theorem uncurry_restriction_productFunctorFamily {W : SSet.{u}} (i : W ⟶ (ihom (C ⊗ D)).obj X)
    (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) :
    uncurry (CartesianMonoidalCategory.lift (i ≫ (pre (productSliceLeft C d₀)).app X)
        (i ≫ (pre (productSliceRight c₀ D)).app X) ≫ productFunctorFamily b) =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (SSet.const c₀) (fst _ _ ≫ snd C D)) (snd _ _) ≫
            uncurry i)
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (fst _ _ ≫ fst C D) (SSet.const d₀)) (snd _ _) ≫
            uncurry i) ≫ productApex b := by
  rw [uncurry_natural_left, productFunctorFamily, uncurry_curry, productFunctorFamilyUncurried,
    uncurry_eq_lift_ev' i]
  simp only [← Category.assoc]
  congr 2

/-- The value of a family of edges to a final object at its target. -/
private theorem isFinal_edgeFamily_target {C : SSet.{u}} {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {e : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (he : e ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) C = SSet.const c₀) (c : C _⦋0⦌) :
    IsFinal C ((functorSimplicialSetVertexEquiv _ C (e.app (op ⦋0⦌) c)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1)) := by
  have h := hc₀
  rw [← const_app_zero_vertex c₀ c, ← he, NatTrans.comp_app, types_comp_apply,
    evalAtVertex_app_eq] at h
  exact h

/-- The inverse after the comparison functor is equivalent to the identity. -/
theorem areHomotopic_comp_productLeftExactInverse (hX : AdmitsFiniteColimits X.op)
    (hb : IsBinaryProductFamily b) (hπ : IsLeftExact (productApex b)) :
    AreHomotopic (productLeftExactRestriction hC hD hc₀ hd₀ X ≫ productLeftExactInverse hC hD hπ)
      (𝟙 _) := by
  let := quasicategory_leftExactFunctors (C ⊗ D) X
  let := functorSimplicialSet_quasicategory (C ⊗ D) X
  apply areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
  rw [Category.assoc, productLeftExactInverse_ι, Category.id_comp]
  have hΦ : productLeftExactRestriction hC hD hc₀ hd₀ X ≫
      ((leftExactFunctors C X).ι ⊗ₘ (leftExactFunctors D X).ι) =
      lift ((leftExactFunctors (C ⊗ D) X).ι ≫ (pre (productSliceLeft C d₀)).app X)
        ((leftExactFunctors (C ⊗ D) X).ι ≫ (pre (productSliceRight c₀ D)).app X) := by
    rw [productLeftExactRestriction, lift_map, leftExactFunctorsPrecomp_ι,
      leftExactFunctorsPrecomp_ι]
    rfl
  refine (congrArg (fun f ↦ AreHomotopic f _)
    ((Category.assoc _ _ _).symm.trans (hΦ =≫ productFunctorFamily b))).mpr ?_
  apply areHomotopic_of_areHomotopic_uncurry
  obtain ⟨eC, heC₀, heC₁⟩ := exists_edgeFamily_of_isFinal (𝟙 C) (SSet.const c₀)
    (fun c ↦ by rw [const_app_zero_vertex]; exact hc₀)
  obtain ⟨eD, heD₀, heD₁⟩ := exists_edgeFamily_of_isFinal (𝟙 D) (SSet.const d₀)
    (fun d ↦ by rw [const_app_zero_vertex]; exact hd₀)
  let ι : (leftExactFunctors (C ⊗ D) X : SSet.{u}) ⟶ (ihom (C ⊗ D)).obj X :=
    (leftExactFunctors (C ⊗ D) X).ι
  have hS := areHomotopic_productApex_of_squareFamily hb
    (curry (squareFamily eC eD (uncurry ι))) (fun v ↦ by
      rw [squareFamily_vertex]
      have hH := (mem_leftExactFunctors_iff _).1 ((snd (C ⊗ D) _).app (op ⦋0⦌) v).property
      have h2 := ((productFiniteLimits_isLeftExact_tfae hC hD hX (functorSimplicialSetVertexEquiv
        (C ⊗ D) X ((snd (C ⊗ D) _).app (op ⦋0⦌) v).val)).out 1 2).1 hH
      exact h2.2.2 _ _ (isFinal_edgeFamily_target hc₀ heC₁ _)
        (isFinal_edgeFamily_target hd₀ heD₁ _))
  rw [squareFamily_evaluation, squareFamily_evaluation, squareFamily_evaluation, heC₀, heC₁,
    heD₀, heD₁] at hS
  simp only [Category.comp_id, SSet.comp_const, lift_comp_fst_snd, lift_fst_snd,
    Category.id_comp] at hS
  exact (congrArg₂ (fun f g ↦ AreHomotopic f g)
    (uncurry_restriction_productFunctorFamily (b := b) ι c₀ d₀) rfl).mpr hS

/-- **HTT Lemma 7.3.3.5, core.** Let `C` and `D` admit finite limits, with final objects `c₀`
and `d₀`, and let `X` admit finite limits. Then the comparison functor
`[C × D, X] → [C, X] × [D, X]` is a categorical equivalence. An inverse is
`(f, g) ↦ ((c, d) ↦ g(d) × f(c))` for any family `b` of binary product cones in `X`; the product
functor of `b` is left exact by `isLeftExact_productApex`. -/
theorem categoricalEquivalences_productLeftExactRestriction (hX : AdmitsFiniteColimits X.op) :
    categoricalEquivalences (productLeftExactRestriction hC hD hc₀ hd₀ X) := by
  let := quasicategory_leftExactFunctors (C ⊗ D) X
  let := quasicategory_leftExactFunctors C X
  let := quasicategory_leftExactFunctors D X
  let : ((leftExactFunctors C X : SSet.{u}) ⊗ (leftExactFunctors D X : SSet.{u})).Quasicategory :=
    quasicategory_of_innerFibration (snd _ _)
  let hprod := exists_binaryProduct_of_admitsFiniteColimits_op hX
  have hb := isBinaryProductFamily_binaryProductFamily hprod
  have hπ := isLeftExact_productApex hX hb
  exact (categoricalEquivalences_iff_exists_inverse _).2 ⟨productLeftExactInverse hC hD hπ,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_comp_productLeftExactInverse hC hD hc₀ hd₀ hX hb hπ),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
      (areHomotopic_productLeftExactInverse_comp hC hD hc₀ hd₀ hb hπ)⟩

/-- **The boundary restriction `φ` of HTT Lemma 7.3.3.5.** Under the hypotheses of
`categoricalEquivalences_productLeftExactRestriction`, restriction `[C × D, X] → Fun(K, X)'` to
`K = (C₀ × D) ∪ (C × D₀)` is a categorical equivalence. -/
theorem categoricalEquivalences_productBoundaryRestriction (hX : AdmitsFiniteColimits X.op) :
    categoricalEquivalences (productBoundaryRestriction hc₀ hd₀ X hC hD) :=
  (categoricalEquivalences_productLeftExactRestriction_iff_boundary hc₀ hd₀ X hC hD
    (exists_isFinal_of_admitsFiniteColimits_op hX)).1
      (categoricalEquivalences_productLeftExactRestriction hC hD hc₀ hd₀ hX)

end Inverse

end

end HigherToposTheory
