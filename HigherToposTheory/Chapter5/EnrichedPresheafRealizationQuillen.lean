module

public import HigherToposTheory.Chapter5.EnrichedPresheafWeightedRealization
public import HigherToposTheory.Chapter5.SimplicialObjectPresentation
public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
public import HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel

/-!
# The weighted realization as an enriched Quillen adjunction

Let `V` be a braided closed monoidal category, `C` a `V`-enriched category, `M` a `V`-enriched
category with chosen enriched tensors `T` and cotensors `S`, and `g : C ⥤ M` an enriched functor.
`Chapter5/EnrichedPresheafWeightedRealization.lean` constructs the weighted realization
`L_g ⊣ R_g` between enriched presheaves on `C` and `M`, and the isomorphism
`Map(L_g P, Z) ≅ Map(P, R_g Z)` of enriched Hom objects. This file supplies the enriched and
homotopical structure of this adjunction.

* `coefficientEnriched`: `R_g = Map(g -, -)` is an enriched functor. Its action on `Map(Z, Z')`
  is postcomposition.
* `realizationEnriched`: `L_g` is an enriched functor. Its action on `Map(P, Q)` is
  postcomposition with the unit `Q ⟶ R_g L_g Q`, followed by the inverse of the isomorphism of
  enriched Hom objects. On the summand at `x` it is the enriched functoriality of `T(g x, -)`
  (`transposeComponent_realizationMap`).
* `enrichedHomIso_inv_naturality_source`, `enrichedHomIso_inv_naturality_target`: the
  isomorphism of enriched Hom objects is natural for the enriched actions of `L_g` and `R_g`.
* `realizationObjectAdjunction`: for `V = SSet.{u}` this gives an enriched adjunction
  `L_g ⊣ R_g` in the sense of `SplitUniverseQuillen.ObjectPresentation.Adjunction`, with the
  objects of the presheaf category and of `M` in independent universes.
* `realizationRepresentable_naturality`: the representable comparison
  `L_g (Map(-, c)) ≅ g c` of `realizationRepresentableIso` is natural in `c` on enriched Hom
  objects, for the enriched Yoneda action `yonedaMap`.
* `isQuillenAdjunction_realizationAdjunction`: if `V` is a monoidal model category, `M` a
  `V`-enriched model category and every `g c` is cofibrant, then `L_g ⊣ R_g` is a Quillen
  adjunction for any model structure on presheaves whose fibrations and weak equivalences are
  the projective ones. No properness assumption on `M` is used.
* `exists_projectiveModel_isQuillenAdjunction_realizationAdjunction`: the projective
  Kan–Quillen model structure of HTT Proposition A.3.3.2 on simplicial presheaves on a small
  simplicial category makes `L_g ⊣ R_g` a Quillen adjunction.

These are ingredients of the converse direction of
[HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930) (April 2017,
printed p. 912), which the source attributes to the methods of Dugger. The comparison of
presentations needed for that converse is not proved here.

Adapted from [Yonoha's plan in Hub #4099](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4099).
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Category Limits MonoidalCategory BraidedCategory Opposite HomotopicalAlgebra
open scoped MonoidalClosed

universe u v w a h

namespace HigherToposTheory.EnrichedPresheafWeightedRealization

open EnrichedFunctorCategory

section Enriched

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {C : Type w} [EnrichedCategory V C]
  [HasLimitsOfShape (Discrete Cᵒᵖ) V] [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) V]
  [HasEqualizers V]

/-- The projection of the enriched identity of presheaves, uncurried, is the right unitor. -/
theorem uncurry_eId_projection (P : EnrichedPresheaf V C) (x : C) :
    MonoidalClosed.uncurry (eId V P ≫ diagramEnrichedHomProjection _ _ (op x)) =
      (ρ_ (P.toEnrichedFunctor.obj (op x))).hom := by
  rw [diagram_eId_π]
  change MonoidalClosed.uncurry (MonoidalClosed.id _) = _
  rw [MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry]

/-- The projection of the enriched composition of presheaves, uncurried, composes the
uncurried projections. -/
theorem uncurry_eComp_projection (P Q R : EnrichedPresheaf V C) (x : C) :
    MonoidalClosed.uncurry (eComp V P Q R ≫ diagramEnrichedHomProjection _ _ (op x)) =
      (α_ _ _ _).inv ≫
        MonoidalClosed.uncurry
          (diagramEnrichedHomProjection P.toEnrichedFunctor Q.toEnrichedFunctor (op x)) ▷ _ ≫
        MonoidalClosed.uncurry
          (diagramEnrichedHomProjection Q.toEnrichedFunctor R.toEnrichedFunctor (op x)) := by
  rw [diagram_eComp_π]
  exact uncurry_tensorHom_eComp _ _

omit [BraidedCategory V] [MonoidalClosed V] [EnrichedCategory V C] [HasLimitsOfShape (Discrete Cᵒᵖ) V]
  [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) V] [HasEqualizers V] in
private theorem assoc_whisker_exchange {X X' A B D E : V} (f : X' ⟶ X) (e : A ⊗ B ⟶ D)
    (e' : X ⊗ D ⟶ E) :
    (f ▷ A) ▷ B ≫ (α_ X A B).hom ≫ X ◁ e ≫ e' = (α_ X' A B).hom ≫ X' ◁ e ≫ f ▷ D ≫ e' := by
  rw [associator_naturality_left_assoc, whisker_exchange_assoc]

omit [BraidedCategory V] [MonoidalClosed V] [EnrichedCategory V C] [HasLimitsOfShape (Discrete Cᵒᵖ) V]
  [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) V] [HasEqualizers V] in
private theorem comp_tensorHom_split {A B B' D E : V} (f : A ⟶ B) (f' : B ⟶ B') (k : D ⟶ E) :
    (f ≫ f') ⊗ₘ k = f ▷ D ≫ (f' ⊗ₘ k) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, id_comp]

section Coefficients

variable {M : Type a} [Category.{h} M] [EnrichedOrdinaryCategory V M] (g : EnrichedFunctor V C M)

/-- The `Map(Z, Z')`-graded transformation `Map(g -, Z) ⟶ Map(g -, Z')` given by composition. -/
def coefficientGraded (Z Z' : M) :
    GradedNatTrans ((Center.ofBraided V).obj (Z ⟶[V] Z'))
      ((coefficientFunctor g).obj Z).toEnrichedFunctor
      ((coefficientFunctor g).obj Z').toEnrichedFunctor where
  app x := MonoidalClosed.curry (eComp V (g.obj x.unop) Z Z')
  naturality x y := (gradedNaturality_iff (P := (coefficientFunctor g).obj Z)
    (Q := (coefficientFunctor g).obj Z') (K := Z ⟶[V] Z')
    (fun z ↦ MonoidalClosed.curry (eComp V (g.obj z) Z Z')) y.unop x.unop).2 (by
      simp only [MonoidalClosed.uncurry_curry]
      erw [act_coefficientPresheaf, act_coefficientPresheaf]
      rw [comp_whiskerRight_assoc, ← e_assoc']
      exact assoc_whisker_exchange _ _ _)

/-- **`R_g` as an enriched functor** `M ⥤ Fun(Cᵒᵖ, V)`. Its action on `Map(Z, Z')` is
postcomposition. -/
def coefficientEnriched : EnrichedFunctor V M (EnrichedPresheaf V C) where
  obj := (coefficientFunctor g).obj
  map Z Z' := (diagramEnrichedHomEquiv _ _ _).symm (coefficientGraded g Z Z')
  map_id Z := by
    apply diagramEnrichedHom_ext
    rintro ⟨x⟩
    rw [assoc, diagramEnrichedHomEquiv_symm_projection]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, uncurry_eId_projection]
    dsimp only [coefficientGraded]
    rw [MonoidalClosed.uncurry_curry, ← cancel_epi (ρ_ _).inv, Iso.inv_hom_id]
    exact e_comp_id V _ _
  map_comp Z Z' Z'' := by
    apply diagramEnrichedHom_ext
    rintro ⟨x⟩
    rw [assoc, assoc, diagramEnrichedHomEquiv_symm_projection, diagram_eComp_π,
      tensorHom_comp_tensorHom_assoc, diagramEnrichedHomEquiv_symm_projection,
      diagramEnrichedHomEquiv_symm_projection]
    dsimp only [coefficientGraded]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      uncurry_tensorHom_eComp, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    exact (e_assoc V _ _ _ _).symm

@[reassoc (attr := simp)]
theorem coefficientEnriched_map_projection (Z Z' : M) (x : C) :
    (coefficientEnriched g).map Z Z' ≫ diagramEnrichedHomProjection _ _ (op x) =
      MonoidalClosed.curry (eComp V (g.obj x) Z Z') :=
  diagramEnrichedHomEquiv_symm_projection _ _

theorem coefficientEnriched_obj (Z : M) :
    (coefficientEnriched g).obj Z = (coefficientFunctor g).obj Z := rfl

end Coefficients

section Realization

variable {M : Type a} [Category.{h} M] [EnrichedOrdinaryCategory V M]
  (T : EnrichedTensors V M) (g : EnrichedFunctor V C M) (S : EnrichedCotensors V M)
  [HasColimitsOfShape (Discrete C) M] [HasColimitsOfShape (Discrete (C × C)) M]
  [HasCoequalizers M]

omit [HasLimitsOfShape (Discrete Cᵒᵖ) V]
  [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) V] [HasEqualizers V] in
/-- The component at `x` of the unit `Q ⟶ R_g L_g Q` is the transpose of the summand at `x`. -/
theorem component_realizationAdjunction_unit (Q : EnrichedPresheaf V C) (x : C) :
    component ((realizationAdjunction T g).unit.app Q) (op x) =
      T.homEquiv _ _ _ (summand T g Q x) := by
  change component (homEquiv T g Q (realization T g Q) (𝟙 _)) (op x) = _
  rw [component_homEquiv, comp_id]

omit [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfShape (Discrete Cᵒᵖ) V]
  [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) V] [HasEqualizers V]
  [HasColimitsOfShape (Discrete C) M] [HasColimitsOfShape (Discrete (C × C)) M]
  [HasCoequalizers M] in
theorem equiv_eHomEquiv {X Y : M} {K : V} (f : T.tensor X K ⟶ Y) :
    T.equiv X (eHomEquiv V f) = (ρ_ K).hom ≫ T.homEquiv X K Y f := by
  change _ = (ρ_ K).hom ≫ ((ρ_ K).inv ≫ T.equiv X (eHomEquiv V f))
  rw [Iso.hom_inv_id_assoc]

omit [HasLimitsOfShape (Discrete Cᵒᵖ) V]
  [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) V] [HasEqualizers V] in
/-- Composing the transpose of a summand with a map out of the realization gives the transposed
component of the latter. -/
theorem homEquiv_summand_tensorHom_eComp {P : EnrichedPresheaf V C} {Z : M} {K : V}
    (φ : K ⟶ (realization T g P ⟶[V] Z)) (x : C) :
    (T.homEquiv _ _ _ (summand T g P x) ⊗ₘ φ) ≫ eComp V _ _ Z = transposeComponent φ x := by
  rw [transposeComponent, EnrichedTensors.equiv_precomp]

omit [HasLimitsOfShape (Discrete Cᵒᵖ) V]
  [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) V] [HasEqualizers V] in
/-- The transposed components of a composite in `M`. -/
theorem transposeComponent_tensorHom_eComp {P : EnrichedPresheaf V C} {Y Z : M} {K L : V}
    (φ : K ⟶ (realization T g P ⟶[V] Y)) (ψ : L ⟶ (Y ⟶[V] Z)) (x : C) :
    transposeComponent ((φ ⊗ₘ ψ) ≫ eComp V _ Y Z) x =
      (α_ _ _ _).inv ≫ (transposeComponent φ x ⊗ₘ ψ) ≫ eComp V _ Y Z := by
  rw [transposeComponent, assoc, eComp_eHomWhiskerRight, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, comp_id, EnrichedTensors.equiv_comp, transposeComponent]

/-- The transposed components of a map followed by the inverse of `enrichedHomIso`. -/
theorem transposeComponent_comp_enrichedHomIso_inv (P : EnrichedPresheaf V C) (Z : M) {K : V}
    (ψ : K ⟶ (P ⟶[V] (coefficientFunctor g).obj Z)) (x : C) :
    transposeComponent (ψ ≫ (enrichedHomIso T g S P Z).inv) x =
      MonoidalClosed.uncurry (ψ ≫ diagramEnrichedHomProjection _ _ (op x)) := by
  have h := enrichedHomEquiv_projection T g S P Z (ψ ≫ (enrichedHomIso T g S P Z).inv) x
  rw [← comp_enrichedHomIso_hom] at h
  simp only [assoc, Iso.inv_hom_id_assoc] at h
  rw [h, MonoidalClosed.uncurry_curry]

theorem transposeComponent_enrichedHomIso_inv (P : EnrichedPresheaf V C) (Z : M) (x : C) :
    transposeComponent (enrichedHomIso T g S P Z).inv x =
      MonoidalClosed.uncurry (diagramEnrichedHomProjection _ _ (op x)) := by
  simpa only [id_comp] using transposeComponent_comp_enrichedHomIso_inv T g S P Z (𝟙 _) x

include S in
/-- Maps into `Map(L_g P, Z)` are determined by their transposed components. -/
theorem realization_eHom_ext {P : EnrichedPresheaf V C} {Z : M} {K : V}
    {φ ψ : K ⟶ (realization T g P ⟶[V] Z)}
    (h : ∀ x, transposeComponent φ x = transposeComponent ψ x) : φ = ψ := by
  apply (enrichedHomEquiv T g S P Z K).injective
  apply diagramEnrichedHom_ext
  rintro ⟨x⟩
  rw [enrichedHomEquiv_projection, enrichedHomEquiv_projection, h]

/-- The enriched action `Map(P, Q) ⟶ Map(L_g P, L_g Q)` of `L_g`: postcomposition with the unit
`Q ⟶ R_g L_g Q`, then the inverse of the isomorphism of enriched Hom objects. -/
def realizationMap (P Q : EnrichedPresheaf V C) :
    (P ⟶[V] Q) ⟶ (realization T g P ⟶[V] realization T g Q) :=
  eHomWhiskerLeft V P ((realizationAdjunction T g).unit.app Q) ≫
    (enrichedHomIso T g S P (realization T g Q)).inv

/-- On the summand at `x`, the enriched action of `L_g` is the enriched functoriality of
`T(g x, -)` followed by the summand. -/
theorem transposeComponent_realizationMap (P Q : EnrichedPresheaf V C) (x : C) :
    transposeComponent (realizationMap T g S P Q) x =
      MonoidalClosed.uncurry
          (diagramEnrichedHomProjection P.toEnrichedFunctor Q.toEnrichedFunctor (op x)) ≫
        T.homEquiv _ _ _ (summand T g Q x) := by
  rw [realizationMap, transposeComponent_comp_enrichedHomIso_inv]
  erw [diagram_whiskerLeft_π]
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    MonoidalClosed.uncurry_natural_right, component_realizationAdjunction_unit]

/-- **`L_g` as an enriched functor** `Fun(Cᵒᵖ, V) ⥤ M`. -/
def realizationEnriched : EnrichedFunctor V (EnrichedPresheaf V C) M where
  obj := realization T g
  map := realizationMap T g S
  map_id P := by
    apply realization_eHom_ext T g S
    intro x
    rw [transposeComponent_comp, transposeComponent_realizationMap, ← assoc,
      ← MonoidalClosed.uncurry_natural_left, uncurry_eId_projection, transposeComponent,
      ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight, comp_id, equiv_eHomEquiv]
  map_comp P Q R := by
    apply realization_eHom_ext T g S
    intro x
    rw [transposeComponent_comp, transposeComponent_realizationMap, ← assoc,
      ← MonoidalClosed.uncurry_natural_left, uncurry_eComp_projection,
      transposeComponent_tensorHom_eComp, transposeComponent_realizationMap, comp_tensorHom_split]
    simp only [assoc]
    erw [homEquiv_summand_tensorHom_eComp]
    rw [transposeComponent_realizationMap]
    rfl

theorem realizationEnriched_obj (P : EnrichedPresheaf V C) :
    (realizationEnriched T g S).obj P = realization T g P := rfl

theorem realizationEnriched_map (P Q : EnrichedPresheaf V C) :
    (realizationEnriched T g S).map P Q = realizationMap T g S P Q := rfl

/-- On unit-graded elements, the enriched action of `L_g` is its action on maps. -/
theorem eHomEquiv_realizationMap {P Q : EnrichedPresheaf V C} (f : P ⟶ Q) :
    eHomEquiv V f ≫ realizationMap T g S P Q = eHomEquiv V ((realizationFunctor T g).map f) := by
  apply realization_eHom_ext T g S
  intro x
  rw [transposeComponent_comp, transposeComponent_realizationMap, ← assoc,
    ← MonoidalClosed.uncurry_natural_left, diagram_eHomEquiv_π, transposeComponent]
  erw [← eHomEquiv_comp_eHomWhiskerRight, equiv_eHomEquiv]
  rw [summand_realizationFunctor_map, homEquiv_tensorParameter_map,
    MonoidalClosed.enrichedOrdinaryCategorySelf_homEquiv, MonoidalClosed.curry',
    MonoidalClosed.uncurry_curry, assoc]

/-- The isomorphism of enriched Hom objects is natural in the source for the enriched action of
`L_g`. This is the source condition of `SplitUniverseQuillen.EnrichedAdjunction.ofHomIso`. -/
theorem enrichedHomIso_inv_naturality_source (P Q : EnrichedPresheaf V C) (Z : M) :
    (realizationMap T g S P Q ⊗ₘ (enrichedHomIso T g S Q Z).inv) ≫
        eComp V (realization T g P) (realization T g Q) Z =
      eComp V P Q ((coefficientFunctor g).obj Z) ≫ (enrichedHomIso T g S P Z).inv := by
  apply realization_eHom_ext T g S
  intro x
  rw [transposeComponent_comp_enrichedHomIso_inv, uncurry_eComp_projection]
  erw [transposeComponent_tensorHom_eComp]
  rw [transposeComponent_realizationMap, comp_tensorHom_split]
  simp only [assoc]
  erw [homEquiv_summand_tensorHom_eComp]
  rw [transposeComponent_enrichedHomIso_inv]
  rfl

/-- The isomorphism of enriched Hom objects is natural in the target for the enriched action of
`R_g`. This is the target condition of `SplitUniverseQuillen.EnrichedAdjunction.ofHomIso`. -/
theorem enrichedHomIso_inv_naturality_target (P : EnrichedPresheaf V C) (Z Z' : M) :
    ((enrichedHomIso T g S P Z).inv ▷ (Z ⟶[V] Z')) ≫ eComp V (realization T g P) Z Z' =
      ((P ⟶[V] (coefficientFunctor g).obj Z) ◁ (coefficientEnriched g).map Z Z') ≫
        eComp V P ((coefficientFunctor g).obj Z) ((coefficientFunctor g).obj Z') ≫
          (enrichedHomIso T g S P Z').inv := by
  apply realization_eHom_ext T g S
  intro x
  rw [← tensorHom_id, transposeComponent_tensorHom_eComp, transposeComponent_enrichedHomIso_inv]
  conv_rhs => rw [← assoc, transposeComponent_comp_enrichedHomIso_inv, assoc,
    MonoidalClosed.uncurry_natural_left, uncurry_eComp_projection]
  conv_rhs => erw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  conv_rhs => erw [
    ← MonoidalClosed.uncurry_natural_left, coefficientEnriched_map_projection,
    MonoidalClosed.uncurry_curry]
  rw [tensorHom_id]

end Realization

section Representable

variable {M : Type a} [Category.{h} M] [EnrichedOrdinaryCategory V M]
  (T : EnrichedTensors V M) (g : EnrichedFunctor V C M) (S : EnrichedCotensors V M)
  [HasColimitsOfShape (Discrete C) M] [HasColimitsOfShape (Discrete (C × C)) M]
  [HasCoequalizers M]

/-- The `Map(c, d)`-graded transformation `Map(-, c) ⟶ Map(-, d)` given by composition. -/
def yonedaGraded (c d : C) :
    GradedNatTrans ((Center.ofBraided V).obj (c ⟶[V] d))
      (representable (V := V) c).toEnrichedFunctor (representable (V := V) d).toEnrichedFunctor where
  app x := MonoidalClosed.curry (eComp V x.unop c d)
  naturality x y := (gradedNaturality_iff (P := representable c) (Q := representable d)
    (K := c ⟶[V] d) (fun z ↦ MonoidalClosed.curry (eComp V z c d)) y.unop x.unop).2 (by
      simp only [MonoidalClosed.uncurry_curry, act_representable]
      rw [← e_assoc']
      rfl)

/-- The enriched Yoneda action `Map(c, d) ⟶ Map(Map(-, c), Map(-, d))`. -/
def yonedaMap (c d : C) : (c ⟶[V] d) ⟶ (representable (V := V) c ⟶[V] representable d) :=
  (diagramEnrichedHomEquiv _ _ _).symm (yonedaGraded c d)

@[reassoc (attr := simp)]
theorem yonedaMap_projection (c d x : C) :
    yonedaMap (V := V) c d ≫ diagramEnrichedHomProjection _ _ (op x) =
      MonoidalClosed.curry (eComp V x c d) :=
  diagramEnrichedHomEquiv_symm_projection _ _

/-- **Naturality of the representable comparison on enriched Hom objects**: under
`L_g (Map(-, c)) ≅ g c`, the enriched action of `L_g` on the enriched Yoneda action is the
enriched action `Map(c, d) ⟶ Map(g c, g d)` of `g`, in every simplicial degree. -/
theorem realizationRepresentable_naturality (c d : C) :
    yonedaMap c d ≫ realizationMap T g S (representable c) (representable d) ≫
        eHomWhiskerLeft V _ (realizationRepresentableIso T g d).hom =
      g.map c d ≫ eHomWhiskerRight V (realizationRepresentableIso T g c).hom _ := by
  apply realization_eHom_ext T g S
  intro x
  conv_lhs => rw [transposeComponent, assoc, assoc, eHom_whisker_exchange]
  simp only [← assoc]
  rw [EnrichedTensors.equiv_postcomp]
  change transposeComponent (yonedaMap c d ≫ realizationMap T g S _ _) x ≫ _ = _
  rw [transposeComponent_comp, transposeComponent_realizationMap, ← assoc,
    ← MonoidalClosed.uncurry_natural_left, yonedaMap_projection, MonoidalClosed.uncurry_curry,
    EnrichedTensors.homEquiv_apply, assoc, assoc, ← eHomWhiskerLeft_comp,
    ← EnrichedTensors.homEquiv_apply, summand_realizationRepresentableIso_hom]
  erw [Equiv.apply_symm_apply]
  rw [transposeComponent, assoc, ← eHomWhiskerRight_comp,
    summand_realizationRepresentableIso_hom, EnrichedTensors.equiv_precomp]
  erw [Equiv.apply_symm_apply]
  exact g.map_comp x c d

end Representable

end Enriched

section Simplicial

attribute [local instance high] MonoidalClosed.enrichedCategorySelf
  MonoidalClosed.enrichedOrdinaryCategorySelf

variable {C : Type w} [EnrichedCategory SSet.{u} C] [HasLimitsOfShape (Discrete Cᵒᵖ) SSet.{u}]
  [HasLimitsOfShape (Discrete (Cᵒᵖ × Cᵒᵖ)) SSet.{u}]
  {M : Type a} [Category.{h} M] [EnrichedOrdinaryCategory SSet.{u} M] (T : EnrichedTensors SSet.{u} M)
  (g : EnrichedFunctor SSet.{u} C M) (S : EnrichedCotensors SSet.{u} M)
  [HasColimitsOfShape (Discrete C) M] [HasColimitsOfShape (Discrete (C × C)) M]
  [HasCoequalizers M]

open SplitUniverseQuillen ObjectPresentation in
/-- **The weighted realization as a simplicially enriched adjunction.** For a small simplicial
category `C` and a simplicial category `M` with tensors and cotensors, `L_g ⊣ R_g` is an enriched
adjunction between the enriched functors `realizationEnriched` and `coefficientEnriched`. Its
counit mate on `Map(P, R_g Z)` is the inverse of `enrichedHomIso`. The objects of `M` may lie in
any universe. -/
def realizationObjectAdjunction :
    ObjectPresentation.Adjunction (realizationEnriched T g S) (coefficientEnriched g) := by
  let A := EnrichedAdjunction.ofHomIso
    (C := Objects.{a} (EnrichedPresheaf SSet.{u} C)) (D := Objects.{max (u + 1) w} M)
    (F := map (realizationEnriched T g S)) (G := map (coefficientEnriched g))
    (fun P Z ↦ (enrichedHomIso T g S P.down Z.down).symm)
    (fun P Q Z ↦ enrichedHomIso_inv_naturality_source T g S P.down Q.down Z.down)
    (fun P Z Z' ↦ enrichedHomIso_inv_naturality_target T g S P.down Z.down Z'.down)
  exact ⟨⟨fun Z ↦ A.counit.app ⟨Z⟩, fun Z Z' ↦ A.counit.naturality ⟨Z⟩ ⟨Z'⟩⟩,
    fun P Z ↦ A.isIso_mate ⟨P⟩ ⟨Z⟩⟩

end Simplicial

section Quillen

private theorem map_fibration_of_isQuillenAdjunction {A : Type*} {B : Type*} [Category* A]
    [Category* B] [ModelCategory A] [ModelCategory B] {F : A ⥤ B} {G : B ⥤ A} {adj : F ⊣ G}
    (q : IsQuillenAdjunction adj) {X Y : B} (p : X ⟶ Y) (hp : fibrations B p) :
    fibrations A (G.map p) := by
  rw [← trivialCofibrations_rlp]
  intro U W i hi
  rw [← trivialCofibrations_rlp] at hp
  exact (adj.hasLiftingProperty_iff i p).1 (hp _ (q.map_trivialCofibration i hi))

private theorem map_trivialFibration_of_isQuillenAdjunction {A : Type*} {B : Type*} [Category* A]
    [Category* B] [ModelCategory A] [ModelCategory B] {F : A ⥤ B} {G : B ⥤ A} {adj : F ⊣ G}
    (q : IsQuillenAdjunction adj) {X Y : B} (p : X ⟶ Y) (hp : trivialFibrations B p) :
    trivialFibrations A (G.map p) := by
  rw [← cofibrations_rlp]
  intro U W i hi
  rw [← cofibrations_rlp] at hp
  exact (adj.hasLiftingProperty_iff i p).1 (hp _ (q.map_cofibration i hi))

private theorem isQuillenAdjunction_of_right {A : Type*} {B : Type*} [Category* A]
    [Category* B] [ModelCategory A] [ModelCategory B] {F : A ⥤ B} {G : B ⥤ A} {adj : F ⊣ G}
    (hF : ∀ ⦃X Y : B⦄ (p : X ⟶ Y), fibrations B p → fibrations A (G.map p))
    (hT : ∀ ⦃X Y : B⦄ (p : X ⟶ Y), trivialFibrations B p → trivialFibrations A (G.map p)) :
    IsQuillenAdjunction adj := by
  constructor
  · intro X Y i hi
    rw [← trivialFibrations_llp] at hi ⊢
    exact fun _ _ p hp ↦ (adj.hasLiftingProperty_iff i p).2 (hi _ (hT p hp))
  · intro X Y i hi
    rw [← fibrations_llp] at hi ⊢
    exact fun _ _ p hp ↦ (adj.hasLiftingProperty_iff i p).2 (hi _ (hF p hp))

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] [ModelCategory V] [IsMonoidalModelCategory V]
  {C : Type w} [EnrichedCategory V C]
  {M : Type a} [Category.{h} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  (T : EnrichedTensors V M) (g : EnrichedFunctor V C M)
  [HasColimitsOfShape (Discrete C) M] [HasColimitsOfShape (Discrete (C × C)) M]
  [HasCoequalizers M]

/-- **The weighted realization is a Quillen adjunction.** Let `V` be a monoidal model category,
`M` a `V`-enriched model category and `g` an enriched functor all of whose values `g c` are
cofibrant. For any model structure on enriched presheaves whose fibrations are the projective
fibrations and whose weak equivalences are the componentwise weak equivalences, `L_g ⊣ R_g` is a
Quillen adjunction: `R_g` sends a (trivial) fibration `p` to the family of (trivial) fibrations
`Map(g c, p)`. No properness of `M` is used. -/
theorem isQuillenAdjunction_realizationAdjunction [ModelCategory (EnrichedPresheaf V C)]
    (hM : IsEnrichedModelCategory V M) (hg : ∀ c : C, IsCofibrant (g.obj c))
    (hF : fibrations (EnrichedPresheaf V C) = EnrichedFunctorCategory.projectiveFibrations)
    (hW : weakEquivalences (EnrichedPresheaf V C) = EnrichedFunctorCategory.diagramWeakEquivalences) :
    IsQuillenAdjunction (realizationAdjunction T g) := by
  have q (c : C) : IsQuillenAdjunction ((hM.modelTensors T).tensorHom (g.obj c)) :=
    letI := hg c
    (hM.modelTensors T).tensorHomQuillen (g.obj c)
  apply isQuillenAdjunction_of_right
  · intro Z Z' p hp
    rw [hF]
    exact fun ⟨c⟩ ↦ by
      erw [component_coefficientMap]
      exact map_fibration_of_isQuillenAdjunction (q c) p hp
  · intro Z Z' p hp
    have h (c : C) := map_trivialFibration_of_isQuillenAdjunction (q c) p hp
    refine ⟨?_, ?_⟩
    · rw [hF]
      exact fun ⟨c⟩ ↦ by
        erw [component_coefficientMap]
        exact (h c).1
    · rw [hW]
      exact fun ⟨c⟩ ↦ by
        erw [component_coefficientMap]
        exact (h c).2

end Quillen

section KanQuillen

attribute [local instance high] MonoidalClosed.enrichedCategorySelf
  MonoidalClosed.enrichedOrdinaryCategorySelf

/-- **The projective Kan–Quillen model structure makes `L_g ⊣ R_g` a Quillen adjunction.** For a
small simplicial category `C`, the projective model structure of HTT Proposition A.3.3.2 on
simplicial presheaves on `C` (from `exists_simplicialDiagramProjectiveModel`) makes the weighted
realization adjunction of an enriched functor `g : C ⥤ M` into a simplicial model category a
Quillen adjunction, if every `g c` is cofibrant. -/
theorem exists_projectiveModel_isQuillenAdjunction_realizationAdjunction
    {C : Type u} [EnrichedCategory SSet.{u} C] {M : Type a} [Category.{h} M]
    [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
    (hM : IsSimplicialModelCategory.{u} M) (T : EnrichedTensors SSet.{u} M)
    (g : EnrichedFunctor SSet.{u} C M) [HasColimitsOfShape (Discrete C) M]
    [HasColimitsOfShape (Discrete (C × C)) M] [HasCoequalizers M]
    (hg : ∀ c : C, IsCofibrant (g.obj c)) :
    letI := kanQuillenModelCategory.{u}
    ∃ _ : ModelCategory (EnrichedPresheaf SSet.{u} C),
      cofibrations (EnrichedPresheaf SSet.{u} C) = EnrichedFunctorCategory.projectiveCofibrations ∧
      weakEquivalences (EnrichedPresheaf SSet.{u} C) = EnrichedFunctorCategory.diagramWeakEquivalences ∧
      fibrations (EnrichedPresheaf SSet.{u} C) = EnrichedFunctorCategory.projectiveFibrations ∧
      IsQuillenAdjunction (realizationAdjunction T g) := by
  let := kanQuillenModelCategory.{u}
  have := kanQuillen_isMonoidalModelCategory.{u}
  obtain ⟨P, -, hC, hW, hF, -, -⟩ :=
    exists_simplicialDiagramProjectiveModel (EnrichedCat.of SSet.{u} Cᵒᵖ)
  let : ModelCategory (EnrichedPresheaf SSet.{u} C) := P
  exact ⟨P, hC, hW, hF, isQuillenAdjunction_realizationAdjunction T g
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hM) hg hF hW⟩

end KanQuillen

end HigherToposTheory.EnrichedPresheafWeightedRealization
