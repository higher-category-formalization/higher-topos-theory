module

public import HigherToposTheory.Chapter5.CompactSpacesCardinalSmall
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.SmallKanColimitEquivalences
public import HigherToposTheory.Chapter7.SheafStalks

import HigherToposTheory.Chapter5.PresheafRecognition
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.SheafStalks

/-!
# Equivalences of filtered colimits of spaces over small subposets

Let `κ < τ` be regular cardinals with `τ` uncountable and `a ^ b < τ` for all `a < τ` and `b < κ`
(`HasSharpCardinalBound κ τ`). Let `I` be a `κ`-filtered poset, and let `f_γ : X_γ ⟶ Y_γ` be fewer
than `τ` morphisms of diagrams `N(I) ⟶ 𝒮` with values in the `τ`-compact spaces, such that each
`colim X_γ ⟶ colim Y_γ` is an equivalence. We show that every subset of `I` with fewer than `τ`
elements lies in a `κ`-filtered subset `U` with fewer than `τ` elements such that all maps
`colim (X_γ | U) ⟶ colim (Y_γ | U)` are equivalences.

This is [HTT Lemma 5.5.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=493) with the
additional hypothesis `κ < τ`. The printed lemma allows `κ = τ`, and then it is false (Hub #3104).
The same correction is needed for HTT Lemma 5.5.4.3, on simplicial sets.

## The condition on colimits

A transformation of diagrams is a map `H : K × Δ[1] ⟶ C`. It induces an equivalence of colimits
(`InducesColimitEquivalence`) if for all transformations of colimit cones which extend `H`, the edge
at the cone point is an equivalence. In `𝒮` such extensions exist, and the condition holds for all
of them if it holds for one. It is also equivalent to the condition that the colimit functor
`Fun(K, 𝒮) ⟶ 𝒮` sends `H` to an equivalence.

## Proof

A transformation of diagrams of spaces on `N(I)` is homotopic to one given by a functor from
`I × [1]` to Kan complexes. Filtered colimits of Kan complexes are homotopy colimits, so the
condition is that the map of colimits of simplicial sets is a homotopy equivalence. The values are
essentially `τ`-small since they are `τ`-compact
(`IsKappaCompactObject.isEssentiallyCardinalSmallSpace`). So the corrected Lemma 5.5.4.3
(`SmallKanColimitEquivalences.exists_smallFilteredSubposet_colimitEquivalences`) applies.

## Main results

* `IsColimitTransformation.inducesColimitEquivalence_iff` and
  `inducesColimitEquivalence_iff_spaceColimitFunctor`: independence of the choice of colimits.
* `inducesColimitEquivalence_strictKanTransformation_iff`: for a natural transformation of filtered
  diagrams of Kan complexes, the condition is on the map of colimits of simplicial sets.
* `exists_smallFilteredSubposet_inducesColimitEquivalence`: the corrected lemma. The variant
  `exists_smallFilteredSubposet_inducesColimitEquivalence_of_essentiallySmall` only assumes that the
  values are essentially `τ`-small.
* `exists_smallFilteredSubposet_isIso_compactSpaceColimitFunctor`: the corrected lemma for morphisms
  of `Fun(N(I), 𝒮^τ)` and the colimit functors.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w q

namespace HigherToposTheory

noncomputable section

/-! ### Maps of colimits -/

section Definition

variable {K C : SSet.{v}}

/-- Let `H : K × Δ[1] ⟶ C` be a transformation of diagrams `X ⟶ Y`. This says that `Q` is a
transformation from a colimit cone of `X` to a colimit cone of `Y` which extends `H`. The edge of
`Q` at the cone point is the map `colim X ⟶ colim Y` induced by `H`. -/
structure IsColimitTransformation (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ C)
    (Q : simplicialRightCone K ⊗ (Δ[1] : SSet.{v}) ⟶ C) : Prop where
  /-- The transformation of cones extends `H`. -/
  base : simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q = H
  /-- The source of the transformation is a colimit cone. -/
  isColimitDiagram_zero : IsColimitDiagram (ι₀ ≫ Q)
  /-- The target of the transformation is a colimit cone. -/
  isColimitDiagram_one : IsColimitDiagram (ι₁ ≫ Q)

/-- The transformation `H : X ⟶ Y` of diagrams `K ⟶ C` induces an equivalence
`colim X ⟶ colim Y`. The condition is on all choices of the colimits and of the induced map. For
spaces they exist (`exists_isColimitTransformation`), and one choice decides
(`IsColimitTransformation.inducesColimitEquivalence_iff`). -/
@[expose] def InducesColimitEquivalence (H : K ⊗ (Δ[1] : SSet.{v}) ⟶ C) : Prop :=
  ∀ Q, IsColimitTransformation H Q →
    IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex K))

end Definition

section Spaces

variable {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]

/-- The colimit cone `spaceColimitCone K`, as a diagram of functors on `Fun(K, spaces)`. -/
private def evaluationCone (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] :
    simplicialRightCone K ⟶ (ihom ((ihom K).obj spaces.{u})).obj spaces.{u} :=
  spaceColimitCone K

private theorem evaluationCone_base : simplicialRightConeDiagram.app K ≫ evaluationCone K =
    curry ((β_ ((ihom K).obj spaces.{u}) K).hom ≫ (ihom.ev K).app spaces.{u}) :=
  spaceColimitCone_base K

private theorem isColimitDiagram_evaluationCone (X : ((ihom K).obj spaces.{u}) _⦋0⦌) :
    IsColimitDiagram (evaluationCone K ≫ evalAtVertex X spaces.{u}) :=
  (isColimitDiagram_functorSpaces_iff _).1 (isColimitDiagram_spaceColimitCone K) X

/-- The transformation of colimit cones given by `spaceColimitCone`. -/
private def spaceColimitTransformation (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  (_ ◁ curry H) ≫ (β_ _ _).hom ≫ uncurry (evaluationCone K)

/-- The end of `spaceColimitTransformation H` at a vertex `i` of `Δ[1]`. -/
private theorem isColimitDiagram_spaceColimitTransformation_end
    (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    IsColimitDiagram (lift (𝟙 (simplicialRightCone K)) (SSet.const i) ≫
      spaceColimitTransformation H) := by
  have h : lift (𝟙 (simplicialRightCone K)) (SSet.const i) ≫ spaceColimitTransformation H =
      evaluationCone K ≫ evalAtVertex ((curry H).app (op ⦋0⦌) i) spaces.{u} := by
    rw [comp_evalAtVertex, spaceColimitTransformation, ← Category.assoc, ← Category.assoc,
      lift_whiskerLeft, lift_braiding_hom, SSet.const_comp]
  exact (congrArg IsColimitDiagram h).mpr (isColimitDiagram_evaluationCone _)

private theorem isColimitTransformation_spaceColimitTransformation
    (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    IsColimitTransformation H (spaceColimitTransformation H) := by
  refine ⟨?_, isColimitDiagram_spaceColimitTransformation_end H _,
    isColimitDiagram_spaceColimitTransformation_end H _⟩
  have h : ((ihom K).obj spaces.{u}) ◁ simplicialRightConeDiagram.app K ≫
      uncurry (evaluationCone K) = (β_ _ K).hom ≫ (ihom.ev K).app spaces.{u} := by
    rw [← uncurry_natural_left, evaluationCone_base, uncurry_curry]
  rw [spaceColimitTransformation, ← whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_left_assoc]
  refine (congrArg (fun k ↦ K ◁ curry H ≫ (β_ K _).hom ≫ k) h).trans ?_
  rw [SymmetricCategory.symmetry_assoc, ← uncurry_eq, uncurry_curry]

/-- The map of colimits given by `spaceColimitTransformation H` is the image of `H` under the
colimit functor. -/
private theorem transformationEdge_spaceColimitTransformation
    (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    transformationEdge (spaceColimitTransformation H) (simplicialRightConeVertex K) =
      curry H ≫ spaceColimitFunctor K := by
  let F : (ihom K).obj spaces.{u} ⟶ spaces.{u} := spaceColimitFunctor K
  let P : (Δ[0] : SSet.{u + 1}) ⟶ simplicialRightCone K := simplicialRightConePoint.app K
  have hF : uncurry (P ≫ evaluationCone K) = fst _ (Δ[0] : SSet.{u + 1}) ≫ F := by
    refine Eq.trans ?_ (uncurry_functionSpaceVertex F)
    refine congrArg uncurry ((Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans
      (congrArg SSet.yonedaEquiv.symm ?_))
    exact ((SSet.functionSpaceVertexEquiv _ _).apply_symm_apply _).symm
  let t : (Δ[1] : SSet.{u + 1}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hP : (SSet.const (simplicialRightConeVertex K) : (Δ[1] : SSet.{u + 1}) ⟶ _) = t ≫ P := by
    have h : P = SSet.const (simplicialRightConeVertex K) :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    rw [h, SSet.comp_const]
  calc transformationEdge (spaceColimitTransformation H) (simplicialRightConeVertex K)
      = lift (curry H) (t ≫ P) ≫ uncurry (evaluationCone K) := by
        rw [transformationEdge, spaceColimitTransformation, hP, ← Category.assoc, ← Category.assoc,
          lift_whiskerLeft, lift_braiding_hom, Category.id_comp]
    _ = lift (curry H) t ≫ uncurry (P ≫ evaluationCone K) := by
        rw [uncurry_natural_left, ← Category.assoc, lift_whiskerLeft]
    _ = curry H ≫ F := by rw [hF, lift_fst_assoc]

/-- Transformations of diagrams of spaces extend to transformations of colimit cones. -/
theorem exists_isColimitTransformation (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    ∃ Q, IsColimitTransformation H Q :=
  ⟨_, isColimitTransformation_spaceColimitTransformation H⟩

/-- Whether `H` induces an equivalence of colimits can be decided on one choice of the colimits and
of the induced map, for any transformation equivalent to `H`. -/
theorem IsColimitTransformation.inducesColimitEquivalence_iff_of_areHomotopic
    {H H' : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}} {Q'} (hQ' : IsColimitTransformation H' Q')
    (h : AreHomotopic H H') : InducesColimitEquivalence H ↔
      IsEquivalenceEdge (transformationEdge Q' (simplicialRightConeVertex K)) := by
  have key {Q} (hQ : IsColimitTransformation H Q) :=
    isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram
      (show AreHomotopic (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q)
        (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q') by rwa [hQ.base, hQ'.base])
      hQ.2 hQ.3 hQ'.2 hQ'.3
  obtain ⟨Q, hQ⟩ := exists_isColimitTransformation H
  exact ⟨fun hH ↦ (key hQ).1 (hH Q hQ), fun h' Q hQ ↦ (key hQ).2 h'⟩

/-- Whether `H` induces an equivalence of colimits can be decided on one choice of the colimits and
of the induced map. -/
theorem IsColimitTransformation.inducesColimitEquivalence_iff
    {H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}} {Q} (hQ : IsColimitTransformation H Q) :
    InducesColimitEquivalence H ↔
      IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex K)) :=
  hQ.inducesColimitEquivalence_iff_of_areHomotopic (AreHomotopic.refl H)

/-- The condition in terms of the colimit functor `Fun(K, spaces) ⟶ spaces`. -/
theorem inducesColimitEquivalence_iff_spaceColimitFunctor
    (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    InducesColimitEquivalence H ↔ IsEquivalenceEdge (curry H ≫ spaceColimitFunctor K) := by
  rw [← transformationEdge_spaceColimitTransformation]
  exact (isColimitTransformation_spaceColimitTransformation H).inducesColimitEquivalence_iff

end Spaces

/-- The nerve of a small category is a small index simplicial set for colimits of spaces. -/
theorem small_uliftFunctor_nerve (C : Type u) [SmallCategory C] :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) :=
  fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _))

attribute [local instance] small_uliftFunctor_nerve

/-! ### Strict models -/

section Strict

/-- The edge of a map of Kan complexes is an equivalence exactly when the map is a weak
equivalence. -/
private theorem isEquivalenceEdge_strictMap_iff {A B : KanCat.{u}} (f : A ⟶ B) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge) ↔
      HasSimplicialHomotopyInverse f.hom := by
  have := A.property
  have := B.property
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan,
    ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  exact isEquivalenceEdge_spacesEdgeOfHom_iff f

variable {C : Type u} [SmallCategory C]
  (K : C × ULift.{u} (Fin 2) ⥤ SSet.{u}) (hK : ∀ a, (K.obj a).KanComplex)

private theorem isColimitTransformation_strictKanArrowCone [CategoryTheory.IsFiltered C] :
    IsColimitTransformation (strictKanArrowDiagram K hK) (strictKanArrowCone K hK) :=
  ⟨strictKanArrowCone_base K hK, isColimitDiagram_ι₀_strictKanArrowCone K hK,
    isColimitDiagram_ι₁_strictKanArrowCone K hK⟩

/-- For a filtered index category, the map of colimits is computed by simplicial sets. -/
private theorem inducesColimitEquivalence_iff_strict [CategoryTheory.IsFiltered C]
    {H : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h : AreHomotopic H (strictKanArrowDiagram K hK)) :
    InducesColimitEquivalence H ↔
      HasSimplicialHomotopyInverse (colimMap (prodIntervalTransformation K)) := by
  refine ((isColimitTransformation_strictKanArrowCone K hK
    ).inducesColimitEquivalence_iff_of_areHomotopic h).trans ?_
  rw [transformationEdge, lift_apex_strictKanArrowCone]
  exact isEquivalenceEdge_strictMap_iff _

/-- The value of `strictKanArrowDiagram K` at a vertex. -/
private theorem strictKanArrowDiagram_vertex (a : C × ULift.{u} (Fin 2)) :
    (strictKanArrowDiagram K hK).app (op ⦋0⦌)
      ((nerveProdIntervalIso C).inv.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a))) =
        spaces.ofKan ⟨K.obj a, hK a⟩ := by
  refine Eq.trans ?_ (strictKanDiagramNerve_vertex K hK a)
  exact congrArg ((strictKanDiagramNerve K hK).app (op ⦋0⦌))
    ((nerveProdIntervalIso C).inv_hom_id_app_apply (op ⦋0⦌) _)

/-- The strict model is levelwise equivalent to the given diagram. -/
private theorem isEssentiallyCardinalSmallSpace_strictValue {τ : Cardinal.{q}}
    {H : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h : AreHomotopic H (strictKanArrowDiagram K hK))
    (hH : ∀ v, IsEssentiallyCardinalSmallSpace τ (H.app (op ⦋0⦌) v))
    (a : C × ULift.{u} (Fin 2)) : ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M τ ∧
      ∃ m : M ⟶ K.obj a, HasSimplicialHomotopyInverse m := by
  let v := (nerveProdIntervalIso C).inv.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a))
  obtain ⟨e⟩ := h.nonempty_iso_app v
  rw [strictKanArrowDiagram_vertex] at e
  exact isEssentiallyCardinalSmallSpace_iff_exists_kanModel.1 ((hH v).of_iso e.symm)

end Strict

/-! ### Natural transformations of diagrams of Kan complexes -/

section NaturalTransformation

variable {C D : Type u} [SmallCategory C] [SmallCategory D] {X Y : C ⥤ SSet.{u}} (f : X ⟶ Y)

/-- A natural transformation `X ⟶ Y`, as a functor on `C × [1]`. -/
private def strictArrowFunctor : C × ULift.{u} (Fin 2) ⥤ SSet.{u} :=
  CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj
    ((show Monotone (ULift.down : ULift.{u} (Fin 2) → Fin 2) from fun _ _ h ↦ h).functor ⋙
      ComposableArrows.mk₁ f)

private theorem strictArrowFunctor_kanComplex (hX : ∀ a, (X.obj a).KanComplex)
    (hY : ∀ a, (Y.obj a).KanComplex) :
    ∀ a, ((strictArrowFunctor f).obj a).KanComplex := by
  rintro ⟨a, ⟨i⟩⟩
  fin_cases i
  · exact hX a
  · exact hY a

/-- The transformation of diagrams of spaces given by a natural transformation `X ⟶ Y` of diagrams
of Kan complexes. -/
def strictKanTransformation (hX : ∀ a, (X.obj a).KanComplex) (hY : ∀ a, (Y.obj a).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  strictKanArrowDiagram (strictArrowFunctor f) (strictArrowFunctor_kanComplex f hX hY)

variable (hX : ∀ a, (X.obj a).KanComplex) (hY : ∀ a, (Y.obj a).KanComplex)

/-- The values of `strictKanTransformation f` are the values of `X` and `Y`. -/
theorem strictKanTransformation_vertex
    (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌) :
    (∃ a, (strictKanTransformation f hX hY).app (op ⦋0⦌) v = spaces.ofKan ⟨X.obj a, hX a⟩) ∨
      ∃ a, (strictKanTransformation f hX hY).app (op ⦋0⦌) v = spaces.ofKan ⟨Y.obj a, hY a⟩ := by
  obtain ⟨⟨w⟩, rfl⟩ := ((nerveProdIntervalIso C).app (op ⦋0⦌)).symm.toEquiv.surjective v
  obtain ⟨⟨a, ⟨i⟩⟩, rfl⟩ := nerveEquiv.symm.surjective w
  have h := strictKanArrowDiagram_vertex (strictArrowFunctor f)
    (strictArrowFunctor_kanComplex f hX hY) (a, ⟨i⟩)
  fin_cases i
  · exact .inl ⟨a, h⟩
  · exact .inr ⟨a, h⟩

/-- **Filtered colimits of spaces are computed by simplicial sets.** Let `f : X ⟶ Y` be a natural
transformation of diagrams of Kan complexes on `C`, and let `G : D ⥤ C` be a functor with `D`
filtered. The transformation of diagrams `N(D) ⟶ spaces` given by `f` induces an equivalence of
colimits if and only if the map of colimits of simplicial sets is a homotopy equivalence. -/
theorem inducesColimitEquivalence_strictKanTransformation_iff [CategoryTheory.IsFiltered D]
    (G : D ⥤ C) : InducesColimitEquivalence
      ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap G) ▷ Δ[1] ≫ strictKanTransformation f hX hY) ↔
        HasSimplicialHomotopyInverse (colimMap (Functor.whiskerLeft G f)) := by
  let K := (G.prod (𝟭 (ULift.{u} (Fin 2)))) ⋙ strictArrowFunctor f
  rw [strictKanTransformation, strictKanArrowDiagram_restrict,
    inducesColimitEquivalence_iff_strict K _ (AreHomotopic.refl _)]
  let α : prodIntervalIncl D 0 ⋙ K ≅ G ⋙ X := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦
    (Category.comp_id _).trans rfl
  let β : prodIntervalIncl D 1 ⋙ K ≅ G ⋙ Y := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun g ↦
    (Category.comp_id _).trans rfl
  have h : prodIntervalTransformation K ≫ β.hom = α.hom ≫ Functor.whiskerLeft G f := by
    ext1
    funext d
    change (f.app (G.obj d) ≫ Y.map (G.map (𝟙 d))) ≫ 𝟙 _ = 𝟙 _ ≫ f.app (G.obj d)
    rw [G.map_id, Y.map_id, Category.comp_id, Category.comp_id, Category.id_comp]
  have h' : colimMap (prodIntervalTransformation K) ≫ (HasColimit.isoOfNatIso β).hom =
      (HasColimit.isoOfNatIso α).hom ≫ colimMap (Functor.whiskerLeft G f) :=
    colimit.hom_ext fun d ↦ by
      have hd := congrArg (· ≫ colimit.ι (G ⋙ Y) d) (NatTrans.congr_app h d)
      simpa using hd
  have := kanComplex_colimit_of_filtered (G ⋙ X) fun _ ↦ hX _
  have := kanComplex_colimit_of_filtered (G ⋙ Y) fun _ ↦ hY _
  have := kanComplex_colimit_of_filtered (prodIntervalIncl D 0 ⋙ K)
    fun _ ↦ strictArrowFunctor_kanComplex f hX hY _
  have := kanComplex_colimit_of_filtered (prodIntervalIncl D 1 ⋙ K)
    fun _ ↦ strictArrowFunctor_kanComplex f hX hY _
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan, ← isIso_toKanHomotopyCategory_map_iff_of_kan]
  let e : Arrow.mk (colimMap (prodIntervalTransformation K)) ≅
      Arrow.mk (colimMap (Functor.whiskerLeft G f)) :=
    Arrow.isoMk (HasColimit.isoOfNatIso α) (HasColimit.isoOfNatIso β) h'.symm
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (toKanHomotopyCategory.mapArrow.mapIso e)

end NaturalTransformation

/-! ### The corrected lemma -/

section Main

variable {I : Type u} [PartialOrder I]

/-- The restriction of a transformation of diagrams on a poset `I` to a subset `U`. -/
@[expose] def restrictTransformation {C : SSet.{u + 1}} (U : Set I)
    (H : (SSet.uliftFunctor.{u + 1, u}).obj (nerve I) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve U) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ C :=
  (SSet.uliftFunctor.{u + 1, u}).map (nerveMap U.mono_coe.functor) ▷ Δ[1] ≫ H

/-- The corrected HTT Lemma 5.5.4.4 for diagrams of essentially `τ`-small spaces: if fewer than `τ`
transformations of diagrams on a `κ`-filtered poset induce equivalences of colimits, then so do
their restrictions to some `κ`-filtered subset with fewer than `τ` elements, which can be chosen to
contain a given subset with fewer than `τ` elements. -/
theorem exists_smallFilteredSubposet_inducesColimitEquivalence_of_essentiallySmall
    {Γ : Type w} {κ τ : Cardinal.{q}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I κ]
    (hκτ : κ < τ) (hSharp : HasSharpCardinalBound κ τ) (hτ : Cardinal.aleph0 < τ)
    (hΓ : HasCardinalLT Γ τ)
    (f : Γ → ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))
    (hf : ∀ γ v, IsEssentiallyCardinalSmallSpace τ ((f γ).app (op ⦋0⦌) v))
    (hColimit : ∀ γ, InducesColimitEquivalence (f γ))
    (seed : Set I) (hSeed : HasCardinalLT seed τ) :
    ∃ U : Set I, seed ⊆ U ∧ HasCardinalLT U τ ∧ IsCardinalFiltered U κ ∧
      ∀ γ, InducesColimitEquivalence (restrictTransformation U (f γ)) := by
  have : CategoryTheory.IsFiltered I := isFiltered_of_isCardinalFiltered I κ
  choose K hK h using fun γ ↦ exists_strictKanArrowDiagram_areHomotopic (f γ)
  obtain ⟨U, hSU, hU, hUκ, hUf⟩ :=
    SmallKanColimitEquivalences.exists_smallFilteredSubposet_colimitEquivalences hκτ hSharp hτ hΓ
      (fun γ ↦ prodIntervalIncl I 0 ⋙ K γ) (fun γ ↦ prodIntervalIncl I 1 ⋙ K γ)
      (fun γ ↦ prodIntervalTransformation (K γ)) (fun γ _ ↦ hK γ _) (fun γ _ ↦ hK γ _)
      (fun γ a ↦ isEssentiallyCardinalSmallSpace_strictValue (K γ) (hK γ) (h γ) (hf γ) (a, ⟨0⟩))
      (fun γ a ↦ isEssentiallyCardinalSmallSpace_strictValue (K γ) (hK γ) (h γ) (hf γ) (a, ⟨1⟩))
      (fun γ ↦ (inducesColimitEquivalence_iff_strict (K γ) (hK γ) (h γ)).1 (hColimit γ))
      seed hSeed
  refine ⟨U, hSU, hU, hUκ, fun γ ↦ ?_⟩
  have : CategoryTheory.IsFiltered U := isFiltered_of_isCardinalFiltered U κ
  have h' := (h γ).comp_left ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap U.mono_coe.functor) ▷
    (Δ[1] : SSet.{u + 1}))
  rw [strictKanArrowDiagram_restrict] at h'
  exact (inducesColimitEquivalence_iff_strict _ _ h').2 (hUf γ)

/-- **Corrected HTT Lemma 5.5.4.4.** Let `κ < τ` be regular cardinals with `τ` uncountable and
`a ^ b < τ` for all `a < τ` and `b < κ`. Let `f` be a family of fewer than `τ` transformations of
diagrams of `τ`-compact spaces on a `κ`-filtered poset `I` which induce equivalences of colimits.
Then every subset of `I` with fewer than `τ` elements lies in a `κ`-filtered subset `U` with fewer
than `τ` elements such that the restrictions of `f` to `U` induce equivalences of colimits. -/
theorem exists_smallFilteredSubposet_inducesColimitEquivalence
    {Γ : Type w} {κ τ : Cardinal.{q}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I κ]
    (hκτ : κ < τ) (hSharp : HasSharpCardinalBound κ τ) (hτ : Cardinal.aleph0 < τ)
    (hΓ : HasCardinalLT Γ τ)
    (f : Γ → ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))
    (hf : ∀ γ v, IsKappaCompactObject.{u + 1, q, u} τ ((f γ).app (op ⦋0⦌) v))
    (hColimit : ∀ γ, InducesColimitEquivalence (f γ))
    (seed : Set I) (hSeed : HasCardinalLT seed τ) :
    ∃ U : Set I, seed ⊆ U ∧ HasCardinalLT U τ ∧ IsCardinalFiltered U κ ∧
      ∀ γ, InducesColimitEquivalence (restrictTransformation U (f γ)) :=
  exists_smallFilteredSubposet_inducesColimitEquivalence_of_essentiallySmall hκτ hSharp hτ hΓ f
    (fun γ v ↦ (hf γ v).isEssentiallyCardinalSmallSpace Fact.out hτ) hColimit seed hSeed

/-- The colimit functor `Fun(K, 𝒮^τ) ⟶ 𝒮` on diagrams of `τ`-compact spaces. -/
@[expose] def compactSpaceColimitFunctor (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
    (τ : Cardinal.{q}) :
    functorSimplicialSet K (kappaCompactObjects.{u + 1, q, u} spaces.{u} τ : SSet.{u + 1}) ⟶
      spaces.{u} :=
  (ihom K).map (kappaCompactObjects.{u + 1, q, u} spaces.{u} τ).ι ≫ spaceColimitFunctor K

/-- The image of `f : X ⟶ Y` under the colimit functor is an equivalence exactly when the
transformation of diagrams `f` induces an equivalence of colimits. -/
theorem isIso_homMk_compactSpaceColimitFunctor_iff {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    {τ : Cardinal.{q}} {X Y : (functorSimplicialSet K
      (kappaCompactObjects.{u + 1, q, u} spaces.{u} τ : SSet.{u + 1})) _⦋0⦌} (f : Edge X Y) :
    IsIso (homMk (f.map (compactSpaceColimitFunctor K τ))) ↔ InducesColimitEquivalence
      (uncurry (SSet.yonedaEquiv.symm f.edge) ≫ (kappaCompactObjects spaces.{u} τ).ι) := by
  rw [inducesColimitEquivalence_iff_spaceColimitFunctor, curry_natural_right, curry_uncurry]
  have h : (SSet.yonedaEquiv.symm f.edge ≫ (ihom K).map (kappaCompactObjects spaces.{u} τ).ι) ≫
      spaceColimitFunctor K =
        SSet.yonedaEquiv.symm (f.map (compactSpaceColimitFunctor K τ)).edge := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact Category.assoc _ _ _
  refine Iff.trans ?_ (Eq.to_iff (congrArg IsEquivalenceEdge h)).symm
  exact ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm,
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _)⟩

/-- Restriction of diagrams of `τ`-compact spaces, as transformations. -/
private theorem uncurry_restriction {K L C : SSet.{u + 1}} (A : C.Subcomplex) (k : L ⟶ K)
    {X Y : ((ihom K).obj (A : SSet.{u + 1})) _⦋0⦌} (f : Edge X Y) :
    uncurry (SSet.yonedaEquiv.symm (f.map ((pre k).app (A : SSet.{u + 1}))).edge) ≫ A.ι =
      k ▷ Δ[1] ≫ uncurry (SSet.yonedaEquiv.symm f.edge) ≫ A.ι := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_pre,
    uncurry_eq, Category.assoc, Category.assoc, whisker_exchange_assoc, Category.assoc]

/-- **Corrected HTT Lemma 5.5.4.4**, for morphisms of `Fun(N(I), 𝒮^τ)`: if the colimit functor
sends fewer than `τ` morphisms `f γ` to equivalences, then every subset of `I` with fewer than `τ`
elements lies in a `κ`-filtered subset `U` with fewer than `τ` elements such that the colimit
functor on `Fun(N(U), 𝒮^τ)` sends the restrictions of `f γ` to equivalences. -/
theorem exists_smallFilteredSubposet_isIso_compactSpaceColimitFunctor
    {Γ : Type w} {κ τ : Cardinal.{q}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I κ]
    (hκτ : κ < τ) (hSharp : HasSharpCardinalBound κ τ) (hτ : Cardinal.aleph0 < τ)
    (hΓ : HasCardinalLT Γ τ)
    {X Y : Γ → (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve I))
      (kappaCompactObjects.{u + 1, q, u} spaces.{u} τ : SSet.{u + 1})) _⦋0⦌}
    (f : ∀ γ, Edge (X γ) (Y γ))
    (hColimit : ∀ γ, IsIso (homMk ((f γ).map (compactSpaceColimitFunctor _ τ))))
    (seed : Set I) (hSeed : HasCardinalLT seed τ) :
    ∃ U : Set I, seed ⊆ U ∧ HasCardinalLT U τ ∧ IsCardinalFiltered U κ ∧
      ∀ γ, IsIso (homMk (((f γ).map ((pre ((SSet.uliftFunctor.{u + 1, u}).map
        (nerveMap U.mono_coe.functor))).app _)).map (compactSpaceColimitFunctor _ τ))) := by
  have key := exists_smallFilteredSubposet_inducesColimitEquivalence hκτ hSharp hτ hΓ
    (fun γ ↦ uncurry (SSet.yonedaEquiv.symm (f γ).edge) ≫ (kappaCompactObjects spaces.{u} τ).ι)
    (fun γ v ↦ (mem_kappaCompactObjects_obj_zero _).1 (Subtype.property _))
    (fun γ ↦ (isIso_homMk_compactSpaceColimitFunctor_iff (f γ)).1 (hColimit γ)) seed hSeed
  obtain ⟨U, hSU, hU, hUκ, hUf⟩ := key
  refine ⟨U, hSU, hU, hUκ, fun γ ↦ (isIso_homMk_compactSpaceColimitFunctor_iff _).2 ?_⟩
  exact (congrArg InducesColimitEquivalence (uncurry_restriction (kappaCompactObjects spaces.{u} τ)
    ((SSet.uliftFunctor.{u + 1, u}).map (nerveMap U.mono_coe.functor)) (f γ))).mpr (hUf γ)

end Main

end

end HigherToposTheory
