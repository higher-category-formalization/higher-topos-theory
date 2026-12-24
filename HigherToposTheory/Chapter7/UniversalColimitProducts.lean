module

public import HigherToposTheory.Chapter5.SiftedColimitProducts
public import HigherToposTheory.Chapter5.SiftedSimplicialSets
public import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import all HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter6.SpacesUniversalColimits
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter7.InfinityToposSiftedColimits
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Products preserve universal colimits in each variable

[HTT Remark 5.5.8.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=526), April 2017, printed
p. 508: the hypotheses of Lemma 5.5.8.11 hold for the ∞-category of spaces and for every ∞-topos.

* `HasUniversalColimitsOfShape.binaryProductPreservesColimitsSeparately`: let `X` be an ∞-category
  with pullbacks, a final object and universal colimits of shape `K`. Then products in `X` preserve
  colimits of shape `K` separately in each variable.
* `spaces_binaryProductPreservesColimitsSeparately` and
  `IsInfinityTopos.binaryProductPreservesColimitsSeparately`: this applies to small colimits in the
  ∞-category of spaces and in an ∞-topos.
* `spaces_exists_colimitFunctor_preservesFiniteProducts_of_sifted` and
  `IsInfinityTopos.exists_colimitFunctor_preservesFiniteProducts_of_sifted`: Lemma 5.5.8.11 for
  these ∞-categories.

The product with `y` is the composite `X ≃ X_{/z} ⟶ X_{/y} ⟶ X`. Here `z` is final, the second
functor is the pullback along a morphism `y ⟶ z`, and the last one is the projection. The pullback
functor preserves colimits because they are universal, and the projection preserves them by HTT
Proposition 1.2.13.8. A pullback square over a final object is a product, so this composite is the
functor given by the product cones.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

section ProductFamily

/-- The map of shapes behind `productSpanOfSquare`, after a relabelling `e` of the two points. -/
private def spanShape (e : binaryProductShape.{u} ≅ binaryProductShape.{u}) :
    simplicialJoin (Δ[0] : SSet.{u}) binaryProductShape.{u} ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ productSpanOfSquare (𝟙 _)

private theorem spanShape_apex (e : binaryProductShape.{u} ≅ binaryProductShape.{u}) :
    (spanShape e).app (op ⦋0⦌) (simplicialLeftConeVertex binaryProductShape) =
      squareShapeVertex 0 0 := by
  have h : simplicialJoinInl (Δ[0] : SSet.{u}) binaryProductShape ≫ spanShape e =
      SSet.const (squareShapeVertex 0 0) := by
    rw [spanShape, productSpanOfSquare, Category.comp_id, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp]
    exact horn22LeftConeIsoSquare_inl
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h'

private theorem spanShape_foot (e : binaryProductShape.{u} ≅ binaryProductShape.{u}) (i j : Bool)
    (he : (if i then coprod.inr else coprod.inl) ≫ e.hom =
      if j then coprod.inr else coprod.inl) :
    (spanShape e).app (op ⦋0⦌) (binaryProductFoot i) =
      if j then squareShapeVertex 0 1 else squareShapeVertex 1 0 := by
  have h : ((if i then coprod.inr else coprod.inl) ≫
      simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape) ≫ spanShape e =
      SSet.const (if j then squareShapeVertex 0 1 else squareShapeVertex 1 0) := by
    rw [spanShape, productSpanOfSquare, Category.comp_id, Category.assoc,
      ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.assoc, ← Category.assoc _ e.hom, he,
      ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality, Category.assoc]
    have hs : simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3)) ≫
        horn22LeftConeIsoSquare.hom =
          productSquareCospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      rw [horn22LeftConeIsoSquare_hom_eq, ← Category.assoc]
      rfl
    rw [hs, ← Category.assoc, twoDiscreteToHorn22]
    cases j
    · simp only [Bool.false_eq_true, ite_false, coprod.inl_desc, Category.assoc]
      rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
      apply SSet.yonedaEquiv.injective
      apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext
      intro k
      fin_cases k
      rfl
    · simp only [ite_true, coprod.inr_desc, Category.assoc]
      rw [← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
      apply SSet.yonedaEquiv.injective
      apply prodStdSimplex.objEquiv.injective
      apply DFunLike.ext
      intro k
      fin_cases k
      rfl
  have h' := congrArg SSet.yonedaEquiv h
  rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h'

variable {X V : SSet.{u}}

/-- A family of squares, given as a family of edges of the arrow ∞-category, restricts to a family
of cones on two points. -/
private def spanFamily (e : binaryProductShape.{u} ≅ binaryProductShape.{u})
    (S : V ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    V ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X :=
  curry (lift (fst _ V ≫ spanShape e ≫ fst _ _)
    (lift (snd _ V) (fst _ V ≫ spanShape e ≫ snd _ _)) ≫ uncurry S)

private theorem spanFamily_eval (e : binaryProductShape.{u} ≅ binaryProductShape.{u})
    (S : V ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (a : (simplicialLeftCone binaryProductShape.{u}) _⦋0⦌) (i j : Fin 2)
    (ha : (spanShape e).app (op ⦋0⦌) a = squareShapeVertex i j) :
    spanFamily e S ≫ evalAtVertex a X =
      IntervalCorrespondence.intervalFace V j ≫ S ≫ arrowEndpoint X i := by
  change _ = _ ≫ S ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) X
  rw [← Category.assoc, comp_evalAtVertex, comp_evalAtVertex, spanFamily, uncurry_curry,
    uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  refine (congrArg (· ≫ uncurry S) ?_).trans (Category.assoc _ _ _)
  have h (p : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u})) :
      (SSet.const a : V ⟶ _) ≫ spanShape e ≫ p =
        SSet.const (p.app (op ⦋0⦌) (squareShapeVertex i j)) := by
    rw [SSet.const_comp, ← ha]
    rfl
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, lift_fst_assoc, whiskerLeft_fst]
    exact h _
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, lift_snd, lift_snd_assoc, whiskerLeft_snd,
        Category.id_comp]
    · simp only [Category.assoc, lift_snd, lift_snd_assoc, lift_fst_assoc, whiskerLeft_snd,
        Category.id_comp]
      exact h _

private theorem spanFamily_vertex (e : binaryProductShape.{u} ≅ binaryProductShape.{u})
    (S : V ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (v : V _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ X ((spanFamily e S).app (op ⦋0⦌) v) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫
        productSpanOfSquare (uncurry (IntervalCorrespondence.intervalEdge v ≫ S)) := by
  have h₁ : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫
      productSpanOfSquare (uncurry (IntervalCorrespondence.intervalEdge v ≫ S)) =
        spanShape e ≫ uncurry (IntervalCorrespondence.intervalEdge v ≫ S) := by
    rw [spanShape, Category.assoc, ← productSpanOfSquare_comp, Category.id_comp]
  rw [h₁, ← swapDiagrams_evaluation, swapDiagrams, comp_evalAtVertex, uncurry_curry, spanFamily,
    uncurry_curry, uncurry_natural_left, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine (congrArg (· ≫ uncurry S) ?_).trans (Category.assoc _ _ _)
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

end ProductFamily

variable {K X : SSet.{u}}

private theorem exists_isInfinityColimit_of_cones (hcol : ∀ d : K ⟶ X,
    ∃ c : simplicialRightCone K ⟶ X, simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (d : K ⟶ X) : ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := hcol d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

variable [X.Quasicategory]

/-- The constant endofunctor at the source of `f`. -/
private abbrev edgeEndpointConst (f : (Δ[1] : SSet.{u}) ⟶ X) : X ⟶ X :=
  SSet.const (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

/-- **Products preserve universal colimits.** Let `f : y ⟶ z` be a morphism to a final object. Let
`F` be a family of binary product cones on `X` with one foot the identity and the other foot
constant at `y`. Then the product functor `x ↦ x × y`, given by the cone points of `F`, preserves
universal colimits. It is the composite of an inverse of `X_{/z} ⟶ X`, the pullback functor along
`f`, and the projection `X_{/y} ⟶ X`. -/
private theorem isColimitDiagram_comp_productApex_of_edge (hU : HasUniversalColimitsOfShape K X)
    (hcol : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hz : IsFinal X (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (F : X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X) (i : Bool)
    (hi : F ≫ evalAtVertex (binaryProductFoot i) X = 𝟙 X)
    (hy : F ≫ evalAtVertex (binaryProductFoot (!i)) X = edgeEndpointConst f)
    (hF : ∀ x : X _⦋0⦌,
      IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (F.app (op ⦋0⦌) x)))
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c) :
    IsColimitDiagram (c ≫ F ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hz)
  let σ : X ⟶ fixedTargetArrowFiber (edgeEndpointPoint f 1) :=
    s ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint f 1)
  have hσ : σ ≫ fixedTargetSource (edgeEndpointPoint f 1) = 𝟙 X := by
    rw [Category.assoc, overcategoryToFixedTargetArrowFiber_source, hs]
  obtain ⟨g, G, hG⟩ := exists_arrowPullbackFunctor hU.1 f
  let G' : fixedTargetArrowFiber (edgeEndpointPoint f 1) ⊗ (Δ[1] : SSet.{u}) ⟶
    pullback (arrowEndpoint X 1) f := G.hom
  have hG'₁ : IntervalCorrespondence.intervalFace _ 1 ≫ G' ≫ pullback.fst _ _ =
      pullback.fst _ _ := by
    rw [← Category.assoc]
    refine (congrArg (· ≫ pullback.fst (arrowEndpoint X 1) f) G.atTarget).trans ?_
    dsimp only [arrowPullbackCorrespondence, IntervalCorrespondence.ofEdge,
      IntervalCorrespondence.targetInclusion]
    rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc]
  have hG'₀ : IntervalCorrespondence.intervalFace _ 0 ≫ G' ≫ pullback.fst _ _ =
      g ≫ pullback.fst _ _ := by
    rw [← Category.assoc]
    refine (congrArg (· ≫ pullback.fst (arrowEndpoint X 1) f) G.atSource).trans ?_
    dsimp only [arrowPullbackCorrespondence, IntervalCorrespondence.ofEdge,
      IntervalCorrespondence.sourceInclusion]
    rw [Category.assoc, Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc]
  let H : X ⊗ (Δ[1] : SSet.{u}) ⟶ pullback (arrowEndpoint X 1) f := (σ ▷ Δ[1]) ≫ G'
  let S : X ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj X := H ≫ pullback.fst _ _
  have hH : H ≫ pullback.snd (arrowEndpoint X 1) f = snd X Δ[1] := by
    dsimp only [H]
    rw [Category.assoc]
    exact (congrArg ((σ ▷ Δ[1]) ≫ ·) G.over).trans (whiskerRight_snd _ _)
  have hS : S ≫ arrowEndpoint X 1 = snd X Δ[1] ≫ f := by
    dsimp only [S]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hH]
  have hface (j : Fin 2) : IntervalCorrespondence.intervalFace X j ≫ (σ ▷ (Δ[1] : SSet.{u})) =
      σ ≫ IntervalCorrespondence.intervalFace _ j := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have hS₁ : IntervalCorrespondence.intervalFace X 1 ≫ S = σ ≫ pullback.fst _ _ := by
    dsimp only [S, H]
    rw [Category.assoc, ← Category.assoc, hface, Category.assoc, hG'₁]
  have hS₀ : IntervalCorrespondence.intervalFace X 0 ≫ S = (σ ≫ g) ≫ pullback.fst _ _ := by
    dsimp only [S, H]
    rw [Category.assoc, ← Category.assoc, hface, Category.assoc, hG'₀]
    exact (Category.assoc σ g _).symm
  -- Relabel the two points so that the foot `i` is the identity.
  obtain ⟨e, he⟩ : ∃ e : binaryProductShape.{u} ≅ binaryProductShape.{u}, ∀ j : Bool,
      (if j then coprod.inr else coprod.inl) ≫ e.hom =
        if j == i then coprod.inr else coprod.inl := by
    cases i
    · exact ⟨coprod.braiding _ _, fun j ↦ by cases j <;> simp⟩
    · exact ⟨Iso.refl _, fun j ↦ by cases j <;> simp⟩
  let F' := spanFamily e S
  have hF'i : F' ≫ evalAtVertex (binaryProductFoot i) X = 𝟙 X := by
    rw [spanFamily_eval e S _ 0 1 (by rw [spanShape_foot e i true (by simpa using he i)]; rfl),
      ← Category.assoc, hS₁, Category.assoc]
    exact hσ
  have hF'y : F' ≫ evalAtVertex (binaryProductFoot (!i)) X = edgeEndpointConst f := by
    have h := spanShape_foot e (!i) false (by simpa using he (!i))
    rw [spanFamily_eval e S _ 1 0 (by rw [h]; rfl),
      ← Category.assoc, hS₀, Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hF' (x : X _⦋0⦌) :
      IsLimitDiagram (functorSimplicialSetVertexEquiv _ X (F'.app (op ⦋0⦌) x)) := by
    refine (congrArg IsLimitDiagram (spanFamily_vertex e S x)).mpr ?_
    rw [← isLimitDiagram_precomp_iso_iff,
      ← isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal,
      ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    · have hE : IntervalCorrespondence.intervalEdge x ≫ (σ ▷ (Δ[1] : SSet.{u})) =
          IntervalCorrespondence.intervalEdge (σ.app (op ⦋0⦌) x) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
      have h := (IsCartesianFibration.isCartesianEdge_iff_of_isPullback hU.1
        (IsPullback.of_hasPullback (arrowEndpoint X 1) f) _).1 (hG (σ.app (op ⦋0⦌) x))
      rw [← hE] at h
      dsimp only [S, H]
      simpa only [Category.assoc] using h
    · have h : (IntervalCorrespondence.intervalEdge x ≫ S) ≫
          evalAtVertex (stdSimplex.obj₀Equiv.symm 1) X = f := by
        rw [Category.assoc]
        refine (congrArg (IntervalCorrespondence.intervalEdge x ≫ ·) hS).trans ?_
        rw [← Category.assoc, lift_snd, Category.id_comp]
      rw [comp_evalAtVertex] at h
      have h' := congrArg (fun m : (Δ[1] : SSet.{u}) ⟶ X ↦
        m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) h
      exact (congrArg (IsFinal X) h').mpr hz
  have hapex : F' ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X =
      (σ ≫ g) ≫ fixedTargetSource (edgeEndpointPoint f 0) := by
    rw [spanFamily_eval e S _ 0 0 (spanShape_apex e), ← Category.assoc, hS₀, Category.assoc]
  have hcF' : IsColimitDiagram
      (c ≫ F' ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X) := by
    have h₁ : IsColimitDiagram (c ≫ σ) :=
      isColimitDiagram_of_isColimitDiagram_comp_fixedTargetSource _ _ (by
        rwa [Category.assoc, hσ, Category.comp_id])
    have h₂ := (isColimitDiagram_iff_isColimitDiagram_comp_fixedTargetSource _ _ hcol).1
      (hU.2 f g ⟨G, hG⟩ _ h₁)
    rw [hapex]
    simpa only [Category.assoc] using h₂
  refine (isColimitDiagram_comp_iff_of_areHomotopic
    (areHomotopic_binaryProductApex hF hF' fun j ↦ ?_) c).2 hcF'
  obtain rfl | rfl : j = i ∨ j = !i := by cases i <;> cases j <;> simp
  · exact hi.trans hF'i.symm
  · exact hy.trans hF'y.symm

/-- **Products preserve universal colimits separately in each variable.** Let `X` be an ∞-category
with a final object, pullbacks and colimits of shape `K`. If the colimits of shape `K` are universal
in `X`, then `x ↦ x × y` and `y ↦ x × y` preserve them, for each choice `b` of binary products.
Here `K` is any simplicial set. -/
theorem HasUniversalColimitsOfShape.binaryProductPreservesColimitsSeparately
    (hU : HasUniversalColimitsOfShape K X)
    (hcol : ∀ d : K ⟶ X, ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c)
    (hfin : ∃ z, IsFinal X z)
    {b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}
    (hb : IsBinaryProductFamily b) : BinaryProductPreservesColimitsSeparately K b := by
  obtain ⟨z, hz⟩ := hfin
  have key (y : (Δ[0] : SSet.{u}) ⟶ X) (i : Bool) (ι : X ⟶ X ⊗ X)
      (h₁ : ι ≫ (if i then snd X X else fst X X) = 𝟙 X)
      (h₂ : ι ≫ (if i then fst X X else snd X X) = stdSimplex.isTerminalObj₀.from X ≫ y)
      (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c) :
      IsColimitDiagram
        (c ≫ ι ≫ b ≫ evalAtVertex (simplicialLeftConeVertex binaryProductShape) X) := by
    obtain ⟨f', hf₀, hf₁⟩ := hz.exists_hom (SSet.yonedaEquiv y)
    obtain ⟨f, rfl⟩ := SSet.yonedaEquiv.surjective f'
    rw [edge_δ_one] at hf₀
    rw [edge_δ_zero] at hf₁
    have hy : (edgeEndpointConst f : X ⟶ X) = stdSimplex.isTerminalObj₀.from X ≫ y := by
      rw [edgeEndpointConst, show f.app _ _ = SSet.yonedaEquiv y from hf₀,
        ← SSet.comp_const (stdSimplex.isTerminalObj₀.from X)]
      congr 1
      exact SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
    refine isColimitDiagram_comp_productApex_of_edge hU
      (exists_isInfinityColimit_of_cones hcol) f ((congrArg (IsFinal X) hf₁).mpr hz) (ι ≫ b) i ?_ ?_
      (fun x ↦ ?_) c hc
    · rw [Category.assoc, ← h₁]
      cases i
      exacts [congrArg (ι ≫ ·) hb.fst_eq, congrArg (ι ≫ ·) hb.snd_eq]
    · rw [Category.assoc, hy, ← h₂]
      cases i
      exacts [congrArg (ι ≫ ·) hb.snd_eq, congrArg (ι ≫ ·) hb.fst_eq]
    · exact hb.isLimit _
  exact ⟨fun y ↦ key y false _ (lift_fst _ _) (lift_snd _ _),
    fun x ↦ key x true _ (lift_snd _ _) (lift_fst _ _)⟩

section Spaces

/-- **HTT Remark 5.5.8.12, for spaces.** In the ∞-category of spaces, products preserve small
colimits separately in each variable, for each choice `b` of binary products. The colimits need not
be sifted. -/
theorem spaces_binaryProductPreservesColimitsSeparately {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K]
    {b : spaces.{u} ⊗ spaces.{u} ⟶
      (ihom (simplicialLeftCone binaryProductShape)).obj spaces.{u}}
    (hb : IsBinaryProductFamily b) : BinaryProductPreservesColimitsSeparately K b :=
  (spaces_hasSmallUniversalColimits_original K).binaryProductPreservesColimitsSeparately
    exists_colimitDiagram_spaces exists_isFinal_spaces hb

private theorem finite_emptyShape : (⊥_ SSet.{u}).Finite :=
  SSet.finite_of_iso (initialIsoIsInitial
    (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u})))).symm

private theorem exists_isLimitDiagram_spaces_of_finite {K : SSet.{u + 1}} [K.Finite]
    (d : K ⟶ spaces.{u}) : ∃ c : simplicialLeftCone K ⟶ spaces.{u},
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c := by
  have : FunctorToTypes.Small.{u} K := fun _ ↦ inferInstance
  obtain ⟨c, hc, -, hlim⟩ := exists_limitDiagram_spaces d
  exact ⟨c, hc, hlim⟩

/-- The ∞-category of spaces has binary products. -/
theorem exists_isLimitDiagram_binaryProduct_spaces (d : binaryProductShape.{u + 1} ⟶ spaces.{u}) :
    ∃ c : simplicialLeftCone binaryProductShape ⟶ spaces.{u},
      simplicialLeftConeDiagram.app binaryProductShape ≫ c = d ∧ IsLimitDiagram c :=
  exists_isLimitDiagram_spaces_of_finite (K := twoDiscrete) d

/-- **HTT Lemma 5.5.8.11 for spaces.** All hypotheses of that lemma hold for the ∞-category of
spaces and a sifted, degreewise `u`-small simplicial set `K`. So there is a colimit functor
`Fun(K, 𝒮) ⟶ 𝒮` which preserves final objects and binary products. -/
theorem spaces_exists_colimitFunctor_preservesFiniteProducts_of_sifted {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (hK : HigherToposTheory.IsSifted K) :
    ∃ s : functorSimplicialSet K spaces.{u} ⟶ (colimitDiagrams K spaces.{u} : SSet.{u + 1}),
      s ≫ colimitDiagramRestriction K spaces.{u} = 𝟙 _ ∧
      (∀ p : simplicialLeftCone (⊥_ SSet.{u + 1}) ⟶ (ihom K).obj spaces.{u},
        IsLimitDiagram p → IsLimitDiagram (p ≫ colimitFunctorFromSection s)) ∧
      (∀ p : simplicialLeftCone binaryProductShape ⟶ (ihom K).obj spaces.{u},
        IsLimitDiagram p → IsLimitDiagram (p ≫ colimitFunctorFromSection s)) := by
  have := finite_emptyShape.{u + 1}
  obtain ⟨t, -, ht⟩ := exists_isLimitDiagram_spaces_of_finite (initial.to spaces.{u})
  exact exists_colimitFunctor_preservesFiniteProducts_of_sifted hK.nonempty hK.isCofinal_diag
    exists_colimitDiagram_spaces ⟨t, ht⟩ exists_isLimitDiagram_binaryProduct_spaces
    (spaces_binaryProductPreservesColimitsSeparately (isBinaryProductFamily_binaryProductFamily _))

end Spaces

section InfinityTopos

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
include hX

/-- **HTT Remark 5.5.8.12, for an ∞-topos.** In an ∞-topos `X`, products preserve small colimits
separately in each variable, for each choice `b` of binary products. The colimits need not be
sifted. -/
theorem IsInfinityTopos.binaryProductPreservesColimitsSeparately {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K]
    {b : X ⊗ X ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj X}
    (hb : IsBinaryProductFamily b) : BinaryProductPreservesColimitsSeparately K b := by
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨T, L, R, hAdj, hR, hL⟩ := hX.exists_localization
  have : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hU : HasUniversalColimitsOfShape K X :=
    hAdj.hasUniversalColimitsOfShape_of_leftExact hR hL
      (exists_isInfinityColimit_of_cones fun d ↦ exists_colimitDiagram_functorSimplicialSet d
        fun _ ↦ exists_colimitDiagram_spaces _)
      (functorSpaces_hasSmallUniversalColimits T K)
  exact hU.binaryProductPreservesColimitsSeparately
    (exists_colimitDiagram_of_localization hAdj hR) hX.connectivityAmbient.exists_isFinal hb

/-- An ∞-topos has binary products. -/
theorem IsInfinityTopos.exists_isLimitDiagram_binaryProduct (d : binaryProductShape.{u + 1} ⟶ X) :
    ∃ c : simplicialLeftCone binaryProductShape ⟶ X,
      simplicialLeftConeDiagram.app binaryProductShape ≫ c = d ∧ IsLimitDiagram c :=
  hX.connectivityAmbient.exists_isLimitDiagram twoDiscrete d

/-- **HTT Lemma 5.5.8.11 for an ∞-topos.** All hypotheses of that lemma hold for an ∞-topos `X` and
a sifted, degreewise `u`-small simplicial set `K`. So there is a colimit functor `Fun(K, X) ⟶ X`
which preserves final objects and binary products. -/
theorem IsInfinityTopos.exists_colimitFunctor_preservesFiniteProducts_of_sifted {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (hK : HigherToposTheory.IsSifted K) :
    ∃ s : functorSimplicialSet K X ⟶ (colimitDiagrams K X : SSet.{u + 1}),
      s ≫ colimitDiagramRestriction K X = 𝟙 _ ∧
      (∀ p : simplicialLeftCone (⊥_ SSet.{u + 1}) ⟶ (ihom K).obj X,
        IsLimitDiagram p → IsLimitDiagram (p ≫ colimitFunctorFromSection s)) ∧
      (∀ p : simplicialLeftCone binaryProductShape ⟶ (ihom K).obj X,
        IsLimitDiagram p → IsLimitDiagram (p ≫ colimitFunctorFromSection s)) := by
  have := hX.connectivityAmbient.quasicategory
  obtain ⟨T, L, R, hAdj, hR, -⟩ := hX.exists_localization
  have := finite_emptyShape.{u + 1}
  obtain ⟨t, -, ht⟩ := hX.connectivityAmbient.exists_isLimitDiagram _ (initial.to X)
  exact HigherToposTheory.exists_colimitFunctor_preservesFiniteProducts_of_sifted hK.nonempty
    hK.isCofinal_diag (exists_colimitDiagram_of_localization hAdj hR) ⟨t, ht⟩
    hX.exists_isLimitDiagram_binaryProduct
    (hX.binaryProductPreservesColimitsSeparately (isBinaryProductFamily_binaryProductFamily _))

end InfinityTopos

end

end HigherToposTheory
