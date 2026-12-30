module

public import HigherToposTheory.Chapter6.RealizationPrismDegree
public import Examples.RealizationPrismWeighted
public import HigherToposTheory.Chapter6.SplitAugmentedSimplicialColimits
public import HigherToposTheory.Chapter1.DiscreteSpaces
import all Examples.RealizationArrowVertex
import all HigherToposTheory.Chapter5.TruncatedMorphisms

/-!
# Moving and degree-bounded realization arrows in spaces

Two moving fixtures exercise the full spaces statement of
[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697):

1. `swapAugmented`: the augmented walking-isomorphism transposition moves both
   vertices of `coherentIso`, transfers degreewise to `strictArrow`, and has
   `n`-connective augmentation for every `n : ℕ`.
2. `movingBoundedArrow n`: for each `n : ℕ`, a split augmented discrete-spaces
   arrow over a collapsed `(n + 2)`-simplex produces a genuinely non-constant
   augmented simplicial arrow in `Fun(Δ¹, spaces)` that realizes both endpoints,
   flips the two discrete components at the augmentation, is an equivalence in
   every degree `k ≤ n`, **fails** to be an equivalence in degree `n + 1`, and
   has `n`-connective augmentation.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RealizationConnectivity
open HigherToposTheory.RealizationConnectivity.PrismSupply
open scoped Simplicial

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

section SwapAugmented

attribute [local instance] coherentIso_kanComplex

/-- The moving walking-isomorphism transposition as an augmented simplicial
object in `Fun(Δ¹, spaces)`. -/
def swapAugmented :
    AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}) :=
  (augmentedSimplicialObjectConeEquiv _).symm swapConeArrow.{u}

theorem swapAugmented_realizes (i : Fin 2) :
    IsGeometricRealization
      (AugmentedSimplicialObjectIn.forget (swapAugmented.{u} ≫ arrowEndpoint spaces.{u} i))
      (swapAugmented.{u} ≫ arrowEndpoint spaces.{u} i) := by
  refine ⟨rfl, ?_⟩
  have h :=
    (augmentedSimplicialObjectConeEquiv ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u})).apply_symm_apply
      swapConeArrow.{u}
  rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc,
    ← augmentedSimplicialObjectConeEquiv_apply, swapAugmented, h]
  exact swapConeArrow_colimit i

private theorem swapAugmented_forget :
    swapAugmented.{u}.forget =
      simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op ≫ swapConeArrow.{u} := by
  rw [← augmentedSimplicialObjectConeEquiv_inl, swapAugmented]
  exact congrArg (simplicialJoinInl _ _ ≫ ·)
    ((augmentedSimplicialObjectConeEquiv _).apply_symm_apply swapConeArrow.{u})

private theorem swapConeArrow_at
    (q : (Δ[0] : SSet.{u+1}) ⟶ simplicialRightCone (simplexCategoryNerve.{u+1}).op) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv (q ≫ swapConeArrow.{u})) =
      SSet.yonedaEquiv.symm (spacesEdge swap.{u}).edge := by
  rw [← yonedaEquiv_symm_arrowVertexEdge]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (q ≫ swapConeArrow.{u}))))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, swapConeArrow, uncurry_natural_left,
    uncurry_curry]
  have h₁ : lift (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      (Δ[1] ◁ q) ≫ (β_ _ _).hom =
      lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ q) (𝟙 Δ[1]) := by
    rw [← Category.assoc]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hq : lift (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      (Δ[1] ◁ q) ≫ (β_ _ _).hom ≫ snd _ _ = 𝟙 _ := by
    simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using
      congrArg (· ≫ snd _ _) h₁
  simpa only [Category.assoc, Category.id_comp] using
    congrArg (· ≫ SSet.yonedaEquiv.symm (spacesEdge swap.{u}).edge) hq

theorem swapAugmented_degree (k : ℕ) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv (swapAugmented.{u}.forget.degree k)) =
      SSet.yonedaEquiv.symm (spacesEdge swap.{u}).edge := by
  let v : (simplexCategoryNerve.{u+1}).op _⦋0⦌ :=
    SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))
  have hv : (simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op ≫
      swapConeArrow.{u}).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (((SSet.const v : (Δ[0] : SSet.{u+1}) ⟶ _) ≫
        simplicialRightConeDiagram.app (simplexCategoryNerve.{u+1}).op) ≫ swapConeArrow.{u}) := by
    rw [Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [SimplicialObjectIn.yonedaEquiv_degree, swapAugmented_forget]
  exact (congrArg (functionSpaceVertexEquiv _ _).symm hv).trans (swapConeArrow_at _)

theorem swapAugmented_equivalence (k : ℕ) :
    IsEquivalenceEdge ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv (swapAugmented.{u}.forget.degree k))) := by
  rw [swapAugmented_degree]
  let : IsIso swap.{u} := ⟨swap, swap_involutive, swap_involutive⟩
  exact isEquivalenceEdge_yonedaEquiv_symm _
    (isIso_homMk_spacesEdge swap.{u} (simplicialGeometricWeakEquivalences.of_isIso _))

/-- The augmented swap moves every vertex, transfers to weak equivalences on
`strictArrow`, witnesses `exists_weightedComparison_augmented`, and has
`n`-connective augmentation for all `n`. -/
theorem swapAugmented_connective (v : coherentIso.{u} _⦋0⦌) (n : ℕ) :
    swap.app _ v ≠ v ∧
    (∀ d : ℕ, simplicialGeometricWeakEquivalences
      ((strictArrow swapAugmented.{u}.forget).app (op ⦋d⦌))) ∧
    (∃ (F G : BisimplicialDiagonal.Diagram.{u}) (g : F ⟶ G),
      (∀ k ≤ n, simplicialGeometricWeakEquivalences (g.app (op ⦋k⦌))) ∧
      AreHomotopic (SSet.yonedaEquiv.symm (realizationEdge g).edge)
        ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
          (SSet.yonedaEquiv swapAugmented.{u}.augmentationVertex))) ∧
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ)))
      (arrowVertexEdge (SSet.yonedaEquiv swapAugmented.{u}.augmentationVertex)) :=
  ⟨swap_moves v,
    fun d ↦ strictArrow_weak_degree _ d (swapAugmented_equivalence d),
    exists_weightedComparison_augmented swapAugmented.{u} swapAugmented_realizes n
      (fun k _ ↦ swapAugmented_equivalence k),
    isNConnective_augmentation_spaces swapAugmented.{u} swapAugmented_realizes n
      (fun k _ ↦ swapAugmented_equivalence k)⟩

end SwapAugmented

section DegreeBounded

@[expose] def sphereMap {N : ℕ} {a b : SimplexCategory} (f : a ⟶ b)
    (x : Option (ULift.{u} { s : b ⟶ ⦋N⦌ // Function.Surjective s.toOrderHom })) :
    Option (ULift.{u} { s : a ⟶ ⦋N⦌ // Function.Surjective s.toOrderHom }) :=
  match x with
  | none => none
  | some ⟨⟨s, _⟩⟩ =>
    if h : Function.Surjective (f ≫ s).toOrderHom then some (ULift.up ⟨f ≫ s, h⟩) else none

/-- Collapse the boundary of `Δ[N]` to a single basepoint `none`: degrees `< N`
have one element, while degree `N` acquires a second element from `𝟙 ⦋N⦌`. -/
@[expose] def sphereSSet (N : ℕ) : SSet.{u} where
  obj d := Option (ULift.{u} { s : d.unop ⟶ ⦋N⦌ // Function.Surjective s.toOrderHom })
  map f := ↾sphereMap f.unop
  map_id _ := by
    apply ConcreteCategory.hom_ext
    rintro (_ | ⟨⟨s, hs⟩⟩)
    · rfl
    · change sphereMap (𝟙 _) (some (ULift.up ⟨s, hs⟩)) = _
      simp [sphereMap, hs]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro (_ | ⟨⟨s, hs⟩⟩)
    · rfl
    · change sphereMap (f ≫ g).unop (some (ULift.up ⟨s, hs⟩)) =
        sphereMap g.unop (sphereMap f.unop (some (ULift.up ⟨s, hs⟩)))
      unfold sphereMap
      by_cases hf : Function.Surjective (f.unop ≫ s).toOrderHom
      · simp only [hf, ↓reduceDIte]
        rfl
      · have hgf : ¬ Function.Surjective ((f ≫ g).unop ≫ s).toOrderHom := fun h ↦
          hf (Function.Surjective.of_comp (g := g.unop.toOrderHom) (by simpa [Category.assoc] using h))
        simp only [hf, hgf, ↓reduceDIte]

private theorem sphereSSet_eq_none {N m : ℕ} (hm : m < N)
    (x : (sphereSSet.{u} N).obj (op ⦋m⦌)) : x = none := by
  rcases x with _ | ⟨⟨s, hs⟩⟩
  · rfl
  · have : Epi s := (SimplexCategory.epi_iff_surjective (f := s)).2 hs
    exact False.elim (not_le_of_gt hm (SimplexCategory.len_le_of_epi s))

/-- The discrete two-point simplicial set. -/
abbrev twoSSet : SSet.{u} := (discreteKan (ULift.{u} Bool)).obj

/-- Two copies of `sphereSSet (n + 2)`: two simplices in degrees `≤ n + 1`,
four simplices in degree `n + 2`, with non-injective face maps from `n + 2` to `n + 1`. -/
@[expose] def boundedTarget (n : ℕ) : SSet.{u} where
  obj d := ULift.{u} Bool × (sphereSSet.{u} (n + 2)).obj d
  map f := ↾fun p ↦ (p.1, (sphereSSet.{u} (n + 2)).map f p.2)
  map_id d := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, x⟩
    exact Prod.ext rfl (ConcreteCategory.congr_hom ((sphereSSet.{u} (n + 2)).map_id d) x)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b, x⟩
    exact Prod.ext rfl (ConcreteCategory.congr_hom ((sphereSSet.{u} (n + 2)).map_comp f g) x)

/-- Flip the two components while including into the basepoint `none`. -/
@[expose] def boundedMap (n : ℕ) : twoSSet.{u} ⟶ boundedTarget.{u} n where
  app _ := ↾fun b ↦ (ULift.up (!b.down), none)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro _
    rfl

theorem boundedMap_moves (n : ℕ) (b : ULift.{u} Bool) :
    ((boundedMap.{u} n).app (op ⦋0⦌) b).1 ≠ b := by
  rcases b with ⟨_ | _⟩ <;> intro h <;> cases ULift.up.inj h

theorem boundedTarget_face_collapses (n : ℕ) :
    let y₀ : (boundedTarget.{u} n).obj (op ⦋n + 2⦌) := (ULift.up false, none)
    let y₂ : (boundedTarget.{u} n).obj (op ⦋n + 2⦌) :=
      (ULift.up false, some (ULift.up ⟨𝟙 ⦋n + 2⦌, Function.surjective_id⟩))
    y₀ ≠ y₂ ∧
    (boundedTarget.{u} n).map (SimplexCategory.δ (0 : Fin (n + 3))).op y₀ =
      (boundedTarget.{u} n).map (SimplexCategory.δ (0 : Fin (n + 3))).op y₂ := by
  refine ⟨?_, ?_⟩
  · intro h
    cases (Prod.mk.inj h).2
  · change (ULift.up false, (sphereSSet.{u} (n + 2)).map _ _) =
      (ULift.up false, (sphereSSet.{u} (n + 2)).map _ _)
    refine Prod.ext rfl ?_
    exact (sphereSSet_eq_none (by omega) _).trans (sphereSSet_eq_none (by omega) _).symm

private theorem isIso_boundedMap_app {n m : ℕ} (hm : m ≤ n + 1) :
    IsIso ((boundedMap.{u} n).app (op ⦋m⦌)) := by
  refine ⟨⟨↾fun p ↦ ULift.up (!p.1.down), ?_, ?_⟩⟩
  · apply ConcreteCategory.hom_ext
    rintro ⟨_ | _⟩ <;> rfl
  · apply ConcreteCategory.hom_ext
    rintro ⟨⟨_ | _⟩, x⟩
    · exact Prod.ext rfl (sphereSSet_eq_none (by omega) x).symm
    · exact Prod.ext rfl (sphereSSet_eq_none (by omega) x).symm

private def endpointToSimplex : EndpointSimplexCategory ⥤ SimplexCategory where
  obj a := ⦋a.size⦌
  map f := SimplexCategory.Hom.mk f.val
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev toTypeNerve {C : Type (u + 1)} [SmallCategory C] (F : C ⥤ Type u) :
    nerve C ⟶ nerve (Type u) where
  app _ := ↾(· ⋙ F)
  naturality _ _ _ := rfl

private def downFin2 : ULift.{u+1} (Fin 2) ⥤ Fin 2 where
  obj x := x.down
  map f := homOfLE f.down.down

private def splitArrowTypes {X Y : SSet.{u}} (g : X ⟶ Y) :
    ULift.{u+1} (Fin 2) × (AsSmall.{u+1} EndpointSimplexCategory)ᵒᵖ ⥤ Type u :=
  let G := ComposableArrows.mk₁ g
  let K := downFin2.{u}
  let H : (AsSmall.{u+1} EndpointSimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
    (AsSmall.down ⋙ endpointToSimplex).op
  { obj := fun p ↦ (G.obj (K.obj p.1)).obj (H.obj p.2)
    map := fun {p q} f ↦
      (G.map (K.map f.1)).app (H.obj p.2) ≫ (G.obj (K.obj q.1)).map (H.map f.2)
    map_id := fun p ↦ by
      change (G.map (K.map (𝟙 p.1))).app (H.obj p.2) ≫
        (G.obj (K.obj p.1)).map (H.map (𝟙 p.2)) = _
      rw [K.map_id, G.map_id, NatTrans.id_app, Category.id_comp, H.map_id]
      exact (G.obj (K.obj p.1)).map_id _
    map_comp := fun {p q r} f h ↦ by
      change (G.map (K.map (f.1 ≫ h.1))).app (H.obj p.2) ≫
        (G.obj (K.obj r.1)).map (H.map (f.2 ≫ h.2)) = _
      rw [K.map_comp, G.map_comp, NatTrans.comp_app, H.map_comp, (G.obj (K.obj r.1)).map_comp,
        Category.assoc, Category.assoc, ← (G.map (K.map h.1)).naturality_assoc] }

private def edgeToFin2Nerve : (Δ[1] : SSet.{u+1}) ⟶ nerve (ULift.{u+1} (Fin 2)) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    (ULift.up (PLift.up (by decide : (0 : Fin 2) ≤ 1)) :
      (ULift.up (0 : Fin 2) : ULift.{u+1} (Fin 2)) ⟶ ULift.up 1))

private abbrev splitProd :
    nerve (ULift.{u+1} (Fin 2)) ⊗ EndpointSimplexCategory.index.{u+1} ⟶
      nerve (ULift.{u+1} (Fin 2) × (AsSmall.{u+1} EndpointSimplexCategory)ᵒᵖ) where
  app _ := ↾fun p ↦ p.1.prod' p.2
  naturality _ _ _ := rfl

private def splitDiscretePrism {X Y : SSet.{u}} (g : X ⟶ Y) :
    (Δ[1] : SSet.{u+1}) ⊗ EndpointSimplexCategory.index.{u+1} ⟶ spaces.{u} :=
  (edgeToFin2Nerve.{u} ▷ EndpointSimplexCategory.index.{u+1}) ≫
    splitProd.{u} ≫ toTypeNerve (splitArrowTypes g) ≫ discreteSpaces.{u}

/-- Convert any map of small simplicial sets into an `EndpointSimplexCategory`-indexed
arrow diagram in `Fun(Δ¹, spaces)` via `discreteSpaces`. -/
def splitDiscreteArrow {X Y : SSet.{u}} (g : X ⟶ Y) :
    EndpointSimplexCategory.index.{u+1} ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u} :=
  curry (splitDiscretePrism g)

private theorem splitDiscreteArrow_at {X Y : SSet.{u}} (g : X ⟶ Y)
    (a : EndpointSimplexCategory) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv
        ((SSet.const (nerveVertex (op (AsSmall.up.obj a) :
          (AsSmall.{u+1} EndpointSimplexCategory)ᵒᵖ)) :
            (Δ[0] : SSet.{u+1}) ⟶ EndpointSimplexCategory.index.{u+1}) ≫
          splitDiscreteArrow g)) =
      SSet.yonedaEquiv.symm (discreteSpaces.{u}.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (g.app (op ⦋a.size⦌)))) := by
  let ptv : EndpointSimplexCategory.index.{u+1} _⦋0⦌ :=
    nerveVertex (op (AsSmall.up.obj a) : (AsSmall.{u+1} EndpointSimplexCategory)ᵒᵖ)
  let pt : (Δ[0] : SSet.{u+1}) ⟶ EndpointSimplexCategory.index.{u+1} := SSet.const ptv
  rw [← yonedaEquiv_symm_arrowVertexEdge]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pt ≫ splitDiscreteArrow g)))) = _
  rw [Equiv.symm_apply_apply, splitDiscreteArrow, uncurry_natural_left, uncurry_curry,
    splitDiscretePrism]
  simp only [← Category.assoc]
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (discreteSpaces.{u}.app (op ⦋1⦌)) ?_
  rw [CartesianMonoidalCategory.lift_whiskerLeft, CartesianMonoidalCategory.lift_whiskerRight,
    Category.id_comp, SSet.comp_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  have he₁ : SSet.yonedaEquiv edgeToFin2Nerve.{u} =
      ComposableArrows.mk₁ (ULift.up (PLift.up (by decide : (0 : Fin 2) ≤ 1)) :
        (ULift.up (0 : Fin 2) : ULift.{u+1} (Fin 2)) ⟶ ULift.up 1) :=
    Equiv.apply_symm_apply _ _
  have he₂ : SSet.yonedaEquiv
      (SSet.const ptv : (Δ[1] : SSet.{u+1}) ⟶ EndpointSimplexCategory.index.{u+1}) =
      (nerve (AsSmall.{u+1} EndpointSimplexCategory)ᵒᵖ).σ 0
        (nerveVertex (op (AsSmall.up.obj a))) := rfl
  have hlift : SSet.yonedaEquiv
      (lift edgeToFin2Nerve.{u}
        (SSet.const ptv : (Δ[1] : SSet.{u+1}) ⟶ EndpointSimplexCategory.index.{u+1})) =
      (SSet.yonedaEquiv edgeToFin2Nerve.{u},
        SSet.yonedaEquiv
          (SSet.const ptv : (Δ[1] : SSet.{u+1}) ⟶ EndpointSimplexCategory.index.{u+1})) := rfl
  rw [hlift, he₁, he₂]
  refine ComposableArrows.ext₁ rfl rfl ?_
  change g.app (op ⦋a.size⦌) ≫ Y.map (𝟙 (op ⦋a.size⦌)) =
    eqToHom rfl ≫ g.app (op ⦋a.size⦌) ≫ eqToHom rfl
  rw [Y.map_id, eqToHom_refl, eqToHom_refl, Category.id_comp]

/-- Restricting `splitDiscreteArrow` along `EndpointSimplexCategory.augmentationInclusion`
produces a split augmented simplicial arrow in `Fun(Δ¹, spaces)` that automatically
realizes both endpoints. -/
def movingBoundedArrow (n : ℕ) :
    AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{u+1})).obj spaces.{u}) :=
  EndpointSimplexCategory.augmentationInclusion ≫ splitDiscreteArrow (boundedMap.{u} n)

theorem movingBoundedArrow_realizes (n : ℕ) (i : Fin 2) :
    IsGeometricRealization
      (AugmentedSimplicialObjectIn.forget (movingBoundedArrow.{u} n ≫ arrowEndpoint spaces.{u} i))
      (movingBoundedArrow.{u} n ≫ arrowEndpoint spaces.{u} i) :=
  AugmentedSimplicialObjectIn.isGeometricRealization_of_endpointExtension
    (movingBoundedArrow.{u} n ≫ arrowEndpoint spaces.{u} i)
    (splitDiscreteArrow (boundedMap.{u} n) ≫ arrowEndpoint spaces.{u} i)
    (by rw [movingBoundedArrow, Category.assoc])

theorem movingBoundedArrow_augmentation (n : ℕ) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv (movingBoundedArrow.{u} n).augmentationVertex) =
      SSet.yonedaEquiv.symm (discreteSpaces.{u}.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((boundedMap.{u} n).app (op ⦋0⦌)))) := by
  change (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
    (SSet.yonedaEquiv (simplicialObjectAugmentationPoint ≫ movingBoundedArrow.{u} n)) = _
  rw [movingBoundedArrow, ← Category.assoc, EndpointSimplexCategory.augmentationInclusion_point]
  exact splitDiscreteArrow_at (boundedMap.{u} n) EndpointSimplexCategory.empty

theorem movingBoundedArrow_forget_degree (n k : ℕ) :
    (functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv ((movingBoundedArrow.{u} n).forget.degree k)) =
      SSet.yonedaEquiv.symm (discreteSpaces.{u}.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((boundedMap.{u} n).app (op ⦋k + 1⦌)))) := by
  let ptv : EndpointSimplexCategory.index.{u+1} _⦋0⦌ :=
    nerveVertex (op (AsSmall.up.obj ⟨k + 1⟩) : (AsSmall.{u+1} EndpointSimplexCategory)ᵒᵖ)
  let pt : (Δ[0] : SSet.{u+1}) ⟶ EndpointSimplexCategory.index.{u+1} := SSet.const ptv
  have hrhs : SSet.yonedaEquiv (pt ≫ splitDiscreteArrow (boundedMap.{u} n)) =
      (splitDiscreteArrow (boundedMap.{u} n)).app (op ⦋0⦌) ptv := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hpt : SSet.yonedaEquiv ((movingBoundedArrow.{u} n).forget.degree k) =
      SSet.yonedaEquiv (pt ≫ splitDiscreteArrow (boundedMap.{u} n)) := by
    rw [hrhs, SimplicialObjectIn.yonedaEquiv_degree,
      AugmentedSimplicialObjectIn.forget_eq, simplicialObjectAugmentationInclusion_eq,
      movingBoundedArrow]
    refine congrArg ((splitDiscreteArrow (boundedMap.{u} n)).app (op ⦋0⦌)) ?_
    apply ComposableArrows.ext₀
    let v := SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋k⦌))
    let w := (nerveOpIso (AsSmall.{u+1} SimplexCategory)).inv.app (op ⦋0⦌) v
    have hw : (w.obj 0).unop = AsSmall.up.obj ⦋k⦌ := by
      have h₁ := (nerveOpIso_hom_app_obj (AsSmall.{u+1} SimplexCategory) w 0).symm
      have h₂ : (nerveOpIso (AsSmall.{u+1} SimplexCategory)).hom.app (op ⦋0⦌) w = v :=
        ConcreteCategory.congr_hom ((nerveOpIso _).inv_hom_id_app (op ⦋0⦌)) v
      rw [h₂, Equiv.apply_symm_apply] at h₁
      exact h₁
    exact congrArg (fun x ↦ op (AsSmall.up.obj
      (EndpointSimplexCategory.ordinaryInclusion.obj (AsSmall.down.obj x)))) hw
  rw [hpt]
  exact splitDiscreteArrow_at (boundedMap.{u} n) ⟨k + 1⟩

private theorem isEquivalenceEdge_discreteSpaces_of_isIso {A B : Type u} (f : A ⟶ B) [IsIso f] :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm
      (discreteSpaces.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  let e := (nerve.edgeMk f).map discreteSpaces.{u}
  let eInv := (nerve.edgeMk (inv f)).map discreteSpaces.{u}
  have hid (T : Type u) :
      ((nerve.edgeMk (𝟙 T)).map discreteSpaces.{u}) =
        SSet.Edge.id (discreteSpaces.{u}.app (op ⦋0⦌) (nerveEquiv.symm T)) :=
    (congrArg (fun d ↦ d.map discreteSpaces.{u}) (nerve.edgeMk_id T)).trans
      (SSet.Edge.map_id _ _)
  have c₁ : SSet.Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk (inv f)) (nerve.edgeMk (𝟙 A)) :=
    { simplex := ComposableArrows.mk₂ f (inv f)
      d₂ := nerve.δ₂_mk₂_eq f (inv f)
      d₀ := nerve.δ₀_mk₂_eq f (inv f)
      d₁ := (nerve.δ₁_mk₂_eq f (inv f)).trans (by rw [IsIso.hom_inv_id]; rfl) }
  have c₂ : SSet.Edge.CompStruct (nerve.edgeMk (inv f)) (nerve.edgeMk f) (nerve.edgeMk (𝟙 B)) :=
    { simplex := ComposableArrows.mk₂ (inv f) f
      d₂ := nerve.δ₂_mk₂_eq (inv f) f
      d₀ := nerve.δ₀_mk₂_eq (inv f) f
      d₁ := (nerve.δ₁_mk₂_eq (inv f) f).trans (by rw [IsIso.inv_hom_id]; rfl) }
  have h₁ := c₁.map discreteSpaces.{u}
  have h₂ := c₂.map discreteSpaces.{u}
  rw [hid A] at h₁
  rw [hid B] at h₂
  have hi : IsIso (SSet.HomotopyCategory.homMk e) :=
    ⟨⟨SSet.HomotopyCategory.homMk eInv,
      (SSet.HomotopyCategory.homMk_comp_homMk h₁).trans (SSet.HomotopyCategory.homMk_id _),
      (SSet.HomotopyCategory.homMk_comp_homMk h₂).trans (SSet.HomotopyCategory.homMk_id _)⟩⟩
  unfold IsEquivalenceEdge
  refine isIso_homMk_of_edge_eq e _ ?_ hi
  rw [SSet.Edge.mk'_edge, Equiv.apply_symm_apply]
  rfl

private theorem not_isEquivalenceEdge_discreteSpaces_of_not_surjective {A B : Type u} (f : A ⟶ B)
    (hf : ∀ g : A → B, ¬ Function.Surjective g) :
    ¬ IsEquivalenceEdge (SSet.yonedaEquiv.symm
      (discreteSpaces.{u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  intro he
  let x := spaces.ofKan (discreteKan A)
  let y := spaces.ofKan (discreteKan B)
  let raw := (nerve.edgeMk f).map discreteSpaces.{u}
  let ed : SSet.Edge x y :=
    SSet.Edge.mk raw.edge
      (raw.src_eq.trans (discreteSpaces_vertex A))
      (raw.tgt_eq.trans (discreteSpaces_vertex B))
  obtain ⟨h, hh⟩ := exists_spacesEdge ed
  let : (spaces.vertexEquiv x).obj.KanComplex := (spaces.vertexEquiv x).property
  let : (spaces.vertexEquiv y).obj.KanComplex := (spaces.vertexEquiv y).property
  have hed : ed = @spacesEdge _ _ (spaces.vertexEquiv x).property (spaces.vertexEquiv y).property h :=
    SSet.Edge.ext (SSet.yonedaEquiv.symm.injective hh)
  have hIso : IsIso (SSet.HomotopyCategory.homMk
      (@spacesEdge _ _ (spaces.vertexEquiv x).property (spaces.vertexEquiv y).property h)) := by
    have hedIso : IsIso (SSet.HomotopyCategory.homMk ed) := by
      refine isIso_homMk_of_edge_eq _ ed ?_ he
      rw [SSet.Edge.mk'_edge, Equiv.apply_symm_apply]
      rfl
    rwa [hed] at hedIso
  have hTrunc : IsTruncatedKanMap (-2) h :=
    (isTruncatedMorphism_spacesEdge_iff (-2) h).1
      ((isTruncatedMorphism_neg_two_iff_isIso _).2 hIso)
  have hWeak : simplicialGeometricWeakEquivalences h :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map h).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan h).2
        ((isTruncatedKanMap_neg_two_iff h).1 hTrunc))
  have hIsoPi : IsIso (π₀Functor.map h) :=
    simplicialGeometricWeakEquivalences_invertedBy_components h hWeak
  have hNonemptyEquiv : Nonempty (π₀ (spaces.vertexEquiv x).obj ≃ π₀ (spaces.vertexEquiv y).obj) :=
    ⟨(asIso (π₀Functor.map h)).toEquiv⟩
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hNonemptyEquiv
  obtain ⟨ePi⟩ := hNonemptyEquiv
  let labelB : π₀ (discreteKan B).obj → B :=
    π₀.lift (X := (discreteKan B).obj) id (fun _ _ d ↦ d.src_eq.symm.trans d.tgt_eq)
  apply hf (fun a ↦ labelB (ePi (π₀.mk (X := (discreteKan A).obj) a)))
  intro b
  obtain ⟨z, hz⟩ := ePi.surjective (π₀.mk (X := (discreteKan B).obj) b)
  obtain ⟨a, rfl⟩ := π₀.mk_surjective z
  exact ⟨a, congrArg labelB hz⟩

theorem movingBoundedArrow_equivalence_le (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    IsEquivalenceEdge ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv ((movingBoundedArrow.{u} n).forget.degree k))) := by
  rw [movingBoundedArrow_forget_degree]
  have : IsIso ((boundedMap.{u} n).app (op ⦋k + 1⦌)) := isIso_boundedMap_app (by omega)
  exact isEquivalenceEdge_discreteSpaces_of_isIso _

theorem movingBoundedArrow_not_equivalence_succ (n : ℕ) :
    ¬ IsEquivalenceEdge ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv ((movingBoundedArrow.{u} n).forget.degree (n + 1)))) := by
  rw [movingBoundedArrow_forget_degree]
  apply not_isEquivalenceEdge_discreteSpaces_of_not_surjective
  intro g hg
  obtain ⟨⟨b₀⟩, h₀⟩ := hg (ULift.up false, none)
  obtain ⟨⟨b₁⟩, h₁⟩ := hg (ULift.up true, none)
  obtain ⟨⟨b₂⟩, h₂⟩ :=
    hg (ULift.up false, some (ULift.up ⟨𝟙 ⦋n + 2⦌, Function.surjective_id⟩))
  have ne₀₁ : (ULift.up false, (none : (sphereSSet.{u} (n + 2)).obj (op ⦋n + 2⦌))) ≠
      (ULift.up true, none) := fun h ↦ Bool.false_ne_true (ULift.up.inj (Prod.mk.inj h).1)
  have ne₀₂ : (ULift.up false, (none : (sphereSSet.{u} (n + 2)).obj (op ⦋n + 2⦌))) ≠
      (ULift.up false, some (ULift.up ⟨𝟙 ⦋n + 2⦌, Function.surjective_id⟩)) :=
    (boundedTarget_face_collapses n).1
  have ne₁₂ : (ULift.up true, (none : (sphereSSet.{u} (n + 2)).obj (op ⦋n + 2⦌))) ≠
      (ULift.up false, some (ULift.up ⟨𝟙 ⦋n + 2⦌, Function.surjective_id⟩)) := by
    intro h
    cases (Prod.mk.inj h).2
  cases b₀ <;> cases b₁ <;> cases b₂
  · exact ne₀₁ (h₀.symm.trans h₁)
  · exact ne₀₁ (h₀.symm.trans h₁)
  · exact ne₀₂ (h₀.symm.trans h₂)
  · exact ne₁₂ (h₁.symm.trans h₂)
  · exact ne₁₂ (h₁.symm.trans h₂)
  · exact ne₀₂ (h₀.symm.trans h₂)
  · exact ne₀₁ (h₀.symm.trans h₁)
  · exact ne₀₁ (h₀.symm.trans h₁)

/-- Full finite-degree-bounded moving witness for HTT Lemma 6.5.3.10 in spaces:
for every `n : ℕ`, `movingBoundedArrow n` realizes both non-constant endpoints,
moves every vertex at the augmentation, is an equivalence through degree `n`,
is **not** an equivalence at degree `n + 1`, and has `n`-connective augmentation. -/
theorem movingBoundedArrow_connective (n : ℕ) :
    (∀ i : Fin 2, IsGeometricRealization
      (AugmentedSimplicialObjectIn.forget (movingBoundedArrow.{u} n ≫ arrowEndpoint spaces.{u} i))
      (movingBoundedArrow.{u} n ≫ arrowEndpoint spaces.{u} i)) ∧
    (∀ b : ULift.{u} Bool, ((boundedMap.{u} n).app (op ⦋0⦌) b).1 ≠ b) ∧
    (∀ k ≤ n, simplicialGeometricWeakEquivalences
      ((strictArrow (movingBoundedArrow.{u} n).forget).app (op ⦋k⦌))) ∧
    ¬ IsEquivalenceEdge ((functionSpaceVertexEquiv (Δ[1] : SSet.{u+1}) spaces.{u}).symm
      (SSet.yonedaEquiv ((movingBoundedArrow.{u} n).forget.degree (n + 1)))) ∧
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ)))
      (arrowVertexEdge (SSet.yonedaEquiv (movingBoundedArrow.{u} n).augmentationVertex)) :=
  ⟨movingBoundedArrow_realizes n,
    boundedMap_moves n,
    fun k hk ↦ strictArrow_weak_degree _ k (movingBoundedArrow_equivalence_le n hk),
    movingBoundedArrow_not_equivalence_succ n,
    isNConnective_augmentation_spaces (movingBoundedArrow.{u} n)
      (movingBoundedArrow_realizes n) n (fun _ hk ↦ movingBoundedArrow_equivalence_le n hk)⟩

end DegreeBounded

end HigherToposTheory.SpacesSliceMapping.VertexExample
