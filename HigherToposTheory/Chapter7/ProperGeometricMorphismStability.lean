module

public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
# Composition of Proper Geometric Morphisms (HTT Proposition 7.3.1.6)

[HTT Proposition 7.3.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=770) (April 9, 2017,
printed pp. 752–753, PDF pp. 770–771) lists four closure properties of the proper geometric
morphisms of HTT Definition 7.3.1.4 (`IsProperGeometricMorphism`):

1. every equivalence of ∞-topoi is proper (`isProperGeometricMorphism_of_equivalence`);
2. properness is invariant under equivalence of geometric morphisms
   (`isProperGeometricMorphism_iff_of_areHomotopic`);
3. properness is stable under pullback (`isProperGeometricMorphism_of_isPullbackSquare`);
4. a composite `q_* ∘ p_*` of proper geometric morphisms is proper.

Clauses (1)–(3) are proved in `HigherToposTheory.Chapter7.ProperGeometricMorphisms`. This module
treats clause (4).

The printed argument for (4) stacks Cartesian rectangles. Given a Cartesian rectangle
`X'' → X' → X` over `Y'' → Y' → Z` whose right edge is `q_* ∘ p_*`, form the pullbacks
`W' = Y' ×_Z Y` and `W'' = Y'' ×_Z Y` and obtain a three-by-three grid
```
X'' ---> X' ---> X
 |       |       | p_*
 v       v       v
W'' ---> W' ---> Y
 |       |       | q_*
 v       v       v
Y'' ---> Y' ---> Z
```
whose upper and lower rectangles are Cartesian. Properness of `p_*` and of `q_*` makes the two left
squares left adjointable, and the left square of the original rectangle is their pasting.

The Book does not yet provide this argument in full, and this module does not add the missing
parts. Two inputs are isolated as named hypotheses:

* `HasCompositionGrids p q`: every Cartesian rectangle over `q_* ∘ p_*` extends to a grid as above,
  that is, `G : Δ[2] ⊗ Δ[2] ⟶ rTop` with `gridOuterRectangle G = R`, Cartesian upper rectangle over
  `p_*`, and Cartesian lower rectangle over `q_*`. Constructing such grids needs pullbacks in the
  ∞-category of ∞-topoi (HTT Proposition 6.3.4.6), which the Book does not provide yet.
* `ToposPrismCoherence`: for every prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop`, the comparison isomorphism
  `toposSquareIso` of its outer square is a pasting of the comparison isomorphisms of its two
  inner squares (`IsCoherentToposPrism`). The three squares have their own corner ∞-topoi, so the
  shared corners are matched by equivalences of homotopy categories and the shared horizontal
  functors by isomorphisms along them, and the outer vertical functors are matched with the
  composite vertical functors by isomorphisms. This is the 3-simplex coherence of the
  homotopy-category comparisons in `rTop`. The comparison isomorphisms are built from private
  2-simplex data in `HigherToposTheory.Chapter7.ProperGeometricMorphisms`, so this module cannot
  unfold them. The downstream module `HigherToposTheory.Chapter7.ToposSquareCoherence` proves this
  input (`ToposSquareCoherence.toposPrismCoherence`) and states clause (4) with the grid input as
  its only hypothesis
  (`ToposSquareCoherence.isProperGeometricMorphism_comp_of_hasCompositionGrids`).

Under those two hypotheses the remaining step, the mate algebra, is proved here without further
assumptions:

* `pushPullTransform_conj` and `isLeftAdjointable_conj`: conjugating a square along natural
  isomorphisms of its vertical functors changes the push-pull transformation for the *given*
  adjunctions by whiskering with those isomorphisms, so left adjointability is preserved.
* `pasteHorizontalIso` and `isLeftAdjointable_pasteHorizontalIso`: the pasting of
  `isLeftAdjointable_paste_horizontal` as a named isomorphism.
* `isLeftAdjointable_of_isEquivalence_vertical_of_adjunction` and
  `isLeftAdjointable_of_isEquivalence_vertical_of_adjunction_top`: a square with equivalences as
  vertical functors is left adjointable once one of its horizontal functors has a left adjoint.
* `isLeftAdjointableToposSquare_prismOuterSquare`: in a coherent prism in `rTop`, left
  adjointability of both inner squares implies left adjointability of the outer square.
* `isProperGeometricMorphism_comp`: **HTT Proposition 7.3.1.6(4)**, assuming
  `HasCompositionGrids p q` and `ToposPrismCoherence`.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

/-! ### Conjugating left adjointable squares along their vertical functors -/

section MateAlgebra

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C' : Type u₁} [Category.{v₁} C'] {D' : Type u₂} [Category.{v₂} D']
  {C : Type u₃} [Category.{v₃} C] {D : Type u₄} [Category.{v₄} D]

/-- Conjugating a square `η : q'_* ⋙ p₂ ⟶ p'₂ ⋙ q_*` along natural transformations `α : p ⟶ p₂`
and `β : p'₂ ⟶ p'` of its vertical functors changes the push-pull transformation for the given
adjunctions `adj : q^* ⊣ q_*` and `adj' : q'^* ⊣ q'_*` by whiskering:
`γ(q' ◁ α ≫ η ≫ β ▷ q) = (α ▷ q^*) ≫ γ(η) ≫ (q'^* ◁ β)`. -/
theorem pushPullTransform_conj {p' p'₂ : C' ⥤ C} {q' : C' ⥤ D'} {p p₂ : D' ⥤ D} {q : C ⥤ D}
    {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (α : p ⟶ p₂) (β : p'₂ ⟶ p') (η : q' ⋙ p₂ ⟶ p'₂ ⋙ q) :
    pushPullTransform adj adj'
        (Functor.whiskerLeft q' α ≫ η ≫ Functor.whiskerRight β q) =
      Functor.whiskerRight α qL ≫ pushPullTransform adj adj' η ≫
        Functor.whiskerLeft q'L β := by
  ext X
  simp only [pushPullTransform_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
  have hα := α.naturality (adj'.unit.app X)
  have hβ := adj.counit.naturality (β.app (q'L.obj X))
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at hα hβ
  rw [hβ, ← Category.assoc (qL.map (p.map _)), ← qL.map_comp, hα, qL.map_comp, Category.assoc]

/-- Left adjointability (HTT Definition 7.3.1.1) is invariant under conjugating a square
`η : q'_* ⋙ p₂ ≅ p'₂ ⋙ q_*` along natural isomorphisms `α : p ≅ p₂` and `β : p' ≅ p'₂` of its
vertical functors. -/
theorem isLeftAdjointable_conj {p' p'₂ : C' ⥤ C} {q' : C' ⥤ D'} {p p₂ : D' ⥤ D} {q : C ⥤ D}
    (η : q' ⋙ p₂ ≅ p'₂ ⋙ q) (α : p ≅ p₂) (β : p' ≅ p'₂) (h : IsLeftAdjointable η) :
    IsLeftAdjointable
      (Functor.isoWhiskerLeft q' α ≪≫ η ≪≫ Functor.isoWhiskerRight β.symm q) := by
  obtain ⟨qL, q'L, adj, adj', hIso⟩ := h
  refine ⟨qL, q'L, adj, adj', ?_⟩
  change IsIso (pushPullTransform adj adj'
    (Functor.whiskerLeft q' α.hom ≫ η.hom ≫ Functor.whiskerRight β.inv q))
  rw [pushPullTransform_conj]
  infer_instance

/-- The horizontal pasting (along the vertical functors) of squares
`η₁ : q''_* ⋙ p₁ ≅ p'₁ ⋙ q'_*` and `η₂ : q'_* ⋙ p₂ ≅ p'₂ ⋙ q_*`, as in
`isLeftAdjointable_paste_horizontal`. -/
@[expose] def pasteHorizontalIso
    {C'' : Type*} [Category* C''] {D'' : Type*} [Category* D'']
    {p'₁ : C'' ⥤ C'} {p'₂ : C' ⥤ C} {p₁ : D'' ⥤ D'} {p₂ : D' ⥤ D}
    {q'' : C'' ⥤ D''} {q' : C' ⥤ D'} {q : C ⥤ D}
    (η₁ : q'' ⋙ p₁ ≅ p'₁ ⋙ q') (η₂ : q' ⋙ p₂ ≅ p'₂ ⋙ q) :
    q'' ⋙ (p₁ ⋙ p₂) ≅ (p'₁ ⋙ p'₂) ⋙ q :=
  (Functor.associator q'' p₁ p₂).symm ≪≫
    Functor.isoWhiskerRight η₁ p₂ ≪≫
    Functor.associator p'₁ q' p₂ ≪≫
    Functor.isoWhiskerLeft p'₁ η₂ ≪≫
    (Functor.associator p'₁ p'₂ q).symm

theorem isLeftAdjointable_pasteHorizontalIso
    {C'' : Type*} [Category* C''] {D'' : Type*} [Category* D'']
    {p'₁ : C'' ⥤ C'} {p'₂ : C' ⥤ C} {p₁ : D'' ⥤ D'} {p₂ : D' ⥤ D}
    {q'' : C'' ⥤ D''} {q' : C' ⥤ D'} {q : C ⥤ D}
    (η₁ : q'' ⋙ p₁ ≅ p'₁ ⋙ q') (η₂ : q' ⋙ p₂ ≅ p'₂ ⋙ q)
    (h₁ : IsLeftAdjointable η₁) (h₂ : IsLeftAdjointable η₂) :
    IsLeftAdjointable (pasteHorizontalIso η₁ η₂) :=
  isLeftAdjointable_paste_horizontal η₁ η₂ h₁ h₂

/-- A square `τ : q'_* ⋙ e ≅ e' ⋙ q_*` whose vertical functors `e` and `e'` are equivalences is left
adjointable as soon as `q_*` has a left adjoint; a left adjoint of `q'_*` is produced from it. -/
theorem isLeftAdjointable_of_isEquivalence_vertical_of_adjunction
    {e' : C' ⥤ C} {q' : C' ⥤ D'} {e : D' ⥤ D} {q : C ⥤ D}
    [e'.IsEquivalence] [e.IsEquivalence] {qL : D ⥤ C} (adj : qL ⊣ q)
    (τ : q' ⋙ e ≅ e' ⋙ q) :
    IsLeftAdjointable τ := by
  let E := e.asEquivalence
  let E' := e'.asEquivalence
  have adjBig : (e ⋙ qL) ⋙ E'.inverse ⊣ e' ⋙ (q ⋙ E.inverse) :=
    (E.toAdjunction.comp adj).comp E'.symm.toAdjunction
  let iso : q' ≅ e' ⋙ (q ⋙ E.inverse) :=
    (Functor.rightUnitor q').symm ≪≫ Functor.isoWhiskerLeft q' E.unitIso ≪≫
      (Functor.associator q' e E.inverse).symm ≪≫ Functor.isoWhiskerRight τ E.inverse ≪≫
      Functor.associator e' q E.inverse
  exact ProperGeometricMorphisms.isLeftAdjointable_of_isEquivalence_vertical adj
    (adjBig.ofNatIsoRight iso.symm) τ

/-- A square `τ : q'_* ⋙ e ≅ e' ⋙ q_*` whose vertical functors `e` and `e'` are equivalences is left
adjointable as soon as `q'_*` has a left adjoint; a left adjoint of `q_*` is produced from it. -/
theorem isLeftAdjointable_of_isEquivalence_vertical_of_adjunction_top
    {e' : C' ⥤ C} {q' : C' ⥤ D'} {e : D' ⥤ D} {q : C ⥤ D}
    [e'.IsEquivalence] [e.IsEquivalence] {q'L : D' ⥤ C'} (adj' : q'L ⊣ q')
    (τ : q' ⋙ e ≅ e' ⋙ q) :
    IsLeftAdjointable τ := by
  let E := e.asEquivalence
  let E' := e'.asEquivalence
  have adjBig : (E.inverse ⋙ q'L) ⋙ e' ⊣ E'.inverse ⋙ (q' ⋙ e) :=
    (E.symm.toAdjunction.comp adj').comp E'.toAdjunction
  let iso : q ≅ E'.inverse ⋙ (q' ⋙ e) :=
    (Functor.leftUnitor q).symm ≪≫ Functor.isoWhiskerRight E'.counitIso.symm q ≪≫
      Functor.associator E'.inverse e' q ≪≫ Functor.isoWhiskerLeft E'.inverse τ.symm
  exact ProperGeometricMorphisms.isLeftAdjointable_of_isEquivalence_vertical
    (adjBig.ofNatIsoRight iso.symm) adj' τ

end MateAlgebra

namespace ProperGeometricMorphisms

universe u

noncomputable section

/-! ### Prisms in `rTop` -/

section Prism

variable (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})

/-- The upper square `{0, 1} × {0, 1}` of a prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def prismTopSquare : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) ≫ P

/-- The lower square `{0, 1} × {1, 2}` of a prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def prismBottomSquare : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ P

/-- The outer square `{0, 1} × {0, 2}` of a prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def prismOuterSquare : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ P

/-- A prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}` is *coherent* if the comparison isomorphism
`toposSquareIso` of its outer square is a pasting of the comparison isomorphisms of its upper and
lower squares, in the following sense. The three squares have their own corner ∞-topoi, so the
shared corners are identified by equivalences of homotopy categories `e₀₀, e₁₀` (outer row `0` to
upper row `0`), `e₀₁, e₁₁` (upper row `1` to lower row `0`) and `f₀₁, f₁₁` (lower row `1` to outer
row `1`), together with isomorphisms `τ₀, τ₁, τ₂` identifying the shared horizontal functors along
them. The outer comparison isomorphism is required to be the vertical pasting of
`τ₀, toposSquareIso (prismTopSquare P), τ₁, toposSquareIso (prismBottomSquare P), τ₂`, conjugated
by isomorphisms `α` and `β` from the outer vertical functors to the composite vertical
functors. -/
@[expose] def IsCoherentToposPrism : Prop :=
  ∃ (e₀₀ : (squareCorner (prismOuterSquare P) 0 0).HomotopyCategory ⥤
        (squareCorner (prismTopSquare P) 0 0).HomotopyCategory)
    (e₁₀ : (squareCorner (prismOuterSquare P) 1 0).HomotopyCategory ⥤
        (squareCorner (prismTopSquare P) 1 0).HomotopyCategory)
    (e₀₁ : (squareCorner (prismTopSquare P) 0 1).HomotopyCategory ⥤
        (squareCorner (prismBottomSquare P) 0 0).HomotopyCategory)
    (e₁₁ : (squareCorner (prismTopSquare P) 1 1).HomotopyCategory ⥤
        (squareCorner (prismBottomSquare P) 1 0).HomotopyCategory)
    (f₀₁ : (squareCorner (prismBottomSquare P) 0 1).HomotopyCategory ⥤
        (squareCorner (prismOuterSquare P) 0 1).HomotopyCategory)
    (f₁₁ : (squareCorner (prismBottomSquare P) 1 1).HomotopyCategory ⥤
        (squareCorner (prismOuterSquare P) 1 1).HomotopyCategory)
    (_ : e₀₀.IsEquivalence) (_ : e₁₀.IsEquivalence) (_ : e₀₁.IsEquivalence)
    (_ : e₁₁.IsEquivalence) (_ : f₀₁.IsEquivalence) (_ : f₁₁.IsEquivalence)
    (τ₀ : mapHomotopyCategory (squareTop (prismOuterSquare P)) ⋙ e₁₀ ≅
      e₀₀ ⋙ mapHomotopyCategory (squareTop (prismTopSquare P)))
    (τ₁ : mapHomotopyCategory (squareBottom (prismTopSquare P)) ⋙ e₁₁ ≅
      e₀₁ ⋙ mapHomotopyCategory (squareTop (prismBottomSquare P)))
    (τ₂ : mapHomotopyCategory (squareBottom (prismBottomSquare P)) ⋙ f₁₁ ≅
      f₀₁ ⋙ mapHomotopyCategory (squareBottom (prismOuterSquare P)))
    (α : mapHomotopyCategory (squareRight (prismOuterSquare P)) ≅
      e₁₀ ⋙ (mapHomotopyCategory (squareRight (prismTopSquare P)) ⋙
        (e₁₁ ⋙ (mapHomotopyCategory (squareRight (prismBottomSquare P)) ⋙ f₁₁))))
    (β : mapHomotopyCategory (squareLeft (prismOuterSquare P)) ≅
      e₀₀ ⋙ (mapHomotopyCategory (squareLeft (prismTopSquare P)) ⋙
        (e₀₁ ⋙ (mapHomotopyCategory (squareLeft (prismBottomSquare P)) ⋙ f₀₁)))),
    toposSquareIso (prismOuterSquare P) =
      Functor.isoWhiskerLeft (mapHomotopyCategory (squareTop (prismOuterSquare P))) α ≪≫
        pasteHorizontalIso τ₀ (pasteHorizontalIso (toposSquareIso (prismTopSquare P))
          (pasteHorizontalIso τ₁ (pasteHorizontalIso (toposSquareIso (prismBottomSquare P))
            τ₂))) ≪≫
        Functor.isoWhiskerRight β.symm (mapHomotopyCategory (squareBottom (prismOuterSquare P)))

/-- In a coherent prism in `rTop.{u}`, if the upper and lower squares are left adjointable, then so
is the outer square. -/
theorem isLeftAdjointableToposSquare_prismOuterSquare (hP : IsCoherentToposPrism P)
    (hTop : IsLeftAdjointableToposSquare (prismTopSquare P))
    (hBottom : IsLeftAdjointableToposSquare (prismBottomSquare P)) :
    IsLeftAdjointableToposSquare (prismOuterSquare P) := by
  obtain ⟨e₀₀, e₁₀, e₀₁, e₁₁, f₀₁, f₁₁, _, _, _, _, _, _, τ₀, τ₁, τ₂, α, β, hη⟩ := hP
  unfold IsLeftAdjointableToposSquare IsLeftAdjointableSquare at *
  have hTop' := hTop
  have hBottom' := hBottom
  obtain ⟨_, _, _, tAdj', _⟩ := hTop'
  obtain ⟨_, _, bAdj, bAdj', _⟩ := hBottom'
  rw [hη]
  refine isLeftAdjointable_conj _ α β ?_
  refine isLeftAdjointable_pasteHorizontalIso _ _
    (isLeftAdjointable_of_isEquivalence_vertical_of_adjunction tAdj' τ₀) ?_
  refine isLeftAdjointable_pasteHorizontalIso _ _ hTop ?_
  refine isLeftAdjointable_pasteHorizontalIso _ _
    (isLeftAdjointable_of_isEquivalence_vertical_of_adjunction bAdj' τ₁) ?_
  exact isLeftAdjointable_pasteHorizontalIso _ _ hBottom
    (isLeftAdjointable_of_isEquivalence_vertical_of_adjunction_top bAdj τ₂)

end Prism

/-- The coherence of comparison isomorphisms in `rTop`: every prism `P : Δ[1] ⊗ Δ[2] ⟶ rTop.{u}` is
coherent (`IsCoherentToposPrism`). This module uses it only as a hypothesis; it is proved as
`ToposSquareCoherence.toposPrismCoherence` in `HigherToposTheory.Chapter7.ToposSquareCoherence`. -/
@[expose] def ToposPrismCoherence : Prop :=
  ∀ P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u}, IsCoherentToposPrism P

/-! ### Shared corners and horizontal edges of the squares of a prism

The three squares of a prism share corners and horizontal edges. The lemmas below identify them,
and transport the shared horizontal functors to natural isomorphisms of homotopy categories along
equivalences. They supply the data `e₀₀, …, f₁₁` and `τ₀, τ₁, τ₂` of `IsCoherentToposPrism`. The
remaining part of that predicate, the equation between comparison isomorphisms, is not proved
here. -/

section PrismFaces

variable (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})

/-- Row `0` of the outer square of a prism is row `0` of its upper square. -/
theorem squareCornerVertex_prismOuterSquare_zero (i : Fin 2) :
    squareCornerVertex (prismOuterSquare P) i 0 = squareCornerVertex (prismTopSquare P) i 0 := by
  unfold squareCornerVertex prismOuterSquare prismTopSquare
  simp only [Category.assoc]
  change (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) _) =
    (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) _)
  apply congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-- Row `1` of the upper square of a prism is row `0` of its lower square. -/
theorem squareCornerVertex_prismTopSquare_one (i : Fin 2) :
    squareCornerVertex (prismTopSquare P) i 1 = squareCornerVertex (prismBottomSquare P) i 0 := by
  unfold squareCornerVertex prismTopSquare prismBottomSquare
  simp only [Category.assoc]
  change (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) _) =
    (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) _)
  apply congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

/-- Row `1` of the lower square of a prism is row `1` of its outer square. -/
theorem squareCornerVertex_prismBottomSquare_one (i : Fin 2) :
    squareCornerVertex (prismBottomSquare P) i 1 =
      squareCornerVertex (prismOuterSquare P) i 1 := by
  unfold squareCornerVertex prismBottomSquare prismOuterSquare
  simp only [Category.assoc]
  change (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)).app (op ⦋0⦌) _) =
    (P ≫ rTop.ι).app (op ⦋0⦌)
      (((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) _)
  apply congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
  apply Prod.ext <;> apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl

private theorem ι₀_whiskerLeft_δ_one :
    (SSet.ι₀ : (Δ[1] : SSet.{u + 2}) ⟶ _) ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) =
      SSet.ι₀ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₀_snd_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem ι₁_whiskerLeft_δ_two :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ _) ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) =
      SSet.ι₀ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₀_snd_assoc,
      SSet.ι₁_snd_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem ι₁_whiskerLeft_δ_zero :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ _) ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) =
      SSet.ι₁ ≫ ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd, SSet.ι₁_snd_assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

/-- The top edge of the outer square of a prism is the top edge of its upper square. -/
theorem squareTopEdge_prismOuterSquare :
    squareTopEdge (prismOuterSquare P) = squareTopEdge (prismTopSquare P) := by
  unfold squareTopEdge prismOuterSquare prismTopSquare
  rw [← Category.assoc, ← Category.assoc, ι₀_whiskerLeft_δ_one]

/-- The bottom edge of the upper square of a prism is the top edge of its lower square. -/
theorem squareBottomEdge_prismTopSquare :
    squareBottomEdge (prismTopSquare P) = squareTopEdge (prismBottomSquare P) := by
  unfold squareBottomEdge squareTopEdge prismTopSquare prismBottomSquare
  rw [← Category.assoc, ← Category.assoc, ι₁_whiskerLeft_δ_two]

/-- The bottom edge of the lower square of a prism is the bottom edge of its outer square. -/
theorem squareBottomEdge_prismBottomSquare :
    squareBottomEdge (prismBottomSquare P) = squareBottomEdge (prismOuterSquare P) := by
  unfold squareBottomEdge prismBottomSquare prismOuterSquare
  rw [← Category.assoc, ← Category.assoc, ι₁_whiskerLeft_δ_zero]

end PrismFaces

section Transport

/-- The functor represented by a 1-simplex of `largeCatInfinity.{u}` only depends on the 1-simplex,
up to the identifications of the endpoints. -/
theorem edgeFunctor_eq_of_eq {e e' : (largeCatInfinity.{u}) _⦋1⦌} (h : e = e') :
    edgeFunctor e =
      eqToHom (congrArg (fun x ↦ vertexCarrier ((largeCatInfinity.{u}).δ 1 x)) h) ≫
        edgeFunctor e' ≫
        eqToHom (congrArg (fun x ↦ vertexCarrier ((largeCatInfinity.{u}).δ 0 x)) h).symm := by
  subst h
  simp

/-- Squares in `rTop.{u}` with the same top edge have the same top functor, up to the
identifications of their top corners. -/
theorem squareTop_eq_of_squareTopEdge_eq {σ σ' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (h : squareTopEdge σ = squareTopEdge σ')
    (h₀ : squareCornerVertex σ 0 0 = squareCornerVertex σ' 0 0)
    (h₁ : squareCornerVertex σ 1 0 = squareCornerVertex σ' 1 0) :
    squareTop σ = eqToHom (congrArg vertexCarrier h₀) ≫ squareTop σ' ≫
      eqToHom (congrArg vertexCarrier h₁).symm := by
  unfold squareTop
  rw [edgeFunctor_eq_of_eq (congrArg (fun s ↦ SSet.yonedaEquiv (s ≫ rTop.ι)) h)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- A square in `rTop.{u}` whose bottom edge is the top edge of another square has its bottom
functor equal to the other top functor, up to the identifications of the corners. -/
theorem squareBottom_eq_of_squareBottomEdge_eq_squareTopEdge
    {σ σ' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (h : squareBottomEdge σ = squareTopEdge σ')
    (h₀ : squareCornerVertex σ 0 1 = squareCornerVertex σ' 0 0)
    (h₁ : squareCornerVertex σ 1 1 = squareCornerVertex σ' 1 0) :
    squareBottom σ = eqToHom (congrArg vertexCarrier h₀) ≫ squareTop σ' ≫
      eqToHom (congrArg vertexCarrier h₁).symm := by
  unfold squareBottom squareTop
  rw [edgeFunctor_eq_of_eq (congrArg (fun s ↦ SSet.yonedaEquiv (s ≫ rTop.ι)) h)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Squares in `rTop.{u}` with the same bottom edge have the same bottom functor, up to the
identifications of their bottom corners. -/
theorem squareBottom_eq_of_squareBottomEdge_eq {σ σ' : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (h : squareBottomEdge σ = squareBottomEdge σ')
    (h₀ : squareCornerVertex σ 0 1 = squareCornerVertex σ' 0 1)
    (h₁ : squareCornerVertex σ 1 1 = squareCornerVertex σ' 1 1) :
    squareBottom σ = eqToHom (congrArg vertexCarrier h₀) ≫ squareBottom σ' ≫
      eqToHom (congrArg vertexCarrier h₁).symm := by
  unfold squareBottom
  rw [edgeFunctor_eq_of_eq (congrArg (fun s ↦ SSet.yonedaEquiv (s ≫ rTop.ι)) h)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- A functor `F` that agrees with `G` up to equalities of source and target becomes, on homotopy
categories, isomorphic to `G` along equivalences of homotopy categories. -/
theorem exists_isEquivalence_mapHomotopyCategory_iso {X X' Y Y' : SSet.{u + 1}}
    (hX : X = X') (hY : Y = Y') (F : X ⟶ Y) (G : X' ⟶ Y')
    (hF : F = eqToHom hX ≫ G ≫ eqToHom hY.symm) :
    ∃ (e₀ : X.HomotopyCategory ⥤ X'.HomotopyCategory)
      (e₁ : Y.HomotopyCategory ⥤ Y'.HomotopyCategory),
      e₀.IsEquivalence ∧ e₁.IsEquivalence ∧
        Nonempty (mapHomotopyCategory F ⋙ e₁ ≅ e₀ ⋙ mapHomotopyCategory G) := by
  subst hX hY
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hF
  subst hF
  exact ⟨𝟭 _, 𝟭 _, inferInstance, inferInstance,
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩

end Transport

section PrismTransport

variable (P : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})

/-- The data `e₀₀, e₁₀, τ₀` of `IsCoherentToposPrism`: the top functor of the outer square of a
prism agrees with that of its upper square along equivalences of homotopy categories. -/
theorem exists_prism_τ₀ :
    ∃ (e₀₀ : (squareCorner (prismOuterSquare P) 0 0).HomotopyCategory ⥤
        (squareCorner (prismTopSquare P) 0 0).HomotopyCategory)
      (e₁₀ : (squareCorner (prismOuterSquare P) 1 0).HomotopyCategory ⥤
        (squareCorner (prismTopSquare P) 1 0).HomotopyCategory),
      e₀₀.IsEquivalence ∧ e₁₀.IsEquivalence ∧
        Nonempty (mapHomotopyCategory (squareTop (prismOuterSquare P)) ⋙ e₁₀ ≅
          e₀₀ ⋙ mapHomotopyCategory (squareTop (prismTopSquare P))) :=
  exists_isEquivalence_mapHomotopyCategory_iso
    (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismOuterSquare_zero P 1)) _ _
    (squareTop_eq_of_squareTopEdge_eq (squareTopEdge_prismOuterSquare P)
      (squareCornerVertex_prismOuterSquare_zero P 0)
      (squareCornerVertex_prismOuterSquare_zero P 1))

/-- The data `e₀₁, e₁₁, τ₁` of `IsCoherentToposPrism`: the bottom functor of the upper square of a
prism agrees with the top functor of its lower square along equivalences of homotopy
categories. -/
theorem exists_prism_τ₁ :
    ∃ (e₀₁ : (squareCorner (prismTopSquare P) 0 1).HomotopyCategory ⥤
        (squareCorner (prismBottomSquare P) 0 0).HomotopyCategory)
      (e₁₁ : (squareCorner (prismTopSquare P) 1 1).HomotopyCategory ⥤
        (squareCorner (prismBottomSquare P) 1 0).HomotopyCategory),
      e₀₁.IsEquivalence ∧ e₁₁.IsEquivalence ∧
        Nonempty (mapHomotopyCategory (squareBottom (prismTopSquare P)) ⋙ e₁₁ ≅
          e₀₁ ⋙ mapHomotopyCategory (squareTop (prismBottomSquare P))) :=
  exists_isEquivalence_mapHomotopyCategory_iso
    (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismTopSquare_one P 1)) _ _
    (squareBottom_eq_of_squareBottomEdge_eq_squareTopEdge (squareBottomEdge_prismTopSquare P)
      (squareCornerVertex_prismTopSquare_one P 0)
      (squareCornerVertex_prismTopSquare_one P 1))

/-- The data `f₀₁, f₁₁, τ₂` of `IsCoherentToposPrism`: the bottom functor of the lower square of a
prism agrees with that of its outer square along equivalences of homotopy categories. -/
theorem exists_prism_τ₂ :
    ∃ (f₀₁ : (squareCorner (prismBottomSquare P) 0 1).HomotopyCategory ⥤
        (squareCorner (prismOuterSquare P) 0 1).HomotopyCategory)
      (f₁₁ : (squareCorner (prismBottomSquare P) 1 1).HomotopyCategory ⥤
        (squareCorner (prismOuterSquare P) 1 1).HomotopyCategory),
      f₀₁.IsEquivalence ∧ f₁₁.IsEquivalence ∧
        Nonempty (mapHomotopyCategory (squareBottom (prismBottomSquare P)) ⋙ f₁₁ ≅
          f₀₁ ⋙ mapHomotopyCategory (squareBottom (prismOuterSquare P))) :=
  exists_isEquivalence_mapHomotopyCategory_iso
    (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 0))
    (congrArg vertexCarrier (squareCornerVertex_prismBottomSquare_one P 1)) _ _
    (squareBottom_eq_of_squareBottomEdge_eq (squareBottomEdge_prismBottomSquare P)
      (squareCornerVertex_prismBottomSquare_one P 0)
      (squareCornerVertex_prismBottomSquare_one P 1))

end PrismTransport

/-! ### Grids in `rTop` -/

section Grid

variable (G : (Δ[2] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u})

/-- The upper rectangle (rows `0` and `1`) of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def gridTopRectangle : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[2] : SSet.{u + 2}) ◁ stdSimplex.δ (2 : Fin 3)) ≫ G

/-- The lower rectangle (rows `1` and `2`) of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def gridBottomRectangle : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[2] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 3)) ≫ G

/-- The outer rectangle (rows `0` and `2`) of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def gridOuterRectangle : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u} :=
  ((Δ[2] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 3)) ≫ G

/-- The left prism (columns `0` and `1`) of a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}`. -/
@[expose] def gridLeftPrism : (Δ[1] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u} :=
  (stdSimplex.δ (2 : Fin 3) ▷ (Δ[2] : SSet.{u + 2})) ≫ G

private theorem leftSquareInclusion_comp_whiskerLeft (k : Fin 3) :
    leftSquareInclusion ≫ (((Δ[2] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ G) =
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ k) ≫ gridLeftPrism G := by
  rw [leftSquareInclusion, tensorHom_id, gridLeftPrism, ← Category.assoc, ← Category.assoc,
    ← whisker_exchange]

theorem leftSquareInclusion_comp_gridTopRectangle :
    leftSquareInclusion ≫ gridTopRectangle G = prismTopSquare (gridLeftPrism G) :=
  leftSquareInclusion_comp_whiskerLeft G 2

theorem leftSquareInclusion_comp_gridBottomRectangle :
    leftSquareInclusion ≫ gridBottomRectangle G = prismBottomSquare (gridLeftPrism G) :=
  leftSquareInclusion_comp_whiskerLeft G 0

theorem leftSquareInclusion_comp_gridOuterRectangle :
    leftSquareInclusion ≫ gridOuterRectangle G = prismOuterSquare (gridLeftPrism G) :=
  leftSquareInclusion_comp_whiskerLeft G 1

end Grid

/-- The grid input to HTT Proposition 7.3.1.6(4) for geometric morphisms `p_* : X ⟶ Y` and
`q_* : Y ⟶ Z`: every Cartesian rectangle `R` with right edge `q_* ∘ p_*` is the outer rectangle of
a grid `G : Δ[2] ⊗ Δ[2] ⟶ rTop.{u}` whose upper rectangle is Cartesian with right edge `p_*` and
whose lower rectangle is Cartesian with right edge `q_*`. Such grids are built from pullbacks in
the ∞-category of ∞-topoi (HTT Proposition 6.3.4.6). -/
@[expose] def HasCompositionGrids {X Y Z : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) (q : GeometricMorphism.{u, u + 1} Y Z) : Prop :=
  ∀ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
    IsCartesianRectangle R → rectangleRightEdge R = geometricMorphismEdge (p.comp q) →
    ∃ G : (Δ[2] : SSet.{u + 2}) ⊗ Δ[2] ⟶ rTop.{u},
      gridOuterRectangle G = R ∧
      IsCartesianRectangle (gridTopRectangle G) ∧
      rectangleRightEdge (gridTopRectangle G) = geometricMorphismEdge p ∧
      IsCartesianRectangle (gridBottomRectangle G) ∧
      rectangleRightEdge (gridBottomRectangle G) = geometricMorphismEdge q

/-- **HTT Proposition 7.3.1.6(4)**, assuming the grid input `HasCompositionGrids p q` and the prism
coherence `ToposPrismCoherence`: if `p_* : X ⟶ Y` and `q_* : Y ⟶ Z` are proper geometric
morphisms, then so is `q_* ∘ p_*`. -/
theorem isProperGeometricMorphism_comp {X Y Z : SSet.{u + 1}}
    {p : GeometricMorphism.{u, u + 1} X Y} {q : GeometricMorphism.{u, u + 1} Y Z}
    (hp : IsProperGeometricMorphism p) (hq : IsProperGeometricMorphism q)
    (hGrid : HasCompositionGrids p q) (hCoh : ToposPrismCoherence.{u}) :
    IsProperGeometricMorphism (p.comp q) := by
  intro R hR hEdge
  obtain ⟨G, rfl, hTop, hTopEdge, hBottom, hBottomEdge⟩ := hGrid R hR hEdge
  have h₁ := hp _ hTop hTopEdge
  have h₂ := hq _ hBottom hBottomEdge
  rw [leftSquareInclusion_comp_gridTopRectangle] at h₁
  rw [leftSquareInclusion_comp_gridBottomRectangle] at h₂
  rw [leftSquareInclusion_comp_gridOuterRectangle]
  exact isLeftAdjointableToposSquare_prismOuterSquare _ (hCoh _) h₁ h₂

end

end ProperGeometricMorphisms

end HigherToposTheory
