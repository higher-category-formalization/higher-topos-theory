module

public import HigherToposTheory.Chapter4.PushoutPasting
public import HigherToposTheory.Chapter6.LeftExactAt
public import HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
public import HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.ArrowPullbacks

/-!
# Three encodings of a commutative square

The Book states that a commutative square is a pullback in three ways.

1. As a map `Δ⁰ ⋆ N(FaceCospan) ⟶ C` that is a limit diagram (`IsLimitDiagram`), as in the face
   squares of groupoid objects (`faceSquareDiagram`), the degree-one square of a Čech nerve
   (`augmentationPullbackSquare`) and left exactness at an object (`IsLeftExactAt`).
2. As a map `Δ¹ ⊗ Δ¹ ⟶ C` that is a pullback square (`IsPullbackSquare`, HTT §4.4.2), which
   transports it to `Δ⁰ ⋆ Λ²₂` along `horn22LeftConeIsoSquare`.
3. As an edge of the arrow ∞-category `Fun(Δ¹, C)` that is Cartesian for target evaluation
   (HTT Lemma 6.1.1.1), whose square is `arrowCoherentSquare`.

This module compares them.

- `faceCospanIsoCospanPoset`: the walking cospan is isomorphic to the poset
  `{(1, 0), (0, 1), (1, 1)}` (`CospanPoset`). With `horn22IsoNerveCospan` this gives
  `nerveFaceCospanIsoHorn : N(FaceCospan) ≅ Λ²₂`, and `faceSquareShapeIso :
  Δ⁰ ⋆ N(FaceCospan) ≅ Δ¹ ⊗ Δ¹`, sending the cone point to `(0, 0)` and the corner `one` of the
  cospan to `(1, 1)`.
- `isLimitDiagram_faceSquareShapeIso_iff`: `σ` is a pullback square exactly when its restriction
  to `Δ⁰ ⋆ N(FaceCospan)` is a limit diagram. `isLeftExactAt_iff_isPullbackSquare` restates
  `IsLeftExactAt` with pullback squares.
- `horn22LeftConeIsoSquare_hom_eq` and `isCartesianEdge_arrowTarget_iff_isPullbackSquare`: an edge
  `F` of `Fun(Δ¹, C)` is Cartesian for target evaluation exactly when its square `uncurry F` is a
  pullback square.

The private Book declarations `isLimitDiagram_iff_of_iso`, `nerve_poset_hom_ext`,
`nerve_poset_join_hom_ext`, `nerveMap_id'`, `nerveJoinIso_inl'`, `nerveJoinIso_inr'`,
`stdZeroIsoNerveDiscretePUnit` and `joinCospanNerveIsoSquare` of `Chapter4/PushoutPasting`, and the
triangle lemmas of `Chapter6/ArrowPullbacks`, are reused through `import all`. The formulas for
`horn22LeftConeIsoSquare` on the two parts of the join follow the computation in the proof of
`isPushoutSquare_iff_isPullbackSquare_op` there.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open SimplicialObjectRestriction (FaceCospan cospanSquareCorner)

noncomputable section

namespace SquareShapeComparison

/-- The point of `{(1, 0), (0, 1), (1, 1)}` of an object of the walking cospan. -/
@[expose] def faceCospanPoint (a : WalkingCospan) : CospanPoset.{u} :=
  match a with
  | some WalkingPair.left => ⟨⟨(1, 0), by decide⟩⟩
  | some WalkingPair.right => ⟨⟨(0, 1), by decide⟩⟩
  | none => ⟨⟨(1, 1), by decide⟩⟩

/-- `faceCospanPoint` is monotone. -/
theorem faceCospanPoint_le {a b : WalkingCospan} (f : a ⟶ b) :
    faceCospanPoint.{u} a ≤ faceCospanPoint b := by
  have f' : WidePullbackShape.Hom a b := f
  cases f' with
  | id => exact le_rfl
  | term j =>
    cases j
    · exact show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide
    · exact show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide

instance : Quiver.IsThin FaceCospan.{u} := fun _ _ ↦
  ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩

/-- The walking cospan as the poset `{(1, 0), (0, 1), (1, 1)}`. -/
@[expose] def faceCospanToCospanPoset : FaceCospan.{u} ⥤ CospanPoset.{u} where
  obj x := faceCospanPoint (AsSmall.down.obj x)
  map f := homOfLE (faceCospanPoint_le f.down)

/-- The object of the walking cospan at a point of `{(1, 0), (0, 1), (1, 1)}`. -/
@[expose] def cospanPointObj (p : Fin 2 × Fin 2) : WalkingCospan :=
  if p = (1, 0) then WalkingCospan.left else if p = (0, 1) then WalkingCospan.right
  else WalkingCospan.one

/-- The morphism of the walking cospan into its corner. -/
@[expose] def toOne (a : WalkingCospan) : a ⟶ WalkingCospan.one :=
  match a with
  | none => 𝟙 _
  | some j => WidePullbackShape.Hom.term j

/-- In `{(1, 0), (0, 1), (1, 1)}`, a point below a point other than `(1, 1)` equals it. -/
theorem cospanPoset_eq_of_le :
    ∀ p q : Fin 2 × Fin 2, p ≠ (0, 0) → p ≤ q → q ≠ (1, 1) → p = q := by
  decide

/-- The morphism of the walking cospan between the objects at `p ≤ q`. -/
@[expose] def cospanPointHom (p q : Fin 2 × Fin 2) (hp : p ≠ (0, 0)) (h : p ≤ q) :
    cospanPointObj p ⟶ cospanPointObj q :=
  if hq : q = (1, 1) then toOne _ ≫ eqToHom (by rw [hq]; rfl)
  else eqToHom (congrArg cospanPointObj (cospanPoset_eq_of_le p q hp h hq))

/-- The poset `{(1, 0), (0, 1), (1, 1)}` as the walking cospan. -/
@[expose] def cospanPosetToFaceCospan : CospanPoset.{u} ⥤ FaceCospan.{u} where
  obj p := AsSmall.up.obj (cospanPointObj p.down.1)
  map {p q} h := AsSmall.up.map (cospanPointHom p.down.1 q.down.1 p.down.2
    (by have h' : p ≤ q := leOfHom h; exact h'))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem faceCospan_comp_id :
    faceCospanToCospanPoset.{u} ⋙ cospanPosetToFaceCospan = 𝟭 FaceCospan.{u} := by
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨x⟩ := x
  rcases x with _ | ⟨_ | _⟩ <;> rfl

private theorem cospanPoset_comp_id :
    cospanPosetToFaceCospan.{u} ⋙ faceCospanToCospanPoset = 𝟭 CospanPoset.{u} := by
  refine CategoryTheory.Functor.ext (fun p ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨⟨⟨a, b⟩, hp⟩⟩ := p
  apply ULift.ext
  apply Subtype.ext
  fin_cases a <;> fin_cases b
  · exact absurd rfl hp
  all_goals rfl

/-- The walking cospan is isomorphic to the poset `{(1, 0), (0, 1), (1, 1)}`. -/
@[expose] def nerveFaceCospanIsoCospanPoset : nerve FaceCospan.{u} ≅ nerve CospanPoset.{u} where
  hom := nerveMap faceCospanToCospanPoset
  inv := nerveMap cospanPosetToFaceCospan
  hom_inv_id := by
    change nerveMap (faceCospanToCospanPoset ⋙ cospanPosetToFaceCospan) = _
    rw [faceCospan_comp_id]
    exact nerveMap_id'
  inv_hom_id := by
    change nerveMap (cospanPosetToFaceCospan ⋙ faceCospanToCospanPoset) = _
    rw [cospanPoset_comp_id]
    exact nerveMap_id'

end SquareShapeComparison

open SquareShapeComparison

/-- `N(FaceCospan) ≅ Λ²₂`, sending `left ↦ 0`, `right ↦ 1` and the corner `one ↦ 2`. -/
@[expose] def nerveFaceCospanIsoHorn : nerve FaceCospan.{u} ≅ (horn 2 (2 : Fin 3) : SSet.{u}) :=
  nerveFaceCospanIsoCospanPoset ≪≫ horn22IsoNerveCospan.symm

/-- **The square shape `Δ⁰ ⋆ N(FaceCospan) ≅ Δ¹ ⊗ Δ¹`.** It sends the cone point to `(0, 0)`,
`left ↦ (1, 0)`, `right ↦ (0, 1)` and the corner `one ↦ (1, 1)`. -/
@[expose] def faceSquareShapeIso :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≅ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  simplicialJoinBifunctor.mapIso ((Iso.refl (Δ[0] : SSet.{u})).prod nerveFaceCospanIsoHorn) ≪≫
    horn22LeftConeIsoSquare

/-- **Limit diagrams on `Δ⁰ ⋆ N(FaceCospan)` are pullback squares.** A square `σ : Δ¹ ⊗ Δ¹ ⟶ C`
is a pullback square exactly when its restriction along `faceSquareShapeIso` is a limit
diagram. -/
theorem isLimitDiagram_faceSquareShapeIso_iff {C : SSet.{u}}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsLimitDiagram (faceSquareShapeIso.hom ≫ σ) ↔ IsPullbackSquare σ := by
  rw [IsPullbackSquare, isLimitDiagram_iff_of_iso nerveFaceCospanIsoHorn
    (horn22LeftConeIsoSquare.hom ≫ σ)]
  dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom, Category.assoc]

/-- A map `q : Δ⁰ ⋆ N(FaceCospan) ⟶ C` is a limit diagram exactly when the square
`faceSquareShapeIso.inv ≫ q` is a pullback square. -/
theorem isLimitDiagram_iff_isPullbackSquare {C : SSet.{u}}
    (q : simplicialJoin (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ⟶ C) :
    IsLimitDiagram q ↔ IsPullbackSquare (faceSquareShapeIso.inv ≫ q) := by
  rw [← isLimitDiagram_faceSquareShapeIso_iff, Iso.hom_inv_id_assoc]

/-- The vertex `(i, j)` of `Δ¹ ⊗ Δ¹`. -/
@[expose] def squareShapeVertex (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

private theorem squareIsoNerve_injective {a b : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌}
    (h : (squareIsoNerve.hom.app (op ⦋0⦌) a) = squareIsoNerve.hom.app (op ⦋0⦌) b) : a = b :=
  (ConcreteCategory.bijective_of_isIso (squareIsoNerve.{u}.hom.app (op ⦋0⦌))).1 h

private theorem simplicialJoinInr_horn22LeftConeIsoSquare :
    simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
      horn22IsoNerveCospan.hom ≫
        nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
        joinCospanNerveIsoSquare.hom := by
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), nerveJoinIso_inr']

/-- `faceSquareShapeIso` sends the corner `one` of the cospan to the vertex `(1, 1)`. -/
theorem faceSquareShapeIso_hom_corner :
    faceSquareShapeIso.{u}.hom.app (op ⦋0⦌) cospanSquareCorner = squareShapeVertex 1 1 := by
  apply SSet.yonedaEquiv.symm.injective
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  have h1 : SSet.yonedaEquiv.symm (faceSquareShapeIso.{u}.hom.app (op ⦋0⦌) cospanSquareCorner) =
      SSet.yonedaEquiv.symm (nerveVertex (AsSmall.up.obj WalkingCospan.one)) ≫
        simplicialJoinInr (Δ[0] : SSet.{u}) (nerve FaceCospan.{u}) ≫ faceSquareShapeIso.hom := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [h1]
  dsimp only [faceSquareShapeIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Iso.refl_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality]
  simp only [Category.assoc]
  rw [simplicialJoinInr_horn22LeftConeIsoSquare]
  dsimp only [nerveFaceCospanIsoHorn, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  apply nerve_poset_hom_ext
  intro x
  rfl

/-- `faceSquareShapeIso` sends the vertex `(1, 1)` back to the corner `one` of the cospan. -/
theorem faceSquareShapeIso_inv_squareShapeVertex_one_one :
    faceSquareShapeIso.{u}.inv.app (op ⦋0⦌) (squareShapeVertex 1 1) = cospanSquareCorner := by
  rw [← faceSquareShapeIso_hom_corner]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app faceSquareShapeIso.hom_inv_id (op ⦋0⦌)) _

/-- **Left exactness at an object, with pullback squares.** A map `F : C ⟶ D` is left exact at
`z` (`IsLeftExactAt`) exactly when it carries every pullback square `σ : Δ¹ ⊗ Δ¹ ⟶ C` with
corner `σ (1, 1) = z` to a pullback square. -/
theorem isLeftExactAt_iff_isPullbackSquare {C D : SSet.{u}} (F : C ⟶ D) (z : C _⦋0⦌) :
    IsLeftExactAt F z ↔
      ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare σ →
        σ.app (op ⦋0⦌) (squareShapeVertex 1 1) = z → IsPullbackSquare (σ ≫ F) := by
  rw [isLeftExactAt_iff]
  constructor
  · intro h σ hσ hz
    rw [← isLimitDiagram_faceSquareShapeIso_iff, ← Category.assoc]
    refine h _ ((isLimitDiagram_faceSquareShapeIso_iff σ).2 hσ) ?_
    change σ.app (op ⦋0⦌) (faceSquareShapeIso.hom.app (op ⦋0⦌) cospanSquareCorner) = z
    rw [faceSquareShapeIso_hom_corner, hz]
  · intro h q hq hz
    have hσ := (isLimitDiagram_iff_isPullbackSquare q).1 hq
    have h' := h _ hσ (by
      change q.app (op ⦋0⦌) (faceSquareShapeIso.inv.app (op ⦋0⦌) (squareShapeVertex 1 1)) = z
      rw [faceSquareShapeIso_inv_squareShapeVertex_one_one, hz])
    rw [← isLimitDiagram_faceSquareShapeIso_iff, Category.assoc, Iso.hom_inv_id_assoc] at h'
    exact h'

/-! ### Squares as edges of `Fun(Δ¹, C)` -/

private theorem simplicialJoinInl_horn22LeftConeIsoSquare :
    simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
        horn22LeftConeIsoSquare.hom ≫ squareIsoNerve.hom =
      stdZeroIsoNerveDiscretePUnit.hom ≫
        nerveMap (Join.inclLeft (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
        joinCospanNerveIsoSquare.hom := by
  dsimp only [horn22LeftConeIsoSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.prod_hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality,
    Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinInl _ _), nerveJoinIso_inl']

@[reassoc]
private theorem simplicialJoinInl_cospanConeProductIso :
    simplicialJoinInl (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
        cospanConeProductIso.hom =
      stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ squareTriangle 0 := by
  rw [← cospanConeProductIso_triangleZero, ← Category.assoc]
  congr 1
  unfold LeanFormalizations.Quasicategories.cospanConeTriangle
  change _ = stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 1).inv ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)
  rw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl, Category.assoc,
    Iso.hom_inv_id_assoc]
  exact ((LeanFormalizations.Quasicategories.simplicialJoinInl_naturality (𝟙 _) _).trans
    (Category.id_comp _)).symm

/-- The two models of the square shape `Δ⁰ ⋆ Λ²₂ ≅ Δ¹ ⊗ Δ¹` differ by the swap of the two
coordinates: `horn22LeftConeIsoSquare` sends `0 ↦ (1, 0)`, while `cospanConeProductIso`, used by
`arrowCoherentSquare`, sends `0 ↦ (0, 1)`. -/
theorem horn22LeftConeIsoSquare_hom_eq :
    horn22LeftConeIsoSquare.{u}.hom =
      cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
  apply (cancel_mono squareIsoNerve.{u}.hom).1
  apply nerve_poset_join_hom_ext
  · intro x
    have h1 := congrArg (fun f ↦ f.app (op ⦋0⦌) x) simplicialJoinInl_horn22LeftConeIsoSquare.{u}
    have h2 := congrArg (fun f ↦ (f ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
      squareIsoNerve.hom).app (op ⦋0⦌) x) simplicialJoinInl_cospanConeProductIso.{u}
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine ComposableArrows.ext₀ ?_
    refine Eq.trans (b := (⟨((0 : Fin 2), (0 : Fin 2))⟩ : SquarePoset.{u})) ?_ ?_
    · rfl
    · have hc : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋1⦌) ≫ squareTriangle.{u} 0 ≫
          (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = SSet.const (squareShapeVertex 0 0) := by
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl
      have hc' := congrArg (fun f ↦ ((f ≫ squareIsoNerve.hom).app (op ⦋0⦌) x).obj 0) hc
      simp only [Category.assoc] at hc'
      exact hc'.symm
  · intro y
    obtain ⟨y, hy⟩ := y
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    have h1 := congrArg (fun f ↦ f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩)
      simplicialJoinInr_horn22LeftConeIsoSquare.{u}
    refine h1.trans ?_
    -- the horn vertex as a vertex of one of the two edges of the horn
    have hedge : ∀ (leg : (Δ[1] : SSet.{u}) ⟶ (horn 2 (2 : Fin 3) : SSet.{u})) (j : Fin 2)
        (hj : leg.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = ⟨stdSimplex.obj₀Equiv.symm k, hy⟩)
        (a b : Fin 2)
        (hab : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ leg ≫
          productSquareCospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom = SSet.const (squareShapeVertex a b))
        (hval : ((horn22IsoNerveCospan.hom ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
          joinCospanNerveIsoSquare.hom).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩).obj 0 =
            ⟨(a, b)⟩),
        ((horn22IsoNerveCospan.hom ≫
          nerveMap (Join.inclRight (Discrete PUnit.{u + 1}) CospanPoset.{u}) ≫
          joinCospanNerveIsoSquare.hom).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩) =
        (simplicialJoinInr (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ≫
          (cospanConeProductIso.hom ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) ≫
            squareIsoNerve.hom).app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm k, hy⟩ := by
      intro leg j hj a b hab hval
      refine ComposableArrows.ext₀ (hval.trans ?_)
      have hc' := congrArg (fun f ↦ ((f ≫ squareIsoNerve.hom).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)).obj 0) hab
      simp only [Category.assoc] at hc'
      rw [← hj]
      exact hc'.symm
    fin_cases k
    · exact hedge SSet.horn₂₂.ι₀₂ 0 rfl 1 0 (by
        rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl) rfl
    · exact hedge SSet.horn₂₂.ι₁₂ 0 rfl 0 1 (by
        rw [← Category.assoc SSet.horn₂₂.ι₁₂, productSquareCospan_second]
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl) rfl
    · exact hedge SSet.horn₂₂.ι₀₂ 1 rfl 1 1 (by
        rw [← Category.assoc SSet.horn₂₂.ι₀₂, productSquareCospan_first]
        apply SSet.yonedaEquiv.injective
        apply prodStdSimplex.objEquiv.injective
        apply DFunLike.ext
        intro i
        fin_cases i
        rfl) rfl

/-- The square of an edge `F` of `Fun(Δ¹, C)` is its uncurried square `uncurry F`, read on
`Δ⁰ ⋆ Λ²₂` through `horn22LeftConeIsoSquare`. -/
theorem arrowCoherentSquare_eq_horn22LeftConeIsoSquare {C : SSet.{u}}
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    arrowCoherentSquare F = horn22LeftConeIsoSquare.hom ≫ uncurry F := by
  rw [arrowCoherentSquare_eq]
  exact (congrArg (· ≫ uncurry F) horn22LeftConeIsoSquare_hom_eq).symm

/-- **Cartesian edges of `Fun(Δ¹, C)` are pullback squares.** An edge `F` of `Fun(Δ¹, C)` is
Cartesian for target evaluation exactly when its square `uncurry F : Δ¹ ⊗ Δ¹ ⟶ C` is a pullback
square (HTT Lemma 6.1.1.1 in the form of HTT §4.4.2). -/
theorem isCartesianEdge_arrowTarget_iff_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsCartesianEdge (LeanFormalizations.Quasicategories.arrowEndpoint C 1) F ↔
      IsPullbackSquare (uncurry F) := by
  rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
  rfl

/-- An edge `F` of `Fun(Δ¹, C)` is Cartesian for target evaluation exactly when its square, read
on `Δ⁰ ⋆ N(FaceCospan)`, is a limit diagram. -/
theorem isCartesianEdge_arrowTarget_iff_isLimitDiagram_faceSquareShapeIso {C : SSet.{u}}
    [C.Quasicategory] (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :
    IsCartesianEdge (LeanFormalizations.Quasicategories.arrowEndpoint C 1) F ↔
      IsLimitDiagram (faceSquareShapeIso.hom ≫ uncurry F) := by
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, isLimitDiagram_faceSquareShapeIso_iff]

end

end HigherToposTheory
