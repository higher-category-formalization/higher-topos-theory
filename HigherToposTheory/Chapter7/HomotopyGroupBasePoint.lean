module

public import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
public import HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import HigherToposTheory.Chapter5.CompactFilteredLifts
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import all HigherToposTheory.Chapter7.EilenbergMacLaneClassification
import all HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# The base point of the homotopy groups and iterated loop objects

[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) defines the
homotopy group `πₙ(x)` of an object `x` of an ∞-topos as a pointed object of the slice over `x`: the
object is the `0`-truncation of the evaluation `x ^ Sⁿ ⟶ x`, and the point `id_x ⟶ πₙ(x)` comes from
the constant map `x ⟶ x ^ Sⁿ`. For a pointed object `v : 1 ⟶ x` the pullback of this pair along `v`
is a pointed object of `X`. We show that it is the `0`-truncation of `Ωⁿ x` with its base point, and
that this is natural in `v`. For Eilenberg-MacLane objects of degree `n` it is `Ωⁿ x`. This gives
clause (1) of [HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746)
with the functor `π₀`.

## Main definitions

- `IsEquivalentArrow f g`: two morphisms which are isomorphic as arrows of the homotopy category.
- `SlicePullback.arrow P σ`: the pullback of a morphism `σ` of a slice, as a morphism of `C`.
- `IsSphereHomotopyGroupFamily n k b`: the homotopy group `b : id_x ⟶ t` of an object `x` of
  `Fun(Z, C)`. Its values are the homotopy groups of Definition 6.5.1.1
  (`IsSphereHomotopyGroupFamily.isSphereHomotopyGroup`).
- `IsPointedHomotopyGroupFunctor n k G L`: the functor `L : Z ⟶ C_*` is the `n`-th homotopy group
  of `G : Z ⟶ C_*`, `G(z) = (1 ⟶ x(z))`: the pullback of `id_x ⟶ πₙ(x)` along the base points.

## Main results

- `isEquivalentArrow_constantPoint_iteratedLoopObject`: the pullback of the constant map
  `x ⟶ x ^ Sⁿ` along the base points is the base point of `Ωⁿ G`.
- `IsSphereHomotopyGroupFamily.exists_edge_basePointEdge` and
  `IsSphereHomotopyGroupFamily.isEquivalentArrow_iteratedLoopObject`: the pullback of
  `id_x ⟶ πₙ(x)` is the `0`-truncation of `Ωⁿ G`, and it is `Ωⁿ G` if all `x(z)` are `n`-truncated.
- `IsPointedHomotopyGroupFunctor.isEquivalentArrow_vertex`: the value of the functor `πₙ` at
  `v : 1 ⟶ x` is the pullback along `v` of any pair `id_x ⟶ πₙ(x)` as in Definition 6.5.1.1.
- `IsInfinityTopos.isPointedHomotopyGroupFunctor_eilenbergMacLaneIteratedLoop`: on `EM_n(X)` the
  functor `Ωⁿ` is `πₙ`. Every other functor `πₙ : EM_n(X) ⟶ EM_0(X)` is equivalent to it
  (`IsInfinityTopos.areHomotopic_eilenbergMacLaneIteratedLoop`).
- `IsInfinityTopos.isCategoricalEquivalence_homotopyGroupZero`: the functor `π₀` is an equivalence
  from `EM_0(X)` to the nerve of the category of pointed objects of `Disc X`.

The group structures of `πₙ(x)` and of `Ωⁿ x` are compared for `n ≥ 2`, on Eilenberg-MacLane objects,
in `HigherToposTheory.Chapter7.HomotopyGroupCommGrp`, and for `n = 1` in
`HigherToposTheory.Chapter7.HomotopyGroupGrp`.

## The proof

A map `v ⟶ πₙ(x)` in the slice over `x` contains more than its underlying map `1 ⟶ πₙ(x)` in the
homotopy category of `C`, so the point has to be followed through the slice. The pullback functor
`v^*` turns the constant map `x ⟶ x ^ Sⁿ` into a morphism between pullback squares. We form the same
squares in `Fun(Z, C_*)` over a zero object `o`. There the pullback of the constant map is a
morphism from a zero object to `o ×_G G ^ Sⁿ ≃ Ωⁿ G`, and the underlying morphism of `Fun(Z, C)` of
such a morphism is the base point of `Ωⁿ G`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Equivalent arrows -/

section Arrows

variable {C : SSet.{u}} {a b a' b' a'' b'' : C _⦋0⦌}

/-- Two morphisms `f : a ⟶ b` and `g : a' ⟶ b'` are *equivalent* if there are equivalences `a ≃ a'`
and `b ≃ b'` which form a commutative square with `f` and `g` in the homotopy category. -/
@[expose] def IsEquivalentArrow (f : Edge a b) (g : Edge a' b') : Prop :=
  ∃ (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk a')
    (j : HomotopyCategory.mk b ≅ HomotopyCategory.mk b'), homMk f ≫ j.hom = i.hom ≫ homMk g

namespace IsEquivalentArrow

variable {f : Edge a b} {g : Edge a' b'} {h : Edge a'' b''}

theorem of_edge_eq (h : f.edge = g.edge) : IsEquivalentArrow f g := by
  obtain rfl : a = a' := by rw [← f.src_eq, h, g.src_eq]
  obtain rfl : b = b' := by rw [← f.tgt_eq, h, g.tgt_eq]
  obtain rfl : f = g := Edge.ext h
  exact ⟨Iso.refl _, Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm⟩

theorem symm (H : IsEquivalentArrow f g) : IsEquivalentArrow g f := by
  obtain ⟨i, j, h⟩ := H
  exact ⟨i.symm, j.symm, by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]⟩

theorem trans (H : IsEquivalentArrow f g) (H' : IsEquivalentArrow g h) :
    IsEquivalentArrow f h := by
  obtain ⟨i, j, h₁⟩ := H
  obtain ⟨i', j', h₂⟩ := H'
  exact ⟨i ≪≫ i', j ≪≫ j', by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]⟩

/-- Functors preserve equivalences of arrows. -/
theorem map {D : SSet.{u}} (H : IsEquivalentArrow f g) (F : C ⟶ D) :
    IsEquivalentArrow (f.map F) (g.map F) := by
  obtain ⟨i, j, h⟩ := H
  exact ⟨(mapHomotopyCategory F).mapIso i, (mapHomotopyCategory F).mapIso j,
    ((mapHomotopyCategory F).map_comp _ _).symm.trans
      ((congrArg (mapHomotopyCategory F).map h).trans ((mapHomotopyCategory F).map_comp _ _))⟩

/-- Composition with an equivalence. -/
theorem of_comp_isIso {b₁ : C _⦋0⦌} {f₁ : Edge a b₁}
    (φ : HomotopyCategory.mk b ⟶ HomotopyCategory.mk b₁) [IsIso φ]
    (h : homMk f ≫ φ = homMk f₁) : IsEquivalentArrow f f₁ :=
  ⟨Iso.refl _, asIso φ, h.trans (Category.id_comp _).symm⟩

end IsEquivalentArrow

/-- **Base change of arrows.** Let `c : x ⟶ y` and `q : y ⟶ t` be morphisms and let `z : s ⟶ t` be
another one. If `l = s ×_t y`, then the base change of `c` along `l ⟶ y` is unique up to
equivalence if its source is a final object. -/
private theorem isEquivalentArrow_of_isPullbackSquare [C.Quasicategory]
    {S S' T T' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {l l' s s' t t' x x' y y' o o' : C _⦋0⦌}
    {p : Edge l s} {w : Edge l y} {z : Edge s t} {q : Edge y t}
    {p' : Edge l' s'} {w' : Edge l' y'} {z' : Edge s' t'} {q' : Edge y' t'}
    {m : Edge o x} {β : Edge o l} {c : Edge x y}
    {m' : Edge o' x'} {β' : Edge o' l'} {c' : Edge x' y'}
    (hS : IsPullbackSquare S) (hS' : IsPullbackSquare S') (hT' : IsPullbackSquare T')
    (h₁ : IsSquareWithSides S p w z q) (h₁' : IsSquareWithSides S' p' w' z' q')
    (h₂ : IsSquareWithSides T m β c w) (h₂' : IsSquareWithSides T' m' β' c' w')
    (hz : z.edge = z'.edge) (hq : q.edge = q'.edge) (hc : c.edge = c'.edge)
    (ho : IsFinal C o) (ho' : IsFinal C o') : IsEquivalentArrow β β' := by
  obtain rfl : s = s' := by rw [← z.src_eq, hz, z'.src_eq]
  obtain rfl : t = t' := by rw [← z.tgt_eq, hz, z'.tgt_eq]
  obtain rfl : y = y' := by rw [← q.src_eq, hq, q'.src_eq]
  obtain rfl : x = x' := by rw [← c.src_eq, hc, c'.src_eq]
  obtain rfl := Edge.ext hz
  obtain rfl := Edge.ext hq
  obtain rfl := Edge.ext hc
  obtain ⟨j, -, hj⟩ := exists_iso_of_two_pullbackSquares hS hS' h₁.left.symm h₁.top.symm
    h₁.bottom.symm h₁.right.symm h₁'.left.symm h₁'.top.symm h₁'.bottom.symm h₁'.right.symm
  obtain ⟨χ, -, hχ⟩ := hT'.exists_hom h₂'.left h₂'.top h₂'.bottom h₂'.right (homMk m)
    (homMk β ≫ j.hom) (by
      rw [Category.assoc, ← hj]
      exact homMk_comp_eq_of_square h₂.left h₂.top h₂.bottom h₂.right)
  have := isIso_of_isFinal ho ho' χ
  exact ⟨asIso χ, j, hχ.symm⟩

end Arrows

/-! ### Pullback of morphisms of slices -/

section Pullback

variable {C : SSet.{u}} {s t : C _⦋0⦌} {z : Edge s t}

/-- The pullback of a morphism `σ : a ⟶ b` of the slice over `t` along `z : s ⟶ t`, as a morphism
`s ×_t a ⟶ s ×_t b` of `C`. -/
@[expose] def SlicePullback.arrow
    (P : SlicePullback (SSet.const s) (SSet.const t) (SSet.yonedaEquiv.symm z.edge))
    {a b : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (σ : Edge a b) :
    Edge ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) a))
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) b)) :=
  (σ.map P.functor).map (simplicialOvercategoryProjection _)

variable (P : SlicePullback (SSet.const s) (SSet.const t) (SSet.yonedaEquiv.symm z.edge))

private theorem SlicePullback.isSquareWithSides_morphismSquare
    {a b : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (σ : Edge a b) :
    IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm σ.edge)) (P.edge a) (P.arrow σ)
      (σ.map (simplicialOvercategoryProjection _)) (P.edge b) :=
  ⟨P.yonedaEquiv_symm_edge_source σ, P.yonedaEquiv_symm_map_functor σ,
    P.yonedaEquiv_symm_map_projection σ, P.yonedaEquiv_symm_edge_target σ⟩

private theorem SlicePullback.isSquareWithSides_objectSquare
    (a : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    IsSquareWithSides (P.objectSquare a) (overVertexEdgeStruct s (P.functor.app (op ⦋0⦌) a))
      (P.edge a) z (overVertexEdgeStruct t a) :=
  ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor a, (P.objectSquare_zero a).symm,
    (P.objectSquare_one a).symm, P.yonedaEquiv_symm_overVertexEdgeStruct a⟩

/-- The pullback of the final object `id_t` of the slice over `t` along `s ⟶ t` is `s`. -/
theorem SlicePullback.isFinal_functor_id [C.Quasicategory] (hs : IsFinal C s) :
    IsFinal C ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id t)))) := by
  have h := SliceClassification.isIso_top_of_isPullbackSquare
    (P.isSquareWithSides_objectSquare (overcategoryVertex (Edge.id t))).swapSelfProduct
    ((isPullbackSquare_swap _).2 (P.isPullbackSquare_objectSquare _))
    (isIso_homMk_of_edge_eq (Edge.id t) _ (overVertexEdgeStruct_overcategoryVertex _).symm
      (by rw [HomotopyCategory.homMk_id]; infer_instance))
  exact isFinal_of_nonempty_iso hs ⟨(asIso (homMk (overVertexEdgeStruct s _))).symm⟩

theorem SlicePullback.homMk_arrow_comp
    {a b c : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} {σ : Edge a b}
    {τ : Edge b c} {ρ : Edge a c} (h : homMk σ ≫ homMk τ = homMk ρ) :
    homMk (P.arrow σ) ≫ homMk (P.arrow τ) = homMk (P.arrow ρ) := by
  let F := mapHomotopyCategory P.functor ⋙ mapHomotopyCategory (simplicialOvercategoryProjection _)
  exact (F.map_comp (homMk σ) (homMk τ)).symm.trans (congrArg F.map h)

/-- **Functors and pullbacks of arrows.** Let `F : C ⟶ D` be a functor which preserves pullback
squares. The image under `F` of the pullback of a morphism `σ` of the slice over `t` along `s ⟶ t`
is the pullback of `F σ` along `F s ⟶ F t`. The source of `σ` is assumed to be `id_t`, and `s` and
`F s` to be final. -/
theorem SlicePullback.isEquivalentArrow_map {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D)
    (hF : ∀ S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare S → IsPullbackSquare (S ≫ F))
    (hs : IsFinal C s) {s' t' : D _⦋0⦌} (hs' : IsFinal D s') {z' : Edge s' t'}
    (hz : (z.map F).edge = z'.edge)
    (P' : SlicePullback (SSet.const s') (SSet.const t') (SSet.yonedaEquiv.symm z'.edge))
    {b : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b' : (simplicialOvercategory (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id t)) b) (σ' : Edge (overcategoryVertex (Edge.id t')) b')
    (hb : ((overVertexEdgeStruct t b).map F).edge = (overVertexEdgeStruct t' b').edge)
    (hσ : ((σ.map (simplicialOvercategoryProjection _)).map F).edge =
      (σ'.map (simplicialOvercategoryProjection _)).edge) :
    IsEquivalentArrow ((P.arrow σ).map F) (P'.arrow σ') := by
  have ho := P.isFinal_functor_id hs
  obtain ⟨i, -⟩ : ∃ i : HomotopyCategory.mk s ≅ _, True :=
    ⟨(((SimplicialMap.isHFinal_iff_isFinal _).2 hs).isTerminal_homotopyCategory.some).uniqueUpToIso
      ((SimplicialMap.isHFinal_iff_isFinal _).2 ho).isTerminal_homotopyCategory.some, trivial⟩
  have hFs : IsFinal D (F.app (op ⦋0⦌) s) := by
    rwa [show F.app (op ⦋0⦌) s = s' by rw [← (z.map F).src_eq, hz, z'.src_eq]]
  exact isEquivalentArrow_of_isPullbackSquare (hF _ (P.isPullbackSquare_objectSquare b))
    (P'.isPullbackSquare_objectSquare b') (P'.isPullbackSquare_morphismSquare _)
    ((P.isSquareWithSides_objectSquare b).map' F) (P'.isSquareWithSides_objectSquare b')
    ((P.isSquareWithSides_morphismSquare σ).map' F) (P'.isSquareWithSides_morphismSquare σ')
    hz hb hσ (isFinal_of_nonempty_iso hFs ⟨(mapHomotopyCategory F).mapIso i⟩)
    (P'.isFinal_functor_id hs')

/-- The same for the functor of slices `C_{/t} ⟶ D_{/F t}` induced by `F`. -/
theorem SlicePullback.isEquivalentArrow_map_pointSliceMap {D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (F : C ⟶ D)
    (hF : ∀ S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsPullbackSquare S → IsPullbackSquare (S ≫ F))
    (hs : IsFinal C s) {s' : D _⦋0⦌} (hs' : IsFinal D s') {z' : Edge s' (F.app (op ⦋0⦌) t)}
    (hz : (z.map F).edge = z'.edge)
    (P' : SlicePullback (SSet.const s') (SSet.const (F.app (op ⦋0⦌) t))
      (SSet.yonedaEquiv.symm z'.edge))
    {b : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b' : (simplicialOvercategory
      (SSet.const (F.app (op ⦋0⦌) t) : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌}
    (σ : Edge (overcategoryVertex (Edge.id t)) b)
    (σ' : Edge (overcategoryVertex (Edge.id (F.app (op ⦋0⦌) t))) b')
    (hσ : (σ.map (pointSliceMap F t)).edge = σ'.edge) :
    IsEquivalentArrow ((P.arrow σ).map F) (P'.arrow σ') := by
  have hb : b' = (pointSliceMap F t).app (op ⦋0⦌) b := by
    rw [← σ'.tgt_eq, ← hσ, (σ.map _).tgt_eq]
  refine P.isEquivalentArrow_map F hF hs hs' hz P' σ σ' ?_ ?_
  · rw [hb]
    obtain ⟨a, ev, rfl⟩ : ∃ (a : _) (ev : Edge a t), b = overcategoryVertex ev :=
      ⟨_, _, (overcategoryVertex_overVertexEdgeStruct _ _).symm⟩
    rw [pointSliceMap_overcategoryVertex, overVertexEdgeStruct_overcategoryVertex]
    exact congrArg (F.app (op ⦋1⦌)) (overVertexEdgeStruct_overcategoryVertex ev)
  · refine Eq.trans ?_ (congrArg ((simplicialOvercategoryProjection _).app (op ⦋1⦌)) hσ)
    exact (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F t) (op ⦋1⦌))
      σ.edge).symm

end Pullback

/-! ### The base point of a pointed object of `Fun(Z, C_*)` -/

section BasePointNaturality

variable {C : SSet.{u}} {Z : SSet.{u}}

/-- The square of base points of a morphism of `Fun(Z, C_*)`. -/
private def basePointSquare (β : (Δ[1] : SSet.{u}) ⟶ (ihom Z).obj (pointedObjects C : SSet.{u})) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C :=
  curry (lift (snd Z _ ≫ snd _ _) (lift (fst Z _) (snd Z _ ≫ fst _ _) ≫ uncurry β) ≫
    uncurry (pointedObjects C).ι)

private theorem basePointSquare_horizontal
    (β : (Δ[1] : SSet.{u}) ⟶ (ihom Z).obj (pointedObjects C : SSet.{u})) (i : Fin 2) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ basePointSquare β =
      β ≫ (ihom Z).map ((pointedObjects C).ι ≫ arrowEndpoint C i) := by
  have h : (pointedObjects C).ι ≫ arrowEndpoint C i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ uncurry (pointedObjects C).ι :=
    comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) (pointedObjects C).ι
  apply uncurry_injective
  rw [uncurry_natural_left, basePointSquare, uncurry_curry, uncurry_natural_right, h,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry (pointedObjects C).ι) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.comp_const]
  · simp only [Category.assoc, lift_snd, Category.comp_id]
    rw [← Category.assoc]
    refine (congrArg (· ≫ uncurry β) ?_).trans (Category.id_comp _)
    apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem basePointSquare_vertical
    (β : (Δ[1] : SSet.{u}) ⟶ (ihom Z).obj (pointedObjects C : SSet.{u})) (i : Fin 2)
    (G : Z ⟶ (pointedObjects C : SSet.{u}))
    (h : SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ β = (SSet.const
      (functionSpaceVertexEquiv Z _ G) : (Δ[1] : SSet.{u}) ⟶ _)) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ basePointSquare β =
      SSet.yonedaEquiv.symm (basePointEdge G).edge := by
  have h' : uncurry (SSet.const (functionSpaceVertexEquiv Z _ G) :
      (Δ[1] : SSet.{u}) ⟶ (ihom Z).obj (pointedObjects C : SSet.{u})) = fst Z _ ≫ G := by
    rw [← LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint G,
      LeanFormalizations.Quasicategories.functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
  apply uncurry_injective
  rw [uncurry_natural_left, basePointSquare, uncurry_curry, basePointEdge]
  change _ = uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (SliceClassification.swapFamily (G ≫ (pointedObjects C).ι))))
  rw [Equiv.symm_apply_apply, SliceClassification.swapFamily, uncurry_curry, uncurry_natural_left,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry (pointedObjects C).ι) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · have h₁ : Z ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫
        lift (fst Z _) (snd Z _ ≫ fst _ _) = Z ◁ SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, lift_snd, ← Category.assoc, h₁, ← uncurry_natural_left, h, h']
    simp

/-- Let `β : o ⟶ L` be a morphism of `Fun(Z, C_*)` from a functor `o` with final values. The
morphism of `Fun(Z, C)` underlying `β` is equivalent to the base point of `L`. -/
private theorem isEquivalentArrow_basePointEdge [C.Quasicategory]
    {o : ((ihom Z).obj (pointedObjects C : SSet.{u})) _⦋0⦌} {L : Z ⟶ (pointedObjects C : SSet.{u})}
    (ho : ∀ z : Z _⦋0⦌, IsFinal _ ((evalAtVertex z _).app (op ⦋0⦌) o))
    (β : Edge o (functionSpaceVertexEquiv Z _ L)) :
    IsEquivalentArrow (β.map ((ihom Z).map (pointedObjectsTarget C))) (basePointEdge L) := by
  obtain ⟨O, rfl⟩ := (functionSpaceVertexEquiv Z _).surjective o
  let β' := SSet.yonedaEquiv.symm β.edge
  let S := basePointSquare β'
  have hS := isSquareWithSides_square S
  have h₀ : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ β' = (SSet.const
      (functionSpaceVertexEquiv Z _ O) : (Δ[1] : SSet.{u}) ⟶ _) := by
    have h := β.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    rw [SSet.const_comp]
    exact congrArg SSet.const ((SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)))
  have h₁ : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ β' = (SSet.const
      (functionSpaceVertexEquiv Z _ L) : (Δ[1] : SSet.{u}) ⟶ _) := by
    have h := β.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    rw [SSet.const_comp]
    exact congrArg SSet.const ((SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)))
  have htop : (cechSquareVertical S 0).edge = (basePointEdge O).edge := by
    apply SSet.yonedaEquiv.symm.injective
    exact hS.top.trans (basePointSquare_vertical β' 0 O h₀)
  have hbot : (cechSquareVertical S 1).edge = (basePointEdge L).edge := by
    apply SSet.yonedaEquiv.symm.injective
    exact hS.bottom.trans (basePointSquare_vertical β' 1 L h₁)
  have hright : (cechSquareHorizontal S 1).edge =
      (β.map ((ihom Z).map (pointedObjectsTarget C))).edge := by
    apply SSet.yonedaEquiv.symm.injective
    refine (hS.right.trans (basePointSquare_horizontal β' 1)).trans ?_
    exact SSet.yonedaEquiv_symm_comp _ _
  have hsource (G : Z ⟶ (pointedObjects C : SSet.{u})) : IsFinal ((ihom Z).obj C)
      (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0)) :=
    SliceClassification.isFinal_functor_of_pointwise fun z ↦ by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
  have htarget : IsFinal ((ihom Z).obj C)
      (functionSpaceVertexEquiv Z C (O ≫ pointedObjectsTarget C)) :=
    SliceClassification.isFinal_functor_of_pointwise fun z ↦ by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      have h := ho z
      rw [evalAtVertex_app_functionSpaceVertexEquiv] at h
      exact (isFinal_pointedObjects_iff _).1 h
  have key : IsEquivalentArrow (cechSquareHorizontal S 1) (cechSquareVertical S 1) := by
    have hv : squareVertex S 0 0 = _ := (cechSquareVertical S 0).src_eq.symm.trans
      ((congrArg (((ihom Z).obj C).δ 1) htop).trans (basePointEdge O).src_eq)
    have hw : squareVertex S 0 1 = _ := (cechSquareVertical S 0).tgt_eq.symm.trans
      ((congrArg (((ihom Z).obj C).δ 0) htop).trans (basePointEdge O).tgt_eq)
    have hx : squareVertex S 1 0 = _ := (cechSquareVertical S 1).src_eq.symm.trans
      ((congrArg (((ihom Z).obj C).δ 1) hbot).trans (basePointEdge L).src_eq)
    have := isIso_of_isFinal (hv ▸ hsource O) (hw ▸ htarget) (homMk (cechSquareVertical S 0))
    have := isIso_of_isFinal (hv ▸ hsource O) (hx ▸ hsource L) (homMk (cechSquareHorizontal S 0))
    refine ⟨(asIso (homMk (cechSquareVertical S 0))).symm ≪≫
      asIso (homMk (cechSquareHorizontal S 0)), Iso.refl _, ?_⟩
    rw [Iso.refl_hom, Category.comp_id, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
      Category.assoc, IsIso.eq_inv_comp]
    exact (homMk_comp_eq_of_square hS.left hS.top hS.bottom hS.right).symm
  exact ((IsEquivalentArrow.of_edge_eq hright.symm).trans key).trans (.of_edge_eq hbot)

end BasePointNaturality

/-! ### Constant maps to sphere cotensors -/

section Sphere

/-- The constant map `x ⟶ x ^ Sⁿ`, as a morphism of the slice over `x`, does not depend on the
limit cone or on the vertex of the sphere. -/
theorem IsConstantConeMorphism.exists_iso_constantPoint_boundary {C : SSet.{u}} [C.Quasicategory]
    {x : C _⦋0⦌} {n : ℕ} {q q' : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    {κ κ' : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (h : IsConstantConeMorphism x q κ) (hlim : IsLimitDiagram q)
    (h' : IsConstantConeMorphism x q' κ') (hlim' : IsLimitDiagram q')
    (k k' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
    ∃ i : HomotopyCategory.mk (cotensorEvaluation q h.inr_comp_target k) ≅
        HomotopyCategory.mk (cotensorEvaluation q' h'.inr_comp_target k'),
      homMk (h.constantPoint k) ≫ i.hom = homMk (h'.constantPoint k') := by
  cases n with
  | zero =>
    obtain ⟨g, rfl⟩ := exists_iso_boundary_one k' k
    obtain ⟨i, hi⟩ := (h.precomp g.hom).exists_iso_constantPoint
      (hlim.precomp_of_weakEquivalence h.inr_comp_target g.hom
        (simplicialGeometricWeakEquivalences.of_isIso _)) h' hlim' k'
    have hs : cotensorEvaluation _ (h.precomp g.hom).inr_comp_target k' =
        cotensorEvaluation q h.inr_comp_target (g.hom.app (op ⦋0⦌) k') := by
      rw [← ((h.precomp g.hom).constantPoint k').tgt_eq, h.precomp_constantPoint_edge,
        (h.constantPoint _).tgt_eq]
    exact homMk_comp_of_edge_eq (h.precomp_constantPoint_edge g.hom k') rfl i hi
  | succ n =>
    have key {k k' : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌} (e : Edge k k') :=
      h.exists_iso_constantPoint_of_edge e
    obtain hk | hk := le_total (stdSimplex.obj₀Equiv k.1) (stdSimplex.obj₀Equiv k'.1)
    · obtain ⟨e⟩ := nonempty_edge_boundary k k' hk
      obtain ⟨i, hi⟩ := key e
      obtain ⟨j, hj⟩ := h.exists_iso_constantPoint hlim h' hlim' k'
      exact ⟨i ≪≫ j, by rw [Iso.trans_hom, ← Category.assoc, hi, hj]⟩
    · obtain ⟨e⟩ := nonempty_edge_boundary k' k hk
      obtain ⟨i, hi⟩ := key e
      obtain ⟨j, hj⟩ := h.exists_iso_constantPoint hlim h' hlim' k'
      exact ⟨i.symm ≪≫ j, by rw [Iso.trans_hom, ← hi, Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id_assoc, hj]⟩

end Sphere

section Loops

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- Two morphisms `id_t ⟶ b` and `id_t ⟶ b'` of the slice over `t` which differ by an equivalence
`b ≃ b'` have equivalent pullbacks. -/
private theorem SlicePullback.isEquivalentArrow_of_iso {D : SSet.{u}} {s t : D _⦋0⦌} {z : Edge s t}
    (P : SlicePullback (SSet.const s) (SSet.const t) (SSet.yonedaEquiv.symm z.edge))
    {a b b' : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌}
    {σ : Edge a b} {σ' : Edge a b'} (i : HomotopyCategory.mk b ≅ HomotopyCategory.mk b')
    (h : homMk σ ≫ i.hom = homMk σ') : IsEquivalentArrow (P.arrow σ) (P.arrow σ') := by
  let F := mapHomotopyCategory P.functor ⋙ mapHomotopyCategory (simplicialOvercategoryProjection _)
  exact ⟨Iso.refl _, F.mapIso i, ((F.map_comp (homMk σ) i.hom).symm.trans
    (congrArg F.map h)).trans (Category.id_comp _).symm⟩

/-- The evaluation of a cotensor at a vertex, as an edge. -/
private theorem isCotensorEvaluation_overVertexEdgeStruct {D S : SSet.{u}} {x : D _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ D} (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) (k : S _⦋0⦌) :
    IsCotensorEvaluation k (overVertexEdgeStruct x (cotensorEvaluation q hq k)) := by
  obtain ⟨ev, hev⟩ := exists_edge_cotensorEvaluation q hq k
  refine ⟨q, hq, hlim, ?_⟩
  rw [cotensorEvaluation_eq_overcategoryVertex hq hev, overVertexEdgeStruct_overcategoryVertex, hev]

/-- The pullback of the evaluation `x ^ Sⁿ ⟶ x` along the base points, with the point given by the
constant map `x ⟶ x ^ Sⁿ`. The object `x` is given up to equality. -/
private theorem isEquivalentArrow_constantPoint_aux
    {hL : GroupoidResolution.HasZeroTruncationLimits C} (hC : AdmitsFiniteColimits C.op) (n : ℕ)
    (G : Z ⟶ (pointedObjects C : SSet.{u})) {s x : ((ihom Z).obj C) _⦋0⦌}
    (hx : ((ihom Z).map (pointedObjectsTarget C)).app (op ⦋0⦌) (functionSpaceVertexEquiv Z _ G) = x)
    {z : Edge s x} (hz : z.edge = (basePointEdge G).edge) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    (h : IsConstantConeMorphism x q κ) (hlim : IsLimitDiagram q)
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm z.edge)) :
    IsEquivalentArrow (P.arrow (h.constantPoint k))
      (basePointEdge (G ≫ iteratedLoopObject C hL n)) := by
  subst hx
  let U := (ihom Z).map (pointedObjectsTarget C)
  have hU (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj (pointedObjects C : SSet.{u}))
      (hS : IsPullbackSquare S) : IsPullbackSquare (S ≫ U) :=
    isPullbackSquare_comp_map_target hC hS
  let S := loopSquare C hL ≫ (pre G).app _
  let v := functionSpaceVertexEquiv Z (pointedObjects C : SSet.{u}) G
  have h₁ : squareVertex S 1 1 = v := squareVertex_comp_pre_one_one G
  let e : Edge (squareVertex S 1 0) v := (cechSquareVertical S 1).ofEq rfl h₁
  have he : (e.map U).edge = z.edge := by
    rw [hz]
    change U.app (op ⦋1⦌) (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, ← SliceClassification.swapFamily_pre, ← loopSquare_side (hL := hL)]
    simp only [S, U, Category.assoc, NatTrans.naturality]
  have ho : IsZeroObject _ (squareVertex S 1 0) := isZeroObject_squareVertex_comp_pre hC G
  have ho' (z : Z _⦋0⦌) := isFinal_squareVertex_comp_pre (hL := hL) G loopShape_sqVertex_one_zero z
  obtain ⟨q₁, hq₁, hlim₁⟩ := exists_isLimitDiagram_functor_pointedObjects hC Z
    (∂Δ[n + 1] : SSet.{u}) (SSet.const v)
  obtain ⟨κ₁, h₁'⟩ := hlim₁.exists_isConstantConeMorphism hq₁
  obtain ⟨Q⟩ := nonempty_slicePullback (isCartesianFibration_functor_pointedObjects hC Z) e
  let c := h₁'.constantPoint (suspensionPoint n)
  have hs : IsFinal ((ihom Z).obj C) s :=
    SliceClassification.isFinal_functor_of_pointwise fun w ↦ by
      have hw : s =
          functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0) := by
        rw [← z.src_eq, hz, (basePointEdge G).src_eq]
      rw [hw, evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) w).2
  -- The comparison of the two pullbacks.
  have hlim₂ := isLimitDiagram_comp_map_target hC hlim₁
  obtain ⟨i, hi⟩ :=
    h.exists_iso_constantPoint_boundary hlim (h₁'.comp U) hlim₂ k (suspensionPoint n)
  have H₁ : IsEquivalentArrow ((Q.arrow c).map U)
      (P.arrow ((h₁'.comp U).constantPoint (suspensionPoint n))) := by
    have hc := h₁'.comp_constantPoint_edge U (suspensionPoint n)
    exact Q.isEquivalentArrow_map_pointSliceMap U hU ho.2 hs he P c _ hc.symm
  -- The pullback in `Fun(Z, C_*)` is `Ωⁿ G`.
  have hF : IsPullbackObject (homMk e) (homMk (overVertexEdgeStruct v
      (cotensorEvaluation q₁ hq₁ (suspensionPoint n)))) _ :=
    (Q.isPullbackSquare_objectSquare _).isPullbackObject (Q.isSquareWithSides_objectSquare _)
  obtain ⟨j⟩ := nonempty_iso_iteratedLoopObject hL hC n G ho
    (isCotensorEvaluation_overVertexEdgeStruct hq₁ hlim₁ _) hF
  obtain ⟨β, hβ⟩ := exists_edge_homMk' (homMk (Q.arrow c) ≫ j.hom)
  have H₂ := (IsEquivalentArrow.of_comp_isIso (f := Q.arrow c) j.hom hβ.symm).map U
  have hfin := Q.isFinal_functor_id ho.2
  obtain ⟨t₁⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ho.2).isTerminal_homotopyCategory
  obtain ⟨t₂⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin).isTerminal_homotopyCategory
  have H₃ := isEquivalentArrow_basePointEdge (fun w ↦ isFinal_of_nonempty_iso (ho' w)
    ⟨(mapHomotopyCategory (evalAtVertex w _)).mapIso (t₁.uniqueUpToIso t₂)⟩) β
  exact ((P.isEquivalentArrow_of_iso i hi).trans H₁.symm).trans (H₂.trans H₃)

/-- **The base point of the iterated loop object.** Let `G : Z ⟶ C_*` be a functor,
`G(z) = (1 ⟶ x(z))`. In the slice of `Fun(Z, C)` over `x`, consider the evaluation `x ^ Sⁿ ⟶ x` at a
vertex `k` of the sphere and its point `id_x ⟶ x ^ Sⁿ` given by the constant maps. The pullback of
this pointed object along the base points `1 ⟶ x` is the pointed object `Ωⁿ G`. -/
theorem isEquivalentArrow_constantPoint_iteratedLoopObject
    {hL : GroupoidResolution.HasZeroTruncationLimits C} (hC : AdmitsFiniteColimits C.op) (n : ℕ)
    (G : Z ⟶ (pointedObjects C : SSet.{u})) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Z).obj C}
    (h : IsConstantConeMorphism (functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C)) q κ)
    (hlim : IsLimitDiagram q)
    (P : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm (basePointEdge G).edge)) :
    IsEquivalentArrow (P.arrow (h.constantPoint k))
      (basePointEdge (G ≫ iteratedLoopObject C hL n)) :=
  isEquivalentArrow_constantPoint_aux hC n G (functionSpaceVertexEquiv_post _ _) rfl k h hlim P

end Loops

/-! ### Equivalent functors to pointed objects -/

section Homotopic

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- Two functors `Z ⟶ C_*` are equivalent if their base points are equivalent as morphisms of
`Fun(Z, C)`. -/
theorem areHomotopic_of_isEquivalentArrow_basePointEdge {L L' : Z ⟶ (pointedObjects C : SSet.{u})}
    (h : IsEquivalentArrow (basePointEdge L) (basePointEdge L')) : AreHomotopic L L' := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨ei, hi⟩ := exists_edge_homMk' i.hom
  obtain ⟨ej, hj⟩ := exists_edge_homMk' j.hom
  obtain ⟨s, hs⟩ := SliceClassification.exists_square_of_comp_eq (basePointEdge L) ei ej
    (basePointEdge L') (by rw [hi, hj, h])
  obtain ⟨v₀, v₁, F, -, h₀, hi', hj', h₁⟩ := exists_edge_of_square hs.left hs.top hs.bottom hs.right
  have key (M : Z ⟶ (pointedObjects C : SSet.{u}))
      {v : ((ihom (Δ[1] : SSet.{u})).obj ((ihom Z).obj C)) _⦋0⦌}
      (hv : (basePointEdge M).edge = (arrowVertexEdge v).edge) :
      functionSpaceVertexEquiv _ _ (SliceClassification.swapFamily (M ≫ (pointedObjects C).ι)) =
        v := by
    obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective v
    rw [arrowVertexEdge_functionSpaceVertex] at hv
    exact congrArg _ (SSet.yonedaEquiv.injective hv)
  obtain rfl := key L h₀
  obtain rfl := key L' h₁
  have hF : IsIso (homMk F) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff F).2
      fun a ↦ ?_
    obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    match m with
    | 0 => exact isIso_homMk_of_edge_eq ei _ hi' (hi ▸ inferInstance)
    | 1 => exact isIso_homMk_of_edge_eq ej _ hj' (hj ▸ inferInstance)
  have H := SliceClassification.areHomotopic_swapFamily
    ((areHomotopic_iff_nonempty_iso _ _).2 ⟨asIso (homMk F)⟩)
  rw [SliceClassification.swapFamily_swapFamily, SliceClassification.swapFamily_swapFamily] at H
  exact SliceClassification.areHomotopic_of_comp_fullSubcategory_ι
    ⟨_, pointedObjects_eq_fullSubcategory C⟩ H

end Homotopic

/-! ### The homotopy group functor with its base point -/

section HomotopyGroup

variable {C : SSet.{u}} [C.Quasicategory] {Z : SSet.{u}}

/-- **Homotopy groups in families.** Let `x : Z ⟶ C` be a functor, an object of `Fun(Z, C)`. The
pair `(t, b)` is the homotopy group `πₙ(x)` in the slice of `Fun(Z, C)` over `x`: there is a
factorization `x ^ Sⁿ ⟶ t ⟶ x` of the evaluation at `k`, whose values at every `z` are a
`1`-connective and a `0`-truncated morphism, and `b : id_x ⟶ t` comes from the constant maps
`x ⟶ x ^ Sⁿ`. The values at the vertices of `Z` are the homotopy groups of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), see
`IsSphereHomotopyGroupFamily.isSphereHomotopyGroup`. -/
@[expose] def IsSphereHomotopyGroupFamily (n : ℕ) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {x : ((ihom Z).obj C) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) t) : Prop :=
  ∃ (q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Z).obj C)
    (κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom Z).obj C)
    (h : IsConstantConeMorphism x q κ), IsLimitDiagram q ∧
      ∃ τ : Edge (cotensorEvaluation q h.inr_comp_target k) t,
        homMk (h.constantPoint k) ≫ homMk τ = homMk b ∧
        (∀ z, IsNConnective 1
          ((τ.map (simplicialOvercategoryProjection _)).map (evalAtVertex z C))) ∧
        ∀ z, IsTruncatedMorphism 0 ((overVertexEdgeStruct x t).map (evalAtVertex z C))

/-- **The homotopy group functor `πₙ` on pointed objects.** Let `G : Z ⟶ C_*` be a functor,
`G(z) = (1 ⟶ x(z))`. The functor `L : Z ⟶ C_*` *is the `n`-th homotopy group of* `G` *with its base
point* if it is the pullback along the base points `1 ⟶ x` of the homotopy group
`id_x ⟶ πₙ(x)`, a pointed object of the slice of `Fun(Z, C)` over `x`. -/
@[expose] def IsPointedHomotopyGroupFunctor (n : ℕ) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    (G L : Z ⟶ (pointedObjects C : SSet.{u})) : Prop :=
  ∃ (t : (simplicialOvercategory (SSet.const (functionSpaceVertexEquiv Z C
      (G ≫ pointedObjectsTarget C)) : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌)
    (b : Edge (overcategoryVertex (Edge.id _)) t), IsSphereHomotopyGroupFamily n k b ∧
      ∃ P : SlicePullback (SSet.const _) (SSet.const _)
        (SSet.yonedaEquiv.symm (basePointEdge G).edge),
        IsEquivalentArrow (basePointEdge L) (P.arrow b)

private theorem comp_inv_comp_eq {D : Type*} [Category D] {a a' b b' c : D} {f : a ⟶ b}
    {g : a' ⟶ b'} {i : a ≅ a'} {j : b ≅ b'} {τ : b ⟶ c} {h : a ⟶ c} (hτ : f ≫ τ = h)
    (H : f ≫ j.hom = i.hom ≫ g) : g ≫ j.inv ≫ τ = i.symm.hom ≫ h := by
  rw [← hτ, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← H, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- The sources `z ↦ 1` of the base points form a final object of `Fun(Z, C)`. -/
private theorem isFinal_basePointEdge_source (G : Z ⟶ (pointedObjects C : SSet.{u})) :
    IsFinal ((ihom Z).obj C)
      (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0)) :=
  SliceClassification.isFinal_functor_of_pointwise fun z ↦ by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2

namespace IsSphereHomotopyGroupFamily

variable {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}

/-- **The values are the homotopy groups of Definition 6.5.1.1.** -/
theorem isSphereHomotopyGroup {x : ((ihom Z).obj C) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroupFamily n k b)
    (hC : ConnectivityAmbient C) (z : Z _⦋0⦌) :
    IsSphereHomotopyGroup n k ((b.map (pointSliceMap (evalAtVertex z C) x)).ofEq
      ((pointSliceMap_overcategoryVertex _ _).trans
        (congrArg overcategoryVertex (Edge.map_id x _))) rfl) := by
  obtain ⟨q, κ, h, hlim, τ, hτb, hτ, hq⟩ := hb
  let F := evalAtVertex z C
  let : (simplicialOvercategory
      (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hs : (pointSliceMap F x).app (op ⦋0⦌) (cotensorEvaluation q h.inr_comp_target k) =
      cotensorEvaluation (q ≫ F) (h.comp F).inr_comp_target k := by
    rw [← ((h.comp F).constantPoint k).tgt_eq, h.comp_constantPoint_edge,
      ((h.constantPoint k).map _).tgt_eq]
  have hlim' := (isLimitDiagram_functor_iff q fun z ↦
    exists_isLimitDiagram_of_admitsFiniteColimits_op hC.admitsFiniteColimits_op
      (∂Δ[n + 1] : SSet.{u}) _).1 hlim z
  let σ := (τ.map (pointSliceMap F x)).ofEq hs rfl
  have hσ₁ : IsNConnective (connectivityDegreeOfInt (0 + 1))
      (σ.map (simplicialOvercategoryProjection _)) := by
    refine (isNConnective_iff_of_edge_eq ?_ _).1 (hτ z)
    exact (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F x) (op ⦋1⦌))
      τ.edge).symm
  have ht : IsTruncatedObject 0 ((pointSliceMap F x).app (op ⦋0⦌) t) := by
    rw [← overcategoryVertex_overVertexEdgeStruct x t, pointSliceMap_overcategoryVertex]
    exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1 (hq z)
  refine ⟨q ≫ F, κ ≫ F, h.comp F, hlim', σ,
    (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ σ).2
      ⟨ht, fun _ hz ↦ hC.isIso_nativePrecomposition_overcategory σ hσ₁ hz⟩, ?_⟩
  have key {D : SSet.{u}} {a a' b₁ b₁' c₁ : D _⦋0⦌} {f : Edge a b₁} {g : Edge b₁ c₁} {e : Edge a c₁}
      {f' : Edge a' b₁'} (ha : a = a') (hb : b₁ = b₁') (hf : f'.edge = f.edge)
      (H : homMk f ≫ homMk g = homMk e) :
      homMk f' ≫ homMk (g.ofEq hb rfl) = homMk (e.ofEq ha rfl) := by
    subst ha hb
    rw [Edge.ext hf]
    exact H
  exact key _ hs (h.comp_constantPoint_edge F k)
    (((mapHomotopyCategory (pointSliceMap F x)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (pointSliceMap F x)).map hτb))

variable {G : Z ⟶ (pointedObjects C : SSet.{u})}
  {t : (simplicialOvercategory (SSet.const (functionSpaceVertexEquiv Z C
    (G ≫ pointedObjectsTarget C)) : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌}
  {b : Edge (overcategoryVertex (Edge.id _)) t}

/-- **The homotopy group with its base point is the `0`-truncation of the iterated loop object.**
Let `G : Z ⟶ C_*` be a functor, `G(z) = (1 ⟶ x(z))`. There is a natural transformation `ε` from the
underlying functor of `Ωⁿ G` to the pullback of `πₙ(x) ⟶ x` along the base points `1 ⟶ x`, which is
a `0`-truncation at every vertex of `Z` and takes the base point of `Ωⁿ G` to the pullback of the
base point `id_x ⟶ πₙ(x)`. -/
theorem exists_edge_basePointEdge (hb : IsSphereHomotopyGroupFamily n k b)
    (hC : ConnectivityAmbient C)
    (P : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm (basePointEdge G).edge)) :
    ∃ (ε : Edge (functionSpaceVertexEquiv Z C ((G ≫
          iteratedLoopObject C hC.hasZeroTruncationLimits n) ≫ pointedObjectsTarget C))
        ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)))
      (i : HomotopyCategory.mk _ ≅ HomotopyCategory.mk _),
      homMk (basePointEdge (G ≫ iteratedLoopObject C hC.hasZeroTruncationLimits n)) ≫ homMk ε =
        i.hom ≫ homMk (P.arrow b) ∧
      ∀ z, IsLocalizationMorphism (truncatedObjectProperty 0 C)
        (SSet.yonedaEquiv.symm (ε.map (evalAtVertex z C)).edge) := by
  obtain ⟨q, κ, h, hlim, τ, hτb, hτ, hq⟩ := hb
  have hC' := hC.admitsFiniteColimits_op
  obtain ⟨i, j, hij⟩ := isEquivalentArrow_constantPoint_iteratedLoopObject
    (hL := hC.hasZeroTruncationLimits) hC' n G k h hlim P
  obtain ⟨ε, hε⟩ := exists_edge_homMk' (j.inv ≫ homMk (P.arrow τ))
  refine ⟨ε, i.symm, ?_, fun z ↦ ?_⟩
  · rw [hε]
    exact comp_inv_comp_eq (P.homMk_arrow_comp hτb) hij
  · have hsq {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C} (hs : IsPullbackSquare s) :=
      SliceClassification.isPullbackSquare_evaluation (isCartesianFibration_of_admits hC') hs z
    have hs : IsFinal C ((evalAtVertex z C).app (op ⦋0⦌)
        (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0))) := by
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
    have hl := (hsq (P.isPullbackSquare_objectSquare t)).isPullbackObject
      ((P.isSquareWithSides_objectSquare t).map' (evalAtVertex z C))
    exact hC.isLocalizationMorphism_of_isPullbackObject hs hl (hq z) (hτ z)
      (hsq ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _)))
      ((P.isSquareWithSides_morphismSquare τ).swapSelfProduct.map' (evalAtVertex z C))
      ((mapHomotopyCategory (evalAtVertex z C)).mapIso j.symm)
      ((congrArg (mapHomotopyCategory (evalAtVertex z C)).map hε).trans (Functor.map_comp _ _ _))

/-- **HTT Proposition 7.2.2.12, the functor `πₙ` with its base point.** If the objects `x(z)` are
`n`-truncated, for example if `G` takes values in `EM_n(C)`, then the pullback of the pointed object
`id_x ⟶ πₙ(x)` along the base points `1 ⟶ x` is `Ωⁿ G`. -/
theorem isEquivalentArrow_iteratedLoopObject (hb : IsSphereHomotopyGroupFamily n k b)
    (hC : ConnectivityAmbient C)
    (hG : ∀ z, IsTruncatedObject n ((G ≫ pointedObjectsTarget C).app (op ⦋0⦌) z))
    (P : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm (basePointEdge G).edge)) :
    IsEquivalentArrow
      (basePointEdge (G ≫ iteratedLoopObject C hC.hasZeroTruncationLimits n)) (P.arrow b) := by
  obtain ⟨ε, i, hi, hε⟩ := hb.exists_edge_basePointEdge hC P
  have : IsIso (homMk ε) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff ε).2
      fun z ↦ ?_
    refine isIso_homMk_of_isLocalizationMorphism_zero (hε z) ?_
    refine (congrArg (IsTruncatedObject 0) (evalAtVertex_app_functionSpaceVertexEquiv _ z)).mpr ?_
    exact isTruncatedObject_iteratedLoopObject_target hC.admitsFiniteColimits_op (by simp) n
      (G.app (op ⦋0⦌) z) (by rw [zero_add]; exact hG z)
  exact ⟨i, asIso (homMk ε), hi⟩

end IsSphereHomotopyGroupFamily

/-- **Existence.** In an ∞-topos every object of `Fun(Z, X)` has homotopy groups. -/
theorem IsInfinityTopos.exists_isSphereHomotopyGroupFamily {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {Z : SSet.{u + 1}} (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) (x : ((ihom Z).obj X) _⦋0⦌) :
    ∃ (t : (simplicialOvercategory
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t), IsSphereHomotopyGroupFamily n k b := by
  have hC := hX.connectivityAmbient.admitsFiniteColimits_op
  let : (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim, -⟩ := exists_pointwiseLimitDiagram (SSet.const x) fun z ↦
    exists_isLimitDiagram_of_admitsFiniteColimits_op hC (∂Δ[n + 1] : SSet.{u + 1})
      (SSet.const x ≫ evalAtVertex z _)
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨p, hp⟩ := exists_edge_cotensorEvaluation q hq k
  obtain ⟨y, τ, r, hτr, hτ, hr⟩ := ((hX.isFactorizationSystem_connective_truncated
    (n := 0) (by simp)).pointwise Z).exists_homMk_comp_eq p
  obtain ⟨σ, hσ⟩ := exists_edge_overcategoryVertex hτr
  have hcp := cotensorEvaluation_eq_overcategoryVertex hq hp
  let σ' : Edge (cotensorEvaluation q h.inr_comp_target k) (overcategoryVertex r) :=
    σ.ofEq hcp.symm rfl
  obtain ⟨b, hb⟩ := exists_edge_homMk' (homMk (h.constantPoint k) ≫ homMk σ')
  refine ⟨_, b, q, κ, h, hlim, σ', hb.symm, fun z ↦ ?_, fun z ↦ ?_⟩
  · have h' := hτ z
    rw [SSet.yonedaEquiv_symm_comp] at h'
    refine (isNConnective_iff_of_areHomotopic ?_ _).2
      ((yonedaEquiv_symm_edge_mem_connectiveEdges_iff (τ.map (evalAtVertex z X))).1 h')
    have H := hσ.comp_right (evalAtVertex z X)
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at H
    exact H
  · have h' := hr z
    rw [SSet.yonedaEquiv_symm_comp] at h'
    refine (isTruncatedMorphism_iff_of_edge_eq (f := r.map (evalAtVertex z X))
      (f' := (overVertexEdgeStruct x (overcategoryVertex r)).map (evalAtVertex z X))
      (congrArg ((evalAtVertex z X).app (op ⦋1⦌))
        (overVertexEdgeStruct_overcategoryVertex r).symm)).1
        ((yonedaEquiv_symm_edge_mem_truncatedEdges_iff (r.map (evalAtVertex z X))).1 h')

namespace IsPointedHomotopyGroupFunctor

variable {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌} {G L : Z ⟶ (pointedObjects C : SSet.{u})}

/-- **The homotopy group functor is the iterated loop functor** on `n`-truncated objects, as a
functor to pointed objects. -/
theorem areHomotopic_iteratedLoopObject (hL : IsPointedHomotopyGroupFunctor n k G L)
    (hC : ConnectivityAmbient C)
    (hG : ∀ z, IsTruncatedObject n ((G ≫ pointedObjectsTarget C).app (op ⦋0⦌) z)) :
    AreHomotopic L (G ≫ iteratedLoopObject C hC.hasZeroTruncationLimits n) := by
  obtain ⟨t, b, hb, P, h⟩ := hL
  exact areHomotopic_of_isEquivalentArrow_basePointEdge
    (h.trans (hb.isEquivalentArrow_iteratedLoopObject hC hG P).symm)

private theorem isEquivalentArrow_aux (hL : IsPointedHomotopyGroupFunctor n k G L)
    (hC : ConnectivityAmbient C) (z : Z _⦋0⦌) {s x : C _⦋0⦌}
    (hx : (evalAtVertex z C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C)) = x) (hs : IsFinal C s)
    {e : Edge s x} (he : ((basePointEdge G).map (evalAtVertex z C)).edge = e.edge)
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup n k b)
    (P : SlicePullback (SSet.const s) (SSet.const x) (SSet.yonedaEquiv.symm e.edge)) :
    IsEquivalentArrow ((basePointEdge L).map (evalAtVertex z C)) (P.arrow b) := by
  subst hx
  obtain ⟨t', b', hb', P', h⟩ := hL
  obtain ⟨i, hi⟩ := (hb'.isSphereHomotopyGroup hC z).exists_iso hb
  have hsq (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C) (hS : IsPullbackSquare S) :=
    SliceClassification.isPullbackSquare_evaluation
      (isCartesianFibration_of_admits hC.admitsFiniteColimits_op) hS z
  exact ((h.map _).trans (P'.isEquivalentArrow_map_pointSliceMap (evalAtVertex z C) hsq
    (isFinal_basePointEdge_source G) hs he P b' _ rfl)).trans (P.isEquivalentArrow_of_iso i hi)

/-- **The values of the homotopy group functor.** Let `L` be the `n`-th homotopy group of
`G : Z ⟶ C_*`, and let `G(z) = (v : 1 ⟶ x)`. Let `b : id_x ⟶ t` be the homotopy group `πₙ(x)` of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), a pointed object
of the slice over `x`. Then the pointed object `L(z)` is the pullback of `b` along `v`. -/
theorem isEquivalentArrow_vertex (hL : IsPointedHomotopyGroupFunctor n k G L)
    (hC : ConnectivityAmbient C) (z : Z _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const ((arrowEndpoint C 1).app (op ⦋0⦌)
      (G.app (op ⦋0⦌) z).1) : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id _)) t} (hb : IsSphereHomotopyGroup n k b)
    (P : SlicePullback (SSet.const _) (SSet.const _)
      (SSet.yonedaEquiv.symm (arrowVertexEdge (G.app (op ⦋0⦌) z).1).edge)) :
    IsEquivalentArrow (arrowVertexEdge (L.app (op ⦋0⦌) z).1) (P.arrow b) :=
  (IsEquivalentArrow.of_edge_eq (map_basePointEdge_edge L z).symm).trans
    (hL.isEquivalentArrow_aux hC z (evalAtVertex_app_functionSpaceVertexEquiv _ z)
      (isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2) (map_basePointEdge_edge G z) hb P)

end IsPointedHomotopyGroupFunctor

end HomotopyGroup

/-! ### Eilenberg-MacLane objects -/

section EilenbergMacLane

variable {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)

include hX

/-- **The functor `πₙ` of HTT Proposition 7.2.2.12.** On Eilenberg-MacLane objects of degree `n` of
an ∞-topos, the functor `Ωⁿ : EM_n(X) ⟶ EM_0(X)` is the `n`-th homotopy group with its base
point. -/
theorem IsInfinityTopos.isPointedHomotopyGroupFunctor_eilenbergMacLaneIteratedLoop (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    letI := hX.connectivityAmbient.quasicategory
    IsPointedHomotopyGroupFunctor n k
      (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n))
      (eilenbergMacLaneIteratedLoop hX.connectivityAmbient n ≫
        Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 0)) := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily n k
    (functionSpaceVertexEquiv _ X (Subcomplex.homOfLE
      (eilenbergMacLaneObjects_le_pointedObjects (C := X) n) ≫ pointedObjectsTarget X))
  obtain ⟨P⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      (isCartesianFibration_of_admits hC.admitsFiniteColimits_op) _)
    (basePointEdge (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) n)))
  refine ⟨t, b, hb, P, ?_⟩
  rw [eilenbergMacLaneIteratedLoop_ι hC n]
  exact hb.isEquivalentArrow_iteratedLoopObject hC (fun z ↦
    (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 z.2)).2.1) P

/-- Every functor `L : EM_n(X) ⟶ EM_0(X)` which is the `n`-th homotopy group with its base point is
equivalent to `Ωⁿ`. -/
theorem IsInfinityTopos.areHomotopic_eilenbergMacLaneIteratedLoop {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {L : (eilenbergMacLaneObjects X n : SSet.{u + 1}) ⟶
      (eilenbergMacLaneObjects X 0 : SSet.{u + 1})}
    (hL : letI := hX.connectivityAmbient.quasicategory
      IsPointedHomotopyGroupFunctor n k
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n))
        (L ≫ Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 0))) :
    AreHomotopic L (eilenbergMacLaneIteratedLoop hX.connectivityAmbient n) := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  have h := hL.areHomotopic_iteratedLoopObject hC (fun z ↦
    (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 z.2)).2.1)
  rw [← eilenbergMacLaneIteratedLoop_ι hC n] at h
  exact SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩
    (h.comp_right (pointedObjects X).ι)

/-- **HTT Proposition 7.2.2.12, clause (1).** Let `X` be an ∞-topos and let
`π₀ : EM_0(X) ⟶ EM_0(X) ⊆ X_*` be the `0`-th homotopy group functor, whose value at `v : 1 ⟶ x` is
the pullback along `v` of the homotopy group `π₀(x)` of
[Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) with its base point.
Then `π₀` induces an equivalence of `EM_0(X)` with the nerve of the ordinary category of pointed
objects of `Disc X`. -/
theorem IsInfinityTopos.isCategoricalEquivalence_homotopyGroupZero
    {k : (∂Δ[1] : SSet.{u + 1}) _⦋0⦌}
    {L : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}) ⟶
      (eilenbergMacLaneObjects X 0 : SSet.{u + 1})}
    (hL : letI := hX.connectivityAmbient.quasicategory
      IsPointedHomotopyGroupFunctor 0 k
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 0))
        (L ≫ Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 0))) :
    AreHomotopic (L ≫ eilenbergMacLaneZeroToNerve hX.connectivityAmbient)
        (eilenbergMacLaneZeroToNerve hX.connectivityAmbient) ∧
      SimplicialMap.IsCategoricalEquivalence
        (L ≫ eilenbergMacLaneZeroToNerve hX.connectivityAmbient) := by
  have h := (hX.areHomotopic_eilenbergMacLaneIteratedLoop hL).comp_right
    (eilenbergMacLaneZeroToNerve hX.connectivityAmbient)
  have := hX.connectivityAmbient.quasicategory
  have : (eilenbergMacLaneObjects X 0 : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact ⟨h, (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalences_of_areHomotopic h.symm
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
        hX.isCategoricalEquivalence_eilenbergMacLaneZeroToNerve))⟩

end EilenbergMacLane

end

end HigherToposTheory
