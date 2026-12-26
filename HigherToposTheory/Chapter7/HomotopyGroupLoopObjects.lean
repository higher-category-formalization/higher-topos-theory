module

public import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
public import HigherToposTheory.Chapter6.FunctorFamilies
public import HigherToposTheory.Chapter6.PullbackObjects
public import HigherToposTheory.Chapter6.SlicePullbacks
public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
public import HigherToposTheory.Chapter7.EilenbergMacLaneDelooping
public import HigherToposTheory.Chapter7.IteratedLoopObjects
public import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PushoutPasting
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.FunctorFactorizationSystem
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.IteratedConstantCones
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
import all HigherToposTheory.Chapter4.DiagramSectionTransport
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.CechDecalage
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.GroupoidResolutionMappings
import all HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import all HigherToposTheory.Chapter7.EilenbergMacLaneGroupObjects
import all HigherToposTheory.Chapter7.IteratedLoopObjects
import all HigherToposTheory.Chapter7.PointedGroupObjects
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The homotopy groups of a pointed object and iterated loop objects

[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676) defines the
homotopy group `πₙ(x)` of an object `x` of an ∞-topos as an object of the slice over `x`: the
`0`-truncation of the evaluation `x ^ Sⁿ ⟶ x` (`IsSphereHomotopyGroup`).
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746) uses "the
associated homotopy group functor" `πₙ` on pointed objects without a formula. We take it to be the
pullback of `πₙ(x) ⟶ x` along the base point `1 ⟶ x`, as in the proof of Lemma 7.2.2.11, and compare
it with the functor `Ωⁿ = iteratedLoopObject`.

On objects, for `v : 1 ⟶ x` in an ∞-topos:

- `IsSphereHomotopyGroup.exists_edge_iteratedLoopObject`: the pullback of `πₙ(x) ⟶ x` along `v` is
  the `0`-truncation of `Ωⁿ x`.
- `IsSphereHomotopyGroup.nonempty_iso_iteratedLoopObject`: if `x` is `n`-truncated, it is `Ωⁿ x`.

For a functor `G : Z ⟶ C_*`, `G(z) = (1 ⟶ x(z))`, for example the identity of `C_*`:

- `IsPointedSphereHomotopyGroup n k G L`: the functor `L : Z ⟶ C` is the `n`-th homotopy group of
  `G`. The construction above is made in `Fun(Z, C)`. The values of `L` are the pullbacks of the
  homotopy groups `πₙ(x(z))` of Definition 6.5.1.1
  (`IsPointedSphereHomotopyGroup.exists_isSphereHomotopyGroup`), and `L` exists if `C` is an ∞-topos
  (`IsInfinityTopos.exists_isPointedSphereHomotopyGroup`).
- `IsPointedSphereHomotopyGroup.exists_edge_iteratedLoopObject`: there is a natural transformation
  `Ωⁿ G ⟶ L` which is a `0`-truncation at every `z`.
- `IsPointedSphereHomotopyGroup.nonempty_iso_of_isTruncatedObject`: it is an equivalence if all
  `x(z)` are `n`-truncated. For the inclusion of `EM_n(X)` this is
  `IsInfinityTopos.exists_sphereHomotopyGroup_eilenbergMacLaneObjects`.

The statements concern the underlying objects of `C`. The base point, which Definition 6.5.1.1
obtains from the constant map `x ⟶ x ^ Sⁿ`, is compared in
`HigherToposTheory.Chapter7.HomotopyGroupBasePoint`.
For `n ≥ 1` there are two group structures. HTT obtains one from the comultiplication of the sphere;
by `HigherToposTheory.Chapter7.SphereComultiplication` it is the group structure of
`HigherToposTheory.Chapter7.SphereHomotopyGroupObjects`, which comes from the simplicial homotopy
groups of the spaces of morphisms. The other one, `loopGroupObject`, comes from the Čech nerve. For
`n ≥ 2` the two are compared on Eilenberg-MacLane objects in
`HigherToposTheory.Chapter7.HomotopyGroupCommGrp`, and for `n = 1` in
`HigherToposTheory.Chapter7.HomotopyGroupGrp`.

The input on truncations is that a morphism from a final object to a `k`-truncated object is
`(k - 1)`-truncated (`isTruncatedMorphism_sub_one_of_isFinal`), so loops lower the truncation degree
(`isTruncatedObject_loopObject_target`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom
  toKanHomotopyCategory kanComplex_standardPoint)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A map from a contractible Kan complex to a `k`-truncated Kan complex is `(k - 1)`-truncated: its
homotopy fibres are path spaces of the target. -/
theorem isTruncatedKanMap_sub_one_of_contractible_source {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] {k : ℤ} (hk : -1 ≤ k) (hX : IsHomotopyTruncated (-2) X)
    (hY : IsHomotopyTruncated k Y) (g : X ⟶ Y) : IsTruncatedKanMap (k - 1) g := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have ha := isHomotopyTruncated_neg_two_iff.1 hX
  obtain ⟨s, ⟨H⟩, -⟩ := id ha
  have hf' : s ≫ g = SSet.const (SSet.yonedaEquiv (s ≫ g)) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hH : toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from X ≫ s) =
      toKanHomotopyCategory.map (𝟙 X) := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨H⟩
  refine (isTruncatedKanMap_iff_of_homotopySquare (f := g) (f' := s ≫ g) (b := 𝟙 Y) ha
    (hasSimplicialHomotopyInverse_of_isIso _) ?_ (k - 1)).2 ?_
  · apply (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1
    simp only [Functor.map_comp] at hH ⊢
    rw [← Category.assoc, hH, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  · rw [hf']
    refine (isTruncatedKanMap_iff_exists _ _).2 ⟨kanPointOvercategoryReplacement _, fun y ↦ ?_⟩
    have h := (isHomotopyTruncated_iff_forall_isTruncatedObject hk).1 hY
      (SSet.yonedaEquiv (s ≫ g)) y
    have : (LeanFormalizations.Quasicategories.rightMappingSpace y
      (SSet.yonedaEquiv (s ≫ g))).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso _ _).hom) _).1 h

/-- A morphism from a final object to a `k`-truncated object is `(k - 1)`-truncated. -/
theorem isTruncatedMorphism_sub_one_of_isFinal {C : SSet.{u}} [C.Quasicategory] {t z : C _⦋0⦌}
    {k : ℤ} (hk : -1 ≤ k) (ht : IsFinal C t) (hz : IsTruncatedObject k z) (σ : Edge t z) :
    IsTruncatedMorphism (k - 1) σ := by
  intro v
  have : (LeanFormalizations.Quasicategories.rightMappingSpace v t).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex v t
  have : (LeanFormalizations.Quasicategories.rightMappingSpace v z).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex v z
  refine isTruncatedKanMap_sub_one_of_contractible_source hk ?_ ?_ _
  · exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso v t).hom) (-2)).1
        ((isTruncatedObject_neg_two_iff_isFinal t).2 ht v)
  · exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso v z).hom) k).1 (hz v)

section Truncation

variable {C : SSet.{u}}

/-- **Fibres of a factorization.** Let `p = q ∘ τ` with `τ : a ⟶ y` and `q : y ⟶ t`, and let `l₀`
and `l` be the pullbacks of `p` and `q` along `e : s ⟶ t`. Then `l₀ ⟶ l` is a base change of `τ`. -/
private theorem exists_isPullbackSquare_fibres [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {s t a y l₀ l : C _⦋0⦌} {e : Edge s t}
    {p : Edge a t} {q : Edge y t} {τ : Edge a y} (hτ : homMk τ ≫ homMk q = homMk p)
    (h₀ : IsPullbackObject (homMk e) (homMk p) l₀) (h : IsPullbackObject (homMk e) (homMk q) l) :
    ∃ (m : C _⦋0⦌) (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (ε : Edge m l) (α : Edge m a) (β : Edge l y),
      IsPullbackSquare S ∧ IsSquareWithSides S ε α β τ ∧
        Nonempty (HomotopyCategory.mk l₀ ≅ HomotopyCategory.mk m) := by
  obtain ⟨R, β, ls, hR, hRs⟩ := h.symm.exists_square (𝟙 _) q e (Category.comp_id _).symm
    (Category.comp_id _).symm
  obtain ⟨m, ε, α, S, hS, hSs⟩ := exists_isPullbackSquare_isSquareWithSides hC β τ
  have hm := ((isPullbackSquare_swap S).2 hS).isPullbackObject_paste hR hSs.swapSelfProduct hRs
  rw [hτ] at hm
  exact ⟨m, S, ε, α, β, hS, hSs, h₀.symm.nonempty_iso hm⟩

/-- **Base change of truncations.** If `τ` is `1`-connective, `q` is `0`-truncated and `s` is a
final object, then the base change of `τ` along `s ⟶ t` is a `0`-truncation. -/
private theorem ConnectivityAmbient.isLocalizationMorphism_of_isPullbackObject
    (hC : ConnectivityAmbient C) [C.Quasicategory] {s t a y l : C _⦋0⦌} (hs : IsFinal C s)
    {e : Edge s t} {q : Edge y t} {τ : Edge a y} (h : IsPullbackObject (homMk e) (homMk q) l)
    (hq : IsTruncatedMorphism 0 q) (hτ : IsNConnective 1 τ)
    {m l' : C _⦋0⦌} {S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {ε : Edge m l} {α : Edge m a} {β : Edge l y}
    (hS : IsPullbackSquare S) (hSs : IsSquareWithSides S ε α β τ)
    (i : HomotopyCategory.mk l' ≅ HomotopyCategory.mk m) {ε' : Edge l' l}
    (hε' : homMk ε' = i.hom ≫ homMk ε) :
    IsLocalizationMorphism (truncatedObjectProperty 0 C) (SSet.yonedaEquiv.symm ε'.edge) := by
  have hε : IsNConnective 1 ε := hC.isNConnective_of_isPullbackSquare hS hSs hτ
  have hε₁ : IsNConnective (connectivityDegreeOfInt (0 + 1)) ε' :=
    (isNConnective_iff_of_commSq i (Iso.refl _) (by
      rw [hε', Iso.refl_hom, Category.comp_id]) _).2 hε
  obtain ⟨R, ls, β', hR, hRs⟩ := h.exists_square (𝟙 _) e q (Category.comp_id _).symm
    (Category.comp_id _).symm
  have hl : IsTruncatedObject 0 l := (isTruncatedObject_source_iff_isTruncatedMorphism
    (isTruncatedObject_of_isFinal 0 hs) ls).2
      (isTruncatedMorphism_left_of_isPullbackSquare hR hRs hq)
  exact (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ ε').2
    ⟨hl, fun _ hz ↦ hC.isIso_nativePrecomposition ε' hε₁ hz⟩


end Truncation

/-! ### Truncated pointed objects -/

section Loops

variable {C : SSet.{u}}

variable [C.Quasicategory] {hL : GroupoidResolution.HasZeroTruncationLimits C}

/-- In `C` the loop object of `v : 1 ⟶ x` is a pullback of two maps from a final object to `x`. -/
theorem exists_isPullbackObject_loopObject_target (hC : AdmitsFiniteColimits C.op)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    ∃ (s : C _⦋0⦌) (e₁ e₂ : Edge s ((pointedObjectsTarget C).app (op ⦋0⦌) v)), IsFinal C s ∧
      IsPullbackObject (homMk e₁) (homMk e₂)
        ((loopObject C hL ≫ pointedObjectsTarget C).app (op ⦋0⦌) v) := by
  let P : (ihom (pointedObjects C : SSet.{u})).obj (pointedObjects C : SSet.{u}) ⟶ C :=
    evalAtVertex v _ ≫ pointedObjectsTarget C
  have hP (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ _) (hs : IsPullbackSquare s) :
      IsPullbackSquare (s ≫ P) := by
    rw [← Category.assoc]
    exact (isLeftExact_pointedObjectsTarget hC).isPullbackSquare_comp _
      (SliceClassification.isPullbackSquare_evaluation
        (isCartesianFibration_pointedObjects hC) hs v)
  have ho := isZeroObject_squareVertex_comp_pre (hL := hL) hC (𝟙 (pointedObjects C : SSet.{u}))
  obtain ⟨φ, ψ, h⟩ := isPullbackObject_comp_loopObject (hL := hL) (𝟙 _) ho
  obtain ⟨e₁, rfl⟩ := exists_edge_homMk' φ
  obtain ⟨e₂, rfl⟩ := exists_edge_homMk' ψ
  have h' := h.map P hP
  have hs : IsFinal C (P.app (op ⦋0⦌) (squareVertex (loopSquare C hL ≫ (pre (𝟙 _)).app _) 1 0)) :=
    (isFinal_pointedObjects_iff _).1
      (isFinal_squareVertex_comp_pre _ loopShape_sqVertex_one_zero v)
  have hx : P.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 (pointedObjects C : SSet.{u}))) =
      (pointedObjectsTarget C).app (op ⦋0⦌) v :=
    congrArg ((pointedObjectsTarget C).app (op ⦋0⦌)) (evalAtVertex_app_functionSpaceVertexEquiv _ v)
  have hl : P.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (𝟙 _ ≫ loopObject C hL)) =
      (loopObject C hL ≫ pointedObjectsTarget C).app (op ⦋0⦌) v :=
    congrArg ((pointedObjectsTarget C).app (op ⦋0⦌)) (evalAtVertex_app_functionSpaceVertexEquiv _ v)
  rw [← hl, ← hx]
  exact ⟨_, e₁.map P, e₂.map P, hs, h'⟩

/-- **Loops lower the truncation degree.** If `x` is `(k + 1)`-truncated, then `Ω x` is
`k`-truncated. -/
theorem isTruncatedObject_loopObject_target (hC : AdmitsFiniteColimits C.op) {k : ℤ} (hk : -2 ≤ k)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌)
    (hv : IsTruncatedObject (k + 1) ((pointedObjectsTarget C).app (op ⦋0⦌) v)) :
    IsTruncatedObject k ((loopObject C hL ≫ pointedObjectsTarget C).app (op ⦋0⦌) v) := by
  obtain ⟨s, e₁, e₂, hs, h⟩ := exists_isPullbackObject_loopObject_target (hL := hL) hC v
  obtain ⟨R, ls, β, hR, hRs⟩ := h.exists_square (𝟙 _) _ _ (Category.comp_id _).symm
    (Category.comp_id _).symm
  have hq := isTruncatedMorphism_sub_one_of_isFinal (k := k + 1) (by omega) hs hv e₂
  rw [add_sub_cancel_right] at hq
  exact (isTruncatedObject_source_iff_isTruncatedMorphism (isTruncatedObject_of_isFinal k hs) ls).2
    (isTruncatedMorphism_left_of_isPullbackSquare hR hRs hq)

/-- If `x` is `(k + n)`-truncated, then `Ωⁿ x` is `k`-truncated. -/
theorem isTruncatedObject_iteratedLoopObject_target (hC : AdmitsFiniteColimits C.op) {k : ℤ}
    (hk : -2 ≤ k) (n : ℕ) (v : (pointedObjects C : SSet.{u}) _⦋0⦌)
    (hv : IsTruncatedObject (k + n) ((pointedObjectsTarget C).app (op ⦋0⦌) v)) :
    IsTruncatedObject k
      ((iteratedLoopObject C hL n ≫ pointedObjectsTarget C).app (op ⦋0⦌) v) := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    rw [iteratedLoopObject_succ, Category.assoc]
    refine ih _ (isTruncatedObject_loopObject_target (k := k + n) (hL := hL) hC (by omega) v ?_)
    rwa [Nat.cast_succ, ← add_assoc] at hv

end Loops

/-- The image of a square with given sides. -/
private theorem IsSquareWithSides.map' {D E : SSet.{u}} {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ D}
    {x a b c : D _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (F : D ⟶ E) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  have hside {a b : D _⦋0⦌} {f : Edge a b} {g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (h : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map F).edge = g ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  exact ⟨hside h.left, hside h.top, hside h.bottom, hside h.right⟩


/-! ### The homotopy group of a pointed object -/

section HomotopyGroup

variable {C : SSet.{u}} {Z : SSet.{u}}

/-- **The homotopy groups of a functor to pointed objects.** Let `G : Z ⟶ C_*` be a functor,
`G(z) = (1 ⟶ x(z))`. The functor `L : Z ⟶ C` *is the `n`-th homotopy group of* `G` if there is a
factorization `x ^ Sⁿ ⟶ y ⟶ x` in `Fun(Z, C)` of the evaluation at the base point `k`, which is for
every `z` a `1`-connective morphism followed by a `0`-truncated one, such that `L` is the pullback
of `y ⟶ x` along the base points `1 ⟶ x`. Thus `y(z) ⟶ x(z)` is the homotopy group `πₙ(x(z))` of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), and `L(z)` is its
pullback to the final object, see `IsPointedSphereHomotopyGroup.exists_isSphereHomotopyGroup`. -/
@[expose] def IsPointedSphereHomotopyGroup (n : ℕ) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    (G : Z ⟶ (pointedObjects C : SSet.{u})) [C.Quasicategory] (L : Z ⟶ C) : Prop :=
  ∃ (a y : ((ihom Z).obj C) _⦋0⦌)
    (p : Edge a (functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C)))
    (q : Edge y (functionSpaceVertexEquiv Z C (G ≫ pointedObjectsTarget C))) (τ : Edge a y),
    IsCotensorEvaluation k p ∧ homMk τ ≫ homMk q = homMk p ∧
      (∀ z, IsNConnective 1 (τ.map (evalAtVertex z C))) ∧
      (∀ z, IsTruncatedMorphism 0 (q.map (evalAtVertex z C))) ∧
      IsPullbackObject (homMk (basePointEdge G)) (homMk q) (functionSpaceVertexEquiv Z C L)

variable [C.Quasicategory]

private theorem isCartesianFibration_of_admits (hC : AdmitsFiniteColimits C.op) :
    IsCartesianFibration (arrowEndpoint C 1) :=
  isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun d ↦ by
    obtain ⟨c, hc, hlim⟩ := exists_isLimitDiagram_of_admitsFiniteColimits_op hC _ d
    refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨c, hc⟩,
      (isInfinityLimit_iff_isLimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]

/-- The evaluation of a sphere cotensor exists in `Fun(Z, C)`. -/
private theorem exists_isCotensorEvaluation_functor (hC : AdmitsFiniteColimits C.op) {n : ℕ}
    (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) (v : ((ihom Z).obj C) _⦋0⦌) :
    ∃ (a : ((ihom Z).obj C) _⦋0⦌) (p : Edge a v), IsCotensorEvaluation k p := by
  obtain ⟨q, hq, hlim, -⟩ := exists_pointwiseLimitDiagram (SSet.const v) fun z ↦
    exists_isLimitDiagram_of_admitsFiniteColimits_op hC (∂Δ[n + 1] : SSet.{u})
      (SSet.const v ≫ evalAtVertex z _)
  obtain ⟨p, hp⟩ := exists_edge_cotensorEvaluation q hq k
  exact ⟨_, p, q, hq, hlim, hp⟩

omit [C.Quasicategory] in
/-- The base point edge at a vertex is the given pointed object. -/
theorem map_basePointEdge_edge (G : Z ⟶ (pointedObjects C : SSet.{u})) (z : Z _⦋0⦌) :
    ((basePointEdge G).map (evalAtVertex z C)).edge =
      (arrowVertexEdge (G.app (op ⦋0⦌) z).1).edge := by
  change (evalAtVertex z C).app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
  rw [← SSet.yonedaEquiv_comp, SliceClassification.swapFamily_evaluation]
  rfl

/-- **Existence.** In an ∞-topos every functor to pointed objects has homotopy groups. -/
theorem IsInfinityTopos.exists_isPointedSphereHomotopyGroup {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {Z : SSet.{u + 1}} (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) (G : Z ⟶ (pointedObjects X : SSet.{u + 1})) :
    ∃ L : Z ⟶ X, IsPointedSphereHomotopyGroup n k G L := by
  have hC := hX.connectivityAmbient.admitsFiniteColimits_op
  obtain ⟨a, p, hp⟩ := exists_isCotensorEvaluation_functor hC k
    (functionSpaceVertexEquiv Z X (G ≫ pointedObjectsTarget X))
  obtain ⟨y, τ, q, hτq, hτ, hq⟩ := ((hX.isFactorizationSystem_connective_truncated
    (n := 0) (by simp)).pointwise Z).exists_homMk_comp_eq p
  obtain ⟨l, hl⟩ := exists_isPullbackObject
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      (isCartesianFibration_of_admits hC) Z) (homMk (basePointEdge G)) (homMk q)
  obtain ⟨L, rfl⟩ := (functionSpaceVertexEquiv Z X).surjective l
  refine ⟨L, a, y, p, q, τ, hp, hτq, fun z ↦ ?_, fun z ↦ ?_, hl⟩
  · refine (yonedaEquiv_symm_edge_mem_connectiveEdges_iff _).1 ?_
    have h := hτ z
    rwa [SSet.yonedaEquiv_symm_comp] at h
  · refine (yonedaEquiv_symm_edge_mem_truncatedEdges_iff _).1 ?_
    have h := hq z
    rwa [SSet.yonedaEquiv_symm_comp] at h

namespace IsPointedSphereHomotopyGroup

variable {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌} {G : Z ⟶ (pointedObjects C : SSet.{u})}
  {L : Z ⟶ C}

/-- **The homotopy group is the `0`-truncation of the iterated loop object.** Let `L` be the `n`-th
homotopy group of `G : Z ⟶ C_*`. There is a natural transformation from the underlying functor of
`Ωⁿ G` to `L` which is a `0`-truncation at every vertex of `Z`. -/
theorem exists_edge_iteratedLoopObject (hL : IsPointedSphereHomotopyGroup n k G L)
    (hC : ConnectivityAmbient C) :
    ∃ ε : Edge (functionSpaceVertexEquiv Z C (G ≫
        iteratedLoopObject C hC.hasZeroTruncationLimits n ≫ pointedObjectsTarget C))
        (functionSpaceVertexEquiv Z C L),
      ∀ z, IsLocalizationMorphism (truncatedObjectProperty 0 C)
        (SSet.yonedaEquiv.symm (ε.map (evalAtVertex z C)).edge) := by
  obtain ⟨a, y, p, q, τ, hp, hτq, hτ, hq, hl⟩ := hL
  have hC' := hC.admitsFiniteColimits_op
  have hF := SliceClassification.isCartesianFibration_arrowEndpoint_functor
    (isCartesianFibration_of_admits hC') Z
  obtain ⟨l₀, hl₀⟩ := exists_isPullbackObject hF (homMk (basePointEdge G)) (homMk p)
  obtain ⟨i⟩ := nonempty_iso_iteratedLoopObject_target (hL := hC.hasZeroTruncationLimits)
    hC' n G hp hl₀
  obtain ⟨m, S, ε, α, β, hS, hSs, ⟨j⟩⟩ := exists_isPullbackSquare_fibres hF hτq hl₀ hl
  obtain ⟨ε', hε'⟩ := exists_edge_homMk' ((i.symm ≪≫ j).hom ≫ homMk ε)
  refine ⟨ε', fun z ↦ ?_⟩
  have hsq {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C} (hs : IsPullbackSquare s) :=
    SliceClassification.isPullbackSquare_evaluation (isCartesianFibration_of_admits hC') hs z
  have hs : IsFinal C ((evalAtVertex z C).app (op ⦋0⦌)
      (functionSpaceVertexEquiv Z C (G ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0))) := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    exact isFinal_of_mem_pointedObjects (G.app (op ⦋0⦌) z).2
  exact hC.isLocalizationMorphism_of_isPullbackObject hs (hl.map (evalAtVertex z C) fun _ ↦ hsq)
    (hq z) (hτ z) (hsq hS) (hSs.map' (evalAtVertex z C))
    ((mapHomotopyCategory (evalAtVertex z C)).mapIso (i.symm ≪≫ j))
    ((congrArg (mapHomotopyCategory (evalAtVertex z C)).map hε').trans (Functor.map_comp _ _ _))

/-- **HTT Proposition 7.2.2.12, the functor `πₙ`.** If the objects `x(z)` are `n`-truncated, for
example if `G` takes values in `EM_n(C)`, then the `n`-th homotopy group of `G` is equivalent in
`Fun(Z, C)` to the underlying functor of `Ωⁿ G`. -/
theorem nonempty_iso_of_isTruncatedObject (hL : IsPointedSphereHomotopyGroup n k G L)
    (hC : ConnectivityAmbient C)
    (hG : ∀ z, IsTruncatedObject n ((G ≫ pointedObjectsTarget C).app (op ⦋0⦌) z)) :
    Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv Z C (G ≫
        iteratedLoopObject C hC.hasZeroTruncationLimits n ≫ pointedObjectsTarget C)) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv Z C L)) := by
  obtain ⟨ε, hε⟩ := hL.exists_edge_iteratedLoopObject hC
  have : IsIso (homMk ε) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff ε).2
      fun z ↦ ?_
    refine isIso_homMk_of_isLocalizationMorphism_zero (hε z) ?_
    refine (congrArg (IsTruncatedObject 0) (evalAtVertex_app_functionSpaceVertexEquiv _ z)).mpr ?_
    exact isTruncatedObject_iteratedLoopObject_target hC.admitsFiniteColimits_op (by simp) n
      (G.app (op ⦋0⦌) z) (by rw [zero_add]; exact hG z)
  exact ⟨asIso (homMk ε)⟩

end IsPointedSphereHomotopyGroup

end HomotopyGroup



/-! ### Comparison with the definition by spheres at a point -/

section Vertex

variable {C : SSet.{u}} [C.Quasicategory]

/-- **The iterated loop object is the fibre of `x ^ Sⁿ ⟶ x`.** Let `v : 1 ⟶ x` be a pointed object
and `p : a ⟶ x` the evaluation of `a = x ^ Sⁿ` at a vertex of the sphere. The pullback of `p` along
`v` is equivalent to the object `Ωⁿ x`. -/
theorem nonempty_iso_iteratedLoopObject_vertex {hL : GroupoidResolution.HasZeroTruncationLimits C}
    (hC : AdmitsFiniteColimits C.op) (n : ℕ) (v : (pointedObjects C : SSet.{u}) _⦋0⦌)
    {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌} {a f : C _⦋0⦌}
    {p : Edge a ((arrowEndpoint C 1).app (op ⦋0⦌) v.1)} (hp : IsCotensorEvaluation k p)
    (hf : IsPullbackObject (homMk (arrowVertexEdge v.1)) (homMk p) f) :
    Nonempty (HomotopyCategory.mk f ≅ HomotopyCategory.mk
      ((iteratedLoopObject C hL n ≫ pointedObjectsTarget C).app (op ⦋0⦌) v)) := by
  let G := 𝟙 (pointedObjects C : SSet.{u})
  obtain ⟨a₁, p₁, hp₁⟩ := exists_isCotensorEvaluation_functor hC k
    (functionSpaceVertexEquiv _ C (G ≫ pointedObjectsTarget C))
  obtain ⟨f₁, hf₁⟩ := exists_isPullbackObject
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      (isCartesianFibration_of_admits hC) _) (homMk (basePointEdge G)) (homMk p₁)
  obtain ⟨i⟩ := nonempty_iso_iteratedLoopObject_target (hL := hL) hC n G hp₁ hf₁
  obtain ⟨j⟩ := nonempty_iso_fibre_map (evalAtVertex v C)
    (fun _ hs ↦ SliceClassification.isPullbackSquare_evaluation
      (isCartesianFibration_of_admits hC) hs v)
    (fun q hq ↦ (isLimitDiagram_functor_iff q fun z ↦
      exists_isLimitDiagram_of_admitsFiniteColimits_op hC (∂Δ[n + 1] : SSet.{u}) _).1 hq v)
    hp₁ hf₁ (map_basePointEdge_edge G v) hp hf
  have i' := (mapHomotopyCategory (evalAtVertex v C)).mapIso i
  change HomotopyCategory.mk ((evalAtVertex v C).app (op ⦋0⦌) f₁) ≅
    HomotopyCategory.mk ((evalAtVertex v C).app (op ⦋0⦌) (functionSpaceVertexEquiv _ C _)) at i'
  rw [evalAtVertex_app_functionSpaceVertexEquiv] at i'
  exact ⟨j ≪≫ i'⟩

/-- A morphism of the slice over `x` and a composition in the homotopy category. -/
private theorem exists_edge_of_overcategory {a y x : C _⦋0⦌} {f : Edge a x} {g : Edge y x}
    (e : Edge (overcategoryVertex f) (overcategoryVertex g)) :
    ∃ τ : Edge a y, homMk τ ≫ homMk g = homMk f ∧ ∀ m,
      IsNConnective m (e.map (simplicialOvercategoryProjection _)) ↔ IsNConnective m τ := by
  obtain ⟨τ, hτ⟩ := exists_edge_homMk' (sourceHom (homMk e))
  refine ⟨τ, by rw [hτ, sourceHom_comp_homMk], fun m ↦ isNConnective_iff_of_commSq
    ((Over.forget _).mapIso (overIso f)) ((Over.forget _).mapIso (overIso g)) ?_ m⟩
  have he : sourceHom (homMk e) = (overIso f).inv.left ≫
      homMk (e.map (simplicialOvercategoryProjection _)) ≫ (overIso g).hom.left := by
    change ((overIso f).inv ≫ (overHomotopyFunctor x).map (homMk e) ≫ (overIso g).hom).left = _
    rw [overHomotopyFunctor_map_homMk]
    rfl
  refine Eq.trans ?_ (congrArg ((overIso f).hom.left ≫ ·) (hτ.trans he)).symm
  dsimp only
  rw [← Category.assoc, ← Over.comp_left, Iso.hom_inv_id]
  exact (Category.id_comp _).symm

/-- **The homotopy group of a pointed object.** Let `v : 1 ⟶ x` be a pointed object of an ∞-topos
and let `p : y ⟶ x` be the homotopy group `πₙ(x)` of
[HTT Definition 6.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=676), an object of the
slice over `x`. The pullback `l` of `p` along `v` is the `0`-truncation of `Ωⁿ x`. -/
theorem IsSphereHomotopyGroup.exists_edge_iteratedLoopObject {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    (v : (pointedObjects X : SSet.{u + 1}) _⦋0⦌) {y l : X _⦋0⦌}
    {p : Edge y ((arrowEndpoint X 1).app (op ⦋0⦌) v.1)}
    {b : Edge (overcategoryVertex (Edge.id ((arrowEndpoint X 1).app (op ⦋0⦌) v.1)))
      (overcategoryVertex p)} (hb : IsSphereHomotopyGroup n k b)
    (h : IsPullbackObject (homMk (arrowVertexEdge v.1)) (homMk p) l) :
    ∃ ε : Edge ((iteratedLoopObject X hX.connectivityAmbient.hasZeroTruncationLimits n ≫
        pointedObjectsTarget X).app (op ⦋0⦌) v) l,
      IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm ε.edge) := by
  have hA := hX.connectivityAmbient
  have hC := hA.admitsFiniteColimits_op
  have hq := (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 p).2 hb.isTruncatedObject
  obtain ⟨q, κ, hκ, hlim, τ, hτ, -⟩ := hb
  obtain ⟨ev, hev⟩ := exists_edge_cotensorEvaluation q hκ.inr_comp_target k
  have hN := hX.isNConnective_map_of_isLocalizationMorphism_zero τ hτ
  generalize hc : cotensorEvaluation q hκ.inr_comp_target k = c at τ hN
  obtain rfl := hc.symm.trans (cotensorEvaluation_eq_overcategoryVertex _ hev)
  obtain ⟨τ', hτ', hm⟩ := exists_edge_of_overcategory τ
  obtain ⟨l₀, hl₀⟩ := exists_isPullbackObject (isCartesianFibration_of_admits hC)
    (homMk (arrowVertexEdge v.1)) (homMk ev)
  obtain ⟨i⟩ := nonempty_iso_iteratedLoopObject_vertex (hL := hA.hasZeroTruncationLimits) hC n v
    ⟨q, hκ.inr_comp_target, hlim, hev⟩ hl₀
  obtain ⟨m, S, ε, α, β, hS, hSs, ⟨j⟩⟩ := exists_isPullbackSquare_fibres
    (isCartesianFibration_of_admits hC) hτ' hl₀ h
  obtain ⟨ε', hε'⟩ := exists_edge_homMk' ((i.symm ≪≫ j).hom ≫ homMk ε)
  exact ⟨ε', hA.isLocalizationMorphism_of_isPullbackObject (isFinal_of_mem_pointedObjects v.2) h hq
    ((hm _).1 hN) hS hSs (i.symm ≪≫ j) hε'⟩

/-- **HTT Proposition 7.2.2.12, on objects.** If `x` is `n`-truncated, for example if `v : 1 ⟶ x` is
an Eilenberg-MacLane object of degree `n`, then the pullback of the homotopy group `πₙ(x) ⟶ x` of
Definition 6.5.1.1 along `v` is `Ωⁿ x`. -/
theorem IsSphereHomotopyGroup.nonempty_iso_iteratedLoopObject {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    (v : (pointedObjects X : SSet.{u + 1}) _⦋0⦌)
    (hv : IsTruncatedObject n ((pointedObjectsTarget X).app (op ⦋0⦌) v)) {y l : X _⦋0⦌}
    {p : Edge y ((arrowEndpoint X 1).app (op ⦋0⦌) v.1)}
    {b : Edge (overcategoryVertex (Edge.id ((arrowEndpoint X 1).app (op ⦋0⦌) v.1)))
      (overcategoryVertex p)} (hb : IsSphereHomotopyGroup n k b)
    (h : IsPullbackObject (homMk (arrowVertexEdge v.1)) (homMk p) l) :
    Nonempty (HomotopyCategory.mk l ≅ HomotopyCategory.mk
      ((iteratedLoopObject X hX.connectivityAmbient.hasZeroTruncationLimits n ≫
        pointedObjectsTarget X).app (op ⦋0⦌) v)) := by
  obtain ⟨ε, hε⟩ := hb.exists_edge_iteratedLoopObject hX v h
  have := isIso_homMk_of_isLocalizationMorphism_zero hε
    (isTruncatedObject_iteratedLoopObject_target
      hX.connectivityAmbient.admitsFiniteColimits_op (by simp) n v (by rwa [zero_add]))
  exact ⟨(asIso (homMk ε)).symm⟩

/-- A factorization of the evaluation `x ^ Sⁿ ⟶ x` into a `1`-connective and a `0`-truncated
morphism computes the homotopy group. -/
private theorem exists_isSphereHomotopyGroup_of_factorization (hC : ConnectivityAmbient C) {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌} {s x s' x' a y l : C _⦋0⦌} {e : Edge s x} {e' : Edge s' x'}
    (he : e.edge = e'.edge) {p : Edge a x} {q : Edge y x} {τ : Edge a y}
    (hp : IsCotensorEvaluation k p) (hτq : homMk τ ≫ homMk q = homMk p) (hτ : IsNConnective 1 τ)
    (hq : IsTruncatedMorphism 0 q) (hl : IsPullbackObject (homMk e) (homMk q) l) :
    ∃ (y : C _⦋0⦌) (p : Edge y x')
      (b : Edge (overcategoryVertex (Edge.id x')) (overcategoryVertex p)),
      IsSphereHomotopyGroup n k b ∧ IsPullbackObject (homMk e') (homMk p) l := by
  obtain rfl : s = s' := by rw [← e.src_eq, he, e'.src_eq]
  obtain rfl : x = x' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext he
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨c, hc, hlim, hp⟩ := hp
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hc
  obtain ⟨σ, hσ⟩ := exists_edge_overcategoryVertex hτq
  have hσ₁ : IsNConnective (connectivityDegreeOfInt (0 + 1))
      (σ.map (simplicialOvercategoryProjection _)) :=
    (isNConnective_iff_of_areHomotopic hσ _).2 hτ
  have hσ₂ : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm σ.edge) :=
    (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ σ).2
      ⟨(isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 q).1 hq,
        fun _ hz ↦ hC.isIso_nativePrecomposition_overcategory σ hσ₁ hz⟩
  have hcp := cotensorEvaluation_eq_overcategoryVertex hc hp
  obtain ⟨b, hb⟩ := exists_edge_homMk'
    (homMk (h.constantPoint k) ≫ homMk (σ.ofEq hcp.symm rfl))
  exact ⟨y, q, b, ⟨c, κ, h, hlim, σ.ofEq hcp.symm rfl, hσ₂, hb.symm⟩, hl⟩

/-- **The functor `πₙ` has the values of Definition 6.5.1.1.** If `L` is the `n`-th homotopy group
of `G : Z ⟶ C_*` then `L(z)` is the pullback along the base point `1 ⟶ x(z)` of the homotopy group
`πₙ(x(z)) ⟶ x(z)`. -/
theorem IsPointedSphereHomotopyGroup.exists_isSphereHomotopyGroup {Z : SSet.{u}} {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌} {G : Z ⟶ (pointedObjects C : SSet.{u})} {L : Z ⟶ C}
    (hL : IsPointedSphereHomotopyGroup n k G L) (hC : ConnectivityAmbient C) (z : Z _⦋0⦌) :
    ∃ (y : C _⦋0⦌) (p : Edge y ((arrowEndpoint C 1).app (op ⦋0⦌) (G.app (op ⦋0⦌) z).1))
      (b : Edge (overcategoryVertex (Edge.id _)) (overcategoryVertex p)),
      IsSphereHomotopyGroup n k b ∧
        IsPullbackObject (homMk (arrowVertexEdge (G.app (op ⦋0⦌) z).1)) (homMk p)
          (L.app (op ⦋0⦌) z) := by
  obtain ⟨a, y, p, q, τ, hp, hτq, hτ, hq, hl⟩ := hL
  have hC' := hC.admitsFiniteColimits_op
  have hl' := hl.map (evalAtVertex z C) fun _ hs ↦
    SliceClassification.isPullbackSquare_evaluation (isCartesianFibration_of_admits hC') hs z
  have hp' := hp.map (evalAtVertex z C) fun q hq ↦ (isLimitDiagram_functor_iff q fun z ↦
      exists_isLimitDiagram_of_admitsFiniteColimits_op hC' (∂Δ[n + 1] : SSet.{u}) _).1 hq z
  have hτq' : homMk (τ.map (evalAtVertex z C)) ≫ homMk (q.map (evalAtVertex z C)) =
      homMk (p.map (evalAtVertex z C)) :=
    (Functor.map_comp (mapHomotopyCategory (evalAtVertex z C)) _ _).symm.trans
      (congrArg (mapHomotopyCategory (evalAtVertex z C)).map hτq)
  rw [evalAtVertex_app_functionSpaceVertexEquiv L z] at hl'
  exact exists_isSphereHomotopyGroup_of_factorization hC (map_basePointEdge_edge G z) hp' hτq'
    (hτ z) (hq z) hl'

end Vertex

/-! ### Eilenberg-MacLane objects -/

section EilenbergMacLane

/-- **The functor of HTT Proposition 7.2.2.12 is `πₙ`.** On the ∞-category `EM_n(X)` of
Eilenberg-MacLane objects of degree `n` of an ∞-topos, the `n`-th homotopy group is a functor
`L : EM_n(X) ⟶ X`, and `L` is equivalent in `Fun(EM_n(X), X)` to the underlying functor of `Ωⁿ`. -/
theorem IsInfinityTopos.exists_sphereHomotopyGroup_eilenbergMacLaneObjects {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ L : (eilenbergMacLaneObjects X n : SSet.{u + 1}) ⟶ X,
      IsPointedSphereHomotopyGroup n k
        (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n)) L ∧
      Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv _ X
          (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects n) ≫
            iteratedLoopObject X hX.connectivityAmbient.hasZeroTruncationLimits n ≫
              pointedObjectsTarget X)) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv _ X L)) := by
  obtain ⟨L, hL⟩ := hX.exists_isPointedSphereHomotopyGroup n k
    (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) n))
  exact ⟨L, hL, hL.nonempty_iso_of_isTruncatedObject hX.connectivityAmbient fun z ↦
    (isEilenbergMacLaneObject_iff.1 (mem_eilenbergMacLaneObjects_iff.1 z.2)).2.1⟩

/-- The iterated loop functor on `EM_{m+1}(C)` is computed by the equivalence
`EM_{m+1}(C) ≃ Grp(EM_m(C))`: take the underlying object in `EM_m(C)`, then apply `Ωᵐ`. -/
theorem eilenbergMacLaneToGroupObjects_iteratedLoopObject {C : SSet.{u}}
    (hC : ConnectivityAmbient C) (m : ℕ) :
    letI := hC.quasicategory
    eilenbergMacLaneToGroupObjects hC m ≫ (groupObjects _).ι ≫ simplicialObjectEvaluation _ 1 ≫
        Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects m) ≫
          iteratedLoopObject C hC.hasZeroTruncationLimits m =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1)) ≫
        iteratedLoopObject C hC.hasZeroTruncationLimits (m + 1) := by
  let := hC.quasicategory
  have h := congrArg (· ≫ iteratedLoopObject C hC.hasZeroTruncationLimits m)
    (eilenbergMacLaneToGroupObjects_evaluation hC m)
  simp only [Category.assoc] at h
  rw [iteratedLoopObject_succ]
  exact h

end EilenbergMacLane

end

end HigherToposTheory
