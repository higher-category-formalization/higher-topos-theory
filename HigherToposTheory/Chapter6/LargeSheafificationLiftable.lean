module

public import HigherToposTheory.Chapter6.LargeSheafification
public import HigherToposTheory.Chapter6.LargeSheafificationFibers
public import HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.LargeSheafification
import all HigherToposTheory.Chapter6.LargeUniverseToposSheaves
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.PresheafConnectivity
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-!
# Liftable points and locality for sheafification of large presheaves

Let `X` be an ∞-topos in the universe `u`, let `Ŝ = spaces.{u + 1}`, and let `L` be a left adjoint
of the inclusion `ι : Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)`. Clause (3) of
[HTT Lemma 6.3.5.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=650) (April 9, 2017,
printed p. 632) says that if `α : F ⟶ G` is a map of large presheaves whose maps `F(c) ⟶ G(c)` have
essentially small homotopy fibers, then so do the maps `LF(c) ⟶ LG(c)`. This module proves two
steps of the source's proof. It does not prove clause (3) itself: the covering argument and the
final assembly are not formalized.

## Main results

- `hasEssentiallySmallFiberAt_sheafification_cylinderComponent`, **the reformulation (3″)**: the
  homotopy fibers of `LF(c) ⟶ LG(c)` over the points of `LG(c)` coming from `G(c)` are essentially
  small. Here the points come from `G(c)` along any natural transformation from the identity to
  `ι ∘ L`, such as the unit of the adjunction.
- `hasEssentiallySmallFiberAt_sheafification_of_smallValues`: the homotopy fibers
  of `LF(c) ⟶ LG(c)` over the image of `LK(c)` are essentially small for every map `K ⟶ G` from a
  presheaf with essentially small values.
- `hasEssentiallySmallValues_colimitConeApex_largeSheaves`: a `u`-small colimit in `Shv_{Ŝ}(X)` of
  sheaves with essentially small values has essentially small values.
- `hasEssentiallySmallValues_of_isCartesianTransformation`, **locality**: for a Cartesian
  transformation into a `u`-small colimit diagram of `Shv_{Ŝ}(X)`, essentially small values of the
  sources over the vertices give essentially small values of the source at the cone point.
  Together with `hasEssentiallySmallValues_of_isPullbackSquare_of_smallValues` (base change), this
  gives the stability under colimits and refinement that the source uses for the sieve `X¹_{/X}`,
  in the form of pullbacks of `LF ⟶ LG` along maps of sheaves.

## The proof of (3″)

As in the source: let `g` be a point of `G(c)`. By the Yoneda lemma (`presheaves.yonedaClassEquiv`)
the component of `g` is the class of the identity under a map `φ : j(c) ⟶ G`, and `j(c)` has
essentially small values because `X` is locally small. Pullbacks of large presheaves are computed
pointwise, so `F ×_G j(c)` has essentially small values by the fiber calculus of
`Chapter6/LargeSheafificationFibers`. Since `L` is left exact, `L(F ×_G j(c))` is a pullback of
`LF ⟶ LG` along `Lφ`, and it has essentially small values by clause (2). The homotopy fibers of
`LF(c) ⟶ LG(c)` over the image of `Lj(c)(c)` are therefore the homotopy fibers of a map between
essentially small spaces. Finally, the naturality square of the unit at `φ` puts the image of `g` in
the path component of such a point.

## The proof of locality

Small colimits of essentially small spaces in `Ŝ` are essentially small: a diagram of such spaces
factors up to homotopy through the inclusion of the small spaces, which preserves small colimits.
Colimits of presheaves are computed pointwise, and the colimit of a diagram of sheaves is the
sheafification of its colimit as presheaves, so clause (2) applies. Colimits are universal in the
∞-topos `Shv_{Ŝ}(X)` (Remark 6.3.5.17), so the sources of a Cartesian transformation into a colimit
diagram form a colimit diagram (Lemma 6.1.3.3).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open CartesianMonoidalCategory (lift)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.LargeUniverseToposSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Pullbacks of large presheaves -/

private theorem small_cospan : FunctorToTypes.Small.{u + 1} (Λ[2, 2] : SSet.{u + 2}) := by
  intro d
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((Λ[2, 2] : SSet.{u + 2}).obj d)
  exact small_of_injective (f := fun x ↦ ULift.up.{u + 1} (e x)) fun a b h ↦
    e.injective (congrArg ULift.down h)

/-- **Pullbacks of large presheaves are computed pointwise.** Evaluation at an object carries
pullback squares of `Fun(Xᵒᵖ, Ŝ)` to pullback squares of `Ŝ`. -/
theorem isPullbackSquare_comp_evalAtVertex {X : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ printedPresheaves X} (hs : IsPullbackSquare s)
    (y : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌) :
    IsPullbackSquare (s ≫ evalAtVertex y spaces.{u + 1}) := by
  have := small_cospan.{u}
  have h := (presheaves.isLimitDiagram_functorSpaces_iff (horn22LeftConeIsoSquare.hom ≫ s)).1 hs y
  rw [Category.assoc] at h
  exact h

/-- Every cospan of large presheaves has a pullback square. -/
theorem exists_isPullbackSquare_printedPresheaves {X : SSet.{u + 1}}
    {a b c : (printedPresheaves X) _⦋0⦌} (ac : Edge a c) (bc : Edge b c) :
    ∃ (x : (printedPresheaves X) _⦋0⦌) (xa : Edge x a) (xb : Edge x b)
      (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ printedPresheaves X), IsPullbackSquare s ∧
        IsSquareWithSides s xa xb ac bc := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact exists_isPullbackSquare_isSquareWithSides (presheaves_arrowTarget_isCartesianFibration X)
    ac bc

/-- Every left adjoint `L` of the inclusion `Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` is left exact. -/
theorem isLeftExact_of_isQuasicategoryLeftAdjoint_largeSheaves {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι) : IsLeftExact L := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hj : AreHomotopic (printedYonedaEmbedding X ≫ L) (smallToLargeSheaves.{u} X) := by
    have h : AreHomotopic ((smallToLargeSheaves.{u} X ≫ (largeSheaves.{u} X).ι) ≫ L)
        (smallToLargeSheaves.{u} X ≫ 𝟙 _) :=
      (areHomotopic_ι_comp_reflector hL).comp_left (smallToLargeSheaves.{u} X)
    rwa [smallToLargeSheaves_ι, Category.comp_id] at h
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).Quasicategory :=
    (quasicategory_ulift_iff X).2 inferInstance
  exact (isInfinityTopos_largeSheaves hX).isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp
    hX.admitsFiniteColimits_op (fun q hq ↦ hL.isColimitDiagram_comp q hq)
    (isLeftExact_of_areHomotopic_of_finiteLimits
      (admitsFiniteColimits_op_ulift hX.admitsFiniteColimits_op) hj.symm
      (isLeftExact_smallToLargeSheaves X hX.admitsFiniteColimits_op))

/-- The sheafification `L`, followed by the inclusion and evaluation at an object, carries pullback
squares of large presheaves to pullback squares of `Ŝ`. -/
theorem isPullbackSquare_comp_sheafification_evalAtVertex {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ printedPresheaves X} (hs : IsPullbackSquare s)
    (y : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌) :
    IsPullbackSquare (s ≫ L ≫ (largeSheaves.{u} X).ι ≫ evalAtVertex y spaces.{u + 1}) := by
  have h₁ : IsPullbackSquare (s ≫ L) :=
    (isLeftExact_of_isQuasicategoryLeftAdjoint_largeSheaves hX hL).isPullbackSquare_comp s hs
  have h₂ : IsPullbackSquare ((s ≫ L) ≫ (largeSheaves.{u} X).ι) := by
    have h := hL.isLimitDiagram_comp _ h₁
    unfold IsPullbackSquare at h ⊢
    rw [Category.assoc] at h
    exact h
  have h₃ := isPullbackSquare_comp_evalAtVertex h₂ y
  simpa only [Category.assoc] using h₃

/-! ### Essentially small values across pullbacks -/

/-- The value at `y` of a presheaf, as the Kan complex of the vertex of `Ŝ` given by evaluation. -/
theorem presheafValue_eq {X : SSet.{u + 1}} (F : (printedPresheaves X) _⦋0⦌)
    (y : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) _⦋0⦌) :
    presheafValue F y =
      (spaces.vertexEquiv ((evalAtVertex y spaces.{u + 1}).app (op ⦋0⦌) F)).obj := by
  unfold presheafValue
  rw [presheafMap_app_eq]

/-- A presheaf of large spaces has essentially small values when its values `F(c)` at the objects
`c` of `X` are essentially small. -/
theorem hasEssentiallySmallValues_iff {X : SSet.{u + 1}} (F : (printedPresheaves X) _⦋0⦌) :
    HasEssentiallySmallValues F ↔
      ∀ c : X _⦋0⦌, IsEssentiallySmallSpace.{u} (presheaves.kanValue F c).obj :=
  ⟨fun h _ ↦ h _, fun h y ↦ h (SSet.opObjEquiv y.down)⟩

/-- **Small values of a base change.** Let `α : F ⟶ G` be a map of large presheaves whose maps
`F(c) ⟶ G(c)` have essentially small homotopy fibers, and let `φ : K ⟶ G` be a map from a presheaf
with essentially small values. Then a pullback `F ×_G K` has essentially small values. -/
theorem hasEssentiallySmallValues_of_isPullbackSquare {X : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ printedPresheaves X} (hs : IsPullbackSquare s)
    {P K F G : (printedPresheaves X) _⦋0⦌} {pK : Edge P K} {pF : Edge P F} {φ : Edge K G}
    {α : Edge F G} (hsq : IsSquareWithSides s pK pF φ α)
    (hα : ∀ c b, HasEssentiallySmallFiberAt (presheaves.kanValueMap α c).hom b)
    (hK : HasEssentiallySmallValues K) : HasEssentiallySmallValues P := by
  refine (hasEssentiallySmallValues_iff P).2 fun c ↦ ?_
  let e := evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 1}
  exact IsPullbackSquare.isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt
    (isPullbackSquare_comp_evalAtVertex hs _)
    ((hsq.comp e).of_edge_eq (xa' := presheaves.valueEdge pK c) (xb' := presheaves.valueEdge pF c)
      (ac' := presheaves.valueEdge φ c) (bc' := presheaves.valueEdge α c) rfl rfl rfl rfl)
    ((hasEssentiallySmallValues_iff K).1 hK c) fun _ ↦ hα c _

/-- A map between presheaves with essentially small values has essentially small homotopy fibers at
every object. -/
theorem hasEssentiallySmallFiberAt_kanValueMap_of_smallValues {X : SSet.{u + 1}}
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G) (hF : HasEssentiallySmallValues F)
    (hG : HasEssentiallySmallValues G) (c : X _⦋0⦌) (b : (presheaves.kanValue G c).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt (presheaves.kanValueMap α c).hom b :=
  hasEssentiallySmallFiberAt_spacesHom _ ((hasEssentiallySmallValues_iff F).1 hF c)
    ((hasEssentiallySmallValues_iff G).1 hG c) b

/-- **Base change between presheaves with small values.** In a pullback square of large presheaves
whose corners `K`, `F` and `G` have essentially small values, the fourth corner has essentially
small values. -/
theorem hasEssentiallySmallValues_of_isPullbackSquare_of_smallValues {X : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ printedPresheaves X} (hs : IsPullbackSquare s)
    {P K F G : (printedPresheaves X) _⦋0⦌} {pK : Edge P K} {pF : Edge P F} {φ : Edge K G}
    {α : Edge F G} (hsq : IsSquareWithSides s pK pF φ α) (hF : HasEssentiallySmallValues F)
    (hG : HasEssentiallySmallValues G) (hK : HasEssentiallySmallValues K) :
    HasEssentiallySmallValues P :=
  hasEssentiallySmallValues_of_isPullbackSquare hs hsq
    (hasEssentiallySmallFiberAt_kanValueMap_of_smallValues α hF hG) hK

/-- **Small homotopy fibers over the image of a small presheaf.** Let `X` be an ∞-topos, let `L` be
a left adjoint of the inclusion `Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)`, and let `α : F ⟶ G` be a map of large
presheaves such that the maps `F(c) ⟶ G(c)` have essentially small homotopy fibers. Let
`φ : K ⟶ G` be a map from a presheaf with essentially small values. Then for every object `c` and
every point `t` of `LK(c)`, the homotopy fiber of `LF(c) ⟶ LG(c)` over the image of `t` is
essentially small.

As in the proof of (3″) in the source: `F ×_G K` has essentially small values, hence so does
`L(F ×_G K) ≃ LF ×_{LG} LK` by (2), and the homotopy fiber over the image of `t` is the homotopy
fiber of `L(F ×_G K)(c) ⟶ LK(c)` over `t`, a map between essentially small spaces. -/
theorem hasEssentiallySmallFiberAt_sheafification_of_smallValues {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    (hα : ∀ c b, HasEssentiallySmallFiberAt (presheaves.kanValueMap α c).hom b)
    {K : (printedPresheaves X) _⦋0⦌} (hK : HasEssentiallySmallValues K) (φ : Edge K G)
    (c : X _⦋0⦌)
    (t : (presheaves.kanValue ((L ≫ (largeSheaves.{u} X).ι).app (op ⦋0⦌) K) c).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt (presheaves.kanValueMap (α.map (L ≫ (largeSheaves.{u} X).ι)) c).hom
      ((presheaves.kanValueMap (φ.map (L ≫ (largeSheaves.{u} X).ι)) c).hom.app _ t) := by
  obtain ⟨P, pK, pF, s, hs, hsq⟩ := exists_isPullbackSquare_printedPresheaves φ α
  have hP := hasEssentiallySmallValues_of_isPullbackSquare hs hsq hα hK
  have hLP := (hasEssentiallySmallValues_iff _).1
    (hasEssentiallySmallValues_sheafification hX hL hP) c
  have hLK := (hasEssentiallySmallValues_iff _).1
    (hasEssentiallySmallValues_sheafification hX hL hK) c
  let ι := (largeSheaves.{u} X).ι
  let M := L ≫ ι ≫ evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 1}
  have hsq' := (hsq.comp M).of_edge_eq (xa' := presheaves.valueEdge (pK.map (L ≫ ι)) c)
    (xb' := presheaves.valueEdge (pF.map (L ≫ ι)) c)
    (ac' := presheaves.valueEdge (φ.map (L ≫ ι)) c)
    (bc' := presheaves.valueEdge (α.map (L ≫ ι)) c) rfl rfl rfl rfl
  exact (IsPullbackSquare.hasEssentiallySmallFiberAt_iff
    (isPullbackSquare_comp_sheafification_evalAtVertex hX hL hs _) hsq' t).1
    (hasEssentiallySmallFiberAt_spacesHom _ hLP hLK t)

/-! ### Liftable points -/

/-- A square of `Ŝ` commutes on path components. -/
theorem _root_.HigherToposTheory.IsSquareWithSides.mapπ₀_spacesHom
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1}}
    {x a b c : spaces.{u + 1} _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) (p : π₀ (spaces.vertexEquiv x).obj) :
    mapπ₀ (spacesHom ac).hom (mapπ₀ (spacesHom xa).hom p) =
      mapπ₀ (spacesHom bc).hom (mapπ₀ (spacesHom xb).hom p) := by
  have h' := ConcreteCategory.congr_hom (congrArg spacesπ₀.map h.homMk_comp_eq) p
  simp only [Functor.map_comp, types_comp_apply, spacesπ₀_map_homMk] at h'
  exact h'

/-- Points of `Y` in the same path component have the same essentially small homotopy fibers. -/
theorem hasEssentiallySmallFiberAt_iff_of_π₀_mk_eq {X Y : SSet.{u + 1}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) {y₀ y₁ : Y _⦋0⦌} (h : π₀.mk y₀ = π₀.mk y₁) :
    HasEssentiallySmallFiberAt f y₀ ↔ HasEssentiallySmallFiberAt f y₁ := by
  let P : π₀ Y → Prop := π₀.lift (HasEssentiallySmallFiberAt f) fun _ _ e ↦
    propext (hasEssentiallySmallFiberAt_iff_of_edge f e)
  exact Iff.of_eq (congrArg P h)

/-- The endpoints of the edge `lift (const K) 𝟙 ≫ H` of a cylinder `H`. -/
private theorem edgeVertex_lift_const_comp {P Q : SSet.{u}} (K : P _⦋0⦌)
    (H : P ⊗ (Δ[1] : SSet.{u}) ⟶ Q) (i : Fin 2) : edgeVertex (lift (SSet.const K) (𝟙 _) ≫ H) i =
      (lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H).app (op ⦋0⦌) K := by
  have key : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) ≫ lift (SSet.const K) (𝟙 _) =
      SSet.yonedaEquiv.symm K ≫ lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    simp [CartesianMonoidalCategory.comp_lift]
  have h₁ : edgeVertex (lift (SSet.const K) (𝟙 _) ≫ H) i = SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) ≫ lift (SSet.const K) (𝟙 _) ≫ H) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h₁, ← Category.assoc, key, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The component at `x` of a cylinder `H : C × Δ¹ ⟶ C` from the identity of `C` to `R`: the edge
`x ⟶ R x` traced out by `x` under `H`. -/
def cylinderComponent {C : SSet.{u}} {R : C ⟶ C} {H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C}
    (h₀ : ι₀ ≫ H = 𝟙 C) (h₁ : ι₁ ≫ H = R) (x : C _⦋0⦌) : Edge x (R.app (op ⦋0⦌) x) :=
  (edgeOfMap (lift (SSet.const x) (𝟙 _) ≫ H)).ofEq
    ((edgeVertex_lift_const_comp x H 0).trans (congrArg (fun h ↦ h.app (op ⦋0⦌) x) h₀ :))
    ((edgeVertex_lift_const_comp x H 1).trans (congrArg (fun h ↦ h.app (op ⦋0⦌) x) h₁ :))

/-- The edge `cylinderComponent h₀ h₁ x` is the restriction of `H` to `{x} × Δ¹`. -/
theorem yonedaEquiv_symm_cylinderComponent_edge {C : SSet.{u}} {R : C ⟶ C}
    {H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C} (h₀ : ι₀ ≫ H = 𝟙 C) (h₁ : ι₁ ≫ H = R) (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (cylinderComponent h₀ h₁ x).edge = lift (SSet.const x) (𝟙 _) ≫ H :=
  SSet.yonedaEquiv.symm_apply_apply _

/-- **The naturality square of a cylinder.** Let `H : C × Δ¹ ⟶ C` be a natural transformation
from the identity of `C` to `R`. For an edge `φ : x ⟶ y`, the square `φ × Δ¹` followed by `H` has
sides `φ`, the components `x ⟶ R x` and `y ⟶ R y` of `H`, and `R φ`. -/
theorem isSquareWithSides_cylinder {C : SSet.{u}} {R : C ⟶ C}
    {H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C} (h₀ : ι₀ ≫ H = 𝟙 C) (h₁ : ι₁ ≫ H = R)
    {x y : C _⦋0⦌} (φ : Edge x y) :
    IsSquareWithSides ((SSet.yonedaEquiv.symm φ.edge ▷ (Δ[1] : SSet.{u})) ≫ H) φ
      (cylinderComponent h₀ h₁ x) (cylinderComponent h₀ h₁ y) (φ.map R) := by
  let f : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm φ.edge
  have hf (i : Fin 2) (z : C _⦋0⦌) (hz : edgeVertex f i = z) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (f ▷ (Δ[1] : SSet.{u})) =
        lift (SSet.const z) (𝟙 _) := by
    rw [CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp, ← hz]
  constructor
  · change f = ι₀ ≫ (f ▷ _) ≫ H
    rw [ι₀_comp_assoc, h₀, Category.comp_id]
  · rw [yonedaEquiv_symm_cylinderComponent_edge, ← Category.assoc,
      hf 0 x ((edge_δ_one f).symm.trans (by simp [f]))]
  · rw [yonedaEquiv_symm_cylinderComponent_edge, ← Category.assoc,
      hf 1 y ((edge_δ_zero f).symm.trans (by simp [f]))]
  · change SSet.yonedaEquiv.symm (R.app _ φ.edge) = ι₁ ≫ (f ▷ _) ≫ H
    rw [ι₁_comp_assoc, h₁, SSet.yonedaEquiv_symm_comp]

/-- **Liftable points, HTT Lemma 6.3.5.28 (3″).** Let `X` be an ∞-topos, let `L` be a left adjoint
of the inclusion `Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)`, and let `α : F ⟶ G` be a map of large presheaves such
that the maps `F(c) ⟶ G(c)` have essentially small homotopy fibers. Let `H` be a natural
transformation from the identity to `ι ∘ L`, such as the unit of the adjunction
(`IsQuasicategoryLeftAdjoint.exists_unitCylinder`), with component `u : G ⟶ LG`. Then for every
object `c` and every point `g` of `G(c)`, the homotopy fiber of `LF(c) ⟶ LG(c)` over `u(g)` is
essentially small.

The point `g` corresponds to a map `φ : j(c) ⟶ G` by the Yoneda lemma, and `j(c)` has essentially
small values since `X` is locally small. By the naturality square of `H` at `φ`, the point `u(g)`
lies in the path component of the image of a point of `Lj(c)(c)` under `Lφ`. -/
theorem hasEssentiallySmallFiberAt_sheafification_cylinderComponent {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    (hα : ∀ c b, HasEssentiallySmallFiberAt (presheaves.kanValueMap α c).hom b)
    {H : printedPresheaves X ⊗ (Δ[1] : SSet.{u + 2}) ⟶ printedPresheaves X}
    (h₀ : ι₀ ≫ H = 𝟙 _) (h₁ : ι₁ ≫ H = L ≫ (largeSheaves.{u} X).ι)
    (c : X _⦋0⦌) (g : (presheaves.kanValue G c).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt (presheaves.kanValueMap (α.map (L ≫ (largeSheaves.{u} X).ι)) c).hom
      ((presheaves.kanValueMap (cylinderComponent h₀ h₁ G) c).hom.app _ g) := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let ι := (largeSheaves.{u} X).ι
  -- the map `φ : j(c) ⟶ G` classifying the component of `g`
  obtain ⟨η, hη⟩ := (presheaves.bijective_yonedaClass c G).2 (π₀.mk g)
  obtain ⟨φ, rfl⟩ := exists_edge_of_homotopyCategory_hom η
  rw [presheaves.yonedaClass_homMk] at hη
  obtain ⟨i, hi⟩ := π₀.mk_surjective (presheaves.yonedaPoint c)
  have hK : HasEssentiallySmallValues (printedYonedaVertex c) :=
    hasEssentiallySmallValues_printedYonedaEmbedding
      (InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos.{u, u + 1} hX)
      (ULift.up c)
  have hsq := ((isSquareWithSides_cylinder h₀ h₁ φ).comp
    (evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 1})).of_edge_eq
    (xa' := presheaves.valueEdge φ c)
    (xb' := presheaves.valueEdge (cylinderComponent h₀ h₁ (printedYonedaVertex c)) c)
    (ac' := presheaves.valueEdge (cylinderComponent h₀ h₁ G) c)
    (bc' := presheaves.valueEdge (φ.map (L ≫ ι)) c) rfl rfl rfl rfl
  have key := hsq.mapπ₀_spacesHom (π₀.mk i)
  change mapπ₀ (presheaves.kanValueMap (cylinderComponent h₀ h₁ G) c).hom
      (mapπ₀ (presheaves.kanValueMap φ c).hom _) =
    mapπ₀ (presheaves.kanValueMap (φ.map (L ≫ ι)) c).hom
      (mapπ₀ (presheaves.kanValueMap (cylinderComponent h₀ h₁ (printedYonedaVertex c)) c).hom _)
    at key
  rw [← hi] at hη
  simp only [mapπ₀_mk] at key hη
  exact (hasEssentiallySmallFiberAt_iff_of_π₀_mk_eq _
    ((congrArg (mapπ₀ (presheaves.kanValueMap (cylinderComponent h₀ h₁ G) c).hom) hη).symm.trans
      key)).2 (hasEssentiallySmallFiberAt_sheafification_of_smallValues hX hL α hα hK φ c _)

/-! ### Small colimits of essentially small values -/

/-- A vertex of `Ŝ` in the image of `spacesValueUniverseLift` is essentially small. -/
private theorem isEssentiallySmallSpace_spacesValueUniverseLift
    (w : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv (spacesValueUniverseLift.{u}.app (op ⦋0⦌) w)).obj := by
  rw [← spacesValueUniverseLiftToEssSmall_ι]
  exact (mem_fullSubcategory_obj_zero _ _).1
    (spacesValueUniverseLiftToEssSmall.{u}.app (op ⦋0⦌) w).property

/-- **Small colimits of essentially small spaces.** A `u`-small colimit in `Ŝ` of essentially
`u`-small spaces is essentially `u`-small. -/
theorem isEssentiallySmallSpace_colimitConeApex {K : SSet.{u + 2}} [hK : FunctorToTypes.Small.{u} K]
    {q : simplicialRightCone K ⟶ spaces.{u + 1}} (hq : IsColimitDiagram q)
    (hd : ∀ k : K _⦋0⦌, IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)).obj) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (colimitConeApex q)).obj := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  have : FunctorToTypes.Small.{u + 1} K := small_u_to_succ
  let A := FunctorToTypes.shrink.{u + 1} K
  have hA : FunctorToTypes.Small.{u} A := fun d ↦ by
    have := hK d
    exact small_map (equivShrink.{u + 1} (K.obj d)).symm
  let e : U.obj A ≅ K := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
  let F : U.obj A ⟶ spaces.{u + 1} := e.hom ≫ simplicialRightConeDiagram.app K ≫ q
  obtain ⟨F₀, hF₀⟩ := exists_smallSpaceFactorization_of_essentiallySmall F (fun a ↦ hd _)
  obtain ⟨q₀, hq₀b, hq₀⟩ := exists_colimitDiagram_spaces F₀
  have : FunctorToTypes.Small.{u} (U.obj A) := IndAmbient.small_lift A
  let q₁ := IndAmbient.liftCone.{u + 1, u + 2} q₀ ≫ spacesValueUniverseLift.{u}
  have hq₁ : IsColimitDiagram q₁ := preservesSmallColimits_spacesValueUniverseLift _
    ((IndAmbient.isColimitDiagram_liftCone_iff q₀).2 hq₀)
  let q' := simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q
  have hq' : IsColimitDiagram q' := (isColimitDiagram_iff_of_iso e q).1 hq
  have hb' : simplicialRightConeDiagram.app (U.obj A) ≫ q' = F := by
    change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map _ ≫ q =
      e.hom ≫ simplicialJoinInl _ _ ≫ q
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    rfl
  have hb₁ : simplicialRightConeDiagram.app (U.obj A) ≫ q₁ =
      U.map F₀ ≫ spacesValueUniverseLift := by
    rw [IndAmbient.liftCone_diagram_assoc, hq₀b]
  obtain ⟨iso⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hq₁ hq'
    (by rw [hb₁, hb']; exact hF₀)
  have h₁ : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv (colimitConeApex q₁)).obj := by
    have h : colimitConeApex q₁ = spacesValueUniverseLift.{u}.app (op ⦋0⦌)
        (colimitConeApex (IndAmbient.liftCone.{u + 1, u + 2} q₀)) :=
      SSet.yonedaEquiv_comp _ _
    rw [h]
    exact isEssentiallySmallSpace_spacesValueUniverseLift _
  have hapex : colimitConeApex q' = colimitConeApex q := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map _ ≫ q) =
      SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ q)
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    rfl
  rw [← hapex]
  exact isEssentiallySmallSpace_vertexEquiv_of_iso iso h₁

/-- **Small colimits of presheaves with small values.** A `u`-small colimit of large presheaves
with essentially small values has essentially small values. Colimits of presheaves are computed
pointwise. -/
theorem hasEssentiallySmallValues_colimitConeApex {X : SSet.{u + 1}} {K : SSet.{u + 2}}
    [FunctorToTypes.Small.{u} K] {q : simplicialRightCone K ⟶ printedPresheaves X}
    (hq : IsColimitDiagram q)
    (hd : ∀ k : K _⦋0⦌, HasEssentiallySmallValues ((simplicialRightConeDiagram.app K ≫ q).app
      (op ⦋0⦌) k)) :
    HasEssentiallySmallValues (colimitConeApex q) := by
  have : FunctorToTypes.Small.{u + 1} K := small_u_to_succ
  intro y
  rw [presheafValue_eq]
  have h := isEssentiallySmallSpace_colimitConeApex
    ((isColimitDiagram_functorSpaces_iff q).1 hq y) fun k ↦ by
      have := hd k y
      rw [presheafValue_eq] at this
      exact this
  exact h

/-- **Small colimits of sheaves with small values.** Let `X` be an ∞-topos. A `u`-small colimit in
`Shv_{Ŝ}(X)` of sheaves with essentially small values has essentially small values.

The colimit is the sheafification of the colimit of presheaves, which has essentially small values
by `hasEssentiallySmallValues_colimitConeApex`, so (2) applies. -/
theorem hasEssentiallySmallValues_colimitConeApex_largeSheaves {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 2}}
    [FunctorToTypes.Small.{u} K] {q : simplicialRightCone K ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hq : IsColimitDiagram q)
    (hd : ∀ k : K _⦋0⦌, HasEssentiallySmallValues ((largeSheaves.{u} X).ι.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
    HasEssentiallySmallValues ((largeSheaves.{u} X).ι.app (op ⦋0⦌) (colimitConeApex q)) := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : FunctorToTypes.Small.{u + 1} K := small_u_to_succ
  let ι := (largeSheaves.{u} X).ι
  obtain ⟨L, hL⟩ := exists_leftAdjoint_largeSheaves_ι X
  obtain ⟨qP, hqPb, hqP⟩ := exists_colimitDiagram_functorSpaces (K := K)
    (simplicialRightConeDiagram.app K ≫ q ≫ ι)
  have hP : HasEssentiallySmallValues (colimitConeApex qP) :=
    hasEssentiallySmallValues_colimitConeApex hqP fun k ↦ by
      rw [hqPb]
      exact hd k
  have hqL : IsColimitDiagram (qP ≫ L) := hL.isColimitDiagram_comp _ hqP
  have hbase : AreHomotopic (simplicialRightConeDiagram.app K ≫ q)
      (simplicialRightConeDiagram.app K ≫ qP ≫ L) := by
    have h := (areHomotopic_ι_comp_reflector hL).comp_left (simplicialRightConeDiagram.app K ≫ q)
    rw [← Category.assoc, hqPb]
    have h' := h.symm
    erw [Category.comp_id] at h'
    simp only [Category.assoc] at h'
    exact h'
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hq hqL hbase
  have happ : colimitConeApex (qP ≫ L) = L.app (op ⦋0⦌) (colimitConeApex qP) :=
    SSet.yonedaEquiv_comp _ _
  rw [happ] at e
  have e' := (mapHomotopyCategory ι).mapIso e
  rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk] at e'
  exact HasEssentiallySmallValues.of_iso e'.symm (hasEssentiallySmallValues_sheafification hX hL hP)

/-- **Locality of small values under colimits.** Let `X` be an ∞-topos, and let `β` be a Cartesian
transformation of `u`-small diagrams in `Shv_{Ŝ}(X)` whose target is a colimit diagram. If the
sources of the components of `β` over the vertices of the diagram have essentially small values,
then so does the source of its component at the cone point.

Colimits in the ∞-topos `Shv_{Ŝ}(X)` are universal (Remark 6.3.5.17 and Proposition 6.1.3.10),
so the source of `β` is a colimit diagram (Lemma 6.1.3.3), and
`hasEssentiallySmallValues_colimitConeApex_largeSheaves` applies. In the proof of HTT Lemma
6.3.5.28 (3), the component at the cone point is a pullback of `LF ⟶ LG` along a map from a
colimit, and the components over the vertices are the pullbacks along the colimit legs. -/
theorem hasEssentiallySmallValues_of_isCartesianTransformation {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {K : SSet.{u + 2}}
    [FunctorToTypes.Small.{u} K]
    {β : simplicialRightCone K ⟶
      (ihom (Δ[1] : SSet.{u + 2})).obj (largeSheaves.{u} X : SSet.{u + 2})}
    (hβ : IsCartesianTransformation β) (hq : IsColimitDiagram (β ≫ arrowEndpoint _ 1))
    (hd : ∀ k : K _⦋0⦌, HasEssentiallySmallValues ((largeSheaves.{u} X).ι.app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app K ≫ β ≫ arrowEndpoint _ 0).app (op ⦋0⦌) k))) :
    HasEssentiallySmallValues
      ((largeSheaves.{u} X).ι.app (op ⦋0⦌) (colimitConeApex (β ≫ arrowEndpoint _ 0))) := by
  have hE := isInfinityTopos_largeSheaves hX
  have : FunctorToTypes.Small.{u + 1} K := small_u_to_succ
  have hU : HasUniversalColimitsOfShape K (largeSheaves.{u} X : SSet.{u + 2}) :=
    hE.hasSmallUniversalColimits_anyUniverse K
  have h₀ := (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1
    (exists_isInfinityColimit_of_admitsSmallColimits hE.admitsSmallColimits K)).1 hU β hβ hq
  exact hasEssentiallySmallValues_colimitConeApex_largeSheaves hX h₀ fun k ↦ by
    simpa only [Category.assoc] using hd k

end

end HigherToposTheory.LargeUniverseToposSheaves
