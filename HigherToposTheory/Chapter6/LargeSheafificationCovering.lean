module

public import HigherToposTheory.Chapter6.LargeSheafificationLiftable
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.LargeSheafification
import all HigherToposTheory.Chapter6.LargeUniverseToposSheaves
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.PresheafConnectivity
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
import HigherToposTheory.Chapter6.ColimitTransformations
import all HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.CartesianTransformations
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import all HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.CanonicalTopologyEffectiveEpimorphisms
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import all HigherToposTheory.Chapter6.LargeSheafTopoi
import HigherToposTheory.Chapter5.AdjunctionColimitGeneration
import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence
import HigherToposTheory.Chapter6.MonomorphismFactorization
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.CoproductSubobjects
import HigherToposTheory.Chapter5.YonedaColimitGeneration
import all HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SquareShapeComparison

/-!
# HTT Lemma 6.3.5.28 (3): sheafification of maps with small fibers

Let `X` be an ∞-topos in the universe `u`, let `Ŝ = spaces.{u + 1}`, and let `L` be a left adjoint
of the inclusion `ι : Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)`. Clause (3) of
[HTT Lemma 6.3.5.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=650) (April 9, 2017,
printed p. 632) says that if `α : F ⟶ G` is a map of large presheaves whose maps `F(c) ⟶ G(c)` have
essentially small homotopy fibers, then so do the maps `LF(c) ⟶ LG(c)`. This module completes the
proof, using the liftable points (3″) and the locality of
`Chapter6/LargeSheafificationLiftable`.

## Main results

- `hasEssentiallySmallFiberAt_sheafification`: **HTT Lemma 6.3.5.28 (3)**.
- `IsSmallFibered β ψ`: a map `ψ : Z ⟶ B` of the homotopy category of large presheaves is
  *small-fibred* for `β : A ⟶ B` if the homotopy fibers of `A(c) ⟶ B(c)` over the points coming from
  `Z(c)` are essentially small. For `ψ` a map of sheaves into `LG` and `β = ιLα`, this says that the
  pullback of `LF ⟶ LG` along `ψ` has small fibers over `Z`; the maps with small-valued pullback in
  the source's argument are the small-fibred maps out of small-valued sheaves.
- `isSmallFibered_of_isColimitDiagram` and `isSmallFibered_of_isEffectiveEpimorphism`, **locality**:
  small-fibred maps glue along `u`-small colimits and descend along effective epimorphisms of
  sheaves with essentially small values.
- `isIso_of_forall_comp_unit`: a monomorphism into `Y` through which every liftable map
  `j(d) ⟶ Y` factors is an equivalence.
- `isSmallFibered_smallToLargeSheaves`: every map `j(x) ⟶ LG` is small-fibred for `ιLα`.

## The proof

This follows the source's proof, except that the colimit-stable sieve of good maps is never
represented as a subobject of `X`. Fix `η : j(x) ⟶ LG` and call a map `g : Z ⟶ j(x)` of sheaves
*good* if `g ≫ η` is small-fibred. Good maps are closed under precomposition, and every liftable map
is good by (3″) (`isSmallFibered_comp_unit`).

Let `A` be a small set of objects generating `X` under small colimits
(`exists_small_generatesUnderSmallColimits_ulift`), and let `q : Y ⟶ j(x)` be the map out of the
coproduct of the sheaves `j(a)` over the good maps `j(a) ⟶ j(x)` with `a` in `A`. Then `q ≫ η` is
small-fibred by locality. To see that `q` is an effective epimorphism, let `m` be a monomorphism
through which `q` factors. Every good map out of `j(a)` factors through `m`, hence so does every good
map out of every `j(d)`, since `j` preserves small colimits and factoring through a monomorphism is
stable under colimits (`exists_comp_of_generatesUnderSmallColimits`). In particular every liftable
map factors through `m`. Put `T = G ×_{ιLG} ιj(x)`. The pullback of `ιm` to `T` is an equivalence, as
every point of `T` over a representable is liftable, so `T ⟶ ιj(x)` factors through `ιm`. Its adjoint
`LT ⟶ j(x)` is an equivalence, because `L` is left exact and inverts the unit, so `m` is an
equivalence (`isIso_of_forall_comp_unit`).

So `η` is small-fibred: the pullback of `LF ⟶ LG` along `η` is the descent of its pullback along
`q`, and the terms of the Čech nerve of `q` have essentially small values
(`hasEssentiallySmallValues_of_isEffectiveEpimorphism`). Finally a point `b` of `LG(c)` is, by
Yoneda, a map `η : j(c) ⟶ LG`, and the homotopy fiber over `b` is the one over the image of the
identity of `j(c)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.LargeUniverseToposSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X : SSet.{u + 1}}

/-! ### Small-fibred maps -/

/-- The path components of `B(c)` over which the homotopy fibers of `β : A ⟶ B` at `c` are
essentially small. -/
def smallFiberClass {A B : (printedPresheaves X) _⦋0⦌} (β : Edge A B) (c : X _⦋0⦌) :
    π₀ (presheaves.kanValue B c).obj → Prop :=
  π₀.lift (HasEssentiallySmallFiberAt (presheaves.kanValueMap β c).hom) fun _ _ e ↦
    propext (hasEssentiallySmallFiberAt_iff_of_edge _ e)

theorem smallFiberClass_mk {A B : (printedPresheaves X) _⦋0⦌} (β : Edge A B) (c : X _⦋0⦌)
    (b : (presheaves.kanValue B c).obj _⦋0⦌) :
    smallFiberClass β c (π₀.mk b) ↔ HasEssentiallySmallFiberAt (presheaves.kanValueMap β c).hom b :=
  Iff.rfl

/-- A map `ψ : Z ⟶ B` of the homotopy category of large presheaves is *small-fibred* for
`β : A ⟶ B` if the homotopy fibers of `A(c) ⟶ B(c)` over all points of `B(c)` in the image of `Z(c)`
are essentially small. Points of `Z(c)` are taken up to homotopy, as maps `j(c) ⟶ Z`. -/
def IsSmallFibered {A B Z : (printedPresheaves X) _⦋0⦌} (β : Edge A B)
    (ψ : HomotopyCategory.mk Z ⟶ HomotopyCategory.mk B) : Prop :=
  ∀ (c : X _⦋0⦌) (η : HomotopyCategory.mk (X := printedPresheaves X) (printedYonedaVertex c) ⟶
      HomotopyCategory.mk Z), smallFiberClass β c (presheaves.yonedaClass (η ≫ ψ))

theorem IsSmallFibered.comp {A B Y Z : (printedPresheaves X) _⦋0⦌} {β : Edge A B}
    {ψ : HomotopyCategory.mk Z ⟶ HomotopyCategory.mk B} (h : IsSmallFibered β ψ)
    (φ : HomotopyCategory.mk Y ⟶ HomotopyCategory.mk Z) : IsSmallFibered β (φ ≫ ψ) :=
  fun c η ↦ by simpa only [Category.assoc] using h c (η ≫ φ)

/-- Being small-fibred only depends on the morphism of the homotopy category. -/
theorem IsSmallFibered.of_eq {A B Z : (printedPresheaves X) _⦋0⦌} {β : Edge A B}
    {ψ ψ' : HomotopyCategory.mk Z ⟶ HomotopyCategory.mk B} (h : IsSmallFibered β ψ)
    (e : ψ = ψ') : IsSmallFibered β ψ' :=
  e ▸ h

/-- A map represented by an edge `p` is small-fibred when the homotopy fibers over the images of
the points of `Z(c)` under `p` are essentially small. -/
theorem isSmallFibered_homMk_iff [X.Quasicategory] {A B Z : (printedPresheaves X) _⦋0⦌}
    (β : Edge A B) (p : Edge Z B) :
    IsSmallFibered β (homMk p) ↔ ∀ (c : X _⦋0⦌) (z : (presheaves.kanValue Z c).obj _⦋0⦌),
      HasEssentiallySmallFiberAt (presheaves.kanValueMap β c).hom
        ((presheaves.kanValueMap p c).hom.app _ z) := by
  constructor
  · intro h c z
    obtain ⟨η, hη⟩ := (presheaves.bijective_yonedaClass c Z).2 (π₀.mk z)
    have h' := h c η
    rw [presheaves.yonedaClass_comp, hη, mapπ₀_mk] at h'
    exact h'
  · intro h c η
    rw [presheaves.yonedaClass_comp]
    obtain ⟨z, hz⟩ := π₀.mk_surjective (presheaves.yonedaClass η)
    rw [← hz, mapπ₀_mk]
    exact h c z

/-- The composite of two edges is small-fibred when the homotopy fibers over the images of the
points of `Z(c)` are essentially small. -/
theorem isSmallFibered_homMk_comp_homMk_iff [X.Quasicategory]
    {A B Y Z : (printedPresheaves X) _⦋0⦌} (β : Edge A B) (p : Edge Z Y) (q : Edge Y B) :
    IsSmallFibered β (homMk p ≫ homMk q) ↔ ∀ (c : X _⦋0⦌) (z : (presheaves.kanValue Z c).obj _⦋0⦌),
      HasEssentiallySmallFiberAt (presheaves.kanValueMap β c).hom
        ((presheaves.kanValueMap q c).hom.app _ ((presheaves.kanValueMap p c).hom.app _ z)) := by
  constructor
  · intro h c z
    obtain ⟨η, hη⟩ := (presheaves.bijective_yonedaClass c Z).2 (π₀.mk z)
    have h' := h c η
    rw [← Category.assoc, presheaves.yonedaClass_comp, presheaves.yonedaClass_comp, hη, mapπ₀_mk,
      mapπ₀_mk] at h'
    exact h'
  · intro h c η
    rw [← Category.assoc, presheaves.yonedaClass_comp, presheaves.yonedaClass_comp]
    obtain ⟨z, hz⟩ := π₀.mk_surjective (presheaves.yonedaClass η)
    rw [← hz, mapπ₀_mk, mapπ₀_mk]
    exact h c z

/-! ### Homotopy fibers across pullback squares of large presheaves -/

/-- **Homotopy fibers across pullback squares of large presheaves.** In a pullback square of large
presheaves with left side `pZ : P ⟶ Z`, bottom side `ψ : Z ⟶ W` and right side `β : V ⟶ W`, the
homotopy fiber of `P(c) ⟶ Z(c)` over a point `z` is essentially small exactly when the homotopy fiber
of `V(c) ⟶ W(c)` over the image of `z` is. -/
theorem hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ printedPresheaves X} (hs : IsPullbackSquare s)
    {P Z V W : (printedPresheaves X) _⦋0⦌} {pZ : Edge P Z} {pV : Edge P V} {ψ : Edge Z W}
    {β : Edge V W} (hsq : IsSquareWithSides s pZ pV ψ β) (c : X _⦋0⦌)
    (z : (presheaves.kanValue Z c).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt (presheaves.kanValueMap pZ c).hom z ↔
      HasEssentiallySmallFiberAt (presheaves.kanValueMap β c).hom
        ((presheaves.kanValueMap ψ c).hom.app _ z) := by
  let e := evalAtVertex (printedYonedaEvaluationVertex c) spaces.{u + 1}
  exact IsPullbackSquare.hasEssentiallySmallFiberAt_iff (isPullbackSquare_comp_evalAtVertex hs _)
    ((hsq.comp e).of_edge_eq (xa' := presheaves.valueEdge pZ c) (xb' := presheaves.valueEdge pV c)
      (ac' := presheaves.valueEdge ψ c) (bc' := presheaves.valueEdge β c) rfl rfl rfl rfl) z

/-- In a pullback square of large presheaves with left side `pZ : P ⟶ Z`, bottom side `ψ : Z ⟶ W`
and right side `β : V ⟶ W`, the map `ψ` is small-fibred for `β` exactly when all homotopy fibers of
the maps `P(c) ⟶ Z(c)` are essentially small. -/
theorem isSmallFibered_iff_of_isPullbackSquare [X.Quasicategory]
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ printedPresheaves X} (hs : IsPullbackSquare s)
    {P Z V W : (printedPresheaves X) _⦋0⦌} {pZ : Edge P Z} {pV : Edge P V} {ψ : Edge Z W}
    {β : Edge V W} (hsq : IsSquareWithSides s pZ pV ψ β) :
    IsSmallFibered β (homMk ψ) ↔
      ∀ c z, HasEssentiallySmallFiberAt (presheaves.kanValueMap pZ c).hom z := by
  rw [isSmallFibered_homMk_iff]
  exact forall_congr' fun c ↦ forall_congr' fun z ↦
    (hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare hs hsq c z).symm

/-- In a pullback square of large presheaves as in `isSmallFibered_iff_of_isPullbackSquare`, if `Z` has
essentially small values, then `ψ` is small-fibred for `β` exactly when `P` has essentially small
values. -/
theorem isSmallFibered_iff_hasEssentiallySmallValues_of_isPullbackSquare [X.Quasicategory]
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ printedPresheaves X} (hs : IsPullbackSquare s)
    {P Z V W : (printedPresheaves X) _⦋0⦌} {pZ : Edge P Z} {pV : Edge P V} {ψ : Edge Z W}
    {β : Edge V W} (hsq : IsSquareWithSides s pZ pV ψ β) (hZ : HasEssentiallySmallValues Z) :
    IsSmallFibered β (homMk ψ) ↔ HasEssentiallySmallValues P := by
  rw [isSmallFibered_iff_of_isPullbackSquare hs hsq]
  constructor
  · intro h
    refine (hasEssentiallySmallValues_iff P).2 fun c ↦ ?_
    exact isEssentiallySmallSpace_source_of_hasEssentiallySmallFiberAt (presheaves.valueEdge pZ c)
      ((hasEssentiallySmallValues_iff Z).1 hZ c) (h c)
  · intro h c z
    exact hasEssentiallySmallFiberAt_kanValueMap_of_smallValues pZ h hZ c z

/-! ### Liftable maps are small-fibred -/

/-- **Liftable maps are small-fibred** (the reformulation (3″) of HTT Lemma 6.3.5.28 (3), in the
homotopy category). Let `X` be an ∞-topos, let `L` be a left adjoint of the inclusion
`ι : Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` with unit `u` on homotopy categories, and let `α : F ⟶ G` be a map of
large presheaves whose maps `F(c) ⟶ G(c)` have essentially small homotopy fibers. Then every map
`K ⟶ ιLG` which factors through `u : G ⟶ ιLG` is small-fibred for `ιLα`. -/
theorem isSmallFibered_comp_unit [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory (largeSheaves.{u} X).ι)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    (hα : ∀ c b, HasEssentiallySmallFiberAt (presheaves.kanValueMap α c).hom b)
    {K : (printedPresheaves X) _⦋0⦌} (φ : HomotopyCategory.mk K ⟶ HomotopyCategory.mk G) :
    IsSmallFibered (α.map (L ≫ (largeSheaves.{u} X).ι))
      (φ ≫ adj.unit.app (HomotopyCategory.mk G)) := by
  intro c η
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hK : HasEssentiallySmallValues (printedYonedaVertex c) :=
    hasEssentiallySmallValues_printedYonedaEmbedding
      (InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos.{u, u + 1} hX)
      (ULift.up c)
  obtain ⟨e, he⟩ : ∃ e : (printedPresheaves X).Edge (printedYonedaVertex c) G, homMk e = η ≫ φ :=
    exists_edge_of_homotopyCategory_hom (η ≫ φ)
  have hnat := adj.unit.naturality (homMk e)
  rw [Functor.id_map, Functor.comp_map, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk] at hnat
  rw [← Category.assoc, ← he, hnat]
  let ι := (largeSheaves.{u} X).ι
  let u₀ : HomotopyCategory.mk (X := printedPresheaves X) (printedYonedaVertex c) ⟶
      HomotopyCategory.mk ((L ≫ ι).app _ (printedYonedaVertex c)) :=
    adj.unit.app (HomotopyCategory.mk (printedYonedaVertex c))
  change smallFiberClass _ c (presheaves.yonedaClass (u₀ ≫ homMk (e.map (L ≫ ι))))
  rw [presheaves.yonedaClass_comp]
  obtain ⟨t, ht⟩ := π₀.mk_surjective (presheaves.yonedaClass u₀)
  rw [← ht, mapπ₀_mk]
  exact hasEssentiallySmallFiberAt_sheafification_of_smallValues hX hL α hα hK e c t

/-! ### Locality of small-fibred maps -/

/-- A presheaf with a map with essentially small homotopy fibers to a presheaf with essentially small
values has essentially small values. -/
theorem hasEssentiallySmallValues_of_hasEssentiallySmallFiberAt
    {P Z : (printedPresheaves X) _⦋0⦌} (p : Edge P Z) (hZ : HasEssentiallySmallValues Z)
    (h : ∀ c z, HasEssentiallySmallFiberAt (presheaves.kanValueMap p c).hom z) :
    HasEssentiallySmallValues P :=
  (hasEssentiallySmallValues_iff P).2 fun c ↦
    isEssentiallySmallSpace_source_of_hasEssentiallySmallFiberAt (presheaves.valueEdge p c)
      ((hasEssentiallySmallValues_iff Z).1 hZ c) (h c)

/-- The inclusion `Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` preserves pullback squares. -/
theorem isPullbackSquare_comp_largeSheaves_ι [X.Quasicategory]
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hs : IsPullbackSquare s) : IsPullbackSquare (s ≫ (largeSheaves.{u} X).ι) := by
  have h := hL.isLimitDiagram_comp _ hs
  unfold IsPullbackSquare at h ⊢
  rw [Category.assoc] at h
  exact h

/-- **Locality of small-fibred maps.** Let `X` be an ∞-topos, let `L` be a left adjoint of the
inclusion `ι : Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)`, and let `α : F ⟶ G` be a map of large presheaves. Let `d`
be a `u`-small colimit diagram of sheaves with essentially small values, including its cone point
`V`, and let `ψ : V ⟶ LG`. If the composites of `ψ` with the legs of `d` are small-fibred for `ιLα`,
then so is `ψ`.

The pullback `P = V ×_{LG} LF` is the cone point of the pullback of `d` along `P ⟶ V`, which is a
colimit diagram since colimits are universal in `Shv_{Ŝ}(X)`
(`hasEssentiallySmallValues_of_isCartesianTransformation`). Its values over the vertices are
pullbacks along the composites of `ψ` with the legs, so they have essentially small values. -/
theorem isSmallFibered_of_isColimitDiagram [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    {d : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hd : IsColimitDiagram d)
    (hdK : ∀ k, HasEssentiallySmallValues
      ((largeSheaves.{u} X).ι.app _ ((simplicialJoinInl K Δ[0] ≫ d).app _ k)))
    (hdA : HasEssentiallySmallValues
      ((largeSheaves.{u} X).ι.app _ (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d))))
    (ψ : (largeSheaves.{u} X : SSet.{u + 2}).Edge
      (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ d)) (L.app _ G))
    (hleg : ∀ k, IsSmallFibered (α.map (L ≫ (largeSheaves.{u} X).ι))
      (homMk ((joinConeLeg d k).map (largeSheaves.{u} X).ι) ≫
        homMk (ψ.map (largeSheaves.{u} X).ι))) :
    IsSmallFibered (α.map (L ≫ (largeSheaves.{u} X).ι)) (homMk (ψ.map (largeSheaves.{u} X).ι)) := by
  let E := (largeSheaves.{u} X : SSet.{u + 2})
  let ι := (largeSheaves.{u} X).ι
  have hE := isInfinityTopos_largeSheaves hX
  have : E.Quasicategory := hE.quasicategory
  have : FunctorToTypes.Small.{u + 1} K := small_u_to_succ
  have hU : HasUniversalColimitsOfShape K E := hE.hasSmallUniversalColimits_anyUniverse K
  -- the pullback `P` of `Lα` along `ψ`
  obtain ⟨P, pA, pF, s, hs, hsq⟩ := exists_isPullbackSquare_isSquareWithSides hU.1 ψ (α.map L)
  have hsι := isPullbackSquare_comp_largeSheaves_ι hL hs
  have hsqι := hsq.comp ι
  -- the Cartesian transformation over `d` with component `pA` at the cone point
  let v : ((ihom (Δ[1] : SSet.{u + 2})).obj E) _⦋0⦌ :=
    (arrowVertexEquiv E).symm (SSet.yonedaEquiv.symm pA.edge)
  have hv : (arrowVertexEdge v).edge = pA.edge := by
    rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let f : (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj E := SSet.const v
  have hf : f ≫ arrowEndpoint E 1 = simplicialJoinInr K Δ[0] ≫ d := by
    rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
      edgeEndpointPoint_one, stdSimplex.δ_comp_yonedaEquiv_symm, pA.tgt_eq,
      Equiv.symm_apply_apply]
  obtain ⟨β, hβ, hβt, hβa⟩ := exists_isCartesianTransformation_of_apex hU.1 d f hf
  have hq : IsColimitDiagram (β ≫ arrowEndpoint E 1) := hβt ▸ hd
  have hP0 : colimitConeApex (β ≫ arrowEndpoint E 0) = P := by
    have h1 : colimitConeApex (β ≫ arrowEndpoint E 0) = (arrowEndpoint E 0).app _ v := by
      change SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ β ≫ arrowEndpoint E 0) = _
      rw [← Category.assoc, SSet.yonedaEquiv_comp, hβa, SSet.yonedaEquiv_const]
    rw [h1, ← (arrowVertexEdge v).src_eq, hv, pA.src_eq]
  have hP : HasEssentiallySmallValues (ι.app _ P) := by
    rw [← hP0]
    refine hasEssentiallySmallValues_of_isCartesianTransformation hX hβ hq fun k ↦ ?_
    -- the square of `β` over the leg at `k`
    let A := (ihom (Δ[1] : SSet.{u + 2})).obj E
    let Ek := joinConeLegMap k ≫ β
    have hcart : IsCartesianEdge (arrowEndpoint E 1) Ek :=
      (isCartesianTransformation_iff_cartesianEdges β).1 hβ (joinConeLegMap k)
    have hpb : IsPullbackSquare (uncurry Ek) :=
      (isCartesianEdge_arrowTarget_iff_isPullbackSquare Ek).1 hcart
    let Fk := SSet.Edge.mk' (SSet.yonedaEquiv Ek)
    have hsqk := isSquareWithSides_uncurry_edge Fk
    rw [show SSet.yonedaEquiv.symm Fk.edge = Ek from Equiv.symm_apply_apply _ _] at hsqk
    have hb : (Fk.map (arrowEndpoint E 1)).edge = (joinConeLeg d k).edge := by
      change (arrowEndpoint E 1).app _ (SSet.yonedaEquiv Ek) = SSet.yonedaEquiv (joinConeLegMap k ≫ d)
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hβt]
    have hv₁ : A.δ 0 (SSet.yonedaEquiv Ek) = v := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, CechTruncation.δ_zero_comp_joinEdge,
        hβa, SSet.yonedaEquiv_const]
    have hv₀ : A.δ 1 (SSet.yonedaEquiv Ek) = (simplicialJoinInl K Δ[0] ≫ β).app _ k := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, CechTruncation.δ_one_comp_joinEdge,
        Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    have hr : (arrowVertexEdge (A.δ 0 (SSet.yonedaEquiv Ek))).edge = pA.edge := by
      rw [hv₁]; exact hv
    have hl : (arrowEndpoint E 1).app _ (A.δ 1 (SSet.yonedaEquiv Ek)) =
        (simplicialJoinInl K Δ[0] ≫ d).app _ k :=
      (Fk.map (arrowEndpoint E 1)).src_eq.symm.trans
        ((congrArg (E.δ 1) hb).trans (joinConeLeg d k).src_eq)
    have ht : (arrowEndpoint E 0).app _ (A.δ 0 (SSet.yonedaEquiv Ek)) = P :=
      (arrowVertexEdge (A.δ 0 (SSet.yonedaEquiv Ek))).src_eq.symm.trans
        ((congrArg (E.δ 1) hr).trans pA.src_eq)
    have hsqk' : IsSquareWithSides (uncurry Ek) ((arrowVertexEdge _).ofEq rfl hl)
        ((Fk.map (arrowEndpoint E 0)).ofEq rfl ht) (joinConeLeg d k) pA :=
      hsqk.of_edge_eq rfl rfl hb.symm hr.symm
    have hpbι := isPullbackSquare_comp_largeSheaves_ι hL hpb
    have hsqkι := hsqk'.comp ι
    have hfib (c : X _⦋0⦌) (z) := (hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare
      hpbι hsqkι c z).2 ((hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare
        hsι hsqι c _).2 ((isSmallFibered_homMk_comp_homMk_iff _ _ _).1 (hleg k) c z))
    have hsmall := hasEssentiallySmallValues_of_hasEssentiallySmallFiberAt _ (hdK k) hfib
    change HasEssentiallySmallValues
      (ι.app _ ((arrowEndpoint E 0).app _ ((simplicialJoinInl K Δ[0] ≫ β).app _ k)))
    rw [← hv₀]
    exact hsmall
  exact (isSmallFibered_iff_of_isPullbackSquare hsι hsqι).2 fun c z ↦
    hasEssentiallySmallFiberAt_kanValueMap_of_smallValues (pA.map ι) hP hdA c z

/-! ### Descent of small values along effective epimorphisms -/

private theorem exists_degreeVertex_eq (k : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    ∃ n, k = CechTruncation.degreeVertex n := by
  let i := nerveOpIso (AsSmall.{u} SimplexCategory)
  obtain ⟨x, rfl⟩ : ∃ x, k = i.hom.app (op ⦋0⦌) x := ⟨i.inv.app (op ⦋0⦌) k,
    (show i.hom.app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) k) = k from
      ConcreteCategory.congr_hom (congr_app i.inv_hom_id (op ⦋0⦌)) k).symm⟩
  exact ⟨(AsSmall.down.obj (nerveEquiv x).unop).len, congrArg _
    (nerveEquiv.injective (nerveEquiv_nerveVertex _).symm)⟩

private theorem forget_app_degreeVertex {C : SSet.{u}} (W : AugmentedSimplicialObjectIn C)
    (n : ℕ) : W.forget.app _ (CechTruncation.degreeVertex.{u} n) =
      W.app _ (augmentedSimplexVertex n) := by
  have h : ∀ v, simplicialObjectAugmentationInclusion.{u}.app (op ⦋0⦌) v =
      (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋0⦌)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) v) := fun v ↦ by
    rw [simplicialObjectAugmentationInclusion_eq]
    rfl
  have h2 : (nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌)
      (CechTruncation.degreeVertex.{u} n) =
      nerveVertex (op ⟨⦋n⦌⟩ : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (nerveOpIso (AsSmall.{u} SimplexCategory)).hom_inv_id (op ⦋0⦌)) _
  rw [AugmentedSimplicialObjectIn.forget_eq]
  change W.app _ (simplicialObjectAugmentationInclusion.{u}.app (op ⦋0⦌)
    (CechTruncation.degreeVertex n)) = _
  rw [h, h2]
  rfl

/-- **Small values descend along effective epimorphisms with small fibers.** Let `X` be an
∞-topos and let `r : Q ⟶ P` be an effective epimorphism of `Shv_{Ŝ}(X)` such that `Q` has
essentially small values and the maps `Q(c) ⟶ P(c)` have essentially small homotopy fibers. Then
`P` has essentially small values.

The terms of a Čech nerve of `r` have essentially small values, by induction: each is a pullback of
the previous one along `r`. Their geometric realization is `P`, so
`hasEssentiallySmallValues_colimitConeApex_largeSheaves` applies. -/
theorem hasEssentiallySmallValues_of_isEffectiveEpimorphism [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {Q P : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {r : (largeSheaves.{u} X : SSet.{u + 2}).Edge Q P} (hr : IsEffectiveEpimorphism r)
    (hQ : HasEssentiallySmallValues ((largeSheaves.{u} X).ι.app _ Q))
    (hfib : ∀ c z, HasEssentiallySmallFiberAt
      (presheaves.kanValueMap (r.map (largeSheaves.{u} X).ι) c).hom z) :
    HasEssentiallySmallValues ((largeSheaves.{u} X).ι.app _ P) := by
  let E := (largeSheaves.{u} X : SSet.{u + 2})
  let ι := (largeSheaves.{u} X).ι
  have hE := isInfinityTopos_largeSheaves hX
  have : E.Quasicategory := hE.quasicategory
  have : FunctorToTypes.Small.{u} (simplexCategoryNerve.{u + 2}).op :=
    small_simplexCategoryNerve_op.{u, u + 2}
  obtain ⟨W, hW, hres⟩ := hr
  have hdeg (n : ℕ) : HasEssentiallySmallValues (ι.app _ (W.app _ (augmentedSimplexVertex n))) := by
    induction n with
    | zero =>
      have h0 := hW.degree_zero
      rw [AugmentedSimplicialObjectIn.forget_degree, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const] at h0
      have h0' : W.app (op ⦋0⦌) (augmentedSimplexVertex 0) = Q := h0
      rw [h0']
      exact hQ
    | succ n ih =>
      obtain ⟨Lr, T, B, hsq⟩ := hW.exists_isSquareWithSides_cechSquare n
      have hpb := isPullbackSquare_comp_largeSheaves_ι hL (isPullbackSquare_cechSquare hW.1 n)
      exact hasEssentiallySmallValues_of_hasEssentiallySmallFiberAt (Lr.map ι) ih fun c z ↦
        (hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare hpb (hsq.comp ι) c z).2
          (hfib c _)
  have hres' : IsColimitDiagram (augmentedSimplicialObjectConeEquiv E W) := hres
  have h := hasEssentiallySmallValues_colimitConeApex_largeSheaves
      (K := (simplexCategoryNerve.{u + 2}).op) hX hres' fun k ↦ by
    obtain ⟨n, rfl⟩ := exists_degreeVertex_eq k
    show HasEssentiallySmallValues (ι.app _ ((simplicialJoinInl _ (Δ[0] : SSet.{u + 2}) ≫
      augmentedSimplicialObjectConeEquiv E W).app _ (CechTruncation.degreeVertex n)))
    rw [augmentedSimplicialObjectConeEquiv_inl, forget_app_degreeVertex]
    exact hdeg n
  have hapex : colimitConeApex (augmentedSimplicialObjectConeEquiv E W) = P := by
    change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ augmentedSimplicialObjectConeEquiv E W) = P
    rw [augmentedSimplicialObjectConeEquiv_inr]
    change SSet.yonedaEquiv (SSet.const augmentedEmptyVertex ≫ W) = P
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact hW.augmentation
  rw [← hapex]
  exact h

/-- **Small-fibred maps descend along effective epimorphisms.** Let `X` be an ∞-topos, let `L` be a
left adjoint of the inclusion `ι : Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` and let `α : F ⟶ G` be a map of large
presheaves. Let `q : U ⟶ V` be an effective epimorphism between sheaves with essentially small
values and let `ψ : V ⟶ LG`. If `q ≫ ψ` is small-fibred for `ιLα`, so is `ψ`.

Let `P = V ×_{LG} LF` and `Q = P ×_V U`. The base change `Q ⟶ P` of `q` is an effective
epimorphism with small fibers, and `Q` has small values since `Q ⟶ U` is a pullback of `P ⟶ V`
along `q`. So `P` has small values (`hasEssentiallySmallValues_of_isEffectiveEpimorphism`). -/
theorem isSmallFibered_of_isEffectiveEpimorphism [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    {U V : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    {q : (largeSheaves.{u} X : SSet.{u + 2}).Edge U V} (hq : IsEffectiveEpimorphism q)
    (hU : HasEssentiallySmallValues ((largeSheaves.{u} X).ι.app _ U))
    (hV : HasEssentiallySmallValues ((largeSheaves.{u} X).ι.app _ V))
    (ψ : (largeSheaves.{u} X : SSet.{u + 2}).Edge V (L.app _ G))
    (hqψ : IsSmallFibered (α.map (L ≫ (largeSheaves.{u} X).ι))
      (homMk (q.map (largeSheaves.{u} X).ι) ≫ homMk (ψ.map (largeSheaves.{u} X).ι))) :
    IsSmallFibered (α.map (L ≫ (largeSheaves.{u} X).ι)) (homMk (ψ.map (largeSheaves.{u} X).ι)) := by
  let E := (largeSheaves.{u} X : SSet.{u + 2})
  let ι := (largeSheaves.{u} X).ι
  have hE := isInfinityTopos_largeSheaves hX
  have : E.Quasicategory := hE.quasicategory
  let K := (simplexCategoryNerve.{u + 2}).op
  have : FunctorToTypes.Small.{u + 1} K := small_simplexCategoryNerve_op.{u + 1, u + 2}
  have hUΔ : HasUniversalColimitsOfShape K E := hE.hasSmallUniversalColimits_anyUniverse K
  have hColimΔ : ∀ d : K ⟶ E, ∃ c, IsInfinityColimit d c :=
    exists_isInfinityColimit_of_admitsSmallColimits hE.admitsSmallColimits K
  obtain ⟨P, pA, pF, s, hs, hsq⟩ := exists_isPullbackSquare_isSquareWithSides hUΔ.1 ψ (α.map L)
  obtain ⟨Q, r, t, σ, hσ, hsqσ⟩ := exists_isPullbackSquare_isSquareWithSides hUΔ.1 pA q
  have hr : IsEffectiveEpimorphism r :=
    IsEffectiveEpimorphism.baseChange_of_isPullbackSquare hUΔ hColimΔ hσ hsqσ.right.symm
      hsqσ.left.symm hq
  have hsι := isPullbackSquare_comp_largeSheaves_ι hL hs
  have hsqι := hsq.comp ι
  have hσι := isPullbackSquare_comp_largeSheaves_ι hL hσ
  have hsqσι := hsqσ.comp ι
  have hσι' : IsPullbackSquare ((β_ _ _).hom ≫ σ ≫ ι) := (isPullbackSquare_swap _).2 hσι
  have hsqσι' := hsqσι.swap
  have hQ := hasEssentiallySmallValues_of_hasEssentiallySmallFiberAt (t.map ι) hU fun c z ↦
    (hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare hσι' hsqσι' c z).2
      ((hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare hsι hsqι c _).2
        ((isSmallFibered_homMk_comp_homMk_iff _ _ _).1 hqψ c z))
  have hP := hasEssentiallySmallValues_of_isEffectiveEpimorphism hX hL hr hQ fun c z ↦
    (hasEssentiallySmallFiberAt_kanValueMap_iff_of_isPullbackSquare hσι hsqσι c z).2
      (hasEssentiallySmallFiberAt_kanValueMap_of_smallValues (q.map ι) hU hV c _)
  exact (isSmallFibered_iff_of_isPullbackSquare hsι hsqι).2 fun c z ↦
    hasEssentiallySmallFiberAt_kanValueMap_of_smallValues (pA.map ι) hP hV c z

/-! ### Factoring through a monomorphism along a colimit -/

/-- Let `p` be a colimit diagram in a quasicategory with universal colimits of its shape, with cone
point `z`, and let `n` be a monomorphism into `y`. A map `k : z ⟶ y` factors through `n` as soon as
every composite of a colimit leg with `k` does. -/
theorem exists_comp_infinityMonoOver_of_isColimitDiagram {K C : SSet.{v}} [C.Quasicategory]
    (hUK : HasUniversalColimitsOfShape K C) (hColimK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {p : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ C} (hp : IsColimitDiagram p) {y : C _⦋0⦌}
    (n : InfinityMonoOver y)
    (k : HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p)) ⟶
      HomotopyCategory.mk y)
    (h : ∀ x, ∃ l : HomotopyCategory.mk ((simplicialJoinInl K Δ[0] ≫ p).app _ x) ⟶
      HomotopyCategory.mk n.source, l ≫ homMk n.hom = homMk (joinConeLeg p x) ≫ k) :
    ∃ l : HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p)) ⟶
      HomotopyCategory.mk n.source, l ≫ homMk n.hom = k := by
  obtain ⟨k, rfl⟩ : ∃ k' : C.Edge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ p)) y,
    homMk k' = k := exists_edge_of_homotopyCategory_hom k
  have hle : InfinityMonoOver.id _ ≤ InfinityMonoOver.pullback hUK.1 k n := by
    refine InfinityMonoOver.le_of_forall_pullback_joinConeLeg_le hUK hColimK hp fun x ↦ ?_
    obtain ⟨χ, hχ⟩ := (InfinityMonoOver.exists_comp_pullback_iff hUK.1 k n
      (homMk (joinConeLeg p x))).2 (h x)
    exact (InfinityMonoOver.le_pullback_iff hUK.1 _ _ _).2 ⟨homMk _ ≫ χ, by rw [Category.assoc, hχ]⟩
  obtain ⟨ψ, hψ⟩ := (InfinityMonoOver.le_pullback_iff hUK.1 k n _).1 hle
  refine ⟨ψ, hψ.trans ?_⟩
  simp [InfinityMonoOver.id]

/-- The lift `U(X)` of an ∞-topos `X` to the universe of `Shv_{Ŝ}(X)` is generated under small
colimits by a small set of objects: the images of the representables of a presentation. -/
theorem exists_small_generatesUnderSmallColimits_ulift [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ A : Set (((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌), Small.{u} A ∧
      GeneratesUnderSmallColimits.{u} A := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  obtain ⟨C, _, L₀, R₀, hadj, hR, -⟩ := exists_printedPresentation hX
  have : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (U.obj (printedPresheaves C)).Quasicategory :=
    (quasicategory_ulift_iff (printedPresheaves C)).2 inferInstance
  have : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hadjU : IsQuasicategoryLeftAdjoint (U.map L₀) (U.map R₀) :=
    isQuasicategoryLeftAdjoint_uliftFunctor_map hadj
  obtain ⟨ff⟩ := (isFullyFaithful_uliftFunctor_map hR).ordinary
  have := ff.full
  have := ff.faithful
  have hY := PresheafAmbient.yoneda_generatesUnderSmallColimits.{u, u + 2} C
  have : Small.{u} ((PresheafAmbient.ambientLift.{u, u + 2}.obj
      ((SSet.uliftFunctor.{u + 1, u}).obj C)) _⦋0⦌) :=
    inferInstanceAs (Small.{u} (ULift.{u + 2} (ULift.{u + 1} (C _⦋0⦌))))
  exact ⟨_, inferInstance, hY.image_leftAdjoint hadjU⟩

/-- **Factoring through a monomorphism, from generators.** Let `X` be an ∞-topos and let `A`
generate `U(X)` under small colimits. Let `Good` be a class of maps of `Shv_{Ŝ}(X)` into `Y`,
closed under precomposition, and let `m` be a monomorphism into `Y`. If every good map out of
`j(a)`, for `a` in `A`, factors through `m`, then so does every good map out of every `j(z)`.

Since `j` preserves small colimits, this follows from
`exists_comp_infinityMonoOver_of_isColimitDiagram` by generation. -/
theorem exists_comp_of_generatesUnderSmallColimits [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {A : Set (((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌)}
    (hA : GeneratesUnderSmallColimits.{u} A) {Y : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (m : @InfinityMonoOver _ (isInfinityTopos_largeSheaves hX).quasicategory Y)
    (Good : ∀ {W : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌},
      (HomotopyCategory.mk W ⟶ HomotopyCategory.mk Y) → Prop)
    (hGood : ∀ {W W'} (f : HomotopyCategory.mk W ⟶ HomotopyCategory.mk W') g, Good g →
      Good (f ≫ g))
    (hAm : ∀ a ∈ A, ∀ g : HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ a) ⟶
      HomotopyCategory.mk Y, Good g → ∃ l, l ≫ homMk m.hom = g)
    (z : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌)
    (g : HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ z) ⟶ HomotopyCategory.mk Y)
    (hg : Good g) : ∃ l, l ≫ homMk m.hom = g := by
  let E := (largeSheaves.{u} X : SSet.{u + 2})
  let j := smallToLargeSheaves.{u} X
  have hE := isInfinityTopos_largeSheaves hX
  have : E.Quasicategory := hE.quasicategory
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).Quasicategory :=
    (quasicategory_ulift_iff X).2 inferInstance
  have hj : PresheafAmbient.PreservesSmallColimits.{u} j :=
    preservesSmallColimits_smallToLargeSheaves hX
  let P : ObjectProperty ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).HomotopyCategory :=
    fun z ↦ ∀ g : (mapHomotopyCategory j).obj z ⟶ HomotopyCategory.mk Y, Good g →
      ∃ l, l ≫ homMk m.hom = g
  have hP : IsStableUnderSmallColimits.{u} P := by
    refine isStableUnderSmallColimits_iff.2 fun K _ c hc hb g hg ↦ ?_
    have : FunctorToTypes.Small.{u + 1} K := small_u_to_succ
    have hU : HasUniversalColimitsOfShape K E := hE.hasSmallUniversalColimits_anyUniverse K
    have hColim : ∀ d : K ⟶ E, ∃ c, IsInfinityColimit d c :=
      exists_isInfinityColimit_of_admitsSmallColimits hE.admitsSmallColimits K
    let p : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ E := c ≫ j
    have hp : IsColimitDiagram p := hj (K := K) c hc
    exact exists_comp_infinityMonoOver_of_isColimitDiagram hU hColim hp m g
      fun x ↦ hb x _ (hGood _ g hg)
  have htop := hA P (fun a ha ↦ hAm a ha) hP
  have hz : z ∈ (fullSubcategory _ P).obj (op ⦋0⦌) := by
    rw [htop]
    trivial
  exact (mem_fullSubcategory_obj_zero P z).1 hz g hg

/-- **Monomorphisms through which every liftable map factors.** Let `X` be an ∞-topos, let `L` be a
left adjoint of `ι : Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` and let `η : Y ⟶ LG` be a map of sheaves. Let `m` be
a monomorphism into `Y`. Suppose that every map `g : j(d) ⟶ Y` with `ι(g ≫ η)` factoring through the
unit `G ⟶ ιLG` factors through `m`. Then `m` is an equivalence.

Let `T = G ×_{ιLG} ιY`. The pullback of `ιm` along `T ⟶ ιY` is an equivalence, since every map
from a representable to `T` gives a liftable map. So `T ⟶ ιY` factors through `ιm`, and hence
`LT ⟶ Y` factors through `m`. The map `LT ⟶ Y` is an equivalence: `L` is left exact and inverts the
unit. -/
theorem isIso_of_forall_comp_unit [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory (largeSheaves.{u} X).ι)
    {G : (printedPresheaves X) _⦋0⦌} {Y : (largeSheaves.{u} X : SSet.{u + 2}) _⦋0⦌}
    (η : HomotopyCategory.mk Y ⟶ HomotopyCategory.mk (L.app _ G))
    (m : @InfinityMonoOver _ (isInfinityTopos_largeSheaves hX).quasicategory Y)
    (h : ∀ (d : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌)
      (g : HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ d) ⟶ HomotopyCategory.mk Y)
      (φ : (mapHomotopyCategory (largeSheaves.{u} X).ι).obj
        (HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ d)) ⟶ HomotopyCategory.mk G),
      (mapHomotopyCategory (largeSheaves.{u} X).ι).map (g ≫ η) =
        φ ≫ adj.unit.app (HomotopyCategory.mk G) → ∃ l, l ≫ homMk m.hom = g) :
    IsIso (homMk m.hom) := by
  let E := (largeSheaves.{u} X : SSet.{u + 2})
  let ι := (largeSheaves.{u} X).ι
  have hE := isInfinityTopos_largeSheaves hX
  have : E.Quasicategory := hE.quasicategory
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : FunctorToTypes.Small.{u + 1} (simplexCategoryNerve.{u + 2}).op :=
    small_simplexCategoryNerve_op.{u + 1, u + 2}
  have hUE : HasUniversalColimitsOfShape (simplexCategoryNerve.{u + 2}).op E :=
    hE.hasSmallUniversalColimits_anyUniverse _
  have hColimE : ∀ d : (simplexCategoryNerve.{u + 2}).op ⟶ E, ∃ c, IsInfinityColimit d c :=
    exists_isInfinityColimit_of_admitsSmallColimits hE.admitsSmallColimits _
  have hFFι : SimplicialMap.IsFullyFaithful (largeSheaves.{u} X).ι :=
    isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ffι⟩ := hFFι.ordinary
  have := ffι.full
  have := ffι.faithful
  have : IsIso adj.counit := adj.counit_isIso_of_R_fully_faithful
  have hcartP : IsCartesianFibration (arrowEndpoint (printedPresheaves X) 1) :=
    presheaves_arrowTarget_isCartesianFibration X
  obtain ⟨ηe, hηe⟩ : ∃ e : E.Edge Y (L.app _ G), homMk e = η :=
    exists_edge_of_homotopyCategory_hom η
  obtain ⟨ue, hue⟩ : ∃ e : (printedPresheaves X).Edge G ((L ≫ ι).app _ G),
      homMk e = adj.unit.app (HomotopyCategory.mk G) :=
    exists_edge_of_homotopyCategory_hom (adj.unit.app (HomotopyCategory.mk G))
  obtain ⟨T, τ, πG, s, hs, hsq⟩ := exists_isPullbackSquare_isSquareWithSides hcartP (ηe.map ι) ue
  have hcomm := hsq.homMk_comp_eq
  have hmι : IsMonomorphism (m.hom.map ι) :=
    isMonomorphism_map_of_preserves hUE.1 ι (fun q hq ↦ hL.isLimitDiagram_comp q hq)
      m.isMonomorphism
  let mι : InfinityMonoOver (ι.app _ Y) := ⟨_, _, hmι⟩
  let m' := InfinityMonoOver.pullback hcartP τ mι
  have hm' : IsIso (homMk m'.hom) := by
    refine IsEffectiveEpimorphism.isIso_of_forall_factors
      (printedPresheaves_hasSmallUniversalColimits X)
      (fun K _ d ↦ exists_isInfinityColimit_of_admitsSmallColimits
        (printedPresheaves_admitsSmallColimits X) K d)
      (printedYonedaEmbedding_generatesUnderSmallColimits X) (isEffectiveEpimorphism_id T) m' ?_
    rintro _ ⟨d, rfl⟩ k
    obtain ⟨g, hg⟩ := (mapHomotopyCategory ι).map_surjective
      (X := HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ d)) (Y := HomotopyCategory.mk Y)
      (k ≫ homMk τ)
    obtain ⟨l, hl⟩ := h d g (k ≫ homMk πG) (by
      rw [Functor.map_comp, hg, Category.assoc, ← hηe, SSet.mapHomotopyCategory_map_homMk, hcomm,
        Category.assoc, hue])
    obtain ⟨χ, hχ⟩ := (InfinityMonoOver.exists_comp_pullback_iff hcartP τ mι k).2
      ⟨(mapHomotopyCategory ι).map l, by
        rw [← hg, ← hl, Functor.map_comp, SSet.mapHomotopyCategory_map_homMk]⟩
    exact ⟨χ, by rw [hχ, HomotopyCategory.homMk_id, Category.comp_id]⟩
  obtain ⟨l₀, hl₀⟩ := (InfinityMonoOver.exists_comp_pullback_iff hcartP τ mι (𝟙 _)).1
    ⟨inv (homMk m'.hom), IsIso.inv_hom_id _⟩
  let τf := (adj.homEquiv (HomotopyCategory.mk T) (HomotopyCategory.mk Y)).symm (homMk τ)
  have hτf : τf = (adj.homEquiv _ _).symm l₀ ≫ homMk m.hom := by
    rw [← Adjunction.homEquiv_naturality_right_symm, SSet.mapHomotopyCategory_map_homMk]
    rw [Category.id_comp] at hl₀
    exact (congrArg (adj.homEquiv (HomotopyCategory.mk T) (HomotopyCategory.mk Y)).symm hl₀.symm :)
  have hiso : IsIso τf := by
    have hsL : IsPullbackSquare (s ≫ L) :=
      (isLeftExact_of_isQuasicategoryLeftAdjoint_largeSheaves hX hL).isPullbackSquare_comp s hs
    have hsw : IsPullbackSquare ((β_ _ _).hom ≫ s ≫ L) := (isPullbackSquare_swap _).2 hsL
    have hu : IsIso (homMk (ue.map L)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk, hue]
      have ht := adj.left_triangle_components (HomotopyCategory.mk G)
      exact ⟨⟨adj.counit.app (HomotopyCategory.mk (L.app _ G)), ht, by
        rw [← cancel_mono (adj.counit.app (HomotopyCategory.mk (L.app _ G))), Category.assoc]
        exact (congrArg (adj.counit.app (HomotopyCategory.mk (L.app _ G)) ≫ ·) ht).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)⟩⟩
    have hτL := SliceClassification.isIso_top_of_isPullbackSquare (hsq.comp L).swap hsw hu
    rw [← SSet.mapHomotopyCategory_map_homMk] at hτL
    change IsIso ((adj.homEquiv (HomotopyCategory.mk T) (HomotopyCategory.mk Y)).symm (homMk τ))
    rw [Adjunction.homEquiv_counit]
    infer_instance
  obtain ⟨e, he⟩ : ∃ e : E.Edge (L.app _ T) Y, homMk e = τf :=
    exists_edge_of_homotopyCategory_hom τf
  have hee : IsEffectiveEpimorphism e := isEffectiveEpimorphism_of_isIso e (he ▸ hiso)
  exact (isEffectiveEpimorphism_iff_forall_isIso hUE hColimE e).1 hee m
    ⟨_, (he.trans hτf).symm⟩

private theorem small_nerve_discrete (I : Type v) [Small.{u} I] :
    FunctorToTypes.Small.{u} (nerve (Discrete I)) := by
  rintro ⟨⟨n⟩⟩
  change Small.{u} (ComposableArrows (Discrete I) n)
  apply small_of_injective (f := fun f : ComposableArrows (Discrete I) n ↦ (f.obj 0).as)
  intro f g h
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  have hf := Discrete.eq_of_hom (f.map (homOfLE (Fin.zero_le i)))
  have hg := Discrete.eq_of_hom (g.map (homOfLE (Fin.zero_le i)))
  exact Discrete.ext (hf.symm.trans (h.trans hg))

private theorem exists_discreteNerveVertex_eq {A : Type v} (k : (nerve (Discrete A)) _⦋0⦌) :
    ∃ a : A, SSet.yonedaEquiv (discreteNerveVertex A a) = k := by
  let k' : ComposableArrows (Discrete A) 0 := k
  refine ⟨(k'.obj 0).as, (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_⟩
  exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i; rfl)
    (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Maps between representable sheaves `j(a) ⟶ j(b)` form a small set, up to homotopy. -/
theorem small_hom_smallToLargeSheaves [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (a b : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌) :
    Small.{u} (HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ a) ⟶
      HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ b)) := by
  have hE := isInfinityTopos_largeSheaves hX
  have : (largeSheaves.{u} X : SSet.{u + 2}).Quasicategory := hE.quasicategory
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hls := InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos.{u, u + 1} hX
  have hb : HasEssentiallySmallValues (printedYonedaVertex b.down) :=
    hasEssentiallySmallValues_printedYonedaEmbedding hls b
  obtain ⟨K, hKs, _, f, hf⟩ := (hasEssentiallySmallValues_iff _).1 hb a.down
  have hbij : Function.Bijective (mapπ₀ f) :=
    (isIso_iff_bijective (π₀Functor.map f)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components f hf)
  have : Small.{u} (π₀ K) :=
    small_of_surjective (α := K _⦋0⦌) (f := π₀.mk)
      (fun c ↦ by induction c with | mk a => exact ⟨a, rfl⟩)
  have : Small.{u} (π₀ (presheaves.kanValue (printedYonedaVertex b.down) a.down).obj) :=
    small_of_surjective hbij.surjective
  have hP : Small.{u} (HomotopyCategory.mk (X := printedPresheaves X) (printedYonedaVertex a.down) ⟶
      HomotopyCategory.mk (printedYonedaVertex b.down)) :=
    small_of_injective (presheaves.bijective_yonedaClass a.down _).1
  have hFFι : SimplicialMap.IsFullyFaithful (largeSheaves.{u} X).ι :=
    isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ffι⟩ := hFFι.ordinary
  have := ffι.faithful
  have hS : Small.{u} ((mapHomotopyCategory (largeSheaves.{u} X).ι).obj
      (HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ a)) ⟶
      (mapHomotopyCategory (largeSheaves.{u} X).ι).obj
        (HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ b))) := hP
  exact small_of_injective (mapHomotopyCategory (largeSheaves.{u} X).ι).map_injective

/-- **Small fibers over representable sheaves.** Let `X` be an ∞-topos, let `L` be a left adjoint of
`ι : Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)` and let `α : F ⟶ G` be a map of large presheaves whose maps
`F(c) ⟶ G(c)` have essentially small homotopy fibers. Then every map `η : j(x) ⟶ LG` is small-fibred
for `ιLα`.

Let `Y` be the coproduct of the sheaves `j(a)`, over the maps `g : j(a) ⟶ j(x)` with `g ≫ η`
small-fibred, for `a` in a small generating set of `X`. The induced map `q : Y ⟶ j(x)` is an
effective epimorphism (`isIso_of_forall_comp_unit`, `exists_comp_of_generatesUnderSmallColimits`),
and `q ≫ η` is small-fibred by locality (`isSmallFibered_of_isColimitDiagram`). So `η` is
small-fibred (`isSmallFibered_of_isEffectiveEpimorphism`). -/
theorem isSmallFibered_smallToLargeSheaves [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    (hα : ∀ c b, HasEssentiallySmallFiberAt (presheaves.kanValueMap α c).hom b)
    (x : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X) _⦋0⦌)
    (η : (largeSheaves.{u} X : SSet.{u + 2}).Edge ((smallToLargeSheaves.{u} X).app _ x)
      (L.app _ G)) :
    IsSmallFibered (α.map (L ≫ (largeSheaves.{u} X).ι)) (homMk (η.map (largeSheaves.{u} X).ι)) := by
  let E := (largeSheaves.{u} X : SSet.{u + 2})
  let ι := (largeSheaves.{u} X).ι
  let j := smallToLargeSheaves.{u} X
  have hE := isInfinityTopos_largeSheaves hX
  have : E.Quasicategory := hE.quasicategory
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  have hls := InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos.{u, u + 1} hX
  have hjv : ∀ z, HasEssentiallySmallValues (ι.app _ (j.app _ z)) := fun z ↦
    hasEssentiallySmallValues_printedYonedaEmbedding hls z
  have hmap : ∀ {a b c : E _⦋0⦌} (e : E.Edge a b) (e' : E.Edge b c),
      (mapHomotopyCategory ι).map (homMk e ≫ homMk e') = homMk (e.map ι) ≫ homMk (e'.map ι) :=
    fun e e' ↦ by rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk]
  let β := α.map (L ≫ ι)
  let Good : ∀ {W : E _⦋0⦌}, (HomotopyCategory.mk W ⟶ HomotopyCategory.mk (j.app _ x)) → Prop :=
    fun g ↦ IsSmallFibered β ((mapHomotopyCategory ι).map (g ≫ homMk η))
  have hGood : ∀ {W W' : E _⦋0⦌} (f : HomotopyCategory.mk W ⟶ HomotopyCategory.mk W') g,
      Good g → Good (f ≫ g) := by
    intro W W' f g hg
    change IsSmallFibered β _
    rw [Category.assoc, Functor.map_comp]
    exact hg.comp _
  obtain ⟨A, hAs, hA⟩ := exists_small_generatesUnderSmallColimits_ulift hX
  let I := Σ a : A, {g : HomotopyCategory.mk (j.app _ a.1) ⟶ HomotopyCategory.mk (j.app _ x) //
    Good g}
  have : ∀ a : A, Small.{u} {g : HomotopyCategory.mk (j.app _ a.1) ⟶
      HomotopyCategory.mk (j.app _ x) // Good g} := fun a ↦ by
    have := small_hom_smallToLargeSheaves hX a.1 x
    infer_instance
  have : Small.{u} I := inferInstance
  have : FunctorToTypes.Small.{u} (nerve (Discrete I)) := small_nerve_discrete I
  have : FunctorToTypes.Small.{u + 1} (nerve (Discrete I)) := small_u_to_succ
  have hColimI : ∀ d : nerve (Discrete I) ⟶ E, ∃ c, IsInfinityColimit d c :=
    exists_isInfinityColimit_of_admitsSmallColimits hE.admitsSmallColimits _
  obtain ⟨d, -, hd, hdv⟩ := exists_isCoproductDiagram hColimI (fun i : I ↦ j.app _ i.1.1)
  have hedge : ∀ i : I, ∃ e : E.Edge ((simplicialJoinInl _ Δ[0] ≫ d).app _
      (SSet.yonedaEquiv (discreteNerveVertex I i))) (j.app _ x),
      homMk e = eqToHom (congrArg HomotopyCategory.mk (hdv i)) ≫ i.2.1 :=
    fun i ↦ exists_edge_of_homotopyCategory_hom
      (eqToHom (congrArg HomotopyCategory.mk (hdv i)) ≫ i.2.1)
  choose e he using hedge
  obtain ⟨q, hq⟩ := hd.exists_edge_comp_joinConeLeg e
  have hdK : ∀ k, HasEssentiallySmallValues (ι.app _ ((simplicialJoinInl _ Δ[0] ≫ d).app _ k)) := by
    intro k
    obtain ⟨i, rfl⟩ := exists_discreteNerveVertex_eq k
    rw [hdv i]
    exact hjv _
  have hdA : HasEssentiallySmallValues
      (ι.app _ (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d))) :=
    hasEssentiallySmallValues_colimitConeApex_largeSheaves hX hd hdK
  -- `q` is an effective epimorphism
  have : FunctorToTypes.Small.{u + 1} (simplexCategoryNerve.{u + 2}).op :=
    small_simplexCategoryNerve_op.{u + 1, u + 2}
  have hUE : HasUniversalColimitsOfShape (simplexCategoryNerve.{u + 2}).op E :=
    hE.hasSmallUniversalColimits_anyUniverse _
  have hColimE : ∀ d : (simplexCategoryNerve.{u + 2}).op ⟶ E, ∃ c, IsInfinityColimit d c :=
    exists_isInfinityColimit_of_admitsSmallColimits hE.admitsSmallColimits _
  have hqe : IsEffectiveEpimorphism q := by
    refine (isEffectiveEpimorphism_iff_forall_isIso hUE hColimE q).2 fun m ⟨k, hk⟩ ↦ ?_
    refine isIso_of_forall_comp_unit hX hL adj (homMk η) m fun z g φ hφ ↦ ?_
    have hg : Good g := (isSmallFibered_comp_unit hX hL adj α hα φ).of_eq hφ.symm
    refine exists_comp_of_generatesUnderSmallColimits hX hA m Good hGood ?_ z g hg
    intro a ha g hg
    let i : I := ⟨⟨a, ha⟩, g, hg⟩
    refine ⟨eqToHom (congrArg HomotopyCategory.mk (hdv i)).symm ≫
      homMk (joinConeLeg d (SSet.yonedaEquiv (discreteNerveVertex I i))) ≫ k, ?_⟩
    rw [Category.assoc, Category.assoc, hk, hq i, he i, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  -- `q ≫ η` is small-fibred
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E.Edge (SSet.yonedaEquiv (simplicialJoinInr _ Δ[0] ≫ d)) (L.app _ G),
      homMk ψ = homMk q ≫ homMk η := exists_edge_of_homotopyCategory_hom (homMk q ≫ homMk η)
  have hqη : IsSmallFibered β (homMk (q.map ι) ≫ homMk (η.map ι)) := by
    have h := isSmallFibered_of_isColimitDiagram hX hL α hd hdK hdA ψ fun k ↦ by
      obtain ⟨i, rfl⟩ := exists_discreteNerveVertex_eq k
      rw [← hmap, hψ, ← Category.assoc, hq i, he i]
      exact hGood _ _ i.2.2
    rwa [← SSet.mapHomotopyCategory_map_homMk, hψ, hmap] at h
  exact isSmallFibered_of_isEffectiveEpimorphism hX hL α hqe hdA (hjv x) η hqη

/-- **HTT Lemma 6.3.5.28 (3).** Let `X` be an ∞-topos and let `L` be a left adjoint of the inclusion
`Shv_{Ŝ}(X) ⊆ Fun(Xᵒᵖ, Ŝ)`. Let `α : F ⟶ G` be a map of large presheaves such that each of the maps
`F(c) ⟶ G(c)` has essentially small homotopy fibers. Then each of the maps `LF(c) ⟶ LG(c)` has
essentially small homotopy fibers.

A point `b` of `LG(c)` is, by Yoneda, a map `η : j(c) ⟶ LG`, and the homotopy fiber over `b` is the
one over the image of the identity of `j(c)`. So this is `isSmallFibered_smallToLargeSheaves`. -/
theorem hasEssentiallySmallFiberAt_sheafification [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {L : printedPresheaves X ⟶ (largeSheaves.{u} X : SSet.{u + 2})}
    (hL : IsQuasicategoryLeftAdjoint L (largeSheaves.{u} X).ι)
    {F G : (printedPresheaves X) _⦋0⦌} (α : Edge F G)
    (hα : ∀ c b, HasEssentiallySmallFiberAt (presheaves.kanValueMap α c).hom b) (c : X _⦋0⦌)
    (b : (presheaves.kanValue ((L ≫ (largeSheaves.{u} X).ι).app (op ⦋0⦌) G) c).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt (presheaves.kanValueMap (α.map (L ≫ (largeSheaves.{u} X).ι)) c).hom
      b := by
  let E := (largeSheaves.{u} X : SSet.{u + 2})
  let ι := (largeSheaves.{u} X).ι
  have hE := isInfinityTopos_largeSheaves hX
  have : E.Quasicategory := hE.quasicategory
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hFFι : SimplicialMap.IsFullyFaithful (largeSheaves.{u} X).ι :=
    isFullyFaithful_fullSubcategory_ι _
  obtain ⟨ffι⟩ := hFFι.ordinary
  have := ffι.full
  obtain ⟨θ, hθ⟩ := (presheaves.bijective_yonedaClass c ((L ≫ ι).app _ G)).2 (π₀.mk b)
  obtain ⟨θ', hθ'⟩ := (mapHomotopyCategory ι).map_surjective
    (X := HomotopyCategory.mk ((smallToLargeSheaves.{u} X).app _ (ULift.up c)))
    (Y := HomotopyCategory.mk (L.app _ G)) θ
  obtain ⟨η, rfl⟩ := exists_edge_of_homotopyCategory_hom θ'
  have h := isSmallFibered_smallToLargeSheaves hX hL α hα (ULift.up c) η c (𝟙 _)
  rw [Category.id_comp, ← SSet.mapHomotopyCategory_map_homMk, hθ', hθ] at h
  exact h

end

end HigherToposTheory.LargeUniverseToposSheaves
