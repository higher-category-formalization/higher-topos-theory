module

public import HigherToposTheory.Chapter6.EssentiallySmallRealizationFibers
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.RealizationSmallFibers
import HigherToposTheory.Chapter1.LocalizedKanMaps

/-!
# Essentially small homotopy fibers of large spaces

Let `Ŝ = spaces.{u + 1}` be the ∞-category of spaces of the universe `u + 1`. Clause (3) of
[HTT Lemma 6.3.5.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=650) (April 9, 2017,
printed p. 632) is a statement about essentially small homotopy fibers of maps of `Ŝ`. Its proof
moves homotopy fibers across pullback squares of `Ŝ` and uses that a space is essentially small
when it maps to an essentially small space with essentially small homotopy fibers. This module
provides these facts. It does not prove clause (3) itself.

Here a space of `Ŝ` is essentially small if it is `IsEssentiallySmallSpace.{u}`, and the homotopy
fiber of a map `f : X ⟶ Y` over a vertex `y` is the strict fiber of a replacement of `f` by a Kan
fibration (`HasEssentiallySmallFiberAt`), as in `HasEssentiallyCardinalSmallFibers`.

## Main results

- `isEssentiallySmallSpace_of_fibration`, `isEssentiallySmallSpace_fiber_of_fibration`: a Kan
  fibration over an essentially small base has an essentially small total space when its fibers
  are essentially small, and the fibers of a Kan fibration between essentially small Kan complexes
  are essentially small. Their versions for homotopy fibers are
  `isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt` and
  `hasEssentiallySmallFiberAt_of_isEssentiallySmallSpace`.
- `hasEssentiallySmallFiberAt_iff_of_homotopySquare`, `hasEssentiallySmallFiberAt_iff_of_edge`:
  invariance under homotopy commutative squares of homotopy equivalences, and under moving the
  base point along an edge.
- `IsPullbackSquare.exists_isIso_homMk_comp_eq`: in any quasicategory, two pullback squares over
  equivalent cospans have corners that are equivalent over the common vertex.
- `IsPullbackSquare.hasEssentiallySmallFiberAt_iff`: for a pullback square of `Ŝ`, the homotopy
  fiber of the left side over a point `α` is essentially small exactly when the homotopy fiber of
  the right side over the image of `α` is.
- `IsPullbackSquare.isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt`: the pullback of a map
  of `Ŝ` with essentially small homotopy fibers along a map out of an essentially small space is
  essentially small.

## Proof

The statements for Kan fibrations reduce to the private small-model arguments behind HTT Lemma
6.3.5.27, through the universe cardinal `Cardinal.univ.{u, u + 1}`
(`isKappaSmall_univ_iff`). For a pullback square of `Ŝ` with corners `x, a, b, c`, replace the
right side `b ⟶ c` by a Kan fibration and form the strict pullback along `a ⟶ c`. This strict square
is a pullback square of `Ŝ` too. Both squares are Cartesian edges of `Fun(Δ¹, Ŝ)` for target
evaluation over the same cospan up to equivalence. A Cartesian lift then gives an edge of
`Fun(Δ¹, Ŝ)` between the two left sides that lies over a degenerate edge, and so is an equivalence.
So the left side of the given square is, up to homotopy and an equivalence of the source, the strict
pullback of the Kan fibration, whose fibers are those of the Kan fibration.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local notation "L" => toKanHomotopyCategory
local notation "W" => simplicialGeometricWeakEquivalences

namespace LargeSheafificationFibers

open RealizationSmallFibers

private instance : Fact (Cardinal.univ.{u, u + 1}).IsRegular := ⟨isRegular_univ⟩

private theorem ks_of {Z : SSet.{u + 1}} (h : IsEssentiallySmallSpace.{u} Z) :
    KS Cardinal.univ.{u, u + 1} Z := by
  obtain ⟨K, hK, -, f, hf⟩ := h
  exact KS.of_we ⟨K, (isKappaSmall_univ_iff K).2 hK, ⟨Iso.refl _⟩⟩ hf

private theorem of_ks {Z : SSet.{u + 1}} [Z.KanComplex] (h : KS Cardinal.univ.{u, u + 1} Z) :
    IsEssentiallySmallSpace.{u} Z := by
  obtain ⟨M, hM, hMk, hι⟩ := h.exists_minimal Cardinal.aleph0_lt_univ
  exact ⟨M, (isKappaSmall_univ_iff _).1 hMk, hM, M.ι, hι⟩

private theorem isIso_L {A B : SSet.{u + 1}} {f : A ⟶ B} (hf : W f) : IsIso ((L).map f) :=
  isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences f hf

private theorem we_L {A B : SSet.{u + 1}} {f : A ⟶ B} (hf : IsIso ((L).map f)) : W f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2 hf

/-- The fiber of a Kan fibration over a vertex is a Kan complex. -/
private theorem kanComplex_fiber {E B : SSet.{u + 1}} (p : E ⟶ B) [Fibration p] (b : B _⦋0⦌) :
    (pullback p (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)).KanComplex := by
  have : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  have : Fibration (pullback.snd p (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)) :=
    kanFibration_pullback_snd p _
  exact isFibrant_of_fibration (pullback.snd p (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B))

/-- The fiber of a pullback `pullback p g ⟶ A` over `a` is the fiber of `p` over `g a`. -/
private def fiberPullbackIso {E B A : SSet.{u + 1}} (p : E ⟶ B) (g : A ⟶ B) (a : A _⦋0⦌) :
    pullback (pullback.snd p g) (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ A) ≅
      pullback p (SSet.const (g.app _ a) : (Δ[0] : SSet.{u + 1}) ⟶ B) :=
  pullbackLeftPullbackSndIso p g (SSet.const a) ≪≫ pullback.congrHom rfl (SSet.const_comp _ _)

end LargeSheafificationFibers

open LargeSheafificationFibers RealizationSmallFibers

/-! ### Essentially small spaces -/

/-- The target of a weak homotopy equivalence out of an essentially `u`-small simplicial set is
essentially `u`-small. -/
theorem IsEssentiallySmallSpace.of_we {X Y : SSet.{u + 1}} (h : IsEssentiallySmallSpace.{u} X)
    {f : X ⟶ Y} (hf : simplicialGeometricWeakEquivalences f) : IsEssentiallySmallSpace.{u} Y := by
  obtain ⟨K, hK, hKan, g, hg⟩ := h
  refine ⟨K, hK, hKan, g ≫ f, we_L ?_⟩
  have := isIso_L hg
  have := isIso_L hf
  rw [Functor.map_comp]
  infer_instance

/-- A Kan complex with a weak homotopy equivalence to an essentially `u`-small simplicial set is
essentially `u`-small. -/
theorem IsEssentiallySmallSpace.of_we' {X Y : SSet.{u + 1}} [X.KanComplex]
    (h : IsEssentiallySmallSpace.{u} Y) {f : X ⟶ Y} (hf : simplicialGeometricWeakEquivalences f) :
    IsEssentiallySmallSpace.{u} X :=
  of_ks ((ks_of h).of_we' hf)

/-- Essential smallness is invariant under weak homotopy equivalence of Kan complexes. -/
theorem isEssentiallySmallSpace_iff_of_we {X Y : SSet.{u + 1}} [X.KanComplex] {f : X ⟶ Y}
    (hf : simplicialGeometricWeakEquivalences f) :
    IsEssentiallySmallSpace.{u} X ↔ IsEssentiallySmallSpace.{u} Y :=
  ⟨fun h ↦ h.of_we hf, fun h ↦ h.of_we' hf⟩

/-- Essential smallness is invariant under isomorphism. -/
theorem isEssentiallySmallSpace_iff_of_iso {X Y : SSet.{u + 1}} (e : X ≅ Y) :
    IsEssentiallySmallSpace.{u} X ↔ IsEssentiallySmallSpace.{u} Y :=
  ⟨fun h ↦ h.of_we (simplicialGeometricWeakEquivalences.of_isIso e.hom),
    fun h ↦ h.of_we (simplicialGeometricWeakEquivalences.of_isIso e.inv)⟩

/-! ### Kan fibrations -/

/-- **Total spaces.** Let `p : E ⟶ B` be a Kan fibration over an essentially `u`-small Kan complex
`B`. If every fiber of `p` is essentially `u`-small, then so is `E`. -/
theorem isEssentiallySmallSpace_of_fibration {E B : SSet.{u + 1}} [B.KanComplex] (p : E ⟶ B)
    [Fibration p] (hB : IsEssentiallySmallSpace.{u} B)
    (hF : ∀ b : B _⦋0⦌,
      IsEssentiallySmallSpace.{u} (pullback p (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B))) :
    IsEssentiallySmallSpace.{u} E := by
  have : E.KanComplex := isFibrant_of_fibration p
  obtain ⟨K, hK, hKan, f, hf⟩ := hB
  have : Fibration (pullback.snd p f) := kanFibration_pullback_snd p f
  have hE : KS Cardinal.univ.{u, u + 1} (pullback p f) :=
    KS.total Cardinal.aleph0_lt_univ (leftFibrations_of_fibration (pullback.snd p f))
      ((isKappaSmall_univ_iff K).2 hK) fun s ↦
        (ks_of (hF (f.app _ s))).of_iso ((L).mapIso (fiberPullbackIso p f s).symm)
  exact of_ks (hE.of_we (we_pullback (IsPullback.of_hasPullback p f).flip inferInstance hf))

/-- **Fibers.** The fibers of a Kan fibration between essentially `u`-small Kan complexes are
essentially `u`-small. -/
theorem isEssentiallySmallSpace_fiber_of_fibration {E B : SSet.{u + 1}} [B.KanComplex] (p : E ⟶ B)
    [Fibration p] (hE : IsEssentiallySmallSpace.{u} E) (hB : IsEssentiallySmallSpace.{u} B)
    (b : B _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (pullback p (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)) := by
  have := kanComplex_fiber p b
  exact of_ks (KS.fiber Cardinal.aleph0_lt_univ p inferInstance (ks_of hE) (ks_of hB) b)

/-- **Base change.** Let `p : E ⟶ B` be a Kan fibration and `g : A ⟶ B` a map from an essentially
`u`-small Kan complex. If the fibers of `p` over the vertices `g a` are essentially `u`-small, then
the pullback of `p` along `g` is essentially `u`-small. -/
theorem isEssentiallySmallSpace_pullback_of_fibration {E B A : SSet.{u + 1}} [A.KanComplex]
    (p : E ⟶ B) [Fibration p] (g : A ⟶ B) (hA : IsEssentiallySmallSpace.{u} A)
    (hF : ∀ a : A _⦋0⦌, IsEssentiallySmallSpace.{u}
      (pullback p (SSet.const (g.app _ a) : (Δ[0] : SSet.{u + 1}) ⟶ B))) :
    IsEssentiallySmallSpace.{u} (pullback p g) := by
  have : Fibration (pullback.snd p g) := kanFibration_pullback_snd p g
  exact isEssentiallySmallSpace_of_fibration (pullback.snd p g) hA fun a ↦
    (isEssentiallySmallSpace_iff_of_iso (fiberPullbackIso p g a)).2 (hF a)

/-! ### Homotopy fibers -/

/-- The homotopy fiber of `f : X ⟶ Y` over the vertex `y` is essentially `u`-small: for every
replacement of `f` by a Kan fibration, the strict fiber over `y` is essentially `u`-small. Between
Kan complexes one replacement suffices (`hasEssentiallySmallFiberAt_iff_exists`). -/
@[expose] def HasEssentiallySmallFiberAt {X Y : SSet.{u + 1}} (f : X ⟶ Y) (y : Y _⦋0⦌) : Prop :=
  ∀ R : KanFibrationReplacement f,
    IsEssentiallySmallSpace.{u} (pullback R.p (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y))

namespace LargeSheafificationFibers

/-- The fiber of a replacement with anodyne comparison map maps by a weak equivalence to the fiber
of any other replacement. -/
private theorem exists_we_fiber {X Y : SSet.{u + 1}} [X.KanComplex] [Y.KanComplex] {f : X ⟶ Y}
    (R₀ R : KanFibrationReplacement f) (h₀ : SSet.anodyneExtensions R₀.i) (y : Y _⦋0⦌) :
    ∃ g : pullback R₀.p (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y) ⟶
      pullback R.p (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y), W g := by
  have : R₀.obj.KanComplex := R₀.kanComplex_obj
  have : R.obj.KanComplex := R.kanComplex_obj
  have : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  have sq : CommSq R.i R₀.i R.p R₀.p := ⟨by rw [R.fac, R₀.fac]⟩
  obtain ⟨l⟩ := ((h₀ R.p (mem_fibrations R.p)).sq_hasLift sq).exists_lift
  have h₁ := isIso_L (simplicialGeometricWeakEquivalences_of_homotopyInverse
    R₀.hasSimplicialHomotopyInverse)
  have h₂ : IsIso (toKanHomotopyCategory.map R₀.i ≫ toKanHomotopyCategory.map l.l) := by
    rw [← Functor.map_comp, l.fac_left]
    exact isIso_L (simplicialGeometricWeakEquivalences_of_homotopyInverse
      R.hasSimplicialHomotopyInverse)
  have hl : HasSimplicialHomotopyInverse l.l := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map R₀.i) _)
  have hm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := R₀.p) (t := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _))
    (p' := R.p) (t' := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ _))
    (𝟙 Δ[0]) l.l (𝟙 _) (by simp) (by simpa using l.fac_right)
    (hasSimplicialHomotopyInverse_of_isIso _) hl (hasSimplicialHomotopyInverse_of_isIso _)
  exact ⟨_, simplicialGeometricWeakEquivalences_of_homotopyInverse hm⟩

end LargeSheafificationFibers

/-- Between Kan complexes, the homotopy fibers can be computed with a single Kan fibration
replacement. -/
theorem hasEssentiallySmallFiberAt_iff_exists {X Y : SSet.{u + 1}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (y : Y _⦋0⦌) :
    HasEssentiallySmallFiberAt f y ↔ ∃ R : KanFibrationReplacement f,
      IsEssentiallySmallSpace.{u} (pullback R.p (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) := by
  refine ⟨fun h ↦ (KanFibrationReplacement.nonempty f).elim fun R ↦ ⟨R, h R⟩, ?_⟩
  rintro ⟨R, hR⟩ R'
  obtain ⟨R₀, h₀⟩ := KanFibrationReplacement.exists_anodyne f
  obtain ⟨g, hg⟩ := exists_we_fiber R₀ R h₀ y
  obtain ⟨g', hg'⟩ := exists_we_fiber R₀ R' h₀ y
  have := kanComplex_fiber R₀.p y
  exact (hR.of_we' hg).of_we hg'

/-- For a Kan fibration between Kan complexes, the homotopy fibers are the strict fibers. -/
theorem hasEssentiallySmallFiberAt_iff_of_fibration {X Y : SSet.{u + 1}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) [Fibration f] (y : Y _⦋0⦌) :
    HasEssentiallySmallFiberAt f y ↔
      IsEssentiallySmallSpace.{u} (pullback f (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) :=
  ⟨fun h ↦ h (KanFibrationReplacement.ofFibration f),
    fun h ↦ (hasEssentiallySmallFiberAt_iff_exists f y).2
      ⟨KanFibrationReplacement.ofFibration f, h⟩⟩

/-- Between Kan complexes, the homotopy fibers can be computed with any single Kan fibration
replacement. -/
theorem hasEssentiallySmallFiberAt_iff_of_replacement {X Y : SSet.{u + 1}} [X.KanComplex]
    [Y.KanComplex] {f : X ⟶ Y} (R : KanFibrationReplacement f) (y : Y _⦋0⦌) :
    HasEssentiallySmallFiberAt f y ↔
      IsEssentiallySmallSpace.{u} (pullback R.p (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) :=
  ⟨fun h ↦ h R, fun h ↦ (hasEssentiallySmallFiberAt_iff_exists f y).2 ⟨R, h⟩⟩

/-- **Edge invariance.** Two vertices of `Y` joined by an edge have the same essentially small
homotopy fibers. -/
theorem hasEssentiallySmallFiberAt_iff_of_edge {X Y : SSet.{u + 1}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) {y₀ y₁ : Y _⦋0⦌} (e : SSet.Edge y₀ y₁) :
    HasEssentiallySmallFiberAt f y₀ ↔ HasEssentiallySmallFiberAt f y₁ := by
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  rw [hasEssentiallySmallFiberAt_iff_of_replacement R,
    hasEssentiallySmallFiberAt_iff_of_replacement R]
  let p := R.p
  let hp := leftFibrations_of_fibration p
  let α : (Δ[1] : SSet.{u + 1}) ⟶ Y := SSet.yonedaEquiv.symm e.edge
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ α = SSet.const y₀ :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y₀)
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ α = SSet.const y₁ :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y₁)
  obtain ⟨s, -, hIso⟩ :=
    (KanHomotopyCategory.fibration_iff_isIso_edgeTransportClass p hp).1 inferInstance α
  have hInv : HasSimplicialHomotopyInverse (s ≫ edgeSectionEvaluation p α 0) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hIso
  have : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  have : Fibration (pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ α)) := kanFibration_pullback_snd p _
  have : (pullback p (stdSimplex.δ (1 : Fin 2) ≫ α)).KanComplex :=
    isFibrant_of_fibration (pullback.snd p (stdSimplex.δ (1 : Fin 2) ≫ α))
  rw [← isEssentiallySmallSpace_iff_of_iso (pullback.congrHom rfl h0),
    ← isEssentiallySmallSpace_iff_of_iso (pullback.congrHom rfl h1)]
  exact isEssentiallySmallSpace_iff_of_we
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hInv)

/-- **Homotopy invariance.** Let `f ≫ b` be homotopic to `a ≫ f'`, where `a` and `b` are homotopy
equivalences of Kan complexes. Then the homotopy fiber of `f` over `y` is essentially `u`-small
exactly when the homotopy fiber of `f'` over `b y` is. -/
theorem hasEssentiallySmallFiberAt_iff_of_homotopySquare
    {X Y X' Y' : SSet.{u + 1}} [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (ha : HasSimplicialHomotopyInverse a) (hb : HasSimplicialHomotopyInverse b)
    (hsq : Nonempty (SSet.Homotopy (f ≫ b) (a ≫ f'))) (y : Y _⦋0⦌) :
    HasEssentiallySmallFiberAt f y ↔ HasEssentiallySmallFiberAt f' (b.app _ y) := by
  obtain ⟨R'⟩ := KanFibrationReplacement.nonempty f'
  have : R'.obj.KanComplex := R'.kanComplex_obj
  obtain ⟨H⟩ := hsq
  have hp' := (HomotopicalAlgebra.fibration_iff R'.p).1 inferInstance
  let sqLift : CommSq (CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u + 1}) ≫ a ≫ R'.i)
      (X ◁ stdSimplex.δ (0 : Fin 2)) R'.p H.h := ⟨by
    rw [whiskerLeft_δ_zero_eq_local, Category.assoc (CartesianMonoidalCategory.fst X
      (Δ[0] : SSet.{u + 1})) SSet.ι₁ H.h, H.h₁]
    simp only [Category.assoc, R'.fac]⟩
  obtain ⟨L'⟩ :=
    ((anodyneExtensions_δ_zero_local.whiskerLeft X R'.p hp').sq_hasLift sqLift).exists_lift
  let a' : X ⟶ R'.obj := SSet.ι₀ ≫ L'.l
  have ha'_p : a' ≫ R'.p = f ≫ b := by
    rw [Category.assoc, L'.fac_right, H.h₀]
  have ha'_1 : SSet.ι₁ ≫ L'.l = a ≫ R'.i := by
    have h : CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u + 1}) ≫ (SSet.ι₁ ≫ L'.l) =
        CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u + 1}) ≫ a ≫ R'.i := by
      rw [← Category.assoc, ← whiskerLeft_δ_zero_eq_local]
      exact L'.fac_left
    let e : X ⟶ X ⊗ (Δ[0] : SSet.{u + 1}) :=
      CartesianMonoidalCategory.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
    have he : e ≫ CartesianMonoidalCategory.fst X (Δ[0] : SSet.{u + 1}) = 𝟙 X :=
      CartesianMonoidalCategory.lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) h
  have ha'_hom : Nonempty (SSet.Homotopy a' (a ≫ R'.i)) :=
    ⟨⟨L'.l, rfl, ha'_1, by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
      rintro ⟨z, _⟩; exact z.property.elim⟩⟩
  have ha' : HasSimplicialHomotopyInverse a' :=
    (hasSimplicialHomotopyInverse_iff_of_homotopy ha'_hom).2
      (hasSimplicialHomotopyInverse_comp_of_kan ha R'.hasSimplicialHomotopyInverse)
  obtain ⟨R₀, h₀⟩ := KanFibrationReplacement.exists_anodyne f
  have : R₀.obj.KanComplex := R₀.kanComplex_obj
  have sq0 : CommSq a' R₀.i R'.p (R₀.p ≫ b) := ⟨by rw [ha'_p, R₀.fac_assoc]⟩
  obtain ⟨l⟩ := ((h₀ R'.p (mem_fibrations R'.p)).sq_hasLift sq0).exists_lift
  have hl : HasSimplicialHomotopyInverse l.l :=
    hasSimplicialHomotopyInverse_of_comp_left R₀.hasSimplicialHomotopyInverse
      (by rw [l.fac_left]; exact ha')
  have : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  have := kanComplex_fiber R₀.p y
  have := kanComplex_fiber R'.p (b.app (op ⦋0⦌) y)
  have hm := hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := R₀.p) (t := (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    (p' := R'.p) (t' := (SSet.const (b.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 1}) ⟶ Y'))
    (𝟙 Δ[0]) l.l b (by simp [SSet.const_comp]) l.fac_right
    (hasSimplicialHomotopyInverse_of_isIso _) hl hb
  have key := isEssentiallySmallSpace_iff_of_we.{u}
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hm)
  constructor
  · intro h
    exact (hasEssentiallySmallFiberAt_iff_exists f' _).2 ⟨R', key.1 (h R₀)⟩
  · intro h
    exact (hasEssentiallySmallFiberAt_iff_exists f y).2 ⟨R₀, key.2 (h R')⟩

/-- Simplicially homotopic maps of Kan complexes have the same essentially small homotopy
fibers. -/
theorem hasEssentiallySmallFiberAt_iff_of_homotopy {X Y : SSet.{u + 1}} [X.KanComplex]
    [Y.KanComplex] {f g : X ⟶ Y} (h : Nonempty (SSet.Homotopy f g)) (y : Y _⦋0⦌) :
    HasEssentiallySmallFiberAt f y ↔ HasEssentiallySmallFiberAt g y :=
  hasEssentiallySmallFiberAt_iff_of_homotopySquare
    (hasSimplicialHomotopyInverse_of_isIso (𝟙 X)) (hasSimplicialHomotopyInverse_of_isIso (𝟙 Y))
    (by simpa using h) y

/-- **Total spaces.** A map of Kan complexes with essentially `u`-small homotopy fibers into an
essentially `u`-small Kan complex has an essentially `u`-small source. -/
theorem isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt {X Y : SSet.{u + 1}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) (hY : IsEssentiallySmallSpace.{u} Y)
    (hf : ∀ y, HasEssentiallySmallFiberAt f y) : IsEssentiallySmallSpace.{u} X := by
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  have := R.kanComplex_obj
  exact (isEssentiallySmallSpace_of_fibration R.p hY fun y ↦ hf y R).of_we'
    (simplicialGeometricWeakEquivalences_of_homotopyInverse R.hasSimplicialHomotopyInverse)

/-- **Fibers.** A map between essentially `u`-small Kan complexes has essentially `u`-small
homotopy fibers. -/
theorem hasEssentiallySmallFiberAt_of_isEssentiallySmallSpace {X Y : SSet.{u + 1}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) (hX : IsEssentiallySmallSpace.{u} X)
    (hY : IsEssentiallySmallSpace.{u} Y) (y : Y _⦋0⦌) : HasEssentiallySmallFiberAt f y := fun R ↦ by
  have := R.kanComplex_obj
  exact isEssentiallySmallSpace_fiber_of_fibration R.p
    (hX.of_we (simplicialGeometricWeakEquivalences_of_homotopyInverse
      R.hasSimplicialHomotopyInverse)) hY y

/-- **Base change.** Let `f : X ⟶ Y` be a map whose homotopy fibers over the vertices `g a` are
essentially `u`-small, where `g : A ⟶ Y` is a map from an essentially `u`-small Kan complex. Then
the homotopy pullback of `f` along `g`, computed with any replacement of `f` by a Kan fibration, is
essentially `u`-small. -/
theorem isEssentiallySmallSpace_pullback_of_hasEssentiallySmallFiberAt {X Y A : SSet.{u + 1}}
    [A.KanComplex] {f : X ⟶ Y} (R : KanFibrationReplacement f) (g : A ⟶ Y)
    (hA : IsEssentiallySmallSpace.{u} A) (hf : ∀ a, HasEssentiallySmallFiberAt f (g.app _ a)) :
    IsEssentiallySmallSpace.{u} (pullback R.p g) :=
  isEssentiallySmallSpace_pullback_of_fibration R.p g hA fun a ↦ hf a R

/-! ### Pullback squares of a quasicategory -/

open SSet.HomotopyCategory (homMk) in
open CartesianMonoidalCategory MonomorphismCriteria in
/-- **Pullbacks over equivalent cospans are equivalent over the common corner.** Let `s₁` and `s₃`
be pullback squares of a quasicategory with left sides `x ⟶ a` and `x' ⟶ a`, over the cospans
`a ⟶ c ⟵ b` and `a ⟶ c' ⟵ b'`. Let `s₂` be a square from `b ⟶ c` to `b' ⟶ c'` whose other two
sides are equivalences, and suppose that `a ⟶ c ⟶ c'` is `a ⟶ c'` in the homotopy category. Then
there is an equivalence `χ : x ⟶ x'` with `χ ≫ (x' ⟶ a) = (x ⟶ a)` in the homotopy category. -/
theorem IsPullbackSquare.exists_isIso_homMk_comp_eq {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ s₃ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₃ : IsPullbackSquare s₃) {x a b c b' c' x' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'}
    {xa' : Edge x' a} {xb' : Edge x' b'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (h₃ : IsSquareWithSides s₃ xa' xb' ac' bc')
    (hbb : IsIso (homMk bb)) (hcc : IsIso (homMk cc))
    (hac : homMk ac ≫ homMk cc = homMk ac') :
    ∃ χ : Edge x x', IsIso (homMk χ) ∧ homMk χ ≫ homMk xa' = homMk xa := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, -, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, -, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain ⟨z₀, z₁, F₃, hF₃, h₃₀, -, h₃₂, h₃₃⟩ :=
    exists_edge_of_square h₃.left h₃.top h₃.bottom h₃.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  obtain rfl : z₁ = w₁ := arrowVertex_ext (h₃₃.symm.trans h₂₃)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  have hC₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) := by
    rw [hF₁, isCartesianEdge_arrowTarget_iff_isPullbackSquare, MonoidalClosed.uncurry_curry]
    exact hs₁
  have hC₃ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₃.edge) := by
    rw [hF₃, isCartesianEdge_arrowTarget_iff_isPullbackSquare, MonoidalClosed.uncurry_curry]
    exact hs₃
  have hiso {x y x' y' : C _⦋0⦌} {e : Edge x y} {e' : Edge x' y'} (h : e.edge = e'.edge)
      (he : IsIso (homMk e)) : IsEquivalenceEdge (SSet.yonedaEquiv.symm e'.edge) :=
    isIso_homMk_of_edge_eq e _ (h.trans (Equiv.apply_symm_apply _ _).symm) he
  have hC₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) := by
    have hE : IsEquivalenceEdge (SSet.yonedaEquiv.symm F₂.edge) :=
      isEquivalenceEdge_of_arrowEndpoints _ (by rw [hedge]; exact hiso h₂₁ hbb)
        (by rw [hedge]; exact hiso h₂₂ hcc)
    have h := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
      (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm F₂.edge)))).1 hE).1
    rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply] at h
  obtain ⟨t⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hC₂)).1 (by rw [hτ₂]; exact hC₁)
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ =
      stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm F₃.edge := by
    have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
      CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
    rw [← Category.assoc, h, Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm,
      F₃.δ_zero_yonedaEquiv_symm]
  have hbase : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm F₃.edge ≫ arrowEndpoint C 1 := by
    rw [Category.assoc, hτ, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁, h₃₂, hedge]
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm v₀ := by
    rw [← Category.assoc, ← stdSimplex_δ_one_δ_two, Category.assoc, hτ₂,
      F₁.δ_one_yonedaEquiv_symm]
  -- the comparison edge of `Fun(Δ¹, C)` from the arrow `xa` to the arrow `xa'`
  obtain ⟨θ, hθ₀, hθ₁, hθt⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hC₃
    htgt.symm hbase.symm
  let D := stdSimplex.δ (2 : Fin 3) ≫ θ
  have hDc : IsCartesianEdge (arrowEndpoint C 1) D :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) θ
      (by rw [hθ₀]; exact hC₃)).2 (by rw [hθ₁]; exact hE)
  have hDt' : D ≫ arrowEndpoint C 1 = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫
      (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ arrowEndpoint C 1 := by
    dsimp only [D]
    rw [Category.assoc, hθt, ← Category.assoc, stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have hDt : IsEquivalenceEdge (D ≫ arrowEndpoint C 1) := by
    rw [hDt']
    exact isEquivalenceEdge_comp_const (stdSimplex.σ 0) _
  have hD : IsEquivalenceEdge D := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint C 1)
      (SSet.Edge.mk' (SSet.yonedaEquiv D))).2 ⟨?_, ?_⟩
    · rwa [SSet.Edge.mk'_edge, Equiv.symm_apply_apply]
    · exact isIso_homMk_of_edge_eq _ _
        (by rw [SSet.Edge.mk'_edge, SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.yonedaEquiv_comp])
        hDt
  have hDs : IsEquivalenceEdge (D ≫ arrowEndpoint C 0) := by
    have : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv D))) := hD
    have hs : IsIso (SSet.HomotopyCategory.homMk
        ((SSet.Edge.mk' (SSet.yonedaEquiv D)).map (arrowEndpoint C 0))) :=
      Functor.map_isIso (SSet.hoFunctor.map (arrowEndpoint C 0)).toFunctor
        (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv D)))
    exact isIso_homMk_of_edge_eq _ _
      (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
        SSet.yonedaEquiv_comp (D) (arrowEndpoint C 0)])
      hs
  -- the endpoints of `D`
  have hv₀ : ((ihom (Δ[1] : SSet.{u})).obj C).δ 1 (SSet.yonedaEquiv D) = v₀ := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [D]
    rw [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hθ₁, hsrc,
      Equiv.apply_symm_apply]
  have hz₀ : ((ihom (Δ[1] : SSet.{u})).obj C).δ 0 (SSet.yonedaEquiv D) = z₀ := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [D]
    rw [← Category.assoc, stdSimplex_δ_zero_δ_two, Category.assoc, hθ₀,
      F₃.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
  obtain rfl : x = _ := xa.src_eq.symm.trans
    ((congrArg (C.δ 1) h₁₀).trans (arrowVertexEdge v₀).src_eq)
  obtain rfl : a = _ := xa.tgt_eq.symm.trans
    ((congrArg (C.δ 0) h₁₀).trans (arrowVertexEdge v₀).tgt_eq)
  obtain rfl : x' = _ := xa'.src_eq.symm.trans
    ((congrArg (C.δ 1) h₃₀).trans (arrowVertexEdge z₀).src_eq)
  let FD := SSet.Edge.mk' (SSet.yonedaEquiv D)
  let χ : Edge ((arrowEndpoint C 0).app _ v₀) ((arrowEndpoint C 0).app _ z₀) :=
    (FD.map (arrowEndpoint C 0)).ofEq (congrArg _ hv₀) (congrArg _ hz₀)
  have hχ : χ.edge = SSet.yonedaEquiv (D ≫ arrowEndpoint C 0) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  refine ⟨χ, isIso_homMk_of_edge_eq _ χ (by rw [hχ, SSet.Edge.mk'_edge]) hDs, ?_⟩
  -- the target component of `D` is degenerate
  have hc : (FD.map (arrowEndpoint C 1)).edge =
      (Edge.id ((arrowEndpoint C 1).app _ v₀)).edge := by
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hDt',
      ← SSet.yonedaEquiv.symm_apply_apply (stdSimplex.δ 1 ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫
        arrowEndpoint C 1), SSet.yonedaEquiv_symm_zero, SSet.comp_const, ← Category.assoc, hsrc,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hsq := comp_eq_comp_ofEq FD (xa := xa) (xb := χ)
    (ac := Edge.id ((arrowEndpoint C 1).app _ v₀)) (bc := xa')
    (by rw [hv₀]; exact h₁₀) rfl hc.symm (by rw [hz₀]; exact h₃₀)
  rw [HomotopyCategory.homMk_id, Category.comp_id] at hsq
  exact hsq.symm

/-! ### Homotopy fibers across pullback squares of spaces -/

open SSet.HomotopyCategory (homMk) in
/-- **Homotopy fibers across pullback squares of spaces.** Let `s` be a pullback square of
`Ŝ = spaces.{u + 1}` with left side `xa : x ⟶ a`, bottom side `ac : a ⟶ c` and right side
`bc : b ⟶ c`. For every point `α` of `a`, the homotopy fiber of `xa` over `α` is essentially
`u`-small exactly when the homotopy fiber of `bc` over the image of `α` in `c` is. -/
theorem IsPullbackSquare.hasEssentiallySmallFiberAt_iff
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1}} (hs : IsPullbackSquare s)
    {x a b c : spaces.{u + 1} _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) (α : (spaces.vertexEquiv a).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt (spacesHom xa).hom α ↔
      HasEssentiallySmallFiberAt (spacesHom bc).hom ((spacesHom ac).hom.app _ α) := by
  obtain ⟨X, rfl⟩ : ∃ X, spaces.ofKan X = x := spaces.vertexEquiv.symm.surjective x
  obtain ⟨A, rfl⟩ : ∃ A, spaces.ofKan A = a := spaces.vertexEquiv.symm.surjective a
  obtain ⟨B, rfl⟩ : ∃ B, spaces.ofKan B = b := spaces.vertexEquiv.symm.surjective b
  obtain ⟨G, rfl⟩ : ∃ G, spaces.ofKan G = c := spaces.vertexEquiv.symm.surjective c
  change A.obj _⦋0⦌ at α
  obtain ⟨φ, rfl⟩ : ∃ φ : X ⟶ A, xa = spacesEdgeOfHom φ := ⟨_, (spacesEdgeOfHom_spacesHom xa).symm⟩
  obtain ⟨g, rfl⟩ : ∃ g : A ⟶ G, ac = spacesEdgeOfHom g := ⟨_, (spacesEdgeOfHom_spacesHom ac).symm⟩
  obtain ⟨p, rfl⟩ : ∃ p : B ⟶ G, bc = spacesEdgeOfHom p := ⟨_, (spacesEdgeOfHom_spacesHom bc).symm⟩
  simp only [spacesHom_spacesEdgeOfHom]
  have := X.property; have := A.property; have := B.property; have := G.property
  -- the strict pullback of a Kan fibration replacing `p`
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty p.hom
  have := R.kanComplex_obj
  have hQ := IsPullback.of_hasPullback g.hom R.p
  have : (pullback g.hom R.p).KanComplex := kanComplex_of_isPullback hQ.flip
  let R' : KanCat.{u + 1} := KanCat.of R.obj
  let i' : B ⟶ R' := ObjectProperty.homMk R.i
  let p' : R' ⟶ G := ObjectProperty.homMk R.p
  let q₁ : KanCat.of (pullback g.hom R.p) ⟶ A := ObjectProperty.homMk (pullback.fst g.hom R.p)
  let q₂ : KanCat.of (pullback g.hom R.p) ⟶ R' := ObjectProperty.homMk (pullback.snd g.hom R.p)
  have h₂ := isSquareWithSides_strictKanSquareNerve p i' (𝟙 G) p'
    ((Category.comp_id _).trans R.fac.symm)
  have h₃ := isSquareWithSides_strictKanSquareNerve q₁ q₂ g p' hQ.w
  obtain ⟨χ, hχ, hχc⟩ := hs.exists_isIso_homMk_comp_eq
    (isPullbackSquare_strictKanSquareNerve_of_fibration_bottom _ _ _ _ hQ) h h₂ h₃
    (isIso_homMk_spacesEdgeOfHom i' R.hasSimplicialHomotopyInverse)
    (isIso_homMk_spacesEdgeOfHom (𝟙 G) (hasSimplicialHomotopyInverse_of_isIso _))
    (by rw [homMk_spacesEdgeOfHom_id, Category.comp_id])
  obtain ⟨k, rfl⟩ : ∃ k : X ⟶ KanCat.of (pullback g.hom R.p), χ = spacesEdgeOfHom k :=
    ⟨_, (spacesEdgeOfHom_spacesHom χ).symm⟩
  have hk : HasSimplicialHomotopyInverse k.hom := by
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact hχ
  have hsq : Nonempty (SSet.Homotopy (φ.hom ≫ 𝟙 A.obj) (k.hom ≫ q₁.hom)) := by
    rw [Category.comp_id]
    exact (homMk_spacesEdgeOfHom_eq_iff_homotopy φ (k ≫ q₁)).1
      (by rw [homMk_spacesEdgeOfHom_comp]; exact hχc.symm)
  have : Fibration (pullback.fst g.hom R.p) := fibration_of_isPullback hQ.flip
  refine (hasEssentiallySmallFiberAt_iff_of_homotopySquare hk
    (hasSimplicialHomotopyInverse_of_isIso _) hsq α).trans
      (((hasEssentiallySmallFiberAt_iff_of_fibration (pullback.fst g.hom R.p) α).trans ?_).trans
        (hasEssentiallySmallFiberAt_iff_of_replacement R (g.hom.app _ α)).symm)
  exact isEssentiallySmallSpace_iff_of_iso (pullbackSymmetry _ _ ≪≫
    pullbackRightPullbackFstIso g.hom R.p (SSet.const α) ≪≫
      pullback.congrHom (SSet.const_comp _ _) rfl ≪≫ pullbackSymmetry _ _)

/-! ### Edges of spaces -/

/-- **Total spaces, in `Ŝ`.** A morphism of `spaces.{u + 1}` with essentially `u`-small homotopy
fibers into an essentially `u`-small space has an essentially `u`-small source. -/
theorem isEssentiallySmallSpace_source_of_hasEssentiallySmallFiberAt
    {x y : spaces.{u + 1} _⦋0⦌} (e : Edge x y)
    (hy : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv y).obj)
    (he : ∀ b, HasEssentiallySmallFiberAt (spacesHom e).hom b) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv x).obj := by
  have := (spaces.vertexEquiv x).property
  have := (spaces.vertexEquiv y).property
  exact isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt _ hy he

/-- **Fibers, in `Ŝ`.** A morphism between essentially `u`-small spaces of `spaces.{u + 1}` has
essentially `u`-small homotopy fibers. -/
theorem hasEssentiallySmallFiberAt_spacesHom {x y : spaces.{u + 1} _⦋0⦌} (e : Edge x y)
    (hx : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv x).obj)
    (hy : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv y).obj)
    (b : (spaces.vertexEquiv y).obj _⦋0⦌) : HasEssentiallySmallFiberAt (spacesHom e).hom b := by
  have := (spaces.vertexEquiv x).property
  have := (spaces.vertexEquiv y).property
  exact hasEssentiallySmallFiberAt_of_isEssentiallySmallSpace _ hx hy b

/-- **Base change, in `Ŝ`.** Let `s` be a pullback square of `spaces.{u + 1}` with corner `x`, left
side `x ⟶ a`, bottom side `ac : a ⟶ c` and right side `bc : b ⟶ c`. If `a` is essentially `u`-small
and the homotopy fibers of `bc` over the points in the image of `ac` are essentially `u`-small, then
`x` is essentially `u`-small. -/
theorem IsPullbackSquare.isEssentiallySmallSpace_of_hasEssentiallySmallFiberAt
    {s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1}} (hs : IsPullbackSquare s)
    {x a b c : spaces.{u + 1} _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c}
    {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc)
    (ha : IsEssentiallySmallSpace.{u} (spaces.vertexEquiv a).obj)
    (hbc : ∀ α, HasEssentiallySmallFiberAt (spacesHom bc).hom ((spacesHom ac).hom.app _ α)) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv x).obj :=
  isEssentiallySmallSpace_source_of_hasEssentiallySmallFiberAt xa ha fun α ↦
    (hs.hasEssentiallySmallFiberAt_iff h α).2 (hbc α)

/-- The essentially `Cardinal.univ.{u, u + 1}`-small homotopy fibers of a morphism of `Ŝ` are the
essentially `u`-small homotopy fibers of its underlying map of Kan complexes. -/
theorem hasEssentiallyCardinalSmallFibers_univ_iff_forall_hasEssentiallySmallFiberAt
    {x y : spaces.{u + 1} _⦋0⦌} (e : Edge x y) :
    HasEssentiallyCardinalSmallFibers Cardinal.univ.{u, u + 1} e ↔
      ∀ b, HasEssentiallySmallFiberAt (spacesHom e).hom b :=
  (hasEssentiallyCardinalSmallFibers_univ_iff e).trans ⟨fun h b R ↦ h R b, fun h R b ↦ h b R⟩

end

end HigherToposTheory
