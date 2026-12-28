/-
The proof of `exists_section_of_trivialKanFibrations` is adapted from the private
`exists_section_of_rlp_mono` in
LeanFormalizations/Quasicategories/TrivialFibrationIsoClasses.lean
at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
public import LeanFormalizations.Quasicategories.RightMappingSpaceEdgeBaseChange
import HigherToposTheory.Chapter2.CartesianFibrations
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter2.RightMappingSpaces
import all HigherToposTheory.Chapter2.RightMappingComparison
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.OvercategoryRelativeAnodyne
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Locally Cartesian edges and the fiber sequence of mapping spaces

[HTT Definition 2.4.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=138)
(April 9, 2017, printed p. 120, PDF p. 138). Let `p : X ⟶ S` be an inner fibration. An
edge `e : Δ¹ ⟶ X` is locally `p`-Cartesian if it is a `p'`-Cartesian edge of the fiber
product `X ×_S Δ¹`, where `p' : X ×_S Δ¹ ⟶ Δ¹` is the projection. The fiber product is
taken along `p ∘ e`, and `e` is the edge with components `e` and `𝟙 Δ¹`
(`IsLocallyPCartesianEdge`). Cartesian edges are locally Cartesian, and Remark 2.4.1.12,
invariance under pullback, holds for all maps (`isLocallyCartesianEdge_iff_of_isPullback`).

[HTT Proposition 2.4.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=149)
(printed p. 131, PDF p. 149). Let `p : C ⟶ D` be an inner fibration of quasicategories,
`X, Y` vertices of `C`, and `e : X' ⟶ Y` a locally `p`-Cartesian edge lifting
`ē : p(X) ⟶ p(Y)`. Then `Map_{C_{p(X)}}(X, X') ⟶ Map_C(X, Y) ⟶ Map_D(p(X), p(Y))` is a fiber
sequence over `ē`. The analysis before the proposition makes this precise with the Book right
mapping spaces and the Kan fibration `φ : Hom^R_C(X, Y) ⟶ Hom^R_D(p(X), p(Y))` of
Lemma 2.4.4.1:

* `F` is the strict fiber of `C_{/e} ×_C {X} → D_{/ē} ×_D {p(X)}` over the vertex
  `σ = s₀(ē)` (`cartesianFiberSequenceSpace`, `edgeDegenerateVertex`). HTT writes `s₁(ē)`.
  The face of `s₁(ē)` opposite the cone point is the degenerate edge at `p(Y)`, so unless `ē`
  is degenerate only `s₀(ē)`, with vertices `p(X), p(X), p(Y)`, lies in `D_{/ē}`.
* Restriction to the target of `Δ¹` is a map `F ⟶ φ⁻¹(ē)` (`cartesianFiberSequenceFst`). It
  is a base change of the comparison of Definition 2.4.1.1, hence a trivial Kan fibration
  when `e` is `p`-Cartesian.
* Restriction to the source of `Δ¹` is a map `F ⟶ Hom^R_{C_{p(X)}}(X, X')`
  (`cartesianFiberSequenceSnd`). It is a base change of the comparison of the overcategory
  form of Proposition 2.1.2.5, hence a trivial Kan fibration for every inner fibration `p`.

Both restriction maps factor through the square of strict fibers for a restriction of
diagrams (`restrictionFiberSquareTop` and its companions). This generalises the square for
the target vertex in `HigherToposTheory.Chapter2.HomotopyCartesianSquares` to an arbitrary
restriction `k`, which here is `δ 0` or `δ 1`.

The proof of the proposition reduces the locally Cartesian case to the Cartesian one by base
change along `ē`. The space `F` and its two maps are those of the base change
`p' : C ×_D Δ¹ ⟶ Δ¹` (`locallyCartesianFiberSequenceFst`, `locallyCartesianFiberSequenceSnd`).
The first target is identified with `φ⁻¹(ē)` by the shared base-change step
`isPullback_rightMappingSpaceMap_of_edge`, since `Hom^R_{Δ¹}(0, 1)` is terminal. For the
second target, the strict fiber `C_{p(X)}` of `p` is presented as the strict fiber of `p'`
over `0`, so it is the same Book right mapping space `Hom^R_{C_{p(X)}}(X, X')`.

We state the result in three forms:

* `exists_trivialKanFibrations_of_isLocallyPCartesianEdge`: the zigzag of trivial Kan
  fibrations out of a Kan complex `F`, as HTT summarises the analysis;
* `exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge`: a simplicial homotopy
  equivalence `φ⁻¹(ē) ⟶ Hom^R_{C_{p(X)}}(X, X')`;
* `isHomotopyCartesian_locallyCartesianFiberSequence`: the printed fiber sequence, as a
  homotopy Cartesian square of Kan complexes with the point over `ē`. Its map
  `Hom^R_{C_{p(X)}}(X, X') ⟶ Hom^R_C(X, Y)` is composition with `e`, made explicit through a
  section of the trivial Kan fibration `F ⟶ Hom^R_{C_{p(X)}}(X, X')`.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open LeanFormalizations.Quasicategories (KanHomotopyCategory HasSimplicialHomotopyInverse)
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

/-! ### Locally Cartesian edges -/

/-- The edge `e` of `X`, regarded as an edge of the fiber product `X ×_S Δ¹` along
`p ∘ e`: its components are `e` and the identity of `Δ¹`. -/
abbrev locallyCartesianEdgeLift {X S : SSet.{u}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[1] : SSet.{u}) ⟶ pullback p (e ≫ p) :=
  pullback.lift e (𝟙 _) (Category.id_comp _).symm

/-- HTT Definition 2.4.1.11 for an arbitrary map `p`. The edge `e` is locally Cartesian if
it is Cartesian, as the edge `locallyCartesianEdgeLift p e`, for the projection
`X ×_S Δ¹ ⟶ Δ¹` of the fiber product along `p ∘ e`. -/
def IsLocallyCartesianEdge {X S : SSet.{u}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsCartesianEdge (pullback.snd p (e ≫ p)) (locallyCartesianEdgeLift p e)

/-- A base change of an inner fibration is an inner fibration. -/
instance innerFibration_pullback_snd {X S T : SSet.{u}} (p : X ⟶ S) [SSet.InnerFibration p]
    (g : T ⟶ S) : SSet.InnerFibration (pullback.snd p g) :=
  (SSet.innerFibration_iff _).2
    (SSet.innerFibrations.pullback_snd _ _ ((SSet.innerFibration_iff p).1 inferInstance))

/-- HTT Definition 2.4.1.11. Let `p : X ⟶ S` be an inner fibration and `e : Δ¹ ⟶ X` an
edge. Then `e` is locally `p`-Cartesian if it is a `p'`-Cartesian edge of the fiber product
`X ×_S Δ¹`, where `p' : X ×_S Δ¹ ⟶ Δ¹` is the projection. The fiber product is taken along
`p ∘ e`, and `e` is regarded as an edge of it through its components `e` and `𝟙 Δ¹`. -/
abbrev IsLocallyPCartesianEdge {X S : SSet.{u}} (p : X ⟶ S) [SSet.InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsLocallyCartesianEdge p e

/-- HTT Definition 2.4.1.11 unfolded: `p'` is an inner fibration and `e` is `p'`-Cartesian. -/
theorem isLocallyPCartesianEdge_iff {X S : SSet.{u}} (p : X ⟶ S) [SSet.InnerFibration p]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsLocallyPCartesianEdge p e ↔
      IsPCartesianEdge (pullback.snd p (e ≫ p)) (locallyCartesianEdgeLift p e) :=
  Iff.rfl

/-- A Cartesian edge is locally Cartesian: Cartesian edges are stable under base change
(HTT Proposition 2.4.1.3 (2)). -/
theorem IsCartesianEdge.isLocallyCartesianEdge {X S : SSet.{u}} {p : X ⟶ S}
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsCartesianEdge p e) : IsLocallyCartesianEdge p e :=
  isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p (e ≫ p)) _ (by
    rw [pullback.lift_fst]
    exact he)

/-- The comparison `X' ×_{S'} Δ¹ ⟶ X ×_S Δ¹` of fiber products along `p' ∘ e` and
`p ∘ q ∘ e` for a square `q ≫ p = p' ≫ g`. -/
private def locallyCartesianBaseChange {X' X S' S : SSet.{u}} {q : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (w : q ≫ p = p' ≫ g) (e : (Δ[1] : SSet.{u}) ⟶ X') :
    pullback p' (e ≫ p') ⟶ pullback p ((e ≫ q) ≫ p) :=
  pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _) (by
    rw [Category.assoc, w, ← Category.assoc, pullback.condition]
    simp only [Category.assoc, w])

private theorem isPullback_locallyCartesianBaseChange {X' X S' S : SSet.{u}} {q : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (h : IsPullback q p' p g)
    (e : (Δ[1] : SSet.{u}) ⟶ X') :
    IsPullback (locallyCartesianBaseChange h.w e) (pullback.snd p' (e ≫ p'))
      (pullback.snd p ((e ≫ q) ≫ p)) (𝟙 _) := by
  have s := (IsPullback.of_hasPullback p' (e ≫ p')).paste_horiz h
  have e₁ : locallyCartesianBaseChange h.w e ≫ pullback.fst p ((e ≫ q) ≫ p) =
      pullback.fst p' (e ≫ p') ≫ q := pullback.lift_fst _ _ _
  have e₂ : 𝟙 (Δ[1] : SSet.{u}) ≫ (e ≫ q) ≫ p = (e ≫ p') ≫ g := by
    simp only [Category.id_comp, Category.assoc, h.w]
  rw [← e₁, ← e₂] at s
  exact IsPullback.of_right s (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

/-- HTT Remark 2.4.1.12. For a pullback square `q ≫ p = p' ≫ g` of simplicial sets, an
edge `e` of `X'` is locally `p'`-Cartesian if and only if `q(e)` is locally `p`-Cartesian.
This holds for all maps, not only inner fibrations: the two fiber products over `Δ¹` are
isomorphic over `Δ¹`, compatibly with the two lifts of the edge. -/
theorem isLocallyCartesianEdge_iff_of_isPullback {X' X S' S : SSet.{u}} {q : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (h : IsPullback q p' p g)
    (e : (Δ[1] : SSet.{u}) ⟶ X') :
    IsLocallyCartesianEdge p' e ↔ IsLocallyCartesianEdge p (e ≫ q) := by
  let θ := locallyCartesianBaseChange h.w e
  have hθ := isPullback_locallyCartesianBaseChange h e
  have : IsIso θ := hθ.isIso_fst_of_isIso
  have hlift : locallyCartesianEdgeLift p' e ≫ θ = locallyCartesianEdgeLift p (e ≫ q) := by
    apply pullback.hom_ext
    · simp [θ, locallyCartesianBaseChange]
    · simp [θ, locallyCartesianBaseChange]
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · have hinv : IsPullback (inv θ) (pullback.snd p ((e ≫ q) ≫ p)) (pullback.snd p' (e ≫ p'))
        (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [Category.comp_id, IsIso.inv_comp_eq]
        exact (hθ.w.trans (Category.comp_id _)).symm⟩
    refine isCartesianEdge_of_isPullback hinv _ ?_
    rw [← hlift, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact he
  · refine isCartesianEdge_of_isPullback hθ _ ?_
    rw [hlift]
    exact he

/-! ### HTT Proposition 2.1.2.5 for overcategories -/

/-- HTT Proposition 2.1.2.5 for overcategories, the counterpart used in the analysis before
Proposition 2.4.4.2. For a left anodyne restriction `k` and an inner fibration `q`, the
relative overcategory comparison `X_{/p} → X_{/k ≫ p} ×_{S_{/k ≫ p ≫ q}} S_{/p ≫ q}` is a
trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne
    {A B X S : SSet.{u}} (k : A ⟶ B) (hk : IsLeftAnodyne k) (p : B ⟶ X) (q : X ⟶ S)
    [SSet.InnerFibration q] :
    trivialKanFibrations (simplicialOvercategoryRelativeComparison k p q) := by
  have h := LeanFormalizations.Quasicategories.rlp_monomorphisms_leftJoinExtensionsRelativeComparison_of_leftAnodyne
    k ((isLeftAnodyne_iff_leftAnodyneExtensions k).1 hk) p q
  rw [SSet.rlp_monomorphisms] at h
  exact (trivialKanFibrations.arrow_mk_iso_iff
    (simplicialOvercategoryRelativeComparisonIsoShared k p q)).2 h

/-- The inclusion of the source vertex `{0} ⊆ Δ¹` is left anodyne. -/
theorem isLeftAnodyne_stdSimplex_δ_one :
    IsLeftAnodyne (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  (isLeftAnodyne_iff_leftAnodyneExtensions _).2
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint

/-! ### The square of strict fibers for a restriction of diagrams -/

section RestrictionSquare

variable {K L C D : SSet.{u}}

/-- The top map `C_{/f} ×_C {x} → C_{/k ≫ f} ×_C {x}` of the square of strict fibers for a
restriction `k` of diagrams: restriction along `k`. For `k = δ 0 : Δ[0] ⟶ Δ[1]` this is
`cartesianEdgeFiberSquareTop`. -/
abbrev restrictionFiberSquareTop (k : K ⟶ L) (f : L ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber f x ⟶ simplicialOvercategoryFiber (k ≫ f) x :=
  simplicialOvercategoryFiberRestrict k rfl x

/-- The left map `C_{/f} ×_C {x} → D_{/p ∘ f} ×_D {p(x)}`: postcomposition with `p`. -/
abbrev restrictionFiberSquareLeft (p : C ⟶ D) (f : L ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber f x ⟶ simplicialOvercategoryFiber (f ≫ p) (x ≫ p) :=
  simplicialOvercategoryFiberChange f (𝟙 _) p (Category.id_comp _) x

/-- The right map `C_{/k ≫ f} ×_C {x} → D_{/p ∘ k ≫ f} ×_D {p(x)}`: postcomposition with
`p`. -/
abbrev restrictionFiberSquareRight (k : K ⟶ L) (p : C ⟶ D) (f : L ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber (k ≫ f) x ⟶ simplicialOvercategoryFiber (k ≫ f ≫ p) (x ≫ p) :=
  simplicialOvercategoryFiberChange (k ≫ f) (𝟙 _) p (by rw [Category.id_comp, Category.assoc]) x

/-- The bottom map `D_{/p ∘ f} ×_D {p(x)} → D_{/p ∘ k ≫ f} ×_D {p(x)}`: restriction along
`k`. -/
abbrev restrictionFiberSquareBottom (k : K ⟶ L) (p : C ⟶ D) (f : L ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiber (f ≫ p) (x ≫ p) ⟶
      simplicialOvercategoryFiber (k ≫ f ≫ p) (x ≫ p) :=
  simplicialOvercategoryFiberRestrict k rfl (x ≫ p)

private theorem restrict_change_eq' (k : K ⟶ L) (p : C ⟶ D) (f : L ⟶ C) :
    simplicialOvercategoryRestrict (p := f) (r := k ≫ f) k rfl ≫
      simplicialOvercategoryChange (r := k ≫ f ≫ p) (k ≫ f) (𝟙 _) p
        (by rw [Category.id_comp, Category.assoc]) =
    simplicialOvercategoryPostcomp f p ≫
      simplicialOvercategoryRestrict (p := f ≫ p) (r := k ≫ f ≫ p) k rfl := by
  have h := simplicialOvercategoryRelativeComparison k f p ≫= pullback.condition
  simpa only [simplicialOvercategoryRelativeComparison_fst_assoc,
    simplicialOvercategoryRelativeComparison_snd_assoc] using h

/-- The square of strict fibers for a restriction of diagrams commutes. -/
theorem restrictionFiberSquare_commSq (k : K ⟶ L) (p : C ⟶ D) (f : L ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    CommSq (restrictionFiberSquareTop k f x) (restrictionFiberSquareLeft p f x)
      (restrictionFiberSquareRight k p f x) (restrictionFiberSquareBottom k p f x) := by
  refine ⟨pullback.hom_ext ?_ ?_⟩
  · simp only [Category.assoc, simplicialOvercategoryFiberChange_fst,
      simplicialOvercategoryFiberRestrict_fst, simplicialOvercategoryFiberRestrict_fst_assoc,
      simplicialOvercategoryFiberChange_fst_assoc]
    rw [restrict_change_eq']
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The comparison from the strict fiber `(C_{/k ≫ f} ×_{D_{/k ≫ f ≫ p}} D_{/f ≫ p}) ×_C {x}`
of the target of the relative overcategory comparison to the strict pullback of the cospan
of the square of fibers. It is an isomorphism. For `k = δ 0` this is
`cartesianEdgeFiberPullbackComparison`. -/
def restrictionFiberPullbackComparison (k : K ⟶ L) (p : C ⟶ D) (f : L ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    relativeSimplicialOvercategoryFiber k f p x ⟶
      pullback (restrictionFiberSquareRight k p f x) (restrictionFiberSquareBottom k p f x) :=
  pullback.lift
    (pullback.lift
      (pullback.fst (relativeSimplicialOvercategoryProjection k f p) x ≫ pullback.fst _ _)
      (pullback.snd (relativeSimplicialOvercategoryProjection k f p) x)
      (by rw [Category.assoc]; exact pullback.condition))
    (pullback.lift
      (pullback.fst (relativeSimplicialOvercategoryProjection k f p) x ≫ pullback.snd _ _)
      (pullback.snd (relativeSimplicialOvercategoryProjection k f p) x)
      (by
        have h₁ := simplicialOvercategoryRestrict_projection (p := f ≫ p)
          (r := k ≫ f ≫ p) k rfl
        have h₂ := simplicialOvercategoryChange_projection
          (r := k ≫ f ≫ p) (k ≫ f) (𝟙 _) p (by rw [Category.id_comp, Category.assoc])
        have h₃ := pullback.condition (f := simplicialOvercategoryChange
          (r := k ≫ f ≫ p) (k ≫ f) (𝟙 _) p (by rw [Category.id_comp, Category.assoc]))
          (g := simplicialOvercategoryRestrict (p := f ≫ p) (r := k ≫ f ≫ p) k rfl)
        have h₄ : pullback.fst (relativeSimplicialOvercategoryProjection k f p) x ≫
            pullback.fst _ _ ≫ simplicialOvercategoryProjection (k ≫ f) =
              pullback.snd (relativeSimplicialOvercategoryProjection k f p) x ≫ x :=
          pullback.condition
        rw [← h₁, Category.assoc, ← reassoc_of% h₃, h₂, reassoc_of% h₄]))
    (pullback.hom_ext (by simp [pullback.condition]) (by simp))

/-- The strict pullback of the cospan of the square of fibers is the target of the
relative comparison on fibers. -/
theorem isIso_restrictionFiberPullbackComparison (k : K ⟶ L) (p : C ⟶ D) (f : L ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) : IsIso (restrictionFiberPullbackComparison k p f x) := by
  let qA := pullback.fst (restrictionFiberSquareRight k p f x)
    (restrictionFiberSquareBottom k p f x)
  let qB := pullback.snd (restrictionFiberSquareRight k p f x)
    (restrictionFiberSquareBottom k p f x)
  have hQ : (qA ≫ pullback.fst _ _) ≫ simplicialOvercategoryChange (r := k ≫ f ≫ p) (k ≫ f)
      (𝟙 _) p (by rw [Category.id_comp, Category.assoc]) =
      (qB ≫ pullback.fst _ _) ≫ simplicialOvercategoryRestrict (p := f ≫ p)
        (r := k ≫ f ≫ p) k rfl := by
    have h := pullback.condition (f := restrictionFiberSquareRight k p f x)
      (g := restrictionFiberSquareBottom k p f x) =≫ pullback.fst _ _
    simpa only [Category.assoc, simplicialOvercategoryFiberChange_fst,
      simplicialOvercategoryFiberRestrict_fst] using h
  let rel := pullback.lift _ _ hQ
  have hrel : rel ≫ relativeSimplicialOvercategoryProjection k f p =
      (qA ≫ pullback.snd _ _) ≫ x := by
    rw [relativeSimplicialOvercategoryProjection, pullback.lift_fst_assoc, Category.assoc,
      pullback.condition, Category.assoc]
  refine ⟨pullback.lift rel (qA ≫ pullback.snd _ _) hrel, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [restrictionFiberPullbackComparison, rel, qA]
      · simp [restrictionFiberPullbackComparison, rel, qB]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [restrictionFiberPullbackComparison, rel, qA]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply pullback.hom_ext
      · simp [restrictionFiberPullbackComparison, rel, qB]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Under the identification of the strict pullback, the relative comparison on fibers is
the strict gap map of the square of fibers. -/
theorem simplicialOvercategoryFiberRelativeComparison_comp_restrictionFiberPullbackComparison
    (k : K ⟶ L) (p : C ⟶ D) (f : L ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiberRelativeComparison k f p x ≫
        restrictionFiberPullbackComparison k p f x =
      pullback.lift (restrictionFiberSquareTop k f x) (restrictionFiberSquareLeft p f x)
        (restrictionFiberSquare_commSq k p f x).w := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [restrictionFiberPullbackComparison]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · simp [restrictionFiberPullbackComparison]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- If the relative overcategory comparison for `k` is a trivial Kan fibration, then so is
the strict gap map of the square of fibers over every vertex `x`. -/
theorem trivialKanFibrations_restrictionFiberSquare_gap {k : K ⟶ L} {p : C ⟶ D} {f : L ⟶ C}
    (h : trivialKanFibrations (simplicialOvercategoryRelativeComparison k f p))
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (pullback.lift (restrictionFiberSquareTop k f x)
      (restrictionFiberSquareLeft p f x) (restrictionFiberSquare_commSq k p f x).w) := by
  rw [← simplicialOvercategoryFiberRelativeComparison_comp_restrictionFiberPullbackComparison]
  have := isIso_restrictionFiberPullbackComparison k p f x
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_simplicialOvercategoryFiberRelativeComparison k f p h x)
    (trivialKanFibrations.of_isIso _)

end RestrictionSquare

/-! ### Probes of strict overcategory fibers -/

section Probes

variable {K C D T : SSet.{u}}

/-- Maps into a strict overcategory fiber are determined by their join extensions. -/
theorem simplicialOvercategoryFiber_hom_ext {r : K ⟶ C} {z : (Δ[0] : SSet.{u}) ⟶ C}
    {f g : T ⟶ simplicialOvercategoryFiber r z}
    (h : (simplicialOvercategoryFiberHomEquiv r z T f).val =
      (simplicialOvercategoryFiberHomEquiv r z T g).val) : f = g :=
  (simplicialOvercategoryFiberHomEquiv r z T).injective (Subtype.ext h)

/-- Change of diagram and ambient simplicial set acts on the join extension of a probe of a
strict fiber. -/
theorem simplicialOvercategoryFiberHomEquiv_change {A : SSet.{u}} (p : K ⟶ C) {r : A ⟶ D}
    (i : A ⟶ K) (q : C ⟶ D) (h : i ≫ p ≫ q = r) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (f : T ⟶ simplicialOvercategoryFiber p x) :
    (simplicialOvercategoryFiberHomEquiv r (x ≫ q) T
        (f ≫ simplicialOvercategoryFiberChange p i q h x)).val =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
        (simplicialOvercategoryFiberHomEquiv p x T f).val ≫ q := by
  change (simplicialOvercategoryHomEquiv r T
      ((f ≫ simplicialOvercategoryFiberChange p i q h x) ≫ pullback.fst _ _)).val =
    simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
      (simplicialOvercategoryHomEquiv p T (f ≫ pullback.fst _ _)).val ≫ q
  rw [Category.assoc, simplicialOvercategoryFiberChange_fst, ← Category.assoc,
    simplicialOvercategoryHomEquiv_change]

/-- Restriction of the diagram acts on the join extension of a probe of a strict fiber. -/
theorem simplicialOvercategoryFiberHomEquiv_restrict {A : SSet.{u}} {p : K ⟶ C} {r : A ⟶ C}
    (i : A ⟶ K) (hi : i ≫ p = r) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (f : T ⟶ simplicialOvercategoryFiber p x) :
    (simplicialOvercategoryFiberHomEquiv r x T
        (f ≫ simplicialOvercategoryFiberRestrict i hi x)).val =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
        (simplicialOvercategoryFiberHomEquiv p x T f).val := by
  change (simplicialOvercategoryHomEquiv r T
      ((f ≫ simplicialOvercategoryFiberRestrict i hi x) ≫ pullback.fst _ _)).val =
    simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
      (simplicialOvercategoryHomEquiv p T (f ≫ pullback.fst _ _)).val
  rw [Category.assoc, simplicialOvercategoryFiberRestrict_fst, ← Category.assoc,
    simplicialOvercategoryHomEquiv_restrict]

/-- Two successive restrictions on strict cone fibers restrict along the composite diagram map. -/
theorem simplicialOvercategoryFiberRestrict_comp
    {A B D C : SSet.{u}} {pD : D ⟶ C} {pB : B ⟶ C} {pA : A ⟶ C}
    (i : A ⟶ B) (j : B ⟶ D) (hj : j ≫ pD = pB) (hi : i ≫ pB = pA)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    simplicialOvercategoryFiberRestrict j hj x ≫ simplicialOvercategoryFiberRestrict i hi x =
      simplicialOvercategoryFiberRestrict (i ≫ j) (by rw [Category.assoc, hj, hi]) x := by
  apply (simplicialOvercategoryFiberHomEquiv pA x _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict j hj x),
    simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict (i ≫ j) _ x),
    simplicialOvercategoryFiberHomEquiv_restrict, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]

/-- Strict overcategory fibers for equal diagrams and equal vertices. -/
def simplicialOvercategoryFiberCongr {r r' : K ⟶ C} {z z' : (Δ[0] : SSet.{u}) ⟶ C}
    (hr : r = r') (hz : z = z') :
    simplicialOvercategoryFiber r z ≅ simplicialOvercategoryFiber r' z' :=
  eqToIso (by rw [hr, hz])

/-- The identification of strict fibers for equal data does not change join extensions. -/
@[simp]
theorem simplicialOvercategoryFiberHomEquiv_congr_hom {r r' : K ⟶ C}
    {z z' : (Δ[0] : SSet.{u}) ⟶ C} (hr : r = r') (hz : z = z')
    (f : T ⟶ simplicialOvercategoryFiber r z) :
    (simplicialOvercategoryFiberHomEquiv r' z' T
        (f ≫ (simplicialOvercategoryFiberCongr hr hz).hom)).val =
      (simplicialOvercategoryFiberHomEquiv r z T f).val := by
  subst hr hz
  simp [simplicialOvercategoryFiberCongr]


end Probes

/-! ### The vertex `σ = s₀(ē)` -/

/-- The degeneracy `Δ⁰ ⋆ Δ¹ ≅ Δ² ⟶ Δ¹`, on vertices `0, 1, 2 ↦ 0, 0, 1`. It sends the
cone point to the source of `Δ¹` and is the identity on `Δ¹`. -/
def joinPointEdgeCollapse : simplicialJoin (Δ[0] : SSet.{u}) Δ[1] ⟶ Δ[1] :=
  (simplicialJoinStdIso 0 1).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ 0)

/-- The collapse sends the cone point to the source `0` of `Δ¹`. -/
@[reassoc (attr := simp)]
theorem simplicialJoinInl_joinPointEdgeCollapse :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ joinPointEdgeCollapse =
      SSet.stdSimplex.δ (1 : Fin 2) := by
  rw [joinPointEdgeCollapse, ← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp]
  apply congrArg SSet.stdSimplex.map
  ext j
  fin_cases j
  decide

/-- The collapse is the identity on the factor `Δ¹`. -/
@[reassoc (attr := simp)]
theorem simplicialJoinInr_joinPointEdgeCollapse :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ joinPointEdgeCollapse = 𝟙 _ := by
  rw [joinPointEdgeCollapse, ← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp,
    ← SSet.stdSimplex.map_id]
  apply congrArg SSet.stdSimplex.map
  ext j
  fin_cases j <;> decide

/-- Restricted to the target of `Δ¹`, the collapse is the edge `Δ⁰ ⋆ Δ⁰ ≅ Δ¹`. -/
theorem joinPointEdgeCollapse_target :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
      joinPointEdgeCollapse = (simplicialJoinStdIso 0 0).hom := by
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · change simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ _ = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinInl_joinPointEdgeCollapse, Category.id_comp, simplicialJoinStdIso_inl]
    apply congrArg SSet.stdSimplex.map
    ext j
    fin_cases j
    decide
  · change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ _ = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinInr_joinPointEdgeCollapse, Category.comp_id, simplicialJoinStdIso_inr]
    apply congrArg SSet.stdSimplex.map
    ext j
    fin_cases j
    decide

/-- Restricted to the source of `Δ¹`, the collapse is constant at the source. -/
theorem joinPointEdgeCollapse_source :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (1 : Fin 2)) ≫
      joinPointEdgeCollapse = toPoint _ ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · change simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ _ = simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      simplicialJoinInl_joinPointEdgeCollapse, Category.id_comp, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ toPoint _) (𝟙 _), Category.id_comp]
  · change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ _ = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinInr_joinPointEdgeCollapse, Category.comp_id, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ toPoint _) (𝟙 _), Category.id_comp]

/-- HTT's vertex `σ` of `D_{/ē} ×_D {ē(0)}` for an edge `ē : Δ¹ ⟶ D` and its source
`z = ē(0)`: the degenerate 2-simplex `s₀(ē)` with vertices `ē(0), ē(0), ē(1)`, regarded as
the join extension `Δ⁰ ⋆ Δ¹ ⟶ Δ¹ ⟶ D` of `ē` with cone point `z`. HTT writes `s₁(ē)`, but
the face of `s₁(ē)` opposite the cone point is the degenerate edge at `ē(1)`, so unless `ē` is
degenerate only `s₀(ē)` lies in `D_{/ē}`. -/
def edgeDegenerateVertex {D : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ D)
    (z : (Δ[0] : SSet.{u}) ⟶ D) (hz : SSet.stdSimplex.δ (1 : Fin 2) ≫ g = z) :
    (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber g z :=
  (simplicialOvercategoryFiberHomEquiv g z Δ[0]).symm
    ⟨joinPointEdgeCollapse ≫ g,
      by rw [simplicialJoinInl_joinPointEdgeCollapse_assoc, hz,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (toPoint _) (𝟙 _), Category.id_comp],
      by rw [simplicialJoinInr_joinPointEdgeCollapse_assoc]⟩

/-- The join extension of `σ` is the collapse followed by the edge. -/
@[simp]
theorem simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex {D : SSet.{u}}
    (g : (Δ[1] : SSet.{u}) ⟶ D) (z : (Δ[0] : SSet.{u}) ⟶ D)
    (hz : SSet.stdSimplex.δ (1 : Fin 2) ≫ g = z) :
    (simplicialOvercategoryFiberHomEquiv g z Δ[0] (edgeDegenerateVertex g z hz)).val =
      joinPointEdgeCollapse ≫ g := by
  rw [edgeDegenerateVertex, Equiv.apply_symm_apply]

/-! ### The space `F` and its restriction maps -/

section FiberSpace

variable {C D : SSet.{u}} (p : C ⟶ D) (e : (Δ[1] : SSet.{u}) ⟶ C)
  (x : (Δ[0] : SSet.{u}) ⟶ C) (hx : SSet.stdSimplex.δ (1 : Fin 2) ≫ e ≫ p = x ≫ p)

/-- HTT's simplicial set `F` in the analysis before Proposition 2.4.4.2: the strict fiber of
`C_{/e} ×_C {X} → D_{/ē} ×_D {p(X)}` over `σ = s₀(ē)`. Equivalently it is the fiber of
`C_{/e} → D_{/ē} ×_D C` over `(σ, X)`. Here `ē = p ∘ e` and `hx` says that `ē` starts at
`p(X)`. -/
abbrev cartesianFiberSequenceSpace : SSet.{u} :=
  pullback (restrictionFiberSquareLeft p e x) (edgeDegenerateVertex (e ≫ p) (x ≫ p) hx)

/-- Restriction along `k : K ⟶ Δ¹` on `F`. It lands in the strict fiber of
`C_{/k ≫ e} ×_C {X} → D_{/k ≫ ē} ×_D {p(X)}` over the restriction of `σ`. -/
def cartesianFiberSequenceRestriction {K : SSet.{u}} (k : K ⟶ Δ[1]) :
    cartesianFiberSequenceSpace p e x hx ⟶
      pullback (restrictionFiberSquareRight k p e x)
        (edgeDegenerateVertex (e ≫ p) (x ≫ p) hx ≫ restrictionFiberSquareBottom k p e x) :=
  pullback.lift (pullback.fst _ _ ≫ restrictionFiberSquareTop k e x) (pullback.snd _ _) (by
    rw [Category.assoc, (restrictionFiberSquare_commSq k p e x).w]
    exact pullback.condition_assoc _)

/-- On the overcategory leg, the restriction map on `F` restricts the join extension. -/
@[reassoc (attr := simp)]
theorem cartesianFiberSequenceRestriction_fst {K : SSet.{u}} (k : K ⟶ Δ[1]) :
    cartesianFiberSequenceRestriction p e x hx k ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ restrictionFiberSquareTop k e x :=
  pullback.lift_fst _ _ _

/-- The restriction map on `F` preserves the point leg. -/
@[reassoc (attr := simp)]
theorem cartesianFiberSequenceRestriction_snd {K : SSet.{u}} (k : K ⟶ Δ[1]) :
    cartesianFiberSequenceRestriction p e x hx k ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- If the relative overcategory comparison for `k` is a trivial Kan fibration, then so is
restriction along `k` on `F`. It is a base change of the strict gap map of the square of
fibers, along the inclusion of the fiber over `σ`. -/
theorem trivialKanFibrations_cartesianFiberSequenceRestriction {K : SSet.{u}} (k : K ⟶ Δ[1])
    (h : trivialKanFibrations (simplicialOvercategoryRelativeComparison k e p)) :
    trivialKanFibrations (cartesianFiberSequenceRestriction p e x hx k) := by
  let σ := edgeDegenerateVertex (e ≫ p) (x ≫ p) hx
  let gap := pullback.lift (restrictionFiberSquareTop k e x) (restrictionFiberSquareLeft p e x)
    (restrictionFiberSquare_commSq k p e x).w
  have hbase := trivialKanFibrations.of_isPullback
    (isPullback_vertexFiberMap (restrictionFiberSquareLeft p e x) (pullback.snd _ _) gap
      (pullback.lift_snd _ _ _) σ)
    (trivialKanFibrations_restrictionFiberSquare_gap h x)
  have heq : cartesianFiberSequenceRestriction p e x hx k =
      LeanFormalizations.Quasicategories.vertexFiberMap (restrictionFiberSquareLeft p e x)
          (pullback.snd _ _) gap (pullback.lift_snd _ _ _) σ ≫
        (pullbackLeftPullbackSndIso _ _ σ).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullbackLeftPullbackSndIso_hom_fst,
        cartesianFiberSequenceRestriction_fst]
      simp only [σ, gap, LeanFormalizations.Quasicategories.vertexFiberMap, pullback.lift_fst_assoc,
        Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullbackLeftPullbackSndIso_hom_snd,
        cartesianFiberSequenceRestriction_snd]
      simp only [σ, LeanFormalizations.Quasicategories.vertexFiberMap, pullback.lift_snd]
  rw [heq]
  exact trivialKanFibrations.comp_mem _ _ hbase (trivialKanFibrations.of_isIso _)

end FiberSpace

/-! ### Right mapping spaces, their fibers and strict fibers of `p` -/

section MappingSpaceFibers

variable {C D : SSet.{u}}

/-- A map out of `Δ¹` restricted to the source vertex is constant at the image of `0`. -/
theorem stdSimplex_δ_one_comp_eq_const {X : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ X)
    {v : X _⦋0⦌} (h : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = v) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ g = SSet.const v := by
  rw [SSet.stdSimplex.δ_one_eq_const, SSet.const_comp, h]

/-- A map out of `Δ¹` restricted to the target vertex is constant at the image of `1`. -/
theorem stdSimplex_δ_zero_comp_eq_const {X : SSet.{u}} (g : (Δ[1] : SSet.{u}) ⟶ X)
    {v : X _⦋0⦌} (h : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = v) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ g = SSet.const v := by
  rw [SSet.stdSimplex.δ_zero_eq_const, SSet.const_comp, h]

/-- The vertex of the Book right mapping space `Hom^R_D(x, y)` given by an edge
`g : Δ¹ ⟶ D` from `x` to `y`. It is the shared `rightMappingSpaceEdgePoint` under the
identification `rightMappingSpaceIso` of the Book and shared right mapping spaces. -/
def rightMappingSpaceEdgeVertex (g : (Δ[1] : SSet.{u}) ⟶ D) {x y : D _⦋0⦌}
    (hx : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x)
    (hy : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y) :
    (rightMappingSpace x y) _⦋0⦌ :=
  (rightMappingSpaceIso x y).inv.app _
    (LeanFormalizations.Quasicategories.rightMappingSpaceEdgePoint g hx hy)

/-- The join extension `Δ⁰ ⋆ Δ⁰ ⟶ D` of the vertex given by an edge `g` is `g`. -/
theorem rightMappingSpaceHomEquiv_const_edgeVertex (g : (Δ[1] : SSet.{u}) ⟶ D) {x y : D _⦋0⦌}
    (hx : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = x)
    (hy : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y) :
    (rightMappingSpaceHomEquiv Δ[0] x y
      (SSet.const (rightMappingSpaceEdgeVertex g hx hy) : (Δ[0] : SSet.{u}) ⟶ _)).val =
      (simplicialJoinStdIso 0 0).hom ≫ g := by
  have h₁ : (SSet.const (rightMappingSpaceEdgeVertex g hx hy) : (Δ[0] : SSet.{u}) ⟶ _) =
      SSet.const (LeanFormalizations.Quasicategories.rightMappingSpaceEdgePoint g hx hy) ≫
        (rightMappingSpaceIso x y).inv := (SSet.const_comp _ _).symm
  rw [h₁, ← rightMappingSpaceIso_probe, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← SSet.yonedaEquiv_symm_zero
      (LeanFormalizations.Quasicategories.rightMappingSpaceEdgePoint g hx hy),
    LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_vertex_val,
    LeanFormalizations.Quasicategories.rightMappingSpaceEdgePoint_edge, Equiv.symm_apply_apply]
  rfl

/-- The strict fiber `φ⁻¹(v)` of the map `φ : Hom^R_C(x, y) ⟶ Hom^R_D(p(x), p(y))` of Book
right mapping spaces over a vertex `v`. -/
abbrev rightMappingSpaceMapFiber (p : C ⟶ D) (x y : C _⦋0⦌)
    (v : (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) _⦋0⦌) : SSet.{u} :=
  pullback (rightMappingSpaceMap p x y) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)

/-- A vertex `z` of `C` with `p(z) = b`, regarded as a vertex of the strict fiber
`C ×_D {b}` of `p` over `b`. -/
def strictFiberVertex (p : C ⟶ D) {b : D _⦋0⦌} (z : C _⦋0⦌) (hz : p.app (op ⦋0⦌) z = b) :
    (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.const z) (𝟙 _) (by
    rw [SSet.const_comp, hz, Category.id_comp]))

/-- The lift of `z` to the strict fiber maps back to `z`. -/
@[simp]
theorem strictFiberVertex_fst (p : C ⟶ D) {b : D _⦋0⦌} (z : C _⦋0⦌)
    (hz : p.app (op ⦋0⦌) z = b) :
    (pullback.fst p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌)
      (strictFiberVertex p z hz) = z := by
  rw [strictFiberVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]

/-- The strict fiber of `p` over a vertex `c`, with its map to the point. -/
theorem isPullback_strictFiber (p : C ⟶ D) (c : (Δ[0] : SSet.{u}) ⟶ D) :
    IsPullback (pullback.fst p c) (toPoint _) p c := by
  rw [show toPoint (pullback p c) = pullback.snd p c from
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact IsPullback.of_hasPullback p c

/-- Postcomposition on the strict fibers of a vertex diagram is the Book map of right
mapping spaces, after identifying the strict fibers with right mapping spaces. -/
theorem simplicialOvercategoryFiberChange_congr_rightMappingSpaceMap (p : C ⟶ D)
    {r : (Δ[0] : SSet.{u}) ⟶ C} {r' : (Δ[0] : SSet.{u}) ⟶ D} (h : 𝟙 _ ≫ r ≫ p = r')
    {x y : C _⦋0⦌} (hr : r = SSet.const y) (hr' : r' = SSet.const (p.app (op ⦋0⦌) y)) :
    simplicialOvercategoryFiberChange r (𝟙 _) p h (SSet.const x) ≫
        (simplicialOvercategoryFiberCongr hr' (SSet.const_comp x p)).hom =
      (simplicialOvercategoryFiberCongr hr rfl).hom ≫ rightMappingSpaceMap p x y := by
  apply simplicialOvercategoryFiber_hom_ext
  conv_lhs => rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
    ← Category.id_comp (simplicialOvercategoryFiberChange r (𝟙 _) p h _),
    simplicialOvercategoryFiberHomEquiv_change]
  conv_rhs => rw [← rightMappingSpaceHomEquiv_val, rightMappingSpaceMap_homEquiv,
    rightMappingSpaceHomEquiv_val, ← Category.id_comp (simplicialOvercategoryFiberCongr hr rfl).hom,
    simplicialOvercategoryFiberHomEquiv_congr_hom]
  rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Let `i : C' ⟶ C` exhibit `C'` as the strict fiber of `p` over a vertex `c` of `D`, and
let `u, u'` be vertices of `C'`. Over a vertex `v` of `D_{/r'} ×_D {p(z)}` whose join
extension is constant at `c`, the strict fiber of postcomposition
`C_{/r} ×_C {z} ⟶ D_{/r'} ×_D {p(z)}` is the Book right mapping space `Hom^R_{C'}(u, u')`.
Here `z` and `r` are the images of `u` and `u'`. -/
theorem isPullback_rightMappingSpaceMap_strictFiber {C' : SSet.{u}} (p : C ⟶ D)
    {i : C' ⟶ C} {c : (Δ[0] : SSet.{u}) ⟶ D} (hC' : IsPullback i (toPoint C') p c)
    {r z : (Δ[0] : SSet.{u}) ⟶ C} {r' : (Δ[0] : SSet.{u}) ⟶ D} (h : 𝟙 _ ≫ r ≫ p = r')
    (v : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategoryFiber r' (z ≫ p))
    (hv : (simplicialOvercategoryFiberHomEquiv r' (z ≫ p) Δ[0] v).val = toPoint _ ≫ c)
    (u u' : C' _⦋0⦌) (hu : SSet.const (i.app (op ⦋0⦌) u) = z)
    (hu' : SSet.const (i.app (op ⦋0⦌) u') = r) :
    IsPullback (rightMappingSpaceMap i u u' ≫ (simplicialOvercategoryFiberCongr hu' hu).hom)
      (toPoint _) (simplicialOvercategoryFiberChange r (𝟙 _) p h z) v := by
  set ι := rightMappingSpaceMap i u u' ≫ (simplicialOvercategoryFiberCongr hu' hu).hom
  have hι : ∀ {T : SSet.{u}} (g : T ⟶ rightMappingSpace u u'),
      (simplicialOvercategoryFiberHomEquiv r z T (g ≫ ι)).val =
        (rightMappingSpaceHomEquiv T u u' g).val ≫ i := by
    intro T g
    rw [← Category.assoc, simplicialOvercategoryFiberHomEquiv_congr_hom,
      ← rightMappingSpaceHomEquiv_val, rightMappingSpaceMap_homEquiv]
  have hι₁ := hι (𝟙 _)
  rw [Category.id_comp] at hι₁
  have w : ι ≫ simplicialOvercategoryFiberChange r (𝟙 _) p h z = toPoint _ ≫ v := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_change, hι₁]
    conv_rhs => rw [simplicialOvercategoryFiberHomEquiv_naturality, hv]
    rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hC'.w,
      ← Category.assoc, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ toPoint _) (_ ≫ toPoint _)]
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  let a := simplicialOvercategoryFiberHomEquiv r z s.pt s.fst
  have ha : a.val ≫ p = toPoint _ ≫ c := by
    have hs : (simplicialOvercategoryFiberHomEquiv r' (z ≫ p) s.pt
        (s.fst ≫ simplicialOvercategoryFiberChange r (𝟙 _) p h z)).val =
        (simplicialOvercategoryFiberHomEquiv r' (z ≫ p) s.pt (s.snd ≫ v)).val :=
      congrArg (fun m ↦ (simplicialOvercategoryFiberHomEquiv r' (z ≫ p) s.pt m).val) s.condition
    rw [simplicialOvercategoryFiberHomEquiv_change, simplicialOvercategoryFiberHomEquiv_naturality,
      hv, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at hs
    rw [hs, ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ toPoint _) (toPoint _)]
  let l := hC'.lift a.val (toPoint _) ha
  have hl₁ : simplicialJoinInl s.pt Δ[0] ≫ l = SSet.const u := by
    apply hC'.hom_ext
    · rw [Category.assoc, hC'.lift_fst, a.property.1, SSet.const_comp]
      exact (congrArg (toPoint _ ≫ ·) hu.symm).trans (SSet.comp_const _ _)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hl₂ : simplicialJoinInr s.pt Δ[0] ≫ l = SSet.const u' := by
    apply hC'.hom_ext
    · rw [Category.assoc, hC'.lift_fst, a.property.2, SSet.const_comp]
      exact hu'.symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let lift := (rightMappingSpaceHomEquiv s.pt u u').symm ⟨l, hl₁, hl₂⟩
  have hlift : (rightMappingSpaceHomEquiv s.pt u u' lift).val = l := by
    simp only [lift, Equiv.apply_symm_apply]
  have liftFst : lift ≫ ι = s.fst := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [hι, hlift, hC'.lift_fst]
  refine ⟨lift, liftFst, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, fun {m} hm _ ↦ ?_⟩
  apply (rightMappingSpaceHomEquiv s.pt u u').injective
  apply Subtype.ext
  rw [hlift]
  apply hC'.hom_ext
  · rw [← hι, hC'.lift_fst]
    exact congrArg (fun k ↦ (simplicialOvercategoryFiberHomEquiv r z s.pt k).val) hm
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end MappingSpaceFibers

/-! ### HTT Proposition 2.4.4.2 for a `p`-Cartesian edge -/

section CartesianCase

variable {C D : SSet.{u}} (p : C ⟶ D) (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
  (hx : (e ≫ p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x)
  (hy : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y)

/-- The edge `ē = p ∘ e` starts at `p(X)`, as maps from `Δ⁰`. -/
theorem cartesianFiberSequence_source_eq {p : C ⟶ D} {e : (Δ[1] : SSet.{u}) ⟶ C} {x : C _⦋0⦌}
    (hx : (e ≫ p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ e ≫ p = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) ≫ p := by
  rw [stdSimplex_δ_one_comp_eq_const (e ≫ p) hx, SSet.const_comp]

/-- The edge `ē = p ∘ e` starts at `p(X)`, as a constant map from `Δ⁰`. -/
theorem cartesianFiberSequence_source_eq' {p : C ⟶ D} {e : (Δ[1] : SSet.{u}) ⟶ C}
    {x : C _⦋0⦌}
    (hx : (e ≫ p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ e ≫ p = SSet.const (p.app (op ⦋0⦌) x) :=
  stdSimplex_δ_one_comp_eq_const (e ≫ p) hx

/-- The edge `e` ends at `Y`, as maps from `Δ⁰`. -/
theorem cartesianFiberSequence_target_eq {e : (Δ[1] : SSet.{u}) ⟶ C} {y : C _⦋0⦌}
    (hy : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const y :=
  stdSimplex_δ_zero_comp_eq_const e hy

/-- The edge `ē = p ∘ e` ends at `p(Y)`, as a constant map from `Δ⁰`. -/
theorem cartesianFiberSequence_target_eq' (p : C ⟶ D) {e : (Δ[1] : SSet.{u}) ⟶ C} {y : C _⦋0⦌}
    (hy : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ e ≫ p = SSet.const (p.app (op ⦋0⦌) y) := by
  rw [← Category.assoc, cartesianFiberSequence_target_eq hy, SSet.const_comp]

/-- The vertex `ē` of `Hom^R_D(p(X), p(Y))` classified by the edge `ē = p ∘ e`. -/
abbrev cartesianFiberSequenceBaseVertex :
    (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) _⦋0⦌ :=
  rightMappingSpaceEdgeVertex (e ≫ p) hx (congrArg (p.app (op ⦋0⦌)) hy)

/-- HTT's simplicial set `F` for the edge `e : X' ⟶ Y` and the vertex `X`: the fiber of
`C_{/e} ×_C {X} → D_{/ē} ×_D {p(X)}` over `σ = s₀(ē)`. -/
abbrev cartesianFiberSequenceTotal : SSet.{u} :=
  cartesianFiberSequenceSpace p e (SSet.const x) (cartesianFiberSequence_source_eq hx)

/-- HTT's `Hom^R_{C_{p(X)}}(X, X')` for `X' = e(0)`: the Book right mapping space of the
strict fiber `C_{p(X)} = C ×_D {p(X)}` of `p`, between the vertices `X` and `X'`. -/
abbrev cartesianFiberSequenceFiber : SSet.{u} :=
  rightMappingSpace (strictFiberVertex p x rfl)
    (strictFiberVertex p (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hx)

/-- On `C_{/e} ×_C {X}`, restriction to the target of `e` followed by the identification of
`C_{/Y} ×_C {X}` with `Hom^R_C(X, Y)` is restriction along `δ 0` directly to `Hom^R_C(X, Y)`. -/
private theorem restrictionFiberSquareTop_congr :
    restrictionFiberSquareTop (SSet.stdSimplex.δ (0 : Fin 2)) e (SSet.const x) ≫
        (simplicialOvercategoryFiberCongr (cartesianFiberSequence_target_eq hy) rfl).hom =
      simplicialOvercategoryFiberRestrict (SSet.stdSimplex.δ (0 : Fin 2)) (cartesianFiberSequence_target_eq hy)
        (SSet.const x) := by
  apply simplicialOvercategoryFiber_hom_ext
  rw [simplicialOvercategoryFiberHomEquiv_congr_hom,
    ← Category.id_comp (restrictionFiberSquareTop _ e _),
    ← Category.id_comp (simplicialOvercategoryFiberRestrict _ (cartesianFiberSequence_target_eq hy) _),
    simplicialOvercategoryFiberHomEquiv_restrict, simplicialOvercategoryFiberHomEquiv_restrict]

/-- The strict fiber `φ⁻¹(ē)` of `φ : Hom^R_C(X, Y) ⟶ Hom^R_D(p(X), p(Y))` is the strict
fiber of `C_{/Y} ×_C {X} → D_{/p(Y)} ×_D {p(X)}` over the restriction of `σ` to the target
of `ē`. -/
theorem isPullback_cartesianFiberSequence_base :
    IsPullback
      (pullback.fst (rightMappingSpaceMap p x y)
          (SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        (simplicialOvercategoryFiberCongr (cartesianFiberSequence_target_eq hy) rfl).inv)
      (pullback.snd _ _)
      (restrictionFiberSquareRight (SSet.stdSimplex.δ (0 : Fin 2)) p e (SSet.const x))
      (edgeDegenerateVertex (e ≫ p) (SSet.const x ≫ p) (cartesianFiberSequence_source_eq hx) ≫
        restrictionFiberSquareBottom (SSet.stdSimplex.δ (0 : Fin 2)) p e (SSet.const x)) := by
  have hR := simplicialOvercategoryFiberChange_congr_rightMappingSpaceMap p
    (r := SSet.stdSimplex.δ (0 : Fin 2) ≫ e) (r' := SSet.stdSimplex.δ (0 : Fin 2) ≫ e ≫ p)
    (by rw [Category.id_comp, Category.assoc]) (x := x) (cartesianFiberSequence_target_eq hy)
    (cartesianFiberSequence_target_eq' p hy)
  have hV : (edgeDegenerateVertex (e ≫ p) (SSet.const x ≫ p) (cartesianFiberSequence_source_eq hx) ≫
      restrictionFiberSquareBottom (SSet.stdSimplex.δ (0 : Fin 2)) p e (SSet.const x)) ≫
        (simplicialOvercategoryFiberCongr (cartesianFiberSequence_target_eq' p hy) (SSet.const_comp x p)).hom =
      SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom, simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex, ← Category.assoc,
      joinPointEdgeCollapse_target, ← rightMappingSpaceHomEquiv_val,
      rightMappingSpaceHomEquiv_const_edgeVertex]
  refine (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _)
    (simplicialOvercategoryFiberCongr (cartesianFiberSequence_target_eq hy) rfl).symm (Iso.refl _)
    (simplicialOvercategoryFiberCongr (cartesianFiberSequence_target_eq' p hy) (SSet.const_comp x p)).symm
    (by simp) (by simp) ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← reassoc_of% hR, Iso.hom_inv_id,
      Category.comp_id]
  · rw [Iso.symm_hom, Iso.refl_hom, Category.id_comp, ← hV, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- The map `F → φ⁻¹(ē)` of the analysis before HTT Proposition 2.4.4.2. It sends a
simplex of `F`, a join extension `Δⁿ ⋆ Δ¹ ⟶ C` of `e` over `σ`, to its restriction to
`Δⁿ ⋆ {1}` (`cartesianFiberSequenceFst_fst`). -/
def cartesianFiberSequenceFst :
    cartesianFiberSequenceTotal p e hx ⟶
      rightMappingSpaceMapFiber p x y (cartesianFiberSequenceBaseVertex p e hx hy) :=
  cartesianFiberSequenceRestriction p e (SSet.const x) (cartesianFiberSequence_source_eq hx)
      (SSet.stdSimplex.δ (0 : Fin 2)) ≫
    (isPullback_cartesianFiberSequence_base p e hx hy).isoPullback.inv

/-- The map `F → φ⁻¹(ē) ⊆ Hom^R_C(X, Y)` is restriction along the target `δ 0 : Δ⁰ ⟶ Δ¹`. -/
theorem cartesianFiberSequenceFst_fst :
    cartesianFiberSequenceFst p e hx hy ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫
        simplicialOvercategoryFiberRestrict (SSet.stdSimplex.δ (0 : Fin 2)) (cartesianFiberSequence_target_eq hy)
          (SSet.const x) := by
  have h : (isPullback_cartesianFiberSequence_base p e hx hy).isoPullback.inv ≫
      pullback.fst _ _ = pullback.fst _ _ ≫
        (simplicialOvercategoryFiberCongr (cartesianFiberSequence_target_eq hy) rfl).hom := by
    rw [← (isPullback_cartesianFiberSequence_base p e hx hy).isoPullback_inv_fst]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [cartesianFiberSequenceFst, Category.assoc, h, cartesianFiberSequenceRestriction_fst_assoc,
    restrictionFiberSquareTop_congr e hy]

/-- The map `F → φ⁻¹(ē)` preserves the point leg. -/
@[simp]
theorem cartesianFiberSequenceFst_snd :
    cartesianFiberSequenceFst p e hx hy ≫ pullback.snd _ _ = pullback.snd _ _ :=
  SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Let `i : C' ⟶ C` exhibit `C'` as the strict fiber of `p` over `c = p(X)`, and let
`u, u'` be vertices of `C'` over `X` and `X' = e(0)`. Then `Hom^R_{C'}(u, u')` is the strict
fiber of `C_{/X'} ×_C {X} → D_{/p(X')} ×_D {p(X)}` over the restriction of `σ` to the source
of `ē`, which is the degenerate edge at `p(X)`. -/
theorem isPullback_cartesianFiberSequence_fiberOf {C' : SSet.{u}} {i : C' ⟶ C}
    {c : (Δ[0] : SSet.{u}) ⟶ D} (hC' : IsPullback i (toPoint C') p c)
    (hc : SSet.stdSimplex.δ (1 : Fin 2) ≫ e ≫ p = c) (u u' : C' _⦋0⦌)
    (hu : SSet.const (i.app (op ⦋0⦌) u) = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (hu' : SSet.const (i.app (op ⦋0⦌) u') = SSet.stdSimplex.δ (1 : Fin 2) ≫ e) :
    IsPullback (rightMappingSpaceMap i u u' ≫ (simplicialOvercategoryFiberCongr hu' hu).hom)
      (toPoint _)
      (restrictionFiberSquareRight (SSet.stdSimplex.δ (1 : Fin 2)) p e (SSet.const x))
      (edgeDegenerateVertex (e ≫ p) (SSet.const x ≫ p) (cartesianFiberSequence_source_eq hx) ≫
        restrictionFiberSquareBottom (SSet.stdSimplex.δ (1 : Fin 2)) p e (SSet.const x)) := by
  refine isPullback_rightMappingSpaceMap_strictFiber p hC' _ _ ?_ u u' hu hu'
  rw [simplicialOvercategoryFiberHomEquiv_restrict,
    simplicialOvercategoryFiberHomEquiv_edgeDegenerateVertex, ← Category.assoc,
    joinPointEdgeCollapse_source, Category.assoc, hc]

/-- The map `F → Hom^R_{C'}(u, u')` for a presentation `i : C' ⟶ C` of the strict fiber of
`p` over `p(X)`. It sends a join extension `Δⁿ ⋆ Δ¹ ⟶ C` of `e` over `σ` to its restriction
to `Δⁿ ⋆ {0}`, which lies over the degenerate simplex at `p(X)` and hence in `C'`. -/
def cartesianFiberSequenceSndOf {C' : SSet.{u}} {i : C' ⟶ C} {c : (Δ[0] : SSet.{u}) ⟶ D}
    (hC' : IsPullback i (toPoint C') p c) (hc : SSet.stdSimplex.δ (1 : Fin 2) ≫ e ≫ p = c)
    (u u' : C' _⦋0⦌) (hu : SSet.const (i.app (op ⦋0⦌) u) = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (hu' : SSet.const (i.app (op ⦋0⦌) u') = SSet.stdSimplex.δ (1 : Fin 2) ≫ e) :
    cartesianFiberSequenceTotal p e hx ⟶ rightMappingSpace u u' :=
  cartesianFiberSequenceRestriction p e (SSet.const x) (cartesianFiberSequence_source_eq hx)
      (SSet.stdSimplex.δ (1 : Fin 2)) ≫
    (isPullback_cartesianFiberSequence_fiberOf p e hx hC' hc u u' hu hu').isoPullback.inv

/-- Followed by the inclusion `Hom^R_{C'}(u, u') ⟶ Hom^R_C(X, X') = C_{/X'} ×_C {X}`, the map
`F → Hom^R_{C'}(u, u')` is restriction along the source `δ 1 : Δ⁰ ⟶ Δ¹`. -/
theorem cartesianFiberSequenceSndOf_comp {C' : SSet.{u}} {i : C' ⟶ C}
    {c : (Δ[0] : SSet.{u}) ⟶ D} (hC' : IsPullback i (toPoint C') p c)
    (hc : SSet.stdSimplex.δ (1 : Fin 2) ≫ e ≫ p = c) (u u' : C' _⦋0⦌)
    (hu : SSet.const (i.app (op ⦋0⦌) u) = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (hu' : SSet.const (i.app (op ⦋0⦌) u') = SSet.stdSimplex.δ (1 : Fin 2) ≫ e) :
    cartesianFiberSequenceSndOf p e hx hC' hc u u' hu hu' ≫ rightMappingSpaceMap i u u' ≫
        (simplicialOvercategoryFiberCongr hu' hu).hom =
      pullback.fst _ _ ≫
        restrictionFiberSquareTop (SSet.stdSimplex.δ (1 : Fin 2)) e (SSet.const x) := by
  rw [cartesianFiberSequenceSndOf, Category.assoc,
    (isPullback_cartesianFiberSequence_fiberOf p e hx hC' hc u u' hu hu').isoPullback_inv_fst,
    cartesianFiberSequenceRestriction_fst]

/-- For an inner fibration `p`, the map `F → Hom^R_{C'}(u, u')` is a trivial Kan fibration:
it is a base change of the comparison `C_{/e} → C_{/X'} ×_{D_{/p(X')}} D_{/ē}` of
Proposition 2.1.2.5. No Cartesian hypothesis on `e` is needed. -/
theorem trivialKanFibrations_cartesianFiberSequenceSndOf [SSet.InnerFibration p]
    {C' : SSet.{u}} {i : C' ⟶ C} {c : (Δ[0] : SSet.{u}) ⟶ D}
    (hC' : IsPullback i (toPoint C') p c) (hc : SSet.stdSimplex.δ (1 : Fin 2) ≫ e ≫ p = c)
    (u u' : C' _⦋0⦌) (hu : SSet.const (i.app (op ⦋0⦌) u) = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (hu' : SSet.const (i.app (op ⦋0⦌) u') = SSet.stdSimplex.δ (1 : Fin 2) ≫ e) :
    trivialKanFibrations (cartesianFiberSequenceSndOf p e hx hC' hc u u' hu hu') :=
  trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_cartesianFiberSequenceRestriction _ _ _ _ _
      (trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne _
        isLeftAnodyne_stdSimplex_δ_one e p))
    (trivialKanFibrations.of_isIso _)

/-- The vertex `X` of `C` is the image of its lift to the strict fiber `C_{p(X)}`. -/
theorem const_strictFiberVertex_fst :
    SSet.const ((pullback.fst p (SSet.const (p.app (op ⦋0⦌) x))).app (op ⦋0⦌)
      (strictFiberVertex p x rfl)) = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C) := by
  rw [strictFiberVertex_fst]

/-- The source `X' = e(0)` of `e` is the image of its lift to the strict fiber `C_{p(X)}`. -/
theorem const_strictFiberVertex_source_fst :
    SSet.const ((pullback.fst p (SSet.const (p.app (op ⦋0⦌) x))).app (op ⦋0⦌)
      (strictFiberVertex p (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hx)) =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ e := by
  rw [strictFiberVertex_fst, stdSimplex_δ_one_comp_eq_const e rfl]

/-- The map `F → Hom^R_{C_{p(X)}}(X, X')` of the analysis before HTT Proposition 2.4.4.2,
for the strict fiber `C_{p(X)} = C ×_D {p(X)}` of `p`. -/
abbrev cartesianFiberSequenceSnd :
    cartesianFiberSequenceTotal p e hx ⟶ cartesianFiberSequenceFiber p e hx :=
  cartesianFiberSequenceSndOf p e hx (isPullback_strictFiber p _)
    (cartesianFiberSequence_source_eq' hx) _ _ (const_strictFiberVertex_fst p)
    (const_strictFiberVertex_source_fst p e hx)

/-- In the analysis before HTT Proposition 2.4.4.2, the map `F → φ⁻¹(ē)` is a trivial Kan
fibration when `e` is `p`-Cartesian: it is a base change of the comparison
`C_{/e} → C_{/Y} ×_{D_{/p(Y)}} D_{/ē}` of Definition 2.4.1.1. No hypothesis on `p` is
needed. -/
theorem trivialKanFibrations_cartesianFiberSequenceFst (he : IsCartesianEdge p e) :
    trivialKanFibrations (cartesianFiberSequenceFst p e hx hy) :=
  trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_cartesianFiberSequenceRestriction _ _ _ _ _ he)
    (trivialKanFibrations.of_isIso _)

/-- In the analysis before HTT Proposition 2.4.4.2, the map `F → Hom^R_{C_{p(X)}}(X, X')`
is a trivial Kan fibration for an inner fibration `p`. -/
theorem trivialKanFibrations_cartesianFiberSequenceSnd [SSet.InnerFibration p] :
    trivialKanFibrations (cartesianFiberSequenceSnd p e hx) :=
  trivialKanFibrations_cartesianFiberSequenceSndOf p e hx _ _ _ _ _ _

end CartesianCase

/-! ### Book right mapping spaces after base change along an edge -/

/-- The Book form of the shared base-change step `isPullback_rightMappingSpaceMap_of_edge`
of HTT Proposition 2.4.4.2. Let `P = X ×_Y Δ¹` be the pullback of `p` along an edge `g`, and
let `x, y` be vertices of `P` over `0` and `1` with images `x₀, y₀` in `X`. Then
`Hom^R_P(x, y)` is the strict fiber of `Hom^R_X(x₀, y₀) ⟶ Hom^R_Y(p(x₀), p(y₀))` over the
vertex classified by `g`. -/
theorem isPullback_rightMappingSpaceMap_of_edge {P X Y : SSet.{u}} {a : P ⟶ X}
    {b : P ⟶ (Δ[1] : SSet.{u})} {p : X ⟶ Y} {g : (Δ[1] : SSet.{u}) ⟶ Y}
    (h : IsPullback a b p g) (x y : P _⦋0⦌)
    (hx : b.app (op ⦋0⦌) x = SSet.stdSimplex.obj₀Equiv.symm 0)
    (hy : b.app (op ⦋0⦌) y = SSet.stdSimplex.obj₀Equiv.symm 1) {x₀ y₀ : X _⦋0⦌}
    (hx₀ : a.app (op ⦋0⦌) x = x₀) (hy₀ : a.app (op ⦋0⦌) y = y₀)
    (hgx : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x₀)
    (hgy : g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = p.app (op ⦋0⦌) y₀) :
    IsPullback (rightMappingSpaceMap a x y ≫ eqToHom (congrArg₂ (rightMappingSpace (C := X)) hx₀ hy₀))
      (toPoint _) (rightMappingSpaceMap p x₀ y₀)
      (SSet.const (rightMappingSpaceEdgeVertex g hgx hgy) : (Δ[0] : SSet.{u}) ⟶ _) := by
  subst hx₀ hy₀
  have hQ := LeanFormalizations.Quasicategories.isPullback_rightMappingSpaceMap_of_edge h x y hx hy
  refine hQ.of_iso (rightMappingSpaceIso x y).symm (rightMappingSpaceIso _ _).symm (Iso.refl _)
    (rightMappingSpaceIso _ _).symm ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, eqToHom_refl, Category.comp_id, Iso.eq_inv_comp,
      ← reassoc_of% (rightMappingSpaceIso_naturality a x y), Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp,
      ← reassoc_of% (rightMappingSpaceIso_naturality p _ _), Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, SSet.const_comp]
    rfl

/-- Every vertex of the Book right mapping space `Hom^R_{Δ¹}(0, 1)` is an isomorphism from
the point: that right mapping space is terminal. -/
theorem isIso_const_rightMappingSpace_stdSimplex_one {a b : (Δ[1] : SSet.{u}) _⦋0⦌}
    (ha : a = SSet.stdSimplex.obj₀Equiv.symm 0) (hb : b = SSet.stdSimplex.obj₀Equiv.symm 1)
    (v : (rightMappingSpace a b) _⦋0⦌) :
    IsIso (SSet.const v : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace a b) := by
  subst ha hb
  have hT : IsTerminal (rightMappingSpace (C := (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.obj₀Equiv.symm 0) (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
    (LeanFormalizations.Quasicategories.isTerminal_rightMappingSpace_stdSimplex
      (by decide : (0 : Fin 2) ≤ 1)).ofIso (rightMappingSpaceIso _ _).symm
  exact isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ hT _

/-! ### HTT Proposition 2.4.4.2 for a locally `p`-Cartesian edge -/

section LocallyCartesianCase

variable {C D : SSet.{u}} (p : C ⟶ D) (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
  (hx : (e ≫ p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x)
  (hy : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y)

private theorem const_yonedaEquiv {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.const (SSet.yonedaEquiv f) = f := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The lift of `e` to `C ×_D Δ¹` projects to `e`. -/
@[reassoc (attr := simp)]
theorem locallyCartesianEdgeLift_fst :
    locallyCartesianEdgeLift p e ≫ pullback.fst p (e ≫ p) = e :=
  pullback.lift_fst _ _ _

/-- The lift of `e` to `C ×_D Δ¹` projects to the identity of `Δ¹`. -/
@[reassoc (attr := simp)]
theorem locallyCartesianEdgeLift_snd :
    locallyCartesianEdgeLift p e ≫ pullback.snd p (e ≫ p) = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- The strict fiber `C_{p(X)} = C ×_D {p(X)}` of `p` included into `C ×_D Δ¹` over the
vertex `0`. It exhibits `C_{p(X)}` as the strict fiber of `p' : C ×_D Δ¹ ⟶ Δ¹` over `0`
(`isPullback_locallyCartesianFiberInclusion`). -/
def locallyCartesianFiberInclusion :
    pullback p (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D) ⟶ pullback p (e ≫ p) :=
  pullback.lift (pullback.fst _ _) (toPoint _ ≫ SSet.stdSimplex.δ (1 : Fin 2)) (by
    rw [pullback.condition, SSet.comp_const, Category.assoc, cartesianFiberSequence_source_eq' hx,
      SSet.comp_const])

/-- The strict fiber `C_{p(X)}` of `p` is the strict fiber of `p' : C ×_D Δ¹ ⟶ Δ¹` over
`0`, by pasting with the pullback square of `C ×_D Δ¹`. -/
theorem isPullback_locallyCartesianFiberInclusion :
    IsPullback (locallyCartesianFiberInclusion p e hx) (toPoint _) (pullback.snd p (e ≫ p))
      (SSet.stdSimplex.δ (1 : Fin 2)) := by
  have s : IsPullback (locallyCartesianFiberInclusion p e hx ≫ pullback.fst p (e ≫ p))
      (toPoint _) p (SSet.stdSimplex.δ (1 : Fin 2) ≫ e ≫ p) :=
    (isPullback_strictFiber p _).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [locallyCartesianFiberInclusion]) (by simp) (by simp)
      (by simp [cartesianFiberSequence_source_eq' hx])
  exact IsPullback.of_right s (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

/-- The vertex `X` of `C ×_D Δ¹`, lying over `0`. -/
abbrev locallyCartesianSourceVertex : (pullback p (e ≫ p)) _⦋0⦌ :=
  (locallyCartesianFiberInclusion p e hx).app (op ⦋0⦌) (strictFiberVertex p x rfl)

/-- The vertex `Y` of `C ×_D Δ¹`, the target of the lift of `e`, lying over `1`. -/
abbrev locallyCartesianTargetVertex : (pullback p (e ≫ p)) _⦋0⦌ :=
  (locallyCartesianEdgeLift p e).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1)

/-- The vertex `X` of `C ×_D Δ¹` lies over `0`. -/
theorem pullback_snd_app_locallyCartesianSourceVertex :
    (pullback.snd p (e ≫ p)).app (op ⦋0⦌) (locallyCartesianSourceVertex p e hx) =
      SSet.stdSimplex.obj₀Equiv.symm 0 := by
  rw [locallyCartesianSourceVertex, strictFiberVertex, ← SSet.yonedaEquiv_comp,
    ← SSet.yonedaEquiv_comp, Category.assoc, locallyCartesianFiberInclusion, pullback.lift_snd,
    ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ toPoint _) (𝟙 _),
    Category.id_comp, SSet.stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]

/-- The vertex `X` of `C ×_D Δ¹` projects to `X`. -/
theorem pullback_fst_app_locallyCartesianSourceVertex :
    (pullback.fst p (e ≫ p)).app (op ⦋0⦌) (locallyCartesianSourceVertex p e hx) = x := by
  rw [locallyCartesianSourceVertex, strictFiberVertex, ← SSet.yonedaEquiv_comp,
    ← SSet.yonedaEquiv_comp, Category.assoc, locallyCartesianFiberInclusion, pullback.lift_fst,
    pullback.lift_fst, SSet.yonedaEquiv_const]

/-- The vertex `Y` of `C ×_D Δ¹` lies over `1`. -/
theorem pullback_snd_app_locallyCartesianTargetVertex :
    (pullback.snd p (e ≫ p)).app (op ⦋0⦌) (locallyCartesianTargetVertex p e) =
      SSet.stdSimplex.obj₀Equiv.symm 1 := by
  change (locallyCartesianEdgeLift p e ≫ pullback.snd p (e ≫ p)).app (op ⦋0⦌) _ = _
  rw [locallyCartesianEdgeLift_snd]
  rfl

include hy in
/-- The vertex `Y` of `C ×_D Δ¹` projects to `Y`. -/
theorem pullback_fst_app_locallyCartesianTargetVertex :
    (pullback.fst p (e ≫ p)).app (op ⦋0⦌) (locallyCartesianTargetVertex p e) = y := by
  change (locallyCartesianEdgeLift p e ≫ pullback.fst p (e ≫ p)).app (op ⦋0⦌) _ = _
  rw [locallyCartesianEdgeLift_fst, hy]

/-- The lift of `e` starts at the vertex `X` of `C ×_D Δ¹` over `0`. -/
theorem locallyCartesian_source_hx :
    (locallyCartesianEdgeLift p e ≫ pullback.snd p (e ≫ p)).app (op ⦋0⦌)
        (SSet.stdSimplex.obj₀Equiv.symm 0) =
      (pullback.snd p (e ≫ p)).app (op ⦋0⦌) (locallyCartesianSourceVertex p e hx) := by
  rw [pullback_snd_app_locallyCartesianSourceVertex, locallyCartesianEdgeLift_snd]
  rfl

/-- The vertex `X' = e(0)` of `C_{p(X)}` maps to the source of the lift of `e`. -/
theorem const_locallyCartesianFiberInclusion_source :
    SSet.const ((locallyCartesianFiberInclusion p e hx).app (op ⦋0⦌)
        (strictFiberVertex p (e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hx)) =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ locallyCartesianEdgeLift p e := by
  rw [strictFiberVertex, ← SSet.yonedaEquiv_comp, const_yonedaEquiv]
  apply pullback.hom_ext
  · rw [Category.assoc, locallyCartesianFiberInclusion, pullback.lift_fst, pullback.lift_fst,
      Category.assoc, locallyCartesianEdgeLift_fst, stdSimplex_δ_one_comp_eq_const e rfl]
  · rw [Category.assoc, locallyCartesianFiberInclusion, pullback.lift_snd, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ toPoint _) (𝟙 _), Category.id_comp,
      Category.assoc, locallyCartesianEdgeLift_snd, Category.comp_id]

/-- HTT's simplicial set `F` after the reduction in the proof of Proposition 2.4.4.2: the
space `F` for the base change `p' : C ×_D Δ¹ ⟶ Δ¹` of `p` along `ē`, the lift of `e` to an
edge of `C ×_D Δ¹`, and the vertex `X` of `C ×_D Δ¹` over `0`. -/
abbrev locallyCartesianFiberSequenceTotal : SSet.{u} :=
  cartesianFiberSequenceTotal (pullback.snd p (e ≫ p)) (locallyCartesianEdgeLift p e)
    (locallyCartesian_source_hx p e hx)

/-- The base-change step of the proof of HTT Proposition 2.4.4.2: `Hom^R_{C ×_D Δ¹}(X, Y)` is
the strict fiber `φ⁻¹(ē)` of `φ : Hom^R_C(X, Y) ⟶ Hom^R_D(p(X), p(Y))`. -/
theorem isPullback_locallyCartesianFiberSequence_base :
    IsPullback
      (rightMappingSpaceMap (pullback.fst p (e ≫ p)) (locallyCartesianSourceVertex p e hx)
          (locallyCartesianTargetVertex p e) ≫
        eqToHom (congrArg₂ (rightMappingSpace (C := C))
          (pullback_fst_app_locallyCartesianSourceVertex p e hx)
          (pullback_fst_app_locallyCartesianTargetVertex p e hy)))
      (toPoint _) (rightMappingSpaceMap p x y)
      (SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) : (Δ[0] : SSet.{u}) ⟶ _) :=
  isPullback_rightMappingSpaceMap_of_edge (IsPullback.of_hasPullback p (e ≫ p)) _ _
    (pullback_snd_app_locallyCartesianSourceVertex p e hx)
    (pullback_snd_app_locallyCartesianTargetVertex p e)
    (pullback_fst_app_locallyCartesianSourceVertex p e hx)
    (pullback_fst_app_locallyCartesianTargetVertex p e hy) _ _

/-- The map `F → φ⁻¹(ē)` after the reduction to the base change `p'`: the map
`cartesianFiberSequenceFst` for `p'`, followed by the identification of its target
`Hom^R_{Δ¹}(0, 1)`-fiber with `Hom^R_{C ×_D Δ¹}(X, Y)` and then with `φ⁻¹(ē)`. -/
def locallyCartesianFiberSequenceFst :
    locallyCartesianFiberSequenceTotal p e hx ⟶
      rightMappingSpaceMapFiber p x y (cartesianFiberSequenceBaseVertex p e hx hy) :=
  cartesianFiberSequenceFst (pullback.snd p (e ≫ p)) (locallyCartesianEdgeLift p e)
      (locallyCartesian_source_hx p e hx) rfl ≫
    pullback.fst _ _ ≫ (isPullback_locallyCartesianFiberSequence_base p e hx hy).isoPullback.hom

/-- The map `F → φ⁻¹(ē) ⊆ Hom^R_C(X, Y)` after the reduction is restriction along the target
`δ 0 : Δ⁰ ⟶ Δ¹`, followed by projection from `C ×_D Δ¹` to `C`. -/
theorem locallyCartesianFiberSequenceFst_fst :
    locallyCartesianFiberSequenceFst p e hx hy ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialOvercategoryFiberRestrict (SSet.stdSimplex.δ (0 : Fin 2))
          (cartesianFiberSequence_target_eq (y := locallyCartesianTargetVertex p e) rfl)
          (SSet.const (locallyCartesianSourceVertex p e hx)) ≫
        rightMappingSpaceMap (pullback.fst p (e ≫ p)) _ _ ≫
          eqToHom (congrArg₂ (rightMappingSpace (C := C))
            (pullback_fst_app_locallyCartesianSourceVertex p e hx)
            (pullback_fst_app_locallyCartesianTargetVertex p e hy)) := by
  rw [locallyCartesianFiberSequenceFst, Category.assoc, Category.assoc,
    IsPullback.isoPullback_hom_fst, ← Category.assoc, cartesianFiberSequenceFst_fst,
    Category.assoc]

/-- The map `F → Hom^R_{C_{p(X)}}(X, X')` after the reduction: the map
`cartesianFiberSequenceSndOf` for `p'`, with the strict fiber `C_{p(X)}` of `p` presented as
the strict fiber of `p'` over `0`. Its target is the same right mapping space of `C_{p(X)}`
as in the Cartesian case. -/
abbrev locallyCartesianFiberSequenceSnd :
    locallyCartesianFiberSequenceTotal p e hx ⟶ cartesianFiberSequenceFiber p e hx :=
  cartesianFiberSequenceSndOf (pullback.snd p (e ≫ p)) (locallyCartesianEdgeLift p e)
    (locallyCartesian_source_hx p e hx) (isPullback_locallyCartesianFiberInclusion p e hx)
    (by rw [locallyCartesianEdgeLift_snd, Category.comp_id]) _ _ rfl
    (const_locallyCartesianFiberInclusion_source p e hx)

/-- HTT Proposition 2.4.4.2, first map: for a locally Cartesian edge `e`, the map
`F → φ⁻¹(ē)` is a trivial Kan fibration. Only the Cartesian property of the lift of `e` for
`p'` is used. -/
theorem trivialKanFibrations_locallyCartesianFiberSequenceFst
    (he : IsLocallyCartesianEdge p e) :
    trivialKanFibrations (locallyCartesianFiberSequenceFst p e hx hy) := by
  have : IsIso (SSet.const (cartesianFiberSequenceBaseVertex (pullback.snd p (e ≫ p))
      (locallyCartesianEdgeLift p e) (locallyCartesian_source_hx p e hx)
      (rfl : _ = locallyCartesianTargetVertex p e)) : (Δ[0] : SSet.{u}) ⟶ _) :=
    isIso_const_rightMappingSpace_stdSimplex_one
      (pullback_snd_app_locallyCartesianSourceVertex p e hx)
      (pullback_snd_app_locallyCartesianTargetVertex p e) _
  have : IsIso (pullback.fst (rightMappingSpaceMap (pullback.snd p (e ≫ p))
      (locallyCartesianSourceVertex p e hx) (locallyCartesianTargetVertex p e))
      (SSet.const (cartesianFiberSequenceBaseVertex (pullback.snd p (e ≫ p))
        (locallyCartesianEdgeLift p e) (locallyCartesian_source_hx p e hx)
        (rfl : _ = locallyCartesianTargetVertex p e)) : (Δ[0] : SSet.{u}) ⟶ _)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_cartesianFiberSequenceFst _ _ _ _ he) (trivialKanFibrations.of_isIso _)

/-- HTT Proposition 2.4.4.2, second map: for an inner fibration `p`, the map
`F → Hom^R_{C_{p(X)}}(X, X')` after the reduction is a trivial Kan fibration. -/
theorem trivialKanFibrations_locallyCartesianFiberSequenceSnd [SSet.InnerFibration p] :
    trivialKanFibrations (locallyCartesianFiberSequenceSnd p e hx) :=
  trivialKanFibrations_cartesianFiberSequenceSndOf _ _ _ _ _ _ _ _ _

end LocallyCartesianCase

/-! ### Spans of trivial Kan fibrations and homotopy fibers -/

section Spans

/-- A trivial Kan fibration is a Kan fibration. -/
theorem fibration_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : Fibration f :=
  (SSet.modelCategoryQuillen.fibration_iff f).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (by
      rw [SSet.rlp_monomorphisms]
      exact hf))

/-- A trivial Kan fibration has a section. -/
theorem exists_section_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : ∃ s : Y ⟶ X, s ≫ f = 𝟙 Y := by
  have hf' : (monomorphisms SSet.{u}).rlp f := by
    rw [SSet.rlp_monomorphisms]
    exact hf
  let A : Y.Subcomplex := ⊥
  have sq : CommSq (SSet.Subcomplex.isInitialBot.to X) A.ι f (𝟙 Y) := ⟨Subsingleton.elim _ _⟩
  have := hf' A.ι (monomorphisms.infer_property A.ι)
  exact ⟨sq.lift, sq.fac_right⟩

/-- Let `A ← F → B` be a span of trivial Kan fibrations `a` and `b` with `A` and `B` Kan
complexes. If `t : A ⟶ F` is a right homotopy inverse of `a`, for instance a section, then
`t ≫ b : A ⟶ B` is a simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_comp_of_trivialKanFibrations {F A B : SSet.{u}}
    [A.KanComplex] [B.KanComplex] {a : F ⟶ A} {b : F ⟶ B} (ha : trivialKanFibrations a)
    (hb : trivialKanFibrations b) {t : A ⟶ F} (ht : Nonempty (SSet.Homotopy (t ≫ a) (𝟙 A))) :
    HasSimplicialHomotopyInverse (t ≫ b) := by
  have : Fibration a := fibration_of_trivialKanFibrations ha
  have : F.KanComplex := isFibrant_of_fibration a
  let F' : KanHomotopyCategory.{u} := ⟨F, inferInstance⟩
  let A' : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let B' : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  have hA : IsIso (KanHomotopyCategory.classOf (X := F') (Y := A') a) := by
    rw [KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse]
    apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact ha
  have hB : IsIso (KanHomotopyCategory.classOf (X := F') (Y := B') b) := by
    rw [KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse]
    apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact hb
  have hT : KanHomotopyCategory.classOf (X := A') (Y := F') t =
      inv (KanHomotopyCategory.classOf (X := F') (Y := A') a) := by
    apply IsIso.eq_inv_of_inv_hom_id
    rw [← KanHomotopyCategory.classOf_comp, ← KanHomotopyCategory.classOf_id,
      KanHomotopyCategory.classOf_eq_iff_homotopy]
    exact ht
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A') (Y := B'),
    KanHomotopyCategory.classOf_comp (Y := F'), hT]
  infer_instance

/-- Let `f : A ⟶ S` be a Kan fibration of Kan complexes and `v` a vertex of `S`, and let
`f⁻¹(v) ← F → H` be a span of trivial Kan fibrations `a` and `b` with `H` a Kan complex.
For a section `s` of `b`, the map `H ⟶ A` through `s`, `a` and the inclusion of the fiber
exhibits `H` as the homotopy fiber of `f` over `v`: the square with the point is homotopy
Cartesian. -/
theorem isHomotopyCartesian_of_trivialKanFibrations_span {F A S H : SSet.{u}} [A.KanComplex]
    [S.KanComplex] [H.KanComplex] (f : A ⟶ S) [Fibration f] (v : (Δ[0] : SSet.{u}) ⟶ S)
    {a : F ⟶ pullback f v} {b : F ⟶ H} (ha : trivialKanFibrations a)
    (hb : trivialKanFibrations b) (s : H ⟶ F) (hs : s ≫ b = 𝟙 H) :
    IsHomotopyCartesian (s ≫ a ≫ pullback.fst f v) (toPoint H) f v := by
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : Fibration (pullback.snd f v) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd f v
  have : (pullback f v).KanComplex := isFibrant_of_fibration (pullback.snd f v)
  have sq : CommSq (s ≫ a ≫ pullback.fst f v) (toPoint H) f v := ⟨by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
      ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext ((s ≫ a) ≫ _) (toPoint H)]⟩
  rw [isHomotopyCartesian_iff_of_fibration sq,
    show pullback.lift (s ≫ a ≫ pullback.fst f v) (toPoint H) sq.w = s ≫ a from
      pullback.hom_ext (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)]
  refine hasSimplicialHomotopyInverse_comp_of_trivialKanFibrations hb ha ?_
  rw [hs]
  exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

end Spans

/-! ### HTT Proposition 2.4.4.2 -/

section FiberSequence

variable {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) [SSet.InnerFibration p]
  (e : (Δ[1] : SSet.{u}) ⟶ C) {x y : C _⦋0⦌}
  (hx : (e ≫ p).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = p.app (op ⦋0⦌) x)
  (hy : e.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = y)

/-- The strict fiber of the Kan fibration `φ : Hom^R_C(X, Y) ⟶ Hom^R_D(p(X), p(Y))` over any
vertex is a Kan complex (Lemma 2.4.4.1). -/
theorem kanComplex_rightMappingSpaceMapFiber (x y : C _⦋0⦌)
    (v : (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)) _⦋0⦌) :
    (rightMappingSpaceMapFiber p x y v).KanComplex := by
  have := fibration_rightMappingSpaceMap p x y
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : Fibration (pullback.snd (rightMappingSpaceMap p x y)
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)) :=
    LeanFormalizations.Quasicategories.kanFibration_pullback_snd _ _
  exact isFibrant_of_fibration (pullback.snd _ _)

omit [D.Quasicategory] in
include hx in
/-- `Hom^R_{C_{p(X)}}(X, X')` is a Kan complex: the strict fiber `C_{p(X)}` is a
quasicategory (HTT Proposition 1.2.2.3). -/
theorem kanComplex_cartesianFiberSequenceFiber :
    (cartesianFiberSequenceFiber p e hx).KanComplex := by
  have : (Δ[0] : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have : (pullback p (SSet.const (p.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  exact rightMappingSpace_kanComplex _ _

/-- HTT Proposition 2.4.4.2 in the form of the analysis before it. Let `p : C ⟶ D` be an
inner fibration of quasicategories, `X, Y` vertices of `C`, and `e : X' ⟶ Y` a locally
`p`-Cartesian edge with `p(X') = p(X)`, lifting `ē = p ∘ e : p(X) ⟶ p(Y)`. Then there is a
Kan complex `F` with trivial Kan fibrations `F ⟶ φ⁻¹(ē)` and
`F ⟶ Hom^R_{C_{p(X)}}(X, X')`, where `φ⁻¹(ē)` is the strict fiber over `ē` of the Kan
fibration `φ : Hom^R_C(X, Y) ⟶ Hom^R_D(p(X), p(Y))` of Lemma 2.4.4.1. The witnesses are the
explicit restriction maps `locallyCartesianFiberSequenceFst` and
`locallyCartesianFiberSequenceSnd` out of HTT's `F` for the base change of `p` along `ē`. -/
theorem exists_trivialKanFibrations_of_isLocallyPCartesianEdge
    (he : IsLocallyPCartesianEdge p e) :
    ∃ (F : SSet.{u}) (_ : F.KanComplex)
      (a : F ⟶ rightMappingSpaceMapFiber p x y (cartesianFiberSequenceBaseVertex p e hx hy))
      (b : F ⟶ cartesianFiberSequenceFiber p e hx),
      trivialKanFibrations a ∧ trivialKanFibrations b := by
  have := kanComplex_rightMappingSpaceMapFiber p x y (cartesianFiberSequenceBaseVertex p e hx hy)
  have ha := trivialKanFibrations_locallyCartesianFiberSequenceFst p e hx hy he
  have : Fibration (locallyCartesianFiberSequenceFst p e hx hy) :=
    fibration_of_trivialKanFibrations ha
  exact ⟨_, isFibrant_of_fibration (locallyCartesianFiberSequenceFst p e hx hy), _, _, ha,
    trivialKanFibrations_locallyCartesianFiberSequenceSnd p e hx⟩

/-- HTT Proposition 2.4.4.2 as a simplicial homotopy equivalence: for a locally
`p`-Cartesian edge `e : X' ⟶ Y` over `ē : p(X) ⟶ p(Y)`, the strict fiber `φ⁻¹(ē)` of
`Hom^R_C(X, Y) ⟶ Hom^R_D(p(X), p(Y))` is homotopy equivalent to `Hom^R_{C_{p(X)}}(X, X')`. -/
theorem exists_hasSimplicialHomotopyInverse_of_isLocallyPCartesianEdge
    (he : IsLocallyPCartesianEdge p e) :
    ∃ g : rightMappingSpaceMapFiber p x y (cartesianFiberSequenceBaseVertex p e hx hy) ⟶
      cartesianFiberSequenceFiber p e hx, HasSimplicialHomotopyInverse g := by
  have := kanComplex_rightMappingSpaceMapFiber p x y (cartesianFiberSequenceBaseVertex p e hx hy)
  have := kanComplex_cartesianFiberSequenceFiber p e hx
  have ha := trivialKanFibrations_locallyCartesianFiberSequenceFst p e hx hy he
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations ha
  refine ⟨t ≫ locallyCartesianFiberSequenceSnd p e hx,
    hasSimplicialHomotopyInverse_comp_of_trivialKanFibrations ha
      (trivialKanFibrations_locallyCartesianFiberSequenceSnd p e hx) ?_⟩
  rw [ht]
  exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

/-- **HTT Proposition 2.4.4.2.** Let `p : C ⟶ D` be an inner fibration of quasicategories,
`X, Y` vertices of `C`, and `e : X' ⟶ Y` a locally `p`-Cartesian edge with `p(X') = p(X)`,
lifting `ē = p ∘ e : p(X) ⟶ p(Y)`. Then
`Hom^R_{C_{p(X)}}(X, X') ⟶ Hom^R_C(X, Y) ⟶ Hom^R_D(p(X), p(Y))` is a fiber sequence over the
vertex classified by `ē`: the square with the point is homotopy Cartesian in the Kan–Quillen
sense (HTT Remark A.2.4.5). The first map is composition with `e`, made explicit through a
section `s` of the trivial Kan fibration `F ⟶ Hom^R_{C_{p(X)}}(X, X')`: a map `X ⟶ X'` in
the fiber is sent to the restriction to the target of a chosen 2-simplex composing it with
`e`. Mapping spaces are modelled by the Book right mapping spaces, as in the source proof. -/
theorem isHomotopyCartesian_locallyCartesianFiberSequence (he : IsLocallyPCartesianEdge p e)
    (s : cartesianFiberSequenceFiber p e hx ⟶ locallyCartesianFiberSequenceTotal p e hx)
    (hs : s ≫ locallyCartesianFiberSequenceSnd p e hx = 𝟙 _) :
    IsHomotopyCartesian (s ≫ locallyCartesianFiberSequenceFst p e hx hy ≫ pullback.fst _ _)
      (toPoint _) (rightMappingSpaceMap p x y)
      (SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) : (Δ[0] : SSet.{u}) ⟶ _) := by
  have : C.Quasicategory := SSet.quasicategory_of_innerFibration p
  have := rightMappingSpace_kanComplex (C := C) x y
  have := rightMappingSpace_kanComplex (C := D) (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  have := kanComplex_cartesianFiberSequenceFiber p e hx
  have := fibration_rightMappingSpaceMap p x y
  exact isHomotopyCartesian_of_trivialKanFibrations_span _ _
    (trivialKanFibrations_locallyCartesianFiberSequenceFst p e hx hy he)
    (trivialKanFibrations_locallyCartesianFiberSequenceSnd p e hx) s hs

/-- **HTT Proposition 2.4.4.2**, existence form: there is a map
`Hom^R_{C_{p(X)}}(X, X') ⟶ Hom^R_C(X, Y)` exhibiting `Hom^R_{C_{p(X)}}(X, X')` as the
homotopy fiber of `Hom^R_C(X, Y) ⟶ Hom^R_D(p(X), p(Y))` over `ē`. -/
theorem exists_isHomotopyCartesian_of_isLocallyPCartesianEdge
    (he : IsLocallyPCartesianEdge p e) :
    ∃ ι : cartesianFiberSequenceFiber p e hx ⟶ rightMappingSpace x y,
      IsHomotopyCartesian ι (toPoint _) (rightMappingSpaceMap p x y)
        (SSet.const (cartesianFiberSequenceBaseVertex p e hx hy) : (Δ[0] : SSet.{u}) ⟶ _) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_locallyCartesianFiberSequenceSnd p e hx)
  exact ⟨_, isHomotopyCartesian_locallyCartesianFiberSequence p e hx hy he s hs⟩

end FiberSequence

end

end HigherToposTheory
