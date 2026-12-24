module

public import HigherToposTheory.Chapter6.ConnectivityBaseChange
public import HigherToposTheory.Chapter7.InfinityToposConnectivity
public import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.HomotopyDimension
import HigherToposTheory.Chapter7.HypercompleteSheaves

/-!
# Formal properties of connective morphisms

This module proves
[HTT Proposition 6.5.1.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680) except part (4),
for the predicate `IsNConnective` of HTT Definition 6.5.1.10. The degree `n` is an element of
`WithBot (WithTop ℕ)`, so that `-1` and `∞` are included.

## Main results

In every simplicial set or quasicategory:

- Part (1): `IsNConnective.mono`. That a morphism is `∞`-connective if and only if it is
  `n`-connective for all natural numbers `n` is `isNConnective_top_iff`.
- Part (2): `isNConnective_of_isIso`.
- Part (3): `isNConnective_iff_of_homMk_eq`.

In every quasicategory with the exactness properties `ConnectivityAmbient`, and so in every
`∞`-topos by `IsInfinityTopos.connectivityAmbient`:

- Part (5): `ConnectivityAmbient.isNConnective_iff_comp` for commutative triangles in the homotopy
  category, and `ConnectivityAmbient.isNConnective_iff_of_compStruct` for `2`-simplices. The proof
  gives two more precise cancellations, `ConnectivityAmbient.isNConnective_succ_of_comp` and
  `ConnectivityAmbient.isNConnective_of_comp_of_succ`. In degree `∞` the second one is
  `ConnectivityAmbient.isNConnective_top_of_comp`.
- Part (6): `ConnectivityAmbient.isNConnective_of_isPullbackSquare` for arbitrary pullback squares,
  and `ConnectivityAmbient.isNConnective_iff_of_isPullbackSquare` for base change along an effective
  epimorphism.
- [HTT Proposition 6.5.1.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=683):
  `ConnectivityAmbient.isNConnective_iff_of_section` and
  `IsInfinityTopos.isNConnective_iff_of_section`. If `s` is a section of `p`, then `p` is
  `(m + 1)`-connective if and only if `s` is `m`-connective, for every degree `m` including `-1` and
  `∞`. The cases are `ConnectivityAmbient.isNConnective_zero_of_section`,
  `ConnectivityAmbient.isNConnective_succ_iff_of_section` and
  `ConnectivityAmbient.isNConnective_top_iff_of_section`. The finite degrees are a step of the proof
  of part (5) below, and the degree `∞` follows from them by part (1).

  HTT deduces this from Corollary 6.2.3.12, the long exact sequence (Remark 6.5.1.5),
  Lemma 6.2.3.16 and Propositions 6.5.1.19 and 7.2.1.14. Here the long exact sequence,
  Lemma 6.2.3.16 and Proposition 7.2.1.14 are not used. In degree `0`, `p` is an effective
  epimorphism because the identity `p ∘ s` is, by the cancellation part of Corollary 6.2.3.12
  (`ConnectivityAmbient.isEffectiveEpimorphism_of_comp`). In higher degrees, `s` is a base change
  of the diagonal of `p`, and the diagonal criterion for connectivity
  (`ConnectivityAmbient.isNConnective_succ_iff`) together with part (6) gives the result. The
  diagonal criterion uses the effective epimorphism case of Proposition 6.5.1.19,
  `isEffectiveEpimorphism_iff_map_sliceProjection`, through
  `IsEffectiveEpimorphism.isIso_of_isTruncatedMorphism`.

## The proof of part (5)

HTT uses the long exact sequence of homotopy groups (Remark 6.5.1.5) and the fact that pullback
along an effective epimorphism is conservative (Lemma 6.2.3.16). Here neither is used. Let `f`, `g`
and `h = g ∘ f` be as in part (5).

* In degree `0` all assertions hold for epimorphisms in any category, because effective epimorphisms
  are detected by injectivity on homotopy classes of maps to `0`-truncated objects.
* A morphism `p : w ⟶ y` is `(k + 1)`-connective if and only if it is an effective epimorphism and
  its diagonal is `k`-connective. If `s` is a section of `p`, then `s` is a base change of the
  diagonal, along the map `b : y ×_w (w ×_y w) ⟶ w ×_y w` which is a base change of `s`. So
  `s` is `k`-connective if and only if the diagonal is, by part (6).
* Factor `f` as `x ⟶ x ×_z y ⟶ y`. The first map `s` is a section of the base change of `g` along
  `h`, and the second map is the base change of `h` along `g`. By the previous step and part (6),
  compositions in degree `k` give cancellations in degree `k + 1`. These, applied to the triangle of
  `s`, give compositions in degree `k + 1`.

The printed proof of part (5) concludes from the long exact sequence that `f^* π_i(g)` is trivial
for `i ≤ n`. This should be `i < n`: for `f` an identity, the hypothesis is that `g = h` is
`n`-connective, and `π_n(g)` is arbitrary. The statement is not affected.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-! ### Monotonicity, equivalences and homotopies -/

/-- **HTT Proposition 6.5.1.16(1), first assertion.** An `n`-connective morphism is `m`-connective
for all `m ≤ n`. -/
theorem IsNConnective.mono {x y : C _⦋0⦌} {f : Edge x y} {m n : WithBot (WithTop ℕ)}
    (hf : IsNConnective n f) (hmn : m ≤ n) : IsNConnective m f := by
  cases m with
  | bot => exact isNConnective_bot f
  | coe m =>
    cases n with
    | bot => exact absurd hmn (WithBot.not_coe_le_bot m)
    | coe n =>
      rw [isNConnective_coe_iff] at hf ⊢
      exact ⟨hf.1, fun k hk ↦ hf.2 k (hk.trans_le (WithBot.coe_le_coe.1 hmn))⟩

private theorem const_app_vertex {X : SSet.{u}} (t : C _⦋0⦌) (z : X _⦋0⦌) :
    (SSet.const t : X ⟶ C).app (op ⦋0⦌) z = t := by
  apply SSet.yonedaEquiv.symm.injective
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, SSet.comp_const]

/-- The homotopy groups of a final object are trivial. -/
theorem hasTrivialHomotopyGroup_of_isFinal [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t)
    (n : ℕ) : HasTrivialHomotopyGroup t n := by
  let := quasicategory_simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  have hid : SSet.yonedaEquiv.symm (Edge.id t).edge = SSet.const t := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) t,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2
      (isFinal_overcategoryVertex_id t))).isTerminal_homotopyCategory
  refine hasTrivialHomotopyGroup_of_forall_exists_comp_eq (q := SSet.const t) (ev := Edge.id t)
    (SSet.comp_const _ _) (isLimitDiagram_of_forall_isFinal _ fun z ↦
      (const_app_vertex t z).symm ▸ ht)
    (hid.trans (SSet.comp_const _ _).symm) fun z _ ψ ↦ ⟨ψ, fun u ↦ ?_⟩
  rw [hterm.hom_ext u (𝟙 _), Category.id_comp]

/-- **HTT Proposition 6.5.1.16(2).** An equivalence is `n`-connective for every `n`, including
`n = ∞`. This holds in every quasicategory. -/
theorem isNConnective_of_isIso [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (hf : IsIso (homMk f)) (n : WithBot (WithTop ℕ)) : IsNConnective n f := by
  refine IsNConnective.mono (n := ((⊤ : WithTop ℕ) : WithBot (WithTop ℕ))) ?_ le_top
  let := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  refine (isNConnective_coe_iff f ⊤).2 ⟨isEffectiveEpimorphism_of_isIso f hf, fun k _ ↦
    hasTrivialHomotopyGroup_of_isFinal ((isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) f).1
        ((isTruncatedMorphism_neg_two_iff_isIso f).2 hf))) k⟩

/-- **HTT Proposition 6.5.1.16(3).** Homotopic morphisms are `n`-connective together. For morphisms
that are equivalent in `Fun(Δ¹, C)` see `isNConnective_iff_of_areHomotopic`. -/
theorem isNConnective_iff_of_homMk_eq [C.Quasicategory] {x y : C _⦋0⦌} {f g : Edge x y}
    (h : homMk f = homMk g) (n : WithBot (WithTop ℕ)) : IsNConnective n f ↔ IsNConnective n g :=
  isNConnective_iff_of_commSq (Iso.refl _) (Iso.refl _) (by simpa using h) n

namespace ConnectivityAmbient

/-! ### Effective epimorphisms -/

/-- Effective epimorphisms are the epimorphisms for discrete targets. -/
theorem isEffectiveEpimorphism_iff_injective (hC : ConnectivityAmbient C) {x y : C _⦋0⦌}
    (f : Edge x y) : IsEffectiveEpimorphism f ↔
      ∀ T : C _⦋0⦌, IsTruncatedObject 0 T → Function.Injective
        fun φ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk T ↦ homMk f ≫ φ :=
  have := hC.quasicategory
  ⟨fun hf _ hT ↦ hf.injective_homMk_comp hT, hC.isEffectiveEpimorphism_of_injective f⟩

variable {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- **HTT Corollary 6.2.3.12**, composition. -/
theorem isEffectiveEpimorphism_comp (hC : ConnectivityAmbient C)
    (hfg : homMk f ≫ homMk g = homMk h) (hf : IsEffectiveEpimorphism f)
    (hg : IsEffectiveEpimorphism g) : IsEffectiveEpimorphism h := by
  rw [hC.isEffectiveEpimorphism_iff_injective] at hf hg ⊢
  intro T hT φ ψ hφ
  refine hg T hT (hf T hT ?_)
  simpa only [← Category.assoc, hfg] using hφ

/-- **HTT Corollary 6.2.3.12**, cancellation: the second factor of an effective epimorphism is an
effective epimorphism. Nothing is assumed about the first factor. -/
theorem isEffectiveEpimorphism_of_comp (hC : ConnectivityAmbient C)
    (hfg : homMk f ≫ homMk g = homMk h) (hh : IsEffectiveEpimorphism h) :
    IsEffectiveEpimorphism g := by
  rw [hC.isEffectiveEpimorphism_iff_injective] at hh ⊢
  intro T hT φ ψ hφ
  refine hh T hT ?_
  dsimp only at hφ ⊢
  rw [← hfg, Category.assoc, Category.assoc, hφ]

/-- In a commutative square, if the first path consists of effective epimorphisms, then the last
morphism of the other path is an effective epimorphism. -/
theorem isEffectiveEpimorphism_of_square (hC : ConnectivityAmbient C) {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : homMk xa ≫ homMk ac = homMk xb ≫ homMk bc) (hxa : IsEffectiveEpimorphism xa)
    (hac : IsEffectiveEpimorphism ac) : IsEffectiveEpimorphism bc := by
  have := hC.quasicategory
  obtain ⟨m, hm⟩ := exists_edge_of_homotopyCategory_hom (homMk xa ≫ homMk ac)
  exact hC.isEffectiveEpimorphism_of_comp (h.symm.trans hm.symm)
    (hC.isEffectiveEpimorphism_comp hm.symm hxa hac)

/-! ### Base change and descent -/

section Descent

variable {t z : C _⦋0⦌} {e : Edge t z}

/-- An object of the slice over `z` is `n`-connective as soon as its pullback along an effective
epimorphism is. The homotopy groups are tested by the constant spheres, which pullback functors
preserve. -/
private theorem isNConnective_of_functor (hC : ConnectivityAmbient C)
    (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
    (he : IsEffectiveEpimorphism e)
    (v : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    {n : WithBot (WithTop ℕ)}
    (hv : IsNConnective n (overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) v))) :
    IsNConnective n (overVertexEdgeStruct z v) := by
  let := hC.quasicategory
  -- The projections of the pullbacks are effective epimorphisms.
  have hproj (w : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
      IsEffectiveEpimorphism (P.edge w) := by
    refine IsEffectiveEpimorphism.baseChange_of_isPullbackSquare hC.hasUniversalColimitsOfShape
      hC.exists_isInfinityColimit ((isPullbackSquare_swap _).2 (P.isPullbackSquare_objectSquare w))
        ?_ ?_ he
    · refine Eq.trans ?_ (P.objectSquare_one w)
      rw [← Category.assoc]
      rfl
    · refine Eq.trans ?_ (P.objectSquare_zero w)
      rw [← Category.assoc]
      rfl
  cases n with
  | bot => exact isNConnective_bot _
  | coe n =>
    rw [isNConnective_coe_iff] at hv ⊢
    refine ⟨?_, fun k hk ↦ ?_⟩
    · exact hC.isEffectiveEpimorphism_of_square
        (homMk_comp_eq_of_square (P.yonedaEquiv_symm_overVertexEdgeStruct_functor v)
          (P.objectSquare_zero v).symm (P.objectSquare_one v).symm
          (P.yonedaEquiv_symm_overVertexEdgeStruct v)) hv.1 he
    · have h := hv.2 k hk
      rw [overcategoryVertex_overVertexEdgeStruct] at h ⊢
      let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory z (∂Δ[k + 1] : SSet.{u})
        (SSet.const v)
      obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
      rw [hC.hasTrivialHomotopyGroup_iff (hκ.comp P.functor)
        (P.isLimitDiagram_comp_functor hlim)] at h
      rw [hC.hasTrivialHomotopyGroup_iff hκ hlim]
      have he : ((hκ.comp P.functor).apexEdge.map (simplicialOvercategoryProjection _)).edge =
          ((hκ.apexEdge.map P.functor).map (simplicialOvercategoryProjection _)).edge :=
        congrArg ((simplicialOvercategoryProjection _).app (op ⦋1⦌))
          (hκ.apexEdge_comp_edge P.functor)
      have h' : IsEffectiveEpimorphism
          ((hκ.apexEdge.map P.functor).map (simplicialOvercategoryProjection _)) :=
        (isEffectiveEpimorphism_iff_of_areHomotopic (he ▸ AreHomotopic.refl _)).1 h
      exact hC.isEffectiveEpimorphism_of_square (P.homMk_edge_naturality hκ.apexEdge).symm
        h' (hproj _)

end Descent

section PullbackSquares

variable {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {x' x y' y : C _⦋0⦌} {f' : Edge x' y'}
  {q' : Edge x' x} {q : Edge y' y} {f : Edge x y} {n : WithBot (WithTop ℕ)}

/-- The left side of a pullback square is equivalent to the value of the pullback functor. -/
private theorem isNConnective_left_iff [C.Quasicategory]
    (P : SlicePullback (SSet.const y') (SSet.const y) (SSet.yonedaEquiv.symm q.edge))
    (hs : IsPullbackSquare s) (h : IsSquareWithSides s f' q' q f) :
    IsNConnective n f' ↔ IsNConnective n
      (overVertexEdgeStruct y' (P.functor.app (op ⦋0⦌) (overcategoryVertex f))) := by
  let v := overcategoryVertex f
  have h' : IsSquareWithSides (P.objectSquare v)
      (overVertexEdgeStruct y' (P.functor.app (op ⦋0⦌) v))
      (Edge.mk (P.edge v).edge (P.edge v).src_eq ((P.edge v).tgt_eq.trans
        (simplicialOvercategoryProjection_overcategoryVertex f))) q f :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor v, (P.objectSquare_zero v).symm,
      (P.objectSquare_one v).symm, by
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, overVertexEdgeStruct_overcategoryVertex]⟩
  exact isNConnective_iff_of_areHomotopic
    (hs.areHomotopic_left (P.isPullbackSquare_objectSquare v) h h') n

/-- **HTT Proposition 6.5.1.16(6), first assertion.** Let
```
x' ⟶ x
|      |
y' ⟶ y
```
be a pullback square with left side `f'` and right side `f`. If `f` is `n`-connective, then so is
`f'`. -/
theorem isNConnective_of_isPullbackSquare (hC : ConnectivityAmbient C) (hs : IsPullbackSquare s)
    (h : IsSquareWithSides s f' q' q f) (hf : IsNConnective n f) : IsNConnective n f' := by
  let := hC.quasicategory
  obtain ⟨P⟩ := nonempty_slicePullback hC.isCartesianFibration q
  rw [isNConnective_left_iff P hs h]
  exact hC.isNConnective_functor P _ ((isNConnective_iff_of_edge_eq
    (overVertexEdgeStruct_overcategoryVertex f) n).2 hf)

/-- **HTT Proposition 6.5.1.16(6).** In a pullback square with left side `f'`, bottom side `q` and
right side `f`, let `q` be an effective epimorphism. Then `f'` is `n`-connective if and only if `f`
is `n`-connective. -/
theorem isNConnective_iff_of_isPullbackSquare (hC : ConnectivityAmbient C)
    (hs : IsPullbackSquare s) (h : IsSquareWithSides s f' q' q f)
    (hq : IsEffectiveEpimorphism q) : IsNConnective n f' ↔ IsNConnective n f := by
  let := hC.quasicategory
  refine ⟨fun hf' ↦ ?_, hC.isNConnective_of_isPullbackSquare hs h⟩
  obtain ⟨P⟩ := nonempty_slicePullback hC.isCartesianFibration q
  rw [isNConnective_left_iff P hs h] at hf'
  exact (isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex f) n).1
    (hC.isNConnective_of_functor P hq _ hf')

end PullbackSquares

/-! ### Diagonals and sections

The lemmas of this part are steps of the induction for compositions. The degree is shifted by one:
`shiftedDegree 0` is `-1` and `shiftedDegree (k + 1)` is `k`. -/

/-- The degree `k - 1`. -/
private def shiftedDegree (k : ℕ) : WithBot (WithTop ℕ) :=
  Nat.casesOn k ⊥ fun k ↦ ((k : WithTop ℕ) : WithBot (WithTop ℕ))

private theorem shiftedDegree_le_succ (k : ℕ) : shiftedDegree k ≤ shiftedDegree (k + 1) := by
  cases k with
  | zero => exact bot_le
  | succ k => exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 k.le_succ)

private theorem isEffectiveEpimorphism_of_shiftedDegree {x y : C _⦋0⦌} {f : Edge x y} {k : ℕ}
    (hf : IsNConnective (shiftedDegree (k + 1)) f) : IsEffectiveEpimorphism f :=
  ((isNConnective_coe_iff f k).1 hf).1

/-- Every morphism has a self-product square and a diagonal, and the connectivity of the morphism is
tested on the diagonal. -/
private theorem exists_diagonal (hC : ConnectivityAmbient C) {w y : C _⦋0⦌} (p : Edge w y) :
    ∃ (Q : C _⦋0⦌) (q₁ q₂ : Edge Q w) (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (δ : Edge w Q),
      IsPullbackSquare S ∧ IsSquareWithSides S q₁ q₂ p p ∧ homMk δ ≫ homMk q₁ = 𝟙 _ ∧
        homMk δ ≫ homMk q₂ = 𝟙 _ ∧ ∀ k : ℕ, IsNConnective (shiftedDegree (k + 2)) p ↔
          IsEffectiveEpimorphism p ∧ IsNConnective (shiftedDegree (k + 1)) δ := by
  let := hC.quasicategory
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨v, hv⟩ : ∃ v, (overVertexEdgeStruct y v).edge = p.edge :=
    ⟨_, overVertexEdgeStruct_overcategoryVertex p⟩
  obtain rfl : (simplicialOvercategoryProjection _).app (op ⦋0⦌) v = w := by
    rw [← (overVertexEdgeStruct y v).src_eq, hv, p.src_eq]
  obtain rfl : overVertexEdgeStruct y v = p := Edge.ext hv
  have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory y twoPoints (SSet.const v)
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨q₁, q₂, S, hS, h, h₁, h₂⟩ := hκ.exists_isPullbackSquare_diagonal hlim hq
  refine ⟨_, q₁, q₂, S, _, hS, h, h₁, h₂, fun k ↦ ?_⟩
  have hκ' : IsConstantConeMorphism (overcategoryVertex (overVertexEdgeStruct y v)) q κ := by
    rwa [overcategoryVertex_overVertexEdgeStruct]
  have he : hκ'.apexEdge.edge = hκ.apexEdge.edge := SSet.yonedaEquiv.symm.injective
    (hκ'.yonedaEquiv_symm_apexEdge_edge.trans hκ.yonedaEquiv_symm_apexEdge_edge.symm)
  have he' : (hκ'.apexEdge.map (simplicialOvercategoryProjection _)).edge =
      (hκ.apexEdge.map (simplicialOvercategoryProjection _)).edge :=
    congrArg ((simplicialOvercategoryProjection _).app (op ⦋1⦌)) he
  exact (hC.isNConnective_succ_iff hκ' hlim k).trans
    (and_congr_right fun _ ↦ isNConnective_iff_of_edge_eq he' _)

/-- A step of the induction: a morphism with a section `s` is one degree more connective than `s`.
This is HTT Proposition 6.5.1.20 in finite degrees, stated with the private degree
`shiftedDegree`. The public statements are `isNConnective_iff_of_section` and its specializations
below. -/
private theorem isNConnective_iff_section (hC : ConnectivityAmbient C) {w y : C _⦋0⦌}
    {s : Edge y w} {p : Edge w y} (hs : homMk s ≫ homMk p = 𝟙 _) (k : ℕ) :
    IsNConnective (shiftedDegree (k + 1)) p ↔ IsNConnective (shiftedDegree k) s := by
  let := hC.quasicategory
  have hp : IsEffectiveEpimorphism p := hC.isEffectiveEpimorphism_of_comp (h := Edge.id y)
    (hs.trans (HomotopyCategory.homMk_id y).symm) (isEffectiveEpimorphism_id y)
  cases k with
  | zero => exact ⟨fun _ ↦ isNConnective_bot s, fun _ ↦ (isNConnective_zero_iff p).2 hp⟩
  | succ k =>
    obtain ⟨Q, q₁, q₂, S, δ, hS, h, hδ₁, hδ₂, hδ⟩ := hC.exists_diagonal p
    obtain ⟨a, r, b, f, ρ, d, S₁, S₂, ⟨hS₁, h₁⟩, ⟨hS₂, h₂⟩, hρ⟩ :=
      hS.exists_section_eq_baseChange_diagonal hC.isCartesianFibration h hδ₁ hδ₂ hs
    rw [hδ k, and_iff_right hp, ← isNConnective_iff_of_areHomotopic hρ]
    refine ⟨hC.isNConnective_of_isPullbackSquare hS₂ h₂, fun hρ' ↦ ?_⟩
    refine (hC.isNConnective_iff_of_isPullbackSquare hS₂ h₂ ?_).1 hρ'
    have hs' := isEffectiveEpimorphism_of_shiftedDegree
      ((isNConnective_iff_of_areHomotopic hρ _).1 hρ')
    exact (isNConnective_zero_iff b).1 (hC.isNConnective_of_isPullbackSquare hS₁ h₁
      ((isNConnective_zero_iff s).2 hs'))

section Sections

variable {w y : C _⦋0⦌} {s : Edge y w} {p : Edge w y}

/-- **HTT Proposition 6.5.1.20** in degree `0`. A morphism with a section is an effective
epimorphism, that is, `0`-connective. -/
theorem isNConnective_zero_of_section (hC : ConnectivityAmbient C)
    (hs : homMk s ≫ homMk p = 𝟙 _) : IsNConnective 0 p :=
  (hC.isNConnective_iff_section hs 0).2 (isNConnective_bot s)

/-- **HTT Proposition 6.5.1.20** in degree `n + 1`. Let `s` be a section of `p`, so that `p ∘ s` is
homotopic to the identity. Then `p` is `(n + 1)`-connective if and only if `s` is `n`-connective. -/
theorem isNConnective_succ_iff_of_section (hC : ConnectivityAmbient C)
    (hs : homMk s ≫ homMk p = 𝟙 _) (n : ℕ) :
    IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p ↔
      IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) s :=
  hC.isNConnective_iff_section hs (n + 1)

/-- **HTT Proposition 6.5.1.20** in degree `∞`. Let `s` be a section of `p`. Then `p` is
`∞`-connective if and only if `s` is `∞`-connective. -/
theorem isNConnective_top_iff_of_section (hC : ConnectivityAmbient C)
    (hs : homMk s ≫ homMk p = 𝟙 _) : IsNConnective ⊤ p ↔ IsNConnective ⊤ s := by
  rw [isNConnective_top_iff, isNConnective_top_iff]
  refine ⟨fun h n ↦ (hC.isNConnective_succ_iff_of_section hs n).1 (h (n + 1)), fun h n ↦ ?_⟩
  cases n with
  | zero => exact hC.isNConnective_zero_of_section hs
  | succ n => exact (hC.isNConnective_succ_iff_of_section hs n).2 (h n)

/-- **HTT Proposition 6.5.1.20.** Let `s` be a section of `p`, so that `p ∘ s` is homotopic to the
identity, and let `m` be a degree, including `-1` and `∞`. Then `p` is `(m + 1)`-connective if and
only if `s` is `m`-connective. Here `Order.succ m` is `m + 1`, so that `Order.succ ⊥ = 0` and
`Order.succ ⊤ = ⊤`. In the notation of HTT, `n = m + 1 ≥ 0` is the degree of `p`. -/
theorem isNConnective_iff_of_section (hC : ConnectivityAmbient C)
    (hs : homMk s ≫ homMk p = 𝟙 _) (m : WithBot (WithTop ℕ)) :
    IsNConnective (Order.succ m) p ↔ IsNConnective m s := by
  cases m with
  | bot =>
    rw [WithBot.orderSucc_bot]
    exact iff_of_true (hC.isNConnective_zero_of_section hs) (isNConnective_bot s)
  | coe m =>
    cases m with
    | top =>
      rw [WithBot.orderSucc_coe, Order.succ_top]
      exact hC.isNConnective_top_iff_of_section hs
    | coe n =>
      rw [WithBot.orderSucc_coe, WithTop.succ_coe]
      exact hC.isNConnective_succ_iff_of_section hs n

end Sections

/-! ### Compositions -/

section Compositions

/-- Composition in one degree. -/
private abbrev CompStep (C : SSet.{u}) (n : WithBot (WithTop ℕ)) : Prop :=
  ∀ ⦃x y z : C _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄,
    homMk f ≫ homMk g = homMk h → IsNConnective n f → IsNConnective n g → IsNConnective n h

/-- If compositions are known in degree `k - 1`, then the first factor of a `(k - 1)`-connective
composite is `(k - 1)`-connective if the second factor is `k`-connective. -/
private theorem isNConnective_first (hC : ConnectivityAmbient C) {k : ℕ}
    (hcomp : CompStep C (shiftedDegree k)) {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (hfg : homMk f ≫ homMk g = homMk h)
    (hg : IsNConnective (shiftedDegree (k + 1)) g) (hh : IsNConnective (shiftedDegree k) h) :
    IsNConnective (shiftedDegree k) f := by
  let := hC.quasicategory
  obtain ⟨a, p, q, S, hS, hsq⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration h g
  obtain ⟨χ, hχ₁, hχ₂⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right (𝟙 _) (homMk f)
    (by rw [Category.id_comp, hfg])
  obtain ⟨s, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  exact hcomp hχ₂ ((hC.isNConnective_iff_section hχ₁ k).1
    (hC.isNConnective_of_isPullbackSquare hS hsq hg))
    (hC.isNConnective_of_isPullbackSquare ((isPullbackSquare_swap S).2 hS) hsq.swapSelfProduct hh)

/-- If compositions are known in degree `k - 1`, then cancellation holds in degree `k`. -/
private theorem isNConnective_second (hC : ConnectivityAmbient C) {k : ℕ}
    (hcomp : CompStep C (shiftedDegree k)) {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z}
    {h : Edge x z} (hfg : homMk f ≫ homMk g = homMk h)
    (hf : IsNConnective (shiftedDegree k) f) (hh : IsNConnective (shiftedDegree (k + 1)) h) :
    IsNConnective (shiftedDegree (k + 1)) g := by
  let := hC.quasicategory
  obtain ⟨a, p, q, S, hS, hsq⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration h g
  obtain ⟨χ, hχ₁, hχ₂⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right (𝟙 _) (homMk f)
    (by rw [Category.id_comp, hfg])
  obtain ⟨s, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
  have hq := hC.isNConnective_of_isPullbackSquare ((isPullbackSquare_swap S).2 hS) hsq.swapSelfProduct hh
  exact (hC.isNConnective_iff_of_isPullbackSquare hS hsq
    (isEffectiveEpimorphism_of_shiftedDegree hh)).1
      ((hC.isNConnective_iff_section hχ₁ k).2 (hC.isNConnective_first hcomp hχ₂ hq hf))

private theorem compStep (hC : ConnectivityAmbient C) (k : ℕ) : CompStep C (shiftedDegree k) := by
  let := hC.quasicategory
  induction k with
  | zero => exact fun _ _ _ _ _ h _ _ _ ↦ isNConnective_bot h
  | succ k ih =>
    intro x y z f g h hfg hf hg
    obtain ⟨a, p, q, S, hS, hsq⟩ :=
      exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration h g
    obtain ⟨χ, hχ₁, hχ₂⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right (𝟙 _) (homMk f)
      (by rw [Category.id_comp, hfg])
    obtain ⟨s, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
    have hp := hC.isNConnective_of_isPullbackSquare hS hsq hg
    exact (hC.isNConnective_iff_of_isPullbackSquare ((isPullbackSquare_swap S).2 hS) hsq.swapSelfProduct
      (isEffectiveEpimorphism_of_shiftedDegree hg)).1
        (hC.isNConnective_second ih hχ₂ ((hC.isNConnective_iff_section hχ₁ k).1 hp) hf)

variable {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}

/-- **HTT Proposition 6.5.1.16(5)**, composition. For every `n`, including `-1` and `∞`, a composite
of `n`-connective morphisms is `n`-connective. -/
theorem isNConnective_comp (hC : ConnectivityAmbient C) (hfg : homMk f ≫ homMk g = homMk h)
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) (hg : IsNConnective n g) :
    IsNConnective n h := by
  cases n with
  | bot => exact isNConnective_bot h
  | coe n =>
    cases n with
    | top => exact isNConnective_top_iff.2 fun n ↦
        hC.compStep (n + 1) hfg (isNConnective_top_iff.1 hf n) (isNConnective_top_iff.1 hg n)
    | coe n => exact hC.compStep (n + 1) hfg hf hg

/-- **Cancellation with a gain of one degree.** Let `h` be a composite of `f` and `g`. If `f` is
`n`-connective and `h` is `(n + 1)`-connective, then `g` is `(n + 1)`-connective. -/
theorem isNConnective_succ_of_comp (hC : ConnectivityAmbient C)
    (hfg : homMk f ≫ homMk g = homMk h) {n : ℕ}
    (hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f)
    (hh : IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) h) :
    IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) g :=
  hC.isNConnective_second (k := n + 1) (hC.compStep _) hfg hf hh

/-- The other cancellation, with a loss of one degree. Let `h` be a composite of `f` and `g`. If `g`
is `(n + 1)`-connective and `h` is `n`-connective, then `f` is `n`-connective. -/
theorem isNConnective_of_comp_of_succ (hC : ConnectivityAmbient C)
    (hfg : homMk f ≫ homMk g = homMk h) {n : ℕ}
    (hg : IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) g)
    (hh : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) h) :
    IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  hC.isNConnective_first (k := n + 1) (hC.compStep _) hfg hg hh

/-- In degree `∞` no degree is lost in the other cancellation. Let `h` be a composite of `f` and
`g`. If `g` and `h` are `∞`-connective, then so is `f`. -/
theorem isNConnective_top_of_comp (hC : ConnectivityAmbient C) (hfg : homMk f ≫ homMk g = homMk h)
    (hg : IsNConnective ((⊤ : WithTop ℕ) : WithBot (WithTop ℕ)) g)
    (hh : IsNConnective ((⊤ : WithTop ℕ) : WithBot (WithTop ℕ)) h) :
    IsNConnective ((⊤ : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  isNConnective_top_iff.2 fun n ↦ hC.isNConnective_of_comp_of_succ hfg
    (isNConnective_top_iff.1 hg (n + 1)) (isNConnective_top_iff.1 hh n)

/-- **HTT Proposition 6.5.1.16(5).** Let `h` be a composite of `f` and `g`, and let `f` be
`n`-connective. Then `g` is `n`-connective if and only if `h` is `n`-connective. The degree `n` is
arbitrary, including `-1` and `∞`. -/
theorem isNConnective_iff_comp (hC : ConnectivityAmbient C) (hfg : homMk f ≫ homMk g = homMk h)
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) :
    IsNConnective n g ↔ IsNConnective n h := by
  refine ⟨hC.isNConnective_comp hfg hf, fun hh ↦ ?_⟩
  have cancel (k : ℕ) (hf : IsNConnective (shiftedDegree (k + 1)) f)
      (hh : IsNConnective (shiftedDegree (k + 1)) h) : IsNConnective (shiftedDegree (k + 1)) g :=
    hC.isNConnective_second (hC.compStep k) hfg (hf.mono (shiftedDegree_le_succ k)) hh
  cases n with
  | bot => exact isNConnective_bot g
  | coe n =>
    cases n with
    | top =>
      refine isNConnective_top_iff.2 fun n ↦ ?_
      exact cancel n (isNConnective_top_iff.1 hf n) (isNConnective_top_iff.1 hh n)
    | coe n => exact cancel n hf hh

/-- **HTT Proposition 6.5.1.16(5)** for a `2`-simplex. -/
theorem isNConnective_iff_of_compStruct (hC : ConnectivityAmbient C) (t : Edge.CompStruct f g h)
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) :
    IsNConnective n g ↔ IsNConnective n h :=
  hC.isNConnective_iff_comp (HomotopyCategory.homMk_comp_homMk t) hf

end Compositions

end ConnectivityAmbient

/-! ### Morphisms of an `∞`-topos -/

section InfinityTopos

variable {X : SSet.{u + 1}}

/-- **HTT Proposition 6.5.1.16(5).** Let `t` be a `2`-simplex of an `∞`-topos with sides `f`, `g`
and `h = g ∘ f`, and let `f` be `n`-connective. Then `g` is `n`-connective if and only if `h` is. -/
theorem IsInfinityTopos.isNConnective_iff_of_compStruct (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} (t : Edge.CompStruct f g h)
    {n : WithBot (WithTop ℕ)} (hf : IsNConnective n f) :
    IsNConnective n g ↔ IsNConnective n h :=
  hX.connectivityAmbient.isNConnective_iff_of_compStruct t hf

/-- **HTT Proposition 6.5.1.16(6).** Consider a pullback square of an `∞`-topos with left side `f'`,
bottom side `q` and right side `f`. If `f` is `n`-connective, then so is `f'`. The converse holds if
`q` is an effective epimorphism. -/
theorem IsInfinityTopos.isNConnective_of_isPullbackSquare (hX : IsInfinityTopos.{u, u + 1} X)
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hs : IsPullbackSquare s) {x' x y' y : X _⦋0⦌}
    {f' : Edge x' y'} {q' : Edge x' x} {q : Edge y' y} {f : Edge x y}
    (h : IsSquareWithSides s f' q' q f) (n : WithBot (WithTop ℕ)) :
    (IsNConnective n f → IsNConnective n f') ∧
      (IsEffectiveEpimorphism q → IsNConnective n f' → IsNConnective n f) :=
  ⟨hX.connectivityAmbient.isNConnective_of_isPullbackSquare hs h,
    fun hq ↦ (hX.connectivityAmbient.isNConnective_iff_of_isPullbackSquare hs h hq).1⟩

/-- **HTT Proposition 6.5.1.20.** Let `f : x ⟶ y` be a morphism of an `∞`-topos and let `s` be a
section of `f`, so that `f ∘ s` is homotopic to the identity of `y`. For every degree `m`, including
`-1` and `∞`, the morphism `f` is `(m + 1)`-connective if and only if `s` is `m`-connective. In
particular, for `n ≥ 0` finite, `f` is `n`-connective if and only if `s` is `(n - 1)`-connective,
and `f` is `∞`-connective if and only if `s` is. -/
theorem IsInfinityTopos.isNConnective_iff_of_section (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} {f : Edge x y} {s : Edge y x} (hs : homMk s ≫ homMk f = 𝟙 _)
    (m : WithBot (WithTop ℕ)) :
    IsNConnective (Order.succ m) f ↔ IsNConnective m s :=
  hX.connectivityAmbient.isNConnective_iff_of_section hs m

end InfinityTopos

end

end HigherToposTheory
