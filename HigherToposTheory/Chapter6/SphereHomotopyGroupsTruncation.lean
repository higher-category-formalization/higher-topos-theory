module

public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsZero
public import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter6.ConnectiveProductMorphisms
import HigherToposTheory.Chapter6.FiberwiseEquivalences
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

/-!
# Homotopy groups across a truncation

HTT Lemma 6.5.1.9: if `p : x ⟶ y` is an `n`-truncation of an object `x` of an ∞-topos and
`k ≤ n`, then `π_k(x) ≃ p^* π_k(y)`.

## Main results

- `IsInfinityTopos.nonempty_iso_pullback_of_isLocalizationMorphism_truncated`: HTT Lemma 6.5.1.9.
  Every homotopy group `π_k(x)` is isomorphic, in the slice over `x`, to every pullback along `p`
  of a homotopy group `π_k(y)`.
- `IsInfinityTopos.exists_isSphereHomotopyGroup_of_isNConnective`: the same statement for every
  `(k + 1)`-connective morphism `p`. An `n`-truncation is `(n + 1)`-connective by HTT
  Proposition 6.5.1.12.

## Proof

The printed proof reduces to presheaves of spaces. We argue instead by induction on `k`, inside
an arbitrary ∞-topos.

- For `k = 0` the group `π₀(y)` is the `0`-truncation of the identity of `y`, and its pullback
  along `p` is `π₀` of `x` relative to `y`. Since `p` is `1`-connective, this is `π₀(x)`
  (`exists_isRelativeSphereHomotopyGroup_zero`).
- For the step, `π_{k+1}(x)` is `π_k` of the diagonal `x ⟶ x × x`
  (`isRelativeSphereHomotopyGroup_diagonal_iff`). The pullback along `p × p` is the inverse image
  of a geometric morphism, so it preserves relative homotopy groups
  (`IsInfinityTopos.isRelativeSphereHomotopyGroup_map`). The map from `x` to the pullback of the
  diagonal of `y` along `p × p` is `(k + 1)`-connective, and we apply the induction hypothesis to
  it in the ∞-topos `X_{/x × x}`.

The isomorphism is not identified with the map induced by `p`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  boundaryLastVertex)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

section Transfer

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

omit [C.Quasicategory] [D.Quasicategory] in
private theorem categoricalEquivalences_pointSliceMap {π : D ⟶ C} (hπ : IsRightFibration π)
    (c : D _⦋0⦌) : categoricalEquivalences (pointSliceMap π c) := by
  have hΨ := hπ.trivialKanFibrations_pointSliceMap c
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hΨ
  exact categoricalEquivalence_of_rlp_monomorphisms hΨ

/-- **Homotopy groups along a right fibration.** Let `π : D ⟶ C` be a right fibration, for example
the projection of a slice, and let `g : a ⟶ c` be a morphism of `D`. If the cotensors with spheres
exist in the slices of `D`, the homotopy groups of `g` and of `π g` correspond under the equivalence
of slices `D_{/a} ≃ C_{/π a}`. -/
theorem isRelativeSphereHomotopyGroup_map_iff_of_isRightFibration {π : D ⟶ C}
    (hπ : IsRightFibration π) {n : ℕ}
    (hD : ∀ (c : D _⦋0⦌) (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory _,
        simplicialJoinInr _ _ ≫ q = SSet.const v ∧ IsLimitDiagram q)
    {a c : D _⦋0⦌} (g : Edge a c) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id a)) t) :
    IsRelativeSphereHomotopyGroup g n k b ↔ IsRelativeSphereHomotopyGroup (g.map π) n k
      ((b.map (pointSliceMap π a)).ofEq (pointSliceMap_id π a) rfl) := by
  let : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) c) :
    (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) a) :
    (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory := quasicategory_simplicialOvercategory _
  let Ψ := pointSliceMap π c
  let πD := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ D)
  let πC := simplicialOvercategoryProjection
    (SSet.const (π.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u}) ⟶ C)
  have hΨ : Ψ ≫ πC = πD ≫ π := pointSliceMap_projection π c
  have key {v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌}
      {w : (simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) c) :
        (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (hvw : Ψ.app (op ⦋0⦌) v = w)
      (hv : πD.app (op ⦋0⦌) v = a) (hw : πC.app (op ⦋0⦌) w = π.app (op ⦋0⦌) a) :
      IsRelativeCotensorComponents πD hv k b ↔ IsRelativeCotensorComponents πC hw k
        ((b.map (pointSliceMap π a)).ofEq (pointSliceMap_id π a) rfl) := by
    subst hvw
    subst hv
    obtain ⟨q, hq, hlim⟩ := hD c v
    obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
    have hlim' : IsLimitDiagram (q ≫ Ψ) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences_pointSliceMap hπ c) _).2 hlim
    have hc : IsConstantConeMorphism (π.app (op ⦋0⦌) (πD.app (op ⦋0⦌) v)) ((q ≫ Ψ) ≫ πC)
        ((κ ≫ Ψ) ≫ πC) := by
      rw [Category.assoc, Category.assoc, hΨ, ← Category.assoc, ← Category.assoc]
      exact (h.comp πD).comp π
    rw [isRelativeCotensorComponents_iff (isRightFibration_simplicialOvercategoryProjection _)
      rfl k b h hlim (h.comp πD),
      isRelativeCotensorComponents_iff (isRightFibration_simplicialOvercategoryProjection _)
      hw k _ (h.comp Ψ) hlim' hc,
      ← isPointedZeroTruncation_map_iff (categoricalEquivalences_pointSliceMap hπ _)]
    have he : (((h.comp πD).constantPoint k).map (pointSliceMap π _)).edge =
        (hc.constantPoint k).edge := by
      refine ((h.comp πD).comp_constantPoint_edge π k).symm.trans
        (IsConstantConeMorphism.constantPoint_edge_eq _ _ _ _ ?_)
      rw [Category.assoc, Category.assoc, hΨ]
    exact ⟨fun hb ↦ hb.of_edge_eq he rfl, fun hb ↦ hb.of_edge_eq he.symm rfl⟩
  exact key (pointSliceMap_overcategoryVertex π g) _ _

/-- `isRelativeSphereHomotopyGroup_map_iff_of_isRightFibration` for a morphism `δ` of `C` with the
same underlying edge as `π g`. -/
theorem isRelativeSphereHomotopyGroup_iff_of_isRightFibration {π : D ⟶ C}
    (hπ : IsRightFibration π) {n : ℕ}
    (hD : ∀ (c : D _⦋0⦌) (v : (simplicialOvercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌),
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory _,
        simplicialJoinInr _ _ ≫ q = SSet.const v ∧ IsLimitDiagram q)
    {a c : D _⦋0⦌} (g : Edge a c) {y w : C _⦋0⦌} (δ : Edge y w) (hg : (g.map π).edge = δ.edge)
    (ha : π.app (op ⦋0⦌) a = y) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {t : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id a)) t) :
    IsRelativeSphereHomotopyGroup g n k b ↔ IsRelativeSphereHomotopyGroup δ n k
      ((b.map (sliceMapOfEq π a ha)).ofEq (sliceMapOfEq_id π a ha) rfl) := by
  rw [isRelativeSphereHomotopyGroup_map_iff_of_isRightFibration hπ hD g k b]
  subst ha
  obtain rfl : π.app (op ⦋0⦌) c = w := by rw [← (g.map π).tgt_eq, hg, δ.tgt_eq]
  obtain rfl : g.map π = δ := Edge.ext hg
  have key : ∀ (Φ : simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D) ⟶
      simplicialOvercategory (SSet.const (π.app (op ⦋0⦌) a) : (Δ[0] : SSet.{u}) ⟶ C))
      (hΦ : Φ = pointSliceMap π a) (h₁ : Φ.app (op ⦋0⦌) (overcategoryVertex (Edge.id a)) =
        overcategoryVertex (Edge.id (π.app (op ⦋0⦌) a))),
      IsRelativeSphereHomotopyGroup (g.map π) n k
          ((b.map (pointSliceMap π a)).ofEq (pointSliceMap_id π a) rfl) ↔
        IsRelativeSphereHomotopyGroup (g.map π) n k ((b.map Φ).ofEq h₁ rfl) := by
    rintro Φ rfl h₁
    rfl
  exact key _ (sliceMapOfEq_rfl π a) _

/-- **Homotopy groups of an object and of its morphism to a final object.** If the cotensors with
spheres exist in the slice over a final object `t`, then the homotopy groups of `x` are the homotopy
groups of every morphism `x ⟶ t`. -/
theorem isSphereHomotopyGroup_iff_isRelativeSphereHomotopyGroup_of_isFinal {n : ℕ} {x t : C _⦋0⦌}
    (ht : IsFinal C t) (hC : ∀ v : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌,
      ∃ q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialOvercategory _,
        simplicialJoinInr _ _ ≫ q = SSet.const v ∧ IsLimitDiagram q)
    (f : Edge x t) (k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {s : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (b : Edge (overcategoryVertex (Edge.id x)) s) :
    IsSphereHomotopyGroup n k b ↔ IsRelativeSphereHomotopyGroup f n k b := by
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, hq, hlim⟩ := hC (overcategoryVertex f)
  obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
  let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  have hlim' : IsLimitDiagram (q ≫ πt) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal ht) _).2 hlim
  have h' : IsConstantConeMorphism x (q ≫ πt) (κ ≫ πt) := by
    have := h.comp πt
    rwa [simplicialOvercategoryProjection_overcategoryVertex f] at this
  rw [IsRelativeSphereHomotopyGroup, isRelativeCotensorComponents_iff
    (isRightFibration_simplicialOvercategoryProjection _) _ k b h hlim h']
  exact ⟨fun hb ↦ IsCotensorComponents.isPointedZeroTruncation hb h' hlim',
    fun hp ↦ ⟨_, _, h', hlim', hp⟩⟩

/-- **Pullbacks along a fixed morphism are unique.** Two pullback squares along the same morphism
`p : x ⟶ y`, of equivalent objects over `y`, have equivalent left sides as objects of the slice over
`x`. -/
theorem nonempty_iso_overcategoryVertex_of_isPullbackSquare
    {σ₁ σ₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ₁ : IsPullbackSquare σ₁) (hσ₂ : IsPullbackSquare σ₂)
    {z₁ z₂ x w₁ w₂ y : C _⦋0⦌} {f₁ : Edge z₁ x} {g₁ : Edge z₁ w₁} {p : Edge x y} {r₁ : Edge w₁ y}
    {f₂ : Edge z₂ x} {g₂ : Edge z₂ w₂} {r₂ : Edge w₂ y}
    (h₁ : IsSquareWithSides σ₁ f₁ g₁ p r₁) (h₂ : IsSquareWithSides σ₂ f₂ g₂ p r₂)
    (u : Edge w₁ w₂) (hu : IsIso (homMk u)) (hcomm : homMk u ≫ homMk r₂ = homMk r₁) :
    Nonempty (HomotopyCategory.mk (overcategoryVertex f₁) ≅
      HomotopyCategory.mk (overcategoryVertex f₂)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e, he, hef⟩ := IsPullbackSquare.exists_iso_apex ((isPullbackSquare_swap σ₁).2 hσ₁)
    ((isPullbackSquare_swap σ₂).2 hσ₂) h₁.swapSelfProduct h₂.swapSelfProduct u hu hcomm
  obtain ⟨l, hl⟩ := exists_sliceSourceHom_eq (f := f₁) (g := f₂) (homMk e) hef
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : Edge (overcategoryVertex f₁) (overcategoryVertex f₂), homMk ℓ = l :=
    exists_edge_of_homotopyCategory_hom l
  have hℓ : IsIso (homMk (ℓ.map (simplicialOvercategoryProjection _))) := by
    have key {a b a' b' : C _⦋0⦌} (f : Edge a b) (ha : a = a') (hb : b = b')
        (h : IsIso (homMk (f.ofEq ha hb))) : IsIso (homMk f) := by
      subst ha hb
      exact h
    refine key _ (simplicialOvercategoryProjection_overcategoryVertex f₁)
      (simplicialOvercategoryProjection_overcategoryVertex f₂) ?_
    rw [← sliceSourceHom_homMk (e := ℓ) rfl, hl]
    exact he
  exact ⟨@asIso _ _ _ _ (homMk ℓ) (isIso_homMk_of_isRightFibration _
    (isRightFibration_simplicialOvercategoryProjection _) ℓ hℓ)⟩

omit [C.Quasicategory] [D.Quasicategory] in
/-- The underlying morphism of an equivalence of the slice is an equivalence. -/
theorem isIso_sliceSourceHom {x a b : C _⦋0⦌} {f : Edge a x} {g : Edge b x}
    (i : HomotopyCategory.mk (overcategoryVertex f) ≅ HomotopyCategory.mk (overcategoryVertex g)) :
    IsIso (sliceSourceHom i.hom) :=
  ⟨⟨sliceSourceHom i.inv, by rw [← sliceSourceHom_comp, i.hom_inv_id, sliceSourceHom_id],
    by rw [← sliceSourceHom_comp, i.inv_hom_id, sliceSourceHom_id]⟩⟩

/-- Morphisms to a final object agree in the homotopy category. -/
theorem hom_ext_of_isFinal {x t : C _⦋0⦌} (ht : IsFinal C t)
    (φ ψ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk t) : φ = ψ := by
  obtain ⟨h⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  exact h.hom_ext _ _

omit [C.Quasicategory] [D.Quasicategory] in
private theorem isSquareWithSides_map {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) (F : C ⟶ D) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  have key {a b : C _⦋0⦌} {f : Edge a b} {g : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
      (h : SSet.yonedaEquiv.symm f.edge = g ≫ s) :
      SSet.yonedaEquiv.symm (f.map F).edge = g ≫ s ≫ F := by
    rw [← Category.assoc, ← h, SSet.yonedaEquiv_symm_comp]
    rfl
  exact ⟨key h.left, key h.top, key h.bottom, key h.right⟩

omit [C.Quasicategory] [D.Quasicategory] in
private theorem sliceMapOfEq_overcategoryVertex' (F : D ⟶ C) {a v : D _⦋0⦌}
    {x a' : C _⦋0⦌} (hv : F.app (op ⦋0⦌) v = x) {e : Edge a v} {e' : Edge a' x}
    (h : (e.map F).edge = e'.edge) :
    (sliceMapOfEq F v hv).app (op ⦋0⦌) (overcategoryVertex e) = overcategoryVertex e' := by
  subst hv
  obtain rfl : F.app (op ⦋0⦌) a = a' := by rw [← (e.map F).src_eq, h, e'.src_eq]
  rw [← Edge.ext h, sliceMapOfEq_rfl]
  exact pointSliceMap_overcategoryVertex F e

omit [C.Quasicategory] [D.Quasicategory] in
private theorem homMk_square_of_edge_eq {a b c d a' b' c' d' : C _⦋0⦌} {f : Edge a b}
    {g : Edge b d} {h : Edge a c} {k : Edge c d} {f' : Edge a' b'} {g' : Edge b' d'}
    {h' : Edge a' c'} {k' : Edge c' d'} (hf : f.edge = f'.edge) (hg : g.edge = g'.edge)
    (hh : h.edge = h'.edge) (hk : k.edge = k'.edge)
    (H : homMk f ≫ homMk g = homMk h ≫ homMk k) : homMk f' ≫ homMk g' = homMk h' ≫ homMk k' := by
  obtain rfl : a = a' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : b = b' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl : c = c' := by rw [← h.tgt_eq, hh, h'.tgt_eq]
  obtain rfl : d = d' := by rw [← g.tgt_eq, hg, g'.tgt_eq]
  rwa [← Edge.ext hf, ← Edge.ext hg, ← Edge.ext hh, ← Edge.ext hk]

omit [C.Quasicategory] in
private theorem isSphereHomotopyGroup_ofEq {n : ℕ} {k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌} {x : C _⦋0⦌}
    {t t' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup n k b)
    (ht : t = t') : IsSphereHomotopyGroup n k (b.ofEq rfl ht) := by
  subst ht
  exact hb

omit [C.Quasicategory] [D.Quasicategory] in
private theorem homMk_comp_of_edge_eq {a b c a' b' c' : C _⦋0⦌} {d : Edge a b}
    {e : Edge b c} {f : Edge a c} {d' : Edge a' b'} {e' : Edge b' c'} {f' : Edge a' c'}
    (hd : d.edge = d'.edge) (he : e.edge = e'.edge) (hf : f.edge = f'.edge)
    (h : homMk d ≫ homMk e = homMk f) : homMk d' ≫ homMk e' = homMk f' := by
  obtain rfl : a = a' := by rw [← d.src_eq, hd, d'.src_eq]
  obtain rfl : b = b' := by rw [← d.tgt_eq, hd, d'.tgt_eq]
  obtain rfl : c = c' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  rwa [← Edge.ext hd, ← Edge.ext he, ← Edge.ext hf]

end Transfer

/-! ### Products of a morphism with itself -/

section Products

variable {D : SSet.{u}}

private theorem homMk_ofEq [D.Quasicategory] {a b a' b' : D _⦋0⦌} (e : Edge a b) (ha : a = a')
    (hb : b = b') : homMk (e.ofEq ha hb) = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
      homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The two-point simplicial set is the nerve of a discrete category with two objects. -/
private def twoPointsIsoDiscreteNerve :
    (twoPoints : SSet.{u}) ≅ nerve (Discrete (ULift.{u} Bool)) :=
  { hom := coprod.desc (Sigma.ι (fun _ : ULift.{u} Bool ↦ (Δ[0] : SSet.{u})) ⟨false⟩)
      (Sigma.ι (fun _ : ULift.{u} Bool ↦ (Δ[0] : SSet.{u})) ⟨true⟩)
    inv := Sigma.desc fun a ↦ bif a.down then coprod.inr else coprod.inl
    hom_inv_id := by
      apply coprod.hom_ext <;> simp
    inv_hom_id := by
      apply Sigma.hom_ext
      rintro ⟨b⟩
      cases b <;> simp } ≪≫ (discreteNerveIsoCoproduct (ULift.{u} Bool)).symm

variable [D.Quasicategory]

/-- **Products of a morphism with itself.** Let `e : v ⟶ v'` be an `n`-connective morphism of an
∞-category with the exactness properties of an ∞-topos, and let `v × v` and `v' × v'` be given by
limit cones with diagonals `δ` and `δ'`. Then there is an `n`-connective morphism
`v × v ⟶ v' × v'` with `δ' ∘ e = (e × e) ∘ δ` in the homotopy category. -/
theorem exists_isNConnective_prodMap (hD : ConnectivityAmbient D) {v v' : D _⦋0⦌} (e : Edge v v')
    {q : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶ D} (h : IsConstantConeMorphism v q κ)
    (hlim : IsLimitDiagram q) {q' : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D}
    {κ' : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶ D} (h' : IsConstantConeMorphism v' q' κ')
    (hlim' : IsLimitDiagram q') {n : WithBot (WithTop ℕ)} (he : IsNConnective n e) :
    ∃ G : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q))
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q')),
      homMk h.apexEdge ≫ homMk G = homMk e ≫ homMk h'.apexEdge ∧ IsNConnective n G := by
  let A := ULift.{u} Bool
  let ι : nerve (Discrete A) ⟶ twoPoints := twoPointsIsoDiscreteNerve.inv
  have hι : simplicialGeometricWeakEquivalences ι := simplicialGeometricWeakEquivalences.of_isIso _
  let Q := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι) ≫ q
  let Q' := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι) ≫ q'
  have hQ : IsProductDiagram Q := hlim.precomp_of_weakEquivalence h.inr_comp_target ι hι
  have hQ' : IsProductDiagram Q' := hlim'.precomp_of_weakEquivalence h'.inr_comp_target ι hι
  let H := h.precomp ι
  let H' := h'.precomp ι
  have hv (a : A) : (simplicialJoinInr _ _ ≫ Q).app (op ⦋0⦌) (discreteVertex a) = v := by
    rw [H.inr_comp_target]
    simp
  have hv' (a : A) : (simplicialJoinInr _ _ ≫ Q').app (op ⦋0⦌) (discreteVertex a) = v' := by
    rw [H'.inr_comp_target]
    simp
  have hapex {r : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D} :
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (Discrete A)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι) ≫ r) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ r) := by
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  let f (a : A) : Edge ((simplicialJoinInr _ _ ≫ Q).app (op ⦋0⦌) (discreteVertex a))
      ((simplicialJoinInr _ _ ≫ Q').app (op ⦋0⦌) (discreteVertex a)) :=
    e.ofEq (hv a).symm (hv' a).symm
  have hf (a : A) : IsNConnective n (f a) :=
    (isNConnective_iff_of_edge_eq (f := f a) (f' := e) rfl n).2 he
  obtain ⟨χ, hχ⟩ := hQ'.exists_comp_leg (w := limitConeApex Q)
    fun a ↦ homMk (limitConeLeg Q (discreteVertex a)) ≫ homMk (f a)
  obtain ⟨G, rfl⟩ : ∃ G : Edge (limitConeApex Q) (limitConeApex Q'), homMk G = χ :=
    exists_edge_of_homotopyCategory_hom χ
  have hG : IsNConnective n G := hD.isNConnective_map_of_isProductDiagram hQ hQ' f hf
    fun a ↦ (hχ a)
  -- The legs, composed with the diagonals, are identities.
  have hleg {r : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ D}
      {ρ : simplicialJoin (Δ[1] : SSet.{u}) twoPoints ⟶ D} {w : D _⦋0⦌}
      (hr : IsConstantConeMorphism w r ρ) (a : A)
      (hw : (simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι) ≫
        r).app (op ⦋0⦌) (discreteVertex a) = w) :
      homMk (hr.precomp ι).apexEdge ≫
        homMk (limitConeLeg (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ ι) ≫ r)
          (discreteVertex a)) = eqToHom (congrArg HomotopyCategory.mk hw.symm) := by
    have := (hr.precomp ι).homMk_apexEdge_comp (discreteVertex a)
      (ev := (limitConeLeg _ (discreteVertex a)).ofEq rfl hw)
      (by
        change SSet.yonedaEquiv.symm (limitConeLeg _ _).edge = _
        rw [limitConeLeg_edge, Equiv.symm_apply_apply])
    rw [homMk_ofEq] at this
    have h2 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hw.symm)) this
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      Category.id_comp] using h2
  refine ⟨G.ofEq hapex hapex, ?_,
    (isNConnective_iff_of_edge_eq (f := G) (f' := G.ofEq hapex hapex) rfl n).1 hG⟩
  have key : homMk H.apexEdge ≫ homMk G = homMk e ≫ homMk H'.apexEdge := by
    refine hQ'.hom_ext fun a ↦ ?_
    have e1 : homMk H.apexEdge ≫ homMk (limitConeLeg Q (discreteVertex a)) =
        eqToHom (congrArg HomotopyCategory.mk (hv a).symm) := hleg h a (hv a)
    have e2 : homMk H'.apexEdge ≫ homMk (limitConeLeg Q' (discreteVertex a)) =
        eqToHom (congrArg HomotopyCategory.mk (hv' a).symm) := hleg h' a (hv' a)
    have hfa : homMk (f a) = eqToHom (congrArg HomotopyCategory.mk (hv a)) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk (hv' a).symm) := homMk_ofEq e _ _
    calc (homMk H.apexEdge ≫ homMk G) ≫ homMk (limitConeLeg Q' (discreteVertex a))
        = (homMk H.apexEdge ≫ homMk (limitConeLeg Q (discreteVertex a))) ≫ homMk (f a) := by
          rw [Category.assoc, hχ a, Category.assoc]
      _ = homMk e ≫ eqToHom (congrArg HomotopyCategory.mk (hv' a).symm) := by
          rw [e1, hfa]
          simp
      _ = (homMk e ≫ homMk H'.apexEdge) ≫ homMk (limitConeLeg Q' (discreteVertex a)) := by
          rw [Category.assoc, e2]
  have hH : H.apexEdge.edge = h.apexEdge.edge := h.precomp_apexEdge_edge ι
  have hH' : H'.apexEdge.edge = h'.apexEdge.edge := h'.precomp_apexEdge_edge ι
  have key2 {a b a' b' : D _⦋0⦌} {d : Edge v a} {g : Edge a b} {d' : Edge v a'}
      {g' : Edge a' b'} {k : Edge v' b} {k' : Edge v' b'} (hd : d.edge = d'.edge)
      (hg : g.edge = g'.edge) (hk : k.edge = k'.edge)
      (H : homMk d ≫ homMk g = homMk e ≫ homMk k) : homMk d' ≫ homMk g' = homMk e ≫ homMk k' := by
    obtain rfl : a = a' := by rw [← d.tgt_eq, hd, d'.tgt_eq]
    obtain rfl : b = b' := by rw [← g.tgt_eq, hg, g'.tgt_eq]
    rwa [← Edge.ext hd, ← Edge.ext hg, ← Edge.ext hk]
  exact key2 hH rfl hH' key

end Products

/-! ### Pullback functors as inverse images -/

section SlicePullbackGeometric

open MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint)

private theorem exists_slicePullback_functor_eq_edgeEndpointPoint {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (e : (Δ[1] : SSet.{u}) ⟶ C)
    {g : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
      simplicialOvercategory (edgeEndpointPoint e 0)}
    (hg : (slicePullbackCorrespondence e).IsAssociatedRight g) :
    ∃ P : SlicePullback (edgeEndpointPoint e 0) (edgeEndpointPoint e 1) e, P.functor = g := by
  let M := slicePullbackCorrespondence e
  let : (simplicialOvercategory (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have pb := IsPullback.of_hasPullback (arrowEndpoint C 1) e
  have hcart : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback pb hC
  have hcocart : IsCocartesianFibration M.projection :=
    (hC.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback).1
      (isCocartesianFibration_arrowEndpoint_one C) e
  obtain ⟨f, hf⟩ := M.exists_isAssociatedLeft hcocart
  obtain ⟨G, hG⟩ := id hg
  let H : simplicialOvercategory (edgeEndpointPoint e 1) ⊗ (Δ[1] : SSet.{u}) ⟶
    pullback (arrowEndpoint C 1) e := G.hom
  have hsnd : H ≫ pullback.snd (arrowEndpoint C 1) e = snd _ _ := G.over
  have harrow (i : Fin 2) : (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e i) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e i).inv ≫
        pullback.fst _ _) ≫ pullback.fst _ _ = overcategoryArrow (edgeEndpointPoint e i) := by
    simp only [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc]
  have h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ H = g ≫
      overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 0) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e 0).inv ≫
        pullback.fst _ _ := G.atSource.trans (congrArg (g ≫ ·) (Category.assoc _ _ _))
  have h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ H =
      overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 1) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint C 1) e 1).inv ≫
        pullback.fst _ _ := G.atTarget.trans (Category.assoc _ _ _)
  refine ⟨⟨g, H ≫ pullback.fst _ _, ?_, ?_, ?_, fun x ↦ ?_, f, ⟨M, inferInstance, inferInstance,
    hcart, hcocart⟩, hf, hg⟩, rfl⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hsnd]
  · change IntervalCorrespondence.intervalFace _ 0 ≫ _ = _
    rw [← Category.assoc, h₀, Category.assoc, harrow]
  · change IntervalCorrespondence.intervalFace _ 1 ≫ _ = _
    rw [← Category.assoc, h₁, harrow]
  · rw [← Category.assoc]
    exact (hC.isCartesianEdge_iff_of_isPullback pb _).1 (hG x)

/-- **Pullback functors are inverse images.** In an ∞-topos, every morphism `e : t ⟶ z` has a
pullback functor `X_{/z} ⟶ X_{/t}` with its pullback squares which is the inverse image of a
geometric morphism. -/
theorem IsInfinityTopos.exists_slicePullback_geometricMorphism {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {t z : X _⦋0⦌} (e : Edge t z) :
    ∃ (P : SlicePullback (SSet.const t) (SSet.const z) (SSet.yonedaEquiv.symm e.edge))
      (φ : GeometricMorphism.{u, u + 1} (simplicialOvercategory (SSet.const t))
        (simplicialOvercategory (SSet.const z))), φ.inverseImage = P.functor := by
  have key {p₀ p₁ : (Δ[0] : SSet.{u + 1}) ⟶ X} {α : (Δ[1] : SSet.{u + 1}) ⟶ X}
      (h₀ : p₀ = edgeEndpointPoint α 0) (h₁ : p₁ = edgeEndpointPoint α 1) :
      ∃ (P : SlicePullback p₀ p₁ α) (φ : GeometricMorphism.{u, u + 1} (simplicialOvercategory p₀)
        (simplicialOvercategory p₁)), φ.inverseImage = P.functor := by
    subst h₀ h₁
    obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hX.connectivityAmbient.isCartesianFibration α
    obtain ⟨P, hP⟩ := exists_slicePullback_functor_eq_edgeEndpointPoint
      hX.connectivityAmbient.isCartesianFibration α hg
    obtain ⟨φ, hφ, -⟩ := EtaleSliceFibration.exists_etaleGeometricMorphism_slicePullback hX α hg
    exact ⟨P, φ, hφ.trans hP.symm⟩
  refine key ?_ ?_
  · rw [edgeEndpointPoint_zero, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  · rw [edgeEndpointPoint_one, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

end SlicePullbackGeometric

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
include hX

omit [X.Quasicategory] in
/-- Cotensors with spheres exist in the slices of an ∞-topos. -/
theorem exists_isLimitDiagram_sphere (n : ℕ) (y : X _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
        simplicialOvercategory _, simplicialJoinInr _ _ ≫ q = SSet.const v ∧ IsLimitDiagram q :=
  hX.connectivityAmbient.exists_isLimitDiagram_overcategory y _ (SSet.const v)

/-- **HTT Lemma 6.5.1.9, degree zero.** Let `p : x ⟶ y` be a `1`-connective morphism of an
∞-topos, and let `r : w ⟶ y` be the group of components `π₀(y)`. Then every pullback of `r` along
`p` is `π₀(x)`, with a suitable base point. -/
theorem exists_isSphereHomotopyGroup_zero_of_isNConnective {j : (∂Δ[0 + 1] : SSet.{u + 1}) _⦋0⦌}
    {x y z w : X _⦋0⦌} {p : Edge x y}
    (hp : IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    {r : Edge w y} {b' : Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex r)}
    (hb' : IsSphereHomotopyGroup 0 j b')
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) {f' : Edge z x}
    {g' : Edge z w} (h : IsSquareWithSides σ f' g' p r) :
    ∃ b : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex f'),
      IsSphereHomotopyGroup 0 j b := by
  have hC := hX.connectivityAmbient
  obtain ⟨T1, hT1⟩ := hC.exists_isFinal
  obtain ⟨fy, hy₀, hy₁⟩ := hT1.exists_hom y
  obtain ⟨fx, hx₀, hx₁⟩ := hT1.exists_hom x
  let fy : Edge y T1 := Edge.mk fy hy₀ hy₁
  let fx : Edge x T1 := Edge.mk fx hx₀ hx₁
  have hpf : homMk p ≫ homMk fy = homMk fx := hom_ext_of_isFinal hT1 _ _
  let : (simplicialOvercategory (SSet.const T1 : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let π := simplicialOvercategoryProjection (SSet.const T1 : (Δ[0] : SSet.{u + 1}) ⟶ X)
  obtain ⟨T, τy, hτy, hcy⟩ := hX.exists_isLocalizationMorphism_overcategory (n := 0) (by norm_num)
    (overcategoryVertex fy)
  obtain ⟨ep, hep⟩ := exists_edge_overcategoryVertex hpf
  obtain ⟨τx, hτx⟩ : ∃ τx : Edge (overcategoryVertex fx) T, homMk τx = homMk ep ≫ homMk τy :=
    exists_edge_of_homotopyCategory_hom (homMk ep ≫ homMk τy)
  have hTt : IsTruncatedObject 0 T := ((isLocalizationMorphism_zero_iff_bijective τy).1 hτy).1
  have hτx' : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm τx.edge) := by
    refine hC.isLocalizationMorphism_overcategory τx ?_ hTt
    have hcy' := hcy
    rw [show ((0 : ℤ) + 1) = ((1 : ℕ) : ℤ) by norm_num, connectivityDegreeOfInt_natCast] at hcy' ⊢
    refine hC.isNConnective_comp (f := ep.map π) (g := τy.map π) ?_
      ((isNConnective_iff_of_areHomotopic hep _).2 hp) hcy'
    change (mapHomotopyCategory π).map (homMk ep) ≫ (mapHomotopyCategory π).map (homMk τy) =
      (mapHomotopyCategory π).map (homMk τx)
    rw [hτx, Functor.map_comp]
  let ρ := overVertexEdgeStruct T1 T
  have hTov : T = overcategoryVertex ρ := (overcategoryVertex_overVertexEdgeStruct T1 T).symm
  obtain ⟨w₀, r₀, g₀, σ₀, hσ₀, h₀⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration fy ρ
  obtain ⟨b₀, -, hb₀⟩ := hX.exists_isRelativeSphereHomotopyGroup_zero (τ := τy.ofEq rfl hTov)
    hτy hσ₀ h₀ j
  have hb₀' : IsSphereHomotopyGroup 0 j b₀ :=
    (isSphereHomotopyGroup_iff_isRelativeSphereHomotopyGroup_of_isFinal hT1
      (hX.exists_isLimitDiagram_sphere 0 T1) fy j b₀).2 hb₀
  obtain ⟨i, -⟩ := hb₀'.exists_iso hb'
  obtain ⟨u, hu⟩ : ∃ u : Edge w₀ w, homMk u = sliceSourceHom i.hom :=
    exists_edge_of_homotopyCategory_hom (sliceSourceHom i.hom)
  have hcomm : homMk u ≫ homMk r = homMk r₀ := by
    rw [hu]
    exact sliceSourceHom_comp_homMk _
  have huiso : IsIso (homMk u) := by
    rw [hu]
    exact isIso_sliceSourceHom i
  obtain ⟨z₁, f₁, g₁, σ₁, hσ₁, h₁⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration p r₀
  obtain ⟨σ₂, g₂, hσ₂, h₂⟩ := IsPullbackSquare.exists_paste hσ₁ hσ₀ h₁ h₀ hpf
  obtain ⟨b₁, -, hb₁⟩ := hX.exists_isRelativeSphereHomotopyGroup_zero (τ := τx.ofEq rfl hTov)
    hτx' hσ₂ h₂ j
  have hb₁' : IsSphereHomotopyGroup 0 j b₁ :=
    (isSphereHomotopyGroup_iff_isRelativeSphereHomotopyGroup_of_isFinal hT1
      (hX.exists_isLimitDiagram_sphere 0 T1) fx j b₁).2 hb₁
  obtain ⟨e⟩ := nonempty_iso_overcategoryVertex_of_isPullbackSquare hσ₁ hσ h₁ h u huiso hcomm
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨b, hb⟩ : ∃ b : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex f'),
      homMk b = homMk b₁ ≫ e.hom := exists_edge_of_homotopyCategory_hom (homMk b₁ ≫ e.hom)
  exact ⟨b, IsCotensorComponents.of_iso hb₁' e hb.symm⟩

omit [X.Quasicategory] hX in
/-- **The inductive step.** If the lemma holds in degree `k` in every ∞-topos, it holds in degree
`k + 1`. We pass to the diagonals `x ⟶ x × x` and `y ⟶ y × y`, whose homotopy groups in degree `k`
are the homotopy groups of `x` and `y` in degree `k + 1`, and apply the lemma in degree `k` in the
slice over `x × x`. -/
private theorem exists_isSphereHomotopyGroup_succ (k : ℕ)
    (IH : ∀ {X : SSet.{u + 1}} [X.Quasicategory], IsInfinityTopos.{u, u + 1} X →
      ∀ {j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌} {x y z w : X _⦋0⦌} {p : Edge x y},
        IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p →
      ∀ {r : Edge w y} {b' : Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex r)},
        IsSphereHomotopyGroup k j b' →
      ∀ {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}, IsPullbackSquare σ →
      ∀ {f' : Edge z x} {g' : Edge z w}, IsSquareWithSides σ f' g' p r →
        ∃ b : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex f'),
          IsSphereHomotopyGroup k j b)
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {j : (∂Δ[k + 1 + 1] : SSet.{u + 1}) _⦋0⦌} {x y z w : X _⦋0⦌} {p : Edge x y}
    (hp : IsNConnective (((k + 1 + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p)
    {r : Edge w y} {b' : Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex r)}
    (hb' : IsSphereHomotopyGroup (k + 1) j b')
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) {f' : Edge z x}
    {g' : Edge z w} (h : IsSquareWithSides σ f' g' p r) :
    ∃ b : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex f'),
      IsSphereHomotopyGroup (k + 1) j b := by
  have hC := hX.connectivityAmbient
  have hColim := hC.exists_isInfinityColimit
  let j₀ : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌ := boundaryLastVertex k
  obtain ⟨T1, hT1⟩ := hC.exists_isFinal
  obtain ⟨fy, hy₀, hy₁⟩ := hT1.exists_hom y
  obtain ⟨fx, hx₀, hx₁⟩ := hT1.exists_hom x
  let fy : Edge y T1 := Edge.mk fy hy₀ hy₁
  let fx : Edge x T1 := Edge.mk fx hx₀ hx₁
  have hpf : homMk p ≫ homMk fy = homMk fx := hom_ext_of_isFinal hT1 _ _
  let : (simplicialOvercategory (SSet.const T1 : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let π₁ := simplicialOvercategoryProjection (SSet.const T1 : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hY₁ := isInfinityTopos_simplicialOvercategory hX T1
  -- Self-products over the final object, and the diagonals.
  obtain ⟨qy, hqy, hlimy⟩ := hC.exists_isLimitDiagram_overcategory T1 twoPoints
    (SSet.const (overcategoryVertex fy))
  obtain ⟨κy, hy⟩ := hlimy.exists_isConstantConeMorphism hqy
  obtain ⟨qx, hqx, hlimx⟩ := hC.exists_isLimitDiagram_overcategory T1 twoPoints
    (SSet.const (overcategoryVertex fx))
  obtain ⟨κx, hx⟩ := hlimx.exists_isConstantConeMorphism hqx
  obtain ⟨cp⟩ := compStruct_of_homMk_comp_eq hpf
  obtain ⟨ep, hep⟩ := exists_edge_overcategoryVertex_of_compStruct cp
  have hepc : IsNConnective (((k + 1 + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) ep :=
    (isNConnective_iff_map_sliceProjection _ hColim ep _).2
      ((isNConnective_iff_of_edge_eq hep _).2 hp)
  obtain ⟨G, hGsq, hGc⟩ := exists_isNConnective_prodMap hY₁.connectivityAmbient ep hx hlimx hy
    hlimy hepc
  let Px := π₁.app (op ⦋0⦌)
    (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx))
  let Py := π₁.app (op ⦋0⦌)
    (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy))
  let δx : Edge x Px := (hx.apexEdge.map π₁).ofEq
    (simplicialOvercategoryProjection_overcategoryVertex fx) rfl
  let δy : Edge y Py := (hy.apexEdge.map π₁).ofEq
    (simplicialOvercategoryProjection_overcategoryVertex fy) rfl
  let pp : Edge Px Py := G.map π₁
  have hsq : homMk δx ≫ homMk pp = homMk p ≫ homMk δy := by
    have := congrArg (mapHomotopyCategory π₁).map hGsq
    simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at this
    exact homMk_square_of_edge_eq (f := hx.apexEdge.map π₁) (g := G.map π₁) (h := ep.map π₁)
      (k := hy.apexEdge.map π₁) rfl rfl hep rfl this
  have hppc : IsNConnective (((k + 1 + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) pp :=
    (isNConnective_iff_map_sliceProjection _ hColim G _).1 hGc
  -- The homotopy group of `y` in degree `k + 1` is the one of its diagonal in degree `k`.
  have hδy : IsRelativeSphereHomotopyGroup δy k j₀ b' :=
    (isRelativeSphereHomotopyGroup_diagonal_iff fy hy hlimy (δ := δy) rfl
      (hX.exists_isLimitDiagram_sphere (k + 1) T1 _) j₀ j b').2
      ((isSphereHomotopyGroup_iff_isRelativeSphereHomotopyGroup_of_isFinal hT1
        (hX.exists_isLimitDiagram_sphere (k + 1) T1) fy j b').1 hb')
  -- The same group in the slice over `y × y`.
  let : (simplicialOvercategory (SSet.const Py : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Px : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hYy := isInfinityTopos_simplicialOvercategory hX Py
  have hYx := isInfinityTopos_simplicialOvercategory hX Px
  let πy := simplicialOvercategoryProjection (SSet.const Py : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let πx := simplicialOvercategoryProjection (SSet.const Px : (Δ[0] : SSet.{u + 1}) ⟶ X)
  obtain ⟨gy, hgy⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId δy)
  let V := overcategoryVertex δy
  obtain ⟨tH, bH, hbH⟩ := hYy.exists_isRelativeSphereHomotopyGroup gy k j₀
  obtain ⟨s, τH, rfl⟩ : ∃ (s : (simplicialOvercategory
      (SSet.const Py : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) (τH : Edge s V),
      tH = overcategoryVertex τH := ⟨_, _, (overcategoryVertex_overVertexEdgeStruct V tH).symm⟩
  have hbHX := (isRelativeSphereHomotopyGroup_iff_of_isRightFibration
    (isRightFibration_simplicialOvercategoryProjection _) (hYy.exists_isLimitDiagram_sphere k)
    gy δy hgy (simplicialOvercategoryProjection_overcategoryVertex δy) j₀ bH).1 hbH
  obtain ⟨iy, -⟩ := hbHX.exists_iso hδy
  have hbHabs : IsSphereHomotopyGroup k j₀ bH :=
    (isSphereHomotopyGroup_iff_isRelativeSphereHomotopyGroup_of_isFinal
      (isFinal_overcategoryVertex_id Py) (hYy.exists_isLimitDiagram_sphere k _) gy j₀ bH).2 hbH
  -- Pull back along `x × x ⟶ y × y`.
  obtain ⟨P, φ, hφ⟩ := hX.exists_slicePullback_geometricMorphism pp
  have hAdj : IsQuasicategoryLeftAdjoint P.functor φ.pushforward := hφ ▸ φ.adjunction
  have hF : IsLeftExact P.functor := hφ ▸ φ.leftExact
  obtain ⟨L, hL⟩ := P.exists_leftAdjoint
  have hT2 := hYx.isRelativeSphereHomotopyGroup_map hYy hAdj hF hbH
  have hfin : IsFinal _ (P.functor.app (op ⦋0⦌) (overcategoryVertex (Edge.id Py))) :=
    hL.isFinal_map (isFinal_overcategoryVertex_id Py)
  have hD := (isSphereHomotopyGroup_iff_isRelativeSphereHomotopyGroup_of_isFinal hfin
    (hYx.exists_isLimitDiagram_sphere k _) (gy.map P.functor) j₀ _).2 hT2
  have hD' := isSphereHomotopyGroup_ofEq hD (pointSliceMap_overcategoryVertex P.functor τH)
  -- The map `x ⟶ (x × x) ×_{y × y} y` over `x × x`.
  have hσD : IsPullbackSquare (P.objectSquare V) := P.isPullbackSquare_objectSquare V
  have hsqD : IsSquareWithSides (P.objectSquare V)
      (overVertexEdgeStruct Px (P.functor.app (op ⦋0⦌) V)) (P.edge V) pp
      (overVertexEdgeStruct Py V) :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor V, (P.objectSquare_zero V).symm,
      (P.objectSquare_one V).symm, P.yonedaEquiv_symm_overVertexEdgeStruct V⟩
  let p' : Edge x (πy.app (op ⦋0⦌) V) :=
    p.ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex δy).symm
  have hcond : homMk δx ≫ homMk pp = homMk p' ≫ homMk (overVertexEdgeStruct Py V) :=
    homMk_square_of_edge_eq (f := δx) (g := pp) (h := p) (k := δy) rfl rfl rfl
      (overVertexEdgeStruct_overcategoryVertex δy).symm hsq
  obtain ⟨χ, hχ₁, hχ₂⟩ := IsPullbackSquare.exists_hom hσD hsqD.left hsqD.top hsqD.bottom
    hsqD.right (homMk δx) (homMk p') hcond
  obtain ⟨eX, rfl⟩ : ∃ eX : Edge x (πx.app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) V)),
      homMk eX = χ := exists_edge_of_homotopyCategory_hom χ
  obtain ⟨ce⟩ := compStruct_of_homMk_comp_eq hχ₁
  obtain ⟨e₀, he₀⟩ := exists_edge_overcategoryVertex_of_compStruct ce
  let e : Edge (overcategoryVertex δx) (P.functor.app (op ⦋0⦌) V) :=
    e₀.ofEq rfl (overcategoryVertex_overVertexEdgeStruct Px _)
  have hPc : IsNConnective (((k + 1 + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (P.edge V) :=
    hC.isNConnective_of_isPullbackSquare ((isPullbackSquare_swap _).2 hσD)
      hsqD.swapSelfProduct hppc
  have hp' : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p' :=
    (isNConnective_iff_of_edge_eq (f := p) (f' := p') rfl _).1
      (hp.mono (by exact_mod_cast Nat.le_succ (k + 1)))
  have heX : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) eX :=
    hC.isNConnective_of_comp_of_succ hχ₂ hPc hp'
  have hec : IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) e :=
    (isNConnective_iff_map_sliceProjection _ hColim e _).2
      ((isNConnective_iff_of_edge_eq (f := e.map πx) (f' := eX) he₀ _).2 heX)
  -- The lemma in degree `k` in the slice over `x × x`.
  obtain ⟨Z, f'', g'', σ'', hσ'', h''⟩ := exists_isPullbackSquare_isSquareWithSides
    hYx.connectivityAmbient.isCartesianFibration e (τH.map P.functor)
  obtain ⟨bZ, hbZ⟩ := IH hYx hec hD' hσ'' h''
  -- Back to `X`.
  obtain ⟨gx, hgx⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId δx)
  have hrelZ := (isSphereHomotopyGroup_iff_isRelativeSphereHomotopyGroup_of_isFinal
    (isFinal_overcategoryVertex_id Px) (hYx.exists_isLimitDiagram_sphere k _) gx j₀ bZ).1 hbZ
  have hδx := (isRelativeSphereHomotopyGroup_iff_of_isRightFibration
    (isRightFibration_simplicialOvercategoryProjection _) (hYx.exists_isLimitDiagram_sphere k)
    gx δx hgx (simplicialOvercategoryProjection_overcategoryVertex δx) j₀ bZ).1 hrelZ
  have hfx := (isRelativeSphereHomotopyGroup_diagonal_iff fx hx hlimx (δ := δx) rfl
    (hX.exists_isLimitDiagram_sphere (k + 1) T1 _) j₀ j _).1 hδx
  have habs := (isSphereHomotopyGroup_iff_isRelativeSphereHomotopyGroup_of_isFinal hT1
    (hX.exists_isLimitDiagram_sphere (k + 1) T1) fx j _).2 hfx
  -- Identify the object with the pullback of `r` along `p`.
  let f''X : Edge (πx.app (op ⦋0⦌) Z) x :=
    (f''.map πx).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex δx)
  have hZX : (sliceMapOfEq πx (overcategoryVertex δx)
      (simplicialOvercategoryProjection_overcategoryVertex δx)).app (op ⦋0⦌)
        (overcategoryVertex f'') = overcategoryVertex f''X :=
    sliceMapOfEq_overcategoryVertex' πx _ rfl
  have hσ''X : IsPullbackSquare (σ'' ≫ πx) :=
    (isPullbackSquare_comp_iff_of_isRightFibration
      (isRightFibration_simplicialOvercategoryProjection _) σ'').2 hσ''
  have h''X := isSquareWithSides_map h'' πx
  have hστ : IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫
      P.morphismSquare (SSet.yonedaEquiv.symm τH.edge)) :=
    (isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare _)
  have hsqτ : IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm τH.edge)) (P.edge s)
      ((τH.map P.functor).map πx) (τH.map πy) (P.edge V) :=
    ⟨P.yonedaEquiv_symm_edge_source τH, P.yonedaEquiv_symm_map_functor τH,
      P.yonedaEquiv_symm_map_projection τH, P.yonedaEquiv_symm_edge_target τH⟩
  let p'' : Edge (πx.app (op ⦋0⦌) (overcategoryVertex δx)) (πy.app (op ⦋0⦌) V) :=
    p.ofEq (simplicialOvercategoryProjection_overcategoryVertex δx).symm
      (simplicialOvercategoryProjection_overcategoryVertex δy).symm
  have hac : homMk (e.map πx) ≫ homMk (P.edge V) = homMk p'' :=
    homMk_comp_of_edge_eq he₀.symm rfl rfl hχ₂
  obtain ⟨σ₁, g₁, hσ₁, h₁⟩ := IsPullbackSquare.exists_paste hσ''X hστ h''X
    hsqτ.swapSelfProduct hac
  let τX : Edge (πy.app (op ⦋0⦌) s) y :=
    (τH.map πy).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex δy)
  have h₁' : IsSquareWithSides σ₁ f''X g₁ p τX := h₁.of_edge_eq rfl rfl rfl rfl
  have hΦy : (sliceMapOfEq πy V (simplicialOvercategoryProjection_overcategoryVertex δy)).app
      (op ⦋0⦌) (overcategoryVertex τH) = overcategoryVertex τX :=
    sliceMapOfEq_overcategoryVertex' πy _ rfl
  let i' : HomotopyCategory.mk (overcategoryVertex τX) ≅ HomotopyCategory.mk (overcategoryVertex r) :=
    eqToIso (congrArg HomotopyCategory.mk hΦy.symm) ≪≫ iy
  obtain ⟨u, hu⟩ : ∃ u : Edge (πy.app (op ⦋0⦌) s) w, homMk u = sliceSourceHom i'.hom :=
    exists_edge_of_homotopyCategory_hom (sliceSourceHom i'.hom)
  have hcomm : homMk u ≫ homMk r = homMk τX := by
    rw [hu]
    exact sliceSourceHom_comp_homMk _
  have huiso : IsIso (homMk u) := by
    rw [hu]
    exact isIso_sliceSourceHom i'
  obtain ⟨iZ⟩ := nonempty_iso_overcategoryVertex_of_isPullbackSquare hσ₁ hσ h₁' h u huiso hcomm
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let iT := eqToIso (congrArg HomotopyCategory.mk hZX) ≪≫ iZ
  obtain ⟨b, hb⟩ : ∃ b : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex f'),
      homMk b = homMk _ ≫ iT.hom := exists_edge_of_homotopyCategory_hom (homMk _ ≫ iT.hom)
  exact ⟨b, IsCotensorComponents.of_iso habs iT hb.symm⟩

omit [X.Quasicategory] hX in
/-- Let `p : x ⟶ y` be `(k + 1)`-connective. Then the pullback along `p` of a homotopy group
`π_k(y)` is a homotopy group `π_k(x)`, for some base point. -/
theorem exists_isSphereHomotopyGroup_of_isNConnective (k : ℕ) :
    ∀ {X : SSet.{u + 1}} [X.Quasicategory], IsInfinityTopos.{u, u + 1} X →
      ∀ {j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌} {x y z w : X _⦋0⦌} {p : Edge x y},
        IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p →
      ∀ {r : Edge w y} {b' : Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex r)},
        IsSphereHomotopyGroup k j b' →
      ∀ {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}, IsPullbackSquare σ →
      ∀ {f' : Edge z x} {g' : Edge z w}, IsSquareWithSides σ f' g' p r →
        ∃ b : Edge (overcategoryVertex (Edge.id x)) (overcategoryVertex f'),
          IsSphereHomotopyGroup k j b := by
  induction k with
  | zero =>
    intro X _ hX j x y z w p hp r b' hb' σ hσ f' g' h
    exact hX.exists_isSphereHomotopyGroup_zero_of_isNConnective hp hb' hσ h
  | succ k ih =>
    intro X _ hX j x y z w p hp r b' hb' σ hσ f' g' h
    exact exists_isSphereHomotopyGroup_succ k ih hX hp hb' hσ h

omit [X.Quasicategory] in
private theorem isNConnective_succ_of_isLocalizationMorphism {n : ℤ} {k : ℕ} (hk : (k : ℤ) ≤ n)
    {x y : X _⦋0⦌} {p : Edge x y}
    (hp : IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm p.edge)) :
    IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
  have : X.Quasicategory := hX.connectivityAmbient.quasicategory
  have h := hX.isNConnective_of_isLocalizationMorphism (by omega) hp
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
    connectivityDegreeOfInt_natCast] at h
  exact h.mono (by exact_mod_cast (show k + 1 ≤ m + 1 by omega))

/-- **HTT Lemma 6.5.1.9.** Let `p : x ⟶ y` be an `n`-truncation of an object `x` of an ∞-topos,
and let `k ≤ n`. Then `π_k(x) ≃ p^* π_k(y)`: if `t` is a homotopy group
`π_k(x)` (HTT Definition 6.5.1.1, for some base point) and the object `r : w ⟶ y` of the slice
over `y` is a homotopy group `π_k(y)`, then `t` is isomorphic to the pullback `f' : z ⟶ x` of `r`
along `p`.

The isomorphism is only shown to exist. It is not identified with the map induced by `p`.

See [HTT, Lemma 6.5.1.9, p. 661](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679). -/
theorem nonempty_iso_pullback_of_isLocalizationMorphism_truncated {n : ℤ} {k : ℕ}
    (hk : (k : ℤ) ≤ n) {j : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌} {x y z w : X _⦋0⦌} {p : Edge x y}
    (hp : IsLocalizationMorphism (truncatedObjectProperty n X) (SSet.yonedaEquiv.symm p.edge))
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsSphereHomotopyGroup k j b)
    {r : Edge w y} {b' : Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex r)}
    (hb' : IsSphereHomotopyGroup k j b')
    {σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X} (hσ : IsPullbackSquare σ) {f' : Edge z x}
    {g' : Edge z w} (h : IsSquareWithSides σ f' g' p r) :
    Nonempty (HomotopyCategory.mk t ≅ HomotopyCategory.mk (overcategoryVertex f')) := by
  obtain ⟨b₁, hb₁⟩ := exists_isSphereHomotopyGroup_of_isNConnective k hX
    (hX.isNConnective_succ_of_isLocalizationMorphism hk hp) hb' hσ h
  obtain ⟨i, -⟩ := hb.exists_iso hb₁
  exact ⟨i⟩

end IsInfinityTopos

end

end HigherToposTheory
