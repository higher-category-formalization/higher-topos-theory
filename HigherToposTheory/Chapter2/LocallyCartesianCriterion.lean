/-
`subsingleton_simplicialOvercategoryFiber_stdSimplex` and
`isTerminalSimplicialOvercategoryFiberStdSimplex` are adapted from
`subsingleton_rightMappingSpace_stdSimplex` and `isTerminal_rightMappingSpace_stdSimplex` in
LeanFormalizations/Quasicategories/RightMappingSpaceStdSimplex.lean.
`isPullback_simplicialOvercategoryFiberChange` follows the proof of
`isPullback_rightMappingSpaceMap` in
LeanFormalizations/Quasicategories/RightMappingSpacePullbacks.lean. The private
`stdSimplex_δ_one_comp_δ_zero`, `stdSimplex_δ_zero_comp_δ_zero` and
`stdSimplex_δ_one_comp_δ_two` reuse the proof of the private `sharedEnd` in
LeanFormalizations/Quasicategories/CartesianTriangleCancellation.lean.
All three files are at 8ee304188d38b22d3972836a7a7f75c9c4a04c41.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.RightFibrationTrivialLiftingCancellation
import LeanFormalizations.Quasicategories.TriangleLongEdgeAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

/-!
# Lemma 2.4.2.7 and Proposition 2.4.2.8

HTT Lemma 2.4.2.7 and Proposition 2.4.2.8 (April 9, 2017, printed pp. 123–124,
[PDF pp. 141–142](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=141)).

`HigherToposTheory.Chapter2.LocallyCartesianFibrations` proves (1) ⇒ (2) ⇒ (3) of Lemma 2.4.2.7
and every implication of Proposition 2.4.2.8 except (2) ⇒ (3). Here we prove (3) ⇒ (1) of
Lemma 2.4.2.7 for every locally Cartesian fibration
(`IsLocallyCartesianFibration.isCartesianEdge_of_forall_long_of_first`). Proposition 2.4.2.8
(2) ⇒ (3) follows, as in the source. We assemble both statements
(`IsLocallyCartesianFibration.isCartesianEdge_tfae`,
`IsLocallyCartesianFibration.isCartesianFibration_tfae`).

## The proof of (3) ⇒ (1)

The hypotheses are stable under base change (`IsLocallyCartesianFibration.of_isPullback`, and
Remark 2.4.1.12 for condition (3)). By `isCartesianEdge_of_forall_stdSimplex` it suffices to
treat `p : X ⟶ Δ[0 + n + 2]` with `f : x' → x` over the final edge. There we use the reduced
form of HTT Proposition 2.4.4.3: `f` is `p`-Cartesian if, for every vertex `z` of `X`, the
comparison `φ_z` of strict fibers over `z` is a homotopy equivalence. The source instead pulls
back along a 2-simplex of `S` given by a vertex of the target of `η`, and shows that the fibers
of the right fibration `η` are contractible. Both arguments reduce to the same calculation.

* The strict overcategory fibers of a standard simplex are terminal or empty
  (`isTerminalSimplicialOvercategoryFiberStdSimplex`,
  `isEmpty_simplicialOvercategoryFiber_stdSimplex`). If `z` lies over the final vertex, both
  sides of `φ_z` are empty. Otherwise `z` lies over a vertex `j ≤ n + 1`, and `φ_z` is a
  trivial Kan fibration exactly when restriction to the target
  `X_{/f} ×_X {z} → X_{/x} ×_X {z}` is one (`trivialKanFibrations_cartesianEdgeFiberSquareTop_iff`).
* Strict overcategory fibers of a pullback are pullbacks
  (`isPullback_simplicialOvercategoryFiberChange`). So restriction to the target over `z` does
  not change under a base change whose fibers over the image of `z` are terminal
  (`trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isPullback`). For a locally Cartesian
  edge `e` and a vertex `z` over the source of `p(e)`, base change along `p(e)` shows that this
  restriction is a trivial Kan fibration
  (`trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge`).
* Following the source, choose a locally Cartesian edge `g : x'' → x'` over `Δ^{j, n+1}` and a
  2-simplex `τ` with `d₂τ = g` and `d₀τ = f`. By (3), `h = d₁τ` is locally Cartesian. Over `z`,
  the source's diagram of trivial fibrations `Y_{/τ} → Y_{/τ|Λ²₁} → Y_{/f}` and
  `Y_{/τ} → Y_{/h} → Y_{/x}` gives `trivialKanFibrations_cartesianEdgeFiberSquareTop_of_triangle`.
  The source concludes because `ζ : Y_{/f} → Y_{/x}` is a right fibration. We use instead that
  a map is a trivial Kan fibration when its composite with a preceding trivial Kan fibration is
  one (the shared `rlp_monomorphisms_of_rlp_precomp`).

The source works with the full simplicial subsets `Y_{/q} ⊆ X_{/q}` spanned by the vertices
over the initial vertex of `Δ²`. We work with the strict fibers over one vertex `z` at a time.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Overcategory fibers of standard simplices -/

section StdSimplexFibers

variable {l m : ℕ}

/-- A diagram `Δ[n] ⋆ Δ[l] ⟶ Δ[m]` is an ordinal map `[n] ⊗ [l] ⟶ [m]`. -/
private theorem exists_stdSimplex_join {n : ℕ} (a : simplicialJoin (Δ[n] : SSet.{u}) Δ[l] ⟶ Δ[m]) :
    ∃ α : ⦋n + l + 1⦌ ⟶ ⦋m⦌, a = (simplicialJoinStdIso n l).hom ≫ stdSimplex.map α :=
  ⟨stdSimplex.fullyFaithful.preimage ((simplicialJoinStdIso n l).inv ≫ a), by
    rw [stdSimplex.fullyFaithful.map_preimage, Iso.hom_inv_id_assoc]⟩

/-- Each degree of a strict overcategory fiber of a standard simplex has at most one
simplex: the join `Δ[n] ⋆ Δ[l]` is the standard simplex `Δ[n + l + 1]`, and an ordinal map out
of `[n] ⊗ [l]` is determined by its restrictions to the two blocks. -/
theorem subsingleton_simplicialOvercategoryFiber_stdSimplex (r : (Δ[l] : SSet.{u}) ⟶ Δ[m])
    (v : (Δ[0] : SSet.{u}) ⟶ Δ[m]) (n : ℕ) :
    Subsingleton ((simplicialOvercategoryFiber r v) _⦋n⦌) := by
  constructor
  intro a b
  apply SSet.yonedaEquiv.symm.injective
  let F := simplicialOvercategoryFiberHomEquiv r v (Δ[n] : SSet.{u})
  apply F.injective
  apply Subtype.ext
  let f := F (SSet.yonedaEquiv.symm a)
  let g := F (SSet.yonedaEquiv.symm b)
  obtain ⟨α, hα⟩ := exists_stdSimplex_join f.val
  obtain ⟨β, hβ⟩ := exists_stdSimplex_join g.val
  change f.val = g.val
  rw [hα, hβ]
  congr 1
  apply congrArg stdSimplex.map
  apply AugmentedSimplexCategory.tensorObj_hom_ext
    (x := WithInitial.of ⦋n⦌) (y := WithInitial.of ⦋l⦌) (z := WithInitial.of ⦋m⦌) α β
  · change AugmentedSimplexCategory.inl' ⦋n⦌ ⦋l⦌ ≫ α = AugmentedSimplexCategory.inl' ⦋n⦌ ⦋l⦌ ≫ β
    apply stdSimplex.map_injective
    rw [Functor.map_comp, Functor.map_comp, ← simplicialJoinStdIso_inl, Category.assoc,
      Category.assoc, ← hα, ← hβ, f.property.1, g.property.1]
  · change AugmentedSimplexCategory.inr' ⦋n⦌ ⦋l⦌ ≫ α = AugmentedSimplexCategory.inr' ⦋n⦌ ⦋l⦌ ≫ β
    apply stdSimplex.map_injective
    rw [Functor.map_comp, Functor.map_comp, ← simplicialJoinStdIso_inr, Category.assoc,
      Category.assoc, ← hα, ← hβ, f.property.2, g.property.2]

private theorem inl'_le_inr' (x y : SimplexCategory) (i : Fin (x.len + 1)) (j : Fin (y.len + 1)) :
    (AugmentedSimplexCategory.inl' x y).toOrderHom i ≤
      (AugmentedSimplexCategory.inr' x y).toOrderHom j := by
  rw [AugmentedSimplexCategory.inl'_eval, AugmentedSimplexCategory.inr'_eval, Fin.le_def]
  simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- If the strict overcategory fiber `Δ[m]_{/r} ×_{Δ[m]} {v}` has a vertex, then `v` lies
below the initial vertex of `r`. -/
theorem le_of_simplicialOvercategoryFiber_stdSimplex (r : (Δ[l] : SSet.{u}) ⟶ Δ[m])
    (v : (Δ[0] : SSet.{u}) ⟶ Δ[m]) (x : (simplicialOvercategoryFiber r v) _⦋0⦌) :
    SSet.yonedaEquiv v 0 ≤ SSet.yonedaEquiv r 0 := by
  let a := simplicialOvercategoryFiberHomEquiv r v (Δ[0] : SSet.{u}) (SSet.yonedaEquiv.symm x)
  obtain ⟨α, hα⟩ := exists_stdSimplex_join a.val
  have h₁ : v = stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋l⦌ ≫ α) := by
    rw [Functor.map_comp, ← simplicialJoinStdIso_inl, Category.assoc, ← hα, a.property.1,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      Category.id_comp]
  have h₂ : r = stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋l⦌ ≫ α) := by
    rw [Functor.map_comp, ← simplicialJoinStdIso_inr, Category.assoc, ← hα, a.property.2]
  rw [h₁, h₂]
  exact α.toOrderHom.monotone (inl'_le_inr' _ _ _ _)

/-- The strict overcategory fiber `Δ[m]_{/r} ×_{Δ[m]} {v}` has no vertex if `v` lies above the
initial vertex of `r`. -/
theorem isEmpty_simplicialOvercategoryFiber_stdSimplex (r : (Δ[l] : SSet.{u}) ⟶ Δ[m])
    (v : (Δ[0] : SSet.{u}) ⟶ Δ[m]) (h : SSet.yonedaEquiv r 0 < SSet.yonedaEquiv v 0) :
    IsEmpty ((simplicialOvercategoryFiber r v) _⦋0⦌) :=
  ⟨fun x ↦ (le_of_simplicialOvercategoryFiber_stdSimplex r v x).not_gt h⟩

/-- The strict overcategory fiber `Δ[m]_{/r} ×_{Δ[m]} {v}` has a vertex if `v` lies below the
initial vertex of `r`: the ordinal map `[0] ⊗ [l] ⟶ [m]` sending the cone point to `v`. -/
theorem nonempty_simplicialOvercategoryFiber_stdSimplex (r : (Δ[l] : SSet.{u}) ⟶ Δ[m])
    (v : (Δ[0] : SSet.{u}) ⟶ Δ[m]) (h : SSet.yonedaEquiv v 0 ≤ SSet.yonedaEquiv r 0) :
    Nonempty ((simplicialOvercategoryFiber r v) _⦋0⦌) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ⦋l⦌ ⟶ ⦋m⦌, stdSimplex.map ρ = r :=
    ⟨stdSimplex.fullyFaithful.preimage r, stdSimplex.fullyFaithful.map_preimage r⟩
  obtain ⟨ι, rfl⟩ : ∃ ι : ⦋0⦌ ⟶ ⦋m⦌, stdSimplex.map ι = v :=
    ⟨stdSimplex.fullyFaithful.preimage v, stdSimplex.fullyFaithful.map_preimage v⟩
  change ι.toOrderHom 0 ≤ ρ.toOrderHom 0 at h
  let α : ⦋0 + l + 1⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom
    { toFun := fun j ↦ if hj : j.val = 0 then ι.toOrderHom 0
        else ρ.toOrderHom ⟨j.val - 1, by have := j.isLt; dsimp at this ⊢; omega⟩
      monotone' := fun j k hjk ↦ by
        rw [Fin.le_def] at hjk
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact h.trans (ρ.toOrderHom.monotone (Fin.zero_le _))
        · omega
        · exact ρ.toOrderHom.monotone (by rw [Fin.le_def]; dsimp only; omega) }
  have hl : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋l⦌ ≫ α = ι := by
    ext j : 3
    change α.toOrderHom ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋l⦌).toOrderHom j) = ι.toOrderHom j
    have hj : ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋l⦌).toOrderHom j).val = 0 := by
      rw [AugmentedSimplexCategory.inl'_eval]
      simp only [Fin.val_cast, Fin.val_castAdd]
      exact Nat.lt_one_iff.1 j.isLt
    change (if h : _ = 0 then _ else _) = _
    rw [dite_eq_left hj, show j = 0 from Subsingleton.elim (α := Fin 1) _ _]
  have hr : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋l⦌ ≫ α = ρ := by
    ext j : 3
    change α.toOrderHom ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋l⦌).toOrderHom j) = ρ.toOrderHom j
    have hj : ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋l⦌).toOrderHom j).val = j.val + 1 := by
      rw [AugmentedSimplexCategory.inr'_eval]
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    change (if h : _ = 0 then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false (by rw [hj]; omega))]
    congr 1
    ext
    simp [hj]
  let e := simplicialJoinStdIso.{u} 0 l
  refine ⟨SSet.yonedaEquiv ((simplicialOvercategoryFiberHomEquiv _ _ _).symm
    ⟨e.hom ≫ stdSimplex.map α, ?_, ?_⟩)⟩
  · rw [← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp, hl,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      Category.id_comp]
  · rw [← Category.assoc, simplicialJoinStdIso_inr, ← Functor.map_comp, hr]

/-- The strict overcategory fiber `Δ[m]_{/r} ×_{Δ[m]} {v}` is terminal if `v` lies below the
initial vertex of `r`. -/
def isTerminalSimplicialOvercategoryFiberStdSimplex (r : (Δ[l] : SSet.{u}) ⟶ Δ[m])
    (v : (Δ[0] : SSet.{u}) ⟶ Δ[m]) (h : SSet.yonedaEquiv v 0 ≤ SSet.yonedaEquiv r 0) :
    IsTerminal (simplicialOvercategoryFiber r v) := by
  let x := (nonempty_simplicialOvercategoryFiber_stdSimplex r v h).some
  refine IsTerminal.ofUniqueHom (fun _ ↦ SSet.const x) (fun T f ↦ ?_)
  refine NatTrans.ext (funext fun d ↦ ?_)
  obtain ⟨⟨n⟩⟩ := d
  exact ConcreteCategory.hom_ext _ _ fun z ↦
    (subsingleton_simplicialOvercategoryFiber_stdSimplex r v n).elim _ _

end StdSimplexFibers

/-! ### Strict overcategory fibers of a pullback -/

section FiberPullbacks

/-- Changing only the ambient simplicial set acts on probes of strict fibers by
postcomposition. -/
theorem simplicialOvercategoryFiberHomEquiv_change_id {K C D T : SSet.{u}} (p : K ⟶ C)
    {r : K ⟶ D} (q : C ⟶ D) (h : 𝟙 K ≫ p ≫ q = r) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (f : T ⟶ simplicialOvercategoryFiber p x) :
    (simplicialOvercategoryFiberHomEquiv r (x ≫ q) T
        (f ≫ simplicialOvercategoryFiberChange p (𝟙 K) q h x)).val =
      (simplicialOvercategoryFiberHomEquiv p x T f).val ≫ q := by
  rw [simplicialOvercategoryFiberHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Strict overcategory fibers of a pullback are pullbacks. For a pullback square
`P = X ×_S T`, a diagram `r : K ⟶ P` and a vertex `z` of `P`, the fiber
`P_{/r} ×_P {z}` is the pullback of `X_{/r} ×_X {z}` and `T_{/r} ×_T {z}` over
`S_{/r} ×_S {z}`. A probe of the pullback is a pair of compatible join extensions, which
glue in `P`. The diagrams `rX`, `rT` and `rS` are the images of `r`. -/
theorem isPullback_simplicialOvercategoryFiberChange {K P X T S : SSet.{u}}
    {a : P ⟶ X} {b : P ⟶ T} {p : X ⟶ S} {k : T ⟶ S} (h : IsPullback a b p k)
    (r : K ⟶ P) {rX : K ⟶ X} {rT : K ⟶ T} {rS : K ⟶ S}
    (hX : 𝟙 K ≫ r ≫ a = rX) (hT : 𝟙 K ≫ r ≫ b = rT) (hXS : 𝟙 K ≫ rX ≫ p = rS)
    (hTS : 𝟙 K ≫ rT ≫ k = rS) (z : (Δ[0] : SSet.{u}) ⟶ P) :
    IsPullback (simplicialOvercategoryFiberChange r (𝟙 K) a hX z)
      (simplicialOvercategoryFiberChange r (𝟙 K) b hT z)
      (simplicialOvercategoryFiberChange rX (𝟙 K) p hXS (z ≫ a))
      (simplicialOvercategoryFiberChange rT (𝟙 K) k hTS (z ≫ b) ≫
        (simplicialOvercategoryFiberCongr rfl
          (by rw [Category.assoc, Category.assoc, h.w])).hom) := by
  let cX := simplicialOvercategoryFiberChange r (𝟙 K) a hX z
  let cT := simplicialOvercategoryFiberChange r (𝟙 K) b hT z
  let cXS := simplicialOvercategoryFiberChange rX (𝟙 K) p hXS (z ≫ a)
  let cTS := simplicialOvercategoryFiberChange rT (𝟙 K) k hTS (z ≫ b)
  let γ := (simplicialOvercategoryFiberCongr (K := K) (C := S) (rfl : rS = rS)
    (show (z ≫ b) ≫ k = (z ≫ a) ≫ p by rw [Category.assoc, Category.assoc, h.w])).hom
  have hTS' {W : SSet.{u}} (φ : W ⟶ simplicialOvercategoryFiber rT (z ≫ b)) :
      (simplicialOvercategoryFiberHomEquiv rS ((z ≫ a) ≫ p) W (φ ≫ cTS ≫ γ)).val =
        (simplicialOvercategoryFiberHomEquiv rT (z ≫ b) W φ).val ≫ k := by
    rw [← Category.assoc φ cTS γ, simplicialOvercategoryFiberHomEquiv_congr_hom,
      simplicialOvercategoryFiberHomEquiv_change_id]
  have condition : cX ≫ cXS = cT ≫ cTS ≫ γ := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_change_id, hTS']
    have hX₁ := simplicialOvercategoryFiberHomEquiv_change_id r a hX z (𝟙 _)
    have hT₁ := simplicialOvercategoryFiberHomEquiv_change_id r b hT z (𝟙 _)
    rw [Category.id_comp] at hX₁ hT₁
    rw [hX₁, hT₁, Category.assoc, Category.assoc, h.w]
  refine IsPullback.of_isLimit' ⟨condition⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  let W := s.pt
  let lX := simplicialOvercategoryFiberHomEquiv rX (z ≫ a) W s.fst
  let lT := simplicialOvercategoryFiberHomEquiv rT (z ≫ b) W s.snd
  have agree : lX.val ≫ p = lT.val ≫ k := by
    have hs := congrArg (fun φ ↦ (simplicialOvercategoryFiberHomEquiv rS ((z ≫ a) ≫ p) W φ).val)
      s.condition
    rw [simplicialOvercategoryFiberHomEquiv_change_id, hTS'] at hs
    exact hs
  let l := h.lift lX.val lT.val agree
  have hinl : simplicialJoinInl W K ≫ l = stdSimplex.isTerminalObj₀.from W ≫ z := by
    apply h.hom_ext
    · rw [Category.assoc, h.lift_fst, lX.property.1, Category.assoc]
    · rw [Category.assoc, h.lift_snd, lT.property.1, Category.assoc]
  have hinr : simplicialJoinInr W K ≫ l = r := by
    apply h.hom_ext
    · rw [Category.assoc, h.lift_fst, lX.property.2, ← hX, Category.id_comp]
    · rw [Category.assoc, h.lift_snd, lT.property.2, ← hT, Category.id_comp]
  let lift := (simplicialOvercategoryFiberHomEquiv r z W).symm ⟨l, hinl, hinr⟩
  have hlift : (simplicialOvercategoryFiberHomEquiv r z W lift).val = l := by
    simp only [lift, Equiv.apply_symm_apply]
  have liftX : lift ≫ cX = s.fst := by
    apply (simplicialOvercategoryFiberHomEquiv rX (z ≫ a) W).injective
    apply Subtype.ext
    rw [simplicialOvercategoryFiberHomEquiv_change_id, hlift, h.lift_fst]
  have liftT : lift ≫ cT = s.snd := by
    apply (simplicialOvercategoryFiberHomEquiv rT (z ≫ b) W).injective
    apply Subtype.ext
    rw [simplicialOvercategoryFiberHomEquiv_change_id, hlift, h.lift_snd]
  refine ⟨lift, liftX, liftT, fun {m} hmX hmT ↦ ?_⟩
  apply (simplicialOvercategoryFiberHomEquiv r z W).injective
  apply Subtype.ext
  rw [hlift]
  apply h.hom_ext
  · rw [h.lift_fst, ← simplicialOvercategoryFiberHomEquiv_change_id r a hX z m]
    exact congrArg (fun φ ↦ (simplicialOvercategoryFiberHomEquiv rX (z ≫ a) W φ).val) hmX
  · rw [h.lift_snd, ← simplicialOvercategoryFiberHomEquiv_change_id r b hT z m]
    exact congrArg (fun φ ↦ (simplicialOvercategoryFiberHomEquiv rT (z ≫ b) W φ).val) hmT

/-- Restriction of a strict fiber, on its universal probe. -/
theorem simplicialOvercategoryFiberHomEquiv_restrict_self {A B C : SSet.{u}} {p : B ⟶ C}
    {r : A ⟶ C} (i : A ⟶ B) (hi : i ≫ p = r) (x : (Δ[0] : SSet.{u}) ⟶ C) :
    (simplicialOvercategoryFiberHomEquiv r x _ (simplicialOvercategoryFiberRestrict i hi x)).val =
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ i) ≫
        (simplicialOvercategoryFiberHomEquiv p x _ (𝟙 _)).val := by
  simpa only [Category.id_comp] using simplicialOvercategoryFiberHomEquiv_restrict i hi x (𝟙 _)

/-- Restriction to the target commutes with a change of ambient simplicial set. -/
theorem cartesianEdgeFiberSquareTop_comp_simplicialOvercategoryFiberChange {X' X : SSet.{u}}
    (a : X' ⟶ X) (e : (Δ[1] : SSet.{u}) ⟶ X') (z : (Δ[0] : SSet.{u}) ⟶ X') :
    cartesianEdgeFiberSquareTop e z ≫
        simplicialOvercategoryFiberChange (stdSimplex.δ (0 : Fin 2) ≫ e) (𝟙 _) a
          (r := stdSimplex.δ (0 : Fin 2) ≫ e ≫ a) (by simp) z =
      simplicialOvercategoryFiberChange e (𝟙 _) a (Category.id_comp _) z ≫
        cartesianEdgeFiberSquareTop (e ≫ a) (z ≫ a) := by
  apply simplicialOvercategoryFiber_hom_ext
  have hr := simplicialOvercategoryFiberHomEquiv_restrict (p := e)
    (r := stdSimplex.δ (0 : Fin 2) ≫ e) (stdSimplex.δ 0) rfl z (𝟙 _)
  have hc := simplicialOvercategoryFiberHomEquiv_change_id e a (Category.id_comp _) z (𝟙 _)
  rw [Category.id_comp] at hr hc
  rw [simplicialOvercategoryFiberHomEquiv_change_id, simplicialOvercategoryFiberHomEquiv_restrict,
    hr, hc, Category.assoc]

/-- Let `X' = X ×_S S'` be a pullback, `e` an edge and `z` a vertex of `X'`. Suppose that
restriction `X'_{/e} ×_{X'} {z} → X'_{/e(1)} ×_{X'} {z}` to the target is a trivial Kan fibration,
and that the strict fibers of `S'` and `S` over the images of `z`, for the images of `e` and
`e(1)`, are terminal. Then restriction to the target is a trivial Kan fibration for the images of
`e` and `z` in `X`: by `isPullback_simplicialOvercategoryFiberChange`, the change of ambient
simplicial set is an isomorphism on both strict fibers. -/
theorem trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isPullback {X' X S' S : SSet.{u}}
    {a : X' ⟶ X} {q' : X' ⟶ S'} {q : X ⟶ S} {k : S' ⟶ S} (h : IsPullback a q' q k)
    (e : (Δ[1] : SSet.{u}) ⟶ X') (z : (Δ[0] : SSet.{u}) ⟶ X')
    (h₁ : IsTerminal (simplicialOvercategoryFiber (e ≫ q') (z ≫ q')))
    (h₁' : IsTerminal (simplicialOvercategoryFiber (e ≫ a ≫ q) ((z ≫ q') ≫ k)))
    (h₀ : IsTerminal (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e ≫ q') (z ≫ q')))
    (h₀' : IsTerminal
      (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e ≫ a ≫ q) ((z ≫ q') ≫ k)))
    (he : trivialKanFibrations (cartesianEdgeFiberSquareTop e z)) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop (e ≫ a) (z ≫ a)) := by
  have pb₁ := isPullback_simplicialOvercategoryFiberChange h e (rX := e ≫ a) (rT := e ≫ q')
    (rS := e ≫ a ≫ q) (Category.id_comp _) (Category.id_comp _) (by simp)
    (by simp [h.w]) z
  have pb₀ := isPullback_simplicialOvercategoryFiberChange h (stdSimplex.δ (0 : Fin 2) ≫ e)
    (rX := stdSimplex.δ (0 : Fin 2) ≫ e ≫ a) (rT := stdSimplex.δ (0 : Fin 2) ≫ e ≫ q')
    (rS := stdSimplex.δ (0 : Fin 2) ≫ e ≫ a ≫ q) (by simp) (by simp) (by simp)
    (by simp [h.w]) z
  have := isIso_of_isTerminal h₁ h₁' (simplicialOvercategoryFiberChange (e ≫ q') (𝟙 _) k
    (r := e ≫ a ≫ q) (by simp [h.w]) (z ≫ q'))
  have := isIso_of_isTerminal h₀ h₀' (simplicialOvercategoryFiberChange
    (stdSimplex.δ (0 : Fin 2) ≫ e ≫ q') (𝟙 _) k (r := stdSimplex.δ (0 : Fin 2) ≫ e ≫ a ≫ q)
    (by simp [h.w]) (z ≫ q'))
  have := pb₁.isIso_fst_of_isIso
  have := pb₀.isIso_fst_of_isIso
  have w := cartesianEdgeFiberSquareTop_comp_simplicialOvercategoryFiberChange a e z
  rw [← IsIso.inv_comp_eq] at w
  rw [← w]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (trivialKanFibrations.comp_mem _ _ he (trivialKanFibrations.of_isIso _))

end FiberPullbacks

/-! ### Restriction to the target and the comparison of Definition 2.4.1.1 -/

section TargetRestriction

open LeanFormalizations.Quasicategories (leftAnodyneExtensions
  leftAnodyneExtensions_longEdgeTwoSimplex leftHornInclusions
  rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne rlp_monomorphisms_of_rlp_precomp)

/-- When the restriction `D_{/p(f)} ×_D {p(x)} → D_{/p(y)} ×_D {p(x)}` in the base is an
isomorphism, the comparison `φ_x` of HTT Proposition 2.4.4.3 is a trivial Kan fibration
exactly when the restriction `C_{/f} ×_C {x} → C_{/y} ×_C {x}` to the target `y` is. -/
theorem trivialKanFibrations_cartesianEdgeFiberSquareTop_iff {C D : SSet.{u}} (p : C ⟶ D)
    (f : (Δ[1] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    [IsIso (cartesianEdgeFiberSquareBottom p f x)] :
    trivialKanFibrations (cartesianEdgeFiberSquareTop f x) ↔
      trivialKanFibrations (cartesianEdgeFiberComparison p f x) := by
  have : IsIso (pullback.fst (cartesianEdgeFiberSquareRight p f x)
      (cartesianEdgeFiberSquareBottom p f x)) :=
    (IsPullback.of_hasPullback _ _).isIso_fst_of_isIso
  have := isIso_cartesianEdgeFiberPullbackComparison p f x
  have e : cartesianEdgeFiberSquareTop f x = cartesianEdgeFiberComparison p f x ≫
      cartesianEdgeFiberPullbackComparison p f x ≫ pullback.fst _ _ := by
    rw [cartesianEdgeFiberComparison_comp_pullbackComparison_assoc, pullback.lift_fst]
  rw [e]
  exact MorphismProperty.cancel_right_of_respectsIso _ _ _

/-- Over a fixed vertex, restriction of a strict overcategory fiber along a left anodyne map
of diagrams in a quasicategory is a trivial Kan fibration. -/
theorem trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
    {A B C : SSet.{u}} [C.Quasicategory] (k : A ⟶ B)
    (hk : leftAnodyneExtensions k) (σ : B ⟶ C)
    (x : (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialOvercategoryFiberRestrict (p := σ) (r := k ≫ σ) k rfl x) := by
  have hR : trivialKanFibrations (simplicialOvercategoryRestrict (p := σ) (r := k ≫ σ) k rfl) := by
    have h := rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne k hk σ
    rw [SSet.rlp_monomorphisms] at h
    exact (trivialKanFibrations.arrow_mk_iso_iff
      (Arrow.isoMk (simplicialOvercategoryIsoShared σ) (simplicialOvercategoryIsoShared (k ≫ σ))
        (simplicialOvercategoryRestrict_isoShared k σ).symm)).2 h
  have outer : IsPullback
      (simplicialOvercategoryFiberRestrict k rfl x ≫
        pullback.snd (simplicialOvercategoryProjection (k ≫ σ)) x)
      (pullback.fst (simplicialOvercategoryProjection σ) x) x
      (simplicialOvercategoryRestrict k rfl ≫ simplicialOvercategoryProjection (k ≫ σ)) := by
    rw [simplicialOvercategoryFiberRestrict_snd, simplicialOvercategoryRestrict_projection]
    exact (IsPullback.of_hasPullback (simplicialOvercategoryProjection σ) x).flip
  have hp := outer.of_right (simplicialOvercategoryFiberRestrict_fst k rfl x)
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection (k ≫ σ)) x).flip
  exact trivialKanFibrations.of_isPullback hp.flip hR

private theorem stdSimplex_δ_one_comp_δ_zero :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  simpa only [CosimplicialObject.δ, Functor.map_comp] using
    congrArg stdSimplex.{u}.map (by decide :
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3))

private theorem stdSimplex_δ_zero_comp_δ_zero :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
  simpa only [CosimplicialObject.δ, Functor.map_comp] using
    congrArg stdSimplex.{u}.map (by decide :
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))

/-- A cancellation property for maps out of a fixed vertex `x` of a quasicategory. Let `σ`
be a 2-simplex with edges `g = d₂σ`, `f = d₀σ` and `h = d₁σ`. If restriction to the target is
a trivial Kan fibration on the strict fibers over `x` for `g` and `h`, then it is one for `f`.

This is the argument at the end of the source proof of HTT Lemma 2.4.2.7. Restriction from
`σ` to the inner horn `Λ²₁` and to `h` are trivial Kan fibrations, as both inclusions are left
anodyne. Restriction from the horn to `f` is a base change of restriction from `g` to its
target. Composing to the final vertex, both routes agree, so the remaining factor `ζ` is a
trivial Kan fibration as well. -/
theorem trivialKanFibrations_cartesianEdgeFiberSquareTop_of_triangle {C : SSet.{u}}
    [C.Quasicategory] (σ : (Δ[2] : SSet.{u}) ⟶ C) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (h₂ : trivialKanFibrations (cartesianEdgeFiberSquareTop (stdSimplex.δ 2 ≫ σ) x))
    (h₁ : trivialKanFibrations (cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x)) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x) := by
  have hLong := trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
    (stdSimplex.δ (1 : Fin 3)) leftAnodyneExtensions_longEdgeTwoSimplex σ x
  have hHorn := trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
    (horn 2 (1 : Fin 3)).ι (fun _ _ _ hf ↦
      hf _ (leftHornInclusions.intro 1 (by decide))) σ x
  have ha : horn₂₁.ι₀₁ ≫ (horn 2 (1 : Fin 3)).ι ≫ σ = stdSimplex.δ 2 ≫ σ := by
    rw [← Category.assoc, horn.ι_ι]
  have hb : horn₂₁.ι₁₂ ≫ (horn 2 (1 : Fin 3)).ι ≫ σ = stdSimplex.δ 0 ≫ σ := by
    rw [← Category.assoc, horn.ι_ι]
  have hj : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ 0 ≫ σ =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 2 ≫ σ := by
    rw [← Category.assoc, stdSimplex_δ_one_comp_δ_zero, Category.assoc]
  have sq := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout horn₂₁.isPushout
    ha hb rfl hj x
  have hLast := trivialKanFibrations.of_isPullback sq h₂
  have hr : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 1 ≫ σ =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ 0 ≫ σ := by
    rw [← Category.assoc, ← stdSimplex_δ_zero_comp_δ_zero, Category.assoc]
  let γ := (simplicialOvercategoryFiberCongr hr (rfl : x = x)).hom
  have key : (simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι rfl x ≫
      simplicialOvercategoryFiberRestrict horn₂₁.ι₁₂ hb x) ≫
        cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x =
      simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 3)) rfl x ≫
        cartesianEdgeFiberSquareTop (stdSimplex.δ 1 ≫ σ) x ≫ γ := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [← Category.assoc _ _ γ, simplicialOvercategoryFiberHomEquiv_congr_hom]
    simp only [simplicialOvercategoryFiberHomEquiv_restrict,
      simplicialOvercategoryFiberHomEquiv_restrict_self, ← Category.assoc,
      ← Functor.map_comp, prod_comp, Category.id_comp]
    have e : (stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₁₂) ≫ (horn 2 (1 : Fin 3)).ι =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
      rw [Category.assoc, horn.ι_ι, stdSimplex_δ_zero_comp_δ_zero]
    rw [e]
  have hcomp : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι rfl x ≫
        simplicialOvercategoryFiberRestrict horn₂₁.ι₁₂ hb x) :=
    trivialKanFibrations.comp_mem _ _ hHorn hLast
  have htot : trivialKanFibrations ((simplicialOvercategoryFiberRestrict (horn 2 (1 : Fin 3)).ι
      rfl x ≫ simplicialOvercategoryFiberRestrict horn₂₁.ι₁₂ hb x) ≫
        cartesianEdgeFiberSquareTop (stdSimplex.δ 0 ≫ σ) x) := by
    rw [key]
    exact trivialKanFibrations.comp_mem _ _ hLong
      (trivialKanFibrations.comp_mem _ _ h₁ (trivialKanFibrations.of_isIso _))
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hcomp htot ⊢
  exact rlp_monomorphisms_of_rlp_precomp _ _ hcomp htot

end TargetRestriction

/-! ### Lemma 2.4.2.7 over a standard simplex -/

section StdSimplexBase

private theorem stdSimplex_δ_one_comp_δ_two :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
  simpa only [CosimplicialObject.δ, Functor.map_comp] using
    congrArg stdSimplex.{u}.map (by decide :
      SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3))

private theorem stdSimplex_vertex_ext {m : ℕ} {x y : (Δ[0] : SSet.{u}) ⟶ Δ[m]}
    (h : SSet.yonedaEquiv x 0 = SSet.yonedaEquiv y 0) : x = y := by
  apply SSet.yonedaEquiv.injective
  exact stdSimplex.ext _ _ fun i ↦ by fin_cases i; exact h

private theorem yonedaEquiv_stdSimplex_map_comp {k l m : ℕ} (φ : ⦋k⦌ ⟶ ⦋l⦌)
    (c : (Δ[l] : SSet.{u}) ⟶ Δ[m]) (i : Fin (k + 1)) :
    SSet.yonedaEquiv (stdSimplex.map φ ≫ c) i = SSet.yonedaEquiv c (φ.toOrderHom i) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ : ⦋l⦌ ⟶ ⦋m⦌, stdSimplex.map ρ = c :=
    ⟨stdSimplex.fullyFaithful.preimage c, stdSimplex.fullyFaithful.map_preimage c⟩
  rw [← Functor.map_comp]
  rfl

private theorem yonedaEquiv_δ_one_comp {m : ℕ} (c : (Δ[1] : SSet.{u}) ⟶ Δ[m]) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ c) 0 = SSet.yonedaEquiv c 0 :=
  yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ 1) c 0

private theorem yonedaEquiv_δ_zero_comp {m : ℕ} (c : (Δ[1] : SSet.{u}) ⟶ Δ[m]) :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ c) 0 = SSet.yonedaEquiv c 1 :=
  yonedaEquiv_stdSimplex_map_comp (SimplexCategory.δ 0) c 0

/-- Let `q : Y ⟶ Δ[m]` be a map and `e` a locally `q`-Cartesian edge, and let `z` be a vertex
over the source of `q(e)`. Then restriction `Y_{/e} ×_Y {z} → Y_{/e(1)} ×_Y {z}` to the target
is a trivial Kan fibration. In the base change `Y ×_{Δ[m]} Δ¹` along `q(e)` the lift of `e` is
Cartesian, and the strict overcategory fibers of `Δ¹` and `Δ[m]` over the images of `z` are
terminal. So the restriction is a trivial Kan fibration in the base change, and the strict
fibers do not change under the base change (`isPullback_simplicialOvercategoryFiberChange`). -/
theorem trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge
    {Y : SSet.{u}} {m : ℕ} (q : Y ⟶ Δ[m]) {e : (Δ[1] : SSet.{u}) ⟶ Y}
    (he : IsLocallyCartesianEdge q e) (z : (Δ[0] : SSet.{u}) ⟶ Y)
    (hz : z ≫ q = stdSimplex.δ (1 : Fin 2) ≫ e ≫ q) :
    trivialKanFibrations (cartesianEdgeFiberSquareTop e z) := by
  let e' := locallyCartesianEdgeLift q e
  let q' := pullback.snd q (e ≫ q)
  let z' : (Δ[0] : SSet.{u}) ⟶ pullback q (e ≫ q) := pullback.lift z (stdSimplex.δ 1) hz
  have he'' : e' ≫ pullback.fst q (e ≫ q) ≫ q = e ≫ q := by
    rw [← Category.assoc, pullback.lift_fst]
  have hz' : z' ≫ q' = stdSimplex.δ 1 := pullback.lift_snd _ _ _
  have v₀ : SSet.yonedaEquiv (z' ≫ q') 0 = 0 := by
    rw [hz', ← Category.comp_id (stdSimplex.δ (1 : Fin 2)), yonedaEquiv_δ_one_comp]
    rfl
  have v₁ : SSet.yonedaEquiv ((z' ≫ q') ≫ e ≫ q) 0 = SSet.yonedaEquiv (e ≫ q) 0 := by
    rw [hz', yonedaEquiv_δ_one_comp]
  let T₁ := isTerminalSimplicialOvercategoryFiberStdSimplex (e' ≫ q') (z' ≫ q')
    (by rw [v₀]; exact Fin.zero_le _)
  let T₀ := isTerminalSimplicialOvercategoryFiberStdSimplex
    (stdSimplex.δ (0 : Fin 2) ≫ e' ≫ q') (z' ≫ q') (by rw [v₀]; exact Fin.zero_le _)
  let T₁' := isTerminalSimplicialOvercategoryFiberStdSimplex
    (e' ≫ pullback.fst q (e ≫ q) ≫ q) ((z' ≫ q') ≫ e ≫ q) (by rw [v₁, he''])
  let T₀' := isTerminalSimplicialOvercategoryFiberStdSimplex
    (stdSimplex.δ (0 : Fin 2) ≫ e' ≫ pullback.fst q (e ≫ q) ≫ q) ((z' ≫ q') ≫ e ≫ q)
    (by
      rw [v₁, he'', yonedaEquiv_δ_zero_comp]
      exact stdSimplex.monotone_apply _ (by decide))
  have : IsIso (cartesianEdgeFiberSquareBottom q' e' z') := isIso_of_isTerminal T₁ T₀ _
  have htop : trivialKanFibrations (cartesianEdgeFiberSquareTop e' z') :=
    (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff q' e' z').2
      (trivialKanFibrations_cartesianEdgeFiberComparison he z')
  have key := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isPullback
    (IsPullback.of_hasPullback q (e ≫ q)) e' z' T₁ T₁' T₀ T₀' htop
  rwa [pullback.lift_fst, pullback.lift_fst] at key

private theorem isIso_of_isEmpty_zero {A B : SSet.{u}} (φ : A ⟶ B) (hA : IsEmpty (A _⦋0⦌))
    (hB : IsEmpty (B _⦋0⦌)) : IsIso φ := by
  exact isIso_of_isInitial
    (SSet.isInitialOfNotNonempty (X := A) (fun ⟨x⟩ ↦ hA.false x))
    (SSet.isInitialOfNotNonempty (X := B) (fun ⟨x⟩ ↦ hB.false x)) φ

/-- HTT Lemma 2.4.2.7, (3) ⇒ (1), over a standard simplex. Let `q : Y ⟶ Δ[0 + n + 2]` be a
locally Cartesian fibration and `f` an edge over the final edge `Δ^{n+1, n+2}` which satisfies
condition (3). Then `f` is `q`-Cartesian.

By HTT Proposition 2.4.4.3 it suffices that the comparison `φ_z` is a trivial Kan fibration on
the strict fibers over every vertex `z` of `Y`. If `z` lies over the final vertex, both fibers
are empty. Otherwise `z` lies over some `j ≤ n + 1`, and the strict overcategory fibers of
`Δ[0 + n + 2]` over `j` are terminal. Then `φ_z` is a trivial Kan fibration exactly when
restriction `Y_{/f} ×_Y {z} → Y_{/x} ×_Y {z}` to the target `x` of `f` is one. Following the
source, choose a locally Cartesian edge `g : x'' → x'` over `Δ^{j, n+1}` and a 2-simplex `τ` with
`d₂τ = g` and `d₀τ = f`. Condition (3) makes `h = d₁τ` locally Cartesian.
Restriction to the target is a trivial Kan fibration over `z` for `g` and `h`, which start over
`j`, and hence for `f` by the argument with the inner horn `Λ²₁`. -/
theorem isCartesianEdge_of_forall_long_of_first_stdSimplex {Y : SSet.{u}} {n : ℕ}
    (q : Y ⟶ Δ[0 + n + 2]) (hq : IsLocallyCartesianFibration q)
    {f : (Δ[1] : SSet.{u}) ⟶ Y} (hf : f ≫ q = stdSimplexLastEdge n)
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ Y, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge q (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge q (stdSimplex.δ 1 ≫ σ)) :
    IsCartesianEdge q f := by
  have := hq.innerFibration
  have : Y.Quasicategory := SSet.quasicategory_of_innerFibration q
  have hf₀ : SSet.yonedaEquiv (f ≫ q) 0 = (Fin.last (0 + n + 1)).castSucc := by
    rw [hf, stdSimplexLastEdge_eq]
    rfl
  have hf₁ : SSet.yonedaEquiv (f ≫ q) 1 = Fin.last (0 + n + 2) := by
    rw [hf, stdSimplexLastEdge_eq]
    rfl
  refine (isPCartesianEdge_iff_hasSimplicialHomotopyInverse_cartesianEdgeFiberComparison q f).2
    fun z ↦ ?_
  suffices hz : trivialKanFibrations (cartesianEdgeFiberComparison q f z) by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hz
    exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hz
  rcases (Fin.le_last (SSet.yonedaEquiv (z ≫ q) 0)).lt_or_eq with hlt | heq
  · -- `z` lies over a vertex `j ≤ n + 1`
    have hva : SSet.yonedaEquiv (z ≫ q) 0 ≤ (Fin.last (0 + n + 1)).castSucc :=
      Fin.le_castSucc_iff.2 (by rwa [Fin.succ_last])
    let eg : (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2] :=
      stdSimplex.map (SimplexCategory.mkOfLe _ _ hva)
    have heg₀ : SSet.yonedaEquiv eg 0 = SSet.yonedaEquiv (z ≫ q) 0 := rfl
    have heg₁ : SSet.yonedaEquiv eg 1 = (Fin.last (0 + n + 1)).castSucc := rfl
    have hx' : (stdSimplex.δ (1 : Fin 2) ≫ f) ≫ q = stdSimplex.δ (0 : Fin 2) ≫ eg := by
      apply stdSimplex_vertex_ext
      rw [Category.assoc, yonedaEquiv_δ_one_comp, yonedaEquiv_δ_zero_comp, hf₀, heg₁]
    obtain ⟨g, hg₀, hg₁, hg⟩ := (isLocallyCartesianFibration_iff q).1 hq eg _ hx'
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling (by decide : (0 : Fin 3) < 1)
      (by decide : (1 : Fin 3) < Fin.last 2) (horn₂₁.isPushout.desc g f hg₀)
    have hτ₂ : stdSimplex.δ 2 ≫ τ = g := by
      rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, ← hτ,
        horn₂₁.isPushout.inl_desc]
    have hτ₀ : stdSimplex.δ 0 ≫ τ = f := by
      rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, ← hτ,
        horn₂₁.isPushout.inr_desc]
    have hh : IsLocallyCartesianEdge q (stdSimplex.δ 1 ≫ τ) := h τ hτ₀ (by rw [hτ₂]; exact hg)
    have hzg : z ≫ q = stdSimplex.δ (1 : Fin 2) ≫ g ≫ q := by
      apply stdSimplex_vertex_ext
      rw [yonedaEquiv_δ_one_comp, hg₁, heg₀]
    have hzh : z ≫ q = stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.δ 1 ≫ τ) ≫ q := by
      rw [hzg, ← hτ₂]
      simp only [← Category.assoc, stdSimplex_δ_one_comp_δ_two]
    have tg := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge
      q hg z hzg
    have th := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isLocallyCartesianEdge
      q hh z hzh
    have tf := trivialKanFibrations_cartesianEdgeFiberSquareTop_of_triangle τ z
      (by rwa [hτ₂]) th
    rw [hτ₀] at tf
    let T₁ := isTerminalSimplicialOvercategoryFiberStdSimplex (f ≫ q) (z ≫ q)
      (by rw [hf₀]; exact hva)
    let T₀ := isTerminalSimplicialOvercategoryFiberStdSimplex
      (stdSimplex.δ (0 : Fin 2) ≫ f ≫ q) (z ≫ q)
      (by rw [yonedaEquiv_δ_zero_comp, hf₁]; exact Fin.le_last _)
    have : IsIso (cartesianEdgeFiberSquareBottom q f z) := isIso_of_isTerminal T₁ T₀ _
    exact (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff q f z).1 tf
  · -- `z` lies over the final vertex: both fibers of `φ_z` are empty
    have hE : IsEmpty ((simplicialOvercategoryFiber (f ≫ q) (z ≫ q)) _⦋0⦌) :=
      isEmpty_simplicialOvercategoryFiber_stdSimplex _ _
        (by rw [hf₀, heq]; exact Fin.castSucc_lt_last _)
    have hS : IsEmpty ((simplicialOvercategoryFiber f z) _⦋0⦌) :=
      ⟨fun a ↦ hE.false ((cartesianEdgeFiberSquareLeft q f z).app _ a)⟩
    have hT : IsEmpty
        ((relativeSimplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2)) f q z) _⦋0⦌) :=
      ⟨fun a ↦ hE.false
        ((cartesianEdgeFiberPullbackComparison q f z ≫ pullback.snd _ _).app _ a)⟩
    have := isIso_of_isEmpty_zero (cartesianEdgeFiberComparison q f z) hS hT
    exact trivialKanFibrations.of_isIso _

end StdSimplexBase


/-! ### Lemma 2.4.2.7 and Proposition 2.4.2.8 -/

section LocallyCartesianFibrations

/-- Locally Cartesian fibrations are stable under base change. A locally Cartesian lift in `X`
of the image of an edge lifts to the pullback, where it is locally Cartesian by Remark
2.4.1.12. -/
theorem IsLocallyCartesianFibration.of_isPullback {X' X S' S : SSet.{u}} {a : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (pb : IsPullback a p' p g)
    (hp : IsLocallyCartesianFibration p) : IsLocallyCartesianFibration p' := by
  have := hp.innerFibration
  have : InnerFibration p' := (SSet.innerFibration_iff _).2
    (SSet.innerFibrations.of_isPullback pb ((SSet.innerFibration_iff p).1 inferInstance))
  refine (isLocallyCartesianFibration_iff p').2 fun e x hx ↦ ?_
  obtain ⟨e', h₀, h₁, he'⟩ := (isLocallyCartesianFibration_iff p).1 hp (e ≫ g) (x ≫ a)
    (by rw [Category.assoc, pb.w, ← Category.assoc, hx, Category.assoc])
  refine ⟨pb.lift e' e h₁, ?_, pb.lift_snd _ _ _, ?_⟩
  · apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst, h₀]
    · rw [Category.assoc, pb.lift_snd, hx]
  · rw [IsLocallyPCartesianEdge, isLocallyCartesianEdge_iff_of_isPullback pb, pb.lift_fst]
    exact he'

/-- Condition (3) of HTT Lemma 2.4.2.7 is stable under base change, by Remark 2.4.1.12: a
2-simplex of the pullback is locally Cartesian on an edge exactly when its image is. -/
theorem forall_long_of_first_of_isPullback {X' X S' S : SSet.{u}} {a : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (pb : IsPullback a p' p g)
    {f : (Δ[1] : SSet.{u}) ⟶ X'}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f ≫ a →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    ∀ σ : (Δ[2] : SSet.{u}) ⟶ X', stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p' (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p' (stdSimplex.δ 1 ≫ σ) := by
  intro σ hσ h₂
  rw [isLocallyCartesianEdge_iff_of_isPullback pb, Category.assoc] at h₂ ⊢
  exact h (σ ≫ a) (by rw [← Category.assoc, hσ]) h₂

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- HTT Lemma 2.4.2.7, (3) ⇒ (1). Let `p` be a locally Cartesian fibration and `f` an edge of
`X` such that, for every 2-simplex `σ` with `d₀σ = f`, if `d₂σ` is locally `p`-Cartesian then
so is `d₁σ`. Then `f` is `p`-Cartesian.

By Remark 2.4.1.4 it suffices to treat the base changes along simplices `Δ[0 + n + 2] ⟶ S`
whose final edge is `p ∘ f` (`isCartesianEdge_of_forall_stdSimplex`). The hypotheses are stable
under base change, and over a standard simplex this is
`isCartesianEdge_of_forall_long_of_first_stdSimplex`. -/
theorem IsLocallyCartesianFibration.isCartesianEdge_of_forall_long_of_first
    (hp : IsLocallyCartesianFibration p) {f : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
      IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)) :
    IsCartesianEdge p f := by
  apply isCartesianEdge_of_forall_stdSimplex
  intro n c hc
  have pb := IsPullback.of_hasPullback p c
  exact isCartesianEdge_of_forall_long_of_first_stdSimplex (pullback.snd p c)
    (hp.of_isPullback pb) (pullback.lift_snd _ _ _)
    (forall_long_of_first_of_isPullback pb (by rwa [pullback.lift_fst]))

/-- HTT Lemma 2.4.2.7. Let `p : X ⟶ S` be a locally Cartesian fibration and `f` an edge of
`X`. The following are equivalent:
1. `f` is `p`-Cartesian;
2. for every 2-simplex `σ` with `d₀σ = f`, the edge `d₂σ` is locally `p`-Cartesian if and only
   if `d₁σ` is;
3. for every 2-simplex `σ` with `d₀σ = f`, if `d₂σ` is locally `p`-Cartesian then so is `d₁σ`.

In the source's notation `σ` has edges `g = d₂σ : x'' → x'`, `f = d₀σ : x' → x` and
`h = d₁σ : x'' → x`. -/
theorem IsLocallyCartesianFibration.isCartesianEdge_tfae (hp : IsLocallyCartesianFibration p)
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    List.TFAE [IsCartesianEdge p f,
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
        (IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) ↔
          IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)),
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, stdSimplex.δ 0 ≫ σ = f →
        IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
          IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ)] := by
  have := hp.innerFibration
  tfae_have 1 → 2 := IsCartesianEdge.isLocallyCartesianEdge_first_iff_long
  tfae_have 2 → 3 := isLocallyCartesianEdge_long_of_first_of_forall_iff
  tfae_have 3 → 1 := hp.isCartesianEdge_of_forall_long_of_first
  tfae_finish

/-- HTT Proposition 2.4.2.8, (2) ⇒ (3). In a locally Cartesian fibration in which a composite
of locally Cartesian edges is locally Cartesian, every locally Cartesian edge `e` is Cartesian:
`e` satisfies condition (3) of Lemma 2.4.2.7. -/
theorem IsLocallyCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge_of_forall_long
    (hp : IsLocallyCartesianFibration p)
    (h2 : ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
      IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ))
    {e : (Δ[1] : SSet.{u}) ⟶ X} (he : IsLocallyCartesianEdge p e) : IsCartesianEdge p e :=
  hp.isCartesianEdge_of_forall_long_of_first fun σ hσ h₂ ↦ h2 σ h₂ (hσ ▸ he)

/-- HTT Proposition 2.4.2.8. Let `p : X ⟶ S` be a locally Cartesian fibration. The following
are equivalent:
1. `p` is a Cartesian fibration;
2. for every 2-simplex `σ` whose edges `f = d₂σ` and `g = d₀σ` are locally `p`-Cartesian, the
   edge `h = d₁σ` is locally `p`-Cartesian;
3. every locally `p`-Cartesian edge of `X` is `p`-Cartesian. -/
theorem IsLocallyCartesianFibration.isCartesianFibration_tfae
    (hp : IsLocallyCartesianFibration p) :
    List.TFAE [IsCartesianFibration p,
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p (stdSimplex.δ 2 ≫ σ) →
        IsLocallyCartesianEdge p (stdSimplex.δ 0 ≫ σ) →
          IsLocallyCartesianEdge p (stdSimplex.δ 1 ≫ σ),
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsLocallyCartesianEdge p e → IsCartesianEdge p e] := by
  tfae_have 1 → 2 := fun h σ h₂ h₀ ↦ h.isLocallyCartesianEdge_long σ h₂ h₀
  tfae_have 2 → 3 := fun h e he ↦
    hp.isCartesianEdge_of_isLocallyCartesianEdge_of_forall_long h he
  tfae_have 3 → 1 := hp.isCartesianFibration
  tfae_finish

end LocallyCartesianFibrations

end

end HigherToposTheory
